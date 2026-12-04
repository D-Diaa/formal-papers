module

public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import PaperLib.MeasureTheory.Integral.IntegralGeometry.Kernels
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Spirallike Domains and Univalent Spirallike Functions on the Disc and Upper Half-Plane

This module develops $\psi$-spirallike domains and univalent $\psi$-spirallike functions on the
open unit disc `Metric.ball (0 : ℂ) 1` and the open upper half-plane
`UpperHalfPlane.upperHalfPlaneSet`, together with supplementary identities for the principal
inverse cotangent `PaperLib.Real.arccot` (from
`PaperLib.MeasureTheory.Integral.IntegralGeometry.Kernels`):

1. **Real inverse cotangent identities (`PaperLib.Real.arccot`)**:
   trigonometric evaluations, shift identities, and Cayley-angle identities for
   $(1 + i x)/(1 - i x)$.
2. **Spirallike domains and univalent classes**:
   `Complex.IsSpirallikeDomain`, `Complex.IsSpirallikeOnDisc`, and `Complex.IsSpirallikeOnUHP`.
3. **Analytic characterizations**:
   - `Complex.isSpirallikeOnDisc_iff` & `Complex.isSpirallikeOnDisc_iff_ne_zero`: on
     `Metric.ball (0 : ℂ) 1`, $f$ with $f'(0) \ne 0$ and $f(z) = 0 \iff z = 0$ is $\psi$-spirallike
     ($\psi \in (-\pi/2, \pi/2)$) iff $\mathrm{Re}(e^{-i\psi} z f'(z) / f(z)) > 0$.
   - `Complex.isSpirallikeOnUHP_iff` & `Complex.isSpirallikeOnUHP_iff_ne_beta`: on
     `UpperHalfPlane.upperHalfPlaneSet`, $f$ with $f'(\beta) \ne 0$ and $f(z) = 0 \iff z = \beta$ is
     $\psi$-spirallike with respect to $\beta \in \mathbb{H}$ iff
     $\mathrm{Im}(e^{-i\psi} (z - \beta)(z - \overline{\beta}) f'(z) / f(z)) > 0$.

## Main declarations

* `Real.sin_arccot`, `Real.cos_arccot`, `Complex.exp_I_mul_arccot_sub_pi_div_two`,
  `Complex.arg_one_add_mul_I_div_one_sub_mul_I`
* `Complex.IsSpirallikeDomain`, `Complex.IsSpirallikeOnDisc`, `Complex.IsSpirallikeOnUHP`
* `Complex.isSpirallikeOnDisc_iff`, `Complex.isSpirallikeOnDisc_iff_ne_zero`
* `Complex.isSpirallikeOnUHP_iff`, `Complex.isSpirallikeOnUHP_iff_ne_beta`
-/

@[expose] public section

open Filter Metric Set Topology UpperHalfPlane
open scoped Complex.UnitDisc ComplexConjugate NNReal

/-! ### Section 1: Real Inverse Cotangent and Cayley-Angle Identities -/

namespace Real

section ArccotIdentities

@[simp, grind =]
theorem arccot_one : PaperLib.Real.arccot 1 = Real.pi / 4 := by
  rw [PaperLib.Real.arccot_def, Real.arctan_one]; ring

/-- Shift identity `PaperLib.Real.arccot x - π / 2 = -Real.arctan x`. -/
theorem arccot_sub_pi_div_two (x : ℝ) :
    PaperLib.Real.arccot x - Real.pi / 2 = -Real.arctan x := by
  rw [PaperLib.Real.arccot_def]; ring

/-- Complementary identity `π / 2 - PaperLib.Real.arccot x = Real.arctan x`. -/
theorem pi_div_two_sub_arccot (x : ℝ) :
    Real.pi / 2 - PaperLib.Real.arccot x = Real.arctan x := by
  rw [PaperLib.Real.arccot_def]; ring

@[simp, grind =]
theorem sin_arccot (x : ℝ) : Real.sin (PaperLib.Real.arccot x) = 1 / √(1 + x ^ 2) := by
  rw [PaperLib.Real.arccot_def, Real.sin_pi_div_two_sub, Real.cos_arctan]

@[simp, grind =]
theorem cos_arccot (x : ℝ) : Real.cos (PaperLib.Real.arccot x) = x / √(1 + x ^ 2) := by
  rw [PaperLib.Real.arccot_def, Real.cos_pi_div_two_sub, Real.sin_arctan]

/-- Cotangent evaluation `Real.cot (PaperLib.Real.arccot x) = x`. -/
theorem cot_arccot (x : ℝ) : Real.cot (PaperLib.Real.arccot x) = x := by
  rw [Real.cot_eq_cos_div_sin, cos_arccot, sin_arccot, div_div_div_cancel_right₀
    (Real.sqrt_pos.mpr (by positivity : 0 < 1 + x ^ 2)).ne', div_one]

end ArccotIdentities

end Real

namespace Complex

section CayleyAngleIdentities

/-- Exponential phase formula
`exp (I * (π / 2 - PaperLib.Real.arccot x)) = (1 + I * x) / √(1 + x ^ 2)`. -/
theorem exp_I_mul_pi_div_two_sub_arccot (x : ℝ) :
    Complex.exp (I * ((Real.pi / 2 - PaperLib.Real.arccot x : ℝ) : ℂ)) =
      (1 + I * (x : ℂ)) / ((√(1 + x ^ 2) : ℝ) : ℂ) := by
  rw [Real.pi_div_two_sub_arccot, mul_comm, Complex.exp_ofReal_mul_I, Real.cos_arctan,
    Real.sin_arctan]
  push_cast; ring

/-- Exponential phase formula
`exp (I * (PaperLib.Real.arccot x - π / 2)) = (1 - I * x) / √(1 + x ^ 2)`. -/
theorem exp_I_mul_arccot_sub_pi_div_two (x : ℝ) :
    Complex.exp (I * ((PaperLib.Real.arccot x - Real.pi / 2 : ℝ) : ℂ)) =
      (1 - I * (x : ℂ)) / ((√(1 + x ^ 2) : ℝ) : ℂ) := by
  rw [Real.arccot_sub_pi_div_two, mul_comm, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
  push_cast; ring

/-- Principal argument of `(1 + I * a) / (1 - I * a)` equals `2 * arctan a`. -/
theorem arg_one_add_mul_I_div_one_sub_mul_I (a : ℝ) :
    Complex.arg ((1 + I * (a : ℂ)) / (1 - I * (a : ℂ))) = 2 * Real.arctan a := by
  have heq : (1 + I * (a : ℂ)) / (1 - I * (a : ℂ)) =
      Complex.exp (((2 * Real.arctan a : ℝ) : ℂ) * I) := by
    simpa [mul_comm] using Complex.one_add_mul_I_div_one_sub_mul_I_eq_exp a
  rw [heq, Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan a], by linarith [Real.arctan_lt_pi_div_two a]⟩

end CayleyAngleIdentities

/-! ### Section 2: Spirallike Domains and Univalent Classes -/

section Definitions

/-- An open simply connected domain `D ⊆ ℂ` containing `0` is `ψ`-spirallike (with respect to `0`)
if for every `w₀ ∈ D` and every `t ≥ 0`, the logarithmic spiral `w₀ * exp (-exp (ψ * I) * t)`
remains in `D`. -/
def IsSpirallikeDomain (ψ : ℝ) (D : Set ℂ) : Prop :=
  IsOpen D ∧ IsConnected D ∧ IsSimplyConnected D ∧ (0 : ℂ) ∈ D ∧
    ∀ w₀ ∈ D, ∀ t : ℝ, 0 ≤ t → w₀ * Complex.exp (-Complex.exp ((ψ : ℂ) * I) * (t : ℂ)) ∈ D

/-- Definitional formula for `Complex.IsSpirallikeDomain`. -/
theorem isSpirallikeDomain_def (ψ : ℝ) (D : Set ℂ) :
    IsSpirallikeDomain ψ D =
      (IsOpen D ∧ IsConnected D ∧ IsSimplyConnected D ∧ (0 : ℂ) ∈ D ∧
        ∀ w₀ ∈ D, ∀ t : ℝ, 0 ≤ t → w₀ * Complex.exp (-Complex.exp ((ψ : ℂ) * I) * (t : ℂ)) ∈ D) :=
  rfl

/-- Characterization of `Complex.IsSpirallikeDomain`. -/
@[simp, grind =]
theorem isSpirallikeDomain_iff {ψ : ℝ} {D : Set ℂ} :
    IsSpirallikeDomain ψ D ↔
      IsOpen D ∧ IsConnected D ∧ IsSimplyConnected D ∧ (0 : ℂ) ∈ D ∧
        ∀ w₀ ∈ D, ∀ t : ℝ, 0 ≤ t → w₀ * Complex.exp (-Complex.exp ((ψ : ℂ) * I) * (t : ℂ)) ∈ D :=
  Iff.rfl

/-- Openness projection for `Complex.IsSpirallikeDomain`. -/
theorem IsSpirallikeDomain.isOpen {ψ : ℝ} {D : Set ℂ} (hD : IsSpirallikeDomain ψ D) :
    IsOpen D := hD.1

/-- Connectedness projection for `Complex.IsSpirallikeDomain`. -/
theorem IsSpirallikeDomain.isConnected {ψ : ℝ} {D : Set ℂ} (hD : IsSpirallikeDomain ψ D) :
    IsConnected D := hD.2.1

/-- Simple connectivity projection for `Complex.IsSpirallikeDomain`. -/
theorem IsSpirallikeDomain.isSimplyConnected {ψ : ℝ} {D : Set ℂ} (hD : IsSpirallikeDomain ψ D) :
    IsSimplyConnected D := hD.2.2.1

/-- Origin membership projection for `Complex.IsSpirallikeDomain`. -/
theorem IsSpirallikeDomain.zero_mem {ψ : ℝ} {D : Set ℂ} (hD : IsSpirallikeDomain ψ D) :
    (0 : ℂ) ∈ D := hD.2.2.2.1

/-- Forward logarithmic spiral invariance for `Complex.IsSpirallikeDomain`. -/
theorem IsSpirallikeDomain.spiral_mem {ψ : ℝ} {D : Set ℂ} (hD : IsSpirallikeDomain ψ D)
    {w₀ : ℂ} (hw₀ : w₀ ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    w₀ * Complex.exp (-Complex.exp ((ψ : ℂ) * I) * (t : ℂ)) ∈ D :=
  hD.2.2.2.2 w₀ hw₀ t ht

/-- A function `f : ℂ → ℂ` is `ψ`-spirallike on the unit disc `Metric.ball 0 1` if it is
holomorphic and univalent on `Metric.ball 0 1`, satisfies `f 0 = 0`, and maps `Metric.ball 0 1`
onto a `ψ`-spirallike domain. -/
def IsSpirallikeOnDisc (ψ : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.InjOn f (Metric.ball 0 1) ∧ f 0 = 0 ∧
    IsSpirallikeDomain ψ (f '' Metric.ball 0 1)

/-- Definitional formula for `Complex.IsSpirallikeOnDisc`. -/
theorem isSpirallikeOnDisc_def (ψ : ℝ) (f : ℂ → ℂ) :
    IsSpirallikeOnDisc ψ f =
      (DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.InjOn f (Metric.ball 0 1) ∧ f 0 = 0 ∧
        IsSpirallikeDomain ψ (f '' Metric.ball 0 1)) :=
  rfl

/-- Characterization of `Complex.IsSpirallikeOnDisc`. -/
@[simp, grind =]
theorem isSpirallikeOnDisc_iff_def {ψ : ℝ} {f : ℂ → ℂ} :
    IsSpirallikeOnDisc ψ f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.InjOn f (Metric.ball 0 1) ∧ f 0 = 0 ∧
        IsSpirallikeDomain ψ (f '' Metric.ball 0 1) :=
  Iff.rfl

/-- Holomorphicity projection for `Complex.IsSpirallikeOnDisc`. -/
theorem IsSpirallikeOnDisc.differentiableOn {ψ : ℝ} {f : ℂ → ℂ} (hf : IsSpirallikeOnDisc ψ f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := hf.1

/-- Univalence projection for `Complex.IsSpirallikeOnDisc`. -/
theorem IsSpirallikeOnDisc.injOn {ψ : ℝ} {f : ℂ → ℂ} (hf : IsSpirallikeOnDisc ψ f) :
    Set.InjOn f (Metric.ball 0 1) := hf.2.1

/-- Origin-fixing projection for `Complex.IsSpirallikeOnDisc`. -/
theorem IsSpirallikeOnDisc.map_zero {ψ : ℝ} {f : ℂ → ℂ} (hf : IsSpirallikeOnDisc ψ f) :
    f 0 = 0 := hf.2.2.1

/-- Spirallike image projection for `Complex.IsSpirallikeOnDisc`. -/
theorem IsSpirallikeOnDisc.isSpirallikeDomain {ψ : ℝ} {f : ℂ → ℂ}
    (hf : IsSpirallikeOnDisc ψ f) : IsSpirallikeDomain ψ (f '' Metric.ball 0 1) := hf.2.2.2

/-- Nonvanishing derivative on `Metric.ball 0 1` for `Complex.IsSpirallikeOnDisc`. -/
theorem IsSpirallikeOnDisc.deriv_ne_zero {ψ : ℝ} {f : ℂ → ℂ} (hf : IsSpirallikeOnDisc ψ f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz

/-- Unique-zero characterization on `Metric.ball 0 1` for `Complex.IsSpirallikeOnDisc`. -/
theorem IsSpirallikeOnDisc.eq_zero_iff {ψ : ℝ} {f : ℂ → ℂ} (hf : IsSpirallikeOnDisc ψ f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z = 0 ↔ z = 0 :=
  ⟨fun h ↦ hf.injOn hz (mem_ball_self one_pos) (h.trans hf.map_zero.symm),
    fun h ↦ h ▸ hf.map_zero⟩

/-- Congruence on `Metric.ball 0 1` for `Complex.IsSpirallikeOnDisc`. -/
theorem IsSpirallikeOnDisc.congr {ψ : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsSpirallikeOnDisc ψ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsSpirallikeOnDisc ψ f₂ := by
  have himg : f₂ '' Metric.ball 0 1 = f₁ '' Metric.ball 0 1 :=
    Set.image_congr fun z hz ↦ (heq hz).symm
  exact ⟨hf.differentiableOn.congr heq.symm, hf.injOn.congr heq,
    (heq (mem_ball_self one_pos)).symm.trans hf.map_zero, himg ▸ hf.isSpirallikeDomain⟩

/-- A function `f : ℂ → ℂ` is `ψ`-spirallike on the upper half-plane `upperHalfPlaneSet` with
respect to `β ∈ ℍ` if it is holomorphic and univalent on `upperHalfPlaneSet`, satisfies `f β = 0`,
and maps `upperHalfPlaneSet` onto a `ψ`-spirallike domain. -/
def IsSpirallikeOnUHP (ψ : ℝ) (β : ℂ) (f : ℂ → ℂ) : Prop :=
  0 < β.im ∧ DifferentiableOn ℂ f upperHalfPlaneSet ∧ Set.InjOn f upperHalfPlaneSet ∧ f β = 0 ∧
    IsSpirallikeDomain ψ (f '' upperHalfPlaneSet)

/-- Definitional formula for `Complex.IsSpirallikeOnUHP`. -/
theorem isSpirallikeOnUHP_def (ψ : ℝ) (β : ℂ) (f : ℂ → ℂ) :
    IsSpirallikeOnUHP ψ β f =
      (0 < β.im ∧ DifferentiableOn ℂ f upperHalfPlaneSet ∧ Set.InjOn f upperHalfPlaneSet ∧
        f β = 0 ∧ IsSpirallikeDomain ψ (f '' upperHalfPlaneSet)) :=
  rfl

/-- Characterization of `Complex.IsSpirallikeOnUHP`. -/
@[simp, grind =]
theorem isSpirallikeOnUHP_iff_def {ψ : ℝ} {β : ℂ} {f : ℂ → ℂ} :
    IsSpirallikeOnUHP ψ β f ↔
      0 < β.im ∧ DifferentiableOn ℂ f upperHalfPlaneSet ∧ Set.InjOn f upperHalfPlaneSet ∧
        f β = 0 ∧ IsSpirallikeDomain ψ (f '' upperHalfPlaneSet) :=
  Iff.rfl

/-- Upper half-plane membership projection `0 < β.im` for `Complex.IsSpirallikeOnUHP`. -/
theorem IsSpirallikeOnUHP.im_pos {ψ : ℝ} {β : ℂ} {f : ℂ → ℂ} (hf : IsSpirallikeOnUHP ψ β f) :
    0 < β.im := hf.1

/-- Holomorphicity projection for `Complex.IsSpirallikeOnUHP`. -/
theorem IsSpirallikeOnUHP.differentiableOn {ψ : ℝ} {β : ℂ} {f : ℂ → ℂ}
    (hf : IsSpirallikeOnUHP ψ β f) : DifferentiableOn ℂ f upperHalfPlaneSet := hf.2.1

/-- Univalence projection for `Complex.IsSpirallikeOnUHP`. -/
theorem IsSpirallikeOnUHP.injOn {ψ : ℝ} {β : ℂ} {f : ℂ → ℂ} (hf : IsSpirallikeOnUHP ψ β f) :
    Set.InjOn f upperHalfPlaneSet := hf.2.2.1

/-- Basepoint vanishing projection `f β = 0` for `Complex.IsSpirallikeOnUHP`. -/
theorem IsSpirallikeOnUHP.map_beta {ψ : ℝ} {β : ℂ} {f : ℂ → ℂ} (hf : IsSpirallikeOnUHP ψ β f) :
    f β = 0 := hf.2.2.2.1

/-- Spirallike image projection for `Complex.IsSpirallikeOnUHP`. -/
theorem IsSpirallikeOnUHP.isSpirallikeDomain {ψ : ℝ} {β : ℂ} {f : ℂ → ℂ}
    (hf : IsSpirallikeOnUHP ψ β f) : IsSpirallikeDomain ψ (f '' upperHalfPlaneSet) :=
  hf.2.2.2.2

/-- Nonvanishing derivative on `upperHalfPlaneSet` for `Complex.IsSpirallikeOnUHP`. -/
theorem IsSpirallikeOnUHP.deriv_ne_zero {ψ : ℝ} {β : ℂ} {f : ℂ → ℂ}
    (hf : IsSpirallikeOnUHP ψ β f) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : deriv f z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_upperHalfPlaneSet hf.injOn hz

/-- Unique-zero characterization on `upperHalfPlaneSet` for `Complex.IsSpirallikeOnUHP`. -/
theorem IsSpirallikeOnUHP.eq_beta_iff {ψ : ℝ} {β : ℂ} {f : ℂ → ℂ}
    (hf : IsSpirallikeOnUHP ψ β f) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : f z = 0 ↔ z = β :=
  ⟨fun h ↦ hf.injOn hz hf.im_pos (h.trans hf.map_beta.symm), fun h ↦ h ▸ hf.map_beta⟩

/-- Congruence on `upperHalfPlaneSet` for `Complex.IsSpirallikeOnUHP`. -/
theorem IsSpirallikeOnUHP.congr {ψ : ℝ} {β : ℂ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsSpirallikeOnUHP ψ β f₁) (heq : Set.EqOn f₁ f₂ upperHalfPlaneSet) :
    IsSpirallikeOnUHP ψ β f₂ := by
  have himg : f₂ '' upperHalfPlaneSet = f₁ '' upperHalfPlaneSet :=
    Set.image_congr fun z hz ↦ (heq hz).symm
  exact ⟨hf.im_pos, hf.differentiableOn.congr heq.symm, hf.injOn.congr heq,
    (heq hf.im_pos).symm.trans hf.map_beta, himg ▸ hf.isSpirallikeDomain⟩

end Definitions

/-! ### Section 3: Analytic Characterization of Spirallike Functions on the Disc -/

section DiscCharacterization

private lemma hasDerivAt_norm_sq' {γ : ℝ → ℂ} {w : ℂ} {t : ℝ} (hγ : HasDerivAt γ w t) :
    HasDerivAt (fun r ↦ ‖γ r‖ ^ 2) (2 * (starRingEnd ℂ (γ t) * w).re) t := by
  have hre : HasDerivAt (fun r ↦ (γ r).re) w.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hγ
  have him : HasDerivAt (fun r ↦ (γ r).im) w.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hγ
  have hsum := (hre.pow 2).add (him.pow 2)
  change HasDerivAt (fun r ↦ (γ r).re ^ 2 + (γ r).im ^ 2) _ t at hsum
  rw [show (fun r ↦ (γ r).re ^ 2 + (γ r).im ^ 2) = fun r ↦ ‖γ r‖ ^ 2 from
    funext fun r ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring] at hsum
  exact hsum.congr_deriv (by simp only [mul_re, conj_re, conj_im]; ring)

private lemma re_inv_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (w⁻¹).re := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [Complex.inv_re]
  exact div_pos hw (Complex.normSq_pos.mpr hw0)

private lemma re_inv_nonneg_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : 0 ≤ (w⁻¹).re := by
  rw [Complex.inv_re]
  exact div_nonneg hw (Complex.normSq_nonneg w)

private lemma deriv_div_dslope_zero {f : ℂ → ℂ} (hf0' : deriv f 0 ≠ 0) :
    deriv f 0 / dslope f 0 0 = 1 := by
  rw [dslope_same, div_self hf0']

private lemma deriv_div_dslope_of_ne_zero {f : ℂ → ℂ} (hf0 : f 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    deriv f z / dslope f 0 z = z * deriv f z / f z := by
  rw [dslope_of_ne _ hz, slope_def_field, hf0, sub_zero, sub_zero]
  by_cases hfz : f z = 0
  · simp [hfz]
  · field_simp [hz, hfz]

private lemma dslope_ne_zero_of_eq_zero_iff {f : ℂ → ℂ} (hf0' : deriv f 0 ≠ 0)
    (hf0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 ↔ z = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0; rwa [dslope_same]
  · rw [dslope_of_ne _ hz0, slope_def_field, (hf0 0 (mem_ball_self one_pos)).mpr rfl, sub_zero,
      sub_zero]
    exact div_ne_zero (fun h ↦ hz0 ((hf0 z hz).mp h)) hz0

private lemma exists_lipschitzOnWith_closedBall_vf {v : ℂ → ℂ}
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) {r : ℝ} (hr : r < 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K v (Metric.closedBall 0 r) := by
  have hsub := closedBall_subset_ball (x := (0 : ℂ)) hr
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    ((hv.deriv isOpen_ball).continuousOn.mono hsub)
  refine ⟨⟨max K 0, le_max_right K 0⟩,
    (convex_closedBall (0 : ℂ) r).lipschitzOnWith_of_nnNorm_deriv_le
      (fun w hw ↦ hv.differentiableAt (isOpen_ball.mem_nhds (hsub hw))) fun w hw ↦ ?_⟩
  exact_mod_cast (hK w hw).trans (le_max_left K 0)

private lemma spiral_ode_spec {ψ : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    (hre : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      0 < (Complex.exp (-((ψ : ℂ) * I)) * (deriv f w / dslope f 0 w)).re)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) {cR : ℝ} (hcR_pos : 0 < cR)
    (hcR : ∀ w ∈ Metric.closedBall (0 : ℂ) R,
      cR ≤ (Complex.exp ((ψ : ℂ) * I) * (dslope f 0 w / deriv f w)).re)
    {K : ℝ≥0} (hv_lip : LipschitzOnWith K
      (fun w ↦ -(Complex.exp ((ψ : ℂ) * I) * (f w / deriv f w))) (Metric.closedBall 0 R))
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    let v_cut := (fun w ↦ -(Complex.exp ((ψ : ℂ) * I) * (f w / deriv f w))) ∘
      TauCeti.radialRetraction R
    let hv_cut := hv_lip.comp_radialRetraction hR0
    let γ := ODE.globalSolution v_cut hv_cut z
    γ 0 = z ∧ (∀ t ≥ 0, ‖γ t‖ ≤ ‖z‖) ∧
      (∀ t ≥ 0, ‖γ t‖ ≤ Real.exp (-cR * t) * ‖z‖) ∧
      (∀ t ≥ 0, HasDerivAt γ (-(Complex.exp ((ψ : ℂ) * I) * (f (γ t) / deriv f (γ t)))) t) ∧
      (∀ t ≥ 0, f (γ t) = Complex.exp (-Complex.exp ((ψ : ℂ) * I) * (t : ℂ)) * f z) := by
  intro v_cut hv_cut γ
  have hγ0 : γ 0 = z := ODE.globalSolution_zero v_cut hv_cut z
  have hdslope_eq : ∀ w : ℂ, f w = w * dslope f 0 w := fun w ↦ by
    have h := sub_smul_dslope f 0 w
    rw [sub_zero, smul_eq_mul, hf0, sub_zero] at h
    exact h.symm
  have hN_anti : Antitone (fun s ↦ ‖γ s‖ ^ 2) :=
    antitone_of_deriv_nonpos (fun t ↦
      (hasDerivAt_norm_sq' (ODE.hasDerivAt_globalSolution v_cut hv_cut z t)).differentiableAt)
      fun t ↦ by
        rw [(hasDerivAt_norm_sq' (ODE.hasDerivAt_globalSolution v_cut hv_cut z t)).deriv]
        let u := γ t
        let uR := TauCeti.radialRetraction R u
        let c : ℝ := min 1 (R / ‖u‖)
        have hc_nn : 0 ≤ c := le_min zero_le_one (div_nonneg hR0 (norm_nonneg u))
        have huR_cl : uR ∈ Metric.closedBall (0 : ℂ) R :=
          TauCeti.radialRetraction_mem_closedBall hR0 u
        have hret : uR = (c : ℂ) * u := by
          rw [show uR = TauCeti.radialRetraction R u from rfl, TauCeti.radialRetraction_def,
            Complex.real_smul]
        have huu : starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
        have hfuR : f uR = (c : ℂ) * u * dslope f 0 uR := by rw [hdslope_eq uR, hret]
        have hmul : starRingEnd ℂ u * v_cut u =
            -(((c * ‖u‖ ^ 2 : ℝ) : ℂ) *
              (Complex.exp ((ψ : ℂ) * I) * (dslope f 0 uR / deriv f uR))) := by
          calc starRingEnd ℂ u * v_cut u
              = starRingEnd ℂ u * -(Complex.exp ((ψ : ℂ) * I) * (f uR / deriv f uR)) := rfl
            _ = starRingEnd ℂ u *
                  -(Complex.exp ((ψ : ℂ) * I) * (((c : ℂ) * u * dslope f 0 uR) / deriv f uR)) :=
                by rw [hfuR]
            _ = -(starRingEnd ℂ u * u * (c : ℂ) *
                  (Complex.exp ((ψ : ℂ) * I) * (dslope f 0 uR / deriv f uR))) := by ring
            _ = -(((c * ‖u‖ ^ 2 : ℝ) : ℂ) *
                  (Complex.exp ((ψ : ℂ) * I) * (dslope f 0 uR / deriv f uR))) := by
                rw [huu]; push_cast; ring
        rw [hmul, neg_re, re_ofReal_mul]
        nlinarith [hcR uR huR_cl, hcR_pos, mul_nonneg hc_nn (sq_nonneg ‖u‖)]
  have hnorm_le : ∀ t ≥ 0, ‖γ t‖ ≤ ‖z‖ := fun t ht ↦ by
    have hsq : ‖γ t‖ ^ 2 ≤ ‖z‖ ^ 2 := by simpa [hγ0] using hN_anti ht
    nlinarith [norm_nonneg (γ t), norm_nonneg z]
  have hderiv : ∀ t ≥ 0,
      HasDerivAt γ (-(Complex.exp ((ψ : ℂ) * I) * (f (γ t) / deriv f (γ t)))) t := fun t ht ↦ by
    refine (ODE.hasDerivAt_globalSolution v_cut hv_cut z t).congr_deriv ?_
    have hfix := TauCeti.radialRetraction_of_norm_le ((hnorm_le t ht).trans hzR)
    change -(Complex.exp ((ψ : ℂ) * I) *
      (f (TauCeti.radialRetraction R (γ t)) / deriv f (TauCeti.radialRetraction R (γ t)))) = _
    rw [hfix]
  have hE_decay : ∀ t ≥ 0, ‖γ t‖ ≤ Real.exp (-cR * t) * ‖z‖ := fun t ht ↦ by
    let E : ℝ → ℝ := fun s ↦ Real.exp (2 * cR * s) * ‖γ s‖ ^ 2
    have hEd : ∀ s ≥ 0, HasDerivAt E
        (Real.exp (2 * cR * s) * (2 * cR * ‖γ s‖ ^ 2 - 2 * ‖γ s‖ ^ 2 *
          (Complex.exp ((ψ : ℂ) * I) * (dslope f 0 (γ s) / deriv f (γ s))).re)) s :=
      fun s hs ↦ by
        have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * cR * r))
            (Real.exp (2 * cR * s) * (2 * cR)) s := by
          simpa using ((hasDerivAt_id s).const_mul (2 * cR)).exp
        have hd2 : HasDerivAt (fun r ↦ ‖γ r‖ ^ 2)
            (-(2 * ‖γ s‖ ^ 2 *
              (Complex.exp ((ψ : ℂ) * I) * (dslope f 0 (γ s) / deriv f (γ s))).re)) s := by
          refine (hasDerivAt_norm_sq' (hderiv s hs)).congr_deriv ?_
          have huu : starRingEnd ℂ (γ s) * γ s = ((‖γ s‖ ^ 2 : ℝ) : ℂ) := by
            rw [conj_mul']; push_cast; rfl
          have hfγ : f (γ s) = γ s * dslope f 0 (γ s) := hdslope_eq (γ s)
          have hmul : starRingEnd ℂ (γ s) *
                -(Complex.exp ((ψ : ℂ) * I) * (f (γ s) / deriv f (γ s))) =
              -(((‖γ s‖ ^ 2 : ℝ) : ℂ) *
                (Complex.exp ((ψ : ℂ) * I) * (dslope f 0 (γ s) / deriv f (γ s)))) := by
            rw [hfγ]
            calc starRingEnd ℂ (γ s) *
                    -(Complex.exp ((ψ : ℂ) * I) * ((γ s * dslope f 0 (γ s)) / deriv f (γ s)))
                = -(starRingEnd ℂ (γ s) * γ s *
                    (Complex.exp ((ψ : ℂ) * I) * (dslope f 0 (γ s) / deriv f (γ s)))) := by ring
              _ = -(((‖γ s‖ ^ 2 : ℝ) : ℂ) *
                    (Complex.exp ((ψ : ℂ) * I) * (dslope f 0 (γ s) / deriv f (γ s)))) := by
                  rw [huu]
          rw [hmul, neg_re, re_ofReal_mul]; ring
        exact (hd1.mul hd2).congr_deriv (by ring)
    have hE_anti : AntitoneOn E (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s hs ↦ (hEd s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hEd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs0 : 0 ≤ s := interior_subset hs
          rw [(hEd s hs0).deriv]
          have hγ_cl : γ s ∈ Metric.closedBall (0 : ℂ) R :=
            mem_closedBall_zero_iff.mpr ((hnorm_le s hs0).trans hzR)
          have hmin := hcR (γ s) hγ_cl
          nlinarith [mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖γ s‖), Real.exp_pos (2 * cR * s)]
    have hle : E t ≤ E 0 := hE_anti (le_refl 0) ht ht
    dsimp only [E] at hle
    rw [mul_zero, Real.exp_zero, one_mul, hγ0] at hle
    have hsq : ‖γ t‖ ^ 2 ≤ (Real.exp (-cR * t) * ‖z‖) ^ 2 := by
      have hexp : Real.exp (-(2 * cR * t)) = (Real.exp (-cR * t)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc ‖γ t‖ ^ 2 = Real.exp (-(2 * cR * t)) * (Real.exp (2 * cR * t) * ‖γ t‖ ^ 2) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(2 * cR * t)) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = (Real.exp (-cR * t) * ‖z‖) ^ 2 := by rw [mul_pow, hexp]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  refine ⟨hγ0, hnorm_le, hE_decay, hderiv, fun t ht ↦ ?_⟩
  let cψ : ℂ := Complex.exp ((ψ : ℂ) * I)
  let F : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * cψ) * f (γ s)
  have hF_deriv : ∀ s ≥ 0, HasDerivAt F 0 s := fun s hs ↦ by
    have hγs : γ s ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((hnorm_le s hs).trans_lt (hzR.trans_lt hR1))
    have hderiv_ne : deriv f (γ s) ≠ 0 := fun h0 ↦ by
      have hr0 := hre (γ s) hγs
      rw [h0, zero_div, mul_zero, zero_re] at hr0
      exact lt_irrefl 0 hr0
    have hd1 : HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * cψ))
        (Complex.exp ((s : ℂ) * cψ) * cψ) s := by
      simpa using (((hasDerivAt_id s).ofReal_comp.mul_const cψ).cexp)
    have hd2 : HasDerivAt (fun r : ℝ ↦ f (γ r)) (-(cψ * f (γ s))) s := by
      have hf_at : HasDerivAt f (deriv f (γ s)) (γ s) :=
        (hf.differentiableAt (isOpen_ball.mem_nhds hγs)).hasDerivAt
      refine (hf_at.scomp s (hderiv s hs)).congr_deriv ?_
      rw [smul_eq_mul]
      dsimp only [cψ]
      field_simp [hderiv_ne]
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hFt : F t = F 0 :=
    (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ((hF_deriv s hs).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_Ici 0 s hs) ▸ by simp) ht (le_refl 0)
  dsimp only [F] at hFt
  rw [ofReal_zero, zero_mul, Complex.exp_zero, one_mul, hγ0] at hFt
  calc f (γ t) = Complex.exp (-(t : ℂ) * cψ) * (Complex.exp ((t : ℂ) * cψ) * f (γ t)) := by
        rw [← mul_assoc, ← Complex.exp_add, show -(t : ℂ) * cψ + (t : ℂ) * cψ = 0 by ring,
          Complex.exp_zero, one_mul]
    _ = Complex.exp (-cψ * (t : ℂ)) * f z := by rw [hFt]; congr 2; ring

/-- **Analytic characterization of spirallike functions on the disc.**
For `ψ ∈ (-π / 2, π / 2)` and `f` holomorphic on `Metric.ball 0 1` with `deriv f 0 ≠ 0` and
`f z = 0 ↔ z = 0`, `f` is `ψ`-spirallike on `Metric.ball 0 1` if and only if
`0 < (exp (-ψ * I) * (deriv f z / dslope f 0 z)).re` for all `z ∈ Metric.ball 0 1`. -/
theorem isSpirallikeOnDisc_iff {ψ : ℝ} (hψ : ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0' : deriv f 0 ≠ 0)
    (hf0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 ↔ z = 0) :
    IsSpirallikeOnDisc ψ f ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        0 < (Complex.exp (-((ψ : ℂ) * I)) * (deriv f z / dslope f 0 z)).re := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_zero : f 0 = 0 := (hf0 0 h0_mem).mpr rfl
  have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
  have hexp_neg_re : (Complex.exp (-((ψ : ℂ) * I))).re = Real.cos ψ := by
    rw [show -((ψ : ℂ) * I) = ((-ψ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  constructor
  · intro hsp
    have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦
      dslope_ne_zero_of_eq_zero_iff hf0' hf0 hz
    let g : ℂ → ℂ := fun z ↦ Complex.exp (-((ψ : ℂ) * I)) * (deriv f z / dslope f 0 z)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
      have hd_f : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf.deriv isOpen_ball
      have hd_s : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
        (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hf
      exact (hd_f.div hd_s hdslope_ne).const_mul _
    have hg_nonneg : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (g z).re := fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0
        rw [show g 0 = Complex.exp (-((ψ : ℂ) * I)) * (deriv f 0 / dslope f 0 0) from rfl,
          deriv_div_dslope_zero hf0', mul_one, hexp_neg_re]
        exact hcos_pos.le
      · let U := f '' Metric.ball (0 : ℂ) 1
        let invf := Function.invFunOn f (Metric.ball 0 1)
        have hinvf_diff : DifferentiableOn ℂ invf U := hf.invFunOn isOpen_ball hsp.injOn
        let cψ : ℂ := Complex.exp ((ψ : ℂ) * I)
        let φ : ℝ → ℂ := fun t ↦ invf (Complex.exp (-cψ * (t : ℂ)) * f z)
        have hspiral_mem : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → ∀ (t : ℝ), 0 ≤ t →
            Complex.exp (-cψ * (t : ℂ)) * f w ∈ U := fun {w} hw t ht ↦ by
          have heq : Complex.exp (-cψ * (t : ℂ)) * f w =
              f w * Complex.exp (-Complex.exp ((ψ : ℂ) * I) * (t : ℂ)) := by
            dsimp only [cψ]; rw [mul_comm]
          rw [heq]
          exact hsp.isSpirallikeDomain.spiral_mem (mem_image_of_mem f hw) ht
        have hφ_zero : φ 0 = z := by
          dsimp only [φ]
          simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
          exact hsp.injOn.leftInvOn_invFunOn hz
        have hφ_norm_le : ∀ t : ℝ, 0 ≤ t → ‖φ t‖ ^ 2 ≤ ‖z‖ ^ 2 := fun t ht ↦ by
          let S : ℂ → ℂ := fun w ↦ invf (Complex.exp (-cψ * (t : ℂ)) * f w)
          have hS_diff : DifferentiableOn ℂ S (Metric.ball 0 1) :=
            hinvf_diff.comp (hf.const_mul (Complex.exp (-cψ * (t : ℂ)))) fun _ hw ↦
              hspiral_mem hw t ht
          have hS_maps : MapsTo S (Metric.ball 0 1) (Metric.ball 0 1) := fun _ hw ↦
            Function.invFunOn_mem (hspiral_mem hw t ht)
          have hS0 : S 0 = 0 := by
            dsimp only [S]
            rw [hf_zero, mul_zero]
            have hinv0 := hsp.injOn.leftInvOn_invFunOn h0_mem
            rwa [hf_zero] at hinv0
          have hsch := Complex.norm_le_norm_of_mapsTo_ball hS_diff
            (hS_maps.mono_right ball_subset_closedBall) hS0 (mem_ball_zero_iff.mp hz)
          exact sq_le_sq' (by linarith [norm_nonneg (S z), norm_nonneg z]) hsch
        have hexp0 : Complex.exp (-cψ * ((0 : ℝ) : ℂ)) * f z = f z := by simp
        have hinvf_at : HasDerivAt invf (deriv f z)⁻¹
            (Complex.exp (-cψ * ((0 : ℝ) : ℂ)) * f z) := by
          rw [hexp0]
          exact TauCeti.hasDerivAt_invFunOn hf isOpen_ball hsp.injOn hz
        have hexp_at : HasDerivAt (fun t : ℝ ↦ Complex.exp (-cψ * (t : ℂ)) * f z)
            (-cψ * f z) 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-cψ * (t : ℂ)))
              (Complex.exp (-cψ * ((0 : ℝ) : ℂ)) * (-cψ)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-cψ)).cexp
          exact (h1.mul_const (f z)).congr_deriv (by simp)
        have hφ_at : HasDerivAt φ ((deriv f z)⁻¹ * (-cψ * f z)) 0 := by
          change HasDerivAt (invf ∘ fun t : ℝ ↦ Complex.exp (-cψ * (t : ℂ)) * f z) _ 0
          exact (hinvf_at.scomp (0 : ℝ) hexp_at).congr_deriv (by rw [smul_eq_mul, mul_comm])
        have hnsq_at : HasDerivAt (fun t : ℝ ↦ ‖φ t‖ ^ 2)
            (2 * (starRingEnd ℂ z * ((deriv f z)⁻¹ * (-cψ * f z))).re) 0 := by
          simpa [hφ_zero] using hasDerivAt_norm_sq' hφ_at
        have hderiv_nonpos : 2 * (starRingEnd ℂ z * ((deriv f z)⁻¹ * (-cψ * f z))).re ≤ 0 :=
          le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hnsq_at.hasDerivWithinAt).mono_left
            (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := Ici 0 \ {0}) fun _ ht ↦ ⟨ht.le, ht.ne'⟩))
            (by
              filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
              rw [slope_def_field, sub_zero, hφ_zero]
              exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hφ_norm_le t ht.le)) ht.le)
        have hre_q_nn : 0 ≤ (cψ * (f z / (z * deriv f z))).re := by
          have hzz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
            rw [conj_mul']; push_cast; rfl
          have hrew : starRingEnd ℂ z * ((deriv f z)⁻¹ * (-cψ * f z)) =
              -(((‖z‖ ^ 2 : ℝ) : ℂ) * (cψ * (f z / (z * deriv f z)))) := by
            calc starRingEnd ℂ z * ((deriv f z)⁻¹ * (-cψ * f z))
                = -(starRingEnd ℂ z * z * (cψ * (f z / (z * deriv f z)))) := by
                  field_simp [hz0, hsp.deriv_ne_zero hz]
              _ = -(((‖z‖ ^ 2 : ℝ) : ℂ) * (cψ * (f z / (z * deriv f z)))) := by
                  rw [hzz]
          rw [hrew, neg_re, re_ofReal_mul] at hderiv_nonpos
          have hzsq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
          nlinarith
        have hinv_re : (g z).re = ((cψ * (f z / (z * deriv f z)))⁻¹).re := by
          dsimp only [g, cψ]
          rw [deriv_div_dslope_of_ne_zero hf_zero hz0]
          congr 1
          rw [mul_inv, ← Complex.exp_neg]
          field_simp [hz0, hsp.deriv_ne_zero hz, (hf0 z hz).not.mpr hz0]
        rw [hinv_re]
        exact re_inv_nonneg_of_re_nonneg hre_q_nn
    have hg_car : IsCaratheodoryOnDisc g := isCaratheodoryOnDisc_iff.mpr ⟨hg_diff, hg_nonneg⟩
    rcases hg_car.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
    · exact hpos
    · exfalso
      have h0 := congrArg Complex.re (hb 0 h0_mem)
      rw [show g 0 = Complex.exp (-((ψ : ℂ) * I)) * (deriv f 0 / dslope f 0 0) from rfl,
        deriv_div_dslope_zero hf0', mul_one, hexp_neg_re] at h0
      simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im] at h0
      linarith
  · intro hre
    have hderiv_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0 := fun w hw h0 ↦ by
      have h := hre w hw
      rw [h0, zero_div, mul_zero, zero_re] at h
      exact lt_irrefl 0 h
    let q : ℂ → ℂ := fun w ↦ dslope f 0 w / deriv f w
    have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
      ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hf).div
        (hf.deriv isOpen_ball) hderiv_ne
    have hq_re_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        0 < (Complex.exp ((ψ : ℂ) * I) * q w).re := fun w hw ↦ by
      have heq : Complex.exp ((ψ : ℂ) * I) * q w =
          (Complex.exp (-((ψ : ℂ) * I)) * (deriv f w / dslope f 0 w))⁻¹ := by
        dsimp only [q]
        rw [mul_inv, Complex.exp_neg, inv_inv, inv_div]
      rw [heq]
      exact re_inv_pos_of_re_pos (hre w hw)
    have hv_diff : DifferentiableOn ℂ
        (fun w ↦ -(Complex.exp ((ψ : ℂ) * I) * (f w / deriv f w))) (Metric.ball 0 1) :=
      ((hf.div (hf.deriv isOpen_ball) hderiv_ne).const_mul _).neg
    have hinj : Set.InjOn f (Metric.ball 0 1) := by
      have hcont_d : ContinuousAt (deriv f) 0 :=
        ((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
      have hre0 : 0 < (starRingEnd ℂ (deriv f 0) * deriv f 0).re := by
        have hsq : (starRingEnd ℂ (deriv f 0) * deriv f 0).re = ‖deriv f 0‖ ^ 2 := by
          rw [conj_mul', ← ofReal_pow, ofReal_re]
        rw [hsq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hf0')
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp
        ((Complex.continuous_re.continuousAt.comp
          (hcont_d.const_mul (starRingEnd ℂ (deriv f 0)))).eventually (lt_mem_nhds hre0))
      have hlocal_inj : Set.InjOn f (Metric.ball 0 δ) :=
        (convex_ball (0 : ℂ) δ).injOn_of_re_mul_deriv_pos (starRingEnd ℂ (deriv f 0))
          fun w hw ↦ by simpa using hδ_ball w hw
      intro z₁ hz₁ z₂ hz₂ hfz_eq
      set R : ℝ := (1 + max ‖z₁‖ ‖z₂‖) / 2
      have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
      have hz₂_lt : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
      have hmax_lt : max ‖z₁‖ ‖z₂‖ < 1 := max_lt hz₁_lt hz₂_lt
      have hR0 : 0 ≤ R := by
        have := le_trans (norm_nonneg z₁) (le_max_left ‖z₁‖ ‖z₂‖)
        dsimp only [R]; linarith
      have hR1 : R < 1 := by dsimp only [R]; linarith
      have hz₁R : ‖z₁‖ ≤ R := by dsimp only [R]; linarith [le_max_left ‖z₁‖ ‖z₂‖]
      have hz₂R : ‖z₂‖ ≤ R := by dsimp only [R]; linarith [le_max_right ‖z₁‖ ‖z₂‖]
      obtain ⟨K, hv_lip⟩ := exists_lipschitzOnWith_closedBall_vf hv_diff hR1
      have hcont_re : ContinuousOn
          (fun w ↦ (Complex.exp ((ψ : ℂ) * I) * q w).re) (Metric.closedBall 0 R) :=
        (Complex.continuous_re.comp_continuousOn
          ((hq_diff.continuousOn.mono (closedBall_subset_ball hR1)).const_mul _))
      obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
        ⟨0, mem_closedBall_self hR0⟩ hcont_re
      set cR : ℝ := (Complex.exp ((ψ : ℂ) * I) * q w₀).re
      have hcR_pos : 0 < cR := hq_re_pos w₀ (closedBall_subset_ball hR1 hw₀_mem)
      have hcR : ∀ w ∈ Metric.closedBall (0 : ℂ) R,
          cR ≤ (Complex.exp ((ψ : ℂ) * I) * q w).re := fun w hw ↦ hw₀_min hw
      let v_cut := (fun w ↦ -(Complex.exp ((ψ : ℂ) * I) * (f w / deriv f w))) ∘
        TauCeti.radialRetraction R
      let hv_cut := hv_lip.comp_radialRetraction hR0
      let γ₁ := ODE.globalSolution v_cut hv_cut z₁
      let γ₂ := ODE.globalSolution v_cut hv_cut z₂
      obtain ⟨_, _, hγ₁_dec, _, hγ₁_f⟩ :=
        spiral_ode_spec hf hf_zero hre hR0 hR1 hcR_pos hcR hv_lip hz₁R
      obtain ⟨_, _, hγ₂_dec, _, hγ₂_f⟩ :=
        spiral_ode_spec hf hf_zero hre hR0 hR1 hcR_pos hcR hv_lip hz₂R
      have hlim_exp : Tendsto (fun t : ℝ ↦ Real.exp (-cR * t)) atTop (𝓝 0) := by
        simp_rw [neg_mul]
        exact Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hcR_pos))
      obtain ⟨T, hT_mem⟩ :=
        (hlim_exp.eventually (gt_mem_nhds hδ_pos)).exists_forall_of_atTop
      let T₀ : ℝ := max T 0
      have hT₀_nn : 0 ≤ T₀ := le_max_right T 0
      have hT₀_lt : Real.exp (-cR * T₀) < δ := hT_mem T₀ (le_max_left T 0)
      have hmem₁ : γ₁ T₀ ∈ Metric.ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff]
        calc ‖γ₁ T₀‖ ≤ Real.exp (-cR * T₀) * ‖z₁‖ := hγ₁_dec T₀ hT₀_nn
          _ ≤ Real.exp (-cR * T₀) * 1 := mul_le_mul_of_nonneg_left hz₁_lt.le (Real.exp_pos _).le
          _ < δ := by simpa using hT₀_lt
      have hmem₂ : γ₂ T₀ ∈ Metric.ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff]
        calc ‖γ₂ T₀‖ ≤ Real.exp (-cR * T₀) * ‖z₂‖ := hγ₂_dec T₀ hT₀_nn
          _ ≤ Real.exp (-cR * T₀) * 1 := mul_le_mul_of_nonneg_left hz₂_lt.le (Real.exp_pos _).le
          _ < δ := by simpa using hT₀_lt
      have hγ_eq : γ₁ T₀ = γ₂ T₀ := hlocal_inj hmem₁ hmem₂
        (by rw [hγ₁_f T₀ hT₀_nn, hγ₂_f T₀ hT₀_nn, hfz_eq])
      calc z₁ = γ₁ (T₀ + (-T₀)) := by simp [γ₁]
        _ = ODE.globalSolution v_cut hv_cut (γ₁ T₀) (-T₀) :=
            ODE.globalSolution_add v_cut hv_cut z₁ T₀ (-T₀)
        _ = ODE.globalSolution v_cut hv_cut (γ₂ T₀) (-T₀) := by rw [hγ_eq]
        _ = γ₂ (T₀ + (-T₀)) := (ODE.globalSolution_add v_cut hv_cut z₂ T₀ (-T₀)).symm
        _ = z₂ := by simp [γ₂]
    have hsc_ball : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
      have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
        Convex.contractibleSpace (convex_ball (0 : ℂ) 1) ⟨0, h0_mem⟩
      exact SimplyConnectedSpace.ofContractible _
    refine ⟨hf, hinj, hf_zero,
      TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf hinj,
      (convex_ball (0 : ℂ) 1).isConnected ⟨0, h0_mem⟩ |>.image f hf.continuousOn,
      TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball hsc_ball hf hinj,
      ⟨0, h0_mem, hf_zero⟩, ?_⟩
    rintro w₀ ⟨z, hz, rfl⟩ t ht
    set R : ℝ := (1 + ‖z‖) / 2
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hR0 : 0 ≤ R := by dsimp only [R]; linarith [norm_nonneg z]
    have hR1 : R < 1 := by dsimp only [R]; linarith
    have hzR : ‖z‖ ≤ R := by dsimp only [R]; linarith
    obtain ⟨K, hv_lip⟩ := exists_lipschitzOnWith_closedBall_vf hv_diff hR1
    have hcont_re : ContinuousOn
        (fun w ↦ (Complex.exp ((ψ : ℂ) * I) * q w).re) (Metric.closedBall 0 R) :=
      (Complex.continuous_re.comp_continuousOn
        ((hq_diff.continuousOn.mono (closedBall_subset_ball hR1)).const_mul _))
    obtain ⟨w₁, hw₁_mem, hw₁_min⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
      ⟨0, mem_closedBall_self hR0⟩ hcont_re
    set cR : ℝ := (Complex.exp ((ψ : ℂ) * I) * q w₁).re
    have hcR_pos : 0 < cR := hq_re_pos w₁ (closedBall_subset_ball hR1 hw₁_mem)
    obtain ⟨_, hnorm, _, _, hf_eq⟩ :=
      spiral_ode_spec hf hf_zero hre hR0 hR1 hcR_pos (fun w hw ↦ hw₁_min hw) hv_lip hzR
    refine ⟨_, mem_ball_zero_iff.mpr ((hnorm t ht).trans_lt hz_lt), ?_⟩
    rw [hf_eq t ht, mul_comm]

/-- Punctured-disc form of `Complex.isSpirallikeOnDisc_iff` using `z * deriv f z / f z` away
from `0`. -/
theorem isSpirallikeOnDisc_iff_ne_zero {ψ : ℝ} (hψ : ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0' : deriv f 0 ≠ 0)
    (hf0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 ↔ z = 0) :
    IsSpirallikeOnDisc ψ f ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
        0 < (Complex.exp (-((ψ : ℂ) * I)) * (z * deriv f z / f z)).re := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_zero : f 0 = 0 := (hf0 0 h0_mem).mpr rfl
  have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
  rw [isSpirallikeOnDisc_iff hψ hf hf0' hf0]
  constructor
  · intro h z hz
    rw [← deriv_div_dslope_of_ne_zero hf_zero hz.2]
    exact h z hz.1
  · intro h z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [deriv_div_dslope_zero hf0', mul_one,
        show -((ψ : ℂ) * I) = ((-ψ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      exact hcos_pos
    · rw [deriv_div_dslope_of_ne_zero hf_zero hz0]
      exact h z ⟨hz, hz0⟩

end DiscCharacterization

/-! ### Section 4: Analytic Characterization of Spirallike Functions on the Upper Half-Plane -/

section UHPCharacterization

private lemma uhp_mobius_transfer {β : ℂ} (hβ : 0 < β.im) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) :
    let T : ℂ → ℂ := fun z ↦ (z - β) / (z - starRingEnd ℂ β)
    let Tinv : ℂ → ℂ := fun w ↦ (β - starRingEnd ℂ β * w) / (1 - w)
    let g : ℂ → ℂ := f ∘ Tinv
    DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, Tinv w ∈ upperHalfPlaneSet) ∧
      (∀ z ∈ upperHalfPlaneSet, T z ∈ Metric.ball 0 1) ∧
      (∀ z ∈ upperHalfPlaneSet, Tinv (T z) = z) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, T (Tinv w) = w) ∧
      (g '' Metric.ball 0 1 = f '' upperHalfPlaneSet) ∧
      (deriv g 0 = (β - starRingEnd ℂ β) * deriv f β) ∧
      (∀ z ∈ upperHalfPlaneSet \ {β},
        T z * deriv g (T z) / g (T z) =
          (z - β) * (z - starRingEnd ℂ β) * deriv f z /
            ((2 * β.im : ℝ) * I * f z)) := by
  intro T Tinv g
  let βH : ℍ := ⟨β, hβ⟩
  have hTinv_maps : ∀ w ∈ Metric.ball (0 : ℂ) 1, Tinv w ∈ upperHalfPlaneSet := fun w hw ↦ by
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w : 1 - w ≠ 0 := (isUnit_one_sub_of_norm_lt_one hw_lt).ne_zero
    have hnormSq : Complex.normSq w < 1 := by
      rwa [Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg w)]
    have him : (Tinv w).im = β.im * (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
      dsimp only [Tinv]
      rw [Complex.div_im]
      simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im,
        Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.normSq_apply]
      ring
    change 0 < (Tinv w).im
    rw [him]
    exact div_pos (mul_pos hβ (sub_pos.mpr hnormSq)) (Complex.normSq_pos.mpr h1w)
  have hT_maps : ∀ z ∈ upperHalfPlaneSet, T z ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    have heq : T z = UpperHalfPlane.discCoordinate βH ⟨z, hz⟩ :=
      (UpperHalfPlane.discCoordinate_def βH ⟨z, hz⟩).symm
    rw [heq, mem_ball_zero_iff]
    exact UpperHalfPlane.norm_discCoordinate_lt_one βH ⟨z, hz⟩
  have hTinv_T : ∀ z ∈ upperHalfPlaneSet, Tinv (T z) = z := fun z hz ↦ by
    have hzb : z - starRingEnd ℂ β ≠ 0 := UpperHalfPlane.coe_sub_conj_ne_zero βH ⟨z, hz⟩
    have h1Tz : 1 - T z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hT_maps z hz))).ne_zero
    dsimp only [T, Tinv] at h1Tz ⊢
    rw [div_eq_iff h1Tz]
    have h1 : β - starRingEnd ℂ β * ((z - β) / (z - starRingEnd ℂ β)) =
        z * (1 - (z - β) / (z - starRingEnd ℂ β)) := by
      field_simp [hzb]; ring
    exact h1
  have hT_Tinv : ∀ w ∈ Metric.ball (0 : ℂ) 1, T (Tinv w) = w := fun w hw ↦ by
    have h1w : 1 - w ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hw)).ne_zero
    have hden : Tinv w - starRingEnd ℂ β ≠ 0 :=
      UpperHalfPlane.coe_sub_conj_ne_zero βH ⟨Tinv w, hTinv_maps w hw⟩
    dsimp only [T, Tinv] at hden ⊢
    rw [div_eq_iff hden]
    field_simp [h1w]; ring
  have hTinv_diff : DifferentiableOn ℂ Tinv (Metric.ball 0 1) :=
    (UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm βH).differentiableOn
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.comp hTinv_diff hTinv_maps
  have himg : g '' Metric.ball 0 1 = f '' upperHalfPlaneSet := by
    ext y; simp only [mem_image, g, Function.comp_apply]
    exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨Tinv w, hTinv_maps w hw, h⟩,
      fun ⟨z, hz, h⟩ ↦ ⟨T z, hT_maps z hz, by rw [hTinv_T z hz, h]⟩⟩
  have hTinv_0 : HasDerivAt Tinv (β - starRingEnd ℂ β) 0 := by
    simpa using UpperHalfPlane.hasDerivAt_discCoordinateHomeomorph_symm βH zero_ne_one
  have hf_β : HasDerivAt f (deriv f β) (Tinv 0) := by
    have h0_eq : Tinv 0 = β := by simp [Tinv]
    rw [h0_eq]
    exact (hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hβ)).hasDerivAt
  have hg_0 : deriv g 0 = (β - starRingEnd ℂ β) * deriv f β := by
    have hc : HasDerivAt g (deriv f β * (β - starRingEnd ℂ β)) 0 := hf_β.comp 0 hTinv_0
    rw [hc.deriv, mul_comm]
  refine ⟨hg_diff, hTinv_maps, hT_maps, hTinv_T, hT_Tinv, himg, hg_0, fun z hz ↦ ?_⟩
  have hzb_ne : z - starRingEnd ℂ β ≠ 0 :=
    UpperHalfPlane.coe_sub_conj_ne_zero βH ⟨z, hz.1⟩
  have hTinv_Tz : Tinv (T z) = z := hTinv_T z hz.1
  have hTinv_at : HasDerivAt Tinv ((β - starRingEnd ℂ β) / (1 - T z) ^ 2) (T z) :=
    UpperHalfPlane.hasDerivAt_discCoordinateHomeomorph_symm βH
      (fun h ↦ (mem_ball_zero_iff.mp (hT_maps z hz.1)).ne (by rw [h, norm_one]))
  have hf_at : HasDerivAt f (deriv f z) (Tinv (T z)) := by
    rw [hTinv_Tz]
    exact (hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz.1)).hasDerivAt
  have hg_at : HasDerivAt g (deriv f z * ((β - starRingEnd ℂ β) / (1 - T z) ^ 2)) (T z) :=
    hf_at.comp (T z) hTinv_at
  rw [hg_at.deriv]
  change T z * (deriv f z * ((β - starRingEnd ℂ β) / (1 - T z) ^ 2)) / f (Tinv (T z)) = _
  rw [hTinv_Tz]
  have hβ_sub : β - starRingEnd ℂ β = ((2 * β.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
  have h1Tz_eq : 1 - T z = (β - starRingEnd ℂ β) / (z - starRingEnd ℂ β) := by
    dsimp only [T]; field_simp [hzb_ne]; ring
  rw [h1Tz_eq, ← hβ_sub]
  have hβ_ne : β - starRingEnd ℂ β ≠ 0 := by
    rw [hβ_sub]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) I_ne_zero
  dsimp only [T]
  by_cases hfz : f z = 0
  · simp [hfz]
  · field_simp [hzb_ne, hβ_ne, hfz]

/-- **Analytic characterization of spirallike functions on the upper half-plane.**
For `ψ ∈ (-π / 2, π / 2)`, `0 < β.im`, and `f` holomorphic on `upperHalfPlaneSet` with
`deriv f β ≠ 0` and `f z = 0 ↔ z = β`, `f` is `ψ`-spirallike on `upperHalfPlaneSet` wrt `β`
if and only if `0 < (exp (-ψ * I) * ((z - conj β) * deriv f z / dslope f β z)).im` for all
`z ∈ upperHalfPlaneSet`. -/
theorem isSpirallikeOnUHP_iff {ψ : ℝ} (hψ : ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    {β : ℂ} (hβ : 0 < β.im) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hfβ' : deriv f β ≠ 0)
    (hfβ : ∀ z ∈ upperHalfPlaneSet, f z = 0 ↔ z = β) :
    IsSpirallikeOnUHP ψ β f ↔
      ∀ z ∈ upperHalfPlaneSet,
        0 < (Complex.exp (-((ψ : ℂ) * I)) *
          ((z - starRingEnd ℂ β) * deriv f z / dslope f β z)).im := by
  let T : ℂ → ℂ := fun z ↦ (z - β) / (z - starRingEnd ℂ β)
  let Tinv : ℂ → ℂ := fun w ↦ (β - starRingEnd ℂ β * w) / (1 - w)
  let g : ℂ → ℂ := f ∘ Tinv
  obtain ⟨hg_diff, hTinv_maps', hT_maps', hTinv_T', hT_Tinv', himg, hg_0, hchain⟩ :=
    uhp_mobius_transfer hβ hf
  have hTinv_maps : ∀ w ∈ Metric.ball (0 : ℂ) 1, Tinv w ∈ upperHalfPlaneSet := hTinv_maps'
  have hT_maps : ∀ z ∈ upperHalfPlaneSet, T z ∈ Metric.ball (0 : ℂ) 1 := hT_maps'
  have hTinv_T : ∀ z ∈ upperHalfPlaneSet, Tinv (T z) = z := hTinv_T'
  have hT_Tinv : ∀ w ∈ Metric.ball (0 : ℂ) 1, T (Tinv w) = w := hT_Tinv'
  have hβ_sub : β - starRingEnd ℂ β = ((2 * β.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
  have hβ_sub_ne : β - starRingEnd ℂ β ≠ 0 := by
    rw [hβ_sub]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) I_ne_zero
  have hg0' : deriv g 0 ≠ 0 := by
    rw [hg_0]; exact mul_ne_zero hβ_sub_ne hfβ'
  have hg0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w = 0 ↔ w = 0 := fun w hw ↦ by
    dsimp only [g, Function.comp_apply]
    rw [hfβ (Tinv w) (hTinv_maps w hw)]
    constructor
    · intro h
      have h1 := congrArg T h
      rw [hT_Tinv w hw] at h1
      simpa [T] using h1
    · intro h; subst h; simp [Tinv]
  have hdisc_equiv : IsSpirallikeOnUHP ψ β f ↔ IsSpirallikeOnDisc ψ g := by
    constructor
    · intro hfsp
      refine ⟨hg_diff, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, by simp [g, Tinv, hfsp.map_beta],
        himg ▸ hfsp.isSpirallikeDomain⟩
      have hinv_eq := hfsp.injOn (hTinv_maps w₁ hw₁) (hTinv_maps w₂ hw₂) heq
      rw [← hT_Tinv w₁ hw₁, ← hT_Tinv w₂ hw₂, hinv_eq]
    · intro hgsp
      refine ⟨hβ, hf, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_,
        by have h0 := hgsp.map_zero; dsimp only [g, Function.comp_apply] at h0
           simpa [Tinv] using h0,
        himg ▸ hgsp.isSpirallikeDomain⟩
      have hT_eq := hgsp.injOn (hT_maps z₁ hz₁) (hT_maps z₂ hz₂)
        (by dsimp only [g, Function.comp_apply]; rw [hTinv_T z₁ hz₁, hTinv_T z₂ hz₂, heq])
      rw [← hTinv_T z₁ hz₁, ← hTinv_T z₂ hz₂, hT_eq]
  rw [hdisc_equiv, isSpirallikeOnDisc_iff_ne_zero hψ hg_diff hg0' hg0]
  have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
  have hexp_neg_re : (Complex.exp (-((ψ : ℂ) * I))).re = Real.cos ψ := by
    rw [show -((ψ : ℂ) * I) = ((-ψ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hdslope_of_ne : ∀ z : ℂ, z ≠ β → dslope f β z = f z / (z - β) := fun z hz ↦ by
    rw [dslope_of_ne _ hz, slope_def_field, (hfβ β hβ).mpr rfl, sub_zero]
  have him_eq_re : ∀ z ∈ upperHalfPlaneSet \ {β},
      (Complex.exp (-((ψ : ℂ) * I)) *
        ((z - starRingEnd ℂ β) * deriv f z / dslope f β z)).im =
      (2 * β.im) *
        (Complex.exp (-((ψ : ℂ) * I)) * (T z * deriv g (T z) / g (T z))).re := fun z hz ↦ by
    rw [hchain z hz, hdslope_of_ne z hz.2]
    have hmul_I : ∀ u : ℂ, (u / (((2 * β.im : ℝ) : ℂ) * I)).re = u.im / (2 * β.im) := fun u ↦ by
      rw [Complex.div_re]
      simp only [mul_re, mul_im, ofReal_re, I_re, mul_zero, ofReal_im, I_im, sub_zero,
        mul_one, normSq_mul, normSq_ofReal, normSq_I, mul_one]
      field_simp [(by linarith : 2 * β.im ≠ 0)]; ring
    have hexpr : Complex.exp (-((ψ : ℂ) * I)) *
        ((z - β) * (z - starRingEnd ℂ β) * deriv f z / (((2 * β.im : ℝ) : ℂ) * I * f z)) =
        (Complex.exp (-((ψ : ℂ) * I)) *
          ((z - starRingEnd ℂ β) * deriv f z / (f z / (z - β)))) /
          (((2 * β.im : ℝ) : ℂ) * I) := by
      have hzb : z - β ≠ 0 := sub_ne_zero.mpr hz.2
      have hfz : f z ≠ 0 := fun h0 ↦ hz.2 ((hfβ z hz.1).mp h0)
      have h2β : ((2 * β.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [hzb, hfz, h2β, I_ne_zero]
    rw [hexpr, hmul_I]
    field_simp [(by linarith : 2 * β.im ≠ 0)]
  constructor
  · intro h z hz
    by_cases hzb : z = β
    · subst hzb
      rw [dslope_same, mul_div_cancel_right₀ _ hfβ', hβ_sub]
      simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero, hexp_neg_re]
      exact mul_pos hcos_pos (by linarith)
    · rw [him_eq_re z ⟨hz, hzb⟩]
      have hT_ne : T z ≠ 0 := fun h0 ↦ hzb (by
        have h1 := congrArg Tinv h0
        rw [hTinv_T z hz] at h1
        simpa [Tinv] using h1)
      exact mul_pos (by linarith) (h (T z) ⟨hT_maps z hz, hT_ne⟩)
  · intro h w hw
    let z := Tinv w
    have hz : z ∈ upperHalfPlaneSet := hTinv_maps w hw.1
    have hzb : z ≠ β := fun h0 ↦ hw.2 (by
      have h1 := congrArg T h0
      rw [hT_Tinv w hw.1] at h1
      simpa [T] using h1)
    have hTw : T z = w := hT_Tinv w hw.1
    have him := h z hz
    rw [him_eq_re z ⟨hz, hzb⟩, hTw] at him
    exact (mul_pos_iff_of_pos_left (by linarith : 0 < 2 * β.im)).mp him

/-- Punctured half-plane form of `Complex.isSpirallikeOnUHP_iff`. -/
theorem isSpirallikeOnUHP_iff_ne_beta {ψ : ℝ} (hψ : ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    {β : ℂ} (hβ : 0 < β.im) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hfβ' : deriv f β ≠ 0)
    (hfβ : ∀ z ∈ upperHalfPlaneSet, f z = 0 ↔ z = β) :
    IsSpirallikeOnUHP ψ β f ↔
      ∀ z ∈ upperHalfPlaneSet \ {β},
        0 < (Complex.exp (-((ψ : ℂ) * I)) *
          ((z - β) * (z - starRingEnd ℂ β) * deriv f z / f z)).im := by
  have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
  have hexp_neg_re : (Complex.exp (-((ψ : ℂ) * I))).re = Real.cos ψ := by
    rw [show -((ψ : ℂ) * I) = ((-ψ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hdslope_of_ne : ∀ z : ℂ, z ≠ β →
      (z - starRingEnd ℂ β) * deriv f z / dslope f β z =
        (z - β) * (z - starRingEnd ℂ β) * deriv f z / f z := fun z hzb ↦ by
    rw [dslope_of_ne _ hzb, slope_def_field, (hfβ β hβ).mpr rfl, sub_zero]
    by_cases hfz : f z = 0
    · simp [hfz]
    · field_simp [sub_ne_zero.mpr hzb, hfz]
  rw [isSpirallikeOnUHP_iff hψ hβ hf hfβ' hfβ]
  constructor
  · intro h z hz
    rw [← hdslope_of_ne z hz.2]
    exact h z hz.1
  · intro h z hz
    by_cases hzb : z = β
    · subst hzb
      have hz_sub : z - starRingEnd ℂ z = ((2 * z.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
      rw [dslope_same, mul_div_cancel_right₀ _ hfβ', hz_sub]
      simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero, hexp_neg_re]
      exact mul_pos hcos_pos (by linarith)
    · rw [hdslope_of_ne z hzb]
      exact h z ⟨hz, hzb⟩

end UHPCharacterization

end Complex
