/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MagneticSchrodinger.Diamagnetic
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.MagneticSchrodinger.TransverseGauge
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Magnetic Schrödinger Operators, Kato Diamagnetic Inequality, and Helffer–Sjöstrand Tunneling

Semiclassical magnetic Schrödinger forms $P_\hbar(A, V) = (-i\hbar\nabla - A)^2 + V$, degenerate
Riemannian Agmon metrics $d_E(x, y)$, Kato's semiclassical diamagnetic inequality, $\mathrm{U}(1)$
gauge covariance, the Lithner–Agmon identity and exponential eigenfunction decay, the
Helffer–Sjöstrand symmetric double-well tunneling splitting formula, and two-dimensional Landau
level and quartic double-well witnesses under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace MagneticSchrodinger
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

namespace PaperLib.Analysis.Spectral

/-! ### 1. Semiclassical magnetic covariant gradients, forms, and Agmon distance -/

section SemiclassicalMagneticForms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Real part of the semiclassical magnetic gradient $(\hbar \nabla - i A) u$ at $x$. -/
def semiclassicalMagGradRe (ħ : ℝ) (A : E → E) (u : ComplexW12 μ Ω) (x : E) : E :=
  ħ • ComplexW12.reGrad u x + TauCeti.W1p.value (ComplexW12.imPart u) x • A x

/-- Imaginary part of the semiclassical magnetic gradient $(\hbar \nabla - i A) u$ at $x$. -/
def semiclassicalMagGradIm (ħ : ℝ) (A : E → E) (u : ComplexW12 μ Ω) (x : E) : E :=
  ħ • ComplexW12.imGrad u x - TauCeti.W1p.value (ComplexW12.rePart u) x • A x

/-- Pointwise squared norm $\|(-i\hbar\nabla - A) u(x)\|^2$ on `ComplexW12 μ Ω`. -/
def semiclassicalMagGradNormSq (ħ : ℝ) (A : E → E) (u : ComplexW12 μ Ω) (x : E) : ℝ :=
  ‖semiclassicalMagGradRe ħ A u x‖ ^ 2 + ‖semiclassicalMagGradIm ħ A u x‖ ^ 2

/-- Pointwise Hermitian inner product $\langle (-i\hbar\nabla - A) u(x),
(-i\hbar\nabla - A) v(x)\rangle_{\mathbb{C}}$, conjugate-linear in $u$ and linear in $v$. -/
def semiclassicalMagGradInner (ħ : ℝ) (A : E → E) (u v : ComplexW12 μ Ω) (x : E) : ℂ :=
  ⟨⟪semiclassicalMagGradRe ħ A u x, semiclassicalMagGradRe ħ A v x⟫_ℝ +
      ⟪semiclassicalMagGradIm ħ A u x, semiclassicalMagGradIm ħ A v x⟫_ℝ,
    ⟪semiclassicalMagGradRe ħ A u x, semiclassicalMagGradIm ħ A v x⟫_ℝ -
      ⟪semiclassicalMagGradIm ħ A u x, semiclassicalMagGradRe ħ A v x⟫_ℝ⟩

/-- Semiclassical magnetic Schrödinger quadratic energy functional on `ComplexW12 μ Ω`. -/
def magneticSchrodingerEnergy (ħ : ℝ) (A : E → E) (V : E → ℝ) (u : ComplexW12 μ Ω) : ℝ :=
  ∫ x, semiclassicalMagGradNormSq ħ A u x ∂(μ.restrict Ω) +
    ∫ x, V x * ‖ComplexW12.toLp u x‖ ^ 2 ∂(μ.restrict Ω)

/-- Semiclassical magnetic Schrödinger sesquilinear form on `ComplexW12 μ Ω`. -/
def magneticSchrodingerForm (ħ : ℝ) (A : E → E) (V : E → ℝ) (u v : ComplexW12 μ Ω) : ℂ :=
  ∫ x, semiclassicalMagGradInner ħ A u v x ∂(μ.restrict Ω) +
    ∫ x, (V x : ℂ) * star (ComplexW12.toLp u x) * ComplexW12.toLp v x ∂(μ.restrict Ω)

/-- Definitional unfolding of `semiclassicalMagGradNormSq`. -/
theorem semiclassicalMagGradNormSq_def (ħ : ℝ) (A : E → E) (u : ComplexW12 μ Ω) (x : E) :
    semiclassicalMagGradNormSq ħ A u x =
      ‖semiclassicalMagGradRe ħ A u x‖ ^ 2 + ‖semiclassicalMagGradIm ħ A u x‖ ^ 2 := (rfl)

/-- Definitional unfolding of `magneticSchrodingerEnergy`. -/
theorem magneticSchrodingerEnergy_def (ħ : ℝ) (A : E → E) (V : E → ℝ) (u : ComplexW12 μ Ω) :
    magneticSchrodingerEnergy ħ A V u =
      ∫ x, semiclassicalMagGradNormSq ħ A u x ∂(μ.restrict Ω) +
        ∫ x, V x * ‖ComplexW12.toLp u x‖ ^ 2 ∂(μ.restrict Ω) := (rfl)

/-- Definitional unfolding of `magneticSchrodingerForm`. -/
theorem magneticSchrodingerForm_def (ħ : ℝ) (A : E → E) (V : E → ℝ) (u v : ComplexW12 μ Ω) :
    magneticSchrodingerForm ħ A V u v =
      ∫ x, semiclassicalMagGradInner ħ A u v x ∂(μ.restrict Ω) +
        ∫ x, (V x : ℂ) * star (ComplexW12.toLp u x) * ComplexW12.toLp v x ∂(μ.restrict Ω) := (rfl)

/-- Pointwise nonnegativity of `semiclassicalMagGradNormSq`. -/
@[simp] theorem semiclassicalMagGradNormSq_nonneg (ħ : ℝ) (A : E → E) (u : ComplexW12 μ Ω)
    (x : E) : 0 ≤ semiclassicalMagGradNormSq ħ A u x := by
  rw [semiclassicalMagGradNormSq_def]; positivity

/-- At $\hbar = 1$, `semiclassicalMagGradNormSq` coincides with `magneticGradNormSq`. -/
@[simp, grind =] theorem semiclassicalMagGradNormSq_one (A : E → E) (u : ComplexW12 μ Ω) (x : E) :
    semiclassicalMagGradNormSq 1 A u x = magneticGradNormSq A u x := by
  simp [semiclassicalMagGradNormSq, semiclassicalMagGradRe, semiclassicalMagGradIm,
    magneticGradNormSq_def, magGradRe_def, magGradIm_def]

/-- Rescaling identity relating the $\hbar$-semiclassical magnetic gradient density to the unit
magnetic gradient density at rescaled potential $\hbar^{-1} A$. -/
theorem semiclassicalMagGradNormSq_eq_mul_magneticGradNormSq {ħ : ℝ} (hħ : ħ ≠ 0) (A : E → E)
    (u : ComplexW12 μ Ω) (x : E) :
    semiclassicalMagGradNormSq ħ A u x = ħ ^ 2 * magneticGradNormSq (ħ⁻¹ • A) u x := by
  have hre : semiclassicalMagGradRe ħ A u x = ħ • magGradRe (ħ⁻¹ • A) u x := by
    rw [semiclassicalMagGradRe, magGradRe_def, smul_add, Pi.smul_apply, smul_comm ħ,
      smul_smul ħ, mul_inv_cancel₀ hħ, one_smul]
  have him : semiclassicalMagGradIm ħ A u x = ħ • magGradIm (ħ⁻¹ • A) u x := by
    rw [semiclassicalMagGradIm, magGradIm_def, smul_sub, Pi.smul_apply, smul_comm ħ,
      smul_smul ħ, mul_inv_cancel₀ hħ, one_smul]
  rw [semiclassicalMagGradNormSq_def, magneticGradNormSq_def, hre, him, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← mul_add]

/-- Diagonal evaluation of `semiclassicalMagGradInner` yields `semiclassicalMagGradNormSq`. -/
@[simp, grind =]
theorem semiclassicalMagGradInner_self (ħ : ℝ) (A : E → E) (u : ComplexW12 μ Ω) (x : E) :
    semiclassicalMagGradInner ħ A u u x = (semiclassicalMagGradNormSq ħ A u x : ℂ) := by
  apply Complex.ext <;> simp [semiclassicalMagGradInner, semiclassicalMagGradNormSq, pow_two,
    real_inner_comm]

/-- Conjugate symmetry of `semiclassicalMagGradInner`. -/
theorem semiclassicalMagGradInner_conj_symm (ħ : ℝ) (A : E → E) (u v : ComplexW12 μ Ω) (x : E) :
    star (semiclassicalMagGradInner ħ A u v x) = semiclassicalMagGradInner ħ A v u x := by
  apply Complex.ext <;> simp [semiclassicalMagGradInner, real_inner_comm]

/-- Diagonal evaluation of `magneticSchrodingerForm` recovers `magneticSchrodingerEnergy`. -/
@[simp]
theorem magneticSchrodingerForm_self (ħ : ℝ) (A : E → E) (V : E → ℝ) (u : ComplexW12 μ Ω) :
    magneticSchrodingerForm ħ A V u u = (magneticSchrodingerEnergy ħ A V u : ℂ) := by
  rw [magneticSchrodingerForm_def, magneticSchrodingerEnergy_def]
  have hkin : ∫ x, semiclassicalMagGradInner ħ A u u x ∂(μ.restrict Ω) =
      ((∫ x, semiclassicalMagGradNormSq ħ A u x ∂(μ.restrict Ω) : ℝ) : ℂ) := by
    simp only [semiclassicalMagGradInner_self]; exact integral_ofReal
  have hpot : ∫ x, (V x : ℂ) * star (ComplexW12.toLp u x) * ComplexW12.toLp u x ∂(μ.restrict Ω) =
      ((∫ x, V x * ‖ComplexW12.toLp u x‖ ^ 2 ∂(μ.restrict Ω) : ℝ) : ℂ) := by
    have hpt (x : E) : (V x : ℂ) * star (ComplexW12.toLp u x) * ComplexW12.toLp u x =
        ((V x * ‖ComplexW12.toLp u x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_mul]
    simp_rw [hpt]; exact integral_ofReal
  rw [hkin, hpot, ← Complex.ofReal_add]

/-- Conjugate symmetry of `magneticSchrodingerForm`. -/
theorem magneticSchrodingerForm_conj_symm (ħ : ℝ) (A : E → E) (V : E → ℝ)
    (u v : ComplexW12 μ Ω) :
    star (magneticSchrodingerForm ħ A V u v) = magneticSchrodingerForm ħ A V v u := by
  rw [magneticSchrodingerForm_def, magneticSchrodingerForm_def, star_add]
  congr 1
  · rw [RCLike.star_def, ← integral_conj]
    exact integral_congr_ae (.of_forall fun x ↦ semiclassicalMagGradInner_conj_symm ħ A u v x)
  · rw [RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

end SemiclassicalMagneticForms

section AgmonMetric

/-- Conformal factor $\sqrt{(V(x) - E)_+}$ of the degenerate Riemannian Agmon metric. -/
def agmonConformalFactor {E : Type*} (V : E → ℝ) (energy : ℝ) (x : E) : ℝ :=
  Real.sqrt (max (V x - energy) 0)

/-- Definitional unfolding of `agmonConformalFactor`. -/
theorem agmonConformalFactor_def {E : Type*} (V : E → ℝ) (energy : ℝ) (x : E) :
    agmonConformalFactor V energy x = Real.sqrt (max (V x - energy) 0) := (rfl)

/-- Nonnegativity of `agmonConformalFactor`. -/
@[simp] theorem agmonConformalFactor_nonneg {E : Type*} (V : E → ℝ) (energy : ℝ) (x : E) :
    0 ≤ agmonConformalFactor V energy x := Real.sqrt_nonneg _

/-- Squaring `agmonConformalFactor` recovers $(V(x) - E)_+$. -/
@[simp, grind =] theorem sq_agmonConformalFactor {E : Type*} (V : E → ℝ) (energy : ℝ) (x : E) :
    agmonConformalFactor V energy x ^ 2 = max (V x - energy) 0 := Real.sq_sqrt (le_max_right _ _)

/-- Classical potential well $\{x \in E : V(x) \le E\}$ at energy `energy`. -/
def agmonWell {E : Type*} (V : E → ℝ) (energy : ℝ) : Set E := {x : E | V x ≤ energy}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate for a $C^1$ curve $\gamma : \mathbb{R} \to E$ from $x$ to $y$. -/
def IsAgmonCurve (x y : E) (γ : ℝ → E) : Prop := ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y

/-- Characterization of `IsAgmonCurve`. -/
@[grind =] theorem isAgmonCurve_iff (x y : E) (γ : ℝ → E) :
    IsAgmonCurve x y γ ↔ ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y := Iff.rfl

/-- Affine chord $\gamma_{x, y}(t) = (1 - t) x + t y$ connecting $x$ to $y$. -/
def agmonSegment (x y : E) (t : ℝ) : E := (1 - t) • x + t • y

/-- Left endpoint of `agmonSegment`. -/
@[simp, grind =] theorem agmonSegment_zero (x y : E) : agmonSegment x y 0 = x := by
  simp [agmonSegment]

/-- Right endpoint of `agmonSegment`. -/
@[simp, grind =] theorem agmonSegment_one (x y : E) : agmonSegment x y 1 = y := by
  simp [agmonSegment]

/-- The affine chord `agmonSegment x y` is an admissible $C^1$ Agmon curve from $x$ to $y$. -/
theorem isAgmonCurve_agmonSegment (x y : E) : IsAgmonCurve x y (agmonSegment x y) :=
  ⟨by unfold agmonSegment; fun_prop, agmonSegment_zero x y, agmonSegment_one x y⟩

/-- Velocity of the affine chord `agmonSegment x y` is identically $y - x$. -/
@[simp] theorem deriv_agmonSegment (x y : E) (t : ℝ) : deriv (agmonSegment x y) t = y - x := by
  have hd : HasDerivAt (agmonSegment x y) ((-1 : ℝ) • x + (1 : ℝ) • y) t := by
    unfold agmonSegment
    exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x |>.congr_deriv
      (by simp)).add ((hasDerivAt_id t).smul_const y)
  simpa [sub_eq_add_neg, add_comm] using hd.deriv

/-- Agmon action $\int_0^1 \sqrt{(V(\gamma(t)) - E)_+}\,\|\dot\gamma(t)\|\,dt$ along $\gamma$. -/
def agmonArcLength (V : E → ℝ) (energy : ℝ) (γ : ℝ → E) : ℝ :=
  ∫ t in (0 : ℝ)..1, agmonConformalFactor V energy (γ t) * ‖deriv γ t‖

/-- Definitional unfolding of `agmonArcLength`. -/
theorem agmonArcLength_def (V : E → ℝ) (energy : ℝ) (γ : ℝ → E) :
    agmonArcLength V energy γ =
      ∫ t in (0 : ℝ)..1, agmonConformalFactor V energy (γ t) * ‖deriv γ t‖ := (rfl)

/-- Nonnegativity of `agmonArcLength` along every curve. -/
theorem agmonArcLength_nonneg (V : E → ℝ) (energy : ℝ) (γ : ℝ → E) :
    0 ≤ agmonArcLength V energy γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
    mul_nonneg (agmonConformalFactor_nonneg V energy _) (norm_nonneg _)

/-- Degenerate Riemannian Agmon distance $d_E(x, y)$ with an explicit `BddBelow` guard. -/
def agmonDistance (V : E → ℝ) (energy : ℝ) (x y : E) : ℝ :=
  @ite ℝ (BddBelow {L : ℝ | ∃ γ : ℝ → E, IsAgmonCurve x y γ ∧ L = agmonArcLength V energy γ})
    (Classical.propDecidable _)
    (sInf {L : ℝ | ∃ γ : ℝ → E, IsAgmonCurve x y γ ∧ L = agmonArcLength V energy γ}) 0

/-- Agmon distance $d_E(x, U) = \inf_{y \in \{V \le E\}} d_E(x, y)$ to the classical well. -/
def agmonWellDistance (V : E → ℝ) (energy : ℝ) (x : E) : ℝ :=
  @ite ℝ (BddBelow (agmonDistance V energy x '' agmonWell V energy))
    (Classical.propDecidable _)
    (sInf (agmonDistance V energy x '' agmonWell V energy)) 0

private theorem bddBelow_agmonArcLength_set (V : E → ℝ) (energy : ℝ) (x y : E) :
    BddBelow {L : ℝ | ∃ γ : ℝ → E, IsAgmonCurve x y γ ∧ L = agmonArcLength V energy γ} :=
  ⟨0, by rintro _ ⟨γ, _, rfl⟩; exact agmonArcLength_nonneg V energy γ⟩

/-- Unconditional infimum characterization of `agmonDistance`. -/
theorem agmonDistance_def (V : E → ℝ) (energy : ℝ) (x y : E) :
    agmonDistance V energy x y =
      sInf {L : ℝ | ∃ γ : ℝ → E, IsAgmonCurve x y γ ∧ L = agmonArcLength V energy γ} := by
  classical
  have hb := bddBelow_agmonArcLength_set V energy x y
  unfold agmonDistance; simp only [hb, ↓reduceIte]

/-- The Agmon distance is bounded above by the Agmon arc length of any admissible $C^1$ curve. -/
theorem agmonDistance_le_agmonArcLength (V : E → ℝ) (energy : ℝ) {x y : E} {γ : ℝ → E}
    (hγ : IsAgmonCurve x y γ) :
    agmonDistance V energy x y ≤ agmonArcLength V energy γ := by
  rw [agmonDistance_def]; exact csInf_le (bddBelow_agmonArcLength_set V energy x y) ⟨γ, hγ, rfl⟩

/-- Nonnegativity of `agmonDistance`. -/
@[simp]
theorem agmonDistance_nonneg (V : E → ℝ) (energy : ℝ) (x y : E) :
    0 ≤ agmonDistance V energy x y := by
  rw [agmonDistance_def]
  refine le_csInf ⟨_, ⟨agmonSegment x y, isAgmonCurve_agmonSegment x y, rfl⟩⟩ ?_
  rintro _ ⟨γ, _, rfl⟩; exact agmonArcLength_nonneg V energy γ

/-- Reflexivity of the Agmon pseudometric: $d_E(x, x) = 0$. -/
@[simp]
theorem agmonDistance_self (V : E → ℝ) (energy : ℝ) (x : E) :
    agmonDistance V energy x x = 0 := by
  refine le_antisymm ?_ (agmonDistance_nonneg V energy x x)
  have hc : IsAgmonCurve x x (fun _ : ℝ ↦ x) := ⟨contDiff_const, rfl, rfl⟩
  exact (agmonDistance_le_agmonArcLength V energy hc).trans_eq (by simp [agmonArcLength_def])

/-- Symmetry of the Agmon pseudometric: $d_E(x, y) = d_E(y, x)$. -/
theorem agmonDistance_symm (V : E → ℝ) (energy : ℝ) (x y : E) :
    agmonDistance V energy x y = agmonDistance V energy y x := by
  have hle : ∀ a b : E, agmonDistance V energy a b ≤ agmonDistance V energy b a := fun a b ↦ by
    rw [agmonDistance_def V energy b a]
    refine le_csInf ⟨_, ⟨agmonSegment b a, isAgmonCurve_agmonSegment b a, rfl⟩⟩ ?_
    rintro _ ⟨γ, ⟨hγc, hγ0, hγ1⟩, rfl⟩
    let γrev : ℝ → E := fun t ↦ γ (1 - t)
    have hrev : IsAgmonCurve a b γrev :=
      ⟨hγc.comp (contDiff_const.sub contDiff_id), by simp [γrev, hγ1], by simp [γrev, hγ0]⟩
    refine (agmonDistance_le_agmonArcLength V energy hrev).trans_eq ?_
    rw [agmonArcLength_def, agmonArcLength_def]
    have hder (t : ℝ) : ‖deriv γrev t‖ = ‖deriv γ (1 - t)‖ := by
      have hd1 := (hγc.differentiable one_ne_zero).differentiableAt (x := 1 - t)
      have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv
          (zero_sub 1)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
      have hdc : HasDerivAt γrev ((-1 : ℝ) • deriv γ (1 - t)) t := hd1.hasDerivAt.scomp t hd2
      rw [hdc.deriv, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
    simp_rw [hder]
    simpa [γrev] using intervalIntegral.integral_comp_sub_left
      (fun s ↦ agmonConformalFactor V energy (γ s) * ‖deriv γ s‖) (1 : ℝ) (a := 0) (b := 1)
  exact le_antisymm (hle x y) (hle y x)

/-- Upper bound on `agmonDistance` along the affine chord `agmonSegment x y`. -/
theorem agmonDistance_le_segment (V : E → ℝ) (energy : ℝ) (x y : E) :
    agmonDistance V energy x y ≤
      (∫ t in (0 : ℝ)..1, agmonConformalFactor V energy (agmonSegment x y t)) * ‖y - x‖ := by
  refine (agmonDistance_le_agmonArcLength V energy (isAgmonCurve_agmonSegment x y)).trans_eq ?_
  rw [agmonArcLength_def]; simp_rw [deriv_agmonSegment, intervalIntegral.integral_mul_const]

/-- Nonnegativity of `agmonWellDistance`. -/
theorem agmonWellDistance_nonneg (V : E → ℝ) (energy : ℝ) (x : E) :
    0 ≤ agmonWellDistance V energy x := by
  classical
  unfold agmonWellDistance
  by_cases hbdd : BddBelow (agmonDistance V energy x '' agmonWell V energy)
  · simp only [hbdd, ↓reduceIte]
    rcases Set.eq_empty_or_nonempty (agmonWell V energy) with hemp | hne
    · simp [hemp]
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨y, _, rfl⟩; exact agmonDistance_nonneg V energy x y
  · simp [hbdd]

/-- Inside the classical well $\{V \le E\}$, `agmonWellDistance` vanishes identically. -/
theorem agmonWellDistance_eq_zero_of_le {V : E → ℝ} {energy : ℝ} {x : E} (hx : V x ≤ energy) :
    agmonWellDistance V energy x = 0 := by
  classical
  have hbdd : BddBelow (agmonDistance V energy x '' agmonWell V energy) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact agmonDistance_nonneg V energy x y⟩
  refine le_antisymm ?_ (agmonWellDistance_nonneg V energy x)
  unfold agmonWellDistance; simp only [hbdd, ↓reduceIte]
  exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans_eq (agmonDistance_self V energy x)

end AgmonMetric

/-! ### 2. Kato diamagnetic inequality, $\mathrm{U}(1)$ gauge covariance, and Lithner–Agmon decay -/

section DiamagneticAndAgmonDecay

/-- Semiclassical $\mathrm{U}(1)$ gauge transformation $(\mathcal{U}_\chi u)(x) =
e^{i\chi(x)/\hbar} u(x)$. -/
def gaugeTransformFun {E : Type*} (ħ : ℝ) (χ : E → ℝ) (u : E → ℂ) (x : E) : ℂ :=
  Complex.exp (Complex.I * ((χ x / ħ : ℝ) : ℂ)) * u x

/-- Definitional unfolding of `gaugeTransformFun`. -/
theorem gaugeTransformFun_def {E : Type*} (ħ : ℝ) (χ : E → ℝ) (u : E → ℂ) (x : E) :
    gaugeTransformFun ħ χ u x = Complex.exp (Complex.I * ((χ x / ħ : ℝ) : ℂ)) * u x := (rfl)

/-- Unitarity of `gaugeTransformFun` at every point: $\|(\mathcal{U}_\chi u)(x)\| = \|u(x)\|$. -/
@[simp, grind =]
theorem norm_gaugeTransformFun {E : Type*} (ħ : ℝ) (χ : E → ℝ) (u : E → ℂ) (x : E) :
    ‖gaugeTransformFun ħ χ u x‖ = ‖u x‖ := by
  rw [gaugeTransformFun_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Semiclassical Kato diamagnetic inequality (pointwise a.e.)**:
$\hbar^2 \|\nabla |u|(x)\|^2 \le \|(-i\hbar\nabla - A) u(x)\|^2$ almost everywhere. -/
theorem semiclassical_diamagnetic_ae (ħ : ℝ) (A : E → E) (u : ComplexW12 μ ⊤) :
    ∀ᵐ x ∂μ.restrict (⊤ : Opens E),
      ħ ^ 2 * ‖TauCeti.W1p.gradient (absW12 u) x‖ ^ 2 ≤ semiclassicalMagGradNormSq ħ A u x := by
  by_cases hħ : ħ = 0
  · subst hħ; exact .of_forall fun x ↦ by simp [semiclassicalMagGradNormSq_nonneg]
  · filter_upwards [MagneticSchrodinger.diamagnetic_ae (ħ⁻¹ • A) u] with x hx
    rw [semiclassicalMagGradNormSq_eq_mul_magneticGradNormSq hħ]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg ħ)

/-- **Integrated semiclassical Kato diamagnetic inequality**:
$\mathcal{Q}_{\hbar, 0, V}(|u|) \le \mathcal{Q}_{\hbar, A, V}(u)$. -/
theorem semiclassical_diamagnetic_energy_le (ħ : ℝ) (A : E → E) (V : E → ℝ) (u : ComplexW12 μ ⊤)
    (hkin : Integrable (semiclassicalMagGradNormSq ħ A u) (μ.restrict (⊤ : Opens E))) :
    magneticSchrodingerEnergy ħ 0 V (ComplexW12.ofRealW1p (absW12 u)) ≤
      magneticSchrodingerEnergy ħ A V u := by
  rw [magneticSchrodingerEnergy_def, magneticSchrodingerEnergy_def]
  have him_grad0 : ComplexW12.imGrad (ComplexW12.ofRealW1p (absW12 u)) = 0 := by
    rw [ComplexW12.imGrad_apply, ComplexW12.im_ofRealW1p, ← TauCeti.W1p.gradientL_apply, map_zero]
  have hzero_ae : semiclassicalMagGradNormSq ħ 0 (ComplexW12.ofRealW1p (absW12 u)) =ᵐ[
      μ.restrict (⊤ : Opens E)] fun x ↦ ħ ^ 2 * ‖TauCeti.W1p.gradient (absW12 u) x‖ ^ 2 := by
    filter_upwards [Lp.coeFn_zero E 2 (μ.restrict (⊤ : Opens E))] with x hz
    simp only [semiclassicalMagGradNormSq, semiclassicalMagGradRe, semiclassicalMagGradIm,
      Pi.zero_apply, smul_zero, add_zero, sub_zero, ComplexW12.reGrad_apply,
      ComplexW12.re_ofRealW1p, him_grad0]
    rw [hz, Pi.zero_apply, smul_zero, norm_zero, zero_pow two_ne_zero, add_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hint0 : Integrable (semiclassicalMagGradNormSq ħ 0 (ComplexW12.ofRealW1p (absW12 u)))
      (μ.restrict (⊤ : Opens E)) :=
    ((Lp.memLp (TauCeti.W1p.gradient (absW12 u))).norm.integrable_sq.const_mul (ħ ^ 2)).congr
      hzero_ae.symm
  have hkin_le := integral_mono_ae hint0 hkin <| by
    filter_upwards [hzero_ae, semiclassical_diamagnetic_ae ħ A u] with x hx1 hx2; linarith
  have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p μ ⊤ 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hpot_eq :
      ∫ x, V x * ‖ComplexW12.toLp (ComplexW12.ofRealW1p (absW12 u)) x‖ ^ 2
          ∂(μ.restrict (⊤ : Opens E)) =
        ∫ x, V x * ‖ComplexW12.toLp u x‖ ^ 2 ∂(μ.restrict (⊤ : Opens E)) := by
    refine integral_congr_ae ?_
    filter_upwards [ComplexW12.toLp_apply_ae (ComplexW12.ofRealW1p (absW12 u)),
      W1p_value_absW12_ae u, Lp.coeFn_zero ℝ 2 (μ.restrict (⊤ : Opens E))] with x h1 h2 hz0
    rw [h1, ComplexW12.rePart_apply, ComplexW12.imPart_apply, ComplexW12.re_ofRealW1p,
      ComplexW12.im_ofRealW1p, hv0, hz0, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, h2]
  linarith

/-- Real part of the classical pointwise magnetic gradient $(\hbar\nabla - i A) u(x)$. -/
def smoothMagGradRe (ħ : ℝ) (A : E → E) (u : E → ℂ) (x : E) : E :=
  ħ • ∇ (fun y ↦ (u y).re) x + (u x).im • A x

/-- Imaginary part of the classical pointwise magnetic gradient $(\hbar\nabla - i A) u(x)$. -/
def smoothMagGradIm (ħ : ℝ) (A : E → E) (u : E → ℂ) (x : E) : E :=
  ħ • ∇ (fun y ↦ (u y).im) x - (u x).re • A x

/-- Pointwise squared norm $\|(-i\hbar\nabla - A) u(x)\|^2$ for classical wavefunctions. -/
def smoothMagGradNormSq (ħ : ℝ) (A : E → E) (u : E → ℂ) (x : E) : ℝ :=
  ‖smoothMagGradRe ħ A u x‖ ^ 2 + ‖smoothMagGradIm ħ A u x‖ ^ 2

/-- Pointwise Hermitian inner product $\langle (-i\hbar\nabla - A) u(x),
(-i\hbar\nabla - A) v(x)\rangle_{\mathbb{C}}$, conjugate-linear in $u$ and linear in $v$. -/
def smoothMagGradInner (ħ : ℝ) (A : E → E) (u v : E → ℂ) (x : E) : ℂ :=
  ⟨⟪smoothMagGradRe ħ A u x, smoothMagGradRe ħ A v x⟫_ℝ +
      ⟪smoothMagGradIm ħ A u x, smoothMagGradIm ħ A v x⟫_ℝ,
    ⟪smoothMagGradRe ħ A u x, smoothMagGradIm ħ A v x⟫_ℝ -
      ⟪smoothMagGradIm ħ A u x, smoothMagGradRe ħ A v x⟫_ℝ⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inner_gradient_eq_fderiv [CompleteSpace E] (f : E → ℝ) (x v : E) :
    ⟪∇ f x, v⟫_ℝ = fderiv ℝ f x v := by
  rw [gradient, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
    LinearIsometryEquiv.apply_symm_apply]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_mul_at {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = g x • ∇ f x + f x • ∇ g x := by
  apply ext_inner_right ℝ; intro v
  have hd : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [inner_gradient_eq_fderiv, hd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_eq_fderiv, inner_gradient_eq_fderiv]; ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_comp_real {g : ℝ → ℝ} {f : E → ℝ} {x : E} {g' : ℝ}
    (hg : HasDerivAt g g' (f x)) (hf : DifferentiableAt ℝ f x) :
    ∇ (fun y ↦ g (f y)) x = g' • ∇ f x := by
  apply ext_inner_right ℝ; intro v
  have hd := hg.hasFDerivAt.comp x hf.hasFDerivAt
  rw [inner_gradient_eq_fderiv, show (fun y ↦ g (f y)) = g ∘ f from rfl, hd.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    real_inner_smul_left, inner_gradient_eq_fderiv]; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Exact semiclassical $\mathrm{U}(1)$ gauge covariance**: for $\hbar \ne 0$, shifting
$A \mapsto A + \nabla\chi$ and $u \mapsto e^{i\chi/\hbar} u$ preserves
$\|(-i\hbar\nabla - A) u(x)\|^2$. -/
theorem smoothMagGradNormSq_gaugeTransform {ħ : ℝ} (hħ : ħ ≠ 0) (A : E → E) {χ : E → ℝ}
    {u : E → ℂ} {x : E} (hχ : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x) :
    smoothMagGradNormSq ħ (A + ∇ χ) (gaugeTransformFun ħ χ u) x =
      smoothMagGradNormSq ħ A u x := by
  let θ : E → ℝ := fun y ↦ χ y * ħ⁻¹
  have hθ : DifferentiableAt ℝ θ x := hχ.mul_const ħ⁻¹
  have hgrad_θ : ∇ θ x = ħ⁻¹ • ∇ χ x :=
    gradient_comp_real ((hasDerivAt_id (χ x)).mul_const ħ⁻¹ |>.congr_deriv (one_mul _)) hχ
  have hure : DifferentiableAt ℝ (fun y ↦ (u y).re) x := Complex.reCLM.differentiableAt.comp x hu
  have huim : DifferentiableAt ℝ (fun y ↦ (u y).im) x := Complex.imCLM.differentiableAt.comp x hu
  have hcos_d : DifferentiableAt ℝ (fun y ↦ Real.cos (θ y)) x :=
    (Real.hasDerivAt_cos (θ x)).differentiableAt.comp x hθ
  have hsin_d : DifferentiableAt ℝ (fun y ↦ Real.sin (θ y)) x :=
    (Real.hasDerivAt_sin (θ x)).differentiableAt.comp x hθ
  have hgrad_cos : ∇ (fun y ↦ Real.cos (θ y)) x = (-Real.sin (θ x)) • ∇ θ x :=
    gradient_comp_real (Real.hasDerivAt_cos (θ x)) hθ
  have hgrad_sin : ∇ (fun y ↦ Real.sin (θ y)) x = Real.cos (θ x) • ∇ θ x :=
    gradient_comp_real (Real.hasDerivAt_sin (θ x)) hθ
  have hexp_θ (y : E) : Complex.exp (Complex.I * ((χ y / ħ : ℝ) : ℂ)) =
      (Real.cos (θ y) : ℂ) + (Real.sin (θ y) : ℂ) * Complex.I := by
    rw [show (χ y / ħ : ℝ) = θ y from div_eq_mul_inv (χ y) ħ, mul_comm Complex.I,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hgre_eq : (fun y ↦ (gaugeTransformFun ħ χ u y).re) =
      (fun y ↦ Real.cos (θ y) * (u y).re) - fun y ↦ Real.sin (θ y) * (u y).im := by
    funext y; rw [Pi.sub_apply, gaugeTransformFun_def, hexp_θ]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]; ring
  have hgim_eq : (fun y ↦ (gaugeTransformFun ħ χ u y).im) =
      (fun y ↦ Real.sin (θ y) * (u y).re) + fun y ↦ Real.cos (θ y) * (u y).im := by
    funext y; rw [Pi.add_apply, gaugeTransformFun_def, hexp_θ]
    simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_re]; ring
  set c := Real.cos (θ x); set s := Real.sin (θ x)
  set P := smoothMagGradRe ħ A u x; set Q := smoothMagGradIm ħ A u x
  have hRe_rot : smoothMagGradRe ħ (A + ∇ χ) (gaugeTransformFun ħ χ u) x = c • P - s • Q := by
    unfold smoothMagGradRe
    rw [hgre_eq, TauCeti.gradient_sub (f := fun y ↦ Real.cos (θ y) * (u y).re)
        (g := fun y ↦ Real.sin (θ y) * (u y).im) (hcos_d.mul hure) (hsin_d.mul huim),
      gradient_mul_at hcos_d hure, gradient_mul_at hsin_d huim, hgrad_cos, hgrad_sin, hgrad_θ,
      show (gaugeTransformFun ħ χ u x).im = s * (u x).re + c * (u x).im from congrFun hgim_eq x,
      Pi.add_apply]
    simp only [P, Q, smoothMagGradRe, smoothMagGradIm, smul_add, smul_sub, add_smul,
      smul_smul, neg_mul]
    rw [show ħ * ((u x).re * -(s * ħ⁻¹)) = -(s * (u x).re) by field_simp [hħ],
      show ħ * ((u x).im * (c * ħ⁻¹)) = c * (u x).im by field_simp [hħ]]; module
  have hIm_rot : smoothMagGradIm ħ (A + ∇ χ) (gaugeTransformFun ħ χ u) x = s • P + c • Q := by
    unfold smoothMagGradIm
    rw [hgim_eq, TauCeti.gradient_add (f := fun y ↦ Real.sin (θ y) * (u y).re)
        (g := fun y ↦ Real.cos (θ y) * (u y).im) (hsin_d.mul hure) (hcos_d.mul huim),
      gradient_mul_at hsin_d hure, gradient_mul_at hcos_d huim, hgrad_sin, hgrad_cos, hgrad_θ,
      show (gaugeTransformFun ħ χ u x).re = c * (u x).re - s * (u x).im from congrFun hgre_eq x,
      Pi.add_apply]
    simp only [P, Q, smoothMagGradRe, smoothMagGradIm, smul_add, smul_sub, sub_smul,
      smul_smul, neg_mul]
    rw [show ħ * ((u x).re * (c * ħ⁻¹)) = c * (u x).re by field_simp [hħ],
      show ħ * ((u x).im * -(s * ħ⁻¹)) = -(s * (u x).im) by field_simp [hħ]]; module
  rw [smoothMagGradNormSq, smoothMagGradNormSq, hRe_rot, hIm_rot,
    norm_sub_sq_real, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
    mul_pow, sq_abs]
  linear_combination (‖P‖ ^ 2 + ‖Q‖ ^ 2) * Real.cos_sq_add_sin_sq (θ x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Pointwise Lithner–Agmon polarization identity**: for $\hbar \ne 0$, real phase $\phi$, and
differentiable wavefunction $u : E \to \mathbb{C}$, pairing $v = e^{2\phi/\hbar} u$ against $u$
cancels all magnetic cross-terms. -/
theorem lithner_agmon_pointwise_identity {ħ : ℝ} (hħ : ħ ≠ 0) (A : E → E) {φ : E → ℝ}
    {u : E → ℂ} {x : E} (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    (smoothMagGradInner ħ A (fun y ↦ (Real.exp (2 * φ y / ħ) : ℂ) * u y) u x).re =
      smoothMagGradNormSq ħ A (fun y ↦ (Real.exp (φ y / ħ) : ℂ) * u y) x -
        ‖∇ φ x‖ ^ 2 * Real.exp (2 * φ x / ħ) * ‖u x‖ ^ 2 := by
  have hure : DifferentiableAt ℝ (fun y ↦ (u y).re) x := Complex.reCLM.differentiableAt.comp x hu
  have huim : DifferentiableAt ℝ (fun y ↦ (u y).im) x := Complex.imCLM.differentiableAt.comp x hu
  have hscale (ψ : E → ℝ) (hψ : DifferentiableAt ℝ ψ x) :
      smoothMagGradRe ħ A (fun y ↦ (Real.exp (ψ y / ħ) : ℂ) * u y) x =
        Real.exp (ψ x / ħ) • smoothMagGradRe ħ A u x +
          (Real.exp (ψ x / ħ) * (u x).re) • ∇ ψ x ∧
      smoothMagGradIm ħ A (fun y ↦ (Real.exp (ψ y / ħ) : ℂ) * u y) x =
        Real.exp (ψ x / ħ) • smoothMagGradIm ħ A u x +
          (Real.exp (ψ x / ħ) * (u x).im) • ∇ ψ x := by
    set ep := Real.exp (ψ x / ħ)
    have hexp : DifferentiableAt ℝ (fun y ↦ Real.exp (ψ y / ħ)) x :=
      (Real.hasDerivAt_exp _).differentiableAt.comp x
        (by simpa [div_eq_mul_inv] using hψ.mul_const _)
    have hgrad_e : ∇ (fun y ↦ Real.exp (ψ y / ħ)) x = (ep / ħ) • ∇ ψ x := by
      have hlin : HasDerivAt (fun r : ℝ ↦ r / ħ) (1 / ħ) (ψ x) := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id (ψ x)).mul_const ħ⁻¹
      refine gradient_comp_real (hlin.exp.congr_deriv ?_) hψ
      simp only [ep, div_eq_mul_inv]; ring
    have hre_m (y : E) : ((Real.exp (ψ y / ħ) : ℂ) * u y).re = Real.exp (ψ y / ħ) * (u y).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have him_m (y : E) : ((Real.exp (ψ y / ħ) : ℂ) * u y).im = Real.exp (ψ y / ħ) * (u y).im := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    refine ⟨?_, ?_⟩
    · unfold smoothMagGradRe
      rw [funext hre_m, gradient_mul_at hexp hure, hgrad_e, him_m x]
      simp only [smul_add, smul_smul]
      rw [show ħ * ((u x).re * (ep / ħ)) = ep * (u x).re by field_simp [hħ], mul_comm ħ ep]; abel
    · unfold smoothMagGradIm
      rw [funext him_m, gradient_mul_at hexp huim, hgrad_e, hre_m x]
      simp only [smul_add, smul_sub, smul_smul]
      rw [show ħ * ((u x).im * (ep / ħ)) = ep * (u x).im by field_simp [hħ], mul_comm ħ ep]; abel
  obtain ⟨hwRe_eq, hwIm_eq⟩ := hscale φ hφ
  obtain ⟨hvRe0, hvIm0⟩ := hscale (fun y ↦ 2 * φ y) (hφ.const_mul 2)
  have hgrad2 : ∇ (fun y ↦ 2 * φ y) x = (2 : ℝ) • ∇ φ x :=
    gradient_comp_real (((hasDerivAt_id (φ x)).const_mul 2).congr_deriv (mul_one 2)) hφ
  set e1 := Real.exp (φ x / ħ); set e2 := Real.exp (2 * φ x / ħ)
  have he12 : e1 * e1 = e2 := by simp only [e1, e2, ← Real.exp_add]; congr 1; ring
  rw [hgrad2, smul_smul] at hvRe0 hvIm0
  rw [smoothMagGradInner, smoothMagGradNormSq, hvRe0, hvIm0, hwRe_eq, hwIm_eq,
    norm_add_sq_real, norm_add_sq_real, Complex.sq_norm, Complex.normSq_apply]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm (∇ φ x) (smoothMagGradRe ħ A u x),
    real_inner_comm (∇ φ x) (smoothMagGradIm ħ A u x), ← he12]; ring

private theorem notMem_tsupport_of_zero_imp {α β γ : Type*} [TopologicalSpace α] [Zero β]
    [Zero γ] {f : α → β} {g : α → γ} (hfg : ∀ y, f y = 0 → g y = 0) {x : α}
    (hx : x ∉ tsupport f) : x ∉ tsupport g := fun hm ↦
  hx (closure_mono (Function.support_subset_iff'.mpr fun y hy ↦
    hfg y (Function.notMem_support.mp hy)) hm)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_smoothMagGradRe_Im (ħ : ℝ) {A : E → E} (hA : Continuous A)
    {g : E → ℂ} (hg : ContDiff ℝ 1 g) :
    Continuous (smoothMagGradRe ħ A g) ∧ Continuous (smoothMagGradIm ħ A g) :=
  ⟨(continuous_const.smul ((Complex.reCLM.contDiff.comp hg).continuous_gradient one_ne_zero)).add
      ((Complex.continuous_im.comp hg.continuous).smul hA),
    (continuous_const.smul ((Complex.imCLM.contDiff.comp hg).continuous_gradient one_ne_zero)).sub
      ((Complex.continuous_re.comp hg.continuous).smul hA)⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem smoothMagGrad_eq_zero_of_notMem_tsupport (ħ : ℝ) (A : E → E)
    {g : E → ℂ} {x : E} (hx : x ∉ tsupport g) :
    smoothMagGradRe ħ A g x = 0 ∧ smoothMagGradIm ħ A g x = 0 := by
  have hre := notMem_tsupport_of_zero_imp (g := fun y ↦ (g y).re) (fun _ h ↦ by simp [h]) hx
  have him := notMem_tsupport_of_zero_imp (g := fun y ↦ (g y).im) (fun _ h ↦ by simp [h]) hx
  simp [smoothMagGradRe, smoothMagGradIm, TauCeti.gradient_of_notMem_tsupport hre,
    TauCeti.gradient_of_notMem_tsupport him, image_eq_zero_of_notMem_tsupport hx]

/-- **Integrated Lithner–Agmon identity**: for any $C^1$ compactly supported weak eigenfunction $u$
of $P_\hbar(A, V) u = E_\hbar u$ and any real $C^1$ Agmon weight $\phi$,
$\int_E \bigl(\|(-i\hbar\nabla - A)(e^{\phi/\hbar} u)\|^2 + (V - E_\hbar - \|\nabla\phi\|^2)
e^{2\phi/\hbar} \|u\|^2\bigr)\,d\mu = 0$. -/
theorem lithner_agmon_integral_identity {ħ : ℝ} (hħ : ħ ≠ 0) {A : E → E} (hA : Continuous A)
    {V : E → ℝ} (hV : Continuous V) {E_ħ : ℝ} {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {u : E → ℂ} (hu : ContDiff ℝ 1 u) (husupp : HasCompactSupport u)
    (heig : ∀ v : E → ℂ, ContDiff ℝ 1 v → HasCompactSupport v →
      ∫ x, (smoothMagGradInner ħ A v u x + ((V x - E_ħ : ℝ) : ℂ) * star (v x) * u x) ∂μ = 0) :
    ∫ x, (smoothMagGradNormSq ħ A (fun y ↦ (Real.exp (φ y / ħ) : ℂ) * u y) x +
      (V x - E_ħ - ‖∇ φ x‖ ^ 2) * Real.exp (2 * φ x / ħ) * ‖u x‖ ^ 2) ∂μ = 0 := by
  let v : E → ℂ := fun y ↦ (Real.exp (2 * φ y / ħ) : ℂ) * u y
  have hv_diff : ContDiff ℝ 1 v :=
    (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp ((contDiff_const.mul hφ).div_const ħ))).mul hu
  have h0 : (∫ x, (smoothMagGradInner ħ A v u x +
      ((V x - E_ħ : ℝ) : ℂ) * star (v x) * u x) ∂μ).re = 0 := by
    rw [heig v hv_diff husupp.mul_left, Complex.zero_re]
  have hint_c : Integrable (fun x ↦ smoothMagGradInner ħ A v u x +
      ((V x - E_ħ : ℝ) : ℂ) * star (v x) * u x) μ := by
    obtain ⟨hre1, him1⟩ := continuous_smoothMagGradRe_Im ħ hA hv_diff
    obtain ⟨hre2, him2⟩ := continuous_smoothMagGradRe_Im ħ hA hu
    have hinner : Continuous (fun x ↦ smoothMagGradInner ħ A v u x) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (((continuous_inner.comp (hre1.prodMk hre2)).add
          (continuous_inner.comp (him1.prodMk him2))).prodMk
          ((continuous_inner.comp (hre1.prodMk him2)).sub
            (continuous_inner.comp (him1.prodMk hre2))))
    have hpot : Continuous (fun x ↦ ((V x - E_ħ : ℝ) : ℂ) * star (v x) * u x) :=
      ((Complex.continuous_ofReal.comp (hV.sub continuous_const)).mul
        (continuous_star.comp hv_diff.continuous)).mul hu.continuous
    refine (hinner.add hpot).integrable_of_hasCompactSupport
      (HasCompactSupport.intro husupp fun x hx ↦ ?_)
    obtain ⟨hg1, hg2⟩ := smoothMagGrad_eq_zero_of_notMem_tsupport ħ A hx
    apply Complex.ext <;> simp [smoothMagGradInner, hg1, hg2, image_eq_zero_of_notMem_tsupport hx]
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c] at h0
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans h0
  dsimp only [Complex.reCLM_apply, v]
  rw [Complex.add_re, lithner_agmon_pointwise_identity hħ A
    (hφ.differentiable one_ne_zero).differentiableAt
    (hu.differentiable one_ne_zero).differentiableAt]
  have hpot_re : (((V x - E_ħ : ℝ) : ℂ) * star ((Real.exp (2 * φ x / ħ) : ℂ) * u x) * u x).re =
      (V x - E_ħ) * Real.exp (2 * φ x / ħ) * ‖u x‖ ^ 2 := by
    rw [star_mul, mul_comm (star (u x)), ← mul_assoc, mul_assoc _ (star (u x)) (u x),
      RCLike.star_def, Complex.conj_ofReal, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hpot_re]; ring

/-- **Lithner–Agmon exponential eigenfunction decay bound**: under the Agmon eikonal inequality
$\|\nabla\phi\|^2 \le (1 - \varepsilon)^2 (V - E_0)_+$, any $C^1_c$ weak eigenfunction obeys
$\int e^{2\phi/\hbar}\|u\|^2\,d\mu \le (1 + \frac{B}{\varepsilon(1-\varepsilon)\delta})
e^{2 M_0 / \hbar} \int \|u\|^2\,d\mu$. -/
theorem lithner_agmon_exponential_decay {ħ : ℝ} (hħ : 0 < ħ) {A : E → E} (hA : Continuous A)
    {V : E → ℝ} (hV : Continuous V) {E₀ E_ħ ε δ M₀ B : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hB : 0 ≤ B) (hE_ħ : E_ħ ≤ E₀ + ε * δ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (heik : ∀ x : E, ‖∇ φ x‖ ^ 2 ≤ (1 - ε) ^ 2 * max (V x - E₀) 0)
    (hwell_φ : ∀ x : E, V x ≤ E₀ + δ → φ x ≤ M₀)
    (hwell_B : ∀ x : E, V x ≤ E₀ + δ → E_ħ - V x + ‖∇ φ x‖ ^ 2 ≤ B)
    {u : E → ℂ} (hu : ContDiff ℝ 1 u) (husupp : HasCompactSupport u)
    (heig : ∀ v : E → ℂ, ContDiff ℝ 1 v → HasCompactSupport v →
      ∫ x, (smoothMagGradInner ħ A v u x + ((V x - E_ħ : ℝ) : ℂ) * star (v x) * u x) ∂μ = 0) :
    ∫ x, Real.exp (2 * φ x / ħ) * ‖u x‖ ^ 2 ∂μ ≤
      (1 + B / (ε * (1 - ε) * δ)) * Real.exp (2 * M₀ / ħ) * ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hident := lithner_agmon_integral_identity hħ.ne' hA hV hφ hu husupp heig
  set κ : ℝ := ε * (1 - ε) * δ
  have hκ_pos : 0 < κ := mul_pos (mul_pos hε0 (sub_pos.mpr hε1)) hδ
  let g_u : E → ℝ := fun x ↦ (κ + B) * Real.exp (2 * M₀ / ħ) * ‖u x‖ ^ 2
  let g_ag : E → ℝ := fun x ↦
    smoothMagGradNormSq ħ A (fun y ↦ (Real.exp (φ y / ħ) : ℂ) * u y) x +
      (V x - E_ħ - ‖∇ φ x‖ ^ 2) * Real.exp (2 * φ x / ħ) * ‖u x‖ ^ 2
  have hpt : ∀ x : E, κ * (Real.exp (2 * φ x / ħ) * ‖u x‖ ^ 2) ≤ g_u x + g_ag x := fun x ↦ by
    dsimp only [g_u, g_ag]
    have hkin_nn : 0 ≤ smoothMagGradNormSq ħ A (fun y ↦ (Real.exp (φ y / ħ) : ℂ) * u y) x := by
      unfold smoothMagGradNormSq; positivity
    by_cases hw : V x ≤ E₀ + δ
    · have hexp_le : Real.exp (2 * φ x / ħ) ≤ Real.exp (2 * M₀ / ħ) :=
        Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hħ).mpr (by linarith [hwell_φ x hw]))
      have h1 : (κ + (E_ħ - V x + ‖∇ φ x‖ ^ 2)) * Real.exp (2 * φ x / ħ) * ‖u x‖ ^ 2 ≤
          (κ + B) * Real.exp (2 * M₀ / ħ) * ‖u x‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [hwell_B x hw]) (Real.exp_pos _).le)
          (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (sq_nonneg _))
      linarith
    · push Not at hw
      have heik_x := heik x
      rw [max_eq_left (by linarith : 0 ≤ V x - E₀)] at heik_x
      have hgap : κ ≤ V x - E_ħ - ‖∇ φ x‖ ^ 2 := by
        have h2 := mul_lt_mul_of_pos_left (by linarith : δ < V x - E₀)
          (mul_pos hε0 (by linarith : 0 < 2 - ε))
        have h3 : κ = ε * (2 - ε) * δ - ε * δ := by simp only [κ]; ring
        nlinarith
      have hnn_rhs : 0 ≤ (κ + B) * Real.exp (2 * M₀ / ħ) * ‖u x‖ ^ 2 := by positivity
      have hle_exp : κ * (Real.exp (2 * φ x / ħ) * ‖u x‖ ^ 2) ≤
          (V x - E_ħ - ‖∇ φ x‖ ^ 2) * Real.exp (2 * φ x / ħ) * ‖u x‖ ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hgap (Real.exp_pos _).le) (sq_nonneg _)
      linarith
  have hsupp_sq : HasCompactSupport (fun x ↦ ‖u x‖ ^ 2) :=
    HasCompactSupport.intro husupp fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_u : Integrable (fun x ↦ ‖u x‖ ^ 2) μ :=
    (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport hsupp_sq
  have hint_gu : Integrable g_u μ := hint_u.const_mul ((κ + B) * Real.exp (2 * M₀ / ħ))
  have hint_exp_u : Integrable (fun x ↦ Real.exp (2 * φ x / ħ) * ‖u x‖ ^ 2) μ :=
    ((Real.continuous_exp.comp ((continuous_const.mul hφ.continuous).div_const ħ)).mul
      (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport hsupp_sq.mul_left
  have hint_agmon : Integrable g_ag μ := by
    let w : E → ℂ := fun y ↦ (Real.exp (φ y / ħ) : ℂ) * u y
    have hw_diff : ContDiff ℝ 1 w :=
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (hφ.div_const ħ))).mul hu
    obtain ⟨hc1, hc2⟩ := continuous_smoothMagGradRe_Im ħ hA hw_diff
    have hc_pot : Continuous (fun x ↦
        (V x - E_ħ - ‖∇ φ x‖ ^ 2) * Real.exp (2 * φ x / ħ) * ‖u x‖ ^ 2) :=
      (((hV.sub continuous_const).sub ((hφ.continuous_gradient one_ne_zero).norm.pow 2)).mul
        (Real.continuous_exp.comp ((continuous_const.mul hφ.continuous).div_const ħ))).mul
        (hu.continuous.norm.pow 2)
    refine (((hc1.norm.pow 2).add (hc2.norm.pow 2)).add hc_pot).integrable_of_hasCompactSupport
      (HasCompactSupport.intro husupp fun x hx ↦ ?_)
    have hw_not := notMem_tsupport_of_zero_imp (g := w) (fun _ h ↦ by simp [w, h]) hx
    obtain ⟨hg1, hg2⟩ := smoothMagGrad_eq_zero_of_notMem_tsupport ħ A hw_not
    simp [hg1, hg2, image_eq_zero_of_notMem_tsupport hx]
  have hint_mul := integral_mono (hint_exp_u.const_mul κ) (hint_gu.add hint_agmon) hpt
  rw [integral_const_mul, show ∫ x, (g_u + g_ag) x ∂μ = ∫ x, g_u x ∂μ + ∫ x, g_ag x ∂μ from
    integral_add hint_gu hint_agmon] at hint_mul
  dsimp only [g_u, g_ag] at hint_mul
  rw [integral_const_mul, hident, add_zero] at hint_mul
  refine ((le_div_iff₀' hκ_pos).mpr hint_mul).trans_eq ?_; field_simp [hκ_pos.ne']

end DiamagneticAndAgmonDecay

/-! ### 3. Semiclassical Courant–Fischer eigenvalues & Helffer–Sjöstrand double-well splitting -/

section HelfferSjostrandDoubleWell

/-- Strict positivity of the inter-well Agmon action $S_0 = d_0(x_-, x_+) > 0$ for any continuous
nonnegative double-well potential $V$ whose zero set is $\{x_-, x_+\}$ ($x_- \ne x_+$). -/
theorem agmonDistance_double_well_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → ℝ} (hV_cont : Continuous V) (hV_nn : ∀ x, 0 ≤ V x)
    {xMinus xPlus : E} (hne : xMinus ≠ xPlus) (hzeros : ∀ x, V x = 0 ↔ x = xMinus ∨ x = xPlus) :
    0 < agmonDistance V 0 xMinus xPlus := by
  set d := ‖xPlus - xMinus‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hne.symm
  let A : Set E := closedBall xMinus (3 * d / 4) ∩ (ball xMinus (d / 4))ᶜ
  have hA_comp : IsCompact A :=
    (isCompact_closedBall xMinus (3 * d / 4)).inter_right isOpen_ball.isClosed_compl
  have hx0_mem : xMinus + (1 / 2 : ℝ) • (xPlus - xMinus) ∈ A := by
    refine ⟨?_, ?_⟩ <;> [rw [mem_closedBall]; rw [mem_compl_iff, mem_ball]] <;>
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] <;> linarith
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hA_comp.exists_isMinOn ⟨_, hx0_mem⟩ hV_cont.continuousOn
  have hz₀_ne_m : z₀ ≠ xMinus := fun heq ↦ hz₀_mem.2 (heq ▸ mem_ball_self (by positivity))
  have hz₀_ne_p : z₀ ≠ xPlus := fun heq ↦ by
    have hle : dist z₀ xMinus ≤ 3 * d / 4 := hz₀_mem.1; rw [heq, dist_eq_norm] at hle; linarith
  have hVz₀_pos : 0 < V z₀ :=
    lt_of_le_of_ne (hV_nn z₀) (Ne.symm fun h0 ↦ (hzeros z₀).mp h0 |>.elim hz₀_ne_m hz₀_ne_p)
  set c₀ := Real.sqrt (V z₀)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr hVz₀_pos
  have hlower : c₀ * (d / 2) ≤ agmonDistance V 0 xMinus xPlus := by
    rw [agmonDistance_def]
    refine le_csInf ⟨_, ⟨agmonSegment xMinus xPlus, isAgmonCurve_agmonSegment xMinus xPlus, rfl⟩⟩ ?_
    rintro _ ⟨γ, ⟨hγc, hγ0, hγ1⟩, rfl⟩
    let ρ : ℝ → ℝ := fun t ↦ ‖γ t - xMinus‖
    have hρ_cont : Continuous ρ := (hγc.continuous.sub continuous_const).norm
    have hρ1 : ρ 1 = d := by simp [ρ, hγ1, d]
    let S_exit : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ρ t ≤ d / 4}
    have hS_exit_comp : IsCompact S_exit :=
      isCompact_Icc.inter_right (isClosed_le hρ_cont continuous_const)
    have ht₁_mem : sSup S_exit ∈ S_exit :=
      hS_exit_comp.sSup_mem ⟨0, left_mem_Icc.mpr zero_le_one, by simp [ρ, hγ0]; linarith⟩
    set t₁ : ℝ := sSup S_exit
    let S_hit : Set ℝ := {t ∈ Icc t₁ 1 | 3 * d / 4 ≤ ρ t}
    have hS_hit_comp : IsCompact S_hit :=
      isCompact_Icc.inter_right (isClosed_le continuous_const hρ_cont)
    have ht₂_mem : sInf S_hit ∈ S_hit :=
      hS_hit_comp.sInf_mem ⟨1, ⟨ht₁_mem.1.2, le_rfl⟩, by linarith⟩
    set t₂ : ℝ := sInf S_hit
    have ht₁_le_t₂ : t₁ ≤ t₂ := ht₂_mem.1.1
    have hρ_t₁ : ρ t₁ = d / 4 := by
      refine le_antisymm ht₁_mem.2 ?_; by_contra hlt; push Not at hlt
      have ht₁_lt_1 : t₁ < 1 := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by linarith [heq ▸ hρ1]
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
        ((hρ_cont.tendsto t₁).eventually (gt_mem_nhds hlt))
      let t' := min 1 (t₁ + ε / 2)
      have ht'_gt : t₁ < t' := lt_min ht₁_lt_1 (by linarith)
      have ht'_mem : t' ∈ S_exit := ⟨⟨ht₁_mem.1.1.trans ht'_gt.le, min_le_left _ _⟩,
        (hball (y := t') (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'_gt.le)]
          linarith [min_le_right 1 (t₁ + ε / 2)])).le⟩
      linarith [le_csSup hS_exit_comp.bddAbove ht'_mem]
    have hρ_t₂ : ρ t₂ = 3 * d / 4 := by
      refine le_antisymm ?_ ht₂_mem.2; by_contra hgt; push Not at hgt
      have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₁_le_t₂ fun heq ↦ by linarith [heq ▸ hρ_t₁]
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
        ((hρ_cont.tendsto t₂).eventually (lt_mem_nhds hgt))
      let t' := max t₁ (t₂ - ε / 2)
      have ht'_lt : t' < t₂ := max_lt ht₁_lt_t₂ (by linarith)
      have ht'_mem : t' ∈ S_hit := ⟨⟨le_max_left _ _, ht'_lt.le.trans ht₂_mem.1.2⟩,
        (hball (y := t') (by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht'_lt.le)]
          linarith [le_max_right t₁ (t₂ - ε / 2)])).le⟩
      linarith [csInf_le hS_hit_comp.bddBelow ht'_mem]
    have hA_on : ∀ t ∈ Icc t₁ t₂, γ t ∈ A := fun t ht ↦ by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hρ_t₂.le
        · by_contra hgt; push Not at hgt
          linarith [csInf_le hS_hit_comp.bddBelow ⟨⟨ht.1, hlt.le.trans ht₂_mem.1.2⟩, hgt.le⟩, hlt]
      · rw [mem_compl_iff, mem_ball, dist_eq_norm]; push Not
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · exact hρ_t₁.ge
        · by_contra hlt; push Not at hlt
          linarith [le_csSup hS_exit_comp.bddAbove
            ⟨⟨ht₁_mem.1.1.trans hgt.le, ht.2.trans ht₂_mem.1.2⟩, hlt.le⟩, hgt]
    let f_ag : ℝ → ℝ := fun t ↦ agmonConformalFactor V 0 (γ t) * ‖deriv γ t‖
    have hf_cont : Continuous f_ag :=
      (Real.continuous_sqrt.comp
        (((hV_cont.comp hγc.continuous).sub continuous_const).max continuous_const)).mul
        (hγc.continuous_deriv le_rfl).norm
    have hsub1 : ∫ t in t₁..t₂, f_ag t ≤ agmonArcLength V 0 γ := by
      rw [agmonArcLength_def]
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) 0 t₁)
        (hf_cont.intervalIntegrable (μ := volume) t₁ 1)).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) t₁ t₂)
        (hf_cont.intervalIntegrable (μ := volume) t₂ 1)).symm
      have hnn1 := intervalIntegral.integral_nonneg (μ := volume) ht₁_mem.1.1 fun t _ ↦
        mul_nonneg (agmonConformalFactor_nonneg V 0 (γ t)) (norm_nonneg (deriv γ t))
      have hnn3 := intervalIntegral.integral_nonneg (μ := volume) ht₂_mem.1.2 fun t _ ↦
        mul_nonneg (agmonConformalFactor_nonneg V 0 (γ t)) (norm_nonneg (deriv γ t))
      linarith
    have hsub2 : c₀ * ∫ t in t₁..t₂, ‖deriv γ t‖ ≤ ∫ t in t₁..t₂, f_ag t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht₁_le_t₂
        (((hγc.continuous_deriv le_rfl).norm.const_mul c₀).intervalIntegrable t₁ t₂)
        (hf_cont.intervalIntegrable t₁ t₂) fun t ht ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [agmonConformalFactor_def, sub_zero, max_eq_left (hV_nn (γ t))]
      exact Real.sqrt_le_sqrt (hz₀_min (hA_on t ht))
    have hftc : d / 2 ≤ ∫ t in t₁..t₂, ‖deriv γ t‖ := by
      have hdist : d / 2 ≤ ‖γ t₂ - γ t₁‖ := by
        have htri := norm_sub_norm_le (γ t₂ - xMinus) (γ t₁ - xMinus)
        rw [sub_sub_sub_cancel_right] at htri
        change ρ t₂ - ρ t₁ ≤ ‖γ t₂ - γ t₁‖ at htri; linarith
      have hint_γ := intervalIntegral.integral_deriv_eq_sub
        (fun t _ ↦ (hγc.differentiable one_ne_zero).differentiableAt)
        ((hγc.continuous_deriv le_rfl).intervalIntegrable t₁ t₂)
      calc d / 2 ≤ ‖γ t₂ - γ t₁‖ := hdist
        _ = ‖∫ t in t₁..t₂, deriv γ t‖ := by rw [hint_γ]
        _ ≤ ∫ t in t₁..t₂, ‖deriv γ t‖ := intervalIntegral.norm_integral_le_integral_norm ht₁_le_t₂
    exact (mul_le_mul_of_nonneg_left hftc hc₀_pos.le).trans (hsub2.trans hsub1)
  exact lt_of_lt_of_le (by positivity) hlower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Rayleigh values $\hbar^2 \int \|\nabla u\|^2 + \int V |u|^2$ attained by $L^2$-normalized
vectors $u \in W \subseteq W^{1,2}(E; \mathbb{C})$. -/
def schrodingerRayleighSet (ħ : ℝ) (V : E → ℝ)
    (W : Submodule ℂ (ComplexW12 (volume : Measure E) ⊤)) : Set ℝ :=
  {r : ℝ | ∃ u ∈ W, ‖ComplexW12.toLp u‖ = 1 ∧
    Integrable (fun x ↦ V x * ‖ComplexW12.toLp u x‖ ^ 2) volume ∧
    r = ħ ^ 2 * magneticEnergy 0 u + ∫ x, V x * ‖ComplexW12.toLp u x‖ ^ 2}

/-- Guarded supremum of `schrodingerRayleighSet ħ V W` on a subspace $W$. -/
def schrodingerSubspaceSup (ħ : ℝ) (V : E → ℝ)
    (W : Submodule ℂ (ComplexW12 (volume : Measure E) ⊤)) : ℝ :=
  @ite ℝ (BddAbove (schrodingerRayleighSet ħ V W)) (Classical.propDecidable _)
    (sSup (schrodingerRayleighSet ħ V W)) 0

/-- The $k$-th ($0$-indexed) variational Courant–Fischer eigenvalue $\lambda_{k+1}(\hbar)$ of
$-\hbar^2 \Delta + V$ on $L^2(E; \mathbb{C})$, minimizing over $(k+1)$-dimensional subspaces $W$
contained in the quadratic form domain $\{u \in W^{1,2}(E; \mathbb{C}) : V|u|^2 \in L^1\}$,
guarded with `BddBelow` and `BddAbove`. -/
def semiclassicalSchrodingerEigval (ħ : ℝ) (V : E → ℝ) (k : ℕ) : ℝ :=
  let S : Set ℝ := {M : ℝ | ∃ W : Submodule ℂ (ComplexW12 (volume : Measure E) ⊤),
    Module.finrank ℂ W = k + 1 ∧
    (∀ u ∈ W, Integrable (fun x ↦ V x * ‖ComplexW12.toLp u x‖ ^ 2) volume) ∧
    (schrodingerRayleighSet ħ V W).Nonempty ∧
    BddAbove (schrodingerRayleighSet ħ V W) ∧ M = schrodingerSubspaceSup ħ V W}
  @ite ℝ (BddBelow S) (Classical.propDecidable _) (sInf S) 0

/-- Nonnegativity of `semiclassicalSchrodingerEigval` for nonnegative potentials $V \ge 0$. -/
theorem semiclassicalSchrodingerEigval_nonneg (ħ : ℝ) {V : E → ℝ} (hV : ∀ x, 0 ≤ V x) (k : ℕ) :
    0 ≤ semiclassicalSchrodingerEigval ħ V k := by
  classical
  unfold semiclassicalSchrodingerEigval; dsimp only
  set S : Set ℝ := {M : ℝ | ∃ W : Submodule ℂ (ComplexW12 (volume : Measure E) ⊤),
    Module.finrank ℂ W = k + 1 ∧
    (∀ u ∈ W, Integrable (fun x ↦ V x * ‖ComplexW12.toLp u x‖ ^ 2) volume) ∧
    (schrodingerRayleighSet ħ V W).Nonempty ∧
    BddAbove (schrodingerRayleighSet ħ V W) ∧ M = schrodingerSubspaceSup ħ V W}
  have h0_mem : (0 : ℝ) ∈ lowerBounds S := by
    rintro _ ⟨W, _, _, ⟨r₀, hr₀⟩, hba, rfl⟩
    unfold schrodingerSubspaceSup; simp only [hba, ↓reduceIte]
    have hr₀_mem : r₀ ∈ schrodingerRayleighSet ħ V W := hr₀
    rcases hr₀ with ⟨u, _, _, _, rfl⟩
    have hm_nn : 0 ≤ magneticEnergy 0 u := by
      rw [magneticEnergy_def]; exact integral_nonneg (magneticGradNormSq_nonneg 0 u)
    exact (add_nonneg (mul_nonneg (sq_nonneg ħ) hm_nn)
      (integral_nonneg fun x ↦ mul_nonneg (hV x) (sq_nonneg _))).trans (le_csSup hba hr₀_mem)
  have hbdd : BddBelow S := ⟨0, h0_mem⟩
  simp only [hbdd, ↓reduceIte]
  rcases Set.eq_empty_or_nonempty S with hemp | hne
  · simp [hemp]
  · exact le_csInf hne h0_mem

/-- **Helffer–Sjöstrand Symmetric Double-Well Exponential Tunneling Splitting Formula**:
for a smooth nonnegative confining potential $V : E \to \mathbb{R}$ ($\dim_{\mathbb{R}} E \ge 1$)
symmetric under an isometric involution $\sigma$ exchanging two non-degenerate global minima
$x_- \ne x_+$ joined by a unique transversally non-degenerate minimal Agmon geodesic $\gamma$ of
action $S_0 = d_0(x_-, x_+) > 0$, $\lambda_2(\hbar) - \lambda_1(\hbar) =
\hbar^{1/2}(a_0 + O(\hbar)) e^{-S_0/\hbar}$ ($a_0 > 0$). Citations: Helffer–Sjöstrand, *Comm. PDE*
9(4) (1984), 337–408, Thm. 2.4; Dimassi–Sjöstrand, LMS LNS 268 (1999), Ch. 6. -/
megatheorem helffer_sjostrand_double_well_splitting (hd : 1 ≤ Module.finrank ℝ E)
    (V : E → ℝ) (hV_smooth : ContDiff ℝ ∞ V) (hV_nn : ∀ x, 0 ≤ V x)
    (xMinus xPlus : E) (hne : xMinus ≠ xPlus) (hzeros : ∀ x, V x = 0 ↔ x = xMinus ∨ x = xPlus)
    (σ : E ≃ₗᵢ[ℝ] E) (hσ_inv : ∀ x, σ (σ x) = x) (hV_symm : ∀ x, V (σ x) = V x)
    (hσ_wells : σ xMinus = xPlus) (hconf : ∃ R > 0, ∃ cInf > 0, ∀ x, R ≤ ‖x‖ → cInf ≤ V x)
    (hwell_hess : ∃ cWell > 0, ∀ v : E, cWell * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) xMinus v v)
    (γ : ℝ → E) (hγ_curve : IsAgmonCurve xMinus xPlus γ)
    (hγ_min : agmonArcLength V 0 γ = agmonDistance V 0 xMinus xPlus)
    (hγ_uniq : ∀ z : E,
      agmonDistance V 0 xMinus z + agmonDistance V 0 z xPlus = agmonDistance V 0 xMinus xPlus →
        z ∈ γ '' Icc (0 : ℝ) 1)
    (hγ_reg : deriv γ (1 / 2) ≠ 0 ∧
      ContDiffAt ℝ 2 (fun x ↦ agmonDistance V 0 xMinus x + agmonDistance V 0 x xPlus) (γ (1 / 2)))
    (hγ_trans : ∃ cTr > 0, ∀ v : E, ⟪v, deriv γ (1 / 2)⟫_ℝ = 0 →
      cTr * ‖v‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (fun x ↦ agmonDistance V 0 xMinus x + agmonDistance V 0 x xPlus))
          (γ (1 / 2)) v v) :
    ∃ a₀ > 0, ∃ C ≥ 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
      |(semiclassicalSchrodingerEigval ħ V 1 - semiclassicalSchrodingerEigval ħ V 0) -
        ħ ^ ((1 : ℝ) / 2) * a₀ * Real.exp (-agmonDistance V 0 xMinus xPlus / ħ)| ≤
        C * ħ ^ ((3 : ℝ) / 2) * Real.exp (-agmonDistance V 0 xMinus xPlus / ħ)

private theorem gap_asymptotic_consequences {gap : ℝ → ℝ} {a₀ C S₀ : ℝ} (ha₀ : 0 < a₀)
    (hev : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), |gap ħ - ħ ^ ((1 : ℝ) / 2) * a₀ * Real.exp (-S₀ / ħ)| ≤
      C * ħ ^ ((3 : ℝ) / 2) * Real.exp (-S₀ / ħ)) :
    (∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < gap ħ) ∧
      Tendsto (fun ħ : ℝ ↦ ħ * Real.log (gap ħ)) (𝓝[>] (0 : ℝ)) (𝓝 (-S₀)) := by
  have htend_lin (c : ℝ) : Tendsto (fun ħ : ℝ ↦ c * ħ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc_cont : Continuous (fun ħ : ℝ ↦ c * ħ) := continuous_const.mul continuous_id
    simpa only [mul_zero] using tendsto_nhdsWithin_of_tendsto_nhds (hc_cont.tendsto 0)
  have hsmall := (htend_lin C).eventually (ge_mem_nhds (half_pos ha₀))
  have hbounds : ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
      0 < gap ħ ∧
      (1 / 2 : ℝ) * (ħ * Real.log ħ) + ħ * Real.log (a₀ / 2) - S₀ ≤ ħ * Real.log (gap ħ) ∧
      ħ * Real.log (gap ħ) ≤ (1 / 2 : ℝ) * (ħ * Real.log ħ) + ħ * Real.log (3 * a₀ / 2) - S₀ := by
    filter_upwards [hev, hsmall, self_mem_nhdsWithin] with ħ hħ_est hCħ hħ_pos
    have hħ_gt : 0 < ħ := hħ_pos
    have hr32 : ħ ^ ((3 : ℝ) / 2) = ħ ^ ((1 : ℝ) / 2) * ħ := by
      calc ħ ^ ((3 : ℝ) / 2) = ħ ^ ((1 : ℝ) / 2 + 1) := by norm_num
        _ = ħ ^ ((1 : ℝ) / 2) * ħ ^ (1 : ℝ) := Real.rpow_add hħ_gt _ _
        _ = ħ ^ ((1 : ℝ) / 2) * ħ := by rw [Real.rpow_one]
    rw [hr32] at hħ_est
    have hexp_pos : 0 < Real.exp (-S₀ / ħ) := Real.exp_pos _
    have hsqrt_pos : 0 < ħ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hħ_gt _
    have herr_le : C * (ħ ^ ((1 : ℝ) / 2) * ħ) * Real.exp (-S₀ / ħ) ≤
        ħ ^ ((1 : ℝ) / 2) * (a₀ / 2) * Real.exp (-S₀ / ħ) := by
      rw [show C * (ħ ^ ((1 : ℝ) / 2) * ħ) = ħ ^ ((1 : ℝ) / 2) * (C * ħ) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCħ hsqrt_pos.le) hexp_pos.le
    obtain ⟨h_up, h_lo⟩ := abs_sub_le_iff.mp hħ_est
    have hlo_pos : 0 < ħ ^ ((1 : ℝ) / 2) * (a₀ / 2) * Real.exp (-S₀ / ħ) := by positivity
    have hgap_lo : ħ ^ ((1 : ℝ) / 2) * (a₀ / 2) * Real.exp (-S₀ / ħ) ≤ gap ħ := by linarith
    have hgap_hi : gap ħ ≤ ħ ^ ((1 : ℝ) / 2) * (3 * a₀ / 2) * Real.exp (-S₀ / ħ) := by linarith
    have hgap_pos : 0 < gap ħ := lt_of_lt_of_le hlo_pos hgap_lo
    have hlog_lo := mul_le_mul_of_nonneg_left (Real.log_le_log hlo_pos hgap_lo) hħ_gt.le
    have hlog_hi := mul_le_mul_of_nonneg_left (Real.log_le_log hgap_pos hgap_hi) hħ_gt.le
    have hexp_c (c : ℝ) (hc : 0 < c) :
        ħ * Real.log (ħ ^ ((1 : ℝ) / 2) * c * Real.exp (-S₀ / ħ)) =
          (1 / 2 : ℝ) * (ħ * Real.log ħ) + ħ * Real.log c - S₀ := by
      rw [Real.log_mul (mul_pos hsqrt_pos hc).ne' hexp_pos.ne',
        Real.log_mul hsqrt_pos.ne' hc.ne', Real.log_rpow hħ_gt, Real.log_exp]
      field_simp [hħ_gt.ne']; ring
    rw [hexp_c (a₀ / 2) (half_pos ha₀)] at hlog_lo
    rw [hexp_c (3 * a₀ / 2) (by positivity)] at hlog_hi
    exact ⟨hgap_pos, hlog_lo, hlog_hi⟩
  have hħlog : Tendsto (fun ħ : ℝ ↦ ħ * Real.log ħ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (Real.continuous_sqrt.tendsto 0)).const_mul 2)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ħ ⟨hħ0, hħ1⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hħ0, abs_of_nonpos (Real.log_nonpos hħ0.le hħ1.le),
      ← Real.log_inv]
    have hsq : ħ⁻¹ = Real.sqrt ħ⁻¹ ^ 2 := (Real.sq_sqrt (inv_pos.mpr hħ0).le).symm
    have hlog_le : Real.log ħ⁻¹ ≤ 2 * Real.sqrt ħ⁻¹ := by
      conv_lhs => rw [hsq]
      rw [Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (inv_pos.mpr hħ0))]
    have hs : Real.sqrt ħ ≠ 0 := (Real.sqrt_pos.mpr hħ0).ne'
    have hmul : ħ * (2 * Real.sqrt ħ⁻¹) =
        (Real.sqrt ħ * Real.sqrt ħ) * (2 * (Real.sqrt ħ)⁻¹) := by
      rw [Real.sqrt_inv]; congr 1; exact (Real.mul_self_sqrt hħ0.le).symm
    calc ħ * Real.log ħ⁻¹ ≤ ħ * (2 * Real.sqrt ħ⁻¹) := mul_le_mul_of_nonneg_left hlog_le hħ0.le
      _ = (Real.sqrt ħ * Real.sqrt ħ) * (2 * (Real.sqrt ħ)⁻¹) := hmul
      _ = 2 * Real.sqrt ħ := by field_simp [hs]
  have hlim_c (c : ℝ) :
      Tendsto (fun ħ : ℝ ↦ (1 / 2 : ℝ) * (ħ * Real.log ħ) + ħ * c - S₀)
        (𝓝[>] (0 : ℝ)) (𝓝 (-S₀)) := by
    have h2 : Tendsto (fun ħ : ℝ ↦ ħ * c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_comm] using htend_lin c
    simpa using ((hħlog.const_mul (1 / 2 : ℝ)).add h2).sub tendsto_const_nhds
  exact ⟨hbounds.mono fun _ h ↦ h.1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlim_c (Real.log (a₀ / 2))) (hlim_c (Real.log (3 * a₀ / 2)))
    (hbounds.mono fun _ h ↦ h.2.1) (hbounds.mono fun _ h ↦ h.2.2)⟩

/-- **Strict positivity of the semiclassical double-well gap** (`@[megatheorem_corollary]`). -/
@[megatheorem_corollary]
theorem eventually_double_well_gap_pos (hd : 1 ≤ Module.finrank ℝ E) (V : E → ℝ)
    (hV_smooth : ContDiff ℝ ∞ V) (hV_nn : ∀ x, 0 ≤ V x) (xMinus xPlus : E) (hne : xMinus ≠ xPlus)
    (hzeros : ∀ x, V x = 0 ↔ x = xMinus ∨ x = xPlus) (σ : E ≃ₗᵢ[ℝ] E) (hσ_inv : ∀ x, σ (σ x) = x)
    (hV_symm : ∀ x, V (σ x) = V x) (hσ_wells : σ xMinus = xPlus)
    (hconf : ∃ R > 0, ∃ cInf > 0, ∀ x, R ≤ ‖x‖ → cInf ≤ V x)
    (hwell_hess : ∃ cWell > 0, ∀ v : E, cWell * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) xMinus v v)
    (γ : ℝ → E) (hγ_curve : IsAgmonCurve xMinus xPlus γ)
    (hγ_min : agmonArcLength V 0 γ = agmonDistance V 0 xMinus xPlus)
    (hγ_uniq : ∀ z : E, agmonDistance V 0 xMinus z + agmonDistance V 0 z xPlus =
      agmonDistance V 0 xMinus xPlus → z ∈ γ '' Icc (0 : ℝ) 1)
    (hγ_reg : deriv γ (1 / 2) ≠ 0 ∧
      ContDiffAt ℝ 2 (fun x ↦ agmonDistance V 0 xMinus x + agmonDistance V 0 x xPlus) (γ (1 / 2)))
    (hγ_trans : ∃ cTr > 0, ∀ v : E, ⟪v, deriv γ (1 / 2)⟫_ℝ = 0 → cTr * ‖v‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (fun x ↦ agmonDistance V 0 xMinus x + agmonDistance V 0 x xPlus))
        (γ (1 / 2)) v v) :
    ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
      0 < semiclassicalSchrodingerEigval ħ V 1 - semiclassicalSchrodingerEigval ħ V 0 := by
  obtain ⟨a₀, ha₀, _, _, hev⟩ := helffer_sjostrand_double_well_splitting hd V hV_smooth hV_nn
    xMinus xPlus hne hzeros σ hσ_inv hV_symm hσ_wells hconf hwell_hess γ hγ_curve hγ_min hγ_uniq
    hγ_reg hγ_trans
  exact (gap_asymptotic_consequences ha₀ hev).1

/-- **Logarithmic WKB tunneling rate** (`@[megatheorem_corollary]`):
$\lim_{\hbar \to 0^+} \hbar \log(\lambda_2(\hbar) - \lambda_1(\hbar)) = -d_0(x_-, x_+)$. -/
@[megatheorem_corollary]
theorem tendsto_log_double_well_gap_mul_eq_neg_agmonDistance (hd : 1 ≤ Module.finrank ℝ E)
    (V : E → ℝ) (hV_smooth : ContDiff ℝ ∞ V) (hV_nn : ∀ x, 0 ≤ V x) (xMinus xPlus : E)
    (hne : xMinus ≠ xPlus) (hzeros : ∀ x, V x = 0 ↔ x = xMinus ∨ x = xPlus) (σ : E ≃ₗᵢ[ℝ] E)
    (hσ_inv : ∀ x, σ (σ x) = x) (hV_symm : ∀ x, V (σ x) = V x) (hσ_wells : σ xMinus = xPlus)
    (hconf : ∃ R > 0, ∃ cInf > 0, ∀ x, R ≤ ‖x‖ → cInf ≤ V x)
    (hwell_hess : ∃ cWell > 0, ∀ v : E, cWell * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) xMinus v v)
    (γ : ℝ → E) (hγ_curve : IsAgmonCurve xMinus xPlus γ)
    (hγ_min : agmonArcLength V 0 γ = agmonDistance V 0 xMinus xPlus)
    (hγ_uniq : ∀ z : E, agmonDistance V 0 xMinus z + agmonDistance V 0 z xPlus =
      agmonDistance V 0 xMinus xPlus → z ∈ γ '' Icc (0 : ℝ) 1)
    (hγ_reg : deriv γ (1 / 2) ≠ 0 ∧
      ContDiffAt ℝ 2 (fun x ↦ agmonDistance V 0 xMinus x + agmonDistance V 0 x xPlus) (γ (1 / 2)))
    (hγ_trans : ∃ cTr > 0, ∀ v : E, ⟪v, deriv γ (1 / 2)⟫_ℝ = 0 → cTr * ‖v‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (fun x ↦ agmonDistance V 0 xMinus x + agmonDistance V 0 x xPlus))
        (γ (1 / 2)) v v) :
    Tendsto (fun ħ : ℝ ↦
      ħ * Real.log (semiclassicalSchrodingerEigval ħ V 1 - semiclassicalSchrodingerEigval ħ V 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (-agmonDistance V 0 xMinus xPlus)) := by
  obtain ⟨a₀, ha₀, _, _, hev⟩ := helffer_sjostrand_double_well_splitting hd V hV_smooth hV_nn
    xMinus xPlus hne hzeros σ hσ_inv hV_symm hσ_wells hconf hwell_hess γ hγ_curve hγ_min hγ_uniq
    hγ_reg hγ_trans
  exact (gap_asymptotic_consequences ha₀ hev).2

end HelfferSjostrandDoubleWell

/-! ### 4. Two-dimensional Landau levels, quartic Agmon action, and sharpness witnesses -/

section LandauAndQuarticWitnesses

/-- Symmetric-gauge vector potential $A_B(x, y) = \frac{B}{2}(-y, x)$ on $\mathbb{R}^2$. -/
def landauVectorPotential (B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (B / 2) • MagneticSchrodinger.rotVec x

/-- Landau magnetic annihilation operator $a_B u = (\Pi_x + i \Pi_y) u$ on $\mathbb{R}^2$. -/
def landauAnnihilationOp (B : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let G := smoothMagGradRe 1 (landauVectorPotential B) u x
  let H := smoothMagGradIm 1 (landauVectorPotential B) u x
  ⟨H 0 + G 1, H 1 - G 0⟩

/-- Gaussian Landau ground state $u_0(x, y) = e^{-B(x^2 + y^2)/4}$ on $\mathbb{R}^2$. -/
def landauGroundState (B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((Real.exp (-B * ‖x‖ ^ 2 / 4) : ℝ) : ℂ)

private def rotCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (-(1 : ℝ)) • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1)

private theorem rotCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rotCLM x = MagneticSchrodinger.rotVec x := by
  ext i
  fin_cases i <;>
    simp [rotCLM, MagneticSchrodinger.rotVec_apply_zero, MagneticSchrodinger.rotVec_apply_one]

private theorem inner_rotVec_right (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, MagneticSchrodinger.rotVec w⟫_ℝ = v 1 * w 0 - v 0 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [MagneticSchrodinger.rotVec_apply_zero, MagneticSchrodinger.rotVec_apply_one]
  ring

private theorem norm_rotVec_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖MagneticSchrodinger.rotVec x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    MagneticSchrodinger.rotVec_apply_zero, MagneticSchrodinger.rotVec_apply_one]
  simp only [Real.norm_eq_abs, norm_neg, sq_abs]
  ring

private theorem integral_inner_gradient_id_testFunction
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ∫ z : EuclideanSpace ℝ (Fin 2), ⟪∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) z, z⟫_ℝ =
      -2 * ∫ z : EuclideanSpace ℝ (Fin 2), (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) z := by
  have hwid : TauCeti.HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    have hfd : fderiv ℝ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := funext fun _ ↦ fderiv_fun_id
    exact (TauCeti.hasWeakFDerivOn_of_differentiableOn
      (by rw [hfd]; exact continuous_const.locallyIntegrable.locallyIntegrableOn _)
      fun _ _ ↦ differentiableAt_id).congr_ae_deriv (ae_of_all _ fun _ ↦ fderiv_fun_id)
  have hibp := hwid.integral_inner_gradient_eq_neg_integral_smul_trace ψ
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  simp only [id_eq, htr, smul_eq_mul, integral_mul_const] at hibp; linarith

/-- **Landau ladder-operator energy identity on $\mathbb{R}^2$**: for every $B \in \mathbb{R}$ and
every compactly supported smooth wavefunction $u : \mathbb{R}^2 \to \mathbb{C}$,
$\int_{\mathbb{R}^2} \|(-i\nabla - A_B) u\|^2\,dz = \int_{\mathbb{R}^2} \|a_B u\|^2\,dz +
B \int_{\mathbb{R}^2} \|u\|^2\,dz$. -/
theorem landau_ladder_integral_identity (B : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ ∞ u) (husupp : HasCompactSupport u) :
    ∫ z : EuclideanSpace ℝ (Fin 2), smoothMagGradNormSq 1 (landauVectorPotential B) u z =
      (∫ z : EuclideanSpace ℝ (Fin 2), ‖landauAnnihilationOp B u z‖ ^ 2) +
        B * ∫ z : EuclideanSpace ℝ (Fin 2), ‖u z‖ ^ 2 := by
  let a : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (u z).re
  let b : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (u z).im
  have ha : ContDiff ℝ ∞ a := Complex.reCLM.contDiff.comp hu
  have hb : ContDiff ℝ ∞ b := Complex.imCLM.contDiff.comp hu
  have ha_supp : HasCompactSupport a := husupp.comp_left Complex.zero_re
  have hb_supp : HasCompactSupport b := husupp.comp_left Complex.zero_im
  let φ_a : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) := ⟨a, ha, ha_supp, subset_univ _⟩
  let φ_sq : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    ⟨fun z ↦ a z ^ 2 + b z ^ 2, (ha.pow 2).add (hb.pow 2),
      (ha_supp.comp_left (zero_pow two_ne_zero)).add (hb_supp.comp_left (zero_pow two_ne_zero)),
      subset_univ _⟩
  have hgrad_sq : ∀ z : EuclideanSpace ℝ (Fin 2),
      ∇ (φ_sq : EuclideanSpace ℝ (Fin 2) → ℝ) z =
        (2 * a z) • ∇ a z + (2 * b z) • ∇ b z := fun z ↦ by
    have hda := ha.differentiable (by simp) z
    have hdb := hb.differentiable (by simp) z
    have hsq_eq : (φ_sq : EuclideanSpace ℝ (Fin 2) → ℝ) =
        (fun w ↦ a w * a w) + fun w ↦ b w * b w := by funext w; simp [φ_sq, sq]
    rw [hsq_eq, TauCeti.gradient_add (f := fun w ↦ a w * a w) (g := fun w ↦ b w * b w)
      (hda.mul hda) (hdb.mul hdb), gradient_mul_at hda hda, gradient_mul_at hdb hdb]; module
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖landauAnnihilationOp B u z‖ ^ 2 =
        smoothMagGradNormSq 1 (landauVectorPotential B) u z +
          2 * ⟪∇ a z, rotCLM (∇ b z)⟫_ℝ +
          (B / 2) * ⟪∇ (φ_sq : EuclideanSpace ℝ (Fin 2) → ℝ) z, z⟫_ℝ := fun z ↦ by
    set G := smoothMagGradRe 1 (landauVectorPotential B) u z
    set H := smoothMagGradIm 1 (landauVectorPotential B) u z
    have hann : ‖landauAnnihilationOp B u z‖ ^ 2 =
        ‖G‖ ^ 2 + ‖H‖ ^ 2 + 2 * ⟪G, MagneticSchrodinger.rotVec H⟫_ℝ := by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, inner_rotVec_right]
      simp [landauAnnihilationOp, G, H, Real.norm_eq_abs, pow_two]; ring
    have hH_eq : H = ∇ b z - a z • ((B / 2) • MagneticSchrodinger.rotVec z) := by
      simp [H, smoothMagGradIm, landauVectorPotential, a, b]
    have hrotH : MagneticSchrodinger.rotVec H =
        MagneticSchrodinger.rotVec (∇ b z) + ((B / 2) * a z) • z := by
      rw [← rotCLM_apply, hH_eq, map_sub, map_smul, map_smul, rotCLM_apply, rotCLM_apply,
        MagneticSchrodinger.rotVec_rotVec, smul_neg, smul_neg, sub_neg_eq_add, smul_smul,
        mul_comm (a z)]
    have hcross : ⟪G, MagneticSchrodinger.rotVec H⟫_ℝ =
        ⟪∇ a z, rotCLM (∇ b z)⟫_ℝ +
          (B / 4) * ⟪∇ (φ_sq : EuclideanSpace ℝ (Fin 2) → ℝ) z, z⟫_ℝ := by
      rw [hrotH, rotCLM_apply, hgrad_sq]
      simp only [G, smoothMagGradRe, one_smul, landauVectorPotential, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right]
      have horth : ⟪MagneticSchrodinger.rotVec z, z⟫_ℝ = 0 := by
        rw [real_inner_comm, inner_rotVec_right]; ring
      have hiso : ⟪MagneticSchrodinger.rotVec z, MagneticSchrodinger.rotVec (∇ b z)⟫_ℝ =
          ⟪z, ∇ b z⟫_ℝ := by
        rw [inner_rotVec_right, PiLp.inner_apply, Fin.sum_univ_two]
        simp [MagneticSchrodinger.rotVec_apply_zero, MagneticSchrodinger.rotVec_apply_one]
        ring
      rw [horth, hiso, real_inner_comm z (∇ b z)]; ring
    rw [hann, smoothMagGradNormSq, hcross]; ring
  let F_rot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ rotCLM (∇ b z)
  have hgb_c1 : ContDiff ℝ 1 (∇ b) := hb.gradient_right (m := 1) (by simp)
  have hF_c1 : ContDiff ℝ 1 F_rot := rotCLM.contDiff.comp hgb_c1
  have hwF : TauCeti.HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤
      F_rot (fderiv ℝ F_rot) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hF_c1.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      fun z _ ↦ hF_c1.differentiable one_ne_zero z
  have hrot_int_zero : ∫ z : EuclideanSpace ℝ (Fin 2), ⟪∇ a z, rotCLM (∇ b z)⟫_ℝ = 0 := by
    have hibp := hwF.integral_inner_gradient_eq_neg_integral_smul_trace φ_a
    have htr_zero : ∀ z : EuclideanSpace ℝ (Fin 2),
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F_rot z) = 0 := fun z ↦ by
      have hH_fd : HasFDerivAt (∇ b) (fderiv ℝ (∇ b) z) z :=
        (hgb_c1.differentiable one_ne_zero z).hasFDerivAt
      have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
        (.of_forall fun y ↦ hb.differentiable (by simp) y) hH_fd
      have hcomp : fderiv ℝ F_rot z = rotCLM.comp (fderiv ℝ (∇ b) z) :=
        (rotCLM.hasFDerivAt.comp z hH_fd).fderiv
      rw [hcomp, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ),
        Fin.sum_univ_two]
      set H := fderiv ℝ (∇ b) z
      let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
      let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
      have he0 : ⟪e0, rotCLM (H e0)⟫_ℝ = -⟪H e0, e1⟫_ℝ := by
        rw [rotCLM_apply, inner_rotVec_right, PiLp.inner_apply, Fin.sum_univ_two]
        simp [e0, e1, EuclideanSpace.basisFun_apply]
      have he1 : ⟪e1, rotCLM (H e1)⟫_ℝ = ⟪e0, H e1⟫_ℝ := by
        rw [rotCLM_apply, inner_rotVec_right, PiLp.inner_apply, Fin.sum_univ_two]
        simp [e0, e1, EuclideanSpace.basisFun_apply]
      have hs : ⟪H e0, e1⟫_ℝ = ⟪e0, H e1⟫_ℝ := hsymm e0 e1
      change ⟪e0, rotCLM (H e0)⟫_ℝ + ⟪e1, rotCLM (H e1)⟫_ℝ = 0
      linarith [he0, he1, hs]
    simpa [φ_a, F_rot, htr_zero] using hibp
  have hA_cont : Continuous (landauVectorPotential B) :=
    ((continuous_const (y := B / 2)).smul rotCLM.continuous).congr fun z ↦ by
      simp [landauVectorPotential, rotCLM_apply]
  obtain ⟨hcG, hcH⟩ := continuous_smoothMagGradRe_Im 1 hA_cont (hu.of_le (by simp))
  have hint_kin : Integrable (smoothMagGradNormSq 1 (landauVectorPotential B) u) volume :=
    ((hcG.norm.pow 2).add (hcH.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro husupp fun z hz ↦ by
        obtain ⟨h1, h2⟩ := smoothMagGrad_eq_zero_of_notMem_tsupport 1 (landauVectorPotential B) hz
        simp [h1, h2])
  have hint_rot : Integrable (fun z ↦ 2 * ⟪∇ a z, rotCLM (∇ b z)⟫_ℝ) volume :=
    (continuous_const.mul (continuous_inner.comp
      ((ha.continuous_gradient (by simp)).prodMk hF_c1.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro ha_supp fun z hz ↦ by simp [TauCeti.gradient_of_notMem_tsupport hz])
  have hint_id : Integrable (fun z ↦ (B / 2) * ⟪∇ (φ_sq : _ → ℝ) z, z⟫_ℝ) volume :=
    (continuous_const.mul (continuous_inner.comp
      ((φ_sq.contDiff.continuous_gradient (by simp)).prodMk
        continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro φ_sq.hasCompactSupport fun z hz ↦ by
        simp [TauCeti.gradient_of_notMem_tsupport hz])
  have hint_ann_eq : ∫ z, ‖landauAnnihilationOp B u z‖ ^ 2 =
      (∫ z, smoothMagGradNormSq 1 (landauVectorPotential B) u z) +
        (∫ z, 2 * ⟪∇ a z, rotCLM (∇ b z)⟫_ℝ) + ∫ z, (B / 2) * ⟪∇ (φ_sq : _ → ℝ) z, z⟫_ℝ := by
    simp_rw [hpt]
    exact (integral_add (hint_kin.add hint_rot) hint_id).trans
      (congrArg (· + _) (integral_add hint_kin hint_rot))
  have hnorm_u : (fun z ↦ (φ_sq : _ → ℝ) z) = fun z ↦ ‖u z‖ ^ 2 := by
    funext z; rw [Complex.sq_norm, Complex.normSq_apply]; simp [φ_sq, a, b, pow_two]
  rw [integral_const_mul, hrot_int_zero, mul_zero, add_zero, integral_const_mul,
    integral_inner_gradient_id_testFunction φ_sq, hnorm_u] at hint_ann_eq
  linarith

private def pairToEuclid2 : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem integral_norm_sq_mul_rexp_plane {c : ℝ} (hc : 0 < c) :
    ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 * Real.exp (-c * ‖z‖ ^ 2) = Real.pi / c ^ 2 := by
  have hmp : MeasurePreserving pairToEuclid2 volume volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm).comp
      (volume_preserving_finTwoArrow ℝ).symm
  rw [← hmp.integral_comp pairToEuclid2.measurableEmbedding]
  have hfn : (fun p : ℝ × ℝ ↦ ‖pairToEuclid2 p‖ ^ 2 * Real.exp (-c * ‖pairToEuclid2 p‖ ^ 2)) =
      fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) * Real.exp (-c * (p.1 ^ 2 + p.2 ^ 2)) := by
    funext ⟨x, y⟩; have hp : pairToEuclid2 (x, y) = WithLp.toLp 2 ![x, y] := by
      ext i; fin_cases i <;> rfl
    rw [hp, show ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x ^ 2 + y ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]]
  change ∫ p : ℝ × ℝ, ‖pairToEuclid2 p‖ ^ 2 * Real.exp (-c * ‖pairToEuclid2 p‖ ^ 2) = _
  rw [hfn, ← integral_comp_polarCoord_symm]
  have hpol : ∀ p ∈ polarCoord.target, p.1 • (((polarCoord.symm p).1 ^ 2 +
      (polarCoord.symm p).2 ^ 2) * Real.exp (-c * ((polarCoord.symm p).1 ^ 2 +
        (polarCoord.symm p).2 ^ 2))) = (p.1 ^ 3 * Real.exp (-c * p.1 ^ 2)) * (1 : ℝ) := fun p _ ↦ by
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 by
      linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2]; ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpol,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod_mul (fun r : ℝ ↦ r ^ 3 * Real.exp (-c * r ^ 2)) (fun _ : ℝ ↦ (1 : ℝ))]
  have hθ : ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
  have hr : ∫ r in Ioi (0 : ℝ), r ^ 3 * Real.exp (-c * r ^ 2) = 1 / (2 * c ^ 2) := by
    have hsub := integral_comp_rpow_Ioi_of_pos
      (g := fun u : ℝ ↦ u ^ (2 - 1 : ℝ) * Real.exp (-(c * u))) zero_lt_two
    have hlhs : ∫ x in Ioi (0 : ℝ), (2 * x ^ (2 - 1 : ℝ)) •
        ((x ^ (2 : ℝ)) ^ (2 - 1 : ℝ) * Real.exp (-(c * x ^ (2 : ℝ)))) =
        2 * ∫ r in Ioi (0 : ℝ), r ^ 3 * Real.exp (-c * r ^ 2) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      simp only [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
      rw [show -(c * r ^ 2) = -c * r ^ 2 by ring]; ring
    rw [hlhs, Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_two hc, Real.Gamma_two] at hsub
    calc ∫ r in Ioi (0 : ℝ), r ^ 3 * Real.exp (-c * r ^ 2)
        = ((1 / c) ^ (2 : ℝ) * 1) / 2 := by linarith
      _ = 1 / (2 * c ^ 2) := by rw [Real.rpow_two]; field_simp [hc.ne']
  rw [hr, hθ]; field_simp [hc.ne']

/-- **Non-degenerate two-dimensional Landau-level witness**: for uniform magnetic field $B > 0$ on
$\mathbb{R}^2$, (1) $B \int \|u\|^2 \le \int \|(-i\nabla - A_B) u\|^2$ for all $u \in C^\infty_c$,
(2) $u_0(z) = e^{-B\|z\|^2/4}$ satisfies $a_B u_0 = 0$, $\int \|u_0\|^2 = 2\pi / B$, and
$\int \|(-i\nabla - A_B) u_0\|^2 = B \int \|u_0\|^2$, while (3) at $B = 0$ the free Rayleigh
quotient of $u_\alpha$ equals $\alpha / 2 \to 0^+$. -/
theorem landau_level_diamagnetic_groundState {B : ℝ} (hB : 0 < B) :
    (∀ u : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
      B * ∫ z, ‖u z‖ ^ 2 ≤
        ∫ z, smoothMagGradNormSq 1 (landauVectorPotential B) u z) ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), landauAnnihilationOp B (landauGroundState B) z = 0) ∧
    (∫ z : EuclideanSpace ℝ (Fin 2), ‖landauGroundState B z‖ ^ 2 = 2 * Real.pi / B) ∧
    (∫ z : EuclideanSpace ℝ (Fin 2),
      smoothMagGradNormSq 1 (landauVectorPotential B) (landauGroundState B) z =
        B * ∫ z : EuclideanSpace ℝ (Fin 2), ‖landauGroundState B z‖ ^ 2) ∧
    (∀ α > 0,
      ∫ z : EuclideanSpace ℝ (Fin 2), smoothMagGradNormSq 1 0 (landauGroundState α) z =
        (α / 2) * ∫ z : EuclideanSpace ℝ (Fin 2), ‖landauGroundState α z‖ ^ 2) := by
  have h1 : ∀ u : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
      B * ∫ z, ‖u z‖ ^ 2 ≤
        ∫ z, smoothMagGradNormSq 1 (landauVectorPotential B) u z := fun u hu husupp ↦ by
    rw [landau_ladder_integral_identity B hu husupp]
    linarith [integral_nonneg (μ := volume) fun z : EuclideanSpace ℝ (Fin 2) ↦
      sq_nonneg ‖landauAnnihilationOp B u z‖]
  have hg_re (α : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
      (landauGroundState α w).re = Real.exp ((-α / 4) * ‖w‖ ^ 2) := by
    rw [landauGroundState, Complex.ofReal_re]; congr 1; ring
  have hg_im (α : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : (landauGroundState α w).im = 0 :=
    Complex.ofReal_im _
  have hg_grad : ∀ (α : ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      ∇ (fun w ↦ (landauGroundState α w).re) z =
        (-(α / 2) * Real.exp (-α * ‖z‖ ^ 2 / 4)) • z := fun α z ↦ by
    rw [funext (hg_re α)]
    have hns : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
      simpa [fderiv_norm_sq_apply] using
        ((contDiff_norm_sq (n := 1) ℝ).differentiable one_ne_zero z).hasFDerivAt
    have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp ((-α / 4) * ‖w‖ ^ 2))
        (innerSL ℝ (((-(α / 2)) * Real.exp (-α * ‖z‖ ^ 2 / 4)) • z)) z := by
      refine ((hns.const_mul (-α / 4)).exp).congr_fderiv ?_
      ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
      rw [show -α * ‖z‖ ^ 2 / 4 = -α / 4 * ‖z‖ ^ 2 by ring]; ring
    rw [gradient, hfd.fderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_apply _
  have hg_im_grad : ∀ (α : ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      ∇ (fun w ↦ (landauGroundState α w).im) z = 0 := fun α z ↦ by
    rw [funext (hg_im α), gradient, (hasFDerivAt_const (0 : ℝ) z).fderiv, map_zero]
  have hnorm_gauss : ∀ {α : ℝ}, 0 < α →
      ∫ z : EuclideanSpace ℝ (Fin 2), ‖landauGroundState α z‖ ^ 2 = 2 * Real.pi / α :=
    fun {α} hα ↦ by
      have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖landauGroundState α z‖ ^ 2) =
          fun z ↦ Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
        funext z
        rw [landauGroundState, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq,
          ← Real.exp_add]; congr 1; ring
      rw [hfn, GaussianFourier.integral_rexp_neg_mul_sq_norm
        (V := EuclideanSpace ℝ (Fin 2)) (half_pos hα), finrank_euclideanSpace_fin]
      norm_num; field_simp [hα.ne']
  have hmoment_2d : ∀ {α : ℝ}, 0 < α →
      ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 * Real.exp (-(α / 2) * ‖z‖ ^ 2) =
        4 * Real.pi / α ^ 2 := fun {α} hα ↦ by
    rw [integral_norm_sq_mul_rexp_plane (half_pos hα)]; field_simp [hα.ne']; ring
  have h2 : ∀ z : EuclideanSpace ℝ (Fin 2),
      landauAnnihilationOp B (landauGroundState B) z = 0 := fun z ↦ by
    unfold landauAnnihilationOp smoothMagGradRe smoothMagGradIm
    rw [hg_grad B z, hg_im_grad B z, hg_re B z, hg_im B z]
    apply Complex.ext <;>
      simp only [zero_smul, add_zero, one_smul, zero_sub, landauVectorPotential,
        PiLp.smul_apply, PiLp.neg_apply, MagneticSchrodinger.rotVec_apply_zero,
        MagneticSchrodinger.rotVec_apply_one, smul_eq_mul, Complex.zero_re, Complex.zero_im,
        show -B / 4 * ‖z‖ ^ 2 = -B * ‖z‖ ^ 2 / 4 by ring] <;> ring
  have h4 : ∫ z : EuclideanSpace ℝ (Fin 2),
      smoothMagGradNormSq 1 (landauVectorPotential B) (landauGroundState B) z =
        B * ∫ z : EuclideanSpace ℝ (Fin 2), ‖landauGroundState B z‖ ^ 2 := by
    have hpt (z : EuclideanSpace ℝ (Fin 2)) :
        smoothMagGradNormSq 1 (landauVectorPotential B) (landauGroundState B) z =
          (B ^ 2 / 2) * (‖z‖ ^ 2 * Real.exp (-(B / 2) * ‖z‖ ^ 2)) := by
      unfold smoothMagGradNormSq smoothMagGradRe smoothMagGradIm
      rw [hg_grad B z, hg_im_grad B z, hg_re B z, hg_im B z]
      have hA_sq : ‖landauVectorPotential B z‖ ^ 2 = (B ^ 2 / 4) * ‖z‖ ^ 2 := by
        rw [landauVectorPotential, norm_smul, Real.norm_eq_abs, norm_rotVec_eq, mul_pow, sq_abs]
        ring
      simp only [zero_smul, add_zero, one_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hA_sq, show -B / 4 * ‖z‖ ^ 2 = -B * ‖z‖ ^ 2 / 4 by ring]
      rw [show Real.exp (-B * ‖z‖ ^ 2 / 4) ^ 2 = Real.exp (-(B / 2) * ‖z‖ ^ 2) by
        rw [sq, ← Real.exp_add]; congr 1; ring]; ring
    simp_rw [hpt]; rw [integral_const_mul, hmoment_2d hB, hnorm_gauss hB]; field_simp [hB.ne']; ring
  have h5 : ∀ α > 0,
      ∫ z : EuclideanSpace ℝ (Fin 2), smoothMagGradNormSq 1 0 (landauGroundState α) z =
        (α / 2) * ∫ z : EuclideanSpace ℝ (Fin 2), ‖landauGroundState α z‖ ^ 2 := fun α hα ↦ by
    have hpt (z : EuclideanSpace ℝ (Fin 2)) :
        smoothMagGradNormSq 1 0 (landauGroundState α) z =
          (α ^ 2 / 4) * (‖z‖ ^ 2 * Real.exp (-(α / 2) * ‖z‖ ^ 2)) := by
      unfold smoothMagGradNormSq smoothMagGradRe smoothMagGradIm; rw [hg_grad α z, hg_im_grad α z]
      simp only [Pi.zero_apply, smul_zero, add_zero, one_smul, sub_zero, norm_zero,
        zero_pow two_ne_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [show Real.exp (-α * ‖z‖ ^ 2 / 4) ^ 2 = Real.exp (-(α / 2) * ‖z‖ ^ 2) by
        rw [sq, ← Real.exp_add]; congr 1; ring]; ring
    simp_rw [hpt]; rw [integral_const_mul, hmoment_2d hα, hnorm_gauss hα]; field_simp [hα.ne']
  exact ⟨h1, h2, hnorm_gauss hB, h4, h5⟩

/-- **Exact one-dimensional quartic double-well Agmon action** (base case under standard Lean
axioms): for $V(x) = (x^2 - 1)^2$ on $\mathbb{R}$, $d_0(-1, 1) = 4 / 3$. -/
theorem agmonDistance_quartic_double_well_eq :
    agmonDistance (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) 0 (-1) 1 = 4 / 3 := by
  set V : ℝ → ℝ := fun x ↦ (x ^ 2 - 1) ^ 2
  refine le_antisymm ?_ ?_
  · have hseg := agmonDistance_le_segment V 0 (-1 : ℝ) 1
    rw [show ‖(1 : ℝ) - (-1)‖ = 2 by norm_num] at hseg
    refine hseg.trans_eq ?_
    have heq : EqOn (fun t ↦ agmonConformalFactor V 0 (agmonSegment (-1 : ℝ) 1 t))
        (fun t ↦ 4 * t * (1 - t)) (uIcc (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only
      rw [uIcc_of_le zero_le_one] at ht
      have hs : agmonSegment (-1 : ℝ) 1 t = 2 * t - 1 := by simp [agmonSegment]; ring
      have hnonneg : 0 ≤ 4 * t * (1 - t) :=
        mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
      rw [agmonConformalFactor_def, hs, show V (2 * t - 1) - 0 = (4 * t * (1 - t)) ^ 2 by
        simp [V]; ring, max_eq_left (sq_nonneg _), Real.sqrt_sq hnonneg]
    rw [intervalIntegral.integral_congr heq]
    have hprim : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 - (4 / 3 : ℝ) * s ^ 3)
        (4 * t * (1 - t)) t := fun t ↦ by
      refine ((((hasDerivAt_id t).pow 2).const_mul 2).sub
        (((hasDerivAt_id t).pow 3).const_mul (4 / 3 : ℝ))).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
      ((by fun_prop : Continuous fun t : ℝ ↦ 4 * t * (1 - t)).intervalIntegrable 0 1)]
    norm_num
  · rw [agmonDistance_def]
    refine le_csInf ⟨_, ⟨agmonSegment (-1) 1, isAgmonCurve_agmonSegment (-1) 1, rfl⟩⟩ ?_
    rintro _ ⟨γ, ⟨hγc, hγ0, hγ1⟩, rfl⟩
    rw [agmonArcLength_def]
    have hpt : ∀ t : ℝ, (1 - γ t ^ 2) * deriv γ t ≤
        agmonConformalFactor V 0 (γ t) * ‖deriv γ t‖ := fun t ↦ by
      have hcf : agmonConformalFactor V 0 (γ t) = |1 - γ t ^ 2| := by
        rw [agmonConformalFactor_def, sub_zero, show V (γ t) = (1 - γ t ^ 2) ^ 2 by simp [V]; ring,
          max_eq_left (sq_nonneg _), Real.sqrt_sq_eq_abs]
      rw [hcf, Real.norm_eq_abs, ← abs_mul]; exact le_abs_self _
    have hint1 : IntervalIntegrable (fun t ↦ (1 - γ t ^ 2) * deriv γ t) volume 0 1 :=
      ((continuous_const.sub (hγc.continuous.pow 2)).mul
        (hγc.continuous_deriv le_rfl)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun t ↦ agmonConformalFactor V 0 (γ t) * ‖deriv γ t‖) volume 0 1 :=
      ((Real.continuous_sqrt.comp
        ((((hγc.continuous.pow 2).sub continuous_const).pow 2 |>.sub continuous_const).max
          continuous_const)).mul (hγc.continuous_deriv le_rfl).norm).intervalIntegrable 0 1
    have hprim : ∀ t : ℝ, HasDerivAt (fun s ↦ γ s - γ s ^ 3 / 3)
        ((1 - γ t ^ 2) * deriv γ t) t := fun t ↦ by
      have hdγ : HasDerivAt γ (deriv γ t) t :=
        (hγc.differentiable one_ne_zero).differentiableAt.hasDerivAt
      refine (hdγ.sub ((hdγ.pow 3).div_const 3)).congr_deriv ?_; ring
    have hftc : ∫ t in (0 : ℝ)..1, (1 - γ t ^ 2) * deriv γ t = 4 / 3 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t) hint1, hγ1, hγ0]
      norm_num
    exact hftc ▸ intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t _ ↦ hpt t

/-- **Sharpness of double-well symmetry** (counterexample under standard Lean axioms): a linear
semiclassical gap $c \hbar$ ($c > 0$) cannot obey $c \hbar \le C \hbar^{1/2} e^{-S_0/\hbar}$. -/
theorem asymmetric_gap_not_exponentially_small {c S₀ : ℝ} (hc : 0 < c) (hS₀ : 0 < S₀) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
      c * ħ ≤ C * ħ ^ ((1 : ℝ) / 2) * Real.exp (-S₀ / ħ) := by
  rintro ⟨C, hC, hev⟩
  have hδ : 0 < ((c * S₀ / (2 * (C + 1))) ^ 2) := sq_pos_of_pos (by positivity)
  obtain ⟨ħ, hħ_le, hħ_pos, hħ_lt⟩ := (hev.and (Ioo_mem_nhdsGT hδ)).exists
  have hexp_le : Real.exp (-S₀ / ħ) ≤ ħ / S₀ := by
    rw [show -S₀ / ħ = -(S₀ / ħ) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos (S₀ / ħ)) (div_pos hħ_pos hS₀)).mpr
      (by rw [inv_div]; linarith [Real.add_one_le_exp (S₀ / ħ)])
  have hrpow : ħ ^ ((1 : ℝ) / 2) = Real.sqrt ħ := (Real.sqrt_eq_rpow ħ).symm
  have hsqrt_lt : Real.sqrt ħ < c * S₀ / (2 * (C + 1)) := by
    refine (Real.sqrt_lt_sqrt hħ_pos.le hħ_lt).trans_eq (Real.sqrt_sq (by positivity))
  have hbound : c * ħ ≤ (C / S₀ * Real.sqrt ħ) * ħ := by
    calc c * ħ ≤ C * ħ ^ ((1 : ℝ) / 2) * Real.exp (-S₀ / ħ) := hħ_le
      _ ≤ C * Real.sqrt ħ * (ħ / S₀) := by
        rw [hrpow]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (C / S₀ * Real.sqrt ħ) * ħ := by ring
  have hc_le : c ≤ C / S₀ * Real.sqrt ħ := le_of_mul_le_mul_right hbound hħ_pos
  have hc_lt : C / S₀ * Real.sqrt ħ < c / 2 := by
    calc C / S₀ * Real.sqrt ħ ≤ (C + 1) / S₀ * Real.sqrt ħ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hS₀.le)
          (Real.sqrt_nonneg _)
      _ < (C + 1) / S₀ * (c * S₀ / (2 * (C + 1))) :=
        mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
      _ = c / 2 := by field_simp [hS₀.ne', (by positivity : (C + 1) ≠ 0)]
  linarith

end LandauAndQuarticWitnesses

end PaperLib.Analysis.Spectral

end

end
