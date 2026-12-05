module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Complex Cubic Normal Form and First Lyapunov Coefficient for Neimark–Sacker Bifurcation

In Lean with standard axioms, the algebraic and local analytic normal-form machinery for planar
maps near a fixed point with complex-conjugate eigenvalues: conversion between real 2D partial
derivatives up to order $3$ and the complex jet $z \mapsto \mu z + \sum_{2 \le p+q \le 3}
L_{pq} z^p \bar{z}^q$, the strong-resonance exclusion condition $\mu^k \ne 1$ for
$k \in \{1, 2, 3, 4\}$ with non-vanishing of all six homological denominators, the explicit
quadratic-cubic Poincaré–Birkhoff normal-form coordinate change $\Phi$, the Kuznetsov–Guckenheimer
first Lyapunov coefficient $\mathcal{L}$, exact degree-$\le 3$ conjugacy cancellation with explicit
$O(r^4)$ value and $O(r^3)$ Lipschitz remainder bounds, and local bilipschitz homeomorphism
properties of $\Phi$.

Note: Declarations in this module live in the namespace `PaperLib.Dynamics.NeimarkSacker`
(consistently omitting the `Bifurcation` directory segment across the `NeimarkSacker` library).

## Main declarations

* `PaperLib.Dynamics.NeimarkSacker.coeffL20`, `PaperLib.Dynamics.NeimarkSacker.coeffL11`,
  `PaperLib.Dynamics.NeimarkSacker.coeffL02`, `PaperLib.Dynamics.NeimarkSacker.coeffL30`,
  `PaperLib.Dynamics.NeimarkSacker.coeffL21`, `PaperLib.Dynamics.NeimarkSacker.coeffL12`,
  `PaperLib.Dynamics.NeimarkSacker.coeffL03`, `PaperLib.Dynamics.NeimarkSacker.complexCubicJet`,
  `PaperLib.Dynamics.NeimarkSacker.realCubicJet_eq_complexCubicJet`: complex cubic jet
  coefficients from real 2D partial derivatives and exact equality with the real Taylor cubic jet.
* `PaperLib.Dynamics.NeimarkSacker.NonResonant4`,
  `PaperLib.Dynamics.NeimarkSacker.nonResonant4_of_pos_re`,
  `PaperLib.Dynamics.NeimarkSacker.nonResonant4_of_half_lt_re`,
  `PaperLib.Dynamics.NeimarkSacker.HomologicalDenomsNeZero`,
  `PaperLib.Dynamics.NeimarkSacker.homologicalDenomsNeZero_of_norm_eq_one`,
  `PaperLib.Dynamics.NeimarkSacker.unitCircle_homological_denoms_ne_zero`: strong-resonance
  exclusion $\mu^k \ne 1$ ($1 \le k \le 4$) and non-vanishing of the six homological denominators.
* `PaperLib.Dynamics.NeimarkSacker.firstLyapunovCoeff`,
  `PaperLib.Dynamics.NeimarkSacker.nfH20`, `PaperLib.Dynamics.NeimarkSacker.nfH11`,
  `PaperLib.Dynamics.NeimarkSacker.nfH02`, `PaperLib.Dynamics.NeimarkSacker.nfC30`,
  `PaperLib.Dynamics.NeimarkSacker.nfC21`, `PaperLib.Dynamics.NeimarkSacker.nfC12`,
  `PaperLib.Dynamics.NeimarkSacker.nfC03`, `PaperLib.Dynamics.NeimarkSacker.nfH30`,
  `PaperLib.Dynamics.NeimarkSacker.nfH12`, `PaperLib.Dynamics.NeimarkSacker.nfH03`,
  `PaperLib.Dynamics.NeimarkSacker.normalFormChange`,
  `PaperLib.Dynamics.NeimarkSacker.re_conj_mul_nfC21_eq_firstLyapunovCoeff`: first Lyapunov
  coefficient and explicit Poincaré–Birkhoff normal-form coordinate transformation.
* `PaperLib.Dynamics.NeimarkSacker.normalFormRemainder`,
  `PaperLib.Dynamics.NeimarkSacker.normalFormRemainderBound`,
  `PaperLib.Dynamics.NeimarkSacker.norm_normalFormRemainder_le`,
  `PaperLib.Dynamics.NeimarkSacker.norm_normalFormRemainder_sub_le`,
  `PaperLib.Dynamics.NeimarkSacker.norm_normalFormRemainder_sub_le_max`: exact degree-$\le 3$
  cancellation in $P(\Phi(w)) - \Phi(\mu w + c_{21} w^2 \bar{w})$ with explicit $O(r^4)$ value
  and $O(r^3)$ Lipschitz bounds on the unit disk.
* `PaperLib.Dynamics.NeimarkSacker.hasFDerivAt_normalFormChange_zero`,
  `PaperLib.Dynamics.NeimarkSacker.normalFormQuadNorm`,
  `PaperLib.Dynamics.NeimarkSacker.normalFormCubicNorm`,
  `PaperLib.Dynamics.NeimarkSacker.normalFormNonlinBound`,
  `PaperLib.Dynamics.NeimarkSacker.norm_normalFormChange_sub_id_le`,
  `PaperLib.Dynamics.NeimarkSacker.norm_normalFormChange_sub_id_lipschitz`,
  `PaperLib.Dynamics.NeimarkSacker.normalFormChange_bilipschitz`,
  `PaperLib.Dynamics.NeimarkSacker.approximatesLinearOn_normalFormChange`,
  `PaperLib.Dynamics.NeimarkSacker.normalFormChangeOpenPartialHomeomorph`,
  `PaperLib.Dynamics.NeimarkSacker.closedBall_subset_target_normalFormChange`: Fréchet derivative
  $\mathrm{id}$ at $0$, quadratic closeness to the identity, and local bilipschitz
  open partial homeomorphism onto a ball around $0$.
-/

public section

namespace PaperLib.Dynamics.NeimarkSacker

open Complex Metric Set

noncomputable section

/-! ### Complex cubic jet coefficients from real 2D partial derivatives -/

section RealToComplexJet

/-- Complex quadratic coefficient $L_{20}$ (multiplying $z^2$) from real second partial
derivatives $(F_{xx}, F_{xy}, F_{yy}, G_{xx}, G_{xy}, G_{yy})$. -/
@[expose] def coeffL20 (Fxx Fxy Fyy Gxx Gxy Gyy : ℝ) : ℂ :=
  (1 / 8 : ℂ) * ((Fxx - Fyy + 2 * Gxy : ℝ) + (Gxx - Gyy - 2 * Fxy : ℝ) * I)

lemma coeffL20_def (Fxx Fxy Fyy Gxx Gxy Gyy : ℝ) :
    coeffL20 Fxx Fxy Fyy Gxx Gxy Gyy =
      (1 / 8 : ℂ) * ((Fxx - Fyy + 2 * Gxy : ℝ) + (Gxx - Gyy - 2 * Fxy : ℝ) * I) := rfl

/-- Complex quadratic coefficient $L_{11}$ (multiplying $z \bar{z}$) from real second partial
derivatives $(F_{xx}, F_{yy}, G_{xx}, G_{yy})$. -/
@[expose] def coeffL11 (Fxx Fyy Gxx Gyy : ℝ) : ℂ :=
  (1 / 4 : ℂ) * ((Fxx + Fyy : ℝ) + (Gxx + Gyy : ℝ) * I)

lemma coeffL11_def (Fxx Fyy Gxx Gyy : ℝ) :
    coeffL11 Fxx Fyy Gxx Gyy = (1 / 4 : ℂ) * ((Fxx + Fyy : ℝ) + (Gxx + Gyy : ℝ) * I) := rfl

/-- Complex quadratic coefficient $L_{02}$ (multiplying $\bar{z}^2$) from real second partial
derivatives $(F_{xx}, F_{xy}, F_{yy}, G_{xx}, G_{xy}, G_{yy})$. -/
@[expose] def coeffL02 (Fxx Fxy Fyy Gxx Gxy Gyy : ℝ) : ℂ :=
  (1 / 8 : ℂ) * ((Fxx - Fyy - 2 * Gxy : ℝ) + (Gxx - Gyy + 2 * Fxy : ℝ) * I)

lemma coeffL02_def (Fxx Fxy Fyy Gxx Gxy Gyy : ℝ) :
    coeffL02 Fxx Fxy Fyy Gxx Gxy Gyy =
      (1 / 8 : ℂ) * ((Fxx - Fyy - 2 * Gxy : ℝ) + (Gxx - Gyy + 2 * Fxy : ℝ) * I) := rfl

/-- Complex cubic coefficient $L_{30}$ (multiplying $z^3$) from real third partial derivatives. -/
@[expose] def coeffL30 (Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy : ℝ) : ℂ :=
  (1 / 48 : ℂ) *
    ((Fxxx - 3 * Fxyy + 3 * Gxxy - Gyyy : ℝ) + (Gxxx - 3 * Gxyy - 3 * Fxxy + Fyyy : ℝ) * I)

lemma coeffL30_def (Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy : ℝ) :
    coeffL30 Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy =
      (1 / 48 : ℂ) * ((Fxxx - 3 * Fxyy + 3 * Gxxy - Gyyy : ℝ) +
        (Gxxx - 3 * Gxyy - 3 * Fxxy + Fyyy : ℝ) * I) := rfl

/-- Complex cubic coefficient $L_{21}$ (multiplying $z^2 \bar{z}$) from real third partial
derivatives. -/
@[expose] def coeffL21 (Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy : ℝ) : ℂ :=
  (1 / 16 : ℂ) * ((Fxxx + Fxyy + Gxxy + Gyyy : ℝ) + (Gxxx + Gxyy - Fxxy - Fyyy : ℝ) * I)

lemma coeffL21_def (Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy : ℝ) :
    coeffL21 Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy =
      (1 / 16 : ℂ) * ((Fxxx + Fxyy + Gxxy + Gyyy : ℝ) + (Gxxx + Gxyy - Fxxy - Fyyy : ℝ) * I) := rfl

/-- Complex cubic coefficient $L_{12}$ (multiplying $z \bar{z}^2$) from real third partial
derivatives. -/
@[expose] def coeffL12 (Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy : ℝ) : ℂ :=
  (1 / 16 : ℂ) * ((Fxxx + Fxyy - Gxxy - Gyyy : ℝ) + (Gxxx + Gxyy + Fxxy + Fyyy : ℝ) * I)

lemma coeffL12_def (Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy : ℝ) :
    coeffL12 Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy =
      (1 / 16 : ℂ) * ((Fxxx + Fxyy - Gxxy - Gyyy : ℝ) + (Gxxx + Gxyy + Fxxy + Fyyy : ℝ) * I) := rfl

/-- Complex cubic coefficient $L_{03}$ (multiplying $\bar{z}^3$) from real third partial
derivatives. -/
@[expose] def coeffL03 (Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy : ℝ) : ℂ :=
  (1 / 48 : ℂ) *
    ((Fxxx - 3 * Fxyy - 3 * Gxxy + Gyyy : ℝ) + (Gxxx - 3 * Gxyy + 3 * Fxxy - Fyyy : ℝ) * I)

lemma coeffL03_def (Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy : ℝ) :
    coeffL03 Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy =
      (1 / 48 : ℂ) * ((Fxxx - 3 * Fxyy - 3 * Gxxy + Gyyy : ℝ) +
        (Gxxx - 3 * Gxyy + 3 * Fxxy - Fyyy : ℝ) * I) := rfl

@[simp, grind =] lemma coeffL20_zero : coeffL20 0 0 0 0 0 0 = 0 := by simp [coeffL20]

@[simp, grind =] lemma coeffL11_zero : coeffL11 0 0 0 0 = 0 := by simp [coeffL11]

@[simp, grind =] lemma coeffL02_zero : coeffL02 0 0 0 0 0 0 = 0 := by simp [coeffL02]

@[simp, grind =] lemma coeffL30_zero : coeffL30 0 0 0 0 0 0 0 0 = 0 := by simp [coeffL30]

@[simp, grind =] lemma coeffL21_zero : coeffL21 0 0 0 0 0 0 0 0 = 0 := by simp [coeffL21]

@[simp, grind =] lemma coeffL12_zero : coeffL12 0 0 0 0 0 0 0 0 = 0 := by simp [coeffL12]

@[simp, grind =] lemma coeffL03_zero : coeffL03 0 0 0 0 0 0 0 0 = 0 := by simp [coeffL03]

/-- The complex cubic jet
$P(z) = \mu z + L_{20} z^2 + L_{11} z \bar{z} + L_{02} \bar{z}^2 + L_{30} z^3
  + L_{21} z^2 \bar{z} + L_{12} z \bar{z}^2 + L_{03} \bar{z}^3$. -/
@[expose] def complexCubicJet (μ L20 L11 L02 L30 L21 L12 L03 z : ℂ) : ℂ :=
  μ * z + L20 * z ^ 2 + L11 * z * starRingEnd ℂ z + L02 * (starRingEnd ℂ z) ^ 2 +
    L30 * z ^ 3 + L21 * z ^ 2 * starRingEnd ℂ z + L12 * z * (starRingEnd ℂ z) ^ 2 +
    L03 * (starRingEnd ℂ z) ^ 3

lemma complexCubicJet_def (μ L20 L11 L02 L30 L21 L12 L03 z : ℂ) :
    complexCubicJet μ L20 L11 L02 L30 L21 L12 L03 z =
      μ * z + L20 * z ^ 2 + L11 * z * starRingEnd ℂ z + L02 * (starRingEnd ℂ z) ^ 2 +
        L30 * z ^ 3 + L21 * z ^ 2 * starRingEnd ℂ z + L12 * z * (starRingEnd ℂ z) ^ 2 +
        L03 * (starRingEnd ℂ z) ^ 3 := rfl

@[simp, grind =]
lemma complexCubicJet_zero (μ L20 L11 L02 L30 L21 L12 L03 : ℂ) :
    complexCubicJet μ L20 L11 L02 L30 L21 L12 L03 0 = 0 := by simp [complexCubicJet]

/-- Exact equivalence between the real 2D cubic Taylor jet of a planar map $(F, G)$ with linear
part $\begin{pmatrix} \alpha & -\omega \\ \omega & \alpha \end{pmatrix}$ and `complexCubicJet`
evaluated at $z = X + i Y$ with $\mu = \alpha + i \omega$. -/
theorem realCubicJet_eq_complexCubicJet
    (α ω Fxx Fxy Fyy Gxx Gxy Gyy Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy X Y : ℝ) :
    ((α * X - ω * Y + (1 / 2) * Fxx * X ^ 2 + Fxy * X * Y + (1 / 2) * Fyy * Y ^ 2 +
        (1 / 6) * Fxxx * X ^ 3 + (1 / 2) * Fxxy * X ^ 2 * Y + (1 / 2) * Fxyy * X * Y ^ 2 +
        (1 / 6) * Fyyy * Y ^ 3 : ℝ) : ℂ) +
      ((ω * X + α * Y + (1 / 2) * Gxx * X ^ 2 + Gxy * X * Y + (1 / 2) * Gyy * Y ^ 2 +
        (1 / 6) * Gxxx * X ^ 3 + (1 / 2) * Gxxy * X ^ 2 * Y + (1 / 2) * Gxyy * X * Y ^ 2 +
        (1 / 6) * Gyyy * Y ^ 3 : ℝ) : ℂ) * I =
    complexCubicJet ((α : ℂ) + (ω : ℂ) * I)
      (coeffL20 Fxx Fxy Fyy Gxx Gxy Gyy) (coeffL11 Fxx Fyy Gxx Gyy)
      (coeffL02 Fxx Fxy Fyy Gxx Gxy Gyy) (coeffL30 Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy)
      (coeffL21 Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy)
      (coeffL12 Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy)
      (coeffL03 Fxxx Fxxy Fxyy Fyyy Gxxx Gxxy Gxyy Gyyy) ((X : ℂ) + (Y : ℂ) * I) := by
  apply Complex.ext <;>
    simp [complexCubicJet, coeffL20, coeffL11, coeffL02, coeffL30, coeffL21, coeffL12, coeffL03,
      pow_two, pow_three] <;>
    ring

end RealToComplexJet

/-! ### Strong-resonance exclusion and homological denominators -/

section NonResonance

/-- Strong-resonance exclusion condition of order up to $4$: $\mu^k \ne 1$ for $1 \le k \le 4$. -/
@[expose] def NonResonant4 (μ : ℂ) : Prop :=
  μ ≠ 1 ∧ μ ^ 2 ≠ 1 ∧ μ ^ 3 ≠ 1 ∧ μ ^ 4 ≠ 1

lemma nonResonant4_def (μ : ℂ) :
    NonResonant4 μ ↔ μ ≠ 1 ∧ μ ^ 2 ≠ 1 ∧ μ ^ 3 ≠ 1 ∧ μ ^ 4 ≠ 1 := Iff.rfl

@[grind =]
lemma nonResonant4_iff (μ : ℂ) :
    NonResonant4 μ ↔ μ ≠ 1 ∧ μ ^ 2 ≠ 1 ∧ μ ^ 3 ≠ 1 ∧ μ ^ 4 ≠ 1 := Iff.rfl

/-- Any unit-modulus complex number with $0 < \mathrm{Re}(\mu) < 1$ satisfies `NonResonant4`. -/
theorem nonResonant4_of_pos_re {μ : ℂ} (hnorm : ‖μ‖ = 1) (hlo : 0 < μ.re)
    (hhi : μ.re < 1) : NonResonant4 μ := by
  have hre2 : μ.re ^ 2 + μ.im ^ 2 = 1 := by
    have hns : Complex.normSq μ = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
    simpa [Complex.normSq_apply, sq] using hns
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [h] at hhi; norm_num at hhi
  · intro h; have hre : (μ ^ 2).re = 1 := by rw [h]; simp
    simp only [sq, mul_re] at hre; nlinarith
  · intro h
    have hre : (μ ^ 3).re = 1 := by rw [h]; simp
    have hcube : (μ ^ 3).re = 4 * μ.re ^ 3 - 3 * μ.re := by
      have : (μ ^ 3).re = μ.re ^ 3 - 3 * μ.re * μ.im ^ 2 := by
        rw [pow_succ, pow_two]; simp [mul_re, mul_im]; ring
      nlinarith
    have hfac : (μ.re - 1) * (2 * μ.re + 1) ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · have : 2 * μ.re + 1 = 0 := sq_eq_zero_iff.mp h2; linarith
  · intro h
    have hre : (μ ^ 4).re = 1 := by rw [h]; simp
    have hquad : (μ ^ 4).re = 8 * μ.re ^ 4 - 8 * μ.re ^ 2 + 1 := by
      have h2re : (μ ^ 2).re = 2 * μ.re ^ 2 - 1 := by simp only [sq, mul_re]; nlinarith
      have h2im : (μ ^ 2).im = 2 * μ.re * μ.im := by simp only [sq, mul_im]; ring
      have h4 : (μ ^ 4).re = (μ ^ 2).re ^ 2 - (μ ^ 2).im ^ 2 := by
        have : μ ^ 4 = (μ ^ 2) * (μ ^ 2) := by ring
        rw [this, mul_re]; ring
      rw [h4, h2re, h2im]; nlinarith [hre2]
    have hfac : 8 * μ.re ^ 2 * (μ.re - 1) * (μ.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · have : μ.re ^ 2 = 0 := by linarith
        nlinarith
      · linarith
    · linarith

/-- Any unit-modulus complex number with $1/2 < \mathrm{Re}(\mu) < 1$ satisfies `NonResonant4`. -/
theorem nonResonant4_of_half_lt_re {μ : ℂ} (hnorm : ‖μ‖ = 1) (hlo : 1 / 2 < μ.re)
    (hhi : μ.re < 1) : NonResonant4 μ :=
  nonResonant4_of_pos_re hnorm (by linarith) hhi

/-- Non-vanishing of all six quadratic and cubic homological denominators for a multiplier
$\mu \in \mathbb{C}$ (not necessarily on the unit circle). -/
@[expose] def HomologicalDenomsNeZero (μ : ℂ) : Prop :=
  μ ^ 2 - μ ≠ 0 ∧ μ * starRingEnd ℂ μ - μ ≠ 0 ∧ (starRingEnd ℂ μ) ^ 2 - μ ≠ 0 ∧
    μ ^ 3 - μ ≠ 0 ∧ μ * (starRingEnd ℂ μ) ^ 2 - μ ≠ 0 ∧ (starRingEnd ℂ μ) ^ 3 - μ ≠ 0

lemma homologicalDenomsNeZero_def (μ : ℂ) :
    HomologicalDenomsNeZero μ ↔
      μ ^ 2 - μ ≠ 0 ∧ μ * starRingEnd ℂ μ - μ ≠ 0 ∧ (starRingEnd ℂ μ) ^ 2 - μ ≠ 0 ∧
        μ ^ 3 - μ ≠ 0 ∧ μ * (starRingEnd ℂ μ) ^ 2 - μ ≠ 0 ∧
        (starRingEnd ℂ μ) ^ 3 - μ ≠ 0 := Iff.rfl

@[grind =]
lemma homologicalDenomsNeZero_iff (μ : ℂ) :
    HomologicalDenomsNeZero μ ↔
      μ ^ 2 - μ ≠ 0 ∧ μ * starRingEnd ℂ μ - μ ≠ 0 ∧ (starRingEnd ℂ μ) ^ 2 - μ ≠ 0 ∧
        μ ^ 3 - μ ≠ 0 ∧ μ * (starRingEnd ℂ μ) ^ 2 - μ ≠ 0 ∧
        (starRingEnd ℂ μ) ^ 3 - μ ≠ 0 := Iff.rfl

private lemma mul_conj_eq_one_of_norm_eq_one {μ : ℂ} (hnorm : ‖μ‖ = 1) :
    μ * starRingEnd ℂ μ = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp

/-- On the unit circle, `NonResonant4 μ` implies all six homological denominators are nonzero. -/
theorem homologicalDenomsNeZero_of_norm_eq_one {μ : ℂ} (hnorm : ‖μ‖ = 1)
    (hnr : NonResonant4 μ) : HomologicalDenomsNeZero μ := by
  rcases hnr with ⟨h1, h2, h3, h4⟩
  have hμ0 : μ ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hmc : μ * starRingEnd ℂ μ = 1 := mul_conj_eq_one_of_norm_eq_one hnorm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact h1 (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h)).resolve_left hμ0))
  · rw [hmc]; exact sub_ne_zero.mpr h1.symm
  · intro h
    have : μ ^ 3 - 1 = -(μ ^ 2) * ((starRingEnd ℂ μ) ^ 2 - μ) + (μ * starRingEnd ℂ μ - 1) *
        (μ * starRingEnd ℂ μ + 1) := by ring
    rw [h, hmc] at this; exact h3 (sub_eq_zero.mp (by simpa using this))
  · intro h
    exact h2 (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h)).resolve_left hμ0))
  · intro h
    have hmul : μ * (starRingEnd ℂ μ) ^ 2 - μ = starRingEnd ℂ μ - μ := by
      calc μ * (starRingEnd ℂ μ) ^ 2 - μ = (μ * starRingEnd ℂ μ) * starRingEnd ℂ μ - μ := by ring
        _ = starRingEnd ℂ μ - μ := by rw [hmc, one_mul]
    rw [hmul] at h
    have : 1 - μ ^ 2 = μ * (starRingEnd ℂ μ - μ) - (μ * starRingEnd ℂ μ - 1) := by ring
    rw [h, hmc] at this; exact h2 (sub_eq_zero.mp (by simpa using this)).symm
  · intro h
    have : 1 - μ ^ 4 = μ ^ 3 * ((starRingEnd ℂ μ) ^ 3 - μ) -
        ((μ * starRingEnd ℂ μ) ^ 3 - 1) := by ring
    rw [h, hmc] at this; exact h4 (sub_eq_zero.mp (by simpa using this)).symm

/-- On the unit circle, the simplified unit-circle forms of all six homological denominators are
nonzero under `NonResonant4 μ`. -/
theorem unitCircle_homological_denoms_ne_zero {μ : ℂ} (hnorm : ‖μ‖ = 1)
    (hnr : NonResonant4 μ) :
    μ ^ 2 - μ ≠ 0 ∧ 1 - μ ≠ 0 ∧ (starRingEnd ℂ μ) ^ 2 - μ ≠ 0 ∧
      μ ^ 3 - μ ≠ 0 ∧ starRingEnd ℂ μ - μ ≠ 0 ∧ (starRingEnd ℂ μ) ^ 3 - μ ≠ 0 := by
  have hmc : μ * starRingEnd ℂ μ = 1 := mul_conj_eq_one_of_norm_eq_one hnorm
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := homologicalDenomsNeZero_of_norm_eq_one hnorm hnr
  refine ⟨d1, ?_, d3, d4, ?_, d6⟩
  · rwa [hmc] at d2
  · have : μ * (starRingEnd ℂ μ) ^ 2 = starRingEnd ℂ μ := by
      calc μ * (starRingEnd ℂ μ) ^ 2 = (μ * starRingEnd ℂ μ) * starRingEnd ℂ μ := by ring
        _ = starRingEnd ℂ μ := by rw [hmc, one_mul]
    rwa [this] at d5

end NonResonance

/-! ### First Lyapunov coefficient and Poincaré–Birkhoff normal-form transformation -/

section NormalFormTransform

/-- First Lyapunov coefficient $\mathcal{L}$ of the complex cubic jet at a critical multiplier
$\mu \in S^1 \setminus \{1\}$:
$$\mathcal{L} = -\mathrm{Re}\!\left(\frac{(1 - 2\mu)\bar{\mu}^2}{1 - \mu} L_{11} L_{20}\right)
  - \frac{1}{2}|L_{11}|^2 - |L_{02}|^2 + \mathrm{Re}(\bar{\mu} L_{21}).$$ -/
@[expose] def firstLyapunovCoeff (μ L20 L11 L02 L21 : ℂ) : ℝ :=
  -(((1 - 2 * μ) * (starRingEnd ℂ μ) ^ 2 / (1 - μ)) * L11 * L20).re -
    (1 / 2 : ℝ) * ‖L11‖ ^ 2 - ‖L02‖ ^ 2 + (starRingEnd ℂ μ * L21).re

lemma firstLyapunovCoeff_def (μ L20 L11 L02 L21 : ℂ) :
    firstLyapunovCoeff μ L20 L11 L02 L21 =
      -(((1 - 2 * μ) * (starRingEnd ℂ μ) ^ 2 / (1 - μ)) * L11 * L20).re -
        (1 / 2 : ℝ) * ‖L11‖ ^ 2 - ‖L02‖ ^ 2 + (starRingEnd ℂ μ * L21).re := rfl

@[simp, grind =]
lemma firstLyapunovCoeff_zero (μ : ℂ) : firstLyapunovCoeff μ 0 0 0 0 = 0 := by
  simp [firstLyapunovCoeff]

/-- Quadratic normal-form transformation coefficient $h_{20} = L_{20} / (\mu^2 - \mu)$. -/
@[expose] def nfH20 (μ L20 : ℂ) : ℂ := L20 / (μ ^ 2 - μ)

lemma nfH20_def (μ L20 : ℂ) : nfH20 μ L20 = L20 / (μ ^ 2 - μ) := rfl

/-- Quadratic normal-form transformation coefficient $h_{11} = L_{11} / (\mu \bar{\mu} - \mu)$. -/
@[expose] def nfH11 (μ L11 : ℂ) : ℂ := L11 / (μ * starRingEnd ℂ μ - μ)

lemma nfH11_def (μ L11 : ℂ) : nfH11 μ L11 = L11 / (μ * starRingEnd ℂ μ - μ) := rfl

/-- Quadratic normal-form transformation coefficient $h_{02} = L_{02} / (\bar{\mu}^2 - \mu)$. -/
@[expose] def nfH02 (μ L02 : ℂ) : ℂ := L02 / ((starRingEnd ℂ μ) ^ 2 - μ)

lemma nfH02_def (μ L02 : ℂ) : nfH02 μ L02 = L02 / ((starRingEnd ℂ μ) ^ 2 - μ) := rfl

/-- Cubic coefficient $c_{30}$ multiplying $w^3$ after eliminating quadratic terms. -/
@[expose] def nfC30 (μ L20 L11 L02 L30 : ℂ) : ℂ :=
  2 * L20 * nfH20 μ L20 + L11 * starRingEnd ℂ (nfH02 μ L02) + L30

lemma nfC30_def (μ L20 L11 L02 L30 : ℂ) :
    nfC30 μ L20 L11 L02 L30 =
      2 * L20 * nfH20 μ L20 + L11 * starRingEnd ℂ (nfH02 μ L02) + L30 := rfl

/-- Resonant cubic normal-form coefficient $c_{21}$ multiplying $w^2 \bar{w}$ after eliminating
quadratic terms. -/
@[expose] def nfC21 (μ L20 L11 L02 L21 : ℂ) : ℂ :=
  2 * L20 * nfH11 μ L11 + L11 * (starRingEnd ℂ (nfH11 μ L11) + nfH20 μ L20) +
    2 * L02 * starRingEnd ℂ (nfH02 μ L02) + L21

lemma nfC21_def (μ L20 L11 L02 L21 : ℂ) :
    nfC21 μ L20 L11 L02 L21 =
      2 * L20 * nfH11 μ L11 + L11 * (starRingEnd ℂ (nfH11 μ L11) + nfH20 μ L20) +
        2 * L02 * starRingEnd ℂ (nfH02 μ L02) + L21 := rfl

/-- Cubic coefficient $c_{12}$ multiplying $w \bar{w}^2$ after eliminating quadratic terms. -/
@[expose] def nfC12 (μ L20 L11 L02 L12 : ℂ) : ℂ :=
  2 * L20 * nfH02 μ L02 + L11 * (starRingEnd ℂ (nfH20 μ L20) + nfH11 μ L11) +
    2 * L02 * starRingEnd ℂ (nfH11 μ L11) + L12

lemma nfC12_def (μ L20 L11 L02 L12 : ℂ) :
    nfC12 μ L20 L11 L02 L12 =
      2 * L20 * nfH02 μ L02 + L11 * (starRingEnd ℂ (nfH20 μ L20) + nfH11 μ L11) +
        2 * L02 * starRingEnd ℂ (nfH11 μ L11) + L12 := rfl

/-- Cubic coefficient $c_{03}$ multiplying $\bar{w}^3$ after eliminating quadratic terms. -/
@[expose] def nfC03 (μ L20 L11 L02 L03 : ℂ) : ℂ :=
  L11 * nfH02 μ L02 + 2 * L02 * starRingEnd ℂ (nfH20 μ L20) + L03

lemma nfC03_def (μ L20 L11 L02 L03 : ℂ) :
    nfC03 μ L20 L11 L02 L03 =
      L11 * nfH02 μ L02 + 2 * L02 * starRingEnd ℂ (nfH20 μ L20) + L03 := rfl

/-- Cubic normal-form transformation coefficient $h_{30} = c_{30} / (\mu^3 - \mu)$. -/
@[expose] def nfH30 (μ L20 L11 L02 L30 : ℂ) : ℂ := nfC30 μ L20 L11 L02 L30 / (μ ^ 3 - μ)

lemma nfH30_def (μ L20 L11 L02 L30 : ℂ) :
    nfH30 μ L20 L11 L02 L30 = nfC30 μ L20 L11 L02 L30 / (μ ^ 3 - μ) := rfl

/-- Cubic normal-form transformation coefficient $h_{12} = c_{12} / (\mu \bar{\mu}^2 - \mu)$. -/
@[expose] def nfH12 (μ L20 L11 L02 L12 : ℂ) : ℂ :=
  nfC12 μ L20 L11 L02 L12 / (μ * (starRingEnd ℂ μ) ^ 2 - μ)

lemma nfH12_def (μ L20 L11 L02 L12 : ℂ) :
    nfH12 μ L20 L11 L02 L12 = nfC12 μ L20 L11 L02 L12 / (μ * (starRingEnd ℂ μ) ^ 2 - μ) := rfl

/-- Cubic normal-form transformation coefficient $h_{03} = c_{03} / (\bar{\mu}^3 - \mu)$. -/
@[expose] def nfH03 (μ L20 L11 L02 L03 : ℂ) : ℂ :=
  nfC03 μ L20 L11 L02 L03 / ((starRingEnd ℂ μ) ^ 3 - μ)

lemma nfH03_def (μ L20 L11 L02 L03 : ℂ) :
    nfH03 μ L20 L11 L02 L03 = nfC03 μ L20 L11 L02 L03 / ((starRingEnd ℂ μ) ^ 3 - μ) := rfl

/-- Explicit polynomial Poincaré–Birkhoff normal-form coordinate transformation
$$\Phi(w) = w + h_{20} w^2 + h_{11} w \bar{w} + h_{02} \bar{w}^2 + h_{30} w^3
  + h_{12} w \bar{w}^2 + h_{03} \bar{w}^3.$$ -/
@[expose] def normalFormChange (μ L20 L11 L02 L30 L12 L03 w : ℂ) : ℂ :=
  w + nfH20 μ L20 * w ^ 2 + nfH11 μ L11 * w * starRingEnd ℂ w +
    nfH02 μ L02 * (starRingEnd ℂ w) ^ 2 + nfH30 μ L20 L11 L02 L30 * w ^ 3 +
    nfH12 μ L20 L11 L02 L12 * w * (starRingEnd ℂ w) ^ 2 +
    nfH03 μ L20 L11 L02 L03 * (starRingEnd ℂ w) ^ 3

lemma normalFormChange_def (μ L20 L11 L02 L30 L12 L03 w : ℂ) :
    normalFormChange μ L20 L11 L02 L30 L12 L03 w =
      w + nfH20 μ L20 * w ^ 2 + nfH11 μ L11 * w * starRingEnd ℂ w +
        nfH02 μ L02 * (starRingEnd ℂ w) ^ 2 + nfH30 μ L20 L11 L02 L30 * w ^ 3 +
        nfH12 μ L20 L11 L02 L12 * w * (starRingEnd ℂ w) ^ 2 +
        nfH03 μ L20 L11 L02 L03 * (starRingEnd ℂ w) ^ 3 := rfl

@[simp, grind =]
lemma normalFormChange_zero (μ L20 L11 L02 L30 L12 L03 : ℂ) :
    normalFormChange μ L20 L11 L02 L30 L12 L03 0 = 0 := by simp [normalFormChange]

/-- Exact identity $\mathrm{Re}(\bar{\mu} c_{21}) = \mathcal{L}$ on the unit circle under
`NonResonant4 μ`: the real radial coefficient of the resonant cubic normal-form term equals the
first Lyapunov coefficient. -/
theorem re_conj_mul_nfC21_eq_firstLyapunovCoeff {μ : ℂ} (hnorm : ‖μ‖ = 1)
    (hnr : NonResonant4 μ) (L20 L11 L02 L21 : ℂ) :
    (starRingEnd ℂ μ * nfC21 μ L20 L11 L02 L21).re =
      firstLyapunovCoeff μ L20 L11 L02 L21 := by
  have hmc : μ * starRingEnd ℂ μ = 1 := mul_conj_eq_one_of_norm_eq_one hnorm
  have h1 : 1 - μ ≠ 0 := sub_ne_zero.mpr hnr.1.symm
  have h1c : 1 - starRingEnd ℂ μ ≠ 0 := fun h ↦
    h1 (by simpa [map_sub, map_one] using congrArg (starRingEnd ℂ) h)
  have hμ0 : μ ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hd02 : (starRingEnd ℂ μ) ^ 2 - μ ≠ 0 :=
    (homologicalDenomsNeZero_of_norm_eq_one hnorm hnr).2.2.1
  have hd02c : μ ^ 2 - starRingEnd ℂ μ ≠ 0 := fun h ↦
    hd02 (by simpa [map_sub, map_pow] using congrArg (starRingEnd ℂ) h)
  have hterm1 :
      starRingEnd ℂ μ * (2 * L20 * nfH11 μ L11 + L11 * nfH20 μ L20) =
        -((1 - 2 * μ) * (starRingEnd ℂ μ) ^ 2 / (1 - μ)) * L11 * L20 := by
    have hd20_eq : μ ^ 2 - μ = -(μ * (1 - μ)) := by ring
    simp only [nfH11, nfH20, hmc, hd20_eq]
    rw [div_neg]; field_simp [h1, hμ0]
    linear_combination L11 * L20 * (1 - 2 * μ) * hmc
  have hterm2_re :
      (starRingEnd ℂ μ * (L11 * starRingEnd ℂ (nfH11 μ L11))).re = -(1 / 2 : ℝ) * ‖L11‖ ^ 2 := by
    have hcoeff : starRingEnd ℂ μ / (1 - starRingEnd ℂ μ) +
        starRingEnd ℂ (starRingEnd ℂ μ / (1 - starRingEnd ℂ μ)) = -1 := by
      simp only [map_div₀, map_sub, map_one, Complex.conj_conj]
      field_simp [h1c, h1]; linear_combination -hmc
    have hre_coeff : (starRingEnd ℂ μ / (1 - starRingEnd ℂ μ)).re = -(1 / 2 : ℝ) := by
      have h2 := congrArg Complex.re hcoeff
      simp only [add_re, conj_re, neg_re, one_re] at h2; linarith
    have hrew : starRingEnd ℂ μ * (L11 * starRingEnd ℂ (nfH11 μ L11)) =
        (starRingEnd ℂ μ / (1 - starRingEnd ℂ μ)) * ((‖L11‖ ^ 2 : ℝ) : ℂ) := by
      simp only [nfH11, hmc, map_div₀, map_sub, map_one]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
    rw [hrew, Complex.re_mul_ofReal, hre_coeff]
  have hterm3_re :
      (starRingEnd ℂ μ * (2 * L02 * starRingEnd ℂ (nfH02 μ L02))).re = -‖L02‖ ^ 2 := by
    have hcoeff : starRingEnd ℂ μ / (μ ^ 2 - starRingEnd ℂ μ) +
        starRingEnd ℂ (starRingEnd ℂ μ / (μ ^ 2 - starRingEnd ℂ μ)) = -1 := by
      simp only [map_div₀, map_sub, map_pow, Complex.conj_conj]
      field_simp [hd02c, hd02]; linear_combination (μ * starRingEnd ℂ μ) * hmc
    have hre_coeff : (starRingEnd ℂ μ / (μ ^ 2 - starRingEnd ℂ μ)).re = -(1 / 2 : ℝ) := by
      have h2 := congrArg Complex.re hcoeff
      simp only [add_re, conj_re, neg_re, one_re] at h2; linarith
    have hrew : starRingEnd ℂ μ * (2 * L02 * starRingEnd ℂ (nfH02 μ L02)) =
        (2 * (starRingEnd ℂ μ / (μ ^ 2 - starRingEnd ℂ μ))) * ((‖L02‖ ^ 2 : ℝ) : ℂ) := by
      simp only [nfH02, map_div₀, map_sub, map_pow, Complex.conj_conj]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
    rw [hrew, Complex.re_mul_ofReal]
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, hre_coeff]; ring
  have hsplit :
      starRingEnd ℂ μ * nfC21 μ L20 L11 L02 L21 =
        starRingEnd ℂ μ * (2 * L20 * nfH11 μ L11 + L11 * nfH20 μ L20) +
          starRingEnd ℂ μ * (L11 * starRingEnd ℂ (nfH11 μ L11)) +
          starRingEnd ℂ μ * (2 * L02 * starRingEnd ℂ (nfH02 μ L02)) +
          starRingEnd ℂ μ * L21 := by simp only [nfC21]; ring
  rw [hsplit]
  simp only [add_re, hterm1, hterm2_re, hterm3_re, neg_mul, neg_re, firstLyapunovCoeff]; ring

end NormalFormTransform

/-! ### Exact degree-3 cancellation, $O(r^4)$ remainder, and $O(r^3)$ Lipschitz bounds -/

section NormalFormRemainder

/-- Conjugacy remainder $R(w) := P(\Phi(w)) - \Phi(\mu w + c_{21} w^2 \bar{w})$ between
`complexCubicJet` and the truncated cubic normal form under `normalFormChange`. -/
@[expose] def normalFormRemainder (μ L20 L11 L02 L30 L21 L12 L03 w : ℂ) : ℂ :=
  complexCubicJet μ L20 L11 L02 L30 L21 L12 L03
      (normalFormChange μ L20 L11 L02 L30 L12 L03 w) -
    normalFormChange μ L20 L11 L02 L30 L12 L03
      (μ * w + nfC21 μ L20 L11 L02 L21 * w ^ 2 * starRingEnd ℂ w)

lemma normalFormRemainder_def (μ L20 L11 L02 L30 L21 L12 L03 w : ℂ) :
    normalFormRemainder μ L20 L11 L02 L30 L21 L12 L03 w =
      complexCubicJet μ L20 L11 L02 L30 L21 L12 L03
          (normalFormChange μ L20 L11 L02 L30 L12 L03 w) -
        normalFormChange μ L20 L11 L02 L30 L12 L03
          (μ * w + nfC21 μ L20 L11 L02 L21 * w ^ 2 * starRingEnd ℂ w) := rfl

@[simp, grind =]
lemma normalFormRemainder_zero (μ L20 L11 L02 L30 L21 L12 L03 : ℂ) :
    normalFormRemainder μ L20 L11 L02 L30 L21 L12 L03 0 = 0 := by simp [normalFormRemainder]

/-- Quadratic-term coefficient norm sum $B_2 := \|h_{20}\| + \|h_{11}\| + \|h_{02}\|$. -/
@[expose] def normalFormQuadNorm (μ L20 L11 L02 : ℂ) : ℝ :=
  ‖nfH20 μ L20‖ + ‖nfH11 μ L11‖ + ‖nfH02 μ L02‖

lemma normalFormQuadNorm_def (μ L20 L11 L02 : ℂ) :
    normalFormQuadNorm μ L20 L11 L02 = ‖nfH20 μ L20‖ + ‖nfH11 μ L11‖ + ‖nfH02 μ L02‖ := rfl

/-- Cubic-term coefficient norm sum $B_3 := \|h_{30}\| + \|h_{12}\| + \|h_{03}\|$. -/
@[expose] def normalFormCubicNorm (μ L20 L11 L02 L30 L12 L03 : ℂ) : ℝ :=
  ‖nfH30 μ L20 L11 L02 L30‖ + ‖nfH12 μ L20 L11 L02 L12‖ + ‖nfH03 μ L20 L11 L02 L03‖

lemma normalFormCubicNorm_def (μ L20 L11 L02 L30 L12 L03 : ℂ) :
    normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 =
      ‖nfH30 μ L20 L11 L02 L30‖ + ‖nfH12 μ L20 L11 L02 L12‖ + ‖nfH03 μ L20 L11 L02 L03‖ := rfl

/-- Nonlinear coefficient norm sum $M := B_2 + B_3$ bounding $\Phi(w) - w$ on the unit disk. -/
@[expose] def normalFormNonlinBound (μ L20 L11 L02 L30 L12 L03 : ℂ) : ℝ :=
  normalFormQuadNorm μ L20 L11 L02 + normalFormCubicNorm μ L20 L11 L02 L30 L12 L03

lemma normalFormNonlinBound_def (μ L20 L11 L02 L30 L12 L03 : ℂ) :
    normalFormNonlinBound μ L20 L11 L02 L30 L12 L03 =
      normalFormQuadNorm μ L20 L11 L02 + normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 := rfl

lemma normalFormQuadNorm_nonneg (μ L20 L11 L02 : ℂ) :
    0 ≤ normalFormQuadNorm μ L20 L11 L02 := by unfold normalFormQuadNorm; positivity

lemma normalFormCubicNorm_nonneg (μ L20 L11 L02 L30 L12 L03 : ℂ) :
    0 ≤ normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 := by unfold normalFormCubicNorm; positivity

lemma normalFormNonlinBound_nonneg (μ L20 L11 L02 L30 L12 L03 : ℂ) :
    0 ≤ normalFormNonlinBound μ L20 L11 L02 L30 L12 L03 :=
  add_nonneg (normalFormQuadNorm_nonneg _ _ _ _) (normalFormCubicNorm_nonneg _ _ _ _ _ _ _)

/-- Explicit continuous Lipschitz constant $C_{\mathrm{rem}}$ for `normalFormRemainder` on the
closed unit disk $\|w\| \le 1$. -/
@[expose] def normalFormRemainderBound (μ L20 L11 L02 L30 L21 L12 L03 : ℂ) : ℝ :=
  let B2 := normalFormQuadNorm μ L20 L11 L02
  let B3 := normalFormCubicNorm μ L20 L11 L02 L30 L12 L03
  let M := B2 + B3
  let Q2 := ‖L20‖ + ‖L11‖ + ‖L02‖
  let Q3 := ‖L30‖ + ‖L21‖ + ‖L12‖ + ‖L03‖
  let c := ‖nfC21 μ L20 L11 L02 L21‖
  let K := ‖μ‖ + c
  Q2 * (2 * (1 + M) * (3 * B3) + 2 * (1 + 3 * B3) * B3 +
      2 * M * (2 * B2 + 3 * B3) * 3) +
    Q3 * (3 * (1 + M) ^ 2 * (2 * B2 + 3 * B3) + 6 * (1 + M) * M * (1 + 2 * B2 + 3 * B3)) +
    B2 * (2 * K * (3 * c) + 2 * (‖μ‖ + 3 * c) * c) +
    B3 * (9 * K ^ 2 * c + 6 * K * c * (‖μ‖ + 3 * c))

lemma normalFormRemainderBound_def (μ L20 L11 L02 L30 L21 L12 L03 : ℂ) :
    normalFormRemainderBound μ L20 L11 L02 L30 L21 L12 L03 =
      let B2 := normalFormQuadNorm μ L20 L11 L02
      let B3 := normalFormCubicNorm μ L20 L11 L02 L30 L12 L03
      let M := B2 + B3
      let Q2 := ‖L20‖ + ‖L11‖ + ‖L02‖
      let Q3 := ‖L30‖ + ‖L21‖ + ‖L12‖ + ‖L03‖
      let c := ‖nfC21 μ L20 L11 L02 L21‖
      let K := ‖μ‖ + c
      Q2 * (2 * (1 + M) * (3 * B3) + 2 * (1 + 3 * B3) * B3 +
          2 * M * (2 * B2 + 3 * B3) * 3) +
        Q3 * (3 * (1 + M) ^ 2 * (2 * B2 + 3 * B3) +
          6 * (1 + M) * M * (1 + 2 * B2 + 3 * B3)) +
        B2 * (2 * K * (3 * c) + 2 * (‖μ‖ + 3 * c) * c) +
        B3 * (9 * K ^ 2 * c + 6 * K * c * (‖μ‖ + 3 * c)) := rfl

lemma normalFormRemainderBound_nonneg (μ L20 L11 L02 L30 L21 L12 L03 : ℂ) :
    0 ≤ normalFormRemainderBound μ L20 L11 L02 L30 L21 L12 L03 := by
  unfold normalFormRemainderBound
  have hB2 := normalFormQuadNorm_nonneg μ L20 L11 L02
  have hB3 := normalFormCubicNorm_nonneg μ L20 L11 L02 L30 L12 L03
  positivity

private def quadForm (a20 a11 a02 z : ℂ) : ℂ :=
  a20 * z ^ 2 + a11 * z * starRingEnd ℂ z + a02 * (starRingEnd ℂ z) ^ 2

private def cubicForm (a30 a21 a12 a03 z : ℂ) : ℂ :=
  a30 * z ^ 3 + a21 * z ^ 2 * starRingEnd ℂ z +
    a12 * z * (starRingEnd ℂ z) ^ 2 + a03 * (starRingEnd ℂ z) ^ 3

private lemma norm_mul_sub_mul_le {f₁ f₂ g₁ g₂ : ℂ} {Af Ag Bf Bg d : ℝ}
    (hf₁ : ‖f₁‖ ≤ Af) (hg₂ : ‖g₂‖ ≤ Ag)
    (hdf : ‖f₁ - f₂‖ ≤ Bf * d) (hdg : ‖g₁ - g₂‖ ≤ Bg * d) (hAf : 0 ≤ Af) :
    ‖f₁ * g₁ - f₂ * g₂‖ ≤ (Af * Bg + Bf * Ag) * d := by
  have hdecomp : f₁ * g₁ - f₂ * g₂ = f₁ * (g₁ - g₂) + (f₁ - f₂) * g₂ := by ring
  have hBf : 0 ≤ Bf * d := le_trans (norm_nonneg _) hdf
  rw [hdecomp]
  calc ‖f₁ * (g₁ - g₂) + (f₁ - f₂) * g₂‖
      ≤ ‖f₁ * (g₁ - g₂)‖ + ‖(f₁ - f₂) * g₂‖ := norm_add_le _ _
    _ = ‖f₁‖ * ‖g₁ - g₂‖ + ‖f₁ - f₂‖ * ‖g₂‖ := by simp
    _ ≤ Af * (Bg * d) + (Bf * d) * Ag := by gcongr
    _ = (Af * Bg + Bf * Ag) * d := by ring

private lemma norm_linComb3_le {a₁ a₂ a₃ x₁ x₂ x₃ : ℂ} {S : ℝ}
    (h1 : ‖x₁‖ ≤ S) (h2 : ‖x₂‖ ≤ S) (h3 : ‖x₃‖ ≤ S) :
    ‖a₁ * x₁ + a₂ * x₂ + a₃ * x₃‖ ≤ (‖a₁‖ + ‖a₂‖ + ‖a₃‖) * S := by
  have ht1 := norm_add_le (a₁ * x₁ + a₂ * x₂) (a₃ * x₃)
  have ht2 := norm_add_le (a₁ * x₁) (a₂ * x₂)
  simp only [norm_mul] at ht1 ht2
  have := mul_le_mul_of_nonneg_left h1 (norm_nonneg a₁)
  have := mul_le_mul_of_nonneg_left h2 (norm_nonneg a₂)
  have := mul_le_mul_of_nonneg_left h3 (norm_nonneg a₃)
  linarith

private lemma norm_linComb4_le {a₁ a₂ a₃ a₄ x₁ x₂ x₃ x₄ : ℂ} {S : ℝ}
    (h1 : ‖x₁‖ ≤ S) (h2 : ‖x₂‖ ≤ S) (h3 : ‖x₃‖ ≤ S) (h4 : ‖x₄‖ ≤ S) :
    ‖a₁ * x₁ + a₂ * x₂ + a₃ * x₃ + a₄ * x₄‖ ≤ (‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖) * S := by
  have ht1 := norm_add_le (a₁ * x₁ + a₂ * x₂ + a₃ * x₃) (a₄ * x₄)
  have ht2 := norm_linComb3_le (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) h1 h2 h3
  have := mul_le_mul_of_nonneg_left h4 (norm_nonneg a₄)
  rw [norm_mul] at ht1; linarith

private lemma norm_sq_sub_le {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a ^ 2 - b ^ 2‖ ≤ 2 * r * ‖a - b‖ := by
  have hr : 0 ≤ r := le_trans (norm_nonneg a) ha
  have h1 : ‖a - b‖ ≤ 1 * ‖a - b‖ := by simp
  have := norm_mul_sub_mul_le ha hb h1 h1 hr
  simpa [sq] using le_of_le_of_eq this (by ring)

private lemma norm_cube_sub_le {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a ^ 3 - b ^ 3‖ ≤ 3 * r ^ 2 * ‖a - b‖ := by
  have hr : 0 ≤ r := le_trans (norm_nonneg a) ha
  have h1 : ‖a - b‖ ≤ 1 * ‖a - b‖ := by simp
  have hb2 : ‖b ^ 2‖ ≤ r ^ 2 := by rw [norm_pow]; gcongr
  have h2 : ‖a ^ 2 - b ^ 2‖ ≤ (2 * r) * ‖a - b‖ := norm_sq_sub_le ha hb
  have := norm_mul_sub_mul_le ha hb2 h1 h2 hr
  have heq : a * a ^ 2 - b * b ^ 2 = a ^ 3 - b ^ 3 := by ring
  rw [heq] at this; linarith

private lemma norm_quadForm_le (a20 a11 a02 : ℂ) {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) :
    ‖quadForm a20 a11 a02 w‖ ≤ (‖a20‖ + ‖a11‖ + ‖a02‖) * r ^ 2 := by
  have hr : 0 ≤ r := le_trans (norm_nonneg w) hw
  have hrew : quadForm a20 a11 a02 w =
      a20 * (w ^ 2) + a11 * (w * starRingEnd ℂ w) + a02 * ((starRingEnd ℂ w) ^ 2) := by
    simp only [quadForm]; ring
  rw [hrew]
  exact norm_linComb3_le (by rw [norm_pow]; gcongr)
    (by rw [norm_mul, Complex.norm_conj, sq]; gcongr)
    (by rw [norm_pow, Complex.norm_conj]; gcongr)

private lemma norm_quadForm_sub_le (a20 a11 a02 : ℂ) {w₁ w₂ : ℂ} {r : ℝ}
    (hw₁ : ‖w₁‖ ≤ r) (hw₂ : ‖w₂‖ ≤ r) :
    ‖quadForm a20 a11 a02 w₁ - quadForm a20 a11 a02 w₂‖ ≤
      2 * (‖a20‖ + ‖a11‖ + ‖a02‖) * r * ‖w₁ - w₂‖ := by
  have hr : 0 ≤ r := le_trans (norm_nonneg w₁) hw₁
  have hcw₁ : ‖starRingEnd ℂ w₁‖ ≤ r := by simpa using hw₁
  have hcw₂ : ‖starRingEnd ℂ w₂‖ ≤ r := by simpa using hw₂
  have h11b : ‖w₁ * starRingEnd ℂ w₁ - w₂ * starRingEnd ℂ w₂‖ ≤ 2 * r * ‖w₁ - w₂‖ := by
    have := norm_mul_sub_mul_le hw₁ hcw₂ (by simp : ‖w₁ - w₂‖ ≤ 1 * ‖w₁ - w₂‖)
      (by simp [← map_sub] : ‖starRingEnd ℂ w₁ - starRingEnd ℂ w₂‖ ≤ 1 * ‖w₁ - w₂‖) hr
    linarith
  have hdecomp : quadForm a20 a11 a02 w₁ - quadForm a20 a11 a02 w₂ =
      a20 * (w₁ ^ 2 - w₂ ^ 2) + a11 * (w₁ * starRingEnd ℂ w₁ - w₂ * starRingEnd ℂ w₂) +
      a02 * ((starRingEnd ℂ w₁) ^ 2 - (starRingEnd ℂ w₂) ^ 2) := by simp only [quadForm]; ring
  rw [hdecomp]
  exact le_of_le_of_eq (norm_linComb3_le (norm_sq_sub_le hw₁ hw₂) h11b
    (by simpa [← map_sub] using norm_sq_sub_le hcw₁ hcw₂)) (by ring)

private lemma norm_cubicForm0_le (h30 h12 h03 : ℂ) {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) :
    ‖cubicForm h30 0 h12 h03 w‖ ≤ (‖h30‖ + ‖h12‖ + ‖h03‖) * r ^ 3 := by
  have hr : 0 ≤ r := le_trans (norm_nonneg w) hw
  have hrew : cubicForm h30 0 h12 h03 w =
      h30 * (w ^ 3) + h12 * (w * (starRingEnd ℂ w) ^ 2) + h03 * ((starRingEnd ℂ w) ^ 3) := by
    simp only [cubicForm]; ring
  rw [hrew]
  exact norm_linComb3_le (by rw [norm_pow]; gcongr)
    (by rw [norm_mul, norm_pow, Complex.norm_conj]; calc ‖w‖ * ‖w‖ ^ 2 ≤ r * r ^ 2 := by gcongr
        _ = r ^ 3 := by ring)
    (by rw [norm_pow, Complex.norm_conj]; gcongr)

private lemma norm_cubicForm0_sub_le (h30 h12 h03 : ℂ) {w₁ w₂ : ℂ} {r : ℝ}
    (hw₁ : ‖w₁‖ ≤ r) (hw₂ : ‖w₂‖ ≤ r) :
    ‖cubicForm h30 0 h12 h03 w₁ - cubicForm h30 0 h12 h03 w₂‖ ≤
      3 * (‖h30‖ + ‖h12‖ + ‖h03‖) * r ^ 2 * ‖w₁ - w₂‖ := by
  have hr : 0 ≤ r := le_trans (norm_nonneg w₁) hw₁
  have hcw₁ : ‖starRingEnd ℂ w₁‖ ≤ r := by simpa using hw₁
  have hcw₂ : ‖starRingEnd ℂ w₂‖ ≤ r := by simpa using hw₂
  have h12b : ‖w₁ * (starRingEnd ℂ w₁) ^ 2 - w₂ * (starRingEnd ℂ w₂) ^ 2‖ ≤
      3 * r ^ 2 * ‖w₁ - w₂‖ := by
    have hcw2sq : ‖(starRingEnd ℂ w₂) ^ 2‖ ≤ r ^ 2 := by rw [norm_pow]; gcongr
    have h2cb : ‖(starRingEnd ℂ w₁) ^ 2 - (starRingEnd ℂ w₂) ^ 2‖ ≤ (2 * r) * ‖w₁ - w₂‖ := by
      simpa [← map_sub] using norm_sq_sub_le hcw₁ hcw₂
    have := norm_mul_sub_mul_le hw₁ hcw2sq (by simp : ‖w₁ - w₂‖ ≤ 1 * ‖w₁ - w₂‖) h2cb hr
    linarith
  have hdecomp : cubicForm h30 0 h12 h03 w₁ - cubicForm h30 0 h12 h03 w₂ =
      h30 * (w₁ ^ 3 - w₂ ^ 3) +
      h12 * (w₁ * (starRingEnd ℂ w₁) ^ 2 - w₂ * (starRingEnd ℂ w₂) ^ 2) +
      h03 * ((starRingEnd ℂ w₁) ^ 3 - (starRingEnd ℂ w₂) ^ 3) := by simp only [cubicForm]; ring
  rw [hdecomp]
  exact le_of_le_of_eq (norm_linComb3_le (norm_cube_sub_le hw₁ hw₂) h12b
    (by simpa [← map_sub] using norm_cube_sub_le hcw₁ hcw₂)) (by ring)

private lemma nfH2_homological_cancel {μ L20 L11 L02 : ℂ}
    (hd : HomologicalDenomsNeZero μ) (w : ℂ) :
    quadForm (nfH20 μ L20) (nfH11 μ L11) (nfH02 μ L02) (μ * w) -
      μ * quadForm (nfH20 μ L20) (nfH11 μ L11) (nfH02 μ L02) w = quadForm L20 L11 L02 w := by
  obtain ⟨d1, d2, d3, -, -, -⟩ := hd
  have h20 : nfH20 μ L20 * (μ * w) ^ 2 - μ * (nfH20 μ L20 * w ^ 2) = L20 * w ^ 2 := by
    calc _ = (L20 / (μ ^ 2 - μ)) * (μ ^ 2 - μ) * w ^ 2 := by simp only [nfH20]; ring
      _ = L20 * w ^ 2 := by rw [div_mul_cancel₀ _ d1]
  have h11 : nfH11 μ L11 * (μ * w) * starRingEnd ℂ (μ * w) -
        μ * (nfH11 μ L11 * w * starRingEnd ℂ w) = L11 * w * starRingEnd ℂ w := by
    calc _ = (L11 / (μ * starRingEnd ℂ μ - μ)) * (μ * starRingEnd ℂ μ - μ) * w *
            starRingEnd ℂ w := by simp only [nfH11, map_mul]; ring
      _ = L11 * w * starRingEnd ℂ w := by rw [div_mul_cancel₀ _ d2]
  have h02 : nfH02 μ L02 * (starRingEnd ℂ (μ * w)) ^ 2 -
        μ * (nfH02 μ L02 * (starRingEnd ℂ w) ^ 2) = L02 * (starRingEnd ℂ w) ^ 2 := by
    calc _ = (L02 / ((starRingEnd ℂ μ) ^ 2 - μ)) * ((starRingEnd ℂ μ) ^ 2 - μ) *
            (starRingEnd ℂ w) ^ 2 := by simp only [nfH02, map_mul]; ring
      _ = L02 * (starRingEnd ℂ w) ^ 2 := by rw [div_mul_cancel₀ _ d3]
  simp only [quadForm]; linear_combination h20 + h11 + h02

private lemma nfH3_homological_cancel {μ L20 L11 L02 L30 L21 L12 L03 : ℂ}
    (hd : HomologicalDenomsNeZero μ) (w : ℂ) :
    let h20 := nfH20 μ L20; let h11 := nfH11 μ L11; let h02 := nfH02 μ L02
    let h30 := nfH30 μ L20 L11 L02 L30; let h12 := nfH12 μ L20 L11 L02 L12
    let h03 := nfH03 μ L20 L11 L02 L03
    cubicForm h30 0 h12 h03 (μ * w) - μ * cubicForm h30 0 h12 h03 w +
        nfC21 μ L20 L11 L02 L21 * w ^ 2 * starRingEnd ℂ w =
      2 * L20 * w * quadForm h20 h11 h02 w +
        L11 * (w * starRingEnd ℂ (quadForm h20 h11 h02 w) +
          starRingEnd ℂ w * quadForm h20 h11 h02 w) +
        2 * L02 * starRingEnd ℂ w * starRingEnd ℂ (quadForm h20 h11 h02 w) +
        cubicForm L30 L21 L12 L03 w := by
  obtain ⟨-, -, -, d4, d5, d6⟩ := hd
  have h30 : nfH30 μ L20 L11 L02 L30 * (μ * w) ^ 3 -
        μ * (nfH30 μ L20 L11 L02 L30 * w ^ 3) = nfC30 μ L20 L11 L02 L30 * w ^ 3 := by
    calc _ = (nfC30 μ L20 L11 L02 L30 / (μ ^ 3 - μ)) * (μ ^ 3 - μ) * w ^ 3 := by
          simp only [nfH30]; ring
      _ = nfC30 μ L20 L11 L02 L30 * w ^ 3 := by rw [div_mul_cancel₀ _ d4]
  have h12 : nfH12 μ L20 L11 L02 L12 * (μ * w) * (starRingEnd ℂ (μ * w)) ^ 2 -
        μ * (nfH12 μ L20 L11 L02 L12 * w * (starRingEnd ℂ w) ^ 2) =
      nfC12 μ L20 L11 L02 L12 * w * (starRingEnd ℂ w) ^ 2 := by
    calc _ = (nfC12 μ L20 L11 L02 L12 / (μ * (starRingEnd ℂ μ) ^ 2 - μ)) *
            (μ * (starRingEnd ℂ μ) ^ 2 - μ) * w * (starRingEnd ℂ w) ^ 2 := by
          simp only [nfH12, map_mul]; ring
      _ = nfC12 μ L20 L11 L02 L12 * w * (starRingEnd ℂ w) ^ 2 := by rw [div_mul_cancel₀ _ d5]
  have h03 : nfH03 μ L20 L11 L02 L03 * (starRingEnd ℂ (μ * w)) ^ 3 -
        μ * (nfH03 μ L20 L11 L02 L03 * (starRingEnd ℂ w) ^ 3) =
      nfC03 μ L20 L11 L02 L03 * (starRingEnd ℂ w) ^ 3 := by
    calc _ = (nfC03 μ L20 L11 L02 L03 / ((starRingEnd ℂ μ) ^ 3 - μ)) *
            ((starRingEnd ℂ μ) ^ 3 - μ) * (starRingEnd ℂ w) ^ 3 := by
          simp only [nfH03, map_mul]; ring
      _ = nfC03 μ L20 L11 L02 L03 * (starRingEnd ℂ w) ^ 3 := by rw [div_mul_cancel₀ _ d6]
  have hsum : cubicForm (nfH30 μ L20 L11 L02 L30) 0 (nfH12 μ L20 L11 L02 L12)
        (nfH03 μ L20 L11 L02 L03) (μ * w) -
      μ * cubicForm (nfH30 μ L20 L11 L02 L30) 0 (nfH12 μ L20 L11 L02 L12)
        (nfH03 μ L20 L11 L02 L03) w =
      nfC30 μ L20 L11 L02 L30 * w ^ 3 + nfC12 μ L20 L11 L02 L12 * w * (starRingEnd ℂ w) ^ 2 +
        nfC03 μ L20 L11 L02 L03 * (starRingEnd ℂ w) ^ 3 := by
    simp only [cubicForm]; linear_combination h30 + h12 + h03
  dsimp only; rw [hsum]
  simp only [nfC30, nfC21, nfC12, nfC03, quadForm, cubicForm, map_add, map_mul, map_pow,
    Complex.conj_conj]
  ring

private lemma normalFormRemainder_eq_higherOrder {μ L20 L11 L02 L30 L21 L12 L03 : ℂ}
    (hd : HomologicalDenomsNeZero μ) (w : ℂ) :
    let h20 := nfH20 μ L20; let h11 := nfH11 μ L11; let h02 := nfH02 μ L02
    let h30 := nfH30 μ L20 L11 L02 L30; let h12 := nfH12 μ L20 L11 L02 L12
    let h03 := nfH03 μ L20 L11 L02 L03; let c21 := nfC21 μ L20 L11 L02 L21
    let H2 := quadForm h20 h11 h02 w; let H3 := cubicForm h30 0 h12 h03 w
    let H := H2 + H3; let C := c21 * w ^ 2 * starRingEnd ℂ w
    normalFormRemainder μ L20 L11 L02 L30 L21 L12 L03 w =
      ((quadForm L20 L11 L02 (w + H3) - quadForm L20 L11 L02 w) +
        (quadForm L20 L11 L02 H - quadForm L20 L11 L02 H3)) +
      (cubicForm L30 L21 L12 L03 (w + H) - cubicForm L30 L21 L12 L03 w) -
      (quadForm h20 h11 h02 (μ * w + C) - quadForm h20 h11 h02 (μ * w)) -
      (cubicForm h30 0 h12 h03 (μ * w + C) - cubicForm h30 0 h12 h03 (μ * w)) := by
  dsimp only
  have hΦ : ∀ z, normalFormChange μ L20 L11 L02 L30 L12 L03 z =
      z + (quadForm (nfH20 μ L20) (nfH11 μ L11) (nfH02 μ L02) z +
        cubicForm (nfH30 μ L20 L11 L02 L30) 0 (nfH12 μ L20 L11 L02 L12)
          (nfH03 μ L20 L11 L02 L03) z) := fun z ↦ by
    simp only [normalFormChange, quadForm, cubicForm]; ring
  have hP : ∀ z, complexCubicJet μ L20 L11 L02 L30 L21 L12 L03 z =
      μ * z + quadForm L20 L11 L02 z + cubicForm L30 L21 L12 L03 z := fun z ↦ by
    simp only [complexCubicJet, quadForm, cubicForm]; ring
  have h2c := nfH2_homological_cancel (L20 := L20) (L11 := L11) (L02 := L02) hd w
  have h3c := nfH3_homological_cancel (L20 := L20) (L11 := L11) (L02 := L02)
    (L30 := L30) (L21 := L21) (L12 := L12) (L03 := L03) hd w
  dsimp only at h3c
  rw [normalFormRemainder, hP, hΦ, hΦ]
  simp only [quadForm, map_add] at h2c h3c ⊢
  linear_combination -h2c - h3c

private lemma norm_bilin_pert_sub_le
    {a₁ a₂ b₁ b₂ α₁ α₂ β₁ β₂ : ℂ} {Au Ah Bu Bh d : ℝ}
    (ha1 : ‖a₁‖ ≤ Au) (hb2 : ‖b₂‖ ≤ Au) (hα1 : ‖α₁‖ ≤ Ah) (hβ2 : ‖β₂‖ ≤ Ah)
    (hda : ‖a₁ - a₂‖ ≤ Bu * d) (hdb : ‖b₁ - b₂‖ ≤ Bu * d)
    (hdα : ‖α₁ - α₂‖ ≤ Bh * d) (hdβ : ‖β₁ - β₂‖ ≤ Bh * d)
    (hAu : 0 ≤ Au) (hAh : 0 ≤ Ah) (hBh : 0 ≤ Bh) (hd : 0 ≤ d) :
    ‖((a₁ + α₁) * (b₁ + β₁) - a₁ * b₁) - ((a₂ + α₂) * (b₂ + β₂) - a₂ * b₂)‖ ≤
      (2 * (Au + Ah) * Bh + 2 * (Bu + Bh) * Ah) * d := by
  have hsplit : ((a₁ + α₁) * (b₁ + β₁) - a₁ * b₁) - ((a₂ + α₂) * (b₂ + β₂) - a₂ * b₂) =
      (α₁ * (b₁ + β₁) - α₂ * (b₂ + β₂)) + (a₁ * β₁ - a₂ * β₂) := by ring
  rw [hsplit]
  have hbβ2 : ‖b₂ + β₂‖ ≤ Au + Ah := le_trans (norm_add_le _ _) (add_le_add hb2 hβ2)
  have hdbβ : ‖(b₁ + β₁) - (b₂ + β₂)‖ ≤ (Bu + Bh) * d := by
    have : (b₁ + β₁) - (b₂ + β₂) = (b₁ - b₂) + (β₁ - β₂) := by ring
    rw [this]; linarith [norm_add_le (b₁ - b₂) (β₁ - β₂)]
  have h1 := norm_mul_sub_mul_le hα1 hbβ2 hdα hdbβ hAh
  have h2 := norm_mul_sub_mul_le ha1 hβ2 hda hdβ hAu
  have : 0 ≤ (Ah * Bh + Bh * Ah) * d := by positivity
  linarith [norm_add_le (α₁ * (b₁ + β₁) - α₂ * (b₂ + β₂)) (a₁ * β₁ - a₂ * β₂)]

private lemma norm_trilin_pert_sub_le
    {a₁ a₂ b₁ b₂ c₁ c₂ α₁ α₂ β₁ β₂ γ₁ γ₂ : ℂ} {Au Ah Bu Bh d : ℝ}
    (ha1 : ‖a₁‖ ≤ Au) (ha2 : ‖a₂‖ ≤ Au) (hb1 : ‖b₁‖ ≤ Au) (hb2 : ‖b₂‖ ≤ Au) (hc2 : ‖c₂‖ ≤ Au)
    (hα1 : ‖α₁‖ ≤ Ah) (hβ1 : ‖β₁‖ ≤ Ah) (hγ1 : ‖γ₁‖ ≤ Ah) (hβ2 : ‖β₂‖ ≤ Ah) (hγ2 : ‖γ₂‖ ≤ Ah)
    (hda : ‖a₁ - a₂‖ ≤ Bu * d) (hdb : ‖b₁ - b₂‖ ≤ Bu * d) (hdc : ‖c₁ - c₂‖ ≤ Bu * d)
    (hdα : ‖α₁ - α₂‖ ≤ Bh * d) (hdβ : ‖β₁ - β₂‖ ≤ Bh * d) (hdγ : ‖γ₁ - γ₂‖ ≤ Bh * d)
    (hAu : 0 ≤ Au) (hAh : 0 ≤ Ah) (hBh : 0 ≤ Bh) (hd : 0 ≤ d) :
    ‖((a₁ + α₁) * (b₁ + β₁) * (c₁ + γ₁) - a₁ * b₁ * c₁) -
      ((a₂ + α₂) * (b₂ + β₂) * (c₂ + γ₂) - a₂ * b₂ * c₂)‖ ≤
      (3 * (Au + Ah) ^ 2 * Bh + 6 * (Au + Ah) * Ah * (Bu + Bh)) * d := by
  have hbd : ∀ {x y : ℂ}, ‖x‖ ≤ Au → ‖y‖ ≤ Ah → ‖x + y‖ ≤ Au + Ah :=
    fun hx hy ↦ le_trans (norm_add_le _ _) (add_le_add hx hy)
  have hdif : ∀ {x₁ x₂ y₁ y₂ : ℂ}, ‖x₁ - x₂‖ ≤ Bu * d → ‖y₁ - y₂‖ ≤ Bh * d →
      ‖(x₁ + y₁) - (x₂ + y₂)‖ ≤ (Bu + Bh) * d := by
    intro x₁ x₂ y₁ y₂ hx hy
    have : (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by ring
    rw [this]; linarith [norm_add_le (x₁ - x₂) (y₁ - y₂)]
  have hterm : ∀ {p₁ p₂ q₁ q₂ r₁ r₂ : ℂ}, ‖p₁‖ ≤ Ah → ‖p₁ - p₂‖ ≤ Bh * d →
      ‖q₁‖ ≤ Au + Ah → ‖q₂‖ ≤ Au + Ah → ‖q₁ - q₂‖ ≤ (Bu + Bh) * d →
      ‖r₂‖ ≤ Au + Ah → ‖r₁ - r₂‖ ≤ (Bu + Bh) * d →
      ‖p₁ * (q₁ * r₁) - p₂ * (q₂ * r₂)‖ ≤
        ((Au + Ah) ^ 2 * Bh + 2 * (Au + Ah) * Ah * (Bu + Bh)) * d := by
    intro p₁ p₂ q₁ q₂ r₁ r₂ hp1 hdp hq1 hq2 hdq hr2 hdr
    have hqr_b : ‖q₂ * r₂‖ ≤ (Au + Ah) ^ 2 := by rw [norm_mul, sq]; gcongr
    have hqr_d : ‖q₁ * r₁ - q₂ * r₂‖ ≤ (2 * (Au + Ah) * (Bu + Bh)) * d := by
      have := norm_mul_sub_mul_le hq1 hr2 hdq hdr (by linarith); linarith
    have := norm_mul_sub_mul_le hp1 hqr_b hdp hqr_d hAh; linarith
  have hsplit : ((a₁ + α₁) * (b₁ + β₁) * (c₁ + γ₁) - a₁ * b₁ * c₁) -
      ((a₂ + α₂) * (b₂ + β₂) * (c₂ + γ₂) - a₂ * b₂ * c₂) =
      1 * (α₁ * ((b₁ + β₁) * (c₁ + γ₁)) - α₂ * ((b₂ + β₂) * (c₂ + γ₂))) +
      1 * (β₁ * (a₁ * (c₁ + γ₁)) - β₂ * (a₂ * (c₂ + γ₂))) +
      1 * (γ₁ * (a₁ * b₁) - γ₂ * (a₂ * b₂)) := by ring
  rw [hsplit]
  have h1 := hterm hα1 hdα (hbd hb1 hβ1) (hbd hb2 hβ2) (hdif hdb hdβ) (hbd hc2 hγ2) (hdif hdc hdγ)
  have h2 := hterm (q₁ := a₁) (q₂ := a₂) hβ1 hdβ (by linarith) (by linarith) (by nlinarith)
    (hbd hc2 hγ2) (hdif hdc hdγ)
  have h3 := hterm (q₁ := a₁) (q₂ := a₂) (r₁ := b₁) (r₂ := b₂) hγ1 hdγ
    (by linarith) (by linarith) (by nlinarith) (by linarith) (by nlinarith)
  have hlin := norm_linComb3_le (a₁ := 1) (a₂ := 1) (a₃ := 1) h1 h2 h3
  simp only [norm_one] at hlin; linarith

private lemma norm_quadForm_pert_sub_le (a20 a11 a02 : ℂ) {u₁ u₂ h₁ h₂ : ℂ} {Au Ah Bu Bh d : ℝ}
    (hu₁ : ‖u₁‖ ≤ Au) (hu₂ : ‖u₂‖ ≤ Au) (hh₁ : ‖h₁‖ ≤ Ah) (hh₂ : ‖h₂‖ ≤ Ah)
    (hdu : ‖u₁ - u₂‖ ≤ Bu * d) (hdh : ‖h₁ - h₂‖ ≤ Bh * d)
    (hAu : 0 ≤ Au) (hAh : 0 ≤ Ah) (hBh : 0 ≤ Bh) (hd : 0 ≤ d) :
    ‖(quadForm a20 a11 a02 (u₁ + h₁) - quadForm a20 a11 a02 u₁) -
      (quadForm a20 a11 a02 (u₂ + h₂) - quadForm a20 a11 a02 u₂)‖ ≤
      (‖a20‖ + ‖a11‖ + ‖a02‖) * (2 * (Au + Ah) * Bh + 2 * (Bu + Bh) * Ah) * d := by
  have hcu₁ : ‖starRingEnd ℂ u₁‖ ≤ Au := by simpa using hu₁
  have hcu₂ : ‖starRingEnd ℂ u₂‖ ≤ Au := by simpa using hu₂
  have hch₁ : ‖starRingEnd ℂ h₁‖ ≤ Ah := by simpa using hh₁
  have hch₂ : ‖starRingEnd ℂ h₂‖ ≤ Ah := by simpa using hh₂
  have hdcu : ‖starRingEnd ℂ u₁ - starRingEnd ℂ u₂‖ ≤ Bu * d := by simpa [← map_sub] using hdu
  have hdch : ‖starRingEnd ℂ h₁ - starRingEnd ℂ h₂‖ ≤ Bh * d := by simpa [← map_sub] using hdh
  have hrew :
      (quadForm a20 a11 a02 (u₁ + h₁) - quadForm a20 a11 a02 u₁) -
      (quadForm a20 a11 a02 (u₂ + h₂) - quadForm a20 a11 a02 u₂) =
      a20 * (((u₁ + h₁) * (u₁ + h₁) - u₁ * u₁) - ((u₂ + h₂) * (u₂ + h₂) - u₂ * u₂)) +
      a11 * (((u₁ + h₁) * (starRingEnd ℂ u₁ + starRingEnd ℂ h₁) - u₁ * starRingEnd ℂ u₁) -
        ((u₂ + h₂) * (starRingEnd ℂ u₂ + starRingEnd ℂ h₂) - u₂ * starRingEnd ℂ u₂)) +
      a02 * (((starRingEnd ℂ u₁ + starRingEnd ℂ h₁) * (starRingEnd ℂ u₁ + starRingEnd ℂ h₁) -
          starRingEnd ℂ u₁ * starRingEnd ℂ u₁) -
        ((starRingEnd ℂ u₂ + starRingEnd ℂ h₂) * (starRingEnd ℂ u₂ + starRingEnd ℂ h₂) -
          starRingEnd ℂ u₂ * starRingEnd ℂ u₂)) := by simp only [quadForm, map_add]; ring
  rw [hrew]
  exact le_of_le_of_eq (norm_linComb3_le
    (norm_bilin_pert_sub_le hu₁ hu₂ hh₁ hh₂ hdu hdu hdh hdh hAu hAh hBh hd)
    (norm_bilin_pert_sub_le hu₁ hcu₂ hh₁ hch₂ hdu hdcu hdh hdch hAu hAh hBh hd)
    (norm_bilin_pert_sub_le hcu₁ hcu₂ hch₁ hch₂ hdcu hdcu hdch hdch hAu hAh hBh hd)) (by ring)

private lemma norm_cubicForm_pert_sub_le (a30 a21 a12 a03 : ℂ) {u₁ u₂ h₁ h₂ : ℂ}
    {Au Ah Bu Bh d : ℝ} (hu₁ : ‖u₁‖ ≤ Au) (hu₂ : ‖u₂‖ ≤ Au) (hh₁ : ‖h₁‖ ≤ Ah) (hh₂ : ‖h₂‖ ≤ Ah)
    (hdu : ‖u₁ - u₂‖ ≤ Bu * d) (hdh : ‖h₁ - h₂‖ ≤ Bh * d)
    (hAu : 0 ≤ Au) (hAh : 0 ≤ Ah) (hBh : 0 ≤ Bh) (hd : 0 ≤ d) :
    ‖(cubicForm a30 a21 a12 a03 (u₁ + h₁) - cubicForm a30 a21 a12 a03 u₁) -
      (cubicForm a30 a21 a12 a03 (u₂ + h₂) - cubicForm a30 a21 a12 a03 u₂)‖ ≤
      (‖a30‖ + ‖a21‖ + ‖a12‖ + ‖a03‖) *
        (3 * (Au + Ah) ^ 2 * Bh + 6 * (Au + Ah) * Ah * (Bu + Bh)) * d := by
  have hcu₁ : ‖starRingEnd ℂ u₁‖ ≤ Au := by simpa using hu₁
  have hcu₂ : ‖starRingEnd ℂ u₂‖ ≤ Au := by simpa using hu₂
  have hch₁ : ‖starRingEnd ℂ h₁‖ ≤ Ah := by simpa using hh₁
  have hch₂ : ‖starRingEnd ℂ h₂‖ ≤ Ah := by simpa using hh₂
  have hdcu : ‖starRingEnd ℂ u₁ - starRingEnd ℂ u₂‖ ≤ Bu * d := by simpa [← map_sub] using hdu
  have hdch : ‖starRingEnd ℂ h₁ - starRingEnd ℂ h₂‖ ≤ Bh * d := by simpa [← map_sub] using hdh
  set cu₁ := starRingEnd ℂ u₁; set cu₂ := starRingEnd ℂ u₂
  set ch₁ := starRingEnd ℂ h₁; set ch₂ := starRingEnd ℂ h₂
  have hrew :
      (cubicForm a30 a21 a12 a03 (u₁ + h₁) - cubicForm a30 a21 a12 a03 u₁) -
      (cubicForm a30 a21 a12 a03 (u₂ + h₂) - cubicForm a30 a21 a12 a03 u₂) =
      a30 * (((u₁ + h₁) * (u₁ + h₁) * (u₁ + h₁) - u₁ * u₁ * u₁) -
        ((u₂ + h₂) * (u₂ + h₂) * (u₂ + h₂) - u₂ * u₂ * u₂)) +
      a21 * (((u₁ + h₁) * (u₁ + h₁) * (cu₁ + ch₁) - u₁ * u₁ * cu₁) -
        ((u₂ + h₂) * (u₂ + h₂) * (cu₂ + ch₂) - u₂ * u₂ * cu₂)) +
      a12 * (((u₁ + h₁) * (cu₁ + ch₁) * (cu₁ + ch₁) - u₁ * cu₁ * cu₁) -
        ((u₂ + h₂) * (cu₂ + ch₂) * (cu₂ + ch₂) - u₂ * cu₂ * cu₂)) +
      a03 * (((cu₁ + ch₁) * (cu₁ + ch₁) * (cu₁ + ch₁) - cu₁ * cu₁ * cu₁) -
        ((cu₂ + ch₂) * (cu₂ + ch₂) * (cu₂ + ch₂) - cu₂ * cu₂ * cu₂)) := by
    simp only [cubicForm, cu₁, cu₂, ch₁, ch₂, map_add]; ring
  rw [hrew]
  exact le_of_le_of_eq (norm_linComb4_le
    (norm_trilin_pert_sub_le hu₁ hu₂ hu₁ hu₂ hu₂ hh₁ hh₁ hh₁ hh₂ hh₂ hdu hdu hdu hdh hdh hdh
      hAu hAh hBh hd)
    (norm_trilin_pert_sub_le hu₁ hu₂ hu₁ hu₂ hcu₂ hh₁ hh₁ hch₁ hh₂ hch₂ hdu hdu hdcu hdh hdh hdch
      hAu hAh hBh hd)
    (norm_trilin_pert_sub_le hu₁ hu₂ hcu₁ hcu₂ hcu₂ hh₁ hch₁ hch₁ hch₂ hch₂ hdu hdcu hdcu hdh hdch
      hdch hAu hAh hBh hd)
    (norm_trilin_pert_sub_le hcu₁ hcu₂ hcu₁ hcu₂ hcu₂ hch₁ hch₁ hch₁ hch₂ hch₂ hdcu hdcu hdcu hdch
      hdch hdch hAu hAh hBh hd)) (by ring)

/-- Explicit $O(r^3)$ Lipschitz bound on the fourth-order conjugacy remainder
`normalFormRemainder` on any ball $\|w_1\|, \|w_2\| \le r \le 1$ when all six homological
denominators are nonzero. -/
theorem norm_normalFormRemainder_sub_le {μ L20 L11 L02 L30 L21 L12 L03 : ℂ}
    (hd : HomologicalDenomsNeZero μ) {w₁ w₂ : ℂ} {r : ℝ}
    (hr1 : r ≤ 1) (hw₁ : ‖w₁‖ ≤ r) (hw₂ : ‖w₂‖ ≤ r) :
    ‖normalFormRemainder μ L20 L11 L02 L30 L21 L12 L03 w₁ -
        normalFormRemainder μ L20 L11 L02 L30 L21 L12 L03 w₂‖ ≤
      normalFormRemainderBound μ L20 L11 L02 L30 L21 L12 L03 * r ^ 3 * ‖w₁ - w₂‖ := by
  have hr : 0 ≤ r := le_trans (norm_nonneg w₁) hw₁
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr3 : r ^ 3 ≤ r ^ 2 := by nlinarith
  have hr4 : r ^ 4 ≤ r ^ 3 := by nlinarith [pow_nonneg hr 3]
  have hd0 : 0 ≤ ‖w₁ - w₂‖ := norm_nonneg _
  set h20 := nfH20 μ L20; set h11 := nfH11 μ L11; set h02 := nfH02 μ L02
  set h30 := nfH30 μ L20 L11 L02 L30; set h12 := nfH12 μ L20 L11 L02 L12
  set h03 := nfH03 μ L20 L11 L02 L03; set c21 := nfC21 μ L20 L11 L02 L21
  set B2 := normalFormQuadNorm μ L20 L11 L02
  set B3 := normalFormCubicNorm μ L20 L11 L02 L30 L12 L03
  set M := B2 + B3; set Q2 := ‖L20‖ + ‖L11‖ + ‖L02‖; set Q3 := ‖L30‖ + ‖L21‖ + ‖L12‖ + ‖L03‖
  set c := ‖c21‖; set K := ‖μ‖ + c
  have hB2 := normalFormQuadNorm_nonneg μ L20 L11 L02
  have hB3 := normalFormCubicNorm_nonneg μ L20 L11 L02 L30 L12 L03
  have hM : 0 ≤ M := add_nonneg hB2 hB3
  have hc : 0 ≤ c := norm_nonneg _
  have hQ2 : 0 ≤ Q2 := by positivity
  have hQ3 : 0 ≤ Q3 := by positivity
  set H2₁ := quadForm h20 h11 h02 w₁; set H2₂ := quadForm h20 h11 h02 w₂
  set H3₁ := cubicForm h30 0 h12 h03 w₁; set H3₂ := cubicForm h30 0 h12 h03 w₂
  set H₁ := H2₁ + H3₁; set H₂ := H2₂ + H3₂
  set C₁ := c21 * w₁ ^ 2 * starRingEnd ℂ w₁; set C₂ := c21 * w₂ ^ 2 * starRingEnd ℂ w₂
  have hH2₁ : ‖H2₁‖ ≤ B2 * r ^ 2 := norm_quadForm_le h20 h11 h02 hw₁
  have hH2₂ : ‖H2₂‖ ≤ B2 * r ^ 2 := norm_quadForm_le h20 h11 h02 hw₂
  have hdH2 : ‖H2₁ - H2₂‖ ≤ 2 * B2 * r * ‖w₁ - w₂‖ := norm_quadForm_sub_le h20 h11 h02 hw₁ hw₂
  have hH3₁ : ‖H3₁‖ ≤ B3 * r ^ 3 := norm_cubicForm0_le h30 h12 h03 hw₁
  have hH3₂ : ‖H3₂‖ ≤ B3 * r ^ 3 := norm_cubicForm0_le h30 h12 h03 hw₂
  have hdH3 : ‖H3₁ - H3₂‖ ≤ 3 * B3 * r ^ 2 * ‖w₁ - w₂‖ :=
    norm_cubicForm0_sub_le h30 h12 h03 hw₁ hw₂
  have hH₁ : ‖H₁‖ ≤ M * r ^ 2 := by
    have : B3 * r ^ 3 ≤ B3 * r ^ 2 := by gcongr
    linarith [norm_add_le H2₁ H3₁]
  have hH₂ : ‖H₂‖ ≤ M * r ^ 2 := by
    have : B3 * r ^ 3 ≤ B3 * r ^ 2 := by gcongr
    linarith [norm_add_le H2₂ H3₂]
  have hdH : ‖H₁ - H₂‖ ≤ (2 * B2 + 3 * B3) * r * ‖w₁ - w₂‖ := by
    have : H₁ - H₂ = (H2₁ - H2₂) + (H3₁ - H3₂) := by ring
    rw [this]; have : 3 * B3 * r ^ 2 * ‖w₁ - w₂‖ ≤ 3 * B3 * r * ‖w₁ - w₂‖ := by gcongr
    linarith [norm_add_le (H2₁ - H2₂) (H3₁ - H3₂)]
  have hC₁ : ‖C₁‖ ≤ c * r ^ 3 := by
    calc ‖C₁‖ = c * ‖w₁‖ ^ 2 * ‖w₁‖ := by simp [C₁, c, norm_pow]
      _ ≤ c * r ^ 2 * r := by gcongr
      _ = c * r ^ 3 := by ring
  have hC₂ : ‖C₂‖ ≤ c * r ^ 3 := by
    calc ‖C₂‖ = c * ‖w₂‖ ^ 2 * ‖w₂‖ := by simp [C₂, c, norm_pow]
      _ ≤ c * r ^ 2 * r := by gcongr
      _ = c * r ^ 3 := by ring
  have hdw1 : ‖w₁ - w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by simp
  have hcw₂ : ‖starRingEnd ℂ w₂‖ ≤ r := by simpa using hw₂
  have hdcw : ‖starRingEnd ℂ w₁ - starRingEnd ℂ w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by simp [← map_sub]
  have hdC : ‖C₁ - C₂‖ ≤ 3 * c * r ^ 2 * ‖w₁ - w₂‖ := by
    have h2b := norm_sq_sub_le hw₁ hw₂
    have h1sq : ‖w₁ ^ 2‖ ≤ r ^ 2 := by rw [norm_pow]; gcongr
    have hmono : ‖w₁ ^ 2 * starRingEnd ℂ w₁ - w₂ ^ 2 * starRingEnd ℂ w₂‖ ≤
        3 * r ^ 2 * ‖w₁ - w₂‖ := by
      have := norm_mul_sub_mul_le h1sq hcw₂ h2b hdcw (sq_nonneg r); linarith
    have : C₁ - C₂ = c21 * (w₁ ^ 2 * starRingEnd ℂ w₁ - w₂ ^ 2 * starRingEnd ℂ w₂) := by
      simp only [C₁, C₂]; ring
    rw [this, norm_mul]
    calc c * ‖w₁ ^ 2 * starRingEnd ℂ w₁ - w₂ ^ 2 * starRingEnd ℂ w₂‖
        ≤ c * (3 * r ^ 2 * ‖w₁ - w₂‖) := by gcongr
      _ = 3 * c * r ^ 2 * ‖w₁ - w₂‖ := by ring
  have hμw₁ : ‖μ * w₁‖ ≤ ‖μ‖ * r := by rw [norm_mul]; gcongr
  have hμw₂ : ‖μ * w₂‖ ≤ ‖μ‖ * r := by rw [norm_mul]; gcongr
  have hdμw : ‖μ * w₁ - μ * w₂‖ ≤ ‖μ‖ * ‖w₁ - w₂‖ := by rw [← mul_sub, norm_mul]
  rw [normalFormRemainder_eq_higherOrder hd w₁, normalFormRemainder_eq_higherOrder hd w₂]
  have hf1 : r + M * r ^ 2 ≤ (1 + M) * r := by
    calc r + M * r ^ 2 ≤ r + M * r := by gcongr
      _ = (1 + M) * r := by ring
  have hf2 : 1 + (2 * B2 + 3 * B3) * r ≤ 1 + 2 * B2 + 3 * B3 := by
    calc 1 + (2 * B2 + 3 * B3) * r ≤ 1 + (2 * B2 + 3 * B3) * 1 := by gcongr
      _ = 1 + 2 * B2 + 3 * B3 := by ring
  have hf1' : r + B3 * r ^ 3 ≤ (1 + M) * r := by
    have : B3 * r ^ 3 ≤ M * r ^ 2 := le_trans (by gcongr) (by gcongr; linarith)
    linarith
  have hf3 : 1 + 3 * B3 * r ^ 2 ≤ 1 + 3 * B3 := by
    calc 1 + 3 * B3 * r ^ 2 ≤ 1 + 3 * B3 * 1 := by gcongr; exact le_trans hr2 hr1
      _ = 1 + 3 * B3 := by ring
  have hKr : ‖μ‖ * r + c * r ^ 3 ≤ K * r := by
    calc ‖μ‖ * r + c * r ^ 3 ≤ ‖μ‖ * r + c * r := by gcongr; exact le_trans hr3 hr2
      _ = K * r := by ring
  have hμ3c : ‖μ‖ + 3 * c * r ^ 2 ≤ ‖μ‖ + 3 * c := by
    calc ‖μ‖ + 3 * c * r ^ 2 ≤ ‖μ‖ + 3 * c * 1 := by gcongr; exact le_trans hr2 hr1
      _ = ‖μ‖ + 3 * c := by ring
  have hPieceI :
      ‖((quadForm L20 L11 L02 (w₁ + H3₁) - quadForm L20 L11 L02 w₁) +
          (quadForm L20 L11 L02 H₁ - quadForm L20 L11 L02 H3₁)) -
        ((quadForm L20 L11 L02 (w₂ + H3₂) - quadForm L20 L11 L02 w₂) +
          (quadForm L20 L11 L02 H₂ - quadForm L20 L11 L02 H3₂))‖ ≤
      Q2 * (2 * (1 + M) * (3 * B3) + 2 * (1 + 3 * B3) * B3 +
        2 * M * (2 * B2 + 3 * B3) * 3) * r ^ 3 * ‖w₁ - w₂‖ := by
    have hIa0 := norm_quadForm_pert_sub_le L20 L11 L02 hw₁ hw₂ hH3₁ hH3₂ hdw1 hdH3
      hr (by positivity) (by positivity) hd0
    have hIa : ‖(quadForm L20 L11 L02 (w₁ + H3₁) - quadForm L20 L11 L02 w₁) -
        (quadForm L20 L11 L02 (w₂ + H3₂) - quadForm L20 L11 L02 w₂)‖ ≤
        Q2 * (2 * (1 + M) * (3 * B3) + 2 * (1 + 3 * B3) * B3) * r ^ 3 * ‖w₁ - w₂‖ := by
      calc _ ≤ Q2 * (2 * (r + B3 * r ^ 3) * (3 * B3 * r ^ 2) +
            2 * (1 + 3 * B3 * r ^ 2) * (B3 * r ^ 3)) * ‖w₁ - w₂‖ := hIa0
        _ ≤ Q2 * (2 * ((1 + M) * r) * (3 * B3 * r ^ 2) +
            2 * (1 + 3 * B3) * (B3 * r ^ 3)) * ‖w₁ - w₂‖ := by gcongr
        _ = _ := by ring
    have hIb1 : ‖quadForm L20 L11 L02 H₁ - quadForm L20 L11 L02 H₂‖ ≤
        2 * Q2 * M * (2 * B2 + 3 * B3) * r ^ 3 * ‖w₁ - w₂‖ := by
      calc _ ≤ 2 * Q2 * (M * r ^ 2) * ‖H₁ - H₂‖ := norm_quadForm_sub_le L20 L11 L02 hH₁ hH₂
        _ ≤ 2 * Q2 * (M * r ^ 2) * ((2 * B2 + 3 * B3) * r * ‖w₁ - w₂‖) := by gcongr
        _ = _ := by ring
    have hH3₁' : ‖H3₁‖ ≤ M * r ^ 2 :=
      le_trans hH3₁ (le_trans (by gcongr) (by gcongr; linarith))
    have hH3₂' : ‖H3₂‖ ≤ M * r ^ 2 :=
      le_trans hH3₂ (le_trans (by gcongr) (by gcongr; linarith))
    have hdH3' : ‖H3₁ - H3₂‖ ≤ (2 * B2 + 3 * B3) * r * ‖w₁ - w₂‖ :=
      le_trans hdH3 (le_trans (by gcongr) (by gcongr; linarith))
    have hIb2 : ‖quadForm L20 L11 L02 H3₁ - quadForm L20 L11 L02 H3₂‖ ≤
        2 * Q2 * M * (2 * B2 + 3 * B3) * r ^ 3 * ‖w₁ - w₂‖ := by
      calc _ ≤ 2 * Q2 * (M * r ^ 2) * ‖H3₁ - H3₂‖ := norm_quadForm_sub_le L20 L11 L02 hH3₁' hH3₂'
        _ ≤ 2 * Q2 * (M * r ^ 2) * ((2 * B2 + 3 * B3) * r * ‖w₁ - w₂‖) := by gcongr
        _ = _ := by ring
    have hre : ((quadForm L20 L11 L02 (w₁ + H3₁) - quadForm L20 L11 L02 w₁) +
          (quadForm L20 L11 L02 H₁ - quadForm L20 L11 L02 H3₁)) -
        ((quadForm L20 L11 L02 (w₂ + H3₂) - quadForm L20 L11 L02 w₂) +
          (quadForm L20 L11 L02 H₂ - quadForm L20 L11 L02 H3₂)) =
        ((quadForm L20 L11 L02 (w₁ + H3₁) - quadForm L20 L11 L02 w₁) -
          (quadForm L20 L11 L02 (w₂ + H3₂) - quadForm L20 L11 L02 w₂)) +
        ((quadForm L20 L11 L02 H₁ - quadForm L20 L11 L02 H₂) -
          (quadForm L20 L11 L02 H3₁ - quadForm L20 L11 L02 H3₂)) := by ring
    rw [hre]
    have hnn : 0 ≤ 2 * Q2 * M * (2 * B2 + 3 * B3) * r ^ 3 * ‖w₁ - w₂‖ := by positivity
    linarith [norm_add_le
      ((quadForm L20 L11 L02 (w₁ + H3₁) - quadForm L20 L11 L02 w₁) -
        (quadForm L20 L11 L02 (w₂ + H3₂) - quadForm L20 L11 L02 w₂))
      ((quadForm L20 L11 L02 H₁ - quadForm L20 L11 L02 H₂) -
        (quadForm L20 L11 L02 H3₁ - quadForm L20 L11 L02 H3₂)),
      norm_sub_le (quadForm L20 L11 L02 H₁ - quadForm L20 L11 L02 H₂)
        (quadForm L20 L11 L02 H3₁ - quadForm L20 L11 L02 H3₂)]
  have hPieceII :
      ‖(cubicForm L30 L21 L12 L03 (w₁ + H₁) - cubicForm L30 L21 L12 L03 w₁) -
        (cubicForm L30 L21 L12 L03 (w₂ + H₂) - cubicForm L30 L21 L12 L03 w₂)‖ ≤
      Q3 * (3 * (1 + M) ^ 2 * (2 * B2 + 3 * B3) +
        6 * (1 + M) * M * (1 + 2 * B2 + 3 * B3)) * r ^ 3 * ‖w₁ - w₂‖ := by
    have h0 := norm_cubicForm_pert_sub_le L30 L21 L12 L03 hw₁ hw₂ hH₁ hH₂ hdw1 hdH
      hr (by positivity) (by positivity) hd0
    calc _ ≤ Q3 * (3 * (r + M * r ^ 2) ^ 2 * ((2 * B2 + 3 * B3) * r) +
          6 * (r + M * r ^ 2) * (M * r ^ 2) * (1 + (2 * B2 + 3 * B3) * r)) * ‖w₁ - w₂‖ := h0
      _ ≤ Q3 * (3 * ((1 + M) * r) ^ 2 * ((2 * B2 + 3 * B3) * r) +
          6 * ((1 + M) * r) * (M * r ^ 2) * (1 + 2 * B2 + 3 * B3)) * ‖w₁ - w₂‖ := by gcongr
      _ = _ := by ring
  have hPieceIII :
      ‖(quadForm h20 h11 h02 (μ * w₁ + C₁) - quadForm h20 h11 h02 (μ * w₁)) -
        (quadForm h20 h11 h02 (μ * w₂ + C₂) - quadForm h20 h11 h02 (μ * w₂))‖ ≤
      B2 * (2 * K * (3 * c) + 2 * (‖μ‖ + 3 * c) * c) * r ^ 3 * ‖w₁ - w₂‖ := by
    have h0 := norm_quadForm_pert_sub_le h20 h11 h02 hμw₁ hμw₂ hC₁ hC₂ hdμw hdC
      (by positivity) (by positivity) (by positivity) hd0
    calc _ ≤ B2 * (2 * (‖μ‖ * r + c * r ^ 3) * (3 * c * r ^ 2) +
          2 * (‖μ‖ + 3 * c * r ^ 2) * (c * r ^ 3)) * ‖w₁ - w₂‖ := h0
      _ ≤ B2 * (2 * (K * r) * (3 * c * r ^ 2) +
          2 * (‖μ‖ + 3 * c) * (c * r ^ 3)) * ‖w₁ - w₂‖ := by gcongr
      _ = _ := by ring
  have hPieceIV :
      ‖(cubicForm h30 0 h12 h03 (μ * w₁ + C₁) - cubicForm h30 0 h12 h03 (μ * w₁)) -
        (cubicForm h30 0 h12 h03 (μ * w₂ + C₂) - cubicForm h30 0 h12 h03 (μ * w₂))‖ ≤
      B3 * (9 * K ^ 2 * c + 6 * K * c * (‖μ‖ + 3 * c)) * r ^ 3 * ‖w₁ - w₂‖ := by
    have h0 := norm_cubicForm_pert_sub_le h30 0 h12 h03 hμw₁ hμw₂ hC₁ hC₂ hdμw hdC
      (by positivity) (by positivity) (by positivity) hd0
    simp only [norm_zero, add_zero] at h0
    calc _ ≤ B3 * (3 * (‖μ‖ * r + c * r ^ 3) ^ 2 * (3 * c * r ^ 2) +
          6 * (‖μ‖ * r + c * r ^ 3) * (c * r ^ 3) * (‖μ‖ + 3 * c * r ^ 2)) * ‖w₁ - w₂‖ := h0
      _ ≤ B3 * (3 * (K * r) ^ 2 * (3 * c * r ^ 2) +
          6 * (K * r) * (c * r ^ 3) * (‖μ‖ + 3 * c)) * ‖w₁ - w₂‖ := by gcongr
      _ = B3 * (9 * K ^ 2 * c + 6 * K * c * (‖μ‖ + 3 * c)) * r ^ 4 * ‖w₁ - w₂‖ := by ring
      _ ≤ B3 * (9 * K ^ 2 * c + 6 * K * c * (‖μ‖ + 3 * c)) * r ^ 3 * ‖w₁ - w₂‖ := by gcongr
  have hcomb : ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ,
      (a₁ + b₁ - c₁ - d₁) - (a₂ + b₂ - c₂ - d₂) =
        (a₁ - a₂) + (b₁ - b₂) - (c₁ - c₂) - (d₁ - d₂) := fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hcomb]
  have htri : ∀ x y z t : ℂ, ‖x + y - z - t‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖t‖ := fun x y z t ↦ by
    linarith [norm_sub_le (x + y - z) t, norm_sub_le (x + y) z, norm_add_le x y]
  calc ‖_‖ ≤ ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ := htri _ _ _ _
    _ ≤ _ := add_le_add (add_le_add (add_le_add hPieceI hPieceII) hPieceIII) hPieceIV
    _ = normalFormRemainderBound μ L20 L11 L02 L30 L21 L12 L03 * r ^ 3 * ‖w₁ - w₂‖ := by
      simp only [normalFormRemainderBound, B2, B3, M, Q2, Q3, c, K, c21]; ring

/-- Explicit $O(\|w\|^4)$ value bound on `normalFormRemainder` on the closed unit disk. -/
theorem norm_normalFormRemainder_le {μ L20 L11 L02 L30 L21 L12 L03 : ℂ}
    (hd : HomologicalDenomsNeZero μ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖normalFormRemainder μ L20 L11 L02 L30 L21 L12 L03 w‖ ≤
      normalFormRemainderBound μ L20 L11 L02 L30 L21 L12 L03 * ‖w‖ ^ 4 := by
  have h := norm_normalFormRemainder_sub_le (L20 := L20) (L11 := L11) (L02 := L02)
    (L30 := L30) (L21 := L21) (L12 := L12) (L03 := L03) (w₁ := w) (w₂ := 0) (r := ‖w‖)
    hd hw le_rfl (by simp)
  simpa [normalFormRemainder_zero, pow_succ, mul_assoc] using h

/-- Explicit $O(\max(\|w_1\|, \|w_2\|)^3)$ Lipschitz bound on `normalFormRemainder` on the closed
unit disk. -/
theorem norm_normalFormRemainder_sub_le_max {μ L20 L11 L02 L30 L21 L12 L03 : ℂ}
    (hd : HomologicalDenomsNeZero μ) {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1) :
    ‖normalFormRemainder μ L20 L11 L02 L30 L21 L12 L03 w₁ -
        normalFormRemainder μ L20 L11 L02 L30 L21 L12 L03 w₂‖ ≤
      normalFormRemainderBound μ L20 L11 L02 L30 L21 L12 L03 *
        (max ‖w₁‖ ‖w₂‖) ^ 3 * ‖w₁ - w₂‖ :=
  norm_normalFormRemainder_sub_le hd (max_le hw₁ hw₂) (le_max_left _ _) (le_max_right _ _)

end NormalFormRemainder

/-! ### Local diffeomorphism and bilipschitz inverse properties of `normalFormChange` -/

section LocalDiffeo

/-- Quadratic closeness of `normalFormChange` to the identity on the closed unit disk:
$\|\Phi(w) - w\| \le M \|w\|^2$ for $\|w\| \le 1$. -/
theorem norm_normalFormChange_sub_id_le (μ L20 L11 L02 L30 L12 L03 : ℂ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖normalFormChange μ L20 L11 L02 L30 L12 L03 w - w‖ ≤
      normalFormNonlinBound μ L20 L11 L02 L30 L12 L03 * ‖w‖ ^ 2 := by
  have hrew : normalFormChange μ L20 L11 L02 L30 L12 L03 w - w =
      quadForm (nfH20 μ L20) (nfH11 μ L11) (nfH02 μ L02) w +
      cubicForm (nfH30 μ L20 L11 L02 L30) 0 (nfH12 μ L20 L11 L02 L12)
        (nfH03 μ L20 L11 L02 L03) w := by
    simp only [normalFormChange, quadForm, cubicForm]; ring
  rw [hrew]
  have h2 := norm_quadForm_le (nfH20 μ L20) (nfH11 μ L11) (nfH02 μ L02) (r := ‖w‖) le_rfl
  have h3 := norm_cubicForm0_le (nfH30 μ L20 L11 L02 L30) (nfH12 μ L20 L11 L02 L12)
    (nfH03 μ L20 L11 L02 L03) (r := ‖w‖) le_rfl
  have hcube : ‖w‖ ^ 3 ≤ ‖w‖ ^ 2 := by
    calc ‖w‖ ^ 3 = ‖w‖ ^ 2 * ‖w‖ := by ring
      _ ≤ ‖w‖ ^ 2 * 1 := by gcongr
      _ = ‖w‖ ^ 2 := mul_one _
  have hB3 := normalFormCubicNorm_nonneg μ L20 L11 L02 L30 L12 L03
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ normalFormQuadNorm μ L20 L11 L02 * ‖w‖ ^ 2 +
        normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * ‖w‖ ^ 3 := add_le_add h2 h3
    _ ≤ normalFormQuadNorm μ L20 L11 L02 * ‖w‖ ^ 2 +
        normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * ‖w‖ ^ 2 := by gcongr
    _ = normalFormNonlinBound μ L20 L11 L02 L30 L12 L03 * ‖w‖ ^ 2 := by
      simp only [normalFormNonlinBound]; ring

/-- Lipschitz bound on $\Phi(w) - w$ for $\|w_1\|, \|w_2\| \le r$:
$\|(\Phi(w_1) - w_1) - (\Phi(w_2) - w_2)\| \le (2 B_2 r + 3 B_3 r^2) \|w_1 - w_2\|$. -/
theorem norm_normalFormChange_sub_id_lipschitz (μ L20 L11 L02 L30 L12 L03 : ℂ)
    {w₁ w₂ : ℂ} {r : ℝ} (hw₁ : ‖w₁‖ ≤ r) (hw₂ : ‖w₂‖ ≤ r) :
    ‖(normalFormChange μ L20 L11 L02 L30 L12 L03 w₁ - w₁) -
        (normalFormChange μ L20 L11 L02 L30 L12 L03 w₂ - w₂)‖ ≤
      (2 * normalFormQuadNorm μ L20 L11 L02 * r +
        3 * normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * r ^ 2) * ‖w₁ - w₂‖ := by
  have hrew :
      (normalFormChange μ L20 L11 L02 L30 L12 L03 w₁ - w₁) -
        (normalFormChange μ L20 L11 L02 L30 L12 L03 w₂ - w₂) =
      (quadForm (nfH20 μ L20) (nfH11 μ L11) (nfH02 μ L02) w₁ -
        quadForm (nfH20 μ L20) (nfH11 μ L11) (nfH02 μ L02) w₂) +
      (cubicForm (nfH30 μ L20 L11 L02 L30) 0 (nfH12 μ L20 L11 L02 L12)
          (nfH03 μ L20 L11 L02 L03) w₁ -
        cubicForm (nfH30 μ L20 L11 L02 L30) 0 (nfH12 μ L20 L11 L02 L12)
          (nfH03 μ L20 L11 L02 L03) w₂) := by
    simp only [normalFormChange, quadForm, cubicForm]; ring
  rw [hrew]
  have h2 := norm_quadForm_sub_le (nfH20 μ L20) (nfH11 μ L11) (nfH02 μ L02) hw₁ hw₂
  have h3 := norm_cubicForm0_sub_le (nfH30 μ L20 L11 L02 L30) (nfH12 μ L20 L11 L02 L12)
    (nfH03 μ L20 L11 L02 L03) hw₁ hw₂
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ 2 * normalFormQuadNorm μ L20 L11 L02 * r * ‖w₁ - w₂‖ +
        3 * normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * r ^ 2 * ‖w₁ - w₂‖ := add_le_add h2 h3
    _ = (2 * normalFormQuadNorm μ L20 L11 L02 * r +
        3 * normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * r ^ 2) * ‖w₁ - w₂‖ := by ring

/-- Real Fréchet derivative of `normalFormChange` at $0$ equals $\mathrm{id}_{\mathbb{C}}$. -/
theorem hasFDerivAt_normalFormChange_zero (μ L20 L11 L02 L30 L12 L03 : ℂ) :
    HasFDerivAt (normalFormChange μ L20 L11 L02 L30 L12 L03)
      (ContinuousLinearMap.id ℝ ℂ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, normalFormChange_zero, sub_zero, ContinuousLinearMap.id_apply]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set M := normalFormNonlinBound μ L20 L11 L02 L30 L12 L03
  have hM : 0 ≤ M := normalFormNonlinBound_nonneg μ L20 L11 L02 L30 L12 L03
  have hδ : 0 < min 1 (c / (M + 1)) := lt_min zero_lt_one (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hw1 : ‖w‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hw (min_le_left _ _))
  have hwc : ‖w‖ < c / (M + 1) := lt_of_lt_of_le hw (min_le_right _ _)
  have hMw : M * ‖w‖ ≤ c := by
    have h1 : M * ‖w‖ ≤ (M + 1) * ‖w‖ := by nlinarith [norm_nonneg w]
    have h2 : (M + 1) * ‖w‖ < c := by
      rwa [lt_div_iff₀' (by linarith : (0 : ℝ) < M + 1)] at hwc
    linarith
  calc ‖normalFormChange μ L20 L11 L02 L30 L12 L03 w - w‖
      ≤ M * ‖w‖ ^ 2 := norm_normalFormChange_sub_id_le μ L20 L11 L02 L30 L12 L03 hw1
    _ = (M * ‖w‖) * ‖w‖ := by ring
    _ ≤ c * ‖w‖ := by gcongr

/-- On `ball 0 r` (`0 ≤ r`), `normalFormChange` approximates `ContinuousLinearEquiv.refl ℝ ℂ` with
error constant `2 * B₂ * r + 3 * B₃ * r^2`. -/
theorem approximatesLinearOn_normalFormChange (μ L20 L11 L02 L30 L12 L03 : ℂ)
    {r : ℝ} (hr : 0 ≤ r) :
    ApproximatesLinearOn (normalFormChange μ L20 L11 L02 L30 L12 L03)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      (Metric.ball 0 r)
      (⟨2 * normalFormQuadNorm μ L20 L11 L02 * r +
        3 * normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * r ^ 2,
        by
          have := normalFormQuadNorm_nonneg μ L20 L11 L02
          have := normalFormCubicNorm_nonneg μ L20 L11 L02 L30 L12 L03
          positivity⟩ : NNReal) := by
  intro w₁ hw₁ w₂ hw₂
  rw [Metric.mem_ball, dist_zero_right] at hw₁ hw₂
  have h := norm_normalFormChange_sub_id_lipschitz μ L20 L11 L02 L30 L12 L03
    (le_of_lt hw₁) (le_of_lt hw₂)
  have hsub : normalFormChange μ L20 L11 L02 L30 L12 L03 w₁ -
      normalFormChange μ L20 L11 L02 L30 L12 L03 w₂ - (w₁ - w₂) =
      (normalFormChange μ L20 L11 L02 L30 L12 L03 w₁ - w₁) -
      (normalFormChange μ L20 L11 L02 L30 L12 L03 w₂ - w₂) := by ring
  rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply, hsub]
  exact h

private lemma nnnorm_refl_symm_real_complex :
    ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
  apply NNReal.eq
  change ‖(ContinuousLinearMap.id ℝ ℂ)‖ = 1
  exact ContinuousLinearMap.norm_id

/-- Whenever `2 * B₂ * r + 3 * B₃ * r^2 < 1`, `normalFormChange` restricts to an
`OpenPartialHomeomorph ℂ ℂ` with source `ball 0 r`. -/
def normalFormChangeOpenPartialHomeomorph
    (μ L20 L11 L02 L30 L12 L03 : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hc : 2 * normalFormQuadNorm μ L20 L11 L02 * r +
      3 * normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * r ^ 2 < 1) :
    OpenPartialHomeomorph ℂ ℂ :=
  (approximatesLinearOn_normalFormChange μ L20 L11 L02 L30 L12 L03 hr).toOpenPartialHomeomorph
    (normalFormChange μ L20 L11 L02 L30 L12 L03) (Metric.ball 0 r)
    (Or.inr <| by rw [nnnorm_refl_symm_real_complex, inv_one]; exact NNReal.coe_lt_coe.mp hc)
    Metric.isOpen_ball

@[simp, grind =]
lemma normalFormChangeOpenPartialHomeomorph_coe (μ L20 L11 L02 L30 L12 L03 : ℂ)
    {r : ℝ} (hr : 0 ≤ r)
    (hc : 2 * normalFormQuadNorm μ L20 L11 L02 * r +
      3 * normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * r ^ 2 < 1) :
    (normalFormChangeOpenPartialHomeomorph μ L20 L11 L02 L30 L12 L03 hr hc : ℂ → ℂ) =
      normalFormChange μ L20 L11 L02 L30 L12 L03 := by
  rfl

@[simp, grind =]
lemma normalFormChangeOpenPartialHomeomorph_source (μ L20 L11 L02 L30 L12 L03 : ℂ)
    {r : ℝ} (hr : 0 ≤ r)
    (hc : 2 * normalFormQuadNorm μ L20 L11 L02 * r +
      3 * normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * r ^ 2 < 1) :
    (normalFormChangeOpenPartialHomeomorph μ L20 L11 L02 L30 L12 L03 hr hc).source =
      Metric.ball 0 r := by
  rfl

/-- Quantitative bilipschitz bounds for `normalFormChange` on any closed ball `‖w‖ ≤ r`:
`(1 - c) * ‖w₁ - w₂‖ ≤ ‖Φ(w₁) - Φ(w₂)‖ ≤ (1 + c) * ‖w₁ - w₂‖`. -/
theorem normalFormChange_bilipschitz (μ L20 L11 L02 L30 L12 L03 : ℂ)
    {w₁ w₂ : ℂ} {r : ℝ} (hw₁ : ‖w₁‖ ≤ r) (hw₂ : ‖w₂‖ ≤ r) :
    let c := 2 * normalFormQuadNorm μ L20 L11 L02 * r +
      3 * normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * r ^ 2
    (1 - c) * ‖w₁ - w₂‖ ≤
      ‖normalFormChange μ L20 L11 L02 L30 L12 L03 w₁ -
        normalFormChange μ L20 L11 L02 L30 L12 L03 w₂‖ ∧
    ‖normalFormChange μ L20 L11 L02 L30 L12 L03 w₁ -
        normalFormChange μ L20 L11 L02 L30 L12 L03 w₂‖ ≤
      (1 + c) * ‖w₁ - w₂‖ := by
  intro c
  have hlip := norm_normalFormChange_sub_id_lipschitz μ L20 L11 L02 L30 L12 L03 hw₁ hw₂
  set Δ := normalFormChange μ L20 L11 L02 L30 L12 L03 w₁ -
    normalFormChange μ L20 L11 L02 L30 L12 L03 w₂
  have hdiff : (normalFormChange μ L20 L11 L02 L30 L12 L03 w₁ - w₁) -
      (normalFormChange μ L20 L11 L02 L30 L12 L03 w₂ - w₂) = Δ - (w₁ - w₂) := by
    simp only [Δ]; ring
  rw [hdiff] at hlip
  constructor
  · have h1 : ‖w₁ - w₂‖ - ‖Δ‖ ≤ ‖Δ - (w₁ - w₂)‖ := by
      have h0 : ‖w₁ - w₂‖ - ‖Δ‖ ≤ ‖(w₁ - w₂) - Δ‖ := norm_sub_norm_le _ _
      rwa [norm_sub_rev (w₁ - w₂) Δ] at h0
    change (1 - c) * ‖w₁ - w₂‖ ≤ ‖Δ‖; nlinarith
  · have h2 : ‖Δ‖ ≤ ‖w₁ - w₂‖ + ‖Δ - (w₁ - w₂)‖ := by
      have : Δ = (w₁ - w₂) + (Δ - (w₁ - w₂)) := by ring
      calc ‖Δ‖ = ‖(w₁ - w₂) + (Δ - (w₁ - w₂))‖ := by rw [← this]
        _ ≤ ‖w₁ - w₂‖ + ‖Δ - (w₁ - w₂)‖ := norm_add_le _ _
    change ‖Δ‖ ≤ (1 + c) * ‖w₁ - w₂‖; nlinarith

/-- Quantitative target ball coverage of `normalFormChangeOpenPartialHomeomorph`: for any
`0 ≤ ε < r`, the closed ball of radius `(1 - c) * ε` centered at `0` lies in the image of
`ball 0 r` under `normalFormChange`. -/
theorem closedBall_subset_target_normalFormChange (μ L20 L11 L02 L30 L12 L03 : ℂ)
    {r ε : ℝ} (hε0 : 0 ≤ ε) (hεr : ε < r)
    (hc : 2 * normalFormQuadNorm μ L20 L11 L02 * r +
      3 * normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * r ^ 2 < 1) :
    Metric.closedBall (0 : ℂ)
        ((1 - (2 * normalFormQuadNorm μ L20 L11 L02 * r +
          3 * normalFormCubicNorm μ L20 L11 L02 L30 L12 L03 * r ^ 2)) * ε) ⊆
      (normalFormChangeOpenPartialHomeomorph μ L20 L11 L02 L30 L12 L03
        (le_trans hε0 (le_of_lt hεr)) hc).target := by
  have hr : 0 ≤ r := le_trans hε0 (le_of_lt hεr)
  have hsub : Metric.closedBall (0 : ℂ) ε ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball hεr
  have hcov :=
    (approximatesLinearOn_normalFormChange μ L20 L11 L02 L30 L12 L03 hr).closedBall_subset_target
      (Or.inr <| by rw [nnnorm_refl_symm_real_complex, inv_one]; exact NNReal.coe_lt_coe.mp hc)
      Metric.isOpen_ball hε0 hsub
  simp only [normalFormChange_zero, nnnorm_refl_symm_real_complex, inv_one, NNReal.coe_one] at hcov
  exact hcov

end LocalDiffeo

end

end PaperLib.Dynamics.NeimarkSacker
