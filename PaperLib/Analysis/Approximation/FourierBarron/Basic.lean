module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Fourier-Analytic Barron Spaces, Domain Norms, and Derivative Spectral Bounds

Develops the Fourier-analytic Barron space $\Gamma_B$ and domain-adapted Barron constant
$C_h(B)$ on bounded subsets $B \subset V$ containing $0$ in any finite-dimensional real inner
product space $V$:

* `FourierBarron.unitaryFourier`: the $(2\pi)^{-d/2}$-normalized Fourier transform on $V$
  (matching both $d = 1$ on $\mathbb{R}$ and $d = \dim V$ on $\mathbb{R}^d$), together with
  Lorentzian/$L^1$ estimates, change-of-variables norm formulas, directional-derivative
  transforms, and Fourier inversion.
* `FourierBarron.domainNorm` and `FourierBarron.domainRadius`: the domain-adapted frequency
  seminorm $|\omega|_B = \sup_{x \in B} |\langle \omega, x \rangle|$ and domain radius
  $\mathrm{rad}(B) = \sup_{x \in B} \|x\|$, with exact interval and ball evaluations.
* `FourierBarron.IsBarronMeasure`, `FourierBarron.MemBarronOn`, and `FourierBarron.barronConst`:
  representation of $h(x) - h(0)$ on $B$ via a finite-first-moment complex Borel measure,
  radius upper bounds, zero-constant rigidity ($C_h(B) = 0 \implies h|_B \equiv h(0)$), the
  direct $L^1$ Fourier bridge, and the one-dimensional and multidimensional spectral derivative
  constants `FourierBarron.derivBarronConst` and `FourierBarron.gradBarronConst`.

## Main declarations

* `FourierBarron.unitaryFourier`, `FourierBarron.unitaryFourier_eq_integral`,
  `FourierBarron.unitaryFourier_real_eq`, `FourierBarron.norm_unitaryFourier_le`,
  `FourierBarron.integral_norm_unitaryFourier_eq`,
  `FourierBarron.integral_norm_mul_unitaryFourier_eq`,
  `FourierBarron.integral_cexp_mul_unitaryFourier_eq`,
  `FourierBarron.unitaryFourier_fderiv_apply`.
* `FourierBarron.domainNorm`, `FourierBarron.domainRadius`,
  `FourierBarron.domainNorm_le_domainRadius_mul_norm`, `FourierBarron.domainRadius_Icc`,
  `FourierBarron.domainRadius_closedBall_zero`.
* `FourierBarron.IsBarronMeasure`, `FourierBarron.MemBarronOn`, `FourierBarron.barronConst`,
  `FourierBarron.barronConst_nonneg`, `FourierBarron.barronConst_le_of_isBarronMeasure`,
  `FourierBarron.barronConst_le_domainRadius_mul_integral_norm`,
  `FourierBarron.eq_at_zero_of_barronConst_eq_zero`, `FourierBarron.isBarronMeasure_add`,
  `FourierBarron.isBarronMeasure_withDensityᵥ`,
  `FourierBarron.memBarronOn_and_barronConst_le_of_fourier`.
* `FourierBarron.derivBarronConst`, `FourierBarron.derivBarronConst_nonneg`,
  `FourierBarron.gradBarronConst`, `FourierBarron.gradBarronConst_nonneg`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open Filter (Tendsto atTop atBot)
open scoped FourierTransform Real RealInnerProductSpace Topology

namespace FourierBarron

section UnitaryFourier

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The unitary $(2\pi)^{-d/2}$-normalized Fourier transform on a finite-dimensional real inner
product space `V`:
`unitaryFourier h ω = (2π)^{-d/2} • ∫ x, exp(-i ⟪x, ω⟫) • h x`. -/
def unitaryFourier (h : V → E) (ω : V) : E :=
  ((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2)) • 𝓕 h ((2 * π)⁻¹ • ω)

/-- Definitional equation for `FourierBarron.unitaryFourier`. -/
theorem unitaryFourier_def (h : V → E) (ω : V) :
    unitaryFourier h ω =
      ((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2)) • 𝓕 h ((2 * π)⁻¹ • ω) := rfl

/-- Integral representation of `unitaryFourier h ω` in angular frequency `ω`. -/
theorem unitaryFourier_eq_integral (h : V → E) (ω : V) :
    unitaryFourier h ω =
      ((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2)) •
        ∫ x : V, Complex.exp (-(⟪x, ω⟫ * Complex.I)) • h x := by
  rw [unitaryFourier_def, TauCeti.integral_exp_smul_eq_fourier]

/-- One-dimensional specialization of `FourierBarron.unitaryFourier` on `ℝ`. -/
theorem unitaryFourier_real_eq (h : ℝ → E) (ω : ℝ) :
    unitaryFourier h ω =
      ((2 * π : ℝ) ^ (-(1 : ℝ) / 2)) • ∫ x : ℝ, Complex.exp (-(x * ω * Complex.I)) • h x := by
  rw [unitaryFourier_eq_integral, Module.finrank_self, Nat.cast_one]
  congr 2; ext x; simp [mul_comm ω x]

/-- Continuity of `unitaryFourier h` when `h` is integrable. -/
@[fun_prop]
theorem continuous_unitaryFourier {h : V → E} (hh : Integrable h) :
    Continuous (unitaryFourier h) := by
  unfold unitaryFourier
  exact hh.continuous_fourier.comp (continuous_const_smul _) |>.const_smul _

/-- Pointwise norm bound `‖unitaryFourier h ω‖ ≤ (2π)^{-d/2} * ∫ x, ‖h x‖`. -/
theorem norm_unitaryFourier_le (h : V → E) (ω : V) :
    ‖unitaryFourier h ω‖ ≤
      (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) * ∫ x : V, ‖h x‖ := by
  rw [unitaryFourier_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact Real.norm_fourier_le_integral_norm h _

/-- Change-of-variables relation between `∫ ω, ‖unitaryFourier h ω‖` and `∫ ξ, ‖𝓕 h ξ‖`. -/
theorem integral_norm_unitaryFourier_eq (h : V → E) :
    ∫ ω : V, ‖unitaryFourier h ω‖ =
      (2 * π : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2) * ∫ ξ : V, ‖𝓕 h ξ‖ := by
  have hpi : 0 < (2 * π : ℝ) := by positivity
  have hpos : 0 ≤ (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) := by positivity
  simp_rw [unitaryFourier_def, norm_smul, Real.norm_of_nonneg hpos]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun ξ ↦ ‖𝓕 h ξ‖) hpi.le]
  rw [smul_eq_mul, ← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add hpi]
  congr 2; ring_nf

/-- Change-of-variables relation between `∫ ω, ‖ω‖ * ‖unitaryFourier h ω‖` and
`∫ ξ, ‖ξ‖ * ‖𝓕 h ξ‖`. -/
theorem integral_norm_mul_unitaryFourier_eq (h : V → E) :
    ∫ ω : V, ‖ω‖ * ‖unitaryFourier h ω‖ =
      (2 * π : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2 + 1) * ∫ ξ : V, ‖ξ‖ * ‖𝓕 h ξ‖ := by
  have hpi : 0 < (2 * π : ℝ) := by positivity
  have hpos : 0 ≤ (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) := by positivity
  have hfn : (fun ω : V ↦ ‖ω‖ * ‖unitaryFourier h ω‖) =
      fun ω : V ↦ (2 * π) * (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        (‖(2 * π)⁻¹ • ω‖ * ‖𝓕 h ((2 * π)⁻¹ • ω)‖) := by
    ext ω
    simp_rw [unitaryFourier_def, norm_smul, Real.norm_of_nonneg hpos,
      Real.norm_of_nonneg (inv_nonneg.mpr hpi.le)]
    have hmul : (2 * π) * (2 * π)⁻¹ = 1 := mul_inv_cancel₀ hpi.ne'
    calc ‖ω‖ * ((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) * ‖𝓕 h ((2 * π)⁻¹ • ω)‖)
        = 1 * ‖ω‖ * (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
            ‖𝓕 h ((2 * π)⁻¹ • ω)‖ := by ring
      _ = ((2 * π) * (2 * π)⁻¹) * ‖ω‖ * (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
            ‖𝓕 h ((2 * π)⁻¹ • ω)‖ := by rw [hmul]
      _ = 2 * π * (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
            ((2 * π)⁻¹ * ‖ω‖ * ‖𝓕 h ((2 * π)⁻¹ • ω)‖) := by ring
  rw [hfn, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun ξ ↦ ‖ξ‖ * ‖𝓕 h ξ‖) hpi.le]
  rw [smul_eq_mul, ← Real.rpow_natCast]
  have hcoef : 2 * π * (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
      (2 * π : ℝ) ^ (Module.finrank ℝ V : ℝ) =
      (2 * π : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2 + 1) := by
    nth_rw 1 [← Real.rpow_one (2 * π : ℝ)]
    rw [← Real.rpow_add hpi, ← Real.rpow_add hpi]
    congr 1; ring
  rw [← mul_assoc _ ((2 * π : ℝ) ^ (Module.finrank ℝ V : ℝ)), hcoef]

/-- Directional derivative identity for `unitaryFourier`:
`unitaryFourier (fun x ↦ fderiv ℝ h x v) ω = ((Complex.I * ⟪ω, v⟫ : ℂ)) • unitaryFourier h ω`. -/
theorem unitaryFourier_fderiv_apply {h : V → E} (hh : Integrable h) (h'h : Differentiable ℝ h)
    (hh' : Integrable (fderiv ℝ h)) (v ω : V) :
    unitaryFourier (fun x ↦ fderiv ℝ h x v) ω =
      ((Complex.I * (⟪ω, v⟫ : ℂ) : ℂ)) • unitaryFourier h ω := by
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  rw [unitaryFourier_def, unitaryFourier_def,
    TauCeti.fourier_fderiv_apply hh h'h hh' v ((2 * π)⁻¹ • ω), smul_comm]
  congr 1
  simp only [real_inner_smul_left]
  push_cast
  field_simp

/-- **Fourier inversion formula for `unitaryFourier`**: if `h : V → E` is continuous, integrable,
and `unitaryFourier h` is integrable, then
`(2π)^{-d/2} • ∫ ω, exp(i ⟪ω, x⟫) • unitaryFourier h ω = h x`. -/
theorem integral_cexp_mul_unitaryFourier_eq [CompleteSpace E] {h : V → E}
    (hc : Continuous h) (hh : Integrable h) (hF : Integrable (unitaryFourier h)) (x : V) :
    ((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2)) •
        ∫ ω : V, Complex.exp (⟪ω, x⟫ * Complex.I) • unitaryFourier h ω = h x := by
  have hpi : 0 < (2 * π : ℝ) := by positivity
  have hF_orig : Integrable (𝓕 h) := by
    have h1 := hF.smul ((2 * π : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2))
    refine (h1.comp_smul hpi.ne').congr (.of_forall fun ξ ↦ ?_)
    dsimp [unitaryFourier]
    rw [smul_smul, ← Real.rpow_add hpi,
      show (Module.finrank ℝ V : ℝ) / 2 + -(Module.finrank ℝ V : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_smul, smul_smul, inv_mul_cancel₀ hpi.ne', one_smul]
  have hinv := congrFun (hc.fourierInv_fourier_eq hh hF_orig) x
  rw [Real.fourierInv_eq'] at hinv
  let integrand : V → E := fun v ↦ Complex.exp (2 * π * ⟪v, x⟫ * Complex.I) • 𝓕 h v
  have hfn : (fun ω : V ↦ Complex.exp (⟪ω, x⟫ * Complex.I) • unitaryFourier h ω) =
      fun ω : V ↦ ((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2)) •
        integrand ((2 * π)⁻¹ • ω) := by
    ext ω
    dsimp [integrand, unitaryFourier]
    rw [smul_comm, real_inner_smul_left]
    congr 2; congr 1
    push_cast
    field_simp [hpi.ne']
  rw [hfn, integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume integrand hpi.le]
  rw [smul_smul, ← Real.rpow_natCast, smul_smul, ← Real.rpow_add hpi, ← Real.rpow_add hpi,
    show -(Module.finrank ℝ V : ℝ) / 2 + -(Module.finrank ℝ V : ℝ) / 2 +
      (Module.finrank ℝ V : ℝ) = 0 by ring,
    Real.rpow_zero, one_smul]
  simpa [integrand] using hinv

end UnitaryFourier

section DomainNormAndRadius

variable {V : Type*} [NormedAddCommGroup V]

/-- Domain radius `rad(B) = sup_{x ∈ B} ‖x‖`. -/
def domainRadius (B : Set V) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ B, r = ‖x‖}

/-- Definitional equation for `FourierBarron.domainRadius`. -/
theorem domainRadius_def (B : Set V) :
    domainRadius B = sSup {r : ℝ | ∃ x ∈ B, r = ‖x‖} := rfl

private lemma bddAbove_image_norm {B : Set V} (hBdd : Bornology.IsBounded B) :
    BddAbove {r : ℝ | ∃ x ∈ B, r = ‖x‖} := by
  obtain ⟨C, hC⟩ := hBdd.subset_closedBall 0
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hC hx

/-- Pointwise norm bound `‖x‖ ≤ domainRadius B` for `x ∈ B` when `B` is bounded. -/
theorem norm_le_domainRadius {B : Set V} (hBdd : Bornology.IsBounded B)
    {x : V} (hx : x ∈ B) : ‖x‖ ≤ domainRadius B :=
  le_csSup (bddAbove_image_norm hBdd) ⟨x, hx, rfl⟩

/-- Nonnegativity of `domainRadius B` for nonempty bounded `B`. -/
theorem domainRadius_nonneg {B : Set V} (hB : B.Nonempty) (hBdd : Bornology.IsBounded B) :
    0 ≤ domainRadius B := by
  obtain ⟨x₀, hx₀⟩ := hB
  exact (norm_nonneg x₀).trans (norm_le_domainRadius hBdd hx₀)

/-- Domain radius of a closed real interval `Set.Icc a b` (`a ≤ b`). -/
@[simp, grind =]
theorem domainRadius_Icc {a b : ℝ} (hab : a ≤ b) :
    domainRadius (Set.Icc a b) = max |a| |b| := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨‖a‖, a, ⟨le_rfl, hab⟩, rfl⟩ ?_
    rintro _ ⟨x, ⟨hax, hxb⟩, rfl⟩
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_le_abs a, neg_le_neg (le_max_left |a| |b|)]
    · linarith [le_abs_self b, le_max_right |a| |b|]
  · refine max_le ?_ ?_
    · simpa [Real.norm_eq_abs] using norm_le_domainRadius (Metric.isBounded_Icc a b) ⟨le_rfl, hab⟩
    · simpa [Real.norm_eq_abs] using norm_le_domainRadius (Metric.isBounded_Icc a b) ⟨hab, le_rfl⟩

/-- Domain radius of a centered closed interval `Set.Icc (-r) r` (`0 ≤ r`). -/
theorem domainRadius_Icc_neg_self {r : ℝ} (hr : 0 ≤ r) :
    domainRadius (Set.Icc (-r) r) = r := by
  rw [domainRadius_Icc (by linarith), abs_neg, max_self, abs_of_nonneg hr]

/-- Domain radius of a centered closed ball `Metric.closedBall (0 : V) r` (`0 ≤ r`). -/
@[simp]
theorem domainRadius_closedBall_zero [NormedSpace ℝ V] [Nontrivial V] {r : ℝ} (hr : 0 ≤ r) :
    domainRadius (Metric.closedBall (0 : V) r) = r := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, Metric.mem_closedBall_self hr, norm_zero.symm⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  · obtain ⟨u, hu⟩ := exists_norm_eq (E := V) hr
    have hu_mem : u ∈ Metric.closedBall (0 : V) r := by
      simp [Metric.mem_closedBall, dist_zero_right, hu]
    exact calc r = ‖u‖ := hu.symm
      _ ≤ domainRadius (Metric.closedBall (0 : V) r) :=
          norm_le_domainRadius Metric.isBounded_closedBall hu_mem

variable [InnerProductSpace ℝ V]

/-- Domain-adapted frequency seminorm `|ω|_B = sup_{x ∈ B} |⟪ω, x⟫|`. -/
def domainNorm (B : Set V) (ω : V) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ B, r = |⟪ω, x⟫|}

/-- Definitional equation for `FourierBarron.domainNorm`. -/
theorem domainNorm_def (B : Set V) (ω : V) :
    domainNorm B ω = sSup {r : ℝ | ∃ x ∈ B, r = |⟪ω, x⟫|} := rfl

private lemma bddAbove_image_abs_inner {B : Set V} (hBdd : Bornology.IsBounded B) (ω : V) :
    BddAbove {r : ℝ | ∃ x ∈ B, r = |⟪ω, x⟫|} := by
  obtain ⟨C, hC⟩ := bddAbove_image_norm hBdd
  refine ⟨‖ω‖ * max C 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc |⟪ω, x⟫| ≤ ‖ω‖ * ‖x‖ := abs_real_inner_le_norm ω x
    _ ≤ ‖ω‖ * max C 0 := mul_le_mul_of_nonneg_left
        ((hC ⟨x, hx, rfl⟩).trans (le_max_left C 0)) (norm_nonneg ω)

/-- Pointwise inner-product bound `|⟪ω, x⟫| ≤ domainNorm B ω` for `x ∈ B` when `B` is bounded. -/
theorem abs_inner_le_domainNorm {B : Set V} (hBdd : Bornology.IsBounded B) (ω : V)
    {x : V} (hx : x ∈ B) : |⟪ω, x⟫| ≤ domainNorm B ω :=
  le_csSup (bddAbove_image_abs_inner hBdd ω) ⟨x, hx, rfl⟩

/-- Nonnegativity of `domainNorm B ω` for nonempty bounded `B`. -/
theorem domainNorm_nonneg {B : Set V} (hB : B.Nonempty) (hBdd : Bornology.IsBounded B) (ω : V) :
    0 ≤ domainNorm B ω := by
  obtain ⟨x₀, hx₀⟩ := hB
  exact (abs_nonneg _).trans (abs_inner_le_domainNorm hBdd ω hx₀)

/-- Cauchy–Schwarz domination `domainNorm B ω ≤ domainRadius B * ‖ω‖`. -/
theorem domainNorm_le_domainRadius_mul_norm {B : Set V} (hB : B.Nonempty)
    (hBdd : Bornology.IsBounded B) (ω : V) : domainNorm B ω ≤ domainRadius B * ‖ω‖ := by
  obtain ⟨x₀, hx₀⟩ := hB
  refine csSup_le ⟨|⟪ω, x₀⟫|, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  calc |⟪ω, x⟫| ≤ ‖ω‖ * ‖x‖ := abs_real_inner_le_norm ω x
    _ = ‖x‖ * ‖ω‖ := mul_comm _ _
    _ ≤ domainRadius B * ‖ω‖ :=
        mul_le_mul_of_nonneg_right (norm_le_domainRadius hBdd hx) (norm_nonneg ω)

/-- Lipschitz continuity of `domainNorm B` on `V` for nonempty bounded `B`. -/
theorem lipschitzWith_domainNorm {B : Set V} (hB : B.Nonempty) (hBdd : Bornology.IsBounded B) :
    LipschitzWith (Real.toNNReal (domainRadius B)) (domainNorm B) := by
  refine LipschitzWith.of_dist_le_mul fun ω₁ ω₂ ↦ ?_
  rw [Real.dist_eq, abs_le]
  have hrad0 : 0 ≤ domainRadius B := domainRadius_nonneg hB hBdd
  obtain ⟨x₀, hx₀⟩ := hB
  have hstep : ∀ u v : V, domainNorm B u - domainNorm B v ≤
      (Real.toNNReal (domainRadius B) : ℝ) * dist u v := fun u v ↦ by
    rw [sub_le_iff_le_add]
    refine csSup_le ⟨|⟪u, x₀⟫|, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have htri : |⟪u, x⟫| - |⟪v, x⟫| ≤ |⟪u - v, x⟫| := by
      simpa [inner_sub_left] using abs_sub_abs_le_abs_sub ⟪u, x⟫ ⟪v, x⟫
    have hcs : |⟪u - v, x⟫| ≤ (Real.toNNReal (domainRadius B) : ℝ) * dist u v := by
      rw [Real.coe_toNNReal _ hrad0, dist_eq_norm, mul_comm]
      exact (abs_real_inner_le_norm (u - v) x).trans
        (mul_le_mul_of_nonneg_left (norm_le_domainRadius hBdd hx) (norm_nonneg _))
    linarith [abs_inner_le_domainNorm hBdd v hx]
  have h21 := hstep ω₂ ω₁
  rw [dist_comm ω₂ ω₁] at h21
  exact ⟨by linarith, hstep ω₁ ω₂⟩

/-- Continuity of `domainNorm B` when `B` is bounded. -/
theorem continuous_domainNorm {B : Set V} (hBdd : Bornology.IsBounded B) :
    Continuous (domainNorm B) := by
  by_cases hB : B.Nonempty
  · exact (lipschitzWith_domainNorm hB hBdd).continuous
  · have hzero : domainNorm B = 0 := by
      ext ω
      rw [domainNorm_def, show {r : ℝ | ∃ x ∈ B, r = |⟪ω, x⟫|} = ∅ by
        ext r; simp [Set.not_nonempty_iff_eq_empty.mp hB]]
      simp
    rw [hzero]; exact continuous_zero

end DomainNormAndRadius

section BarronSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- A complex Borel measure `μ` represents `h : V → ℝ` on `B ⊆ V` if `‖ω‖` is integrable
with respect to `μ.variation` and `h x - h 0 = ∫ᵛ ω, (exp(i ⟪ω, x⟫) - 1) ∂μ` for all `x ∈ B`. -/
def IsBarronMeasure (B : Set V) (h : V → ℝ) (μ : ComplexMeasure V) : Prop :=
  Integrable (fun ω : V ↦ ‖ω‖) μ.variation ∧
    ∀ x ∈ B, ((h x - h 0 : ℝ) : ℂ) =
      ∫ᵛ ω : V, (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- Definitional equation for `FourierBarron.IsBarronMeasure`. -/
theorem isBarronMeasure_def (B : Set V) (h : V → ℝ) (μ : ComplexMeasure V) :
    IsBarronMeasure B h μ =
      (Integrable (fun ω : V ↦ ‖ω‖) μ.variation ∧
        ∀ x ∈ B, ((h x - h 0 : ℝ) : ℂ) =
          ∫ᵛ ω : V, (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1)
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) := rfl

/-- Membership in the Fourier-analytic Barron space `Γ_B`: existence of a finite-first-moment
complex measure representing `h - h 0` on `B`. -/
def MemBarronOn (B : Set V) (h : V → ℝ) : Prop :=
  ∃ μ : ComplexMeasure V, IsBarronMeasure B h μ

/-- Definitional equation for `FourierBarron.MemBarronOn`. -/
theorem memBarronOn_def (B : Set V) (h : V → ℝ) :
    MemBarronOn B h = ∃ μ : ComplexMeasure V, IsBarronMeasure B h μ := rfl

/-- Equational characterization of `FourierBarron.MemBarronOn`. -/
@[simp, grind =]
theorem memBarronOn_iff (B : Set V) (h : V → ℝ) :
    MemBarronOn B h ↔ ∃ μ : ComplexMeasure V, IsBarronMeasure B h μ := Iff.rfl

/-- Domain-adapted Barron constant `C_h(B) = inf_μ ∫ ω, domainNorm B ω ∂μ.variation`. -/
def barronConst (B : Set V) (h : V → ℝ) : ℝ :=
  sInf {C : ℝ | ∃ μ : ComplexMeasure V, IsBarronMeasure B h μ ∧
    C = ∫ ω : V, domainNorm B ω ∂μ.variation}

/-- Definitional equation for `FourierBarron.barronConst`. -/
theorem barronConst_def (B : Set V) (h : V → ℝ) :
    barronConst B h =
      sInf {C : ℝ | ∃ μ : ComplexMeasure V, IsBarronMeasure B h μ ∧
        C = ∫ ω : V, domainNorm B ω ∂μ.variation} := rfl

/-- For any representing measure `μ`, `domainNorm B` is integrable against `μ.variation`. -/
theorem integrable_domainNorm_of_isBarronMeasure [OpensMeasurableSpace V] {B : Set V}
    (hB : B.Nonempty) (hBdd : Bornology.IsBounded B) {h : V → ℝ} {μ : ComplexMeasure V}
    (hμ : IsBarronMeasure B h μ) :
    Integrable (domainNorm B) μ.variation :=
  (hμ.1.const_mul (domainRadius B)).mono'
    (continuous_domainNorm hBdd).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (domainNorm_nonneg hB hBdd ω)]
      exact domainNorm_le_domainRadius_mul_norm hB hBdd ω)

/-- Nonnegativity of `FourierBarron.barronConst`. -/
theorem barronConst_nonneg {B : Set V} (hB : B.Nonempty) (hBdd : Bornology.IsBounded B)
    (h : V → ℝ) : 0 ≤ barronConst B h := by
  rw [barronConst_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨μ, _, rfl⟩
  exact integral_nonneg fun ω ↦ domainNorm_nonneg hB hBdd ω

/-- Any representing measure `μ` upper-bounds `barronConst B h` by
`∫ ω, domainNorm B ω ∂μ.variation`. -/
theorem barronConst_le_of_isBarronMeasure {B : Set V} (hB : B.Nonempty)
    (hBdd : Bornology.IsBounded B) {h : V → ℝ} {μ : ComplexMeasure V}
    (hμ : IsBarronMeasure B h μ) :
    barronConst B h ≤ ∫ ω : V, domainNorm B ω ∂μ.variation := by
  rw [barronConst_def]
  refine csInf_le ⟨0, ?_⟩ ⟨μ, hμ, rfl⟩
  rintro _ ⟨ν, _, rfl⟩
  exact integral_nonneg fun ω ↦ domainNorm_nonneg hB hBdd ω

/-- Radius-moment upper bound: `barronConst B h ≤ domainRadius B * ∫ ω, ‖ω‖ ∂μ.variation`. -/
theorem barronConst_le_domainRadius_mul_integral_norm [OpensMeasurableSpace V] {B : Set V}
    (hB : B.Nonempty) (hBdd : Bornology.IsBounded B) {h : V → ℝ} {μ : ComplexMeasure V}
    (hμ : IsBarronMeasure B h μ) :
    barronConst B h ≤ domainRadius B * ∫ ω : V, ‖ω‖ ∂μ.variation := by
  refine (barronConst_le_of_isBarronMeasure hB hBdd hμ).trans ?_
  rw [← integral_const_mul]
  exact integral_mono (integrable_domainNorm_of_isBarronMeasure hB hBdd hμ)
    (hμ.1.const_mul (domainRadius B))
    (fun ω ↦ domainNorm_le_domainRadius_mul_norm hB hBdd ω)

/-- Pointwise Lipschitz bound for `exp(i * t) - 1` on `ℝ`:
`‖Complex.exp (t * Complex.I) - 1‖ ≤ |t|`. -/
theorem norm_cexp_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I))
      (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * Complex.I) (1 * Complex.I) s :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    exact (Complex.hasDerivAt_exp ((s : ℂ) * Complex.I)).comp s (by simpa using h1)
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) * Complex.I) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun s _ ↦ ?_).trans ?_
  · rw [norm_mul, Complex.norm_I, mul_one]
    exact (Complex.norm_exp_ofReal_mul_I s).le
  · rw [sub_zero, one_mul]

/-- **Zero Barron constant rigidity**: if `h ∈ Γ_B` and `barronConst B h = 0`, then `h x = h 0` for
every `x ∈ B`. -/
theorem eq_at_zero_of_barronConst_eq_zero [OpensMeasurableSpace V] {B : Set V} (hB : B.Nonempty)
    (hBdd : Bornology.IsBounded B) {h : V → ℝ} (hm : MemBarronOn B h)
    (hc : barronConst B h = 0) {x : V} (hx : x ∈ B) : h x = h 0 := by
  suffices hdiff : |h x - h 0| = 0 from sub_eq_zero.mp (abs_eq_zero.mp hdiff)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  rw [zero_add]
  have hlt : barronConst B h < ε := hc ▸ hε
  obtain ⟨C, ⟨μ, hμ, rfl⟩, hC⟩ := exists_lt_of_csInf_lt (by
    obtain ⟨μ₀, hμ₀⟩ := hm
    exact ⟨∫ ω : V, domainNorm B ω ∂μ₀.variation, μ₀, hμ₀, rfl⟩) hlt
  have hμ_int : μ.Integrable (fun ω : V ↦ Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) := by
    have hdom : Integrable (domainNorm B) μ.variation :=
      integrable_domainNorm_of_isBarronMeasure hB hBdd hμ
    have hmeas : AEStronglyMeasurable (fun ω : V ↦ Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1)
        μ.variation := (by fun_prop : Continuous fun ω : V ↦
      Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1).aestronglyMeasurable
    exact hdom.mono' hmeas (ae_of_all _ fun ω ↦
      (norm_cexp_mul_I_sub_one_le ⟪ω, x⟫).trans (abs_inner_le_domainNorm hBdd ω hx))
  have hrep := congrArg norm (hμ.2 x hx)
  rw [Complex.norm_real, Real.norm_eq_abs] at hrep
  have hbound : ‖∫ᵛ ω : V, (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1)
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤
      ∫ ω : V, ‖Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1‖ ∂μ.variation := by
    simpa [ContinuousLinearMap.opNorm_mul] using
      (VectorMeasure.norm_integral_le_integral_norm (μ := μ)
        (f := fun ω : V ↦ Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1)
        (B := ContinuousLinearMap.mul ℝ ℂ))
  have hint_le : ∫ ω : V, ‖Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1‖ ∂μ.variation ≤
      ∫ ω : V, domainNorm B ω ∂μ.variation :=
    integral_mono hμ_int.norm (integrable_domainNorm_of_isBarronMeasure hB hBdd hμ)
      (fun ω ↦ (norm_cexp_mul_I_sub_one_le ⟪ω, x⟫).trans (abs_inner_le_domainNorm hBdd ω hx))
  linarith [hrep]

/-- Adding two representing measures represents the sum of functions on `B`. -/
theorem isBarronMeasure_add [BorelSpace V] {B : Set V} {h₁ h₂ : V → ℝ} {μ₁ μ₂ : ComplexMeasure V}
    (hμ₁ : IsBarronMeasure B h₁ μ₁) (hμ₂ : IsBarronMeasure B h₂ μ₂) :
    IsBarronMeasure B (fun x ↦ h₁ x + h₂ x) (μ₁ + μ₂) := by
  refine ⟨(hμ₁.1.add_measure hμ₂.1).mono_measure VectorMeasure.variation_add_le, fun x hx ↦ ?_⟩
  have hcont : Continuous fun ω : V ↦ Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1 := by fun_prop
  have hid₁ : μ₁.Integrable (fun ω : V ↦ Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) :=
    (hμ₁.1.const_mul ‖x‖).mono' hcont.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [mul_comm ‖x‖ ‖ω‖]
      exact (norm_cexp_mul_I_sub_one_le ⟪ω, x⟫).trans (abs_real_inner_le_norm ω x))
  have hid₂ : μ₂.Integrable (fun ω : V ↦ Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) :=
    (hμ₂.1.const_mul ‖x‖).mono' hcont.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [mul_comm ‖x‖ ‖ω‖]
      exact (norm_cexp_mul_I_sub_one_le ⟪ω, x⟫).trans (abs_real_inner_le_norm ω x))
  rw [VectorMeasure.integral_add_vectorMeasure hid₁ hid₂, ← hμ₁.2 x hx, ← hμ₂.2 x hx]
  push_cast
  ring

section FourierBridges

variable [BorelSpace V] [FiniteDimensional ℝ V]

private lemma integrable_withDensity_of_integrable {g : V → ℂ} {f : V → ℝ}
    (hg : Integrable g)
    (hfg : Integrable (fun ω : V ↦ ‖g ω‖ * f ω)) :
    Integrable f (volume.withDensityᵥ g).variation := by
  rw [Measure.variation_withDensityᵥ hg,
    integrable_withDensity_iff_integrable_smul₀' hg.aestronglyMeasurable.eNorm
      (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  simpa [smul_eq_mul] using hfg

private lemma integral_withDensity_eq_integral_norm_mul {g : V → ℂ} {f : V → ℝ}
    (hg : Integrable g) :
    ∫ ω : V, f ω ∂(volume.withDensityᵥ g).variation = ∫ ω : V, ‖g ω‖ * f ω := by
  rw [Measure.variation_withDensityᵥ hg,
    integral_withDensity_eq_integral_toReal_smul₀ hg.aestronglyMeasurable.eNorm
      (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  simp [smul_eq_mul]

/-- Helper constructing a `IsBarronMeasure` from any complex density `g : V → ℂ` satisfying
`g ∈ L¹(V)` and `‖ω‖ * ‖g ω‖ ∈ L¹(V)`. -/
theorem isBarronMeasure_withDensityᵥ {B : Set V} {h : V → ℝ} {g : V → ℂ}
    (hg : Integrable g) (hg1 : Integrable (fun ω : V ↦ ‖ω‖ * ‖g ω‖))
    (hrep : ∀ x ∈ B, ((h x - h 0 : ℝ) : ℂ) =
      ∫ ω : V, (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * g ω) :
    IsBarronMeasure B h (volume.withDensityᵥ g) ∧
      ∫ ω : V, ‖ω‖ ∂(volume.withDensityᵥ g).variation = ∫ ω : V, ‖ω‖ * ‖g ω‖ := by
  have hmom_int : Integrable (fun ω : V ↦ ‖ω‖) (volume.withDensityᵥ g).variation :=
    integrable_withDensity_of_integrable hg (hg1.congr (.of_forall fun ω ↦ mul_comm ‖ω‖ ‖g ω‖))
  refine ⟨⟨hmom_int, fun x hx ↦ ?_⟩, ?_⟩
  · rw [hrep x hx, VectorMeasure.integral_mul_withDensityᵥ hg]
  · rw [integral_withDensity_eq_integral_norm_mul hg]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)

/-- **Direct Fourier bridge**: if `h : V → ℝ` is continuous and integrable, and both
`unitaryFourier h` and `ω ↦ ‖ω‖ * ‖unitaryFourier h ω‖` are integrable, then `h ∈ Γ_B` and
`barronConst B h ≤ domainRadius B * (2π)^{-d/2} * ∫ ω, ‖ω‖ * ‖unitaryFourier h ω‖`. -/
theorem memBarronOn_and_barronConst_le_of_fourier {B : Set V} (hB : B.Nonempty)
    (hBdd : Bornology.IsBounded B) {h : V → ℝ} (hc : Continuous h)
    (hh : Integrable (fun x : V ↦ (h x : ℂ)))
    (hF : Integrable (unitaryFourier (fun x : V ↦ (h x : ℂ))))
    (hF1 : Integrable (fun ω : V ↦ ‖ω‖ * ‖unitaryFourier (fun x : V ↦ (h x : ℂ)) ω‖)) :
    MemBarronOn B h ∧
      barronConst B h ≤
        domainRadius B * (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
          ∫ ω : V, ‖ω‖ * ‖unitaryFourier (fun x : V ↦ (h x : ℂ)) ω‖ := by
  let scale : ℝ := (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  let hC : V → ℂ := fun x ↦ (h x : ℂ)
  let g : V → ℂ := fun ω ↦ (scale : ℂ) * unitaryFourier hC ω
  have hg : Integrable g := hF.const_mul (scale : ℂ)
  have hg1 : Integrable (fun ω : V ↦ ‖ω‖ * ‖g ω‖) := by
    have heq : (fun ω : V ↦ ‖ω‖ * ‖g ω‖) =
        fun ω : V ↦ scale * (‖ω‖ * ‖unitaryFourier hC ω‖) := by
      ext ω
      dsimp [g, scale]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    rw [heq]
    exact hF1.const_mul scale
  have hrep : ∀ x ∈ B, ((h x - h 0 : ℝ) : ℂ) =
      ∫ ω : V, (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * g ω := fun x _ ↦ by
    have hint1 : Integrable (fun ω : V ↦ Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) * g ω) := by
      refine hg.norm.mono' (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsplit : (fun ω : V ↦ (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * g ω) =
        fun ω : V ↦ Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) * g ω - g ω := by
      ext ω; ring
    rw [hsplit, integral_sub hint1 hg]
    have hx_inv : ∫ ω : V, Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) * g ω = (h x : ℂ) := by
      have h1 : ((scale : ℂ) *
          ∫ ω : V, Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) * unitaryFourier hC ω) = (h x : ℂ) :=
        integral_cexp_mul_unitaryFourier_eq (Complex.continuous_ofReal.comp hc) hh hF x
      rw [← integral_const_mul] at h1
      simpa [g, mul_left_comm] using h1
    have h0_inv : ∫ ω : V, g ω = (h 0 : ℂ) := by
      have h1 : ((scale : ℂ) * ∫ ω : V, unitaryFourier (Complex.ofReal ∘ h) ω) = (h 0 : ℂ) := by
        simpa using integral_cexp_mul_unitaryFourier_eq (Complex.continuous_ofReal.comp hc) hh hF 0
      have h1' : ((scale : ℂ) * ∫ ω : V, unitaryFourier hC ω) = (h 0 : ℂ) := h1
      simpa [g, integral_const_mul] using h1'
    rw [hx_inv, h0_inv]
    push_cast
    ring
  obtain ⟨hμ, hmom⟩ := isBarronMeasure_withDensityᵥ hg hg1 hrep
  refine ⟨⟨_, hμ⟩, ?_⟩
  calc barronConst B h
      ≤ domainRadius B * ∫ ω : V, ‖ω‖ ∂(volume.withDensityᵥ g).variation :=
        barronConst_le_domainRadius_mul_integral_norm hB hBdd hμ
    _ = domainRadius B * ∫ ω : V, ‖ω‖ * ‖g ω‖ := by rw [hmom]
    _ = domainRadius B * scale * ∫ ω : V, ‖ω‖ * ‖unitaryFourier hC ω‖ := by
        have heq : (fun ω : V ↦ ‖ω‖ * ‖g ω‖) =
            fun ω : V ↦ scale * (‖ω‖ * ‖unitaryFourier hC ω‖) := by
          ext ω
          dsimp [g, scale]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          ring
        rw [heq, integral_const_mul, mul_assoc]

/-- One-dimensional derivative Barron constant
`C_h^{deriv} = (2π)^{-1/2} ∫ ω, ‖unitaryFourier h' ω‖`. -/
def derivBarronConst (h : ℝ → ℝ) : ℝ :=
  (2 * π : ℝ) ^ (-(1 : ℝ) / 2) * ∫ ω : ℝ, ‖unitaryFourier (fun x : ℝ ↦ ((deriv h x : ℝ) : ℂ)) ω‖

/-- Definitional equation for `FourierBarron.derivBarronConst`. -/
theorem derivBarronConst_def (h : ℝ → ℝ) :
    derivBarronConst h =
      (2 * π : ℝ) ^ (-(1 : ℝ) / 2) *
        ∫ ω : ℝ, ‖unitaryFourier (fun x : ℝ ↦ ((deriv h x : ℝ) : ℂ)) ω‖ := rfl

/-- Nonnegativity of `FourierBarron.derivBarronConst`. -/
theorem derivBarronConst_nonneg (h : ℝ → ℝ) : 0 ≤ derivBarronConst h := by
  rw [derivBarronConst_def]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)

/-- Multidimensional gradient Barron constant
`C_h^{grad} = (2π)^{-d/2} ∫ ω, √(∑ j, ‖unitaryFourier (∂_j h) ω‖^2)`. -/
def gradBarronConst (h : V → ℝ) : ℝ :=
  let b := stdOrthonormalBasis ℝ V
  (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
    ∫ ω : V, Real.sqrt (∑ j : Fin (Module.finrank ℝ V),
      ‖unitaryFourier (fun x : V ↦ ((fderiv ℝ h x (b j) : ℝ) : ℂ)) ω‖ ^ 2)

/-- Definitional equation for `FourierBarron.gradBarronConst`. -/
theorem gradBarronConst_def (h : V → ℝ) :
    gradBarronConst h =
      let b := stdOrthonormalBasis ℝ V
      (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        ∫ ω : V, Real.sqrt (∑ j : Fin (Module.finrank ℝ V),
          ‖unitaryFourier (fun x : V ↦ ((fderiv ℝ h x (b j) : ℝ) : ℂ)) ω‖ ^ 2) := rfl

/-- Nonnegativity of `FourierBarron.gradBarronConst`. -/
theorem gradBarronConst_nonneg (h : V → ℝ) : 0 ≤ gradBarronConst h := by
  rw [gradBarronConst_def]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)

end FourierBridges

end BarronSpace

end FourierBarron
