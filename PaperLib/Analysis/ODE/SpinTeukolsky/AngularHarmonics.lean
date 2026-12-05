module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spin-Weighted Spheroidal Angular Operators and Eth Factorization

This module formalizes spin-weighted spherical and oblate spheroidal Teukolsky angular operators on
$[-1, 1]$, their Newman--Penrose--Goldberg spin-raising ($\eth_{s, m, c}$) and spin-lowering
($\bar{\eth}_{s, m, c}$) factorizations, reflection and conjugation symmetries, formal
$L^2([-1, 1])$ symmetry via Lagrange's Green identity, eigenvalue reality, mode orthogonality,
Rayleigh coercivity bounds, and explicit ground-state harmonic witnesses.

## Main definitions

All public declarations live in `namespace PaperLib.SpinTeukolsky`:

- `oblateShiftProfile`, `spinRaiseOp`, `spinLowerOp`, `spheroidalAngularPotential`,
  `spheroidalAngularOp`, `IsSpheroidalAngularEigenmode`, `teukolskySeparationConst`,
  `polarL2Pairing`, `groundHarmonicProfile`, `realGroundHarmonicProfile`.

## Main results

- `spheroidalAngularOp_eq_spinLowerOp_spinRaiseOp`,
  `spheroidalAngularOp_eq_spinRaiseOp_spinLowerOp`: exact oblate eth ladder factorizations.
- `integral_conj_mul_spinRaiseOp_subinterval`, `integral_conj_mul_spinLowerOp_subinterval`,
  `integral_conj_mul_spheroidalAngularOp_sub_subinterval`,
  `polarL2Pairing_spheroidalAngularOp_eq_of_tendsto_zero`: subinterval integration by parts,
  Lagrange's Green identity, and global formal $L^2([-1, 1])$ symmetry.
- `IsSpheroidalAngularEigenmode.im_eq_zero`,
  `IsSpheroidalAngularEigenmode.polarL2Pairing_eq_zero_of_conj_ne`,
  `IsSpheroidalAngularEigenmode.polarL2Pairing_eq_zero_of_ne`,
  `IsSpheroidalAngularEigenmode.oblate_lower_bound`,
  `IsSpheroidalAngularEigenmode.abs_spin_mul_le_of_zero`: eigenvalue reality, mode orthogonality,
  and Rayleigh spectral coercivity bounds.
- `isSpheroidalAngularEigenmode_groundHarmonicProfile`,
  `isSpheroidalAngularEigenmode_realGroundHarmonicProfile`,
  `not_isSpheroidalAngularEigenmode_const_one`: explicit ground-state harmonic and non-eigenmode
  witnesses.

## References

- J. N. Goldberg, A. J. Macfarlane, E. T. Newman, F. Rohrlich, and E. C. G. Sudarshan,
  *Spin-$s$ Spherical Harmonics and $\eth$*, Journal of Mathematical Physics 8 (1967),
  DOI `10.1063/1.1705135`.
- E. W. Leaver, *Solutions to a generalized spheroidal wave equation: Teukolsky's equations in
  general relativity, and the two-center problem in molecular quantum mechanics*,
  Journal of Mathematical Physics 27 (1986), DOI `10.1063/1.527130`.
- S. Mano, H. Suzuki, and E. Takasugi, *Analytic Solutions of the Teukolsky Equation and Their
  Low Frequency Expansions*, Progress of Theoretical Physics 95 (1996),
  DOI `10.1143/ptp.95.1079`.
- R. Penrose and W. Rindler, *Spinors and Space-Time*, Cambridge University Press, 1984,
  DOI `10.1017/cbo9780511564048`.
- Y. Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford University Press,
  2008, DOI `10.1093/acprof:oso/9780199230723.001.0001`.
-/

public section

open scoped Topology Interval ComplexConjugate
open MeasureTheory Set Filter

namespace PaperLib.SpinTeukolsky

/-! ### Section 1: Spin-Weighted Raising, Lowering, and Spheroidal Angular Operators -/

/-- The azimuthal-spheroidal shift profile $\eta_{s, m, c}(x) = m + s x + c (1 - x^2)$. -/
def oblateShiftProfile (s m c x : ℝ) : ℝ := m + s * x + c * (1 - x ^ 2)

/-- Function-level defining formula for `oblateShiftProfile`. -/
theorem oblateShiftProfile_def (s m c : ℝ) : oblateShiftProfile s m c =
    fun x ↦ m + s * x + c * (1 - x ^ 2) := by ext x; simp only [oblateShiftProfile]

/-- Pointwise evaluation of `oblateShiftProfile s m c` at $x$. -/
@[grind =] theorem oblateShiftProfile_apply (s m c x : ℝ) :
    oblateShiftProfile s m c x = m + s * x + c * (1 - x ^ 2) := by
  simp only [oblateShiftProfile]

/-- Spherical specialization $\eta_{s, m, 0}(x) = m + s x$. -/
theorem oblateShiftProfile_zero_spheroidal (s m x : ℝ) :
    oblateShiftProfile s m 0 x = m + s * x := by simp [oblateShiftProfile]

/-- Derivative of the quadratic azimuthal-spheroidal shift profile $\eta_{s, m, c}$ at $x$. -/
theorem hasDerivAt_oblateShiftProfile (s m c x : ℝ) :
    HasDerivAt (oblateShiftProfile s m c) (s - 2 * c * x) x := by
  rw [oblateShiftProfile_def]
  convert ((hasDerivAt_const x m).fun_add ((hasDerivAt_id' x).const_mul s)).fun_add
    (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).const_mul c) using 1; ring

/-- The oblate Newman--Penrose--Goldberg spin-raising operator $\eth_{s, m, c}$. -/
noncomputable def spinRaiseOp (s m c : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  Real.sqrt (1 - x ^ 2) * deriv u x + (oblateShiftProfile s m c x / Real.sqrt (1 - x ^ 2) : ℝ) * u x

/-- Function-level defining formula for `spinRaiseOp`. -/
theorem spinRaiseOp_def (s m c : ℝ) (u : ℝ → ℂ) : spinRaiseOp s m c u = fun x ↦
    Real.sqrt (1 - x ^ 2) * deriv u x +
      (oblateShiftProfile s m c x / Real.sqrt (1 - x ^ 2) : ℝ) * u x := by
  ext x; simp only [spinRaiseOp]

/-- Pointwise evaluation of `spinRaiseOp s m c u` at $x$. -/
@[grind =] theorem spinRaiseOp_apply (s m c : ℝ) (u : ℝ → ℂ) (x : ℝ) : spinRaiseOp s m c u x =
    Real.sqrt (1 - x ^ 2) * deriv u x +
      (oblateShiftProfile s m c x / Real.sqrt (1 - x ^ 2) : ℝ) * u x := by
  simp only [spinRaiseOp]

/-- Evaluation of $\eth_{s, m, c}$ on the identically zero profile. -/
theorem spinRaiseOp_zero (s m c x : ℝ) : spinRaiseOp s m c 0 x = 0 := by simp [spinRaiseOp]

/-- Additivity of $\eth_{s, m, c}$ on functions differentiable at $x$. -/
theorem spinRaiseOp_add (s m c : ℝ) {u v : ℝ → ℂ} {x : ℝ} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    spinRaiseOp s m c (u + v) x = spinRaiseOp s m c u x + spinRaiseOp s m c v x := by
  simp only [spinRaiseOp_apply, Pi.add_apply, deriv_add hu hv]; ring

/-- Complex linearity of $\eth_{s, m, c}$ on functions differentiable at $x$. -/
theorem spinRaiseOp_smul (s m c : ℝ) (α : ℂ) {u : ℝ → ℂ} {x : ℝ} (hu : DifferentiableAt ℝ u x) :
    spinRaiseOp s m c (α • u) x = α * spinRaiseOp s m c u x := by
  have hd : deriv (α • u) x = α * deriv u x := by simpa [smul_eq_mul] using deriv_const_smul α hu
  simp only [spinRaiseOp_apply, Pi.smul_apply, smul_eq_mul, hd]; ring

/-- The oblate Newman--Penrose--Goldberg spin-lowering operator $\bar{\eth}_{s, m, c}$. -/
noncomputable def spinLowerOp (s m c : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Real.sqrt (1 - x ^ 2) * deriv u x +
    (oblateShiftProfile s m c x / Real.sqrt (1 - x ^ 2) : ℝ) * u x

/-- Function-level defining formula for `spinLowerOp`. -/
theorem spinLowerOp_def (s m c : ℝ) (u : ℝ → ℂ) :
    spinLowerOp s m c u = fun x ↦ -Real.sqrt (1 - x ^ 2) * deriv u x +
      (oblateShiftProfile s m c x / Real.sqrt (1 - x ^ 2) : ℝ) * u x := by
  ext x; simp only [spinLowerOp]

/-- Pointwise evaluation of `spinLowerOp s m c u` at $x$. -/
@[grind =] theorem spinLowerOp_apply (s m c : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    spinLowerOp s m c u x = -Real.sqrt (1 - x ^ 2) * deriv u x +
      (oblateShiftProfile s m c x / Real.sqrt (1 - x ^ 2) : ℝ) * u x := by
  simp only [spinLowerOp]

/-- Evaluation of $\bar{\eth}_{s, m, c}$ on the identically zero profile. -/
theorem spinLowerOp_zero (s m c x : ℝ) : spinLowerOp s m c 0 x = 0 := by simp [spinLowerOp]

/-- Additivity of $\bar{\eth}_{s, m, c}$ on functions differentiable at $x$. -/
theorem spinLowerOp_add (s m c : ℝ) {u v : ℝ → ℂ} {x : ℝ} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    spinLowerOp s m c (u + v) x = spinLowerOp s m c u x + spinLowerOp s m c v x := by
  simp only [spinLowerOp_apply, Pi.add_apply, deriv_add hu hv]; ring

/-- Complex linearity of $\bar{\eth}_{s, m, c}$ on functions differentiable at $x$. -/
theorem spinLowerOp_smul (s m c : ℝ) (α : ℂ) {u : ℝ → ℂ} {x : ℝ} (hu : DifferentiableAt ℝ u x) :
    spinLowerOp s m c (α • u) x = α * spinLowerOp s m c u x := by
  have hd : deriv (α • u) x = α * deriv u x := by simpa [smul_eq_mul] using deriv_const_smul α hu
  simp only [spinLowerOp_apply, Pi.smul_apply, smul_eq_mul, hd]; ring

/-- Zeroth-order real potential $V_{s, m, c}(x)$ of the oblate spheroidal angular operator. -/
noncomputable def spheroidalAngularPotential (s m c x : ℝ) : ℝ :=
  (m + s * x) ^ 2 / (1 - x ^ 2) - c ^ 2 * x ^ 2 + 2 * c * s * x + s ^ 2

/-- Function-level defining formula for `spheroidalAngularPotential`. -/
theorem spheroidalAngularPotential_def (s m c : ℝ) : spheroidalAngularPotential s m c =
    fun x ↦ (m + s * x) ^ 2 / (1 - x ^ 2) - c ^ 2 * x ^ 2 + 2 * c * s * x + s ^ 2 := by
  ext x; simp only [spheroidalAngularPotential]

/-- Pointwise evaluation of `spheroidalAngularPotential s m c` at $x$. -/
@[grind =] theorem spheroidalAngularPotential_apply (s m c x : ℝ) :
    spheroidalAngularPotential s m c x =
      (m + s * x) ^ 2 / (1 - x ^ 2) - c ^ 2 * x ^ 2 + 2 * c * s * x + s ^ 2 := by
  simp only [spheroidalAngularPotential]

/-- The spin-weighted oblate spheroidal angular operator $\mathcal{A}_{s, m, c}$. -/
noncomputable def spheroidalAngularOp (s m c : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((1 - x ^ 2 : ℝ) : ℂ) * deriv (deriv u) x + (2 * x : ℝ) * deriv u x +
    (spheroidalAngularPotential s m c x : ℂ) * u x

/-- Function-level defining formula for `spheroidalAngularOp`. -/
theorem spheroidalAngularOp_def (s m c : ℝ) (u : ℝ → ℂ) :
    spheroidalAngularOp s m c u = fun x ↦ -((1 - x ^ 2 : ℝ) : ℂ) * deriv (deriv u) x +
      (2 * x : ℝ) * deriv u x + (spheroidalAngularPotential s m c x : ℂ) * u x := by
  ext x; simp only [spheroidalAngularOp]

/-- Pointwise evaluation of `spheroidalAngularOp s m c u` at $x$. -/
@[grind =] theorem spheroidalAngularOp_apply (s m c : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    spheroidalAngularOp s m c u x = -((1 - x ^ 2 : ℝ) : ℂ) * deriv (deriv u) x +
      (2 * x : ℝ) * deriv u x + (spheroidalAngularPotential s m c x : ℂ) * u x := by
  simp only [spheroidalAngularOp]

private lemma hasDerivAt_one_sub_sq (x : ℝ) : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
  simpa [two_mul] using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)

private lemma differentiableAt_deriv_of_contDiffAt_two {u : ℝ → ℂ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (deriv u) x :=
  (hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- Divergence-form representation of $\mathcal{A}_{s, m, c} u$ at $x$ when $u$ is $C^2$ at $x$. -/
theorem spheroidalAngularOp_eq_divergence (s m c : ℝ) {u : ℝ → ℂ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) : spheroidalAngularOp s m c u x =
      -deriv (fun y ↦ ((1 - y ^ 2 : ℝ) : ℂ) * deriv u y) x +
        (spheroidalAngularPotential s m c x : ℂ) * u x := by
  have hd := (hasDerivAt_one_sub_sq x).ofReal_comp.fun_mul
    (differentiableAt_deriv_of_contDiffAt_two hu).hasDerivAt
  rw [spheroidalAngularOp_apply, hd.deriv]; push_cast; ring

/-- Classical $C^2((-1, 1))$ eigenmode predicate for $\mathcal{A}_{s, m, c}$ at $\Lambda$. -/
def IsSpheroidalAngularEigenmode (s m c : ℝ) (Λ : ℂ) (u : ℝ → ℂ) : Prop :=
  (∀ x ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ 2 u x) ∧
    ∀ x ∈ Ioo (-1 : ℝ) 1, spheroidalAngularOp s m c u x = Λ * u x

/-- Definitional equality expanding `IsSpheroidalAngularEigenmode`. -/
theorem isSpheroidalAngularEigenmode_def (s m c : ℝ) (Λ : ℂ) (u : ℝ → ℂ) :
    IsSpheroidalAngularEigenmode s m c Λ u = ((∀ x ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ 2 u x) ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, spheroidalAngularOp s m c u x = Λ * u x) := by
  simp only [IsSpheroidalAngularEigenmode]

/-- Equivalence characterizing `IsSpheroidalAngularEigenmode`. -/
theorem isSpheroidalAngularEigenmode_iff (s m c : ℝ) (Λ : ℂ) (u : ℝ → ℂ) :
    IsSpheroidalAngularEigenmode s m c Λ u ↔ (∀ x ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ 2 u x) ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, spheroidalAngularOp s m c u x = Λ * u x := Iff.rfl

/-- Teukolsky radial separation constant $\lambda_{s, m}(\Lambda, a, \omega)$. -/
def teukolskySeparationConst (s m Λ a «ω» : ℝ) : ℝ :=
  Λ - 2 * a * m * «ω» + a ^ 2 * «ω» ^ 2 - s * (s + 1)

/-- Evaluation of `teukolskySeparationConst`. -/
@[grind =] theorem teukolskySeparationConst_apply (s m Λ a «ω» : ℝ) :
    teukolskySeparationConst s m Λ a «ω» = Λ - 2 * a * m * «ω» + a ^ 2 * «ω» ^ 2 - s * (s + 1) := by
  simp only [teukolskySeparationConst]

/-- Sesquilinear polar $L^2([-1, 1])$ pairing $\int_{-1}^1 \overline{u(x)}\, v(x)\, dx$. -/
noncomputable def polarL2Pairing (u v : ℝ → ℂ) : ℂ := ∫ x in (-1 : ℝ)..1, conj (u x) * v x

/-- Definitional evaluation of `polarL2Pairing u v` as an interval integral on $[-1, 1]$. -/
@[grind =] theorem polarL2Pairing_apply (u v : ℝ → ℂ) :
    polarL2Pairing u v = ∫ x in (-1 : ℝ)..1, conj (u x) * v x := by simp only [polarL2Pairing]

/-- Conjugate symmetry of the sesquilinear polar $L^2([-1, 1])$ pairing. -/
theorem conj_polarL2Pairing (u v : ℝ → ℂ) : conj (polarL2Pairing u v) = polarL2Pairing v u := by
  rw [polarL2Pairing_apply, polarL2Pairing_apply, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), ← integral_conj]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by simp [mul_comm]

/-- Right additivity of the polar $L^2$ pairing under interval integrability. -/
theorem polarL2Pairing_add_right {u v₁ v₂ : ℝ → ℂ}
    (hv₁ : IntervalIntegrable (fun x ↦ conj (u x) * v₁ x) volume (-1) 1)
    (hv₂ : IntervalIntegrable (fun x ↦ conj (u x) * v₂ x) volume (-1) 1) :
    polarL2Pairing u (v₁ + v₂) = polarL2Pairing u v₁ + polarL2Pairing u v₂ := by
  simpa only [polarL2Pairing_apply, Pi.add_apply, mul_add] using
    intervalIntegral.integral_add hv₁ hv₂

/-- Left additivity of the polar $L^2$ pairing under interval integrability. -/
theorem polarL2Pairing_add_left {u₁ u₂ v : ℝ → ℂ}
    (hu₁ : IntervalIntegrable (fun x ↦ conj (u₁ x) * v x) volume (-1) 1)
    (hu₂ : IntervalIntegrable (fun x ↦ conj (u₂ x) * v x) volume (-1) 1) :
    polarL2Pairing (u₁ + u₂) v = polarL2Pairing u₁ v + polarL2Pairing u₂ v := by
  simpa only [polarL2Pairing_apply, Pi.add_apply, map_add, add_mul] using
    intervalIntegral.integral_add hu₁ hu₂

/-- Right complex linearity of the polar $L^2$ pairing. -/
theorem polarL2Pairing_smul_right (α : ℂ) (u v : ℝ → ℂ) :
    polarL2Pairing u (α • v) = α * polarL2Pairing u v := by
  have h : (fun x ↦ conj (u x) * (α • v) x) = fun x ↦ α * (conj (u x) * v x) := by
    ext x; simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [polarL2Pairing_apply, polarL2Pairing_apply, h, intervalIntegral.integral_const_mul]

/-- Left conjugate-linearity of the polar $L^2$ pairing. -/
theorem polarL2Pairing_smul_left (α : ℂ) (u v : ℝ → ℂ) :
    polarL2Pairing (α • u) v = conj α * polarL2Pairing u v := by
  simpa only [polarL2Pairing_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc] using
    intervalIntegral.integral_const_mul (conj α) (fun x ↦ conj (u x) * v x)

/-- Representation of $\langle u, u \rangle_{[-1, 1]}$ as the real $L^2$ norm-square integral. -/
theorem polarL2Pairing_self_eq_ofReal_integral_norm_sq (u : ℝ → ℂ) :
    polarL2Pairing u u = ((∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
  have h : (fun x ↦ conj (u x) * u x) = fun x ↦ ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; simpa [Complex.ofReal_pow] using Complex.conj_mul' (u x)
  rw [polarL2Pairing_apply, h, intervalIntegral.integral_ofReal]

/-- Vanishing imaginary part of the self-pairing $\langle u, u \rangle_{[-1, 1]}$. -/
theorem polarL2Pairing_self_im (u : ℝ → ℂ) : (polarL2Pairing u u).im = 0 := by
  rw [polarL2Pairing_self_eq_ofReal_integral_norm_sq, Complex.ofReal_im]

/-- Nonnegativity of the real part of $\langle u, u \rangle_{[-1, 1]}$. -/
theorem polarL2Pairing_self_re_nonneg (u : ℝ → ℂ) : 0 ≤ (polarL2Pairing u u).re := by
  rw [polarL2Pairing_self_eq_ofReal_integral_norm_sq, Complex.ofReal_re]
  exact intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg ‖u x‖

/-! ### Section 2: Oblate Eth Ladder Factorizations and Reflection/Conjugation Symmetries -/

private noncomputable def signedSpinOp (σ s m c : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((σ * Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * deriv u x +
    ((oblateShiftProfile s m c x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * u x

private lemma signedSpinOp_def (σ s m c : ℝ) (u : ℝ → ℂ) : signedSpinOp σ s m c u = fun x ↦
    ((σ * Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * deriv u x +
      ((oblateShiftProfile s m c x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * u x := rfl

private lemma signedSpinOp_one (s m c : ℝ) (u : ℝ → ℂ) :
    signedSpinOp 1 s m c u = spinRaiseOp s m c u := by
  ext x; simp [signedSpinOp, spinRaiseOp_apply]

private lemma signedSpinOp_neg_one (s m c : ℝ) (u : ℝ → ℂ) :
    signedSpinOp (-1) s m c u = spinLowerOp s m c u := by
  ext x; simp [signedSpinOp, spinLowerOp_apply]

private lemma hasDerivAt_polarWeight {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  convert (hasDerivAt_one_sub_sq x).sqrt hpos.ne' using 1; field_simp [Real.sqrt_ne_zero'.mpr hpos]

private lemma hasDerivAt_shiftDivWeight (s m c : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ oblateShiftProfile s m c y / Real.sqrt (1 - y ^ 2))
      (((s - 2 * c * x) * (1 - x ^ 2) + x * oblateShiftProfile s m c x) /
        (Real.sqrt (1 - x ^ 2) * (1 - x ^ 2))) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hw := Real.sqrt_ne_zero'.mpr hpos
  convert (hasDerivAt_oblateShiftProfile s m c x).fun_div (hasDerivAt_polarWeight hx) hw using 1
  field_simp [hw, hpos.ne']; rw [Real.sq_sqrt hpos.le]; ring

private lemma hasDerivAt_signedSpinOp (σ s m c : ℝ) {u : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hu : ContDiffAt ℝ 2 u x) :
    HasDerivAt (signedSpinOp σ s m c u)
      (((σ * Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * deriv (deriv u) x +
        ((σ * (-x / Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) * deriv u x +
        ((oblateShiftProfile s m c x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * deriv u x +
        ((((s - 2 * c * x) * (1 - x ^ 2) + x * oblateShiftProfile s m c x) /
          (Real.sqrt (1 - x ^ 2) * (1 - x ^ 2)) : ℝ) : ℂ) * u x) x := by
  have ht1 := ((hasDerivAt_polarWeight hx).const_mul σ).ofReal_comp.fun_mul
    (differentiableAt_deriv_of_contDiffAt_two hu).hasDerivAt
  have ht2 := (hasDerivAt_shiftDivWeight s m c hx).ofReal_comp.fun_mul
    (hu.differentiableAt (by norm_num)).hasDerivAt
  rw [signedSpinOp_def]; convert ht1.fun_add ht2 using 1; ring

/-- Explicit derivative of $\eth_{s, m, c} u$ at $x \in (-1, 1)$ when $u$ is $C^2$ at $x$. -/
theorem hasDerivAt_spinRaiseOp (s m c : ℝ) {u : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hu : ContDiffAt ℝ 2 u x) : HasDerivAt (spinRaiseOp s m c u)
      ((Real.sqrt (1 - x ^ 2) : ℂ) * deriv (deriv u) x +
        ((-x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * deriv u x +
        ((oblateShiftProfile s m c x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * deriv u x +
        ((((s - 2 * c * x) * (1 - x ^ 2) + x * oblateShiftProfile s m c x) /
          (Real.sqrt (1 - x ^ 2) * (1 - x ^ 2)) : ℝ) : ℂ) * u x) x := by
  simpa [← signedSpinOp_one] using hasDerivAt_signedSpinOp 1 s m c hx hu

/-- Differentiability of $\eth_{s, m, c} u$ at $x \in (-1, 1)$ when $u$ is $C^2$ at $x$. -/
theorem differentiableAt_spinRaiseOp (s m c : ℝ) {u : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (spinRaiseOp s m c u) x :=
  (hasDerivAt_spinRaiseOp s m c hx hu).differentiableAt

/-- Explicit derivative of $\bar{\eth}_{s, m, c} u$ at $x \in (-1, 1)$ when $u$ is $C^2$ at $x$. -/
theorem hasDerivAt_spinLowerOp (s m c : ℝ) {u : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hu : ContDiffAt ℝ 2 u x) : HasDerivAt (spinLowerOp s m c u)
      (-(Real.sqrt (1 - x ^ 2) : ℂ) * deriv (deriv u) x +
        ((x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * deriv u x +
        ((oblateShiftProfile s m c x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * deriv u x +
        ((((s - 2 * c * x) * (1 - x ^ 2) + x * oblateShiftProfile s m c x) /
          (Real.sqrt (1 - x ^ 2) * (1 - x ^ 2)) : ℝ) : ℂ) * u x) x := by
  rw [← signedSpinOp_neg_one]; convert hasDerivAt_signedSpinOp (-1) s m c hx hu using 1
  have hx' : (-1 : ℝ) * (-x / Real.sqrt (1 - x ^ 2)) = x / Real.sqrt (1 - x ^ 2) := by ring
  rw [hx']; push_cast; ring

/-- Differentiability of $\bar{\eth}_{s, m, c} u$ at $x \in (-1, 1)$ when $u$ is $C^2$ at $x$. -/
theorem differentiableAt_spinLowerOp (s m c : ℝ) {u : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (spinLowerOp s m c u) x :=
  (hasDerivAt_spinLowerOp s m c hx hu).differentiableAt

private lemma signed_ladder_factorization (σ s m c : ℝ) (hσ : σ ^ 2 = 1) {u : ℝ → ℂ} {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hu : ContDiffAt ℝ 2 u x) : spheroidalAngularOp s m c u x =
      signedSpinOp (-σ) (s + σ) m c (signedSpinOp σ s m c u) x +
        ((s * (s + σ) - c ^ 2 - 2 * m * c - 2 * σ * c * x : ℝ) : ℂ) * u x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hwC := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  have hpC : ((1 - x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hsqC : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt hpos.le
  rw [spheroidalAngularOp_apply, spheroidalAngularPotential_apply]
  simp only [signedSpinOp, (hasDerivAt_signedSpinOp σ s m c hx hu).deriv, oblateShiftProfile_apply]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
    (push_cast at hpC ⊢; field_simp [hwC, hpC]; rw [hsqC]; ring)

/-- First oblate ladder factorization of $\mathcal{A}_{s, m, c} u$ at $x \in (-1, 1)$. -/
theorem spheroidalAngularOp_eq_spinLowerOp_spinRaiseOp (s m c : ℝ) {u : ℝ → ℂ} {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hu : ContDiffAt ℝ 2 u x) : spheroidalAngularOp s m c u x =
      spinLowerOp (s + 1) m c (spinRaiseOp s m c u) x +
        ((s * (s + 1) - c ^ 2 - 2 * m * c - 2 * c * x : ℝ) : ℂ) * u x := by
  simpa [signedSpinOp_one, signedSpinOp_neg_one] using
    signed_ladder_factorization 1 s m c (by norm_num) hx hu

/-- Second oblate ladder factorization of $\mathcal{A}_{s, m, c} u$ at $x \in (-1, 1)$. -/
theorem spheroidalAngularOp_eq_spinRaiseOp_spinLowerOp (s m c : ℝ) {u : ℝ → ℂ} {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hu : ContDiffAt ℝ 2 u x) : spheroidalAngularOp s m c u x =
      spinRaiseOp (s - 1) m c (spinLowerOp s m c u) x +
        ((s * (s - 1) - c ^ 2 - 2 * m * c + 2 * c * x : ℝ) : ℂ) * u x := by
  have h := signed_ladder_factorization (-1) s m c (by norm_num) hx hu
  have hs : s + (-1 : ℝ) = s - 1 := by ring
  have hc : s * (s - 1) - c ^ 2 - 2 * m * c - 2 * (-1) * c * x =
      s * (s - 1) - c ^ 2 - 2 * m * c + 2 * c * x := by ring
  rw [neg_neg, hs, hc, signedSpinOp_neg_one, signedSpinOp_one] at h; exact h

/-- Spherical ($c = 0$) raising-lowering factorization of $\mathcal{A}_{s, m, 0}$. -/
theorem spheroidalAngularOp_zero_eq_spinLowerOp_spinRaiseOp (s m : ℝ) {u : ℝ → ℂ} {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hu : ContDiffAt ℝ 2 u x) : spheroidalAngularOp s m 0 u x =
      spinLowerOp (s + 1) m 0 (spinRaiseOp s m 0 u) x + ((s * (s + 1) : ℝ) : ℂ) * u x := by
  simpa using spheroidalAngularOp_eq_spinLowerOp_spinRaiseOp s m 0 hx hu

/-- Spherical ($c = 0$) lowering-raising factorization of $\mathcal{A}_{s, m, 0}$. -/
theorem spheroidalAngularOp_zero_eq_spinRaiseOp_spinLowerOp (s m : ℝ) {u : ℝ → ℂ} {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hu : ContDiffAt ℝ 2 u x) : spheroidalAngularOp s m 0 u x =
      spinRaiseOp (s - 1) m 0 (spinLowerOp s m 0 u) x + ((s * (s - 1) : ℝ) : ℂ) * u x := by
  simpa using spheroidalAngularOp_eq_spinRaiseOp_spinLowerOp s m 0 hx hu

private lemma hasDerivAt_neg_comp {u : ℝ → ℂ} {u' : ℂ} {x : ℝ} (hu : HasDerivAt u u' (-x)) :
    HasDerivAt (fun y ↦ u (-y)) (-u') x := by
  simpa only [Function.comp_def, neg_smul, one_smul] using hu.scomp x (hasDerivAt_id x).fun_neg

private lemma hasDerivAt_conj_comp {u : ℝ → ℂ} {u' : ℂ} {x : ℝ} (hu : HasDerivAt u u' x) :
    HasDerivAt (fun y ↦ conj (u y)) (conj u') x := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hu

private lemma spheroidalAngularOp_comp_neg_of_potential_eq {s' m' c' s m c x : ℝ} {u : ℝ → ℂ}
    (hu : ContDiffAt ℝ 2 u (-x))
    (hpot : spheroidalAngularPotential s' m' c' x = spheroidalAngularPotential s m c (-x)) :
    spheroidalAngularOp s' m' c' (fun y ↦ u (-y)) x = spheroidalAngularOp s m c u (-x) := by
  have hderiv_eq : deriv (fun y ↦ u (-y)) =ᶠ[𝓝 x] fun y ↦ -deriv u (-y) := by
    filter_upwards [continuousAt_neg.eventually (hu.eventually (by simp))] with y hy
    exact (hasDerivAt_neg_comp (hy.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd2 := hderiv_eq.deriv_eq.trans (by
    simpa only [neg_neg] using ((hasDerivAt_neg_comp
      (differentiableAt_deriv_of_contDiffAt_two hu).hasDerivAt).fun_neg).deriv)
  simp only [spheroidalAngularOp_apply, hderiv_eq.self_of_nhds, hd2, hpot]; push_cast; ring

/-- Spin-flip polar reflection symmetry of $\mathcal{A}_{s, m, c}$ for $u$ $C^2$ at $-x$. -/
theorem spheroidalAngularOp_comp_neg_spin (s m c : ℝ) {u : ℝ → ℂ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u (-x)) :
    spheroidalAngularOp (-s) m c (fun y ↦ u (-y)) x = spheroidalAngularOp s m c u (-x) :=
  spheroidalAngularOp_comp_neg_of_potential_eq hu
    (by simp only [spheroidalAngularPotential_apply]; ring)

/-- Azimuthal-oblate polar reflection symmetry of $\mathcal{A}_{s, m, c}$ for $u$ $C^2$ at $-x$. -/
theorem spheroidalAngularOp_comp_neg_azimuthal (s m c : ℝ) {u : ℝ → ℂ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u (-x)) :
    spheroidalAngularOp s (-m) (-c) (fun y ↦ u (-y)) x = spheroidalAngularOp s m c u (-x) :=
  spheroidalAngularOp_comp_neg_of_potential_eq hu
    (by simp only [spheroidalAngularPotential_apply]; ring)

/-- Pointwise complex conjugation symmetry of $\mathcal{A}_{s, m, c}$ for $u$ $C^2$ at $x$. -/
theorem spheroidalAngularOp_conj (s m c : ℝ) {u : ℝ → ℂ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x) :
    spheroidalAngularOp s m c (fun y ↦ conj (u y)) x = conj (spheroidalAngularOp s m c u x) := by
  have hderiv_eq : deriv (fun y ↦ conj (u y)) =ᶠ[𝓝 x] fun y ↦ conj (deriv u y) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact (hasDerivAt_conj_comp (hy.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd2 := hderiv_eq.deriv_eq.trans
    (hasDerivAt_conj_comp (differentiableAt_deriv_of_contDiffAt_two hu).hasDerivAt).deriv
  simp only [spheroidalAngularOp_apply, hderiv_eq.self_of_nhds, hd2, map_add, map_mul, map_neg,
    Complex.conj_ofReal]

private lemma eigenmode_comp_neg_of_potential_eq {s' m' c' s m c : ℝ} {Λ : ℂ} {u : ℝ → ℂ}
    (hu : IsSpheroidalAngularEigenmode s m c Λ u)
    (hpot : ∀ x, spheroidalAngularPotential s' m' c' x = spheroidalAngularPotential s m c (-x)) :
    IsSpheroidalAngularEigenmode s' m' c' Λ (fun y ↦ u (-y)) :=
  ⟨fun x hx ↦ (hu.1 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x contDiff_neg.contDiffAt,
   fun x hx ↦ by
     have hnx : -x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
     rw [spheroidalAngularOp_comp_neg_of_potential_eq (hu.1 (-x) hnx) (hpot x), hu.2 (-x) hnx]⟩

/-- Polar reflection transfers classical eigenmodes from $(s, m, c)$ to $(-s, m, c)$. -/
theorem IsSpheroidalAngularEigenmode.comp_neg_spin {s m c : ℝ} {Λ : ℂ} {u : ℝ → ℂ}
    (hu : IsSpheroidalAngularEigenmode s m c Λ u) :
    IsSpheroidalAngularEigenmode (-s) m c Λ (fun y ↦ u (-y)) :=
  eigenmode_comp_neg_of_potential_eq hu fun _ ↦ by
    simp only [spheroidalAngularPotential_apply]; ring

/-- Polar reflection transfers classical eigenmodes from $(s, m, c)$ to $(s, -m, -c)$. -/
theorem IsSpheroidalAngularEigenmode.comp_neg_azimuthal {s m c : ℝ} {Λ : ℂ} {u : ℝ → ℂ}
    (hu : IsSpheroidalAngularEigenmode s m c Λ u) :
    IsSpheroidalAngularEigenmode s (-m) (-c) Λ (fun y ↦ u (-y)) :=
  eigenmode_comp_neg_of_potential_eq hu fun _ ↦ by
    simp only [spheroidalAngularPotential_apply]; ring

/-- Pointwise complex conjugation transfers eigenmodes from $\Lambda$ to $\overline{\Lambda}$. -/
theorem IsSpheroidalAngularEigenmode.conj {s m c : ℝ} {Λ : ℂ} {u : ℝ → ℂ}
    (hu : IsSpheroidalAngularEigenmode s m c Λ u) :
    IsSpheroidalAngularEigenmode s m c (conj Λ) (fun y ↦ conj (u y)) :=
  ⟨fun x hx ↦ Complex.conjCLE.contDiff.contDiffAt.comp x (hu.1 x hx),
   fun x hx ↦ by rw [spheroidalAngularOp_conj s m c (hu.1 x hx), hu.2 x hx, map_mul]⟩

/-! ### Section 3: Formal Adjointness, Eigenvalue Reality, Orthogonality, and Coercivity -/

private def HasZeroPolarBoundaryLimit (F : ℝ → ℂ) : Prop :=
  Tendsto F (𝓝[>] (-1 : ℝ)) (𝓝 0) ∧ Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 0)

private noncomputable def polarWronskianFlux (u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 - x ^ 2 : ℝ) : ℂ) * (conj (deriv v x) * u x - conj (v x) * deriv u x)

private lemma polarWronskianFlux_def (u v : ℝ → ℂ) : polarWronskianFlux u v = fun x ↦
    ((1 - x ^ 2 : ℝ) : ℂ) * (conj (deriv v x) * u x - conj (v x) * deriv u x) := rfl

private lemma contDiffAt_one_signedSpinOp (σ s m c : ℝ) {u : ℝ → ℂ} {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hv : ContDiffAt ℝ 1 (deriv u) x) (hu : ContDiffAt ℝ 1 u x) :
    ContDiffAt ℝ 1 (signedSpinOp σ s m c u) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hw : ContDiffAt ℝ 1 (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2)) x :=
    (Real.contDiffAt_sqrt hpos.ne').comp x (contDiff_const.sub (contDiff_id.pow 2)).contDiffAt
  have hshift : ContDiffAt ℝ 1 (oblateShiftProfile s m c) x :=
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))).contDiffAt
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((contDiffAt_const (c := σ)).mul hw)).mul hv).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (hshift.div hw (Real.sqrt_ne_zero'.mpr hpos))).mul hu)

private lemma continuousOn_signedSpinOp (σ s m c : ℝ) {a b : ℝ} {u : ℝ → ℂ}
    (ha : -1 < a) (hb : b < 1) (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) :
    ContinuousOn (signedSpinOp σ s m c u) (Icc a b) := fun x hx ↦ by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [ha, hb, hx.1, hx.2]
  have hw := (hasDerivAt_polarWeight ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩).continuousAt
  exact (((Complex.continuous_ofReal.continuousAt.comp ((continuousAt_const (y := σ)).mul hw)).mul
      ((hu x hx).derivWithin (m := 0) (by norm_num)).continuousAt).add
    ((Complex.continuous_ofReal.continuousAt.comp
      ((hasDerivAt_oblateShiftProfile s m c x).continuousAt.div hw
        (Real.sqrt_ne_zero'.mpr hpos))).mul (hu x hx).continuousAt)).continuousWithinAt

private lemma continuousOn_spheroidalAngularOp (s m c : ℝ) {a b : ℝ} {u : ℝ → ℂ}
    (h1 : ∀ x ∈ Icc a b, 1 - x ^ 2 ≠ 0) (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x) :
    ContinuousOn (spheroidalAngularOp s m c u) (Icc a b) := fun x hx ↦ by
  have hu1 := ((hu x hx).derivWithin (m := 1) (by norm_num)).continuousAt
  have hu2 := (((hu x hx).derivWithin (m := 1) (by norm_num)).derivWithin
    (m := 0) (by norm_num)).continuousAt
  have hpot : ContinuousAt (spheroidalAngularPotential s m c) x := by
    rw [spheroidalAngularPotential_def]
    exact ((((((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousAt.div
      (continuous_const.sub (continuous_id.pow 2)).continuousAt (h1 x hx)).sub
      (continuous_const.mul (continuous_id.pow 2)).continuousAt).add
      (continuous_const.mul continuous_id).continuousAt).add continuousAt_const)
  exact ((((Complex.continuous_ofReal.continuousAt.comp
    (continuous_const.sub (continuous_id.pow 2)).continuousAt).neg.mul hu2).add
    ((Complex.continuous_ofReal.continuousAt.comp
      (continuous_const.mul continuous_id).continuousAt).mul hu1)).add
    ((Complex.continuous_ofReal.continuousAt.comp hpot).mul
      (hu x hx).continuousAt)).continuousWithinAt

private lemma integral_conj_mul_signedSpinOp_subinterval (σ s m c : ℝ) {a b : ℝ} {u v : ℝ → ℂ}
    (hab : a ≤ b) (ha : -1 < a) (hb : b < 1)
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x) :
    ∫ x in a..b, conj (v x) * signedSpinOp σ s m c u x =
      ((σ * Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) * conj (v b) * u b -
        ((σ * Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) * conj (v a) * u a +
        ∫ x in a..b, conj (signedSpinOp (-σ) (s + σ) m c v x) * u x := by
  have hd : ∀ x ∈ [[a, b]],
      HasDerivAt (fun y ↦ ((σ * Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) * conj (v y) * u y)
        (conj (v x) * signedSpinOp σ s m c u x -
          conj (signedSpinOp (-σ) (s + σ) m c v x) * u x) x := by
    intro x hx; rw [uIcc_of_le hab] at hx
    have hx_ioo : x ∈ Ioo (-1 : ℝ) 1 := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    have hw : Real.sqrt (1 - x ^ 2) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by nlinarith [hx_ioo.1, hx_ioo.2])
    convert (((hasDerivAt_polarWeight hx_ioo).const_mul σ).ofReal_comp.fun_mul
      (hasDerivAt_conj_comp ((hv x hx).differentiableAt one_ne_zero).hasDerivAt)).fun_mul
      ((hu x hx).differentiableAt one_ne_zero).hasDerivAt using 1
    simp only [signedSpinOp, oblateShiftProfile_apply, map_add, map_mul, Complex.conj_ofReal]
    have hshift : ((σ * (-x / Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) =
        (((m + s * x + c * (1 - x ^ 2)) / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) -
        (((m + (s + σ) * x + c * (1 - x ^ 2)) / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; field_simp [hw]; ring
    rw [hshift]; push_cast; ring
  have hc_u : ContinuousOn u (Icc a b) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hc_v : ContinuousOn (fun x ↦ conj (v x)) (Icc a b) :=
    fun x hx ↦ (Complex.continuous_conj.continuousAt.comp (hv x hx).continuousAt).continuousWithinAt
  have hint1 : IntervalIntegrable (fun x ↦ conj (v x) * signedSpinOp σ s m c u x) volume a b :=
    (hc_v.mul (continuousOn_signedSpinOp σ s m c ha hb hu)).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable
      (fun x ↦ conj (signedSpinOp (-σ) (s + σ) m c v x) * u x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn
      (continuousOn_signedSpinOp (-σ) (s + σ) m c ha hb hv)).mul hc_u).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc; linear_combination hftc

/-- Subinterval integration-by-parts identity for $\eth_{s, m, c}$ on $[a, b] \subseteq (-1, 1)$. -/
theorem integral_conj_mul_spinRaiseOp_subinterval (s m c : ℝ) {a b : ℝ} {u v : ℝ → ℂ}
    (hab : a ≤ b) (ha : -1 < a) (hb : b < 1) (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x) :
    ∫ x in a..b, conj (v x) * spinRaiseOp s m c u x =
      (Real.sqrt (1 - b ^ 2) : ℂ) * conj (v b) * u b -
        (Real.sqrt (1 - a ^ 2) : ℂ) * conj (v a) * u a +
        ∫ x in a..b, conj (spinLowerOp (s + 1) m c v x) * u x := by
  simpa [signedSpinOp_one, signedSpinOp_neg_one] using
    integral_conj_mul_signedSpinOp_subinterval 1 s m c hab ha hb hu hv

/-- Dual subinterval integration-by-parts identity for $\bar{\eth}_{s, m, c}$ on $[a, b]$. -/
theorem integral_conj_mul_spinLowerOp_subinterval (s m c : ℝ) {a b : ℝ} {u v : ℝ → ℂ}
    (hab : a ≤ b) (ha : -1 < a) (hb : b < 1) (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x) :
    ∫ x in a..b, conj (v x) * spinLowerOp s m c u x =
      -(Real.sqrt (1 - b ^ 2) : ℂ) * conj (v b) * u b +
        (Real.sqrt (1 - a ^ 2) : ℂ) * conj (v a) * u a +
        ∫ x in a..b, conj (spinRaiseOp (s - 1) m c v x) * u x := by
  have h := integral_conj_mul_signedSpinOp_subinterval (-1) s m c hab ha hb hu hv
  have hs : s + (-1 : ℝ) = s - 1 := by ring
  rw [neg_neg, hs, signedSpinOp_neg_one, signedSpinOp_one] at h; simpa [sub_neg_eq_add] using h

/-- Lagrange's Green identity for $\mathcal{A}_{s, m, c}$ on any compact interval $[a, b]$
where $1 - x^2 \neq 0$. -/
theorem integral_conj_mul_spheroidalAngularOp_sub_subinterval (s m c : ℝ) {a b : ℝ} {u v : ℝ → ℂ}
    (hab : a ≤ b) (h1 : ∀ x ∈ Icc a b, 1 - x ^ 2 ≠ 0) (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 v x) :
    (∫ x in a..b, conj (v x) * spheroidalAngularOp s m c u x) -
      (∫ x in a..b, conj (spheroidalAngularOp s m c v x) * u x) =
      ((1 - b ^ 2 : ℝ) : ℂ) * (conj (deriv v b) * u b - conj (v b) * deriv u b) -
        ((1 - a ^ 2 : ℝ) : ℂ) * (conj (deriv v a) * u a - conj (v a) * deriv u a) := by
  have hd : ∀ x ∈ [[a, b]], HasDerivAt (polarWronskianFlux u v)
      (conj (v x) * spheroidalAngularOp s m c u x -
        conj (spheroidalAngularOp s m c v x) * u x) x := by
    intro x hx; rw [uIcc_of_le hab] at hx; rw [polarWronskianFlux_def]
    convert (hasDerivAt_one_sub_sq x).ofReal_comp.fun_mul
      (((hasDerivAt_conj_comp (differentiableAt_deriv_of_contDiffAt_two (hv x hx)).hasDerivAt
        ).fun_mul ((hu x hx).differentiableAt (by norm_num)).hasDerivAt).fun_sub
        ((hasDerivAt_conj_comp ((hv x hx).differentiableAt (by norm_num)).hasDerivAt).fun_mul
          (differentiableAt_deriv_of_contDiffAt_two (hu x hx)).hasDerivAt)) using 1
    simp only [spheroidalAngularOp_apply, map_add, map_mul, map_neg, Complex.conj_ofReal]
    push_cast; ring
  have hc_u : ContinuousOn u (Icc a b) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hc_v : ContinuousOn (fun x ↦ conj (v x)) (Icc a b) :=
    fun x hx ↦ (Complex.continuous_conj.continuousAt.comp (hv x hx).continuousAt).continuousWithinAt
  have hint1 : IntervalIntegrable (fun x ↦ conj (v x) * spheroidalAngularOp s m c u x) volume a b :=
    (hc_v.mul (continuousOn_spheroidalAngularOp s m c h1 hu)).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun x ↦ conj (spheroidalAngularOp s m c v x) * u x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn
      (continuousOn_spheroidalAngularOp s m c h1 hv)).mul hc_u).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_sub hint1 hint2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint1.sub hint2)

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun x ↦ (f x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩

private lemma eventuallyEq_subinterval_Ioo {α : Type*} (f g : ℝ × ℝ → α)
    (h : ∀ a b : ℝ, a ≤ b → -1 < a → b < 1 → Icc a b ⊆ Ioo (-1 : ℝ) 1 →
      a ∈ [[(-1 : ℝ), 1]] → b ∈ [[(-1 : ℝ), 1]] → f (a, b) = g (a, b)) :
    f =ᶠ[𝓝[>] (-1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)] g := by
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0))
    (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))] with ⟨a, b⟩ hp
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  refine h a b (hp.1.2.trans hp.2.1).le hp.1.1 hp.2.2
    (fun x hx ↦ ⟨hp.1.1.trans_le hx.1, hx.2.trans_lt hp.2.2⟩) ?_ ?_ <;> rw [uIcc_of_le hle]
  · exact ⟨hp.1.1.le, hp.1.2.le.trans (by norm_num)⟩
  · exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hp.2.1.le, hp.2.2.le⟩

private lemma tendsto_intervalIntegral_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IntervalIntegrable f volume (-1) 1) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, f x)
      (𝓝[>] (-1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (∫ x in (-1 : ℝ)..1, f x)) := by
  have hc0 : ContinuousOn (fun b ↦ ∫ x in (-1 : ℝ)..b, f x) (Icc (-1 : ℝ) 1) := by
    simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have ha : Tendsto (fun b ↦ ∫ x in (-1 : ℝ)..b, f x) (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    have hmem : Icc (-1 : ℝ) 1 ∈ 𝓝[>] (-1 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num, fun y hy ↦ ⟨hy.2.le, hy.1.out.le⟩⟩
    simpa using ((hc0 (-1) ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin hmem).tendsto
  have hb : Tendsto (fun b ↦ ∫ x in (-1 : ℝ)..b, f x) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ x in (-1 : ℝ)..1, f x)) := by
    have hmem : Icc (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Ioi (-1), isOpen_Ioi, by norm_num, fun y hy ↦ ⟨hy.1.out.le, hy.2.le⟩⟩
    exact ((hc0 1 ⟨by norm_num, le_rfl⟩).mono_of_mem_nhdsWithin hmem).tendsto
  have hprod := (hb.comp tendsto_snd).sub (ha.comp tendsto_fst); rw [sub_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1))
    (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1))] with p hp
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hp1 : p.1 ∈ [[(-1 : ℝ), 1]] := by rw [uIcc_of_le hle]; exact Ioo_subset_Icc_self hp.1
  have hp2 : p.2 ∈ [[(-1 : ℝ), 1]] := by rw [uIcc_of_le hle]; exact Ioo_subset_Icc_self hp.2
  exact intervalIntegral.integral_interval_sub_left
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hp2))
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hp1))

/-- Global formal symmetry of $\mathcal{A}_{s, m, c}$ on $[-1, 1]$ under zero Wronskian flux. -/
theorem polarL2Pairing_spheroidalAngularOp_eq_of_tendsto_zero (s m c : ℝ) {u v : ℝ → ℂ}
    (hu : ∀ x ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ 2 u x) (hv : ∀ x ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ 2 v x)
    (hint₁ : IntervalIntegrable (fun x ↦ conj (v x) * spheroidalAngularOp s m c u x) volume (-1) 1)
    (hint₂ : IntervalIntegrable (fun x ↦ conj (spheroidalAngularOp s m c v x) * u x) volume (-1) 1)
    (hflux_neg : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv v x) * u x - conj (v x) * deriv u x)) (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hflux_pos : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv v x) * u x - conj (v x) * deriv u x)) (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    polarL2Pairing v (spheroidalAngularOp s m c u) =
      polarL2Pairing (spheroidalAngularOp s m c v) u := by
  rw [polarL2Pairing_apply, polarL2Pairing_apply]
  have hlim_lhs := (tendsto_intervalIntegral_Ioo hint₁).sub (tendsto_intervalIntegral_Ioo hint₂)
  have hlim_rhs : Tendsto (fun p : ℝ × ℝ ↦ polarWronskianFlux u v p.2 - polarWronskianFlux u v p.1)
      (𝓝[>] (-1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simp only [polarWronskianFlux_def]
    have h := (hflux_pos.comp tendsto_snd).sub (hflux_neg.comp tendsto_fst)
    rw [sub_zero] at h; exact h
  have heq := eventuallyEq_subinterval_Ioo
    (fun p ↦ (∫ x in p.1..p.2, conj (v x) * spheroidalAngularOp s m c u x) -
      ∫ x in p.1..p.2, conj (spheroidalAngularOp s m c v x) * u x)
    (fun p ↦ polarWronskianFlux u v p.2 - polarWronskianFlux u v p.1)
    fun a b hab _ _ hsub _ _ ↦ integral_conj_mul_spheroidalAngularOp_sub_subinterval s m c hab
      (fun x hx ↦ by nlinarith [(hsub hx).1, (hsub hx).2])
      (fun x hx ↦ hu x (hsub hx)) (fun x hx ↦ hv x (hsub hx))
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' heq.symm))

private lemma eigenmode_pairing_eq {s m c : ℝ} {Λ₁ Λ₂ : ℂ} {u₁ u₂ : ℝ → ℂ}
    (hu₁ : IsSpheroidalAngularEigenmode s m c Λ₁ u₁)
    (hu₂ : IsSpheroidalAngularEigenmode s m c Λ₂ u₂)
    (hint : IntervalIntegrable (fun x ↦ conj (u₁ x) * u₂ x) volume (-1) 1)
    (hflux : HasZeroPolarBoundaryLimit (polarWronskianFlux u₂ u₁)) :
    Λ₂ * polarL2Pairing u₁ u₂ = conj Λ₁ * polarL2Pairing u₁ u₂ := by
  have heq₂ : EqOn (fun x ↦ conj (u₁ x) * spheroidalAngularOp s m c u₂ x)
      (fun x ↦ Λ₂ * (conj (u₁ x) * u₂ x)) (uIoo (-1 : ℝ) 1) := fun x hx ↦ by
    rw [uIoo_of_le (by norm_num)] at hx; dsimp only; rw [hu₂.2 x hx]; ring
  have heq₁ : EqOn (fun x ↦ conj (spheroidalAngularOp s m c u₁ x) * u₂ x)
      (fun x ↦ conj Λ₁ * (conj (u₁ x) * u₂ x)) (uIoo (-1 : ℝ) 1) := fun x hx ↦ by
    rw [uIoo_of_le (by norm_num)] at hx; dsimp only; rw [hu₁.2 x hx, map_mul]; ring
  have hsymm := polarL2Pairing_spheroidalAngularOp_eq_of_tendsto_zero s m c hu₂.1 hu₁.1
    ((hint.const_mul Λ₂).congr_uIoo heq₂.symm) ((hint.const_mul (conj Λ₁)).congr_uIoo heq₁.symm)
    hflux.1 hflux.2
  simpa only [polarL2Pairing_apply, intervalIntegral.integral_congr_uIoo heq₂,
    intervalIntegral.integral_congr_uIoo heq₁, intervalIntegral.integral_const_mul] using hsymm

/-- Eigenvalue reality: every nontrivial classical eigenmode with zero Wronskian flux has
$\mathrm{Im}\,\Lambda = 0$. -/
theorem IsSpheroidalAngularEigenmode.im_eq_zero {s m c : ℝ} {Λ : ℂ} {u : ℝ → ℂ}
    (hu : IsSpheroidalAngularEigenmode s m c Λ u)
    (hint : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume (-1) 1)
    (hpos : 0 < ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2)
    (hflux_neg : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv u x) * u x - conj (u x) * deriv u x)) (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hflux_pos : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv u x) * u x - conj (u x) * deriv u x)) (𝓝[<] (1 : ℝ)) (𝓝 0)) : Λ.im = 0 := by
  have hintC : IntervalIntegrable (fun x ↦ conj (u x) * u x) volume (-1) 1 := by
    have heq : (fun x ↦ conj (u x) * u x) = fun x ↦ ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
      ext x; simpa [Complex.ofReal_pow] using Complex.conj_mul' (u x)
    rw [heq]; exact intervalIntegrable_ofReal hint
  have hsymm := eigenmode_pairing_eq hu hu hintC ⟨hflux_neg, hflux_pos⟩
  rw [polarL2Pairing_self_eq_ofReal_integral_norm_sq] at hsymm
  exact Complex.conj_eq_iff_im.mp
    (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') hsymm).symm

/-- Mode orthogonality under $\overline{\Lambda_1} \neq \Lambda_2$ and zero Wronskian flux. -/
theorem IsSpheroidalAngularEigenmode.polarL2Pairing_eq_zero_of_conj_ne
    {s m c : ℝ} {Λ₁ Λ₂ : ℂ} {u₁ u₂ : ℝ → ℂ} (hu₁ : IsSpheroidalAngularEigenmode s m c Λ₁ u₁)
    (hu₂ : IsSpheroidalAngularEigenmode s m c Λ₂ u₂) (hne : conj Λ₁ ≠ Λ₂)
    (hint : IntervalIntegrable (fun x ↦ conj (u₁ x) * u₂ x) volume (-1) 1)
    (hflux_neg : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv u₁ x) * u₂ x - conj (u₁ x) * deriv u₂ x)) (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hflux_pos : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv u₁ x) * u₂ x - conj (u₁ x) * deriv u₂ x)) (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    polarL2Pairing u₁ u₂ = 0 := by
  have hmul : (Λ₂ - conj Λ₁) * polarL2Pairing u₁ u₂ = 0 := by
    linear_combination eigenmode_pairing_eq hu₁ hu₂ hint ⟨hflux_neg, hflux_pos⟩
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Mode orthogonality at distinct real eigenvalues $\Lambda_1 \neq \Lambda_2$. -/
theorem IsSpheroidalAngularEigenmode.polarL2Pairing_eq_zero_of_ne
    {s m c Λ₁ Λ₂ : ℝ} {u₁ u₂ : ℝ → ℂ} (hu₁ : IsSpheroidalAngularEigenmode s m c Λ₁ u₁)
    (hu₂ : IsSpheroidalAngularEigenmode s m c Λ₂ u₂) (hne : Λ₁ ≠ Λ₂)
    (hint : IntervalIntegrable (fun x ↦ conj (u₁ x) * u₂ x) volume (-1) 1)
    (hflux_neg : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv u₁ x) * u₂ x - conj (u₁ x) * deriv u₂ x)) (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hflux_pos : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv u₁ x) * u₂ x - conj (u₁ x) * deriv u₂ x)) (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    polarL2Pairing u₁ u₂ = 0 :=
  hu₁.polarL2Pairing_eq_zero_of_conj_ne hu₂
    (by rw [Complex.conj_ofReal]; exact Complex.ofReal_injective.ne hne) hint hflux_neg hflux_pos

private lemma rayleigh_signedSpinOp (σ s m c Λ : ℝ) (hσ : σ ^ 2 = 1) {u : ℝ → ℂ}
    (hu : IsSpheroidalAngularEigenmode s m c Λ u)
    (hint_u : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume (-1) 1)
    (hint_eth : IntervalIntegrable (fun x ↦ ‖signedSpinOp σ s m c u x‖ ^ 2) volume (-1) 1)
    (hflux : HasZeroPolarBoundaryLimit (fun x ↦
      ((σ * Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * conj (signedSpinOp σ s m c u x) * u x)) :
    Λ * (∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) =
      (∫ x in (-1 : ℝ)..1, ‖signedSpinOp σ s m c u x‖ ^ 2) +
        ∫ x in (-1 : ℝ)..1, (s * (s + σ) - c ^ 2 - 2 * m * c - 2 * σ * c * x) * ‖u x‖ ^ 2 := by
  let pot : ℝ → ℝ := fun x ↦ s * (s + σ) - c ^ 2 - 2 * m * c - 2 * σ * c * x
  let F : ℝ → ℂ := fun x ↦
    ((σ * Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * conj (signedSpinOp σ s m c u x) * u x
  have hint_pot : IntervalIntegrable (fun x ↦ pot x * ‖u x‖ ^ 2) volume (-1) 1 :=
    hint_u.continuousOn_mul (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hsub_eq := eventuallyEq_subinterval_Ioo
    (fun p ↦ (∫ x in p.1..p.2, ((Λ * ‖u x‖ ^ 2 : ℝ) : ℂ)) -
      ((∫ x in p.1..p.2, ((‖signedSpinOp σ s m c u x‖ ^ 2 : ℝ) : ℂ)) +
        ∫ x in p.1..p.2, ((pot x * ‖u x‖ ^ 2 : ℝ) : ℂ)))
    (fun p ↦ -(F p.2 - F p.1)) fun a b hab ha hb hsub hpa hpb ↦ by
      have hibp := integral_conj_mul_signedSpinOp_subinterval σ s m c hab ha hb
        (fun x hx ↦ (hu.1 x (hsub hx)).of_le (by norm_num)) fun x hx ↦
          contDiffAt_one_signedSpinOp σ s m c (hsub hx)
            ((hu.1 x (hsub hx)).derivWithin (m := 1) (by norm_num))
            ((hu.1 x (hsub hx)).of_le (by norm_num))
      have hcongr_eth : EqOn (fun x ↦ conj (signedSpinOp σ s m c u x) * signedSpinOp σ s m c u x)
          (fun x ↦ ((‖signedSpinOp σ s m c u x‖ ^ 2 : ℝ) : ℂ)) [[a, b]] := fun x _ ↦ by
        simpa [Complex.ofReal_pow] using Complex.conj_mul' (signedSpinOp σ s m c u x)
      have hcongr_adj : EqOn
          (fun x ↦ conj (signedSpinOp (-σ) (s + σ) m c (signedSpinOp σ s m c u) x) * u x)
          (fun x ↦ ((Λ * ‖u x‖ ^ 2 : ℝ) : ℂ) - ((pot x * ‖u x‖ ^ 2 : ℝ) : ℂ)) [[a, b]] := by
        intro x hx; rw [uIcc_of_le hab] at hx
        have hadj : signedSpinOp (-σ) (s + σ) m c (signedSpinOp σ s m c u) x =
            (Λ : ℂ) * u x - (pot x : ℂ) * u x :=
          eq_sub_of_add_eq ((signed_ladder_factorization σ s m c hσ (hsub hx)
            (hu.1 x (hsub hx))).symm.trans (hu.2 x (hsub hx)))
        have hnorm : conj (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
          simpa [Complex.ofReal_pow] using Complex.conj_mul' (u x)
        dsimp only; rw [hadj, map_sub, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
        rw [show ((Λ : ℂ) * conj (u x) - (pot x : ℂ) * conj (u x)) * u x =
          ((Λ : ℂ) - (pot x : ℂ)) * (conj (u x) * u x) by ring, hnorm]; push_cast; ring
      rw [intervalIntegral.integral_congr hcongr_eth, intervalIntegral.integral_congr hcongr_adj,
        intervalIntegral.integral_sub
          ((intervalIntegrable_ofReal (hint_u.const_mul Λ)).mono_set (uIcc_subset_uIcc hpa hpb))
          ((intervalIntegrable_ofReal hint_pot).mono_set (uIcc_subset_uIcc hpa hpb))] at hibp
      dsimp only [F]; linear_combination -hibp
  have hlim_lhs :=
    (tendsto_intervalIntegral_Ioo (intervalIntegrable_ofReal (hint_u.const_mul Λ))).sub
      ((tendsto_intervalIntegral_Ioo (intervalIntegrable_ofReal hint_eth)).add
        (tendsto_intervalIntegral_Ioo (intervalIntegrable_ofReal hint_pot)))
  have hlim_rhs : Tendsto (fun p : ℝ × ℝ ↦ -(F p.2 - F p.1))
      (𝓝[>] (-1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h := ((hflux.2.comp tendsto_snd).sub (hflux.1.comp tendsto_fst)).neg
    rw [sub_zero, neg_zero] at h; exact h
  have hzeroC := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hsub_eq.symm)
  simp only [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul] at hzeroC
  exact Complex.ofReal_injective (by rw [Complex.ofReal_add]; exact sub_eq_zero.mp hzeroC)

/-- Exact spin-raising Rayleigh identity for a classical eigenmode at real $\Lambda$. -/
theorem IsSpheroidalAngularEigenmode.rayleigh_spinRaiseOp {s m c Λ : ℝ} {u : ℝ → ℂ}
    (hu : IsSpheroidalAngularEigenmode s m c Λ u)
    (hint_u : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume (-1) 1)
    (hint_eth : IntervalIntegrable (fun x ↦ ‖spinRaiseOp s m c u x‖ ^ 2) volume (-1) 1)
    (hfn : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) * conj (spinRaiseOp s m c u x) * u x)
      (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hfp : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) * conj (spinRaiseOp s m c u x) * u x)
      (𝓝[<] (1 : ℝ)) (𝓝 0)) : Λ * (∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) =
      (∫ x in (-1 : ℝ)..1, ‖spinRaiseOp s m c u x‖ ^ 2) +
        ∫ x in (-1 : ℝ)..1, (s * (s + 1) - c ^ 2 - 2 * m * c - 2 * c * x) * ‖u x‖ ^ 2 := by
  simpa [signedSpinOp_one] using rayleigh_signedSpinOp 1 s m c Λ (by norm_num) hu hint_u
    (by simpa [signedSpinOp_one] using hint_eth)
    ⟨by simpa [signedSpinOp_one] using hfn, by simpa [signedSpinOp_one] using hfp⟩

/-- Exact spin-lowering Rayleigh identity for a classical eigenmode at real $\Lambda$. -/
theorem IsSpheroidalAngularEigenmode.rayleigh_spinLowerOp {s m c Λ : ℝ} {u : ℝ → ℂ}
    (hu : IsSpheroidalAngularEigenmode s m c Λ u)
    (hint_u : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume (-1) 1)
    (hint_eth : IntervalIntegrable (fun x ↦ ‖spinLowerOp s m c u x‖ ^ 2) volume (-1) 1)
    (hfn : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) * conj (spinLowerOp s m c u x) * u x)
      (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hfp : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) * conj (spinLowerOp s m c u x) * u x)
      (𝓝[<] (1 : ℝ)) (𝓝 0)) : Λ * (∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) =
      (∫ x in (-1 : ℝ)..1, ‖spinLowerOp s m c u x‖ ^ 2) +
        ∫ x in (-1 : ℝ)..1, (s * (s - 1) - c ^ 2 - 2 * m * c + 2 * c * x) * ‖u x‖ ^ 2 := by
  have h := rayleigh_signedSpinOp (-1) s m c Λ (by norm_num) hu hint_u
    (by simpa [signedSpinOp_neg_one] using hint_eth) ⟨by simpa [signedSpinOp_neg_one, neg_mul]
      using hfn.neg, by simpa [signedSpinOp_neg_one, neg_mul] using hfp.neg⟩
  have hpot : (fun x ↦ (s * (s + (-1)) - c ^ 2 - 2 * m * c - 2 * (-1) * c * x) * ‖u x‖ ^ 2) =
      fun x ↦ (s * (s - 1) - c ^ 2 - 2 * m * c + 2 * c * x) * ‖u x‖ ^ 2 := by ext x; ring
  rw [hpot, signedSpinOp_neg_one] at h; exact h

private lemma eq_zero_on_Ioo_of_integral_norm_sq_eq_zero {f : ℝ → ℂ}
    (hcont : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousAt f x) (hzero : ∫ x in (-1 : ℝ)..1, ‖f x‖ ^ 2 = 0)
    (hint : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume (-1) 1) :
    ∀ x ∈ Ioo (-1 : ℝ) 1, f x = 0 := fun x₀ hx₀ ↦ by
  by_contra hne; set a := (-1 + x₀) / 2; set b := (x₀ + 1) / 2
  have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp [a]; linarith [hx₀.1], by dsimp [a]; linarith [hx₀.2]⟩
  have hb : b ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp [b]; linarith [hx₀.1], by dsimp [b]; linarith [hx₀.2]⟩
  have hab : a < b := by dsimp [a, b]; linarith [hx₀.1, hx₀.2]
  have hc_sub : ContinuousOn (fun x ↦ ‖f x‖ ^ 2) (Icc a b) := fun y hy ↦
    (((hcont y ⟨ha.1.trans_le hy.1, hy.2.trans_lt hb.2⟩).norm).pow 2).continuousWithinAt
  have hpos_sub := intervalIntegral.integral_pos hab hc_sub (fun y _ ↦ sq_nonneg _)
    ⟨x₀, ⟨by dsimp [a]; linarith [hx₀.1], by dsimp [b]; linarith [hx₀.2]⟩,
      sq_pos_of_pos (norm_pos_iff.mpr hne)⟩
  linarith [intervalIntegral.integral_mono_interval ha.1.le hab.le hb.2.le
    (Filter.Eventually.of_forall fun y ↦ sq_nonneg _) hint]

/-- Mode orthogonality at distinct complex eigenvalues $\Lambda_1 \neq \Lambda_2$ when $u_1$ also
has integrable $|u_1|^2$ and vanishing self-flux. -/
theorem IsSpheroidalAngularEigenmode.polarL2Pairing_eq_zero_of_ne_of_self_flux
    {s m c : ℝ} {Λ₁ Λ₂ : ℂ} {u₁ u₂ : ℝ → ℂ} (hu₁ : IsSpheroidalAngularEigenmode s m c Λ₁ u₁)
    (hu₂ : IsSpheroidalAngularEigenmode s m c Λ₂ u₂) (hne : Λ₁ ≠ Λ₂)
    (hint : IntervalIntegrable (fun x ↦ conj (u₁ x) * u₂ x) volume (-1) 1)
    (hflux_neg : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv u₁ x) * u₂ x - conj (u₁ x) * deriv u₂ x)) (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hflux_pos : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv u₁ x) * u₂ x - conj (u₁ x) * deriv u₂ x)) (𝓝[<] (1 : ℝ)) (𝓝 0))
    (hint₁ : IntervalIntegrable (fun x ↦ ‖u₁ x‖ ^ 2) volume (-1) 1)
    (hself_neg : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv u₁ x) * u₁ x - conj (u₁ x) * deriv u₁ x)) (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hself_pos : Tendsto (fun x ↦ ((1 - x ^ 2 : ℝ) : ℂ) *
      (conj (deriv u₁ x) * u₁ x - conj (u₁ x) * deriv u₁ x)) (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    polarL2Pairing u₁ u₂ = 0 := by
  have hnonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, ‖u₁ x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  rcases hnonneg.eq_or_lt with hzero | hpos
  · have hu₁0 := eq_zero_on_Ioo_of_integral_norm_sq_eq_zero
      (fun x hx ↦ (hu₁.1 x hx).continuousAt) hzero.symm hint₁
    rw [polarL2Pairing_apply, intervalIntegral.integral_congr_uIoo (g := fun _ ↦ 0) (fun x hx ↦ by
      rw [uIoo_of_le (by norm_num)] at hx; simp [hu₁0 x hx]), intervalIntegral.integral_zero]
  · have him : Λ₁.im = 0 := hu₁.im_eq_zero hint₁ hpos hself_neg hself_pos
    exact hu₁.polarL2Pairing_eq_zero_of_conj_ne hu₂
      (by rwa [Complex.conj_eq_iff_im.mpr him]) hint hflux_neg hflux_pos

private lemma eq_const_iff_of_rayleigh_zero {Λ C : ℝ} {u f : ℝ → ℂ}
    (hclean : Λ * (∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) =
      (∫ x in (-1 : ℝ)..1, ‖f x‖ ^ 2) + C * ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2)
    (hcont : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousAt f x)
    (hint : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume (-1) 1)
    (hpos : 0 < ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) : Λ = C ↔ ∀ x ∈ Ioo (-1 : ℝ) 1, f x = 0 := by
  refine ⟨fun hΛ ↦ eq_zero_on_Ioo_of_integral_norm_sq_eq_zero hcont
    (by linarith [hclean, congrArg (· * ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) hΛ]) hint, fun hker ↦ ?_⟩
  have hcongr : EqOn (fun x ↦ ‖f x‖ ^ 2) (fun _ ↦ 0) (uIoo (-1 : ℝ) 1) := fun x hx ↦ by
    rw [uIoo_of_le (by norm_num)] at hx; dsimp only; rw [hker x hx, norm_zero, zero_pow two_ne_zero]
  rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_zero, zero_add]
    at hclean
  exact mul_right_cancel₀ hpos.ne' hclean

/-- Spherical saturation: $\Lambda = s(s + 1)$ iff $\eth_{s, m, 0} u = 0$ on $(-1, 1)$. -/
theorem IsSpheroidalAngularEigenmode.eq_spin_mul_add_one_iff_spinRaiseOp_eq_zero
    {s m Λ : ℝ} {u : ℝ → ℂ} (hu : IsSpheroidalAngularEigenmode s m 0 Λ u)
    (hint_u : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume (-1) 1)
    (hint_raise : IntervalIntegrable (fun x ↦ ‖spinRaiseOp s m 0 u x‖ ^ 2) volume (-1) 1)
    (hflux_neg : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) * conj (spinRaiseOp s m 0 u x) * u x)
      (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hflux_pos : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) * conj (spinRaiseOp s m 0 u x) * u x)
      (𝓝[<] (1 : ℝ)) (𝓝 0)) (hpos : 0 < ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) :
    Λ = s * (s + 1) ↔ ∀ x ∈ Ioo (-1 : ℝ) 1, spinRaiseOp s m 0 u x = 0 :=
  eq_const_iff_of_rayleigh_zero
    (by simpa [sub_zero, intervalIntegral.integral_const_mul] using
      hu.rayleigh_spinRaiseOp hint_u hint_raise hflux_neg hflux_pos)
    (fun x hx ↦ (differentiableAt_spinRaiseOp s m 0 hx (hu.1 x hx)).continuousAt) hint_raise hpos

/-- Spherical saturation: $\Lambda = s(s - 1)$ iff $\bar{\eth}_{s, m, 0} u = 0$ on $(-1, 1)$. -/
theorem IsSpheroidalAngularEigenmode.eq_spin_mul_sub_one_iff_spinLowerOp_eq_zero
    {s m Λ : ℝ} {u : ℝ → ℂ} (hu : IsSpheroidalAngularEigenmode s m 0 Λ u)
    (hint_u : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume (-1) 1)
    (hint_lower : IntervalIntegrable (fun x ↦ ‖spinLowerOp s m 0 u x‖ ^ 2) volume (-1) 1)
    (hflux_neg : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) * conj (spinLowerOp s m 0 u x) * u x)
      (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hflux_pos : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) * conj (spinLowerOp s m 0 u x) * u x)
      (𝓝[<] (1 : ℝ)) (𝓝 0)) (hpos : 0 < ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) :
    Λ = s * (s - 1) ↔ ∀ x ∈ Ioo (-1 : ℝ) 1, spinLowerOp s m 0 u x = 0 :=
  eq_const_iff_of_rayleigh_zero
    (by simpa [sub_zero, add_zero, intervalIntegral.integral_const_mul] using
      hu.rayleigh_spinLowerOp hint_u hint_lower hflux_neg hflux_pos)
    (fun x hx ↦ (differentiableAt_spinLowerOp s m 0 hx (hu.1 x hx)).continuousAt) hint_lower hpos

private lemma oblate_linear_term_lower_bound (σ s m c x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hσ : |σ| = 1) : s * (s + σ) - c ^ 2 - 2 * |c| * (|m| + 1) ≤
      s * (s + σ) - c ^ 2 - 2 * m * c - 2 * σ * c * x := by
  have hcx : |σ * c * x| ≤ |c| := by
    rw [abs_mul, abs_mul, hσ, one_mul]
    exact mul_le_of_le_one_right (abs_nonneg c) (abs_le.mpr hx)
  have hmc : |m * c| = |c| * |m| := by rw [abs_mul, mul_comm]
  linarith [neg_abs_le (m * c), le_abs_self (m * c),
    neg_abs_le (σ * c * x), le_abs_self (σ * c * x)]

/-- Oblate spheroidal eigenvalue lower bound $|s|(|s| + 1) - c^2 - 2 |c| (|m| + 1) \le \Lambda$. -/
theorem IsSpheroidalAngularEigenmode.oblate_lower_bound {s m c Λ : ℝ} {u : ℝ → ℂ}
    (hu : IsSpheroidalAngularEigenmode s m c Λ u)
    (hint_u : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume (-1) 1)
    (hint_raise : IntervalIntegrable (fun x ↦ ‖spinRaiseOp s m c u x‖ ^ 2) volume (-1) 1)
    (hint_lower : IntervalIntegrable (fun x ↦ ‖spinLowerOp s m c u x‖ ^ 2) volume (-1) 1)
    (hflux_raise_neg : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) *
      conj (spinRaiseOp s m c u x) * u x) (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hflux_raise_pos : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) *
      conj (spinRaiseOp s m c u x) * u x) (𝓝[<] (1 : ℝ)) (𝓝 0))
    (hflux_lower_neg : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) *
      conj (spinLowerOp s m c u x) * u x) (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hflux_lower_pos : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) *
      conj (spinLowerOp s m c u x) * u x) (𝓝[<] (1 : ℝ)) (𝓝 0))
    (hpos : 0 < ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) :
    |s| * (|s| + 1) - c ^ 2 - 2 * |c| * (|m| + 1) ≤ Λ := by
  have hstep : ∀ (σ : ℝ), σ ^ 2 = 1 → |σ| = 1 →
      IntervalIntegrable (fun x ↦ ‖signedSpinOp σ s m c u x‖ ^ 2) volume (-1) 1 →
      HasZeroPolarBoundaryLimit (fun x ↦
        ((σ * Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * conj (signedSpinOp σ s m c u x) * u x) →
      s * (s + σ) - c ^ 2 - 2 * |c| * (|m| + 1) ≤ Λ := by
    intro σ hσ habs hint_e hfl
    have hray := rayleigh_signedSpinOp σ s m c Λ hσ hu hint_u hint_e hfl
    have hnn : 0 ≤ ∫ x in (-1 : ℝ)..1, ‖signedSpinOp σ s m c u x‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg _
    have hint_pot : IntervalIntegrable
        (fun x ↦ (s * (s + σ) - c ^ 2 - 2 * m * c - 2 * σ * c * x) * ‖u x‖ ^ 2) volume (-1) 1 :=
      hint_u.continuousOn_mul
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    have hmono : (s * (s + σ) - c ^ 2 - 2 * |c| * (|m| + 1)) * (∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) ≤
        ∫ x in (-1 : ℝ)..1, (s * (s + σ) - c ^ 2 - 2 * m * c - 2 * σ * c * x) * ‖u x‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by norm_num) (hint_u.const_mul _) hint_pot
        fun x hx ↦ mul_le_mul_of_nonneg_right
          (oblate_linear_term_lower_bound σ s m c x hx habs) (sq_nonneg _)
    nlinarith [hray, hnn, hmono, hpos]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact hstep 1 (by norm_num) (by norm_num) (by simpa [signedSpinOp_one] using hint_raise)
      ⟨by simpa [signedSpinOp_one] using hflux_raise_neg,
       by simpa [signedSpinOp_one] using hflux_raise_pos⟩
  · have hspin : (-s) * (-s + 1) = s * (s + (-1)) := by ring
    rw [abs_of_neg hs, hspin]
    exact hstep (-1) (by norm_num) (by norm_num) (by simpa [signedSpinOp_neg_one] using hint_lower)
      ⟨by simpa [signedSpinOp_neg_one, neg_mul] using hflux_lower_neg.neg,
       by simpa [signedSpinOp_neg_one, neg_mul] using hflux_lower_pos.neg⟩

/-- Spherical ($c = 0$) spectral coercivity $|s|(|s| + 1) \le \Lambda$. -/
theorem IsSpheroidalAngularEigenmode.abs_spin_mul_le_of_zero {s m Λ : ℝ} {u : ℝ → ℂ}
    (hu : IsSpheroidalAngularEigenmode s m 0 Λ u)
    (hint_u : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume (-1) 1)
    (hint_raise : IntervalIntegrable (fun x ↦ ‖spinRaiseOp s m 0 u x‖ ^ 2) volume (-1) 1)
    (hint_lower : IntervalIntegrable (fun x ↦ ‖spinLowerOp s m 0 u x‖ ^ 2) volume (-1) 1)
    (hflux_raise_neg : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) *
      conj (spinRaiseOp s m 0 u x) * u x) (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hflux_raise_pos : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) *
      conj (spinRaiseOp s m 0 u x) * u x) (𝓝[<] (1 : ℝ)) (𝓝 0))
    (hflux_lower_neg : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) *
      conj (spinLowerOp s m 0 u x) * u x) (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hflux_lower_pos : Tendsto (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ) *
      conj (spinLowerOp s m 0 u x) * u x) (𝓝[<] (1 : ℝ)) (𝓝 0))
    (hpos : 0 < ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) : |s| * (|s| + 1) ≤ Λ := by
  simpa using hu.oblate_lower_bound hint_u hint_raise hint_lower hflux_raise_neg hflux_raise_pos
    hflux_lower_neg hflux_lower_pos hpos

/-! ### Section 4: Spin-Weighted Ground-State Harmonic and Non-Eigenmode Witnesses -/

/-- Spin-weighted ground-state harmonic profile $u_s(x) = (1 + x)^s$ for $s \in \mathbb{N}$. -/
noncomputable def groundHarmonicProfile (s : ℕ) (x : ℝ) : ℂ := ((1 + x : ℝ) : ℂ) ^ s

/-- Function-level defining formula for `groundHarmonicProfile`. -/
theorem groundHarmonicProfile_def (s : ℕ) :
    groundHarmonicProfile s = fun x ↦ ((1 + x : ℝ) : ℂ) ^ s := by
  ext x; simp only [groundHarmonicProfile]

/-- Pointwise evaluation of `groundHarmonicProfile s` at $x$. -/
@[grind =] theorem groundHarmonicProfile_apply (s : ℕ) (x : ℝ) :
    groundHarmonicProfile s x = ((1 + x : ℝ) : ℂ) ^ s := by
  simp only [groundHarmonicProfile]

/-- Smoothness of the ground-state harmonic profile $u_s(x) = (1 + x)^s$ on $\mathbb{R}$. -/
theorem contDiff_groundHarmonicProfile (s : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (groundHarmonicProfile s) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_id)).pow s

/-- First derivative of the ground-state harmonic profile $u_s(x) = (1 + x)^s$. -/
theorem hasDerivAt_groundHarmonicProfile (s : ℕ) (x : ℝ) :
    HasDerivAt (groundHarmonicProfile s) ((s : ℂ) * ((1 + x : ℝ) : ℂ) ^ (s - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ ((1 + y : ℝ) : ℂ)) 1 x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).ofReal_comp
  simpa [groundHarmonicProfile_def] using h1.fun_pow s

/-- The ground-state profile $u_s(x) = (1 + x)^s$ lies in $\ker \eth_{s, -s, 0}$ on $(-1, 1)$. -/
theorem spinRaiseOp_groundHarmonicProfile (s : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    spinRaiseOp s (-s) 0 (groundHarmonicProfile s) x = 0 := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [spinRaiseOp_apply, (hasDerivAt_groundHarmonicProfile s x).deriv, oblateShiftProfile_apply,
    groundHarmonicProfile_apply]
  cases s with
  | zero => simp
  | succ k =>
    have hwC : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
    have hsqC : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt hpos.le
    simp only [Nat.add_sub_cancel]; push_cast; field_simp [hwC]; rw [hsqC]; ring

/-- Positive witness: $u_s(x) = (1 + x)^s$ is an eigenmode of $\mathcal{A}_{s, -s, 0}$. -/
theorem isSpheroidalAngularEigenmode_groundHarmonicProfile (s : ℕ) :
    IsSpheroidalAngularEigenmode s (-s) 0 ((s : ℂ) * ((s : ℂ) + 1)) (groundHarmonicProfile s) := by
  refine ⟨fun x _ ↦ (contDiff_groundHarmonicProfile s (n := 2)).contDiffAt, fun x hx ↦ ?_⟩
  rw [spheroidalAngularOp_zero_eq_spinLowerOp_spinRaiseOp s (-s) hx
    (contDiff_groundHarmonicProfile s (n := 2)).contDiffAt]
  have hker_ev : spinRaiseOp s (-s) 0 (groundHarmonicProfile s) =ᶠ[𝓝 x] 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using spinRaiseOp_groundHarmonicProfile s hy
  rw [spinLowerOp_apply, hker_ev.deriv_eq, hker_ev.self_of_nhds]; simp

/-- Exact $L^2([-1, 1])$ norm square $\int_{-1}^1 \|u_s(x)\|^2\, dx = 2^{2 s + 1} / (2 s + 1)$. -/
theorem integral_norm_sq_groundHarmonicProfile (s : ℕ) :
    ∫ x in (-1 : ℝ)..1, ‖groundHarmonicProfile s x‖ ^ 2 = (2 : ℝ) ^ (2 * s + 1) / (2 * s + 1) := by
  have hcongr : EqOn (fun x : ℝ ↦ ‖groundHarmonicProfile s x‖ ^ 2)
      (fun x : ℝ ↦ (1 + x) ^ (2 * s)) [[(-1 : ℝ), 1]] := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num)] at hx; dsimp only; rw [groundHarmonicProfile_apply, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1]), ← pow_mul, mul_comm]
  have hd : ∀ x ∈ [[(-1 : ℝ), 1]],
      HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (2 * s + 1) / (2 * s + 1)) ((1 + x) ^ (2 * s)) x := by
    intro x _; have hne : ((2 * s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
    convert (h1.fun_pow (2 * s + 1)).div_const ((2 * s + 1 : ℕ) : ℝ) using 1
    · ext y; push_cast; rfl
    · simp only [Nat.add_sub_cancel, mul_one]; rw [mul_div_cancel_left₀ _ hne]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.add continuous_id).pow (2 * s)).intervalIntegrable (-1) 1)]; norm_num

/-- Strict positivity of the $L^2([-1, 1])$ norm square of $u_s(x) = (1 + x)^s$. -/
theorem integral_norm_sq_groundHarmonicProfile_pos (s : ℕ) :
    0 < ∫ x in (-1 : ℝ)..1, ‖groundHarmonicProfile s x‖ ^ 2 := by
  rw [integral_norm_sq_groundHarmonicProfile]; positivity

/-- Real-exponent ground-state harmonic profile $u_s(x) = (1 + x)^s$ for real spin weight $s$. -/
noncomputable def realGroundHarmonicProfile (s x : ℝ) : ℂ := (((1 + x) ^ s : ℝ) : ℂ)

/-- Function-level defining formula for `realGroundHarmonicProfile`. -/
theorem realGroundHarmonicProfile_def (s : ℝ) :
    realGroundHarmonicProfile s = fun x ↦ (((1 + x) ^ s : ℝ) : ℂ) := by
  ext x; simp only [realGroundHarmonicProfile]

/-- Pointwise evaluation of `realGroundHarmonicProfile s` at $x$. -/
@[grind =] theorem realGroundHarmonicProfile_apply (s x : ℝ) :
    realGroundHarmonicProfile s x = (((1 + x) ^ s : ℝ) : ℂ) := by
  simp only [realGroundHarmonicProfile]

/-- Compatibility between `realGroundHarmonicProfile` and `groundHarmonicProfile`
at $s \in \mathbb{N}$. -/
theorem realGroundHarmonicProfile_natCast (s : ℕ) (x : ℝ) :
    realGroundHarmonicProfile (s : ℝ) x = groundHarmonicProfile s x := by
  simp only [realGroundHarmonicProfile_apply, groundHarmonicProfile_apply, Real.rpow_natCast,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]

/-- Smoothness of `realGroundHarmonicProfile s` at every $x > -1$. -/
theorem contDiffAt_realGroundHarmonicProfile (s : ℝ) {x : ℝ} (hx : -1 < x) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (realGroundHarmonicProfile s) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by dsimp; linarith))

/-- First derivative of `realGroundHarmonicProfile s` at $x > -1$. -/
theorem hasDerivAt_realGroundHarmonicProfile (s : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (realGroundHarmonicProfile s) ((s * (1 + x) ^ (s - 1) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
  simpa [realGroundHarmonicProfile_def] using (h1.rpow_const (Or.inl (by linarith))).ofReal_comp

/-- For any real $s$, $u_s(x) = (1 + x)^s$ lies in $\ker \eth_{s, -s, 0}$ on $(-1, 1)$. -/
theorem spinRaiseOp_realGroundHarmonicProfile (s : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    spinRaiseOp s (-s) 0 (realGroundHarmonicProfile s) x = 0 := by
  have h1x : 0 < 1 + x := by linarith [hx.1]
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [spinRaiseOp_apply, (hasDerivAt_realGroundHarmonicProfile s hx.1).deriv,
    oblateShiftProfile_apply, realGroundHarmonicProfile_apply]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
  have hw : Real.sqrt (1 - x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hpow : (1 + x) ^ s = (1 + x) ^ (s - 1) * (1 + x) := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring, Real.rpow_add h1x, Real.rpow_one]
  field_simp [hw]; rw [Real.sq_sqrt hpos.le, hpow]; ring

/-- Positive real-spin witness: for any real $s$, $u_s(x) = (1 + x)^s$ is an eigenmode of
$\mathcal{A}_{s, -s, 0}$ with eigenvalue $s(s + 1)$. -/
theorem isSpheroidalAngularEigenmode_realGroundHarmonicProfile (s : ℝ) :
    IsSpheroidalAngularEigenmode s (-s) 0 ((s : ℂ) * ((s : ℂ) + 1))
      (realGroundHarmonicProfile s) := by
  refine ⟨fun x hx ↦ contDiffAt_realGroundHarmonicProfile s hx.1 (n := 2), fun x hx ↦ ?_⟩
  rw [spheroidalAngularOp_zero_eq_spinLowerOp_spinRaiseOp s (-s) hx
    (contDiffAt_realGroundHarmonicProfile s hx.1 (n := 2))]
  have hker_ev : spinRaiseOp s (-s) 0 (realGroundHarmonicProfile s) =ᶠ[𝓝 x] 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using
      spinRaiseOp_realGroundHarmonicProfile s hy
  rw [spinLowerOp_apply, hker_ev.deriv_eq, hker_ev.self_of_nhds]; simp

/-- Exact $L^2([-1, 1])$ norm square $\int_{-1}^1 \|u_s(x)\|^2\, dx = 2^{2 s + 1} / (2 s + 1)$
for any real spin weight $s > 0$. -/
theorem integral_norm_sq_realGroundHarmonicProfile {s : ℝ} (hs : 0 < s) :
    ∫ x in (-1 : ℝ)..1, ‖realGroundHarmonicProfile s x‖ ^ 2 =
      (2 : ℝ) ^ (2 * s + 1) / (2 * s + 1) := by
  have hcongr : EqOn (fun x : ℝ ↦ ‖realGroundHarmonicProfile s x‖ ^ 2)
      (fun x : ℝ ↦ (1 + x) ^ (2 * s)) [[(-1 : ℝ), 1]] := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num)] at hx
    have h1x : 0 ≤ 1 + x := by linarith [hx.1]
    dsimp only
    rw [realGroundHarmonicProfile_apply, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg h1x s), ← Real.rpow_natCast, ← Real.rpow_mul h1x]
    congr 1; push_cast; ring
  have hd : ∀ x ∈ [[(-1 : ℝ), 1]],
      HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (2 * s + 1) / (2 * s + 1)) ((1 + x) ^ (2 * s)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
    have hp := (h1.rpow_const (Or.inr (by linarith : (1 : ℝ) ≤ 2 * s + 1))).div_const (2 * s + 1)
    convert hp using 1
    have hne : (2 * s + 1 : ℝ) ≠ 0 := by linarith
    rw [show 2 * s + 1 - 1 = 2 * s by ring]; field_simp [hne]
  have hcont : Continuous (fun x : ℝ ↦ (1 + x) ^ (2 * s)) :=
    (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (-1) 1),
    show (1 : ℝ) + (-1) = 0 by ring, show (1 : ℝ) + 1 = 2 by norm_num,
    Real.zero_rpow (by linarith), zero_div, sub_zero]

/-- Strict positivity of the $L^2([-1, 1])$ norm square of `realGroundHarmonicProfile s`
for $s > 0$. -/
theorem integral_norm_sq_realGroundHarmonicProfile_pos {s : ℝ} (hs : 0 < s) :
    0 < ∫ x in (-1 : ℝ)..1, ‖realGroundHarmonicProfile s x‖ ^ 2 := by
  rw [integral_norm_sq_realGroundHarmonicProfile hs]; positivity

/-- Negative witness: $u(x) = 1$ is not an eigenmode of $\mathcal{A}_{1, -1, 0}$. -/
theorem not_isSpheroidalAngularEigenmode_const_one (Λ : ℂ) :
    ¬ IsSpheroidalAngularEigenmode 1 (-1) 0 Λ (fun _ ↦ 1) := fun heig ↦ by
  have h0 := heig.2 0 (by norm_num); have hhalf := heig.2 (1 / 2) (by norm_num)
  simp only [spheroidalAngularOp_apply, spheroidalAngularPotential_apply, deriv_const] at h0 hhalf
  norm_num at h0 hhalf; have heq : (2 : ℂ) = 4 / 3 := h0.trans hhalf.symm; norm_num at heq

end PaperLib.SpinTeukolsky
