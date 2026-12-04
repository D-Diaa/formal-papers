module

public import PaperLib.Analysis.Gabor.LinearIndependence
public import PaperLib.Analysis.Gabor.ZakTransform
public import Mathlib.Analysis.Fourier.AddCircleMulti

import PaperLib.Topology.Circle.Bruschlinsky
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Gabor Analysis: Weyl Shifts, Zak Zeroes, Schwartz–Zak Regularity, and HRT

Symmetric Weyl time-frequency shift operators $W_{a, b} = e^{-\pi i a b} M_b T_a$ on
$\mathbb{R} \to \mathbb{C}$ and $L^2(\mathbb{R}, \mathbb{C})$, the scalar Zak quasi-periodicity
zero theorem on $[0, 1]^2$, the discrete Kronecker density theorem on `UnitAddTorus d`, the
Zak-domain shift-vanishing theorem, the Schwartz–Zak regularity equivalence (including Zak-domain
reconstruction of Schwartz windows via `UnitAddTorus` Fourier decay), and the Schwartz-space
Heil–Ramanathan–Topiwala (HRT) conjecture with base cases and concrete witnesses.

## Main declarations

- Weyl shifts (`Gabor`): `symmTimeFreqShiftFun`, `symmTimeFreqShiftFun_def`,
  `symmTimeFreqShiftFun_apply`, `symmTimeFreqShiftFun_eq_smul_timeFreqShiftFun`,
  `symmTimeFreqShiftFun_zero_zero`, `symmTimeFreqShiftFun_comp`, `symmTimeFreqShiftLp`,
  `symmTimeFreqShiftLp_def`, `symmTimeFreqShiftLp_apply`, `coeFn_symmTimeFreqShiftLp`,
  `coeFn_symmTimeFreqShiftLp_toLp`, `symmTimeFreqShiftLp_zero_zero`,
  `symmTimeFreqShiftLp_comp`, `symmTimeFreqShiftLp_symm`, `zakTransform_symmTimeFreqShiftFun`.
- Scalar Zak quasi-periodicity & zero theorem (`Gabor`): `IsScalarZakQuasiPeriodic`,
  `isScalarZakQuasiPeriodic_def`, `isScalarZakQuasiPeriodic_iff`,
  `isScalarZakQuasiPeriodic_zakTransform`, `IsScalarZakQuasiPeriodic.add_int_left`,
  `IsScalarZakQuasiPeriodic.add_int_right`, `IsScalarZakQuasiPeriodic.add_int`,
  `exists_eq_zero_Icc_of_isScalarZakQuasiPeriodic`,
  `eq_zero_of_isScalarZakQuasiPeriodic_of_shift_eq`.
- Discrete Kronecker theorem (`UnitAddTorus`): `UnitAddTorus.denseRange_coe_add_nsmul_iff`.
- Schwartz–Zak equivalence (`Gabor`): `MemWienerShiftSpace.of_schwartzMap`,
  `contDiff_zakTransform_of_schwartzMap`, `exists_schwartzMap_toLp_eq_of_contDiff_zakTransformLp`,
  `schwartzMap_toLp_injective`, `eq_zero_of_schwartzMap_toLp_eq_zero`.
- Schwartz HRT conjecture & witnesses (`Gabor`): `hrtConjecture_iff_finset`,
  `SchwartzHRTConjecture`, `schwartzHRTConjecture_def`, `schwartzHRTConjecture_iff`,
  `HRTConjecture.schwartzHRTConjecture`, `linearIndependent_timeFreqShiftLp_single`,
  `linearIndependent_timeFreqShiftFun_single`, `linearIndependent_timeFreqShiftLp_fin_one`,
  `linearIndependent_timeFreqShiftFun_fin_one`,
  `linearIndependent_timeFreqShiftFun_two_of_memWienerShiftSpace`,
  `exists_eq_zero_Icc_zakTransform_exp_neg_abs`, `not_nonresonant_half_third`,
  `not_denseRange_coe_add_nsmul_half_third`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal SchwartzMap unitInterval

namespace Gabor

/-! ### 1. Symmetric Weyl shifts and Zak intertwining -/

private lemma norm_exp_pi_I (r : ℝ) :
    ‖Complex.exp (Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show Real.pi * Complex.I * (r : ℂ) = ((Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_two_pi_I (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Pointwise symmetric Weyl time-frequency shift:
`(W_{a, b} f)(t) = exp (2π i b (t - a / 2)) * f (t - a)`. -/
def symmTimeFreqShiftFun (a b : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * b * ((t - a / 2 : ℝ) : ℂ)) * f (t - a)

/-- Definitional equation for `Gabor.symmTimeFreqShiftFun`. -/
theorem symmTimeFreqShiftFun_def (a b : ℝ) (f : ℝ → ℂ) :
    symmTimeFreqShiftFun a b f = fun t : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * b * ((t - a / 2 : ℝ) : ℂ)) * f (t - a) := by
  rfl

/-- Evaluation formula for `Gabor.symmTimeFreqShiftFun`. -/
@[simp, grind =]
theorem symmTimeFreqShiftFun_apply (a b : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    symmTimeFreqShiftFun a b f t =
      Complex.exp (2 * Real.pi * Complex.I * b * ((t - a / 2 : ℝ) : ℂ)) * f (t - a) := by
  rfl

/-- Symmetric Weyl shifts differ from `timeFreqShiftFun a b` by the phase `exp (-π i a b)`. -/
theorem symmTimeFreqShiftFun_eq_smul_timeFreqShiftFun (a b : ℝ) (f : ℝ → ℂ) :
    symmTimeFreqShiftFun a b f =
      Complex.exp (-(Real.pi * Complex.I * a * b)) • timeFreqShiftFun a b f := by
  funext t
  simp only [symmTimeFreqShiftFun_apply, Pi.smul_apply, smul_eq_mul, timeFreqShiftFun_apply]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Evaluating `symmTimeFreqShiftFun` at `(0, 0)` acts as the identity. -/
@[simp, grind =]
theorem symmTimeFreqShiftFun_zero_zero (f : ℝ → ℂ) : symmTimeFreqShiftFun 0 0 f = f := by
  funext t; simp

/-- Symplectic composition law for pointwise symmetric Weyl shifts:
`W_{a₁, b₁} (W_{a₂, b₂} f) = exp (π i (a₂ b₁ - a₁ b₂)) • W_{a₁ + a₂, b₁ + b₂} f`. -/
theorem symmTimeFreqShiftFun_comp (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ → ℂ) :
    symmTimeFreqShiftFun a₁ b₁ (symmTimeFreqShiftFun a₂ b₂ f) =
      Complex.exp (Real.pi * Complex.I * (a₂ * b₁ - a₁ * b₂)) •
        symmTimeFreqShiftFun (a₁ + a₂) (b₁ + b₂) f := by
  funext t
  simp only [symmTimeFreqShiftFun_apply, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc _ (Complex.exp _), ← Complex.exp_add, ← mul_assoc (Complex.exp _),
    ← Complex.exp_add, show t - a₁ - a₂ = t - (a₁ + a₂) by ring]
  congr 2; push_cast; ring

/-- Unitary symmetric Weyl shift `W_{a, b} : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)`, acting as
`exp (-π i a b) • timeFreqShiftLp a b`. -/
def symmTimeFreqShiftLp (a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := Complex.exp (-(Real.pi * Complex.I * a * b)) • timeFreqShiftLp a b f
  invFun f := Complex.exp (Real.pi * Complex.I * a * b) • (timeFreqShiftLp a b).symm f
  map_add' f g := by simp [smul_add]
  map_smul' c f := by simp [smul_comm c]
  left_inv f := by
    dsimp only
    rw [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_smul]
  right_inv f := by
    dsimp only
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_smul]
  norm_map' f := by
    change ‖Complex.exp (-(Real.pi * Complex.I * (a : ℂ) * (b : ℂ))) •
      timeFreqShiftLp a b f‖ = ‖f‖
    rw [norm_smul, show -(Real.pi * Complex.I * (a : ℂ) * (b : ℂ)) =
        Real.pi * Complex.I * ((-(a * b) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_pi_I, one_mul, LinearIsometryEquiv.norm_map]

/-- Definitional formula for `Gabor.symmTimeFreqShiftLp`. -/
theorem symmTimeFreqShiftLp_def (a b : ℝ) :
    ⇑(symmTimeFreqShiftLp a b) =
      fun f ↦ Complex.exp (-(Real.pi * Complex.I * a * b)) • timeFreqShiftLp a b f := by
  rfl

/-- Evaluation formula for `Gabor.symmTimeFreqShiftLp`. -/
@[simp, grind =]
theorem symmTimeFreqShiftLp_apply (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    symmTimeFreqShiftLp a b f =
      Complex.exp (-(Real.pi * Complex.I * a * b)) • timeFreqShiftLp a b f := by
  rfl

/-- Almost-everywhere evaluation formula for `Gabor.symmTimeFreqShiftLp`. -/
theorem coeFn_symmTimeFreqShiftLp (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(symmTimeFreqShiftLp a b f) : ℝ → ℂ) =ᵐ[volume] symmTimeFreqShiftFun a b f := by
  filter_upwards [Lp.coeFn_smul (Complex.exp (-(Real.pi * Complex.I * a * b)))
    (timeFreqShiftLp a b f), coeFn_timeFreqShiftLp a b f] with t hsmul htfs
  simp only [Pi.smul_apply, smul_eq_mul] at hsmul
  rw [symmTimeFreqShiftLp_apply, hsmul, htfs]
  exact congrFun (symmTimeFreqShiftFun_eq_smul_timeFreqShiftFun a b f).symm t

/-- Almost-everywhere evaluation of `symmTimeFreqShiftLp a b` on `hg.toLp g`. -/
theorem coeFn_symmTimeFreqShiftLp_toLp (a b : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    (⇑(symmTimeFreqShiftLp a b (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] symmTimeFreqShiftFun a b g := by
  filter_upwards [coeFn_symmTimeFreqShiftLp a b (hg.toLp g),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
      hg.coeFn_toLp] with t h1 h2
  simp only [Function.comp_apply, symmTimeFreqShiftFun_apply] at h1 h2 ⊢; rw [h1, h2]

/-- Evaluating `symmTimeFreqShiftLp` at `(0, 0)` acts as the identity. -/
theorem symmTimeFreqShiftLp_zero_zero (f : Lp ℂ 2 (volume : Measure ℝ)) :
    symmTimeFreqShiftLp 0 0 f = f := by
  simp [symmTimeFreqShiftLp_apply]

/-- Symplectic composition law on `L²(ℝ, ℂ)` for `symmTimeFreqShiftLp`:
`W_{a₁, b₁} (W_{a₂, b₂} f) = exp (π i (a₂ b₁ - a₁ b₂)) • W_{a₁ + a₂, b₁ + b₂} f`. -/
theorem symmTimeFreqShiftLp_comp (a₁ b₁ a₂ b₂ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    symmTimeFreqShiftLp a₁ b₁ (symmTimeFreqShiftLp a₂ b₂ f) =
      Complex.exp (Real.pi * Complex.I * (a₂ * b₁ - a₁ * b₂)) •
        symmTimeFreqShiftLp (a₁ + a₂) (b₁ + b₂) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_symmTimeFreqShiftLp a₁ b₁ (symmTimeFreqShiftLp a₂ b₂ f),
    (measurePreserving_sub_right volume a₁).quasiMeasurePreserving.ae_eq_comp
      (coeFn_symmTimeFreqShiftLp a₂ b₂ f),
    Lp.coeFn_smul (Complex.exp (Real.pi * Complex.I * (a₂ * b₁ - a₁ * b₂)))
      (symmTimeFreqShiftLp (a₁ + a₂) (b₁ + b₂) f),
    coeFn_symmTimeFreqShiftLp (a₁ + a₂) (b₁ + b₂) f] with t h12 h2 hsmul hsum
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    symmTimeFreqShiftFun_apply] at h12 h2 hsmul hsum ⊢
  rw [h12, h2, hsmul, hsum]
  exact congrFun (symmTimeFreqShiftFun_comp a₁ b₁ a₂ b₂ f) t

/-- The adjoint/inverse of `symmTimeFreqShiftLp a b` is `symmTimeFreqShiftLp (-a) (-b)`. -/
@[simp, grind =]
theorem symmTimeFreqShiftLp_symm (a b : ℝ) :
    (symmTimeFreqShiftLp a b).symm = symmTimeFreqShiftLp (-a) (-b) :=
  LinearIsometryEquiv.ext fun f ↦ (symmTimeFreqShiftLp a b).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, symmTimeFreqShiftLp_comp,
      show ((-a : ℝ) : ℂ) * (b : ℂ) - (a : ℂ) * ((-b : ℝ) : ℂ) = 0 by push_cast; ring]
    simp)

/-- Zak transform intertwining of symmetric Weyl shifts for `g ∈ W(L∞, ℓ¹)`:
`(Z (W_{x₀, ω₀} g))(x, ω) = exp (2π i ω₀ (x - x₀ / 2)) * (Z g)(x - x₀, ω - ω₀)`. -/
theorem zakTransform_symmTimeFreqShiftFun {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) (x₀ ω₀ x ω : ℝ) :
    zakTransform (symmTimeFreqShiftFun x₀ ω₀ g) x ω =
      Complex.exp (2 * Real.pi * Complex.I * ω₀ * ((x - x₀ / 2 : ℝ) : ℂ)) *
        zakTransform g (x - x₀) (ω - ω₀) := by
  have hsum : HasSum (fun m : ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * ω₀ * ((x - x₀ / 2 : ℝ) : ℂ)) *
        (g (x - x₀ - m) *
          Complex.exp (2 * Real.pi * Complex.I * m * ((ω - ω₀ : ℝ) : ℂ))))
      (Complex.exp (2 * Real.pi * Complex.I * ω₀ * ((x - x₀ / 2 : ℝ) : ℂ)) *
        zakTransform g (x - x₀) (ω - ω₀)) := by
    rw [zakTransform_apply]
    exact (hg.summable_zakTerm (x - x₀) (ω - ω₀)).hasSum.mul_left _
  rw [← hsum.tsum_eq, zakTransform_def]
  refine tsum_congr fun m ↦ ?_
  simp only [symmTimeFreqShiftFun_apply]
  rw [show x - (m : ℝ) - x₀ = x - x₀ - (m : ℝ) by ring]
  calc _ = g (x - x₀ - (m : ℝ)) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω₀ : ℂ) *
              ((x - (m : ℝ) - x₀ / 2 : ℝ) : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (ω : ℂ))) := by ring
    _ = g (x - x₀ - (m : ℝ)) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω₀ : ℂ) * ((x - x₀ / 2 : ℝ) : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((ω - ω₀ : ℝ) : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
    _ = _ := by ring

/-! ### 2. Scalar Zak quasi-periodicity, zero theorem, and discrete Kronecker -/

/-- Predicate that a function `F : ℝ → ℝ → ℂ` obeys scalar Zak quasi-periodicity:
`F (x + 1) ω = exp (2π i ω) * F x ω` and `F x (ω + 1) = F x ω`. -/
def IsScalarZakQuasiPeriodic (F : ℝ → ℝ → ℂ) : Prop :=
  (∀ x ω, F (x + 1) ω = Complex.exp (2 * Real.pi * Complex.I * ω) * F x ω) ∧
    (∀ x ω, F x (ω + 1) = F x ω)

/-- Definitional equation for `Gabor.IsScalarZakQuasiPeriodic`. -/
theorem isScalarZakQuasiPeriodic_def (F : ℝ → ℝ → ℂ) :
    IsScalarZakQuasiPeriodic F =
      ((∀ x ω, F (x + 1) ω = Complex.exp (2 * Real.pi * Complex.I * ω) * F x ω) ∧
        (∀ x ω, F x (ω + 1) = F x ω)) := by
  rfl

/-- Characterization of `Gabor.IsScalarZakQuasiPeriodic`. -/
@[simp, grind =]
theorem isScalarZakQuasiPeriodic_iff {F : ℝ → ℝ → ℂ} :
    IsScalarZakQuasiPeriodic F ↔
      (∀ x ω, F (x + 1) ω = Complex.exp (2 * Real.pi * Complex.I * ω) * F x ω) ∧
        (∀ x ω, F x (ω + 1) = F x ω) := by
  rfl

/-- The pointwise Zak transform of any `g : ℝ → ℂ` satisfies `IsScalarZakQuasiPeriodic`. -/
theorem isScalarZakQuasiPeriodic_zakTransform (g : ℝ → ℂ) :
    IsScalarZakQuasiPeriodic (zakTransform g) :=
  ⟨fun x ω ↦ by simpa using zakTransform_add_int_left g x ω 1,
   fun x ω ↦ by simpa using zakTransform_add_int_right g x ω 1⟩

/-- Integer-shift quasi-periodicity in the time variable for `IsScalarZakQuasiPeriodic`:
`F (x + m) ω = exp (2π i m ω) * F x ω`. -/
theorem IsScalarZakQuasiPeriodic.add_int_left {F : ℝ → ℝ → ℂ}
    (hqp : IsScalarZakQuasiPeriodic F) (m : ℤ) (x ω : ℝ) :
    F (x + m) ω = Complex.exp (2 * Real.pi * Complex.I * m * ω) * F x ω := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    have ihx := ih x
    push_cast at ihx
    rw [Int.cast_add, Int.cast_one, Int.cast_natCast, ← add_assoc, hqp.1 (x + k) ω, ihx,
      ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  | pred k ih =>
    have h1 : F (x + ((-k - 1 : ℤ) : ℝ)) ω =
        Complex.exp (-(2 * Real.pi * Complex.I * ω)) *
          F ((x + ((-k - 1 : ℤ) : ℝ)) + 1) ω := by
      rw [hqp.1, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    have hadd : (x + ((-k - 1 : ℤ) : ℝ)) + 1 = x + ((-k : ℤ) : ℝ) := by push_cast; ring
    rw [h1, hadd, ih x, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Integer-shift periodicity in the frequency variable for `IsScalarZakQuasiPeriodic`:
`F x (ω + n) = F x ω`. -/
theorem IsScalarZakQuasiPeriodic.add_int_right {F : ℝ → ℝ → ℂ}
    (hqp : IsScalarZakQuasiPeriodic F) (n : ℤ) (x ω : ℝ) :
    F x (ω + n) = F x ω := by
  have hp : Function.Periodic (F x) (1 : ℝ) := fun y ↦ hqp.2 x y
  simpa [zsmul_eq_mul] using hp.int_mul n ω

/-- Combined integer-lattice quasi-periodicity for `IsScalarZakQuasiPeriodic`:
`F (x + m) (ω + n) = exp (2π i m ω) * F x ω`. -/
theorem IsScalarZakQuasiPeriodic.add_int {F : ℝ → ℝ → ℂ}
    (hqp : IsScalarZakQuasiPeriodic F) (m n : ℤ) (x ω : ℝ) :
    F (x + m) (ω + n) = Complex.exp (2 * Real.pi * Complex.I * m * ω) * F x ω := by
  rw [hqp.add_int_left, hqp.add_int_right]; congr 1
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((ω + (n : ℝ) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (ω : ℂ) +
        ((m * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Scalar Zak Zero Theorem**: every jointly continuous scalar Zak quasi-periodic function
`F : ℝ → ℝ → ℂ` vanishes at some point `(x, ω) ∈ [0, 1] × [0, 1]`. -/
theorem exists_eq_zero_Icc_of_isScalarZakQuasiPeriodic {F : ℝ → ℝ → ℂ}
    (hcont : Continuous (Function.uncurry F)) (hqp : IsScalarZakQuasiPeriodic F) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ ω ∈ Set.Icc (0 : ℝ) 1, F x ω = 0 := by
  by_contra hno
  push Not at hno
  have hne : ∀ p : I × I, F p.1 p.2 ≠ 0 := fun p ↦ hno p.1 p.1.2 p.2 p.2.2
  have hnorm_ne : ∀ p : I × I, (‖F p.1 p.2‖ : ℂ) ≠ 0 := fun p ↦
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne p))
  let u : C(I × I, Circle) :=
    { toFun := fun p ↦
        ⟨F p.1 p.2 / ‖F p.1 p.2‖, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr (hne p))])⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.div
        (hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))
        (Complex.continuous_ofReal.comp ((hcont.comp ((continuous_subtype_val.comp
          continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).norm))
        fun p ↦ hnorm_ne p) _ }
  let scale : I × (I × I) → I × I := fun tp ↦
    (⟨(1 - (tp.1 : ℝ)) * (tp.2.1 : ℝ), mul_nonneg (sub_nonneg.mpr tp.1.2.2) tp.2.1.2.1,
        (mul_le_mul_of_nonneg_right (sub_le_self 1 tp.1.2.1) tp.2.1.2.1).trans
          (by simpa using tp.2.1.2.2)⟩,
     ⟨(1 - (tp.1 : ℝ)) * (tp.2.2 : ℝ), mul_nonneg (sub_nonneg.mpr tp.1.2.2) tp.2.2.2.1,
        (mul_le_mul_of_nonneg_right (sub_le_self 1 tp.1.2.1) tp.2.2.2.1).trans
          (by simpa using tp.2.2.2.2)⟩)
  have hscale_cont : Continuous scale := by
    refine Continuous.prodMk ?_ ?_ <;> refine Continuous.subtype_mk ?_ _
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  let H : u.Homotopy (ContinuousMap.const (I × I) (u (0, 0))) :=
    { toFun := fun tp ↦ u (scale tp)
      continuous_toFun := u.continuous.comp hscale_cont
      map_zero_left := fun p ↦ congrArg u (Prod.ext (Subtype.ext (by simp [scale]))
        (Subtype.ext (by simp [scale])))
      map_one_left := fun p ↦ congrArg u (Prod.ext (Subtype.ext (by simp [scale]))
        (Subtype.ext (by simp [scale]))) }
  obtain ⟨θ, hθ⟩ := ContinuousMap.hasPhaseLift_iff.mp
    (ContinuousMap.hasPhaseLift_iff_nullhomotopic.mpr ⟨u (0, 0), ⟨H⟩⟩)
  let uBot : C(I, Circle) := ⟨fun x ↦ u (x, 0), u.continuous.comp (by fun_prop)⟩
  have hTopBot : (⟨fun x ↦ u (x, 1), u.continuous.comp (by fun_prop)⟩ : C(I, Circle)) = uBot :=
    ContinuousMap.ext fun x ↦ Subtype.ext (by
      change F (x : ℝ) (1 : ℝ) / ‖F (x : ℝ) (1 : ℝ)‖ = F (x : ℝ) (0 : ℝ) / ‖F (x : ℝ) (0 : ℝ)‖
      rw [show (1 : ℝ) = 0 + 1 by ring, hqp.2 (x : ℝ) 0])
  obtain ⟨k, hk⟩ := ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq
    (f := uBot) (θ₁ := ⟨fun x ↦ θ (x, 1), θ.continuous.comp (by fun_prop)⟩)
    (θ₂ := ⟨fun x ↦ θ (x, 0), θ.continuous.comp (by fun_prop)⟩)
    (by rw [← hTopBot]; exact ContinuousMap.ext fun x ↦ hθ (x, 1))
    (ContinuousMap.ext fun x ↦ hθ (x, 0))
  let uRight : C(I, Circle) := ⟨fun ω ↦ u (1, ω), u.continuous.comp (by fun_prop)⟩
  have hRight_eq : ∀ ω : I, uRight ω = Circle.exp (2 * Real.pi * ω) * u (0, ω) := fun ω ↦ by
    apply Subtype.ext
    change F (1 : ℝ) (ω : ℝ) / ‖F (1 : ℝ) (ω : ℝ)‖ =
      (Circle.exp (2 * Real.pi * (ω : ℝ)) : ℂ) * (F (0 : ℝ) (ω : ℝ) / ‖F (0 : ℝ) (ω : ℝ)‖)
    have hF1 : F 1 (ω : ℝ) = Complex.exp (2 * Real.pi * Complex.I * (ω : ℝ)) * F 0 (ω : ℝ) := by
      simpa using hqp.1 0 (ω : ℝ)
    have hnorm1 : ‖F 1 (ω : ℝ)‖ = ‖F 0 (ω : ℝ)‖ := by
      rw [hF1, norm_mul, norm_exp_two_pi_I (ω : ℝ), one_mul]
    rw [hnorm1, hF1, Circle.coe_exp,
      show Complex.exp (((2 * Real.pi * (ω : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * (ω : ℝ)) by congr 1; push_cast; ring,
      mul_div_assoc']
  obtain ⟨m, hm⟩ := ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq
    (f := uRight) (θ₁ := ⟨fun ω ↦ θ (1, ω), θ.continuous.comp (by fun_prop)⟩)
    (θ₂ := ⟨fun ω ↦ 2 * Real.pi * (ω : ℝ) + θ (0, ω),
      (continuous_const.mul continuous_subtype_val).add (θ.continuous.comp (by fun_prop))⟩)
    (ContinuousMap.ext fun ω ↦ hθ (1, ω))
    (ContinuousMap.ext fun ω ↦ by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Circle.exp_add, hθ (0, ω)]
      exact (hRight_eq ω).symm)
  have hvert : θ (1, 1) - θ (0, 1) = θ (1, 0) - θ (0, 0) := by
    have hk0 := hk 0; have hk1 := hk 1
    dsimp only [ContinuousMap.coe_mk] at hk0 hk1; linarith
  have hm0 := hm 0; have hm1 := hm 1
  dsimp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one] at hm0 hm1
  linarith [Real.two_pi_pos]

end Gabor

namespace UnitAddTorus

open TauCeti.UnitAddTorus

private lemma mFourier_nsmul {d : Type*} [Fintype d] (k : d → ℤ) (w : UnitAddTorus d) (n : ℕ) :
    mFourier k (n • w) = mFourier k w ^ n := by
  induction n with
  | zero => simp [mFourier, ContinuousMap.coe_mk]
  | succ n ih => rw [succ_nsmul, mFourier_apply_add, ih, pow_succ]

/-- **Discrete Kronecker theorem on `UnitAddTorus d`**: an integer-time orbit
`n ↦ z₀ + n • τ` (`n : ℕ`) is dense in the unit torus `(ℝ / ℤ)^d` if and only if
no nonzero `k : d → ℤ` satisfies `∑ i, k i * τ i ∈ ℤ`. -/
theorem denseRange_coe_add_nsmul_iff {d : Type*} [Fintype d] (z₀ : UnitAddTorus d) (τ : d → ℝ) :
    DenseRange (fun n : ℕ ↦ z₀ + n • (fun i ↦ (τ i : UnitAddCircle))) ↔
      ∀ k : d → ℤ, (∑ i, (k i : ℝ) * τ i) ∈ Set.range ((↑) : ℤ → ℝ) → k = 0 := by
  classical
  let w : UnitAddTorus d := fun i ↦ (τ i : UnitAddCircle)
  let γ : ℕ → UnitAddTorus d := fun n ↦ z₀ + n • w
  have hγ_mode (k : d → ℤ) (n : ℕ) : mFourier k (γ n) = mFourier k z₀ * (mFourier k w) ^ n := by
    dsimp only [γ]; rw [mFourier_apply_add, mFourier_nsmul]
  have hmode_val (k : d → ℤ) :
      mFourier k w = Complex.exp (2 * Real.pi * Complex.I * (∑ i, (k i : ℝ) * τ i : ℝ)) := by
    simpa [w] using mFourier_coe_apply k τ
  constructor
  · intro hd k ⟨m, hm⟩
    by_contra hk0
    have hlam1 : mFourier k w = 1 := by
      rw [hmode_val, ← hm, Complex.ofReal_intCast]
      simpa only [mul_comm (2 * (Real.pi : ℂ) * Complex.I)] using
        Complex.exp_int_mul_two_pi_mul_I m
    have hconst : (mFourier k : UnitAddTorus d → ℂ) = fun _ ↦ mFourier k z₀ :=
      hd.equalizer (mFourier k).continuous continuous_const (funext fun n ↦ by
        change mFourier k (γ n) = mFourier k z₀; rw [hγ_mode, hlam1, one_pow, mul_one])
    have hint := integral_mFourier k
    rw [hconst, integral_const, probReal_univ, one_smul] at hint
    simp only [hk0, ↓reduceIte] at hint
    have hnorm := norm_mFourier_apply k z₀
    rw [hint, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · intro hτ
    have hlam_ne (k : d → ℤ) (hk : k ≠ 0) : mFourier k w ≠ 1 := by
      intro h1; rw [hmode_val] at h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hre : (∑ i, (k i : ℝ) * τ i) = m := by
        exact_mod_cast mul_left_cancel₀ hI (by linear_combination hm :
          2 * (Real.pi : ℂ) * Complex.I * ((∑ i, (k i : ℝ) * τ i : ℝ) : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))
      exact hk (hτ k ⟨m, hre.symm⟩)
    have hgi (h : C(UnitAddTorus d, ℂ)) : MeasureTheory.Integrable h :=
      h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hspan : ∀ g : C(UnitAddTorus d, ℂ),
        g ∈ Submodule.span ℂ (Set.range (mFourier (d := d))) →
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, g (γ n))
          atTop (𝓝 (∫ x, g x)) := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨k, rfl⟩ := hg
        rw [integral_mFourier]
        split_ifs with hk
        · subst hk
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [mFourier_zero, ContinuousMap.one_apply, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, mul_one, Complex.real_smul, Complex.ofReal_inv,
            Complex.ofReal_natCast]
          exact (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hN0)).symm
        · have hlam := hlam_ne k hk
          refine squeeze_zero_norm' ?_ (by
            simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
              (‖mFourier k z₀‖ * (2 / ‖mFourier k w - 1‖)))
          filter_upwards [eventually_ge_atTop 1] with N hN
          simp_rw [hγ_mode, ← Finset.mul_sum]
          rw [geom_sum_eq hlam, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
            norm_mul, norm_mFourier_apply, one_mul, norm_div]
          gcongr
          calc ‖mFourier k w ^ N - 1‖ ≤ ‖mFourier k w ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_pow, norm_mFourier_apply, one_pow, norm_one]; norm_num
      | zero => simp
      | add f g _ _ hf hg =>
        simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, smul_add,
          MeasureTheory.integral_add (hgi f) (hgi g)]
        exact hf.add hg
      | smul c f _ hf =>
        simp only [ContinuousMap.smul_apply, ← Finset.smul_sum, smul_comm _ c,
          MeasureTheory.integral_smul]
        exact hf.const_smul c
    have hall : ∀ f : C(UnitAddTorus d, ℂ),
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, f (γ n))
          atTop (𝓝 (∫ x, f x)) := by
      intro f
      have havg (g : C(UnitAddTorus d, ℂ)) {N : ℕ} (hN : 1 ≤ N) :
          ‖(N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, g (γ n)‖ ≤ ‖g‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
        have hsum : ‖∑ n ∈ Finset.range N, g (γ n)‖ ≤ (N : ℝ) * ‖g‖ :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ g.norm_coe_le_norm _).trans_eq
            (by simp))
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)).trans_eq
          (inv_mul_cancel_left₀ hNpos.ne' _)
      have hmean (g : C(UnitAddTorus d, ℂ)) : ‖∫ x, g x‖ ≤ ‖g‖ := by
        simpa [MeasureTheory.probReal_univ] using
          MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume)
            (Eventually.of_forall g.norm_coe_le_norm)
      have hf_cl : f ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := d))) :
          Set C(UnitAddTorus d, ℂ)) := by
        rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]; trivial
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf_cl (ε / 3) (by positivity)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hspan g hg) (ε / 3) (by positivity)
      refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
      have h1 := havg (f - g) (le_of_max_le_right hN)
      have h2 := hmean (f - g)
      have h3 := hN₀ N (le_of_max_le_left hN)
      rw [dist_eq_norm] at hfg h3 ⊢
      have e1 : ((N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, (f - g) (γ n)) =
          ((N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, f (γ n)) -
            (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, g (γ n) := by
        simp [Finset.sum_sub_distrib, smul_sub]
      have e2 : ∫ x, (f - g) x = (∫ x, f x) - ∫ x, g x :=
        MeasureTheory.integral_sub (hgi f) (hgi g)
      calc ‖((N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, f (γ n)) - ∫ x, f x‖
          = ‖((N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, (f - g) (γ n)) +
              (((N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, g (γ n)) - ∫ x, g x) -
              ∫ x, (f - g) x‖ := by rw [e1, e2]; congr 1; abel
        _ ≤ ‖(N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, (f - g) (γ n)‖ +
              ‖((N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, g (γ n)) - ∫ x, g x‖ +
              ‖∫ x, (f - g) x‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
        _ < ε := by linarith
    by_contra hd
    rw [DenseRange, dense_iff_closure_eq, ← ne_eq, Set.ne_univ_iff_exists_notMem] at hd
    obtain ⟨x₀, hx₀⟩ := hd
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x₀ hx₀
    let b : C(UnitAddTorus d, ℝ) := ⟨fun x ↦ max 0 (r - dist x x₀), by fun_prop⟩
    let f : C(UnitAddTorus d, ℂ) := ⟨fun x ↦ (b x : ℂ), by fun_prop⟩
    have hzero (n : ℕ) : f (γ n) = 0 := by
      have hn : γ n ∉ Metric.ball x₀ r := fun h ↦ hball h (subset_closure (Set.mem_range_self n))
      rw [Metric.mem_ball, not_lt] at hn; simp [f, b, hn]
    have hlim := hall f
    simp only [hzero, Finset.sum_const_zero, smul_zero] at hlim
    have hpos : 0 < ∫ x, b x :=
      b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (.of_compactSpace _) (fun x ↦ le_max_left _ _) (x := x₀) (by simpa [b] using hr)
    have h0 : ∫ x, f x = ((∫ x, b x : ℝ) : ℂ) := integral_ofReal
    rw [← tendsto_nhds_unique tendsto_const_nhds hlim] at h0
    exact hpos.ne' (by exact_mod_cast h0.symm)

end UnitAddTorus

namespace Gabor

/-- **Zak-domain shift-vanishing theorem**: if `F : ℝ → ℝ → ℂ` is continuous, scalar Zak
quasi-periodic, and satisfies `b (x, ω) * F (x - τ.1) (ω - τ.2) = c * F x ω` with `c ≠ 0` and
`(1, τ.1, τ.2)` `ℤ`-linearly independent modulo `ℤ`, then `F` vanishes identically. -/
theorem eq_zero_of_isScalarZakQuasiPeriodic_of_shift_eq {F : ℝ → ℝ → ℂ}
    (hcont : Continuous (Function.uncurry F)) (hqp : IsScalarZakQuasiPeriodic F)
    {τ : ℝ × ℝ}
    (hτ : ∀ m n : ℤ, (m : ℝ) * τ.1 + (n : ℝ) * τ.2 ∈ Set.range ((↑) : ℤ → ℝ) → m = 0 ∧ n = 0)
    {b : ℝ × ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (heq : ∀ x ω, b (x, ω) * F (x - τ.1) (ω - τ.2) = c * F x ω) :
    ∀ x ω, F x ω = 0 := by
  obtain ⟨x₀, _, ω₀, _, hF0⟩ := exists_eq_zero_Icc_of_isScalarZakQuasiPeriodic hcont hqp
  let N : (Fin 2 → ℝ) → ℝ := fun v ↦ ‖F (v 0) (v 1)‖
  have hN_cont : Continuous N := by
    change Continuous fun v : Fin 2 → ℝ ↦ ‖Function.uncurry F (v 0, v 1)‖
    exact Continuous.norm (hcont.comp ((continuous_apply (0 : Fin 2)).prodMk
      (continuous_apply (1 : Fin 2))))
  have hN_per : ∀ m : Fin 2 → ℤ, Function.Periodic N fun i ↦ (m i : ℝ) := fun m v ↦ by
    dsimp only [N, Pi.add_apply]
    rw [hqp.add_int (m 0) (m 1) (v 0) (v 1), norm_mul,
      show 2 * Real.pi * Complex.I * ((m 0 : ℤ) : ℂ) * (v 1 : ℂ) =
        2 * Real.pi * Complex.I * (((m 0 : ℝ) * v 1 : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I, one_mul]
  obtain ⟨g, hg_cont, hg_coe⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hN_cont hN_per
  let v₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then x₀ else ω₀
  let z₀ : UnitAddTorus (Fin 2) := fun i ↦ (v₀ i : UnitAddCircle)
  let τv : Fin 2 → ℝ := fun i ↦ if i = 0 then τ.1 else τ.2
  have hdense : DenseRange (fun n : ℕ ↦ z₀ + n • (fun i ↦ (τv i : UnitAddCircle))) := by
    rw [UnitAddTorus.denseRange_coe_add_nsmul_iff]
    intro k hk
    rw [Fin.sum_univ_two] at hk
    simp only [τv, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff] at hk
    obtain ⟨hk0, hk1⟩ := hτ (k 0) (k 1) hk
    ext i; fin_cases i <;> simp [hk0, hk1]
  have hForbit : ∀ n : ℕ, F (x₀ + n * τ.1) (ω₀ + n * τ.2) = 0 := fun n ↦ by
    induction n with
    | zero => simpa using hF0
    | succ n ih =>
      have hstep := heq (x₀ + (n + 1 : ℕ) * τ.1) (ω₀ + (n + 1 : ℕ) * τ.2)
      rw [show x₀ + ((n + 1 : ℕ) : ℝ) * τ.1 - τ.1 = x₀ + (n : ℝ) * τ.1 by push_cast; ring,
        show ω₀ + ((n + 1 : ℕ) : ℝ) * τ.2 - τ.2 = ω₀ + (n : ℝ) * τ.2 by push_cast; ring,
        ih, mul_zero] at hstep
      exact (mul_eq_zero.mp hstep.symm).resolve_left hc
  have hg_zero : g = 0 := hdense.equalizer hg_cont continuous_const (funext fun n ↦ by
    have hpt : z₀ + n • (fun i ↦ (τv i : UnitAddCircle)) =
        fun i ↦ ((v₀ i + (n : ℝ) * τv i : ℝ) : UnitAddCircle) := by
      ext i; simp [z₀]
    have h1ne : (1 : Fin 2) ≠ 0 := by decide
    rw [Function.comp_apply, hpt, hg_coe]
    simp only [N, v₀, τv, ↓reduceIte, h1ne, hForbit, norm_zero, Function.comp_apply, Pi.zero_apply])
  intro x ω
  have hnorm0 : ‖F x ω‖ = 0 := by
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then x else ω
    have hv := hg_coe v
    rw [hg_zero, Pi.zero_apply] at hv
    simpa [N, v] using hv.symm
  exact norm_eq_zero.mp hnorm0

/-! ### 3. Schwartz–Zak regularity equivalence -/

/-- Every Schwartz function `g : 𝓢(ℝ, ℂ)` belongs to the Wiener shift space `W(L∞, ℓ¹)`. -/
theorem MemWienerShiftSpace.of_schwartzMap (g : SchwartzMap ℝ ℂ) : MemWienerShiftSpace g := by
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 2 0 g
  refine memWienerShiftSpace_of_inv_one_add_sq g.continuous.aestronglyMeasurable
    (add_nonneg (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) g)
      (apply_nonneg (SchwartzMap.seminorm ℝ 2 0) g)) fun x ↦ ?_
  rw [le_div_iff₀ (by positivity)]
  have h0 : ‖g x‖ ≤ SchwartzMap.seminorm ℝ 0 0 g := g.norm_le_seminorm ℝ x
  have h2 : ‖x‖ ^ 2 * ‖g x‖ ≤ SchwartzMap.seminorm ℝ 2 0 g := g.norm_pow_mul_le_seminorm ℝ 2 x
  calc ‖g x‖ * (1 + x ^ 2) = ‖g x‖ + ‖x‖ ^ 2 * ‖g x‖ := by
        rw [Real.norm_eq_abs, sq_abs]; ring
    _ ≤ C := add_le_add h0 h2

private lemma summable_inv_one_add_abs_sq :
    Summable (fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹) := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [Real.norm_of_nonneg (by positivity), one_div, inv_le_inv₀ (by positivity) (by positivity)]
  nlinarith [abs_nonneg (m : ℝ), sq_abs (m : ℝ)]

private lemma norm_iteratedFDeriv_bump_smul_schwartz_le {x₀ : ℝ} (b : ContDiffBump x₀)
    (hb : b.rOut = 1) (g : SchwartzMap ℝ ℂ) (K j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (x : ℝ),
      ‖iteratedFDeriv ℝ j (fun y : ℝ ↦ (b y : ℝ) • g (y - m)) x‖ ≤
        C / (1 + |(m : ℝ)|) ^ K := by
  choose B hB using fun l : ℕ ↦
    ((b.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv
      (mod_cast le_top)).bounded_above_of_compact_support (b.hasCompactSupport.iteratedFDeriv l)
  let Bmax : ℝ := ∑ l ∈ Finset.range (j + 1), max (B l) 0
  have hBl : ∀ l ≤ j, ∀ x : ℝ, ‖iteratedFDeriv ℝ l b x‖ ≤ Bmax := fun l hl x ↦
    (hB l x).trans ((le_max_left _ 0).trans (Finset.single_le_sum
      (fun i _ ↦ le_max_right (B i) 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))))
  let S : ℝ := (Finset.Iic (K, j)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) g
  let P : ℝ := 2 + |x₀|
  have hB0 : 0 ≤ Bmax := Finset.sum_nonneg fun l _ ↦ le_max_right _ _
  have hS0 : 0 ≤ S := apply_nonneg _ _
  refine ⟨2 ^ j * Bmax * (2 ^ K * S * P ^ K), by positivity, fun m x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall x₀ 1
  · have hx_abs : |x| ≤ |x₀| + 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] at hx
      have htri : |x| ≤ |x - x₀| + |x₀| := by
        simpa [sub_add_cancel] using abs_add_le (x - x₀) x₀
      linarith
    have hm_peetre : 1 + |(m : ℝ)| ≤ P * (1 + |x - (m : ℝ)|) := by
      have htri : |(m : ℝ)| ≤ |x| + |x - (m : ℝ)| := by
        simpa [sub_sub_cancel] using abs_sub x (x - (m : ℝ))
      dsimp only [P]; nlinarith [abs_nonneg x, abs_nonneg (x - (m : ℝ)), abs_nonneg x₀]
    have hsmul := norm_iteratedFDeriv_smul_le (b.contDiff (n := (⊤ : ℕ∞)))
      ((g.smooth ⊤).comp (contDiff_id.sub (contDiff_const (c := (m : ℝ)))))
      x (n := j) (mod_cast le_top)
    have hterm : ∀ l ∈ Finset.range (j + 1),
        (j.choose l : ℝ) * ‖iteratedFDeriv ℝ l b x‖ *
          ‖iteratedFDeriv ℝ (j - l) (fun y : ℝ ↦ g (y - m)) x‖ ≤
            (j.choose l : ℝ) * (Bmax * (2 ^ K * S * P ^ K / (1 + |(m : ℝ)|) ^ K)) := by
      intro l hl
      have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have h1 : ‖iteratedFDeriv ℝ l b x‖ ≤ Bmax := hBl l hlj x
      have hcomp : iteratedFDeriv ℝ (j - l) (fun y : ℝ ↦ g (y - m)) x =
          iteratedFDeriv ℝ (j - l) g (x - m) := by
        simpa only [sub_eq_add_neg] using
          iteratedFDeriv_comp_add_right (f := ⇑g) (j - l) (-(m : ℝ)) x
      have h2_raw := g.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (K, j)) (k := K)
        (n := j - l) le_rfl (Nat.sub_le j l) (x - m)
      rw [Real.norm_eq_abs] at h2_raw
      have h2' : ‖iteratedFDeriv ℝ (j - l) (fun y : ℝ ↦ g (y - m)) x‖ ≤
          2 ^ K * S * P ^ K / (1 + |(m : ℝ)|) ^ K := by
        rw [hcomp, le_div_iff₀ (by positivity)]
        calc ‖iteratedFDeriv ℝ (j - l) g (x - m)‖ * (1 + |(m : ℝ)|) ^ K
            ≤ ‖iteratedFDeriv ℝ (j - l) g (x - m)‖ * (P * (1 + |x - (m : ℝ)|)) ^ K := by gcongr
          _ = P ^ K *
                ((1 + |x - (m : ℝ)|) ^ K * ‖iteratedFDeriv ℝ (j - l) g (x - m)‖) := by
              rw [mul_pow]; ring
          _ ≤ P ^ K * (2 ^ K * S) := by gcongr
          _ = 2 ^ K * S * P ^ K := by ring
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2' (norm_nonneg _) hB0) (Nat.cast_nonneg _)
    refine hsmul.trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    ring
  · have hzero : ∀ᶠ y in 𝓝 x, (b y : ℝ) • g (y - m) = 0 := by
      refine Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx)
        fun y hy ↦ ?_
      rw [b.zero_of_le_dist (by
          rw [hb]; exact le_of_not_ge (by simpa [Metric.mem_closedBall] using hy)),
        zero_smul]
    have hev : iteratedFDeriv ℝ j (fun y : ℝ ↦ (b y : ℝ) • g (y - m)) x = 0 := by
      simpa using (Filter.EventuallyEq.iteratedFDeriv ℝ hzero j).eq_of_nhds
    rw [hev, norm_zero]; positivity

private lemma norm_iteratedFDeriv_exp_snd_le (m : ℤ) (l : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ l (fun q : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * q.2)) p‖ ≤
      (2 * Real.pi * |(m : ℝ)|) ^ l := by
  let L : ℝ × ℝ →L[ℝ] Fin 1 → ℝ := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ
  have hcomp : (fun q : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * q.2)) =
      (fun y : Fin 1 → ℝ ↦
        UnitAddTorus.mFourier (fun _ : Fin 1 ↦ m) fun i ↦ (y i : UnitAddCircle)) ∘ L := by
    funext q
    rw [Function.comp_apply, TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one]
    simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_snd']
    congr 1; ring
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg q)]; intro _; exact norm_snd_le q
  have hm_cd : ContDiff ℝ ((l : ℕ∞) : WithTop ℕ∞)
      (fun y : Fin 1 → ℝ ↦
        UnitAddTorus.mFourier (fun _ : Fin 1 ↦ m) fun i ↦ (y i : UnitAddCircle)) :=
    (TauCeti.UnitAddTorus.contDiff_mFourier_coe (fun _ : Fin 1 ↦ m)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  rw [hcomp, L.iteratedFDeriv_comp_right hm_cd p le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hbound :=
    TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le (fun _ : Fin 1 ↦ m) l (L p)
  simp only [Fin.sum_univ_one] at hbound
  have hprod : (∏ _i : Fin l, ‖L‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg L) hL
  exact (mul_le_mul hbound hprod (by positivity) (by positivity)).trans_eq (mul_one _)

/-- The pointwise Zak transform of a Schwartz function `g : 𝓢(ℝ, ℂ)` is jointly `C^∞` on
`ℝ × ℝ`. -/
theorem contDiff_zakTransform_of_schwartzMap (g : SchwartzMap ℝ ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ zakTransform g p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  let b : ContDiffBump p₀.1 := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let F : ℤ → ℝ × ℝ → ℂ := fun m p ↦
    ((b p.1 : ℝ) • g (p.1 - m)) * Complex.exp (2 * Real.pi * Complex.I * m * p.2)
  have h1 : ∀ m : ℤ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × ℝ ↦ (b q.1 : ℝ) • g (q.1 - m)) := fun m ↦
    ((b.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst).smul
      ((g.smooth ⊤).comp (contDiff_fst.sub contDiff_const))
  have h2 : ∀ m : ℤ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * q.2)) := fun m ↦
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  have hF_smooth : ∀ m : ℤ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F m) := fun m ↦ (h1 m).mul (h2 m)
  have hsum_loc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ ∑' m : ℤ, F m p) := by
    rw [contDiff_iff_forall_nat_le]
    intro N _
    choose C_j hC_j0 hC_j using fun j : ℕ ↦
      norm_iteratedFDeriv_bump_smul_schwartz_le b rfl g (N + 2) j
    let Cmax : ℝ := ∑ j ∈ Finset.range (N + 1), C_j j
    have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun j _ ↦ hC_j0 j
    let R : ℝ := max 1 (2 * Real.pi)
    let M : ℝ := 2 ^ N * Cmax * R ^ N
    refine contDiff_tsum (v := fun (_ : ℕ) (m : ℤ) ↦ M / (1 + |(m : ℝ)|) ^ 2)
      (fun m ↦ (hF_smooth m).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun k _ ↦ by simpa only [div_eq_mul_inv] using summable_inv_one_add_abs_sq.mul_left M)
      (fun k m p hk ↦ ?_)
    have hkN : k ≤ N := by exact_mod_cast hk
    have hmul := norm_iteratedFDeriv_mul_le (h1 m) (h2 m) p (n := k) (mod_cast le_top)
    refine hmul.trans ?_
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦ (b q.1 : ℝ) • g (q.1 - m)) p‖ *
          ‖iteratedFDeriv ℝ (k - j) (fun q : ℝ × ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * m * q.2)) p‖ ≤
          (k.choose j : ℝ) * (Cmax * R ^ N / (1 + |(m : ℝ)|) ^ 2) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcomp1 : ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦ (b q.1 : ℝ) • g (q.1 - m)) p‖ ≤
          Cmax / (1 + |(m : ℝ)|) ^ (N + 2) := by
        have hg1 : ContDiff ℝ ((j : ℕ∞) : WithTop ℕ∞)
            (fun y : ℝ ↦ (b y : ℝ) • g (y - m)) :=
          ((b.contDiff (n := (⊤ : ℕ∞))).smul
            ((g.smooth ⊤).comp (contDiff_id.sub (contDiff_const (c := (m : ℝ)))))).of_le
            (WithTop.coe_le_coe.mpr le_top)
        rw [show (fun q : ℝ × ℝ ↦ (b q.1 : ℝ) • g (q.1 - m)) =
            (fun y : ℝ ↦ (b y : ℝ) • g (y - m)) ∘ ContinuousLinearMap.fst ℝ ℝ ℝ from rfl,
          (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right hg1 p le_rfl]
        have hpow1 : (∏ _i : Fin j, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖) ≤ 1 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            fun q ↦ by simpa using norm_fst_le q)
        have hf1 :=
          ((iteratedFDeriv ℝ j (fun y : ℝ ↦ (b y : ℝ) • g (y - m))
            p.1).norm_compContinuousLinearMap_le _).trans
            (mul_le_of_le_one_right (norm_nonneg _) hpow1)
        refine hf1.trans ((hC_j j m p.1).trans ?_)
        gcongr
        exact Finset.single_le_sum (fun i _ ↦ hC_j0 i)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hjk.trans hkN)))
      have hcomp2 : ‖iteratedFDeriv ℝ (k - j) (fun q : ℝ × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * m * q.2)) p‖ ≤
          R ^ N * (1 + |(m : ℝ)|) ^ N := by
        refine (norm_iteratedFDeriv_exp_snd_le m (k - j) p).trans ?_
        have hbase : 2 * Real.pi * |(m : ℝ)| ≤ R * (1 + |(m : ℝ)|) := by
          have h1' : 2 * Real.pi ≤ R := le_max_right 1 (2 * Real.pi)
          have h2' : |(m : ℝ)| ≤ 1 + |(m : ℝ)| := le_add_of_nonneg_left zero_le_one
          nlinarith [Real.pi_pos, abs_nonneg (m : ℝ)]
        calc (2 * Real.pi * |(m : ℝ)|) ^ (k - j)
            ≤ (R * (1 + |(m : ℝ)|)) ^ (k - j) := pow_le_pow_left₀ (by positivity) hbase _
          _ = R ^ (k - j) * (1 + |(m : ℝ)|) ^ (k - j) := mul_pow _ _ _
          _ ≤ R ^ N * (1 + |(m : ℝ)|) ^ N := by
            gcongr; exacts [le_max_left 1 (2 * Real.pi), by omega,
              le_add_of_nonneg_right (abs_nonneg _), by omega]
      have hprod : ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦ (b q.1 : ℝ) • g (q.1 - m)) p‖ *
          ‖iteratedFDeriv ℝ (k - j) (fun q : ℝ × ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * m * q.2)) p‖ ≤
          Cmax * R ^ N / (1 + |(m : ℝ)|) ^ 2 := by
        calc _ ≤ (Cmax / (1 + |(m : ℝ)|) ^ (N + 2)) * (R ^ N * (1 + |(m : ℝ)|) ^ N) :=
              mul_le_mul hcomp1 hcomp2 (norm_nonneg _) (by positivity)
          _ = Cmax * R ^ N / (1 + |(m : ℝ)|) ^ 2 := by
              have hpos : (1 + |(m : ℝ)|) ≠ 0 := by positivity
              rw [pow_add]; field_simp [hpos]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    dsimp only [M]
    calc (2 : ℝ) ^ k * (Cmax * R ^ N / (1 + |(m : ℝ)|) ^ 2)
        ≤ (2 : ℝ) ^ N * (Cmax * R ^ N / (1 + |(m : ℝ)|) ^ 2) := by gcongr; norm_num
      _ = 2 ^ N * Cmax * R ^ N / (1 + |(m : ℝ)|) ^ 2 := by ring
  refine (hsum_loc.contDiffAt (x := p₀)).congr_of_eventuallyEq ?_
  have hmem : (Metric.ball p₀.1 (1 / 2) ×ˢ Set.univ) ∈ 𝓝 p₀ :=
    (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self (by norm_num), trivial⟩
  filter_upwards [hmem] with p hp
  have hb1 : b p.1 = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hp.1)
  rw [zakTransform_def]; exact tsum_congr fun m ↦ by simp only [F, hb1, one_smul]

private def iteratedPartialX : ℕ → (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)
  | 0, H => H
  | n + 1, H => fun p ↦ fderiv ℝ (iteratedPartialX n H) p (1, 0)

private lemma contDiff_iteratedPartialX {H : ℝ × ℝ → ℂ}
    (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H) :
    ∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedPartialX n H)
  | 0 => hH
  | n + 1 =>
    ((contDiff_infty_iff_fderiv.mp (contDiff_iteratedPartialX hH n)).2.clm_apply contDiff_const)

private lemma iteratedPartialX_succ_eq_deriv {H : ℝ × ℝ → ℂ}
    (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H) (n : ℕ) (x ξ : ℝ) :
    iteratedPartialX (n + 1) H (x, ξ) = deriv (fun y : ℝ ↦ iteratedPartialX n H (y, ξ)) x := by
  have hdiff := (contDiff_iteratedPartialX hH n).differentiable (by simp) (x, ξ)
  have hf : HasFDerivAt (fun y : ℝ ↦ iteratedPartialX n H (y, ξ))
      ((fderiv ℝ (iteratedPartialX n H) (x, ξ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) x :=
    hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const ξ x))
  simpa [iteratedPartialX] using hf.hasDerivAt.deriv.symm

private lemma isScalarZakQuasiPeriodic_iteratedPartialX {H : ℝ × ℝ → ℂ}
    (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (hqp : IsScalarZakQuasiPeriodic (fun x ξ ↦ H (x, ξ))) :
    ∀ n : ℕ, IsScalarZakQuasiPeriodic (fun x ξ ↦ iteratedPartialX n H (x, ξ))
  | 0 => hqp
  | n + 1 => by
    have ih := isScalarZakQuasiPeriodic_iteratedPartialX hH hqp n
    refine ⟨fun x ξ ↦ ?_, fun x ξ ↦ ?_⟩
    · dsimp only
      rw [iteratedPartialX_succ_eq_deriv hH n (x + 1) ξ,
        iteratedPartialX_succ_eq_deriv hH n x ξ,
        ← deriv_comp_add_const (fun y : ℝ ↦ iteratedPartialX n H (y, ξ)) 1,
        show (fun y : ℝ ↦ iteratedPartialX n H (y + 1, ξ)) =
          fun y : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ξ) * iteratedPartialX n H (y, ξ)
          from funext fun y ↦ ih.1 y ξ,
        deriv_const_mul]
      exact ((contDiff_iteratedPartialX hH n).differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const ξ)) x
    · dsimp only
      rw [iteratedPartialX_succ_eq_deriv hH n x (ξ + 1), iteratedPartialX_succ_eq_deriv hH n x ξ,
        show (fun y : ℝ ↦ iteratedPartialX n H (y, ξ + 1)) =
          fun y : ℝ ↦ iteratedPartialX n H (y, ξ) from funext fun y ↦ ih.2 y ξ]

private lemma iteratedDeriv_integral_Ico_eq {H : ℝ × ℝ → ℂ}
    (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H) :
    ∀ (n : ℕ) (x : ℝ),
      iteratedDeriv n (fun y : ℝ ↦ ∫ ξ in Set.Ico (0 : ℝ) 1, H (y, ξ) ∂volume) x =
        ∫ ξ in Set.Ico (0 : ℝ) 1, iteratedPartialX n H (x, ξ) ∂volume
  | 0, x => by simp [iteratedPartialX]
  | n + 1, x => by
    rw [iteratedDeriv_succ, show iteratedDeriv n
        (fun y : ℝ ↦ ∫ ξ in Set.Ico (0 : ℝ) 1, H (y, ξ) ∂volume) =
        fun y : ℝ ↦ ∫ ξ in Set.Ico (0 : ℝ) 1, iteratedPartialX n H (y, ξ) ∂volume from
      funext (iteratedDeriv_integral_Ico_eq hH n)]
    have hGn := contDiff_iteratedPartialX hH n
    have hF : ContDiffOn ℝ 1
        (Function.uncurry fun (y ξ : ℝ) ↦ iteratedPartialX n H (y, ξ))
        (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
      (hGn.of_le (by simp)).contDiffOn
    have hvol : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_ne_top
    have hfderiv := hasFDerivAt_integral_of_contDiffOn (μ := volume) Filter.univ_mem
      isCompact_Icc hvol Set.Ico_subset_Icc_self hF (x₀ := x)
    have hderiv_val : (∫ ξ in Set.Ico (0 : ℝ) 1,
          fderiv ℝ (fun y : ℝ ↦ iteratedPartialX n H (y, ξ)) x ∂volume) (1 : ℝ) =
        ∫ ξ in Set.Ico (0 : ℝ) 1, iteratedPartialX (n + 1) H (x, ξ) ∂volume := by
      have hint : IntegrableOn (fun ξ : ℝ ↦ fderiv ℝ (fun y : ℝ ↦ iteratedPartialX n H (y, ξ)) x)
          (Set.Ico (0 : ℝ) 1) volume := by
        have hcont_f : Continuous
            (fun ξ : ℝ ↦ fderiv ℝ (fun y : ℝ ↦ iteratedPartialX n H (y, ξ)) x) := by
          have hfun : (fun ξ : ℝ ↦ fderiv ℝ (fun y : ℝ ↦ iteratedPartialX n H (y, ξ)) x) =
              fun ξ : ℝ ↦
                (fderiv ℝ (iteratedPartialX n H) (x, ξ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
            funext ξ
            exact ((hGn.differentiable (by simp) (x, ξ)).hasFDerivAt.comp x
              ((hasFDerivAt_id x).prodMk (hasFDerivAt_const ξ x))).fderiv
          rw [hfun]
          exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℂ).flip
            (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
              ((contDiff_infty_iff_fderiv.mp hGn).2.continuous.comp (by fun_prop))
        exact hcont_f.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
      rw [ContinuousLinearMap.integral_apply hint (1 : ℝ)]
      refine setIntegral_congr_fun measurableSet_Ico fun ξ _ ↦ ?_
      have hd : HasFDerivAt (fun y : ℝ ↦ iteratedPartialX n H (y, ξ))
          ((fderiv ℝ (iteratedPartialX n H) (x, ξ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) x :=
        (hGn.differentiable (by simp) (x, ξ)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const ξ x))
      rw [hd.fderiv]
      rfl
    rw [← hderiv_val]; exact hfderiv.hasDerivAt.deriv

private def sliceTorus (H : ℝ × ℝ → ℂ) (x : ℝ) (z : UnitAddTorus (Fin 1)) : ℂ :=
  H (x, (AddCircle.equivIco 1 0 (z 0) : ℝ))

private lemma sliceTorus_coe {H : ℝ × ℝ → ℂ}
    (hqp : IsScalarZakQuasiPeriodic (fun x ξ ↦ H (x, ξ))) (x : ℝ) (u : Fin 1 → ℝ) :
    sliceTorus H x (fun i ↦ (u i : UnitAddCircle)) = H (x, u 0) := by
  dsimp only [sliceTorus]
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp (funext fun _ : Fin 1 ↦
    (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := (u 0 : UnitAddCircle))).symm)
  have hm0 := congrFun hm 0
  simp only [Pi.add_apply] at hm0
  rw [hm0]
  exact hqp.add_int_right (m 0) x (u 0)

private lemma sliceTorus_mem_smoothFunctions {H : ℝ × ℝ → ℂ}
    (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (hqp : IsScalarZakQuasiPeriodic (fun x ξ ↦ H (x, ξ))) (x : ℝ) :
    sliceTorus H x ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 1) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  rw [show (fun u : Fin 1 → ℝ ↦ sliceTorus H x fun i ↦ (u i : UnitAddCircle)) =
      fun u : Fin 1 → ℝ ↦ H (x, u 0) from funext (sliceTorus_coe hqp x)]
  exact hH.comp (contDiff_const.prodMk
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).contDiff))

private lemma mFourierCoeff_sliceTorus {H : ℝ × ℝ → ℂ}
    (hqp : IsScalarZakQuasiPeriodic (fun x ξ ↦ H (x, ξ))) (x : ℝ) (m : ℤ) :
    UnitAddTorus.mFourierCoeff (sliceTorus H x) (fun _ ↦ m) =
      ∫ ξ in Set.Ico (0 : ℝ) 1, H (x - m, ξ) ∂volume := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ 0]
  have hpre : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm) ⁻¹'
      {u : Fin 1 → ℝ | ∀ i, u i ∈ Set.Ioc ((0 : Fin 1 → ℝ) i) ((0 : Fin 1 → ℝ) i + 1)} =
      Set.Ioc (0 : ℝ) 1 := by ext ξ; simp
  have hInt := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
    (fun u : Fin 1 → ℝ ↦
      (UnitAddTorus.mFourier (-fun _ : Fin 1 ↦ m)) (fun i ↦ (u i : UnitAddCircle)) •
        sliceTorus H x (fun i ↦ (u i : UnitAddCircle)))
    {u : Fin 1 → ℝ | ∀ i, u i ∈ Set.Ioc ((0 : Fin 1 → ℝ) i) ((0 : Fin 1 → ℝ) i + 1)}
  rw [show (∫ u : Fin 1 → ℝ in
      {u | ∀ i, u i ∈ Set.Ioc ((0 : Fin 1 → ℝ) i) ((0 : Fin 1 → ℝ) i + 1)},
      (UnitAddTorus.mFourier (-fun _ : Fin 1 ↦ m)) (fun i ↦ (u i : UnitAddCircle)) •
        sliceTorus H x (fun i ↦ (u i : UnitAddCircle)) ∂volume) = _ from hInt.symm,
    hpre, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ico fun ξ _ ↦ ?_
  have hcoe : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ξ = fun _ : Fin 1 ↦ ξ := rfl
  rw [hcoe, sliceTorus_coe hqp x, TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, smul_eq_mul]
  rw [show x - (m : ℝ) = x + ((-m : ℤ) : ℝ) by push_cast; ring, hqp.add_int_left (-m) x ξ]
  congr 2; push_cast; ring

private lemma exists_pow_mul_norm_integral_Ico_le {H : ℝ × ℝ → ℂ}
    (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (hqp : IsScalarZakQuasiPeriodic (fun x ξ ↦ H (x, ξ))) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * ‖∫ ξ in Set.Ico (0 : ℝ) 1, H (x, ξ) ∂volume‖ ≤ C := by
  let L0 : (Fin 1 → ℝ) →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ ∘L
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0
  have hL0 : ‖L0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simp only [L0, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.inr_apply, Prod.norm_mk, norm_zero,
      Real.norm_eq_abs]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
  choose Mj hMj using fun j : ℕ ↦
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      ((hH.continuous_iteratedFDeriv (mod_cast le_top) :
        Continuous (iteratedFDeriv ℝ j H)).continuousOn)
  let M : ℝ := ∑ j ∈ Finset.range (k + 1), max (Mj j) 0
  have hM_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.UnitAddTorus.DerivBound k M (sliceTorus H t) := by
    intro t ht
    rw [TauCeti.UnitAddTorus.derivBound_iff]
    intro j hj u
    let G : ℝ × ℝ → ℂ := fun p ↦ H ((t, 0) + p)
    have hG : ContDiff ℝ ((j : ℕ∞) : WithTop ℕ∞) G :=
      (hH.comp (contDiff_const.add contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [show (fun v : Fin 1 → ℝ ↦ sliceTorus H t fun i ↦ (v i : UnitAddCircle)) = G ∘ L0 from
        funext fun v ↦ by rw [Function.comp_apply, sliceTorus_coe hqp t]; simp [G, L0],
      L0.iteratedFDeriv_comp_right hG u le_rfl]
    have h1 : ‖(iteratedFDeriv ℝ j G (L0 u)).compContinuousLinearMap (fun _ ↦ L0)‖ ≤
        ‖iteratedFDeriv ℝ j H ((t, 0) + L0 u)‖ := by
      have hG_add : iteratedFDeriv ℝ j G (L0 u) = iteratedFDeriv ℝ j H ((t, 0) + L0 u) := by
        dsimp only [G]; rw [iteratedFDeriv_comp_add_left]
      rw [hG_add]
      have hprod : (∏ _i : Fin j, ‖L0‖) ≤ 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg L0) hL0
      exact ((iteratedFDeriv ℝ j H ((t, 0) + L0 u)).norm_compContinuousLinearMap_le
        (fun _ ↦ L0)).trans (mul_le_of_le_one_right (norm_nonneg _) hprod)
    refine h1.trans ?_
    let n : ℤ := ⌊u 0⌋
    let ξ₀ : ℝ := u 0 - n
    have hξ₀ : ξ₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩
    have hper : Function.Periodic H (0, (n : ℝ)) := fun ⟨x, ξ⟩ ↦ by
      simpa using hqp.add_int_right n x ξ
    have hshift : iteratedFDeriv ℝ j H ((t, 0) + L0 u) = iteratedFDeriv ℝ j H (t, ξ₀) := by
      have hper_fun : (fun p : ℝ × ℝ ↦ H (p + (0, (n : ℝ)))) = H := funext hper
      have hp := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := H) j (0, (n : ℝ)) (t, ξ₀)
      rw [hper_fun] at hp
      simpa [L0, ξ₀, Prod.mk_add_mk, add_zero, sub_add_cancel] using hp.symm
    rw [hshift]
    exact (hMj j (t, ξ₀) ⟨ht, hξ₀⟩).trans ((le_max_left _ 0).trans
      (Finset.single_le_sum (fun i _ ↦ le_max_right (Mj i) 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
  refine ⟨2 ^ (k + 1) * M, fun x ↦ ?_⟩
  let m : ℤ := ⌊x⌋
  let t : ℝ := x - m
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le⟩
  have hdecay := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.mp
      (sliceTorus_mem_smoothFunctions hH hqp t)).of_le (mod_cast le_top))
    (hM_bound t ht_Icc) (fun _ ↦ -m)
  have hcoeff : UnitAddTorus.mFourierCoeff (sliceTorus H t) (fun _ ↦ -m) =
      ∫ ξ in Set.Ico (0 : ℝ) 1, H (x, ξ) ∂volume := by
    rw [mFourierCoeff_sliceTorus hqp t (-m)]
    congr 1; ext ξ; rw [Int.cast_neg, sub_neg_eq_add, show t + m = x by simp [t]]
  have hnorm_m : ‖(fun _ : Fin 1 ↦ -m)‖ = |(m : ℝ)| := by
    rw [Pi.norm_def]; simp [Int.norm_eq_abs]
  have hx_le : |x| ≤ 1 + |(m : ℝ)| := by
    have htri : |x| ≤ |t| + |(m : ℝ)| := by simpa [t] using abs_add_le t (m : ℝ)
    have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht_Icc.1]; exact ht_Icc.2
    linarith
  rw [hcoeff, hnorm_m] at hdecay
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx_le k)
    (norm_nonneg _)).trans hdecay

/-- **Schwartz–Zak Reconstruction Theorem**: if `f ∈ L²(ℝ, ℂ)` has a Zak transform
`zakTransformLp f` agreeing `unitSquareMeasure`-a.e. with a jointly `C^∞` scalar Zak
quasi-periodic function `F`, then `f = g.toLp 2 volume` for a Schwartz function `g ∈ 𝓢(ℝ, ℂ)`
with `zakTransform g = F` everywhere on `ℝ × ℝ`. -/
theorem exists_schwartzMap_toLp_eq_of_contDiff_zakTransformLp
    {f : Lp ℂ 2 (volume : Measure ℝ)} {F : ℝ × ℝ → ℂ}
    (hF_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hF_qp : IsScalarZakQuasiPeriodic (fun x ω ↦ F (x, ω)))
    (hF_eq : (⇑(zakTransformLp f) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure] F) :
    ∃ g : SchwartzMap ℝ ℂ, g.toLp 2 volume = f ∧ ∀ x ω, zakTransform g x ω = F (x, ω) := by
  have hvol : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_ne_top
  let gFun : ℝ → ℂ := fun x ↦ ∫ ξ in Set.Ico (0 : ℝ) 1, F (x, ξ) ∂volume
  have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gFun :=
    hF_smooth.parametric_integral isCompact_Icc Set.Ico_subset_Icc_self hvol
  have hg_decay : ∀ k n : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n gFun x‖ ≤ C := by
    intro k n
    obtain ⟨C, hC⟩ := exists_pow_mul_norm_integral_Ico_le
      (contDiff_iteratedPartialX hF_smooth n)
      (isScalarZakQuasiPeriodic_iteratedPartialX hF_smooth hF_qp n) k
    refine ⟨C, fun x ↦ ?_⟩
    rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_integral_Ico_eq hF_smooth n x]
    exact hC x
  let g : SchwartzMap ℝ ℂ := ⟨gFun, hg_smooth, hg_decay⟩
  have hzak : ∀ x ω, zakTransform g x ω = F (x, ω) := by
    intro x ω
    have hsum := TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier
      (sliceTorus_mem_smoothFunctions hF_smooth hF_qp x)
    have hpt := (Pi.hasSum.mp hsum) (fun _ : Fin 1 ↦ (ω : UnitAddCircle))
    rw [sliceTorus_coe hF_qp x] at hpt
    have hreidx := (Equiv.funUnique (Fin 1) ℤ).symm.hasSum_iff.mpr hpt
    rw [zakTransform_def, ← hreidx.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have heq1 : (Equiv.funUnique (Fin 1) ℤ).symm m = fun _ : Fin 1 ↦ m := rfl
    rw [Function.comp_apply, heq1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mFourierCoeff_sliceTorus hF_qp x m, TauCeti.UnitAddTorus.mFourier_coe_apply,
      Fin.sum_univ_one]
    congr 2; ring
  refine ⟨g, ?_, hzak⟩
  have hmem := MemWienerShiftSpace.of_schwartzMap g
  have htoLp : g.toLp 2 volume = hmem.memLp_two.toLp g :=
    Lp.ext ((g.coeFn_toLp 2 volume).trans hmem.memLp_two.coeFn_toLp.symm)
  apply zakTransformLp.injective
  refine Lp.ext ?_
  filter_upwards [htoLp ▸ coeFn_zakTransformLp_toLp hmem, hF_eq] with p hp1 hp2
  rw [hp1, hp2, hzak]

/-- The canonical embedding `SchwartzMap.toLp 2 volume : 𝓢(ℝ, ℂ) → L²(ℝ, ℂ)` is injective. -/
theorem schwartzMap_toLp_injective :
    Function.Injective (fun g : SchwartzMap ℝ ℂ ↦ g.toLp 2 (volume : Measure ℝ)) :=
  SchwartzMap.injective_toLp 2 (volume : Measure ℝ)

/-- A Schwartz function `g : 𝓢(ℝ, ℂ)` whose `L²(ℝ, ℂ)` class vanishes is identically zero. -/
theorem eq_zero_of_schwartzMap_toLp_eq_zero {g : SchwartzMap ℝ ℂ}
    (hg : g.toLp 2 (volume : Measure ℝ) = 0) : g = 0 :=
  schwartzMap_toLp_injective (hg.trans (by simp [SchwartzMap.toLp]))

/-! ### 4. Schwartz HRT Conjecture, base cases, and witnesses -/

/-- Finset formulation of `Gabor.HRTConjecture`. -/
theorem hrtConjecture_iff_finset :
    HRTConjecture ↔
      ∀ (f : Lp ℂ 2 (volume : Measure ℝ)), f ≠ 0 → ∀ (s : Finset (ℝ × ℝ)),
        LinearIndependent ℂ (fun p : s ↦ timeFreqShiftLp p.1.1 p.1.2 f) := by
  classical
  constructor
  · intro h f hf s
    exact h.linearIndependent_finset s hf
  · rw [hrtConjecture_iff]
    intro h Λ hΛ f hf
    have : Finite ↥Λ := hΛ.to_subtype
    let s : Finset (ℝ × ℝ) := hΛ.toFinset
    let φ : ↥Λ → s := fun p ↦ ⟨p.1, hΛ.mem_toFinset.mpr p.2⟩
    rw [gaborSubsetSystemLp_def]
    exact (h f hf s).comp φ fun _ _ hpq ↦ Subtype.ext (congrArg (fun q : s ↦ q.1) hpq)

/-- **Heil–Ramanathan–Topiwala (HRT) Conjecture (Schwartz form)** (`[HRT96]`):
for every nonzero Schwartz function `f ∈ 𝓢(ℝ, ℂ)` and every finite injective family
`z : Fin n → ℝ × ℝ`, the pointwise time-frequency translates `timeFreqShiftFun (z i).1 (z i).2 f`
are `ℂ`-linearly independent in `ℝ → ℂ`. -/
@[expose] def SchwartzHRTConjecture : Prop :=
  ∀ (f : SchwartzMap ℝ ℂ), f ≠ 0 → ∀ (n : ℕ) (z : Fin n → ℝ × ℝ),
    Function.Injective z → LinearIndependent ℂ (fun i ↦ timeFreqShiftFun (z i).1 (z i).2 f)

/-- Definitional equation for `Gabor.SchwartzHRTConjecture`. -/
theorem schwartzHRTConjecture_def :
    SchwartzHRTConjecture =
      (∀ (f : SchwartzMap ℝ ℂ), f ≠ 0 → ∀ (n : ℕ) (z : Fin n → ℝ × ℝ),
        Function.Injective z →
          LinearIndependent ℂ (fun i ↦ timeFreqShiftFun (z i).1 (z i).2 f)) := by
  rfl

/-- Characterization of `Gabor.SchwartzHRTConjecture`. -/
@[simp, grind =]
theorem schwartzHRTConjecture_iff :
    SchwartzHRTConjecture ↔
      ∀ (f : SchwartzMap ℝ ℂ), f ≠ 0 → ∀ (n : ℕ) (z : Fin n → ℝ × ℝ),
        Function.Injective z →
          LinearIndependent ℂ (fun i ↦ timeFreqShiftFun (z i).1 (z i).2 f) := by
  rfl

/-- The `L²` HRT conjecture implies the Schwartz HRT conjecture. -/
theorem HRTConjecture.schwartzHRTConjecture (h : HRTConjecture) : SchwartzHRTConjecture := by
  intro f hf n z hz
  have hfLp : f.toLp 2 (volume : Measure ℝ) ≠ 0 :=
    fun h0 ↦ hf (eq_zero_of_schwartzMap_toLp_eq_zero h0)
  have hind := h.linearIndependent_of_injective hz hfLp
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc i
  apply hind c
  refine Lp.ext ?_
  have hsum_ae : (⇑(∑ j : Fin n, c j • timeFreqShiftLp (z j).1 (z j).2 (f.toLp 2 volume)) :
      ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ∑ j : Fin n, c j * timeFreqShiftFun (z j).1 (z j).2 f x := by
    have hae_fin : ∀ j : Fin n,
        (⇑(c j • timeFreqShiftLp (z j).1 (z j).2 (f.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
          fun x : ℝ ↦ c j * timeFreqShiftFun (z j).1 (z j).2 f x := fun j ↦ by
      filter_upwards [Lp.coeFn_smul (c j) (timeFreqShiftLp (z j).1 (z j).2 (f.toLp 2 volume)),
        coeFn_timeFreqShiftLp_toLp (z j).1 (z j).2 (f.memLp 2 volume)] with x hsmul htfs
      simpa only [Pi.smul_apply, smul_eq_mul, SchwartzMap.toLp] using
        hsmul.trans (congrArg (c j * ·) htfs)
    have hsum_fn := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin n))
      (fun j ↦ c j • timeFreqShiftLp (z j).1 (z j).2 (f.toLp 2 volume))
    filter_upwards [hsum_fn, ae_all_iff.mpr hae_fin] with x h1 h2
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  filter_upwards [hsum_ae, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx h0
  have hcx := congrFun hc x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcx h0
  rw [hx, hcx, h0]

/-- Single-point base case of HRT in `L²(ℝ, ℂ)`: a single time-frequency translate of a nonzero
`L²` function is linearly independent. -/
theorem linearIndependent_timeFreqShiftLp_single {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0)
    (a b : ℝ) : LinearIndependent ℂ (fun _ : Fin 1 ↦ timeFreqShiftLp a b f) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.eq_zero i]
  rw [Fin.sum_univ_one, smul_eq_zero] at hc
  exact hc.resolve_right fun h0 ↦ hf ((timeFreqShiftLp a b).injective (by simpa using h0))

/-- Single-point base case of pointwise HRT: a single time-frequency translate of a nonzero
function `f : ℝ → ℂ` is linearly independent. -/
theorem linearIndependent_timeFreqShiftFun_single {f : ℝ → ℂ} (hf : f ≠ 0) (a b : ℝ) :
    LinearIndependent ℂ (fun _ : Fin 1 ↦ timeFreqShiftFun a b f) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.eq_zero i]
  rw [Fin.sum_univ_one] at hc
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  simp only [Pi.zero_apply] at hx
  have hval := congrFun hc (x + a)
  simp only [Pi.smul_apply, smul_eq_mul, timeFreqShiftFun_apply, add_sub_cancel_right,
    Pi.zero_apply, mul_eq_zero] at hval
  rcases hval with h0 | hexp | hfx
  · exact h0
  · exact absurd hexp (Complex.exp_ne_zero _)
  · exact absurd hfx hx

/-- Single-point `Fin 1` HRT statement in `L²(ℝ, ℂ)`. -/
theorem linearIndependent_timeFreqShiftLp_fin_one {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0)
    (z : Fin 1 → ℝ × ℝ) :
    LinearIndependent ℂ (fun i ↦ timeFreqShiftLp (z i).1 (z i).2 f) := by
  rw [show (fun i : Fin 1 ↦ timeFreqShiftLp (z i).1 (z i).2 f) =
      fun _ : Fin 1 ↦ timeFreqShiftLp (z 0).1 (z 0).2 f from
    funext fun i ↦ by rw [Fin.eq_zero i]]
  exact linearIndependent_timeFreqShiftLp_single hf (z 0).1 (z 0).2

/-- Single-point `Fin 1` pointwise HRT statement. -/
theorem linearIndependent_timeFreqShiftFun_fin_one {f : ℝ → ℂ} (hf : f ≠ 0)
    (z : Fin 1 → ℝ × ℝ) :
    LinearIndependent ℂ (fun i ↦ timeFreqShiftFun (z i).1 (z i).2 f) := by
  rw [show (fun i : Fin 1 ↦ timeFreqShiftFun (z i).1 (z i).2 f) =
      fun _ : Fin 1 ↦ timeFreqShiftFun (z 0).1 (z 0).2 f from
    funext fun i ↦ by rw [Fin.eq_zero i]]
  exact linearIndependent_timeFreqShiftFun_single hf (z 0).1 (z 0).2

private lemma symmTimeFreqShiftFun_neg_combo_two {g : ℝ → ℂ} {z : Fin 2 → ℝ × ℝ} {c : Fin 2 → ℂ}
    (hc : c 0 • timeFreqShiftFun (z 0).1 (z 0).2 g +
      c 1 • timeFreqShiftFun (z 1).1 (z 1).2 g = 0) :
    ∀ t : ℝ,
      (c 0 * Complex.exp (Real.pi * Complex.I * (z 0).1 * (z 0).2)) * g t +
        (c 1 * Complex.exp (Real.pi * Complex.I * (z 1).1 * (z 1).2) *
          Complex.exp (Real.pi * Complex.I *
            ((z 1).1 * (-(z 0).2) - (-(z 0).1) * (z 1).2))) *
          symmTimeFreqShiftFun (z 1 - z 0).1 (z 1 - z 0).2 g t = 0 := by
  intro t
  have htfs : ∀ a b, timeFreqShiftFun a b g =
      Complex.exp (Real.pi * Complex.I * a * b) • symmTimeFreqShiftFun a b g := fun a b ↦ by
    funext s
    have h := congrFun (symmTimeFreqShiftFun_eq_smul_timeFreqShiftFun a b g) s
    simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [h, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have h1 := congrFun (congrArg (symmTimeFreqShiftFun (-(z 0).1) (-(z 0).2)) hc) t
  rw [show symmTimeFreqShiftFun (-(z 0).1) (-(z 0).2) 0 t = 0 by simp] at h1
  have hW0 := congrFun (symmTimeFreqShiftFun_comp (-(z 0).1) (-(z 0).2) (z 0).1 (z 0).2 g) t
  have hW1 := congrFun (symmTimeFreqShiftFun_comp (-(z 0).1) (-(z 0).2) (z 1).1 (z 1).2 g) t
  simp only [Pi.smul_apply, smul_eq_mul] at hW0 hW1
  have hW0' : symmTimeFreqShiftFun (-(z 0).1 + (z 0).1) (-(z 0).2 + (z 0).2) g t = g t := by
    simp [neg_add_cancel]
  have hW1' : symmTimeFreqShiftFun (-(z 0).1 + (z 1).1) (-(z 0).2 + (z 1).2) g t =
      symmTimeFreqShiftFun (z 1 - z 0).1 (z 1 - z 0).2 g t := by
    simp [sub_eq_add_neg, add_comm]
  have hmul : symmTimeFreqShiftFun (-(z 0).1) (-(z 0).2)
      (c 0 • timeFreqShiftFun (z 0).1 (z 0).2 g +
        c 1 • timeFreqShiftFun (z 1).1 (z 1).2 g) t =
      (c 0 * Complex.exp (Real.pi * Complex.I * (z 0).1 * (z 0).2)) *
          symmTimeFreqShiftFun (-(z 0).1) (-(z 0).2) (symmTimeFreqShiftFun (z 0).1 (z 0).2 g) t +
        (c 1 * Complex.exp (Real.pi * Complex.I * (z 1).1 * (z 1).2)) *
          symmTimeFreqShiftFun (-(z 0).1) (-(z 0).2)
            (symmTimeFreqShiftFun (z 1).1 (z 1).2 g) t := by
    rw [htfs (z 0).1 (z 0).2, htfs (z 1).1 (z 1).2]
    simp only [symmTimeFreqShiftFun_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1] at hmul
  rw [hW0, hW0', show (z 0).1 * ((-(z 0).2 : ℝ) : ℂ) -
      ((-(z 0).1 : ℝ) : ℂ) * (z 0).2 = 0 by push_cast; ring,
    mul_zero, Complex.exp_zero, one_mul, hW1, hW1'] at hmul
  simp only [Complex.ofReal_neg, mul_neg, neg_mul] at hmul ⊢
  linear_combination -hmul

private lemma zakTransform_combo_eq_zero {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (τ : ℝ × ℝ) (α₀ α₁ : ℂ) (hrel : ∀ t : ℝ, α₀ * g t + α₁ * symmTimeFreqShiftFun τ.1 τ.2 g t = 0)
    (x ω : ℝ) :
    (α₁ * Complex.exp (2 * Real.pi * Complex.I * τ.2 * ((x - τ.1 / 2 : ℝ) : ℂ))) *
      zakTransform g (x - τ.1) (ω - τ.2) = (-α₀) * zakTransform g x ω := by
  have hs1 : Summable (fun m : ℤ ↦
      (α₀ * g (x - m)) * Complex.exp (2 * Real.pi * Complex.I * m * ω)) := by
    simpa only [mul_assoc] using (hg.summable_zakTerm x ω).mul_left α₀
  have hs2 : Summable (fun m : ℤ ↦
      (α₁ * symmTimeFreqShiftFun τ.1 τ.2 g (x - m)) *
        Complex.exp (2 * Real.pi * Complex.I * m * ω)) := by
    have hs := (hg.summable_zakTerm (x - τ.1) (ω - τ.2)).mul_left
      (α₁ * Complex.exp (2 * Real.pi * Complex.I * τ.2 * ((x - τ.1 / 2 : ℝ) : ℂ)))
    refine hs.congr fun m ↦ ?_
    simp only [symmTimeFreqShiftFun_apply, show x - (m : ℝ) - τ.1 = x - τ.1 - (m : ℝ) by ring]
    calc _ = α₁ * g (x - τ.1 - (m : ℝ)) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ.2 : ℂ) * ((x - τ.1 / 2 : ℝ) : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((ω - τ.2 : ℝ) : ℂ))) := by
          ring
      _ = α₁ * g (x - τ.1 - (m : ℝ)) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ.2 : ℂ) *
                ((x - (m : ℝ) - τ.1 / 2 : ℝ) : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (ω : ℂ))) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
      _ = _ := by ring
  have h0 := congrArg (fun f : ℝ → ℂ ↦ zakTransform f x ω) (funext hrel)
  rw [show (fun _ : ℝ ↦ (0 : ℂ)) = (0 : ℝ → ℂ) from rfl, zakTransform_zero,
    zakTransform_add (g₁ := fun t ↦ α₀ * g t) (g₂ := fun t ↦ α₁ * symmTimeFreqShiftFun τ.1 τ.2 g t)
      hs1 hs2,
    zakTransform_const_mul, zakTransform_const_mul, zakTransform_symmTimeFreqShiftFun hg] at h0
  have h0' : α₀ * zakTransform g x ω +
      (α₁ * Complex.exp (2 * Real.pi * Complex.I * τ.2 * ((x - τ.1 / 2 : ℝ) : ℂ))) *
        zakTransform g (x - τ.1) (ω - τ.2) = 0 := by
    simpa only [mul_assoc] using h0
  rw [eq_neg_of_add_eq_zero_right h0', neg_mul]

/-- Two-point HRT for continuous windows `g ∈ W(L∞, ℓ¹)` at shifts `z₀, z₁` whose difference
`τ = z₁ - z₀` has `(1, τ.1, τ.2)` linearly independent over `ℤ`, proved via the Zak-domain
shift-vanishing theorem. -/
theorem linearIndependent_timeFreqShiftFun_two_of_memWienerShiftSpace {g : ℝ → ℂ}
    (hcont : Continuous g) (hg : MemWienerShiftSpace g) (hg0 : g ≠ 0) (z : Fin 2 → ℝ × ℝ)
    (hτ : ∀ m n : ℤ,
      (m : ℝ) * (z 1 - z 0).1 + (n : ℝ) * (z 1 - z 0).2 ∈ Set.range ((↑) : ℤ → ℝ) →
        m = 0 ∧ n = 0) :
    LinearIndependent ℂ (fun i ↦ timeFreqShiftFun (z i).1 (z i).2 g) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  by_cases hc1 : c 1 = 0
  · have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero] at hc
      exact (Fintype.linearIndependent_iff.mp
        (linearIndependent_timeFreqShiftFun_single hg0 (z 0).1 (z 0).2))
        (fun _ ↦ c 0) (by simpa using hc) 0
    intro i; fin_cases i <;> simp [hc0, hc1]
  · exfalso
    let τ : ℝ × ℝ := z 1 - z 0
    let α₀ : ℂ := c 0 * Complex.exp (Real.pi * Complex.I * (z 0).1 * (z 0).2)
    let α₁ : ℂ := c 1 * Complex.exp (Real.pi * Complex.I * (z 1).1 * (z 1).2) *
      Complex.exp (Real.pi * Complex.I * ((z 1).1 * (-(z 0).2) - (-(z 0).1) * (z 1).2))
    have hα₁ : α₁ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc1 (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    have hrel : ∀ t : ℝ, α₀ * g t + α₁ * symmTimeFreqShiftFun τ.1 τ.2 g t = 0 :=
      symmTimeFreqShiftFun_neg_combo_two hc
    have hα₀ : α₀ ≠ 0 := by
      intro h0; apply hg0; funext t
      have ht := hrel (t + τ.1)
      rw [h0, zero_mul, zero_add, mul_eq_zero] at ht
      have hW := ht.resolve_left hα₁
      simp only [symmTimeFreqShiftFun_apply, add_sub_cancel_right, mul_eq_zero] at hW
      exact hW.resolve_left (Complex.exp_ne_zero _)
    let b : ℝ × ℝ → ℂ :=
      fun p ↦ α₁ * Complex.exp (2 * Real.pi * Complex.I * τ.2 * ((p.1 - τ.1 / 2 : ℝ) : ℂ))
    have hzak_eq : ∀ x ω : ℝ, b (x, ω) * zakTransform g (x - τ.1) (ω - τ.2) =
        (-α₀) * zakTransform g x ω :=
      zakTransform_combo_eq_zero hg τ α₀ α₁ hrel
    have hzak0 : ∀ x ω : ℝ, zakTransform g x ω = 0 :=
      eq_zero_of_isScalarZakQuasiPeriodic_of_shift_eq (F := zakTransform g)
        (hg.continuous_zakTransform hcont) (isScalarZakQuasiPeriodic_zakTransform g) (τ := τ)
        hτ (b := b) (c := -α₀) (neg_ne_zero.mpr hα₀) hzak_eq
    have hLp0 : hg.memLp_two.toLp g = 0 := by
      apply zakTransformLp.injective; rw [map_zero]; refine Lp.ext ?_
      filter_upwards [coeFn_zakTransformLp_toLp hg,
        Lp.coeFn_zero ℂ 2 unitSquareMeasure] with p hp1 hp2
      rw [hp1, hp2, hzak0 p.1 p.2, Pi.zero_apply]
    have hae0 : g =ᵐ[volume] (0 : ℝ → ℂ) :=
      hg.memLp_two.coeFn_toLp.symm.trans (hLp0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))
    exact hg0 ((hcont.ae_eq_iff_eq volume continuous_zero).mp hae0)

/-- Positive witness for `IsScalarZakQuasiPeriodic` and
`exists_eq_zero_Icc_of_isScalarZakQuasiPeriodic`: the Laplace kernel `s ↦ exp (-|s|)` has
continuous scalar Zak quasi-periodic transform vanishing in `[0, 1] × [0, 1]`. -/
theorem exists_eq_zero_Icc_zakTransform_exp_neg_abs :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ ω ∈ Set.Icc (0 : ℝ) 1,
      zakTransform (fun s : ℝ ↦ (Real.exp (-|s|) : ℂ)) x ω = 0 :=
  exists_eq_zero_Icc_of_isScalarZakQuasiPeriodic
    ((memWienerShiftSpace_of_exp_decay (γ := 1) (C := 1)
      (by fun_prop : Continuous fun s : ℝ ↦ (Real.exp (-|s|) : ℂ)).aestronglyMeasurable
      zero_lt_one zero_le_one (fun s ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        simp)).continuous_zakTransform (by fun_prop))
    (isScalarZakQuasiPeriodic_zakTransform _)

/-- Negative non-resonance witness at `(1 / 2, 1 / 3)`: `2 * (1 / 2) + 0 * (1 / 3) = 1 ∈ ℤ`. -/
theorem not_nonresonant_half_third :
    ¬ ∀ m n : ℤ,
      (m : ℝ) * (1 / 2 : ℝ) + (n : ℝ) * (1 / 3 : ℝ) ∈ Set.range ((↑) : ℤ → ℝ) →
        m = 0 ∧ n = 0 := by
  intro h
  have h1 : ((2 : ℤ) : ℝ) * (1 / 2 : ℝ) + ((0 : ℤ) : ℝ) * (1 / 3 : ℝ) ∈
      Set.range ((↑) : ℤ → ℝ) :=
    ⟨1, by norm_num⟩
  exact absurd (h 2 0 h1).1 (by norm_num)

/-- Negative witness for the discrete Kronecker theorem on `UnitAddTorus (Fin 2)` at
`τ = (1 / 2, 1 / 3)`: the integer orbit `n ↦ z₀ + n • (1 / 2, 1 / 3)` is never dense. -/
theorem not_denseRange_coe_add_nsmul_half_third (z₀ : UnitAddTorus (Fin 2)) :
    ¬ DenseRange
        (fun n : ℕ ↦ z₀ + n • (fun i : Fin 2 ↦
          ((if i = 0 then (1 / 2 : ℝ) else 1 / 3 : ℝ) : UnitAddCircle))) := by
  rw [UnitAddTorus.denseRange_coe_add_nsmul_iff]
  intro h
  have hk := h (fun i : Fin 2 ↦ if i = 0 then 2 else 0) ⟨1, by
    rw [Fin.sum_univ_two]; norm_num⟩
  have h0 := congrFun hk 0
  norm_num at h0

end Gabor
