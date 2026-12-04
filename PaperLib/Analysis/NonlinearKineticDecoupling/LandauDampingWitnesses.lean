module

public import PaperLib.Analysis.NonlinearKineticDecoupling.PenroseStability

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Concrete Perturbation and Solution Witnesses for Kinetic Landau Damping and Hypocoercivity

This module constructs genuinely non-zero phase-space perturbation and stationary-solution
witnesses for nonlinear Landau damping on $\mathbb{T}^2 \times \mathbb{R}^2$ and collisional
hypocoercivity around global Maxwellians, together with the coordinate-derivative phase-space
Sobolev norms `phaseSobolevENorm` and `phaseSobolevNorm` and the Gaussian-normalized perturbation
map `maxwellianPerturbation`.

All declarations in this module are proved unconditionally under standard Lean axioms.

## Main declarations

- Fundamental spatial cosine mode: `MeasureTheory.torusCosMode`,
  `MeasureTheory.torusCosMode_zero`, `MeasureTheory.abs_torusCosMode_le_one`,
  `MeasureTheory.one_add_mul_torusCosMode_nonneg`, `MeasureTheory.continuous_torusCosMode`,
  `MeasureTheory.integrable_torusCosMode`, `MeasureTheory.ofReal_torusCosMode`,
  `MeasureTheory.integral_torusCosMode`, `MeasureTheory.contDiff_torusCosMode_add`,
  `MeasureTheory.not_ae_eq_zero_torusCosMode`.
- Mouhot–Villani Gevrey perturbation witness: `MeasureTheory.mvCosPerturbation`,
  `MeasureTheory.mvCosPerturbation_apply`, `MeasureTheory.mvCosPerturbation_zero`,
  `MeasureTheory.mvCosPerturbation_zero_fst`, `MeasureTheory.smul_mvCosPerturbation`,
  `MeasureTheory.continuous_mvCosPerturbation`,
  `MeasureTheory.standardMaxwellian_add_mvCosPerturbation_nonneg`,
  `MeasureTheory.integrable_mvCosPerturbation`, `MeasureTheory.not_ae_eq_zero_mvCosPerturbation`,
  `MeasureTheory.integral_mvCosPerturbation`,
  `MeasureTheory.phaseFourierTransform_mvCosPerturbation`,
  `MeasureTheory.gevreySobolevENorm_mvCosPerturbation`, `MeasureTheory.gevreyModeIntegral_lt_top`,
  `MeasureTheory.memGevreySobolev_mvCosPerturbation`,
  `MeasureTheory.gevreySobolevNorm_mvCosPerturbation`.
- Phase-space Sobolev norms and Maxwellian perturbations: `MeasureTheory.phasePartialDeriv`,
  `MeasureTheory.phasePartialDeriv_zero_zero`, `MeasureTheory.phasePartialDeriv_const_mul`,
  `MeasureTheory.phasePartialDeriv_zero`, `MeasureTheory.phaseMultiIndices`,
  `MeasureTheory.mem_phaseMultiIndices`, `MeasureTheory.zero_mem_phaseMultiIndices`,
  `MeasureTheory.phaseSobolevENorm`, `MeasureTheory.phaseSobolevENorm_const_mul`,
  `MeasureTheory.phaseSobolevENorm_zero`, `MeasureTheory.eLpNorm_le_phaseSobolevENorm`,
  `MeasureTheory.phaseSobolevENorm_mono`, `MeasureTheory.phaseSobolevNorm`,
  `MeasureTheory.phaseSobolevNorm_nonneg`, `MeasureTheory.phaseSobolevNorm_const_mul`,
  `MeasureTheory.phaseSobolevNorm_zero`, `MeasureTheory.maxwellianPerturbation`,
  `MeasureTheory.maxwellianPerturbation_apply`, `MeasureTheory.sqrt_standardMaxwellian_eq`,
  `MeasureTheory.sqrt_standardMaxwellian_pos`, `MeasureTheory.contDiff_sqrt_standardMaxwellian`,
  `MeasureTheory.integrable_sq_sqrt_standardMaxwellian`.
- Villani–Guo and stationary Boltzmann perturbation witnesses: `MeasureTheory.vgCosPerturbation`,
  `MeasureTheory.vgCosPerturbation_apply`, `MeasureTheory.vgCosPerturbation_zero`,
  `MeasureTheory.vgCosPerturbation_zero_fst`, `MeasureTheory.smul_vgCosPerturbation`,
  `MeasureTheory.continuous_vgCosPerturbation`, `MeasureTheory.contDiff_vgCosPerturbation_add`,
  `MeasureTheory.maxwellianPerturbation_vgCosPerturbation`,
  `MeasureTheory.maxwellianPerturbation_vgCosPerturbation_nonneg`,
  `MeasureTheory.integrable_maxwellianPerturbation_vgCosPerturbation`,
  `MeasureTheory.integral_maxwellianPerturbation_vgCosPerturbation`,
  `MeasureTheory.integrable_smul_maxwellianPerturbation_vgCosPerturbation`,
  `MeasureTheory.integral_smul_maxwellianPerturbation_vgCosPerturbation`,
  `MeasureTheory.integrable_norm_sq_maxwellianPerturbation_vgCosPerturbation`,
  `MeasureTheory.integral_norm_sq_maxwellianPerturbation_vgCosPerturbation`,
  `MeasureTheory.not_ae_eq_zero_vgCosPerturbation`,
  `MeasureTheory.phaseSobolevENorm_vgCosPerturbation_one_lt_top`,
  `MeasureTheory.phaseSobolevENorm_vgCosPerturbation_lt_top`,
  `MeasureTheory.phaseSobolevNorm_vgCosPerturbation`,
  `MeasureTheory.boltzmannScaledMaxwellianPerturbation`,
  `MeasureTheory.boltzmannScaledMaxwellianPerturbation_apply`,
  `MeasureTheory.maxwellianPerturbation_boltzmannScaledMaxwellian`,
  `MeasureTheory.maxwellianPerturbation_boltzmannScaledMaxwellian_pos`,
  `MeasureTheory.boltzmannCollisionOp_boltzmannScaledMaxwellian`,
  `MeasureTheory.not_ae_eq_zero_boltzmannScaledMaxwellian`,
  `MeasureTheory.phaseSobolevENorm_boltzmannScaledMaxwellian_lt_top`.
-/

@[expose] public section

open Complex Real FourierTransform Polynomial
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Fundamental Torus Cosine Mode and Mouhot–Villani Perturbation -/

section TorusCosModeAndGevreyModel

/-- First-coordinate fundamental spatial cosine mode $\cos(2\pi x_0) =
\mathrm{Re}(e^{2\pi i x_0})$ on $\mathbb{T}^d$. -/
noncomputable def torusCosMode {d : ℕ} [NeZero d] (x : UnitAddTorus (Fin d)) : ℝ :=
  (UnitAddTorus.mFourier (Pi.single (0 : Fin d) (1 : ℤ)) x).re

/-- Definitional unfolding of `torusCosMode` as the real part of the first-coordinate fundamental
torus character. -/
lemma torusCosMode_def {d : ℕ} [NeZero d] (x : UnitAddTorus (Fin d)) :
    torusCosMode x = (UnitAddTorus.mFourier (Pi.single (0 : Fin d) (1 : ℤ)) x).re := rfl

private lemma mFourier_neg_eq_conj {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (-k) x = starRingEnd ℂ (UnitAddTorus.mFourier k x) := by
  simp [UnitAddTorus.mFourier, map_prod]

private lemma mFourier_add_eq {d : ℕ} (k : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k (x + y) = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, _root_.fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma mFourier_add_mode {d : ℕ} (k l : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (k + l) x =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier l x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, _root_.fourier_apply,
    add_zsmul, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma mFourier_sub_mode {d : ℕ} (k l : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (k - l) x =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-l) x := by
  rw [sub_eq_add_neg, mFourier_add_mode]

private lemma intModeToEuclid_neg_aux {d : ℕ} (k : Fin d → ℤ) :
    intModeToEuclid (-k) = -intModeToEuclid k := by
  ext i; simp [intModeToEuclid_apply]

private lemma mFourier_toUnitAddTorus {d : ℕ} (k : Fin d → ℤ)
    (u : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier k (toUnitAddTorus u) =
      Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ (intModeToEuclid k) u : ℝ) : ℂ)) := by
  have h := mFourier_neg_toUnitAddTorus (-k) u
  rw [neg_neg, intModeToEuclid_neg_aux, inner_neg_left, Complex.ofReal_neg] at h
  exact h.trans (by congr 1; ring)

/-- At the spatial origin $0 \in \mathbb{T}^d$, the fundamental cosine mode equals $1$. -/
@[simp, grind =]
lemma torusCosMode_zero {d : ℕ} [NeZero d] : torusCosMode (0 : UnitAddTorus (Fin d)) = 1 := by
  simp [torusCosMode, UnitAddTorus.mFourier]

/-- Pointwise bound $\lvert \cos(2\pi x_0) \rvert \le 1$ on $\mathbb{T}^d$. -/
lemma abs_torusCosMode_le_one {d : ℕ} [NeZero d] (x : UnitAddTorus (Fin d)) :
    |torusCosMode x| ≤ 1 := by
  have h1 : ‖UnitAddTorus.mFourier (Pi.single (0 : Fin d) (1 : ℤ)) x‖ = 1 := by
    simp [UnitAddTorus.mFourier]
  exact (Complex.abs_re_le_norm _).trans_eq h1

/-- Pointwise lower bound $-1 \le \cos(2\pi x_0)$ on $\mathbb{T}^d$. -/
lemma neg_one_le_torusCosMode {d : ℕ} [NeZero d] (x : UnitAddTorus (Fin d)) :
    -1 ≤ torusCosMode x :=
  neg_le_of_abs_le (abs_torusCosMode_le_one x)

/-- Pointwise upper bound $\cos(2\pi x_0) \le 1$ on $\mathbb{T}^d$. -/
lemma torusCosMode_le_one {d : ℕ} [NeZero d] (x : UnitAddTorus (Fin d)) :
    torusCosMode x ≤ 1 :=
  le_of_abs_le (abs_torusCosMode_le_one x)

/-- Non-negativity of the modulated spatial density factor $1 + c \cos(2\pi x_0)$ whenever
$\lvert c \rvert \le 1$. -/
lemma one_add_mul_torusCosMode_nonneg {d : ℕ} [NeZero d] {c : ℝ} (hc : |c| ≤ 1)
    (x : UnitAddTorus (Fin d)) :
    0 ≤ 1 + c * torusCosMode x := by
  have hprod : |c * torusCosMode x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hc (abs_torusCosMode_le_one x) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  linarith [neg_le_of_abs_le hprod]

/-- Continuity of the fundamental spatial cosine mode on $\mathbb{T}^d$. -/
@[fun_prop]
lemma continuous_torusCosMode {d : ℕ} [NeZero d] :
    Continuous (torusCosMode : UnitAddTorus (Fin d) → ℝ) :=
  Complex.continuous_re.comp (UnitAddTorus.mFourier (Pi.single (0 : Fin d) (1 : ℤ))).continuous

/-- Integrability of the fundamental spatial cosine mode on $\mathbb{T}^d$. -/
lemma integrable_torusCosMode {d : ℕ} [NeZero d] :
    Integrable (torusCosMode : UnitAddTorus (Fin d) → ℝ) volume :=
  continuous_torusCosMode.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Euler decomposition $\cos(2\pi x_0) = \frac{1}{2}(e_{e_0}(x) + e_{-e_0}(x))$ in $\mathbb{C}$. -/
lemma ofReal_torusCosMode {d : ℕ} [NeZero d] (x : UnitAddTorus (Fin d)) :
    (torusCosMode x : ℂ) =
      2⁻¹ * (UnitAddTorus.mFourier (Pi.single (0 : Fin d) (1 : ℤ)) x +
        UnitAddTorus.mFourier (-Pi.single (0 : Fin d) (1 : ℤ)) x) := by
  rw [torusCosMode, mFourier_neg_eq_conj]
  apply Complex.ext
  · simp; ring
  · simp

/-- The fundamental spatial cosine mode has zero mean over $\mathbb{T}^d$. -/
@[simp]
lemma integral_torusCosMode {d : ℕ} [NeZero d] :
    (∫ x : UnitAddTorus (Fin d), torusCosMode x) = 0 := by
  let e₀ : Fin d → ℤ := Pi.single (0 : Fin d) (1 : ℤ)
  have hne : e₀ ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [e₀] using congr_fun h 0)
  simp_rw [torusCosMode, show (Pi.single (0 : Fin d) (1 : ℤ)) = e₀ from rfl,
    ← Complex.reCLM_apply]
  rw [Complex.reCLM.integral_comp_comm
    ((UnitAddTorus.mFourier e₀).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), integral_mFourier_eq]
  simp [hne]

/-- Smoothness of the lifted spatial cosine mode $u \mapsto \cos(2\pi(x_0 + u)_0)$ on
$\mathbb{R}^d$. -/
lemma contDiff_torusCosMode_add {d : ℕ} [NeZero d] (x₀ : UnitAddTorus (Fin d)) :
    ContDiff ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin d) ↦ torusCosMode (x₀ + toUnitAddTorus u)) := by
  let e₀ : Fin d → ℤ := Pi.single 0 1
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ torusCosMode (x₀ + toUnitAddTorus u)) =
      fun u ↦ (UnitAddTorus.mFourier e₀ x₀ *
        Complex.exp (2 * Real.pi * Complex.I *
          ((inner ℝ (intModeToEuclid e₀) u : ℝ) : ℂ))).re := by
    ext u
    rw [torusCosMode, mFourier_add_eq, mFourier_toUnitAddTorus]
  rw [heq]
  refine Complex.reCLM.contDiff.comp (contDiff_const.mul (Complex.contDiff_exp.comp ?_))
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id))

private lemma not_ae_eq_zero_of_continuous_ne_zero {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure] {f : α → ℝ}
    (hf : Continuous f) (x₀ : α) (hx₀ : f x₀ ≠ 0) :
    ¬ (f =ᵐ[μ] 0) :=
  fun hae ↦ hx₀ (congr_fun
    ((Continuous.ae_eq_iff_eq μ hf (continuous_const (y := (0 : ℝ)))).mp hae) x₀)

/-- The fundamental spatial cosine mode is not almost-everywhere zero on $\mathbb{T}^d$. -/
lemma not_ae_eq_zero_torusCosMode {d : ℕ} [NeZero d] :
    ¬ ((torusCosMode : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] 0) :=
  not_ae_eq_zero_of_continuous_ne_zero continuous_torusCosMode 0 (by simp)

/-- Non-zero spatial cosine perturbation $h_{\mathrm{in}}(x, v) = c \cos(2\pi x_0) \mathcal{M}(v)$
around `standardMaxwellian` on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
noncomputable def mvCosPerturbation (c : ℝ) (x : UnitAddTorus (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c * torusCosMode x * standardMaxwellian 2 v

/-- Pointwise evaluation formula for `mvCosPerturbation`. -/
@[grind =]
lemma mvCosPerturbation_apply (c : ℝ) (x : UnitAddTorus (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    mvCosPerturbation c x v = c * torusCosMode x * standardMaxwellian 2 v :=
  rfl

/-- At zero amplitude $c = 0$, `mvCosPerturbation` vanishes identically. -/
@[simp]
lemma mvCosPerturbation_zero : mvCosPerturbation 0 = 0 := by
  ext x v; simp [mvCosPerturbation_apply]

/-- At the spatial origin $x = 0$, `mvCosPerturbation c 0 v` reduces to $c \mathcal{M}(v)$. -/
@[simp]
lemma mvCosPerturbation_zero_fst (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    mvCosPerturbation c 0 v = c * standardMaxwellian 2 v := by
  simp [mvCosPerturbation_apply]

/-- Scalar multiplication on `mvCosPerturbation` scales the amplitude parameter. -/
lemma smul_mvCosPerturbation (a c : ℝ) :
    a • mvCosPerturbation c = mvCosPerturbation (a * c) := by
  ext x v; simp only [Pi.smul_apply, smul_eq_mul, mvCosPerturbation_apply]; ring

/-- Joint phase-space continuity of `mvCosPerturbation c` on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
@[fun_prop]
lemma continuous_mvCosPerturbation (c : ℝ) :
    Continuous (Function.uncurry (mvCosPerturbation c)) :=
  (continuous_const.mul (continuous_torusCosMode.comp continuous_fst)).mul
    ((contDiff_standardMaxwellian 2).continuous.comp continuous_snd)

/-- For $\lvert c \rvert \le 1$, the perturbed phase-space density
$\mathcal{M}(v) + h_{\mathrm{in}}(x, v)$ associated with `mvCosPerturbation c` is pointwise
non-negative. -/
lemma standardMaxwellian_add_mvCosPerturbation_nonneg {c : ℝ} (hc : |c| ≤ 1)
    (x : UnitAddTorus (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ standardMaxwellian 2 v + mvCosPerturbation c x v := by
  have hM : 0 ≤ standardMaxwellian 2 v := (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
  have hfac := one_add_mul_torusCosMode_nonneg hc x
  rw [mvCosPerturbation_apply]
  nlinarith

/-- Joint phase-space integrability of `mvCosPerturbation c` on $\mathbb{T}^2 \times
\mathbb{R}^2$. -/
lemma integrable_mvCosPerturbation (c : ℝ) :
    Integrable (Function.uncurry (mvCosPerturbation c)) (volume.prod volume) :=
  ((integrable_torusCosMode.const_mul c).mul_prod (integrable_standardMaxwellian 2)).congr
    (.of_forall fun p ↦ by simp [Function.uncurry, mvCosPerturbation_apply])

/-- For $c \ne 0$, `mvCosPerturbation c` is not almost-everywhere zero on
$\mathbb{T}^2 \times \mathbb{R}^2$. -/
lemma not_ae_eq_zero_mvCosPerturbation {c : ℝ} (hc : c ≠ 0) :
    ¬ (Function.uncurry (mvCosPerturbation c) =ᵐ[volume] 0) := by
  have hM0 : 0 < standardMaxwellian 2 0 := globalMaxwellian_pos (u := 0) one_pos one_pos 0
  refine not_ae_eq_zero_of_continuous_ne_zero (continuous_mvCosPerturbation c) (0, 0) ?_
  rw [Function.uncurry_apply_pair, mvCosPerturbation_zero_fst]
  exact mul_ne_zero hc hM0.ne'

/-- The spatial cosine perturbation `mvCosPerturbation c` has zero total mass over
$\mathbb{T}^2 \times \mathbb{R}^2$. -/
@[simp]
lemma integral_mvCosPerturbation (c : ℝ) :
    (∫ p : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2),
      mvCosPerturbation c p.1 p.2) = 0 := by
  simp only [mvCosPerturbation_apply]
  rw [Measure.volume_eq_prod, integral_prod_mul (f := fun x : UnitAddTorus (Fin 2) ↦
    c * torusCosMode x) (g := standardMaxwellian 2), integral_const_mul, integral_torusCosMode,
    mul_zero, zero_mul]

end TorusCosModeAndGevreyModel

/-! ### Section 2: Mixed Fourier Transform and Gevrey–Sobolev Bounds for `mvCosPerturbation` -/

section GevreyPerturbationBounds

/-- Explicit mixed space-velocity Fourier transform of `mvCosPerturbation c`, supported on the
spatial modes $\pm e_0 \in \mathbb{Z}^2$. -/
theorem phaseFourierTransform_mvCosPerturbation (c : ℝ) (k : Fin 2 → ℤ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    phaseFourierTransform (fun x v ↦ (mvCosPerturbation c x v : ℂ)) k η =
      (c : ℂ) * 2⁻¹ *
        ((if k = Pi.single 0 1 then (1 : ℂ) else 0) +
          (if k = -Pi.single 0 1 then (1 : ℂ) else 0)) *
        𝓕 (fun v ↦ (standardMaxwellian 2 v : ℂ)) η := by
  let e₀ : Fin 2 → ℤ := Pi.single 0 1
  rw [phaseFourierTransform_def]
  have h1 : ∀ x : UnitAddTorus (Fin 2),
      (∫ v : EuclideanSpace ℝ (Fin 2), (mvCosPerturbation c x v : ℂ) *
          UnitAddTorus.mFourier (-k) x *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ η v : ℝ) : ℂ))) =
        ((c : ℂ) * (torusCosMode x : ℂ) * UnitAddTorus.mFourier (-k) x) *
          𝓕 (fun v ↦ (standardMaxwellian 2 v : ℂ)) η := fun x ↦ by
    rw [Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only
    rw [mvCosPerturbation_apply, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      real_inner_comm]
    push_cast; ring_nf
  simp_rw [h1, integral_mul_const]
  congr 1
  have h2 : ∀ x : UnitAddTorus (Fin 2),
      (c : ℂ) * (torusCosMode x : ℂ) * UnitAddTorus.mFourier (-k) x =
        (c : ℂ) * 2⁻¹ * (UnitAddTorus.mFourier (e₀ - k) x +
          UnitAddTorus.mFourier (-e₀ - k) x) := fun x ↦ by
    rw [ofReal_torusCosMode, mFourier_sub_mode, mFourier_sub_mode]
    dsimp only [e₀]; ring
  simp_rw [h2, integral_const_mul]
  rw [integral_add
      ((UnitAddTorus.mFourier (e₀ - k)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((UnitAddTorus.mFourier (-e₀ - k)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    integral_mFourier_eq, integral_mFourier_eq]
  have he1 : (e₀ - k = 0) ↔ (k = e₀) := sub_eq_zero.trans eq_comm
  have he2 : (-e₀ - k = 0) ↔ (k = -e₀) := sub_eq_zero.trans eq_comm
  simp only [he1, he2, e₀]

/-- Positive homogeneity of the extended Gevrey–Sobolev norm on `mvCosPerturbation c`. -/
theorem gevreySobolevENorm_mvCosPerturbation (c lam mu nu : ℝ) :
    gevreySobolevENorm lam mu nu (fun x v ↦ (mvCosPerturbation c x v : ℂ)) =
      ENNReal.ofReal |c| *
        gevreySobolevENorm lam mu nu (fun x v ↦ (mvCosPerturbation 1 x v : ℂ)) := by
  rw [gevreySobolevENorm_def, gevreySobolevENorm_def]
  have h1 : ∀ (k : Fin 2 → ℤ) (η : EuclideanSpace ℝ (Fin 2)),
      ‖phaseFourierTransform (fun x v ↦ (mvCosPerturbation c x v : ℂ)) k η‖ ^ 2 =
        |c| ^ 2 *
          ‖phaseFourierTransform (fun x v ↦ (mvCosPerturbation 1 x v : ℂ)) k η‖ ^ 2 := by
    intro k η
    rw [phaseFourierTransform_mvCosPerturbation, phaseFourierTransform_mvCosPerturbation]
    simp only [Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hterm : ∀ k : Fin 2 → ℤ,
      (∫⁻ η : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal
          (‖phaseFourierTransform (fun x v ↦ (mvCosPerturbation c x v : ℂ)) k η‖ ^ 2 *
            Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) *
            (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu)) =
        ENNReal.ofReal (|c| ^ 2) * ∫⁻ η : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal
            (‖phaseFourierTransform (fun x v ↦ (mvCosPerturbation 1 x v : ℂ)) k η‖ ^ 2 *
              Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) *
              (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu) := fun k ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun η ↦ ?_
    rw [h1 k η, ← ENNReal.ofReal_mul (sq_nonneg |c|)]
    congr 1; ring
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg
    (sq_nonneg |c|) (by positivity), ← Real.rpow_natCast |c| 2,
    ← Real.rpow_mul (abs_nonneg c)]
  norm_num

/-- Finiteness of each individual Gevrey–Sobolev spatial-mode integral for `mvCosPerturbation 1`
when $0 \le \nu \le 1$. -/
lemma gevreyModeIntegral_lt_top {lam mu nu : ℝ} (hnu₀ : 0 ≤ nu) (hnu₁ : nu ≤ 1)
    (k : Fin 2 → ℤ) :
    (∫⁻ η : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal
        (‖phaseFourierTransform (fun x v ↦ (mvCosPerturbation 1 x v : ℂ)) k η‖ ^ 2 *
          Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) *
          (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu)) < ⊤ := by
  let K : ℝ := 1 + ‖intModeToEuclid k‖ ^ 2
  have hK : 1 ≤ K := by dsimp [K]; linarith [sq_nonneg ‖intModeToEuclid k‖]
  let M : ℝ := K ^ |mu| * Real.exp (2 * |lam| * (1 + ‖intModeToEuclid k‖) + |lam| ^ 2)
  have hdom : Integrable (fun η : EuclideanSpace ℝ (Fin 2) ↦
      M * ((1 + ‖η‖ ^ 2) ^ |mu| * Real.exp (-(2 * Real.pi ^ 2) * ‖η‖ ^ 2))) volume :=
    (integrable_rpow_norm_rexp_neg_mul_sq (d := 2) (by positivity) |mu|).const_mul M
  refine (lintegral_mono fun η ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt hdom.lintegral_lt_top
  have hfour :
      ‖phaseFourierTransform (fun x v ↦ (mvCosPerturbation 1 x v : ℂ)) k η‖ ^ 2 ≤
      Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2) := by
    rw [phaseFourierTransform_mvCosPerturbation, norm_mul, mul_pow]
    have hF : ‖𝓕 (fun v ↦ (standardMaxwellian 2 v : ℂ)) η‖ ^ 2 =
        Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2) := by
      rw [penrose_fourier_standardMaxwellian,
        show (-2 * (Real.pi : ℂ) ^ 2 * (‖η‖ : ℂ) ^ 2 : ℂ) =
          ((-2 * Real.pi ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul]
      congr 1; ring
    rw [hF]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (pow_le_one₀ (norm_nonneg _) (by split_ifs <;> norm_num))
  have hrpow1 :
      (‖intModeToEuclid k‖ + ‖η‖) ^ nu ≤ 1 + ‖intModeToEuclid k‖ + ‖η‖ := by
    by_cases hle : ‖intModeToEuclid k‖ + ‖η‖ ≤ 1
    · exact (Real.rpow_le_one (by positivity) hle hnu₀).trans
        (by linarith [norm_nonneg (intModeToEuclid k), norm_nonneg η])
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hle)) hnu₁).trans
        (by rw [Real.rpow_one]; linarith)
  have hmu_le : (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu ≤
      K ^ |mu| * (1 + ‖η‖ ^ 2) ^ |mu| := by
    have hb1 : 1 ≤ 1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2 := by
      nlinarith [sq_nonneg ‖intModeToEuclid k‖, sq_nonneg ‖η‖]
    have hb2 : 1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2 ≤ K * (1 + ‖η‖ ^ 2) := by
      dsimp [K]; nlinarith [sq_nonneg ‖intModeToEuclid k‖, sq_nonneg ‖η‖]
    exact (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self mu)).trans
      ((Real.rpow_le_rpow (by positivity) hb2 (abs_nonneg mu)).trans_eq
        (Real.mul_rpow (by positivity) (by positivity)))
  have hexp_le : Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2) *
      Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) ≤
      Real.exp (2 * |lam| * (1 + ‖intModeToEuclid k‖) + |lam| ^ 2) *
        Real.exp (-(2 * Real.pi ^ 2) * ‖η‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hlam : 2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu ≤
        2 * |lam| * (1 + ‖intModeToEuclid k‖ + ‖η‖) := by
      calc 2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu
          ≤ 2 * |lam| * (‖intModeToEuclid k‖ + ‖η‖) ^ nu :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self lam]) (by positivity)
        _ ≤ 2 * |lam| * (1 + ‖intModeToEuclid k‖ + ‖η‖) :=
            mul_le_mul_of_nonneg_left hrpow1 (by positivity)
    have hpi2 : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    nlinarith [sq_nonneg (‖η‖ - |lam|), sq_nonneg ‖η‖]
  calc ‖phaseFourierTransform (fun x v ↦ (mvCosPerturbation 1 x v : ℂ)) k η‖ ^ 2 *
        Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) *
        (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu
      ≤ (Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2) *
          Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu)) *
          (K ^ |mu| * (1 + ‖η‖ ^ 2) ^ |mu|) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfour (by positivity)) hmu_le
          (by positivity) (by positivity)
    _ ≤ (Real.exp (2 * |lam| * (1 + ‖intModeToEuclid k‖) + |lam| ^ 2) *
          Real.exp (-(2 * Real.pi ^ 2) * ‖η‖ ^ 2)) *
          (K ^ |mu| * (1 + ‖η‖ ^ 2) ^ |mu|) :=
        mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = M * ((1 + ‖η‖ ^ 2) ^ |mu| * Real.exp (-(2 * Real.pi ^ 2) * ‖η‖ ^ 2)) := by
        dsimp [M]; ring

/-- For $0 \le \nu \le 1$, the spatial cosine perturbation `mvCosPerturbation c` belongs to the
Gevrey–Sobolev class $\mathcal{F}^{\lambda, \mu; \nu}(\mathbb{T}^2 \times \mathbb{R}^2)$. -/
theorem memGevreySobolev_mvCosPerturbation (c : ℝ) {lam mu nu : ℝ}
    (hnu₀ : 0 ≤ nu) (hnu₁ : nu ≤ 1) :
    MemGevreySobolev lam mu nu (fun x v ↦ (mvCosPerturbation c x v : ℂ)) := by
  have hcx : Continuous (fun x : UnitAddTorus (Fin 2) ↦ (c : ℂ) * (torusCosMode x : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_torusCosMode)
  have hint_x :
      Integrable (fun x : UnitAddTorus (Fin 2) ↦ (c : ℂ) * (torusCosMode x : ℂ)) volume :=
    hcx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_v : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ (standardMaxwellian 2 v : ℂ))
      volume := Complex.ofRealCLM.integrable_comp (integrable_standardMaxwellian 2)
  rw [memGevreySobolev_iff]
  refine ⟨(hint_x.mul_prod hint_v).congr (.of_forall fun p ↦ by
      simp [Function.uncurry, mvCosPerturbation_apply]), ?_⟩
  rw [gevreySobolevENorm_mvCosPerturbation]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [gevreySobolevENorm_def]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  classical
  let s : Finset (Fin 2 → ℤ) := {Pi.single 0 1, -Pi.single 0 1}
  rw [tsum_eq_sum (s := s) fun k hk ↦ ?_]
  · exact ne_of_lt (ENNReal.sum_lt_top.mpr fun k _ ↦
      gevreyModeIntegral_lt_top (lam := lam) (mu := mu) hnu₀ hnu₁ k)
  · simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h0 : ∀ η,
        phaseFourierTransform (fun x v ↦ (mvCosPerturbation 1 x v : ℂ)) k η = 0 := by
      intro η; rw [phaseFourierTransform_mvCosPerturbation]; simp [hk.1, hk.2]
    simp [h0]

/-- Positive homogeneity of the real-valued Gevrey–Sobolev norm on `mvCosPerturbation c`. -/
theorem gevreySobolevNorm_mvCosPerturbation (c lam mu nu : ℝ) :
    gevreySobolevNorm lam mu nu (fun x v ↦ (mvCosPerturbation c x v : ℂ)) =
      |c| * gevreySobolevNorm lam mu nu (fun x v ↦ (mvCosPerturbation 1 x v : ℂ)) := by
  rw [gevreySobolevNorm_def, gevreySobolevENorm_mvCosPerturbation, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), ← gevreySobolevNorm_def]

end GevreyPerturbationBounds

/-! ### Section 3: Coordinate-Derivative Phase-Space Sobolev Norms and Maxwellian Perturbations -/

section PhaseSobolevAndMaxwellianPerturbation

/-- Iterated coordinate partial derivative $\partial_x^\alpha \partial_v^\beta h(x, v)$ on
$\mathbb{T}^d \times \mathbb{R}^d$ for multi-indices $\alpha, \beta : \mathrm{Fin}\, d \to
\mathbb{N}$. -/
noncomputable def phasePartialDeriv {d : ℕ} (α β : Fin d → ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
  Fin.foldr d
    (fun i g ↦ ((fun q : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ ↦
      fun x v ↦ deriv (fun s : ℝ ↦
        q (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v) 0)^[α i]) g)
    (Fin.foldr d
      (fun i g ↦ ((fun q : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ ↦
        fun x v ↦ deriv (fun s : ℝ ↦ q x (v + s • EuclideanSpace.single i 1)) 0)^[β i]) g)
      h)

/-- Definitional unfolding of `phasePartialDeriv` as iterated spatial and velocity coordinate
directional derivatives. -/
lemma phasePartialDeriv_def {d : ℕ} (α β : Fin d → ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phasePartialDeriv α β h =
      Fin.foldr d
        (fun i g ↦ ((fun q : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ ↦
          fun x v ↦ deriv (fun s : ℝ ↦
            q (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v) 0)^[α i]) g)
        (Fin.foldr d
          (fun i g ↦ ((fun q : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ ↦
            fun x v ↦ deriv (fun s : ℝ ↦
              q x (v + s • EuclideanSpace.single i 1)) 0)^[β i]) g)
          h) := rfl

/-- The $(0, 0)$-order partial derivative operator `phasePartialDeriv 0 0` is the identity. -/
@[simp]
lemma phasePartialDeriv_zero_zero {d : ℕ}
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phasePartialDeriv 0 0 h = h := by
  have hfold : ∀ (n : ℕ) (x : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      Fin.foldr n (fun _ g ↦ g) x = x := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => simp [Fin.foldr_succ, ih]
  simp only [phasePartialDeriv, Pi.zero_apply, Function.iterate_zero, id_eq]
  rw [hfold, hfold]

/-- Finite index set $\{(\alpha, \beta) \in \mathbb{N}^d \times \mathbb{N}^d :
\lvert \alpha \rvert + \lvert \beta \rvert \le N\}$ of space-velocity multi-indices of total order
at most $N$. -/
def phaseMultiIndices (d N : ℕ) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1))).filter
    fun p ↦ (∑ i, p.1 i) + (∑ i, p.2 i) ≤ N

/-- Definitional unfolding of `phaseMultiIndices` as the filtered product finset of multi-index
pairs of total order at most $N$. -/
lemma phaseMultiIndices_def (d N : ℕ) :
    phaseMultiIndices d N =
      ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)) ×ˢ
        (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1))).filter
        fun p ↦ (∑ i, p.1 i) + (∑ i, p.2 i) ≤ N := rfl

/-- A pair of multi-indices $(\alpha, \beta)$ belongs to `phaseMultiIndices d N` if and only if
its total order satisfies $\lvert \alpha \rvert + \lvert \beta \rvert \le N$. -/
@[simp, grind =]
lemma mem_phaseMultiIndices {d N : ℕ} {p : (Fin d → ℕ) × (Fin d → ℕ)} :
    p ∈ phaseMultiIndices d N ↔ (∑ i, p.1 i) + (∑ i, p.2 i) ≤ N := by
  simp only [phaseMultiIndices, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro h
  refine ⟨fun i ↦ Nat.lt_succ_of_le ?_, fun i ↦ Nat.lt_succ_of_le ?_⟩
  · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      ((Nat.le_add_right _ _).trans h)
  · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      ((Nat.le_add_left _ _).trans h)

/-- The zero multi-index pair $(0, 0)$ belongs to `phaseMultiIndices d N` for every $N$. -/
lemma zero_mem_phaseMultiIndices (d N : ℕ) :
    ((0 : Fin d → ℕ), (0 : Fin d → ℕ)) ∈ phaseMultiIndices d N := by
  simp [mem_phaseMultiIndices]

/-- Extended Sobolev norm $\sum_{\lvert \alpha \rvert + \lvert \beta \rvert \le N}
\lVert \partial_x^\alpha \partial_v^\beta h \rVert_{L^2(\mathbb{T}^d \times \mathbb{R}^d)}$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def phaseSobolevENorm {d : ℕ} (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∑ p ∈ phaseMultiIndices d N,
    eLpNorm (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume)

/-- Definitional unfolding of `phaseSobolevENorm` as the sum of
$L^2(\mathbb{T}^d \times \mathbb{R}^d)$ extended norms of `phasePartialDeriv` over
`phaseMultiIndices d N`. -/
lemma phaseSobolevENorm_def {d : ℕ} (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseSobolevENorm N h =
      ∑ p ∈ phaseMultiIndices d N,
        eLpNorm (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume) := rfl

/-- Real-valued Sobolev norm $\sum_{\lvert \alpha \rvert + \lvert \beta \rvert \le N}
\lVert \partial_x^\alpha \partial_v^\beta h \rVert_{L^2(\mathbb{T}^d \times \mathbb{R}^d)}$. -/
noncomputable def phaseSobolevNorm {d : ℕ} (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (phaseSobolevENorm N h).toReal

/-- Definitional unfolding of `phaseSobolevNorm` as `(phaseSobolevENorm N h).toReal`. -/
lemma phaseSobolevNorm_def {d : ℕ} (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseSobolevNorm N h = (phaseSobolevENorm N h).toReal := rfl

/-- Non-negativity of the real-valued phase-space Sobolev norm. -/
lemma phaseSobolevNorm_nonneg {d : ℕ} (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ phaseSobolevNorm N h :=
  ENNReal.toReal_nonneg

/-- The $L^2(\mathbb{T}^d \times \mathbb{R}^d)$ norm is bounded above by the extended phase-space
Sobolev norm of any order $N$. -/
lemma eLpNorm_le_phaseSobolevENorm {d : ℕ} (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    eLpNorm (Function.uncurry h) 2 (volume.prod volume) ≤ phaseSobolevENorm N h := by
  have h0 : ((0 : Fin d → ℕ), (0 : Fin d → ℕ)) ∈ phaseMultiIndices d N :=
    zero_mem_phaseMultiIndices d N
  rw [phaseSobolevENorm_def]
  simpa only [phasePartialDeriv_zero_zero] using
    Finset.single_le_sum (f := fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
      eLpNorm (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume))
      (fun _ _ ↦ zero_le) h0

/-- Monotonicity of the extended phase-space Sobolev norm in the derivative order $N$. -/
lemma phaseSobolevENorm_mono {d : ℕ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseSobolevENorm N₁ h ≤ phaseSobolevENorm N₂ h := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ zero_le)
  exact mem_phaseMultiIndices.mpr ((mem_phaseMultiIndices.mp hp).trans hN)

/-- Gaussian-normalized density $f(x, v) = \mathcal{M}(v) + \sqrt{\mathcal{M}(v)} h(x, v)$
associated with a perturbation $h$ around `standardMaxwellian`. -/
noncomputable def maxwellianPerturbation {d : ℕ}
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  standardMaxwellian d v + Real.sqrt (standardMaxwellian d v) * h x v

/-- Pointwise evaluation formula for `maxwellianPerturbation`. -/
@[simp, grind =]
lemma maxwellianPerturbation_apply {d : ℕ}
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    maxwellianPerturbation h x v =
      standardMaxwellian d v + Real.sqrt (standardMaxwellian d v) * h x v :=
  rfl

/-- Explicit Gaussian expression $(2\pi)^{-d/4} e^{-\lVert v \rVert^2 / 4}$ for the square root
of `standardMaxwellian`. -/
lemma sqrt_standardMaxwellian_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (standardMaxwellian d v) =
      (2 * Real.pi) ^ (-(d : ℝ) / 4) * Real.exp (-‖v‖ ^ 2 / 4) := by
  simp only [standardMaxwellian_apply, globalMaxwellian_apply, sub_zero, one_mul, mul_one]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), ← Real.exp_mul]
  congr 1 <;> ring_nf

/-- Strict positivity of $\sqrt{\mathcal{M}(v)}$ on $\mathbb{R}^d$. -/
lemma sqrt_standardMaxwellian_pos {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    0 < Real.sqrt (standardMaxwellian d v) :=
  Real.sqrt_pos.mpr (globalMaxwellian_pos (u := 0) one_pos one_pos v)

/-- Smoothness of the velocity weight $v \mapsto \sqrt{\mathcal{M}(v)}$ on $\mathbb{R}^d$. -/
lemma contDiff_sqrt_standardMaxwellian (d : ℕ) :
    ContDiff ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (standardMaxwellian d v)) := by
  simp_rw [sqrt_standardMaxwellian_eq]
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const 4))

/-- Square-integrability of $v \mapsto \sqrt{\mathcal{M}(v)}$ on $\mathbb{R}^d$. -/
lemma integrable_sq_sqrt_standardMaxwellian (d : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (Real.sqrt (standardMaxwellian d v)) ^ 2)
      volume :=
  (integrable_standardMaxwellian d).congr (.of_forall fun v ↦ by
    exact (Real.sq_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le).symm)

private lemma finFoldr_iterate_const_mul {M α : Type*} [SMul M α] (c : M) :
    ∀ (n : ℕ) (m : Fin n → ℕ) (F : Fin n → α → α),
      (∀ i g, F i (c • g) = c • F i g) → ∀ h : α,
        Fin.foldr n (fun i g ↦ (F i)^[m i] g) (c • h) =
          c • Fin.foldr n (fun i g ↦ (F i)^[m i] g) h := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro m F hF h
    have hit : ∀ (k : ℕ) (T : α → α), (∀ g, T (c • g) = c • T g) →
        ∀ g, T^[k] (c • g) = c • T^[k] g := fun k T hT ↦ by
      induction k with
      | zero => intro g; rfl
      | succ k ihk =>
        intro g; rw [Function.iterate_succ_apply', ihk, hT, Function.iterate_succ_apply']
    simp only [Fin.foldr_succ]
    rw [ih (fun j ↦ m j.succ) (fun j ↦ F j.succ) (fun j ↦ hF j.succ) h,
      hit (m 0) (F 0) (hF 0)]

/-- Iterated coordinate partial differentiation commutes with constant scalar multiplication. -/
@[simp]
lemma phasePartialDeriv_const_mul {d : ℕ} (c : ℝ) (α β : Fin d → ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phasePartialDeriv α β (c • h) = c • phasePartialDeriv α β h := by
  unfold phasePartialDeriv
  rw [finFoldr_iterate_const_mul c d β _ (fun i g ↦ by
      ext x v; simp [Pi.smul_apply, smul_eq_mul, deriv_const_mul_field]),
    finFoldr_iterate_const_mul c d α _ (fun i g ↦ by
      ext x v; simp [Pi.smul_apply, smul_eq_mul, deriv_const_mul_field])]

/-- Every iterated coordinate partial derivative of the zero profile vanishes. -/
@[simp]
lemma phasePartialDeriv_zero {d : ℕ} (α β : Fin d → ℕ) :
    phasePartialDeriv (d := d) α β 0 = 0 := by
  simpa using phasePartialDeriv_const_mul (d := d) 0 α β 0

/-- Positive homogeneity of the extended phase-space Sobolev norm under scalar multiplication. -/
@[simp]
lemma phaseSobolevENorm_const_mul {d N : ℕ} (c : ℝ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseSobolevENorm N (c • h) = ENNReal.ofReal |c| * phaseSobolevENorm N h := by
  unfold phaseSobolevENorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hu : Function.uncurry (phasePartialDeriv p.1 p.2 (c • h)) =
      c • Function.uncurry (phasePartialDeriv p.1 p.2 h) := by
    rw [phasePartialDeriv_const_mul]; ext; rfl
  rw [hu, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]

/-- The extended phase-space Sobolev norm of the zero profile vanishes. -/
@[simp]
lemma phaseSobolevENorm_zero {d N : ℕ} : phaseSobolevENorm (d := d) N 0 = 0 := by
  simpa using phaseSobolevENorm_const_mul (d := d) (N := N) 0 0

/-- Positive homogeneity of the real-valued phase-space Sobolev norm under scalar
multiplication. -/
@[simp]
lemma phaseSobolevNorm_const_mul {d N : ℕ} (c : ℝ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseSobolevNorm N (c • h) = |c| * phaseSobolevNorm N h := by
  simp only [phaseSobolevNorm, phaseSobolevENorm_const_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c)]

/-- The real-valued phase-space Sobolev norm of the zero profile vanishes. -/
@[simp]
lemma phaseSobolevNorm_zero {d N : ℕ} : phaseSobolevNorm (d := d) N 0 = 0 := by
  simp [phaseSobolevNorm]

private lemma poly_gauss_iter (k : ℕ) :
    ∃ P : ℝ[X], ∀ t : ℝ,
      ((fun g : ℝ → ℝ ↦ fun r ↦ deriv (fun s : ℝ ↦ g (r + s)) 0)^[k])
        (fun r ↦ Real.exp (-r ^ 2 / 4)) t =
        P.eval t * Real.exp (-t ^ 2 / 4) := by
  induction k with
  | zero => exact ⟨1, fun t ↦ by simp⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P.derivative - Polynomial.C (1 / 2) * Polynomial.X * P, fun t ↦ ?_⟩
    rw [Function.iterate_succ_apply']
    have hfun : (fun s : ℝ ↦
        ((fun g : ℝ → ℝ ↦ fun r ↦ deriv (fun u ↦ g (r + u)) 0)^[k])
        (fun r ↦ Real.exp (-r ^ 2 / 4)) (t + s)) =
        fun s ↦ P.eval (t + s) * Real.exp (-(t + s) ^ 2 / 4) := by
      ext s; exact hP (t + s)
    rw [hfun]
    have hd1 : HasDerivAt (fun s : ℝ ↦ P.eval (t + s)) (P.derivative.eval t) 0 := by
      have hc := (P.hasDerivAt (t + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)
      simpa [Function.comp_def] using hc
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(t + s) ^ 2 / 4))
        (Real.exp (-t ^ 2 / 4) * (-(t / 2))) 0 := by
      have hq : HasDerivAt (fun s : ℝ ↦ -(t + s) ^ 2 / 4) (-(t / 2)) 0 :=
        (((((hasDerivAt_id (0 : ℝ)).const_add t).pow 2).neg).div_const 4).congr_deriv
          (by simp only [id_eq]; ring)
      simpa [add_zero] using hq.exp
    rw [(hd1.fun_mul hd2).deriv]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    ring_nf

private lemma abs_poly_eval_le (P : ℝ[X]) (t : ℝ) :
    |P.eval t| ≤ (∑ i ∈ P.support, |P.coeff i|) * (1 + t ^ 2) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_pow]
  have ht1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (abs_nonneg t) ht1 i).trans
      (pow_le_pow_right₀ (by nlinarith [sq_nonneg t]) (Polynomial.le_natDegree_of_mem_supp i hi)))
    (abs_nonneg _)

private lemma norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma continuous_poly_gauss_two (P₀ P₁ : ℝ[X]) :
    Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (P₀.eval (v 0) * Real.exp (-(v 0) ^ 2 / 4)) *
        (P₁.eval (v 1) * Real.exp (-(v 1) ^ 2 / 4))) := by
  have hcoord (i : Fin 2) (P : ℝ[X]) :
      Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦
        P.eval (v i) * Real.exp (-(v i) ^ 2 / 4)) :=
    (P.continuous.comp (PiLp.continuous_apply 2 _ i)).mul
      (Real.continuous_exp.comp (((PiLp.continuous_apply 2 _ i).pow 2).neg.div_const 4))
  exact (hcoord 0 P₀).mul (hcoord 1 P₁)

private lemma integrable_sq_poly_gauss_two (P₀ P₁ : ℝ[X]) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      ((P₀.eval (v 0) * Real.exp (-(v 0) ^ 2 / 4)) *
        (P₁.eval (v 1) * Real.exp (-(v 1) ^ 2 / 4))) ^ 2) volume := by
  let M : ℝ := (∑ i ∈ P₀.support, |P₀.coeff i|) * (∑ i ∈ P₁.support, |P₁.coeff i|)
  have hM : 0 ≤ M := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let K : ℕ := 2 * (P₀.natDegree + P₁.natDegree)
  have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      M ^ 2 * ((1 + ‖v‖ ^ 2) ^ (K : ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2))) volume :=
    (integrable_rpow_norm_rexp_neg_mul_sq (d := 2) (by norm_num) (K : ℝ)).const_mul (M ^ 2)
  have hc := (continuous_poly_gauss_two P₀ P₁).pow 2
  refine hdom.mono' hc.aestronglyMeasurable (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_natCast]
  have hnorm : (v 0) ^ 2 + (v 1) ^ 2 = ‖v‖ ^ 2 := (norm_sq_fin_two v).symm
  have hp0 : |P₀.eval (v 0)| ≤
      (∑ i ∈ P₀.support, |P₀.coeff i|) * (1 + ‖v‖ ^ 2) ^ P₀.natDegree :=
    (abs_poly_eval_le P₀ (v 0)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by nlinarith [sq_nonneg (v 0)]) (by linarith [sq_nonneg (v 1)]) _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hp1 : |P₁.eval (v 1)| ≤
      (∑ i ∈ P₁.support, |P₁.coeff i|) * (1 + ‖v‖ ^ 2) ^ P₁.natDegree :=
    (abs_poly_eval_le P₁ (v 1)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by nlinarith [sq_nonneg (v 1)]) (by linarith [sq_nonneg (v 0)]) _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hp01 : |P₀.eval (v 0) * P₁.eval (v 1)| ≤
      M * (1 + ‖v‖ ^ 2) ^ (P₀.natDegree + P₁.natDegree) := by
    rw [abs_mul, pow_add]
    calc |P₀.eval (v 0)| * |P₁.eval (v 1)|
        ≤ ((∑ i ∈ P₀.support, |P₀.coeff i|) * (1 + ‖v‖ ^ 2) ^ P₀.natDegree) *
            ((∑ i ∈ P₁.support, |P₁.coeff i|) * (1 + ‖v‖ ^ 2) ^ P₁.natDegree) :=
          mul_le_mul hp0 hp1 (abs_nonneg _) (by positivity)
      _ = M * ((1 + ‖v‖ ^ 2) ^ P₀.natDegree * (1 + ‖v‖ ^ 2) ^ P₁.natDegree) := by
          dsimp [M]; ring
  have hexp : (Real.exp (-(v 0) ^ 2 / 4) * Real.exp (-(v 1) ^ 2 / 4)) ^ 2 =
      Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; linarith
  calc ((P₀.eval (v 0) * Real.exp (-(v 0) ^ 2 / 4)) *
          (P₁.eval (v 1) * Real.exp (-(v 1) ^ 2 / 4))) ^ 2
      = |P₀.eval (v 0) * P₁.eval (v 1)| ^ 2 *
          (Real.exp (-(v 0) ^ 2 / 4) * Real.exp (-(v 1) ^ 2 / 4)) ^ 2 := by
        rw [sq_abs]; ring
    _ ≤ (M * (1 + ‖v‖ ^ 2) ^ (P₀.natDegree + P₁.natDegree)) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) := by
        rw [hexp]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hp01 2)
          (Real.exp_pos _).le
    _ = M ^ 2 * ((1 + ‖v‖ ^ 2) ^ K * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by
        dsimp [K]; rw [mul_pow, ← pow_mul, mul_comm _ 2]; ring

private lemma torus_fourier_iter (i : Fin 2) (k : ℕ) (z : ℂ) :
    ∃ w : ℂ, ∀ x : UnitAddTorus (Fin 2),
      ((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦
        deriv (fun s : ℝ ↦ q (y + toUnitAddTorus (s • EuclideanSpace.single i 1))) 0)^[k])
        (fun y ↦ (z * UnitAddTorus.mFourier (Pi.single 0 1) y).re) x =
        (w * UnitAddTorus.mFourier (Pi.single 0 1) x).re := by
  induction k generalizing z with
  | zero => exact ⟨z, fun _ ↦ rfl⟩
  | succ k ih =>
    let e₀ : Fin 2 → ℤ := Pi.single 0 1
    let a : ℝ := inner ℝ (intModeToEuclid e₀) (EuclideanSpace.single i 1)
    have hstep : ∀ y : UnitAddTorus (Fin 2),
        deriv (fun s : ℝ ↦ (z * UnitAddTorus.mFourier e₀
          (y + toUnitAddTorus (s • EuclideanSpace.single i 1))).re) 0 =
          ((z * (2 * Real.pi * Complex.I * (a : ℂ))) * UnitAddTorus.mFourier e₀ y).re := by
      intro y
      have heq : (fun s : ℝ ↦ (z * UnitAddTorus.mFourier e₀
          (y + toUnitAddTorus (s • EuclideanSpace.single i 1))).re) =
          fun s : ℝ ↦ Complex.reCLM ((z * UnitAddTorus.mFourier e₀ y) *
            Complex.exp ((2 * Real.pi * Complex.I * (a : ℂ)) * (s : ℂ))) := by
        ext s
        simp only [mFourier_add_eq, mFourier_toUnitAddTorus, inner_smul_right,
          Complex.ofReal_mul, Complex.reCLM_apply, a]
        congr 1; rw [← mul_assoc]; congr 2; ring
      rw [heq]
      have hd1 : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * Complex.I * (a : ℂ)) * (s : ℂ))
          (2 * Real.pi * Complex.I * (a : ℂ)) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
          (2 * Real.pi * Complex.I * (a : ℂ))
      have hd2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hd1.cexp.const_mul (z * UnitAddTorus.mFourier e₀ y))
      simpa [Function.comp_def, mul_assoc, mul_comm (UnitAddTorus.mFourier e₀ y)] using hd2.deriv
    obtain ⟨w, hw⟩ := ih (z * (2 * Real.pi * Complex.I * (a : ℂ)))
    refine ⟨w, fun x ↦ ?_⟩
    rw [Function.iterate_succ_apply]
    convert hw x using 2
    ext y; exact hstep y

private lemma iterate_deriv_mul_left {α β : Type*} (T : (β → ℝ) → (β → ℝ))
    (hT : ∀ (a : ℝ) (g : β → ℝ), T (fun b ↦ a * g b) = fun b ↦ a * T g b)
    (k : ℕ) (φ : α → ℝ) (ψ : β → ℝ) :
    ((fun (q : α → β → ℝ) x v ↦ T (q x) v)^[k]) (fun x v ↦ φ x * ψ v) =
      fun x v ↦ φ x * (T^[k] ψ v) := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    convert ih (T ψ) using 2
    ext x v; exact hT (φ x) ψ ▸ rfl

private lemma iterate_deriv_mul_right {α β : Type*} (S : (α → ℝ) → (α → ℝ))
    (hS : ∀ (a : ℝ) (g : α → ℝ), S (fun x ↦ g x * a) = fun x ↦ S g x * a)
    (k : ℕ) (φ : α → ℝ) (ψ : β → ℝ) :
    ((fun (q : α → β → ℝ) x v ↦ S (fun y ↦ q y v) x)^[k]) (fun x v ↦ φ x * ψ v) =
      fun x v ↦ (S^[k] φ x) * ψ v := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    convert ih (S φ) using 2
    ext x v; exact hS (ψ v) φ ▸ rfl

private lemma vel_coord_iter_two (β₀ β₁ : ℕ) :
    ∃ P₀ P₁ : ℝ[X], ∀ v : EuclideanSpace ℝ (Fin 2),
      ((fun q : EuclideanSpace ℝ (Fin 2) → ℝ ↦ fun w ↦
        deriv (fun s : ℝ ↦ q (w + s • EuclideanSpace.single 0 1)) 0)^[β₀])
        (((fun q : EuclideanSpace ℝ (Fin 2) → ℝ ↦ fun w ↦
          deriv (fun s : ℝ ↦ q (w + s • EuclideanSpace.single 1 1)) 0)^[β₁])
          (fun w ↦ Real.exp (-‖w‖ ^ 2 / 4))) v =
        (P₀.eval (v 0) * Real.exp (-(v 0) ^ 2 / 4)) *
          (P₁.eval (v 1) * Real.exp (-(v 1) ^ 2 / 4)) := by
  obtain ⟨P₀, hP₀⟩ := poly_gauss_iter β₀
  obtain ⟨P₁, hP₁⟩ := poly_gauss_iter β₁
  refine ⟨P₀, P₁, fun v ↦ ?_⟩
  have hsplit : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖w‖ ^ 2 / 4)) =
      fun w ↦ Real.exp (-(w 0) ^ 2 / 4) * Real.exp (-(w 1) ^ 2 / 4) := by
    ext w
    rw [norm_sq_fin_two w, ← Real.exp_add]; congr 1; ring
  have h1 : ∀ (k : ℕ) (g : ℝ → ℝ),
      ((fun q : EuclideanSpace ℝ (Fin 2) → ℝ ↦ fun w ↦
        deriv (fun s : ℝ ↦ q (w + s • EuclideanSpace.single 1 1)) 0)^[k])
        (fun w ↦ Real.exp (-(w 0) ^ 2 / 4) * g (w 1)) =
      fun w ↦ Real.exp (-(w 0) ^ 2 / 4) *
        (((fun h : ℝ → ℝ ↦ fun r ↦ deriv (fun s : ℝ ↦ h (r + s)) 0)^[k]) g
          (w 1)) := by
    intro k
    induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g; rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      convert ih (fun r ↦ deriv (fun s : ℝ ↦ g (r + s)) 0) using 2
      ext w
      have hc0 : ∀ s : ℝ, (w + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = w 0 :=
        fun s ↦ by simp [EuclideanSpace.single]
      have hc1 : ∀ s : ℝ, (w + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = w 1 + s :=
        fun s ↦ by simp [EuclideanSpace.single]
      simp_rw [hc0, hc1, deriv_const_mul_field]
  have h0 : ∀ (k : ℕ) (g : ℝ → ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ w (s : ℝ), c (w + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = c w) →
      ((fun q : EuclideanSpace ℝ (Fin 2) → ℝ ↦ fun w ↦
        deriv (fun s : ℝ ↦ q (w + s • EuclideanSpace.single 0 1)) 0)^[k])
        (fun w ↦ g (w 0) * c w) =
      fun w ↦
        (((fun h : ℝ → ℝ ↦ fun r ↦ deriv (fun s : ℝ ↦ h (r + s)) 0)^[k]) g (w 0)) * c w := by
    intro k
    induction k with
    | zero => intro g c _; rfl
    | succ k ih =>
      intro g c hc
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      convert ih (fun r ↦ deriv (fun s : ℝ ↦ g (r + s)) 0) c hc using 2
      ext w
      have hc0 : ∀ s : ℝ, (w + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = w 0 + s :=
        fun s ↦ by simp [EuclideanSpace.single]
      simp_rw [hc0, hc w, deriv_mul_const_field]
  rw [hsplit, h1 β₁ (fun r ↦ Real.exp (-r ^ 2 / 4)),
    h0 β₀ (fun r ↦ Real.exp (-r ^ 2 / 4)) _ (fun w s ↦ by simp [EuclideanSpace.single])]
  dsimp only
  rw [hP₀ (v 0), hP₁ (v 1)]

private lemma phasePartialDeriv_sep_two (α β : Fin 2 → ℕ)
    (φ : UnitAddTorus (Fin 2) → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    phasePartialDeriv α β (fun x v ↦ φ x * ψ v) =
      fun x v ↦
        (((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦ deriv (fun s : ℝ ↦
            q (y + toUnitAddTorus (s • EuclideanSpace.single 0 1))) 0)^[α 0])
          (((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦ deriv (fun s : ℝ ↦
              q (y + toUnitAddTorus (s • EuclideanSpace.single 1 1))) 0)^[α 1])
            φ) x) *
        (((fun q : EuclideanSpace ℝ (Fin 2) → ℝ ↦ fun w ↦
          deriv (fun s : ℝ ↦ q (w + s • EuclideanSpace.single 0 1)) 0)^[β 0])
          (((fun q : EuclideanSpace ℝ (Fin 2) → ℝ ↦ fun w ↦
            deriv (fun s : ℝ ↦ q (w + s • EuclideanSpace.single 1 1)) 0)^[β 1])
            ψ) v) := by
  unfold phasePartialDeriv
  simp only [Fin.foldr_succ, Fin.foldr_zero, Fin.succ_zero_eq_one]
  let Tv (j : Fin 2) :
      (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q w ↦ deriv (fun s : ℝ ↦ q (w + s • EuclideanSpace.single j 1)) 0
  let Sx (j : Fin 2) : (UnitAddTorus (Fin 2) → ℝ) → UnitAddTorus (Fin 2) → ℝ :=
    fun q y ↦ deriv (fun s : ℝ ↦ q (y + toUnitAddTorus (s • EuclideanSpace.single j 1))) 0
  have hTv (j : Fin 2) (a : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
      Tv j (fun b ↦ a * g b) = fun b ↦ a * Tv j g b := by
    ext; simp [Tv, deriv_const_mul_field]
  have hSx (j : Fin 2) (a : ℝ) (g : UnitAddTorus (Fin 2) → ℝ) :
      Sx j (fun x ↦ g x * a) = fun x ↦ Sx j g x * a := by
    ext; simp [Sx, deriv_mul_const_field]
  rw [iterate_deriv_mul_left (Tv 1) (hTv 1), iterate_deriv_mul_left (Tv 0) (hTv 0),
    iterate_deriv_mul_right (Sx 1) (hSx 1), iterate_deriv_mul_right (Sx 0) (hSx 0)]

end PhaseSobolevAndMaxwellianPerturbation

/-! ### Section 4: Villani–Guo and Stationary Boltzmann Perturbation Witnesses -/

section VillaniGuoPerturbationWitnesses

/-- Non-zero Gaussian-normalized spatial cosine perturbation
$h_0(x, v) = c \cos(2\pi x_0) \sqrt{\mathcal{M}(v)}$ on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
noncomputable def vgCosPerturbation (c : ℝ) (x : UnitAddTorus (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c * torusCosMode x * Real.sqrt (standardMaxwellian 2 v)

/-- Pointwise evaluation formula for `vgCosPerturbation`. -/
@[grind =]
lemma vgCosPerturbation_apply (c : ℝ) (x : UnitAddTorus (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    vgCosPerturbation c x v = c * torusCosMode x * Real.sqrt (standardMaxwellian 2 v) :=
  rfl

/-- At zero amplitude $c = 0$, `vgCosPerturbation` vanishes identically. -/
@[simp]
lemma vgCosPerturbation_zero : vgCosPerturbation 0 = 0 := by
  ext x v; simp [vgCosPerturbation_apply]

/-- At the spatial origin $x = 0$, `vgCosPerturbation c 0 v` reduces to
$c \sqrt{\mathcal{M}(v)}$. -/
@[simp]
lemma vgCosPerturbation_zero_fst (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    vgCosPerturbation c 0 v = c * Real.sqrt (standardMaxwellian 2 v) := by
  simp [vgCosPerturbation_apply]

/-- Scalar multiplication on `vgCosPerturbation` scales the amplitude parameter. -/
lemma smul_vgCosPerturbation (a c : ℝ) :
    a • vgCosPerturbation c = vgCosPerturbation (a * c) := by
  ext x v; simp only [Pi.smul_apply, smul_eq_mul, vgCosPerturbation_apply]; ring

/-- Joint phase-space continuity of `vgCosPerturbation c` on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
@[fun_prop]
lemma continuous_vgCosPerturbation (c : ℝ) :
    Continuous (Function.uncurry (vgCosPerturbation c)) :=
  (continuous_const.mul (continuous_torusCosMode.comp continuous_fst)).mul
    ((contDiff_sqrt_standardMaxwellian 2).continuous.comp continuous_snd)

/-- Smoothness of the lifted Villani–Guo perturbation $(u, v) \mapsto h_0(x_0 + u, v)$ on
$\mathbb{R}^2 \times \mathbb{R}^2$. -/
lemma contDiff_vgCosPerturbation_add (c : ℝ) (x₀ : UnitAddTorus (Fin 2)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      vgCosPerturbation c (x₀ + toUnitAddTorus p.1) p.2) :=
  (contDiff_const.mul ((contDiff_torusCosMode_add x₀).comp contDiff_fst)).mul
    ((contDiff_sqrt_standardMaxwellian 2).comp contDiff_snd)

/-- Total phase-space density $(1 + c \cos(2\pi x_0)) \mathcal{M}(v)$ associated with
`vgCosPerturbation c`. -/
lemma maxwellianPerturbation_vgCosPerturbation (c : ℝ) (x : UnitAddTorus (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    maxwellianPerturbation (vgCosPerturbation c) x v =
      (1 + c * torusCosMode x) * standardMaxwellian 2 v := by
  have hM : 0 ≤ standardMaxwellian 2 v := (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
  simp only [maxwellianPerturbation_apply, vgCosPerturbation_apply]
  calc standardMaxwellian 2 v +
        Real.sqrt (standardMaxwellian 2 v) *
          (c * torusCosMode x * Real.sqrt (standardMaxwellian 2 v))
      = standardMaxwellian 2 v + c * torusCosMode x *
          (Real.sqrt (standardMaxwellian 2 v) * Real.sqrt (standardMaxwellian 2 v)) := by ring
    _ = (1 + c * torusCosMode x) * standardMaxwellian 2 v := by
        rw [Real.mul_self_sqrt hM]; ring

/-- Non-negativity of the total density associated with `vgCosPerturbation c` whenever
$\lvert c \rvert \le 1$. -/
lemma maxwellianPerturbation_vgCosPerturbation_nonneg {c : ℝ} (hc : |c| ≤ 1)
    (x : UnitAddTorus (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ maxwellianPerturbation (vgCosPerturbation c) x v := by
  rw [maxwellianPerturbation_vgCosPerturbation]
  exact mul_nonneg (one_add_mul_torusCosMode_nonneg hc x)
    (globalMaxwellian_pos (u := 0) one_pos one_pos v).le

private lemma integrable_one_add_mul_torusCosMode (c : ℝ) :
    Integrable (fun x : UnitAddTorus (Fin 2) ↦ 1 + c * torusCosMode x) volume :=
  (integrable_const (1 : ℝ)).add (integrable_torusCosMode.const_mul c)

private lemma integral_one_add_mul_torusCosMode (c : ℝ) :
    (∫ x : UnitAddTorus (Fin 2), 1 + c * torusCosMode x) = 1 := by
  rw [integral_add (integrable_const (1 : ℝ)) (integrable_torusCosMode.const_mul c),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_torusCosMode, mul_zero, add_zero]

/-- Joint phase-space integrability of the total density associated with `vgCosPerturbation c`. -/
lemma integrable_maxwellianPerturbation_vgCosPerturbation (c : ℝ) :
    Integrable (Function.uncurry (maxwellianPerturbation (vgCosPerturbation c)))
      (volume.prod volume) :=
  ((integrable_one_add_mul_torusCosMode c).mul_prod (integrable_standardMaxwellian 2)).congr
    (.of_forall fun p ↦ (maxwellianPerturbation_vgCosPerturbation c p.1 p.2).symm)

/-- Unit total mass normalization of the total density associated with `vgCosPerturbation c`. -/
lemma integral_maxwellianPerturbation_vgCosPerturbation (c : ℝ) :
    (∫ p : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2),
      maxwellianPerturbation (vgCosPerturbation c) p.1 p.2) = 1 := by
  simp_rw [maxwellianPerturbation_vgCosPerturbation, Measure.volume_eq_prod]
  rw [integral_prod_mul (f := fun x : UnitAddTorus (Fin 2) ↦ 1 + c * torusCosMode x)
    (g := standardMaxwellian 2), integral_one_add_mul_torusCosMode c,
    integral_standardMaxwellian 2, one_mul]

/-- Joint integrability of the momentum density $v f(x, v)$ associated with
`vgCosPerturbation c`. -/
lemma integrable_smul_maxwellianPerturbation_vgCosPerturbation (c : ℝ) :
    Integrable (fun p : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      maxwellianPerturbation (vgCosPerturbation c) p.1 p.2 • p.2) (volume.prod volume) := by
  have hv_mom : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      standardMaxwellian 2 v • v) volume := by
    refine (integrable_rpow_norm_standardMaxwellian 2 1).mono'
      (((contDiff_standardMaxwellian 2).continuous.smul continuous_id).aestronglyMeasurable)
      (.of_forall fun v ↦ ?_)
    have hM : 0 ≤ standardMaxwellian 2 v := (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
    rw [norm_smul, Real.norm_of_nonneg hM, Real.rpow_one]
    nlinarith [sq_nonneg (‖v‖ - 1)]
  exact ((integrable_one_add_mul_torusCosMode c).smul_prod hv_mom).congr
    (.of_forall fun p ↦ by
      dsimp only
      rw [maxwellianPerturbation_vgCosPerturbation, mul_smul])

/-- Zero total momentum of the density associated with `vgCosPerturbation c`. -/
lemma integral_smul_maxwellianPerturbation_vgCosPerturbation (c : ℝ) :
    (∫ p : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2),
      maxwellianPerturbation (vgCosPerturbation c) p.1 p.2 • p.2) = 0 := by
  simp_rw [maxwellianPerturbation_vgCosPerturbation, mul_smul, Measure.volume_eq_prod]
  rw [integral_prod_smul (f := fun x : UnitAddTorus (Fin 2) ↦ 1 + c * torusCosMode x)
    (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ standardMaxwellian 2 v • v),
    integral_smul_standardMaxwellian 2, smul_zero]

/-- Joint integrability of the kinetic energy density $\lVert v \rVert^2 f(x, v)$ associated with
`vgCosPerturbation c`. -/
lemma integrable_norm_sq_maxwellianPerturbation_vgCosPerturbation (c : ℝ) :
    Integrable (fun p : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.2‖ ^ 2 * maxwellianPerturbation (vgCosPerturbation c) p.1 p.2)
      (volume.prod volume) := by
  have hv_en : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      ‖v‖ ^ 2 * standardMaxwellian 2 v) volume := by
    refine (integrable_rpow_norm_standardMaxwellian 2 1).mono'
      (((continuous_norm.pow 2).mul
        (contDiff_standardMaxwellian 2).continuous).aestronglyMeasurable)
      (.of_forall fun v ↦ ?_)
    have hM : 0 ≤ standardMaxwellian 2 v := (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hM), Real.rpow_one]
    nlinarith
  exact ((integrable_one_add_mul_torusCosMode c).mul_prod hv_en).congr
    (.of_forall fun p ↦ by
      dsimp only
      rw [maxwellianPerturbation_vgCosPerturbation]; ring)

/-- Normalized second velocity moment $\iint \lVert v \rVert^2 f(x, v) \, dx \, dv = 2$ of the
density associated with `vgCosPerturbation c`. -/
lemma integral_norm_sq_maxwellianPerturbation_vgCosPerturbation (c : ℝ) :
    (∫ p : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖p.2‖ ^ 2 * maxwellianPerturbation (vgCosPerturbation c) p.1 p.2) = 2 := by
  have heq : (fun p : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.2‖ ^ 2 * maxwellianPerturbation (vgCosPerturbation c) p.1 p.2) =
      fun p ↦ (1 + c * torusCosMode p.1) * (‖p.2‖ ^ 2 * standardMaxwellian 2 p.2) := by
    ext p; rw [maxwellianPerturbation_vgCosPerturbation]; ring
  rw [heq, Measure.volume_eq_prod, integral_prod_mul
    (f := fun x : UnitAddTorus (Fin 2) ↦ 1 + c * torusCosMode x)
    (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2 * standardMaxwellian 2 v),
    integral_one_add_mul_torusCosMode c, integral_norm_sq_standardMaxwellian 2, one_mul]
  norm_num

/-- For $c \ne 0$, `vgCosPerturbation c` is not almost-everywhere zero on
$\mathbb{T}^2 \times \mathbb{R}^2$. -/
lemma not_ae_eq_zero_vgCosPerturbation {c : ℝ} (hc : c ≠ 0) :
    ¬ (Function.uncurry (vgCosPerturbation c) =ᵐ[volume] 0) :=
  not_ae_eq_zero_of_continuous_ne_zero (continuous_vgCosPerturbation c) (0, 0) <| by
    rw [Function.uncurry_apply_pair, vgCosPerturbation_zero_fst]
    exact mul_ne_zero hc (sqrt_standardMaxwellian_pos (d := 2) 0).ne'

private lemma phaseSobolevENorm_sep_sqrt_maxwellian_lt_top (N : ℕ)
    (φ : UnitAddTorus (Fin 2) → ℝ)
    (hφ : ∀ α₀ α₁ : ℕ, Continuous
      (((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦ deriv (fun s : ℝ ↦
          q (y + toUnitAddTorus (s • EuclideanSpace.single 0 1))) 0)^[α₀])
        (((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦ deriv (fun s : ℝ ↦
            q (y + toUnitAddTorus (s • EuclideanSpace.single 1 1))) 0)^[α₁])
          φ))) :
    phaseSobolevENorm N (fun x v ↦ φ x * Real.sqrt (standardMaxwellian 2 v)) < ⊤ := by
  unfold phaseSobolevENorm
  refine ENNReal.sum_lt_top.mpr fun p _ ↦ ?_
  let κ : ℝ := (2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 4)
  let g₀ : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x v ↦ φ x * Real.exp (-‖v‖ ^ 2 / 4)
  have hsc : (fun x v ↦ φ x * Real.sqrt (standardMaxwellian 2 v)) = κ • g₀ := by
    ext x v
    rw [sqrt_standardMaxwellian_eq]
    simp only [Pi.smul_apply, smul_eq_mul, κ, g₀]
    ring
  rw [hsc]
  have hu : Function.uncurry (phasePartialDeriv p.1 p.2 (κ • g₀)) =
      κ • Function.uncurry (phasePartialDeriv p.1 p.2 g₀) := by
    rw [phasePartialDeriv_const_mul]; ext; rfl
  rw [hu, eLpNorm_const_smul]
  refine ENNReal.mul_lt_top (by simp) ?_
  have hsep := phasePartialDeriv_sep_two p.1 p.2 φ (fun w ↦ Real.exp (-‖w‖ ^ 2 / 4))
  obtain ⟨P₀, P₁, hP⟩ := vel_coord_iter_two (p.2 0) (p.2 1)
  let ψx : UnitAddTorus (Fin 2) → ℝ :=
    ((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦
      deriv (fun s : ℝ ↦ q (y + toUnitAddTorus (s • EuclideanSpace.single 0 1))) 0)^[p.1 0])
      (((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦
        deriv (fun s : ℝ ↦ q (y + toUnitAddTorus (s • EuclideanSpace.single 1 1))) 0)^[p.1 1])
        φ)
  have hcx : Continuous ψx := hφ (p.1 0) (p.1 1)
  have hunc : Function.uncurry (phasePartialDeriv p.1 p.2 g₀) =
      fun z : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ψx z.1 * ((P₀.eval (z.2 0) * Real.exp (-(z.2 0) ^ 2 / 4)) *
          (P₁.eval (z.2 1) * Real.exp (-(z.2 1) ^ 2 / 4))) := by
    ext ⟨x, v⟩; simp only [g₀, ψx, Function.uncurry_apply_pair, hsep, hP v]
  rw [hunc]
  have hcv := continuous_poly_gauss_two P₀ P₁
  have hsq : Integrable (fun z : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (ψx z.1 * ((P₀.eval (z.2 0) * Real.exp (-(z.2 0) ^ 2 / 4)) *
        (P₁.eval (z.2 1) * Real.exp (-(z.2 1) ^ 2 / 4)))) ^ 2) (volume.prod volume) := by
    have hx_sq : Integrable (fun x : UnitAddTorus (Fin 2) ↦ (ψx x) ^ 2) volume :=
      (hcx.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (hx_sq.mul_prod (integrable_sq_poly_gauss_two P₀ P₁)).congr
      (.of_forall fun z ↦ by dsimp only; ring)
  exact ((memLp_two_iff_integrable_sq
    ((hcx.comp continuous_fst).mul (hcv.comp continuous_snd)).aestronglyMeasurable).mpr
      hsq).eLpNorm_lt_top

/-- For every Sobolev order $N \in \mathbb{N}$, the unit-amplitude Villani–Guo perturbation
`vgCosPerturbation 1` has finite $H^N(\mathbb{T}^2 \times \mathbb{R}^2)$ norm. -/
theorem phaseSobolevENorm_vgCosPerturbation_one_lt_top (N : ℕ) :
    phaseSobolevENorm N (vgCosPerturbation 1) < ⊤ := by
  have heq : vgCosPerturbation 1 =
      fun x v ↦ torusCosMode x * Real.sqrt (standardMaxwellian 2 v) := by
    ext x v; simp [vgCosPerturbation_apply]
  rw [heq]
  refine phaseSobolevENorm_sep_sqrt_maxwellian_lt_top N torusCosMode fun α₀ α₁ ↦ ?_
  obtain ⟨w₁, hw₁⟩ := torus_fourier_iter 1 α₁ 1
  obtain ⟨w₀, hw₀⟩ := torus_fourier_iter 0 α₀ w₁
  have htor : (((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦
      deriv (fun s : ℝ ↦ q (y + toUnitAddTorus (s • EuclideanSpace.single 0 1))) 0)^[α₀])
      (((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦
        deriv (fun s : ℝ ↦ q (y + toUnitAddTorus (s • EuclideanSpace.single 1 1))) 0)^[α₁])
        torusCosMode)) = fun x ↦ (w₀ * UnitAddTorus.mFourier (Pi.single 0 1) x).re := by
    ext x
    have hcos : (torusCosMode : UnitAddTorus (Fin 2) → ℝ) =
        fun y ↦ ((1 : ℂ) * UnitAddTorus.mFourier (Pi.single 0 1) y).re := by
      ext y; simp [torusCosMode]
    rw [hcos]
    have hinner : ((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦
        deriv (fun s : ℝ ↦ q (y + toUnitAddTorus (s • EuclideanSpace.single 1 1))) 0)^[α₁])
        (fun y ↦ ((1 : ℂ) * UnitAddTorus.mFourier (Pi.single 0 1) y).re) =
        fun y ↦ (w₁ * UnitAddTorus.mFourier (Pi.single 0 1) y).re := by
      ext y; exact hw₁ y
    rw [hinner, hw₀ x]
  rw [htor]
  exact Complex.continuous_re.comp (continuous_const.mul (UnitAddTorus.mFourier _).continuous)

/-- For every amplitude $c \in \mathbb{R}$ and Sobolev order $N \in \mathbb{N}$,
`vgCosPerturbation c` has finite $H^N(\mathbb{T}^2 \times \mathbb{R}^2)$ norm. -/
theorem phaseSobolevENorm_vgCosPerturbation_lt_top (N : ℕ) (c : ℝ) :
    phaseSobolevENorm N (vgCosPerturbation c) < ⊤ := by
  have hsc : vgCosPerturbation c = c • vgCosPerturbation 1 := by
    rw [smul_vgCosPerturbation, mul_one]
  rw [hsc, phaseSobolevENorm_const_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (phaseSobolevENorm_vgCosPerturbation_one_lt_top N)

/-- Positive homogeneity of the real-valued $H^N$ norm on `vgCosPerturbation c`. -/
lemma phaseSobolevNorm_vgCosPerturbation (N : ℕ) (c : ℝ) :
    phaseSobolevNorm N (vgCosPerturbation c) =
      |c| * phaseSobolevNorm N (vgCosPerturbation 1) := by
  have hsc : vgCosPerturbation c = c • vgCosPerturbation 1 := by
    rw [smul_vgCosPerturbation, mul_one]
  rw [hsc, phaseSobolevNorm_const_mul]

/-- Stationary non-zero Boltzmann perturbation $h(t, x, v) = \sqrt{\mathcal{M}(v)}$ giving
total phase-space distribution $f(t, x, v) = 2 \mathcal{M}(v) > 0$. -/
noncomputable def boltzmannScaledMaxwellianPerturbation (d : ℕ) :
    ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun _ _ v ↦ Real.sqrt (standardMaxwellian d v)

/-- Pointwise evaluation formula for `boltzmannScaledMaxwellianPerturbation`. -/
@[simp, grind =]
lemma boltzmannScaledMaxwellianPerturbation_apply (d : ℕ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    boltzmannScaledMaxwellianPerturbation d t x v = Real.sqrt (standardMaxwellian d v) :=
  rfl

/-- Applying `maxwellianPerturbation` to `boltzmannScaledMaxwellianPerturbation` yields the
density-two global Maxwellian $\mathcal{M}_{2, 0, 1} = 2 \mathcal{M}$. -/
theorem maxwellianPerturbation_boltzmannScaledMaxwellian (d : ℕ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) :
    maxwellianPerturbation (boltzmannScaledMaxwellianPerturbation d t) x =
      globalMaxwellian 2 0 1 := by
  ext v
  have hM : 0 ≤ standardMaxwellian d v := (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
  rw [maxwellianPerturbation_apply, boltzmannScaledMaxwellianPerturbation_apply,
    Real.mul_self_sqrt hM]
  simp only [standardMaxwellian_apply, globalMaxwellian_apply]
  ring

/-- Strict positivity of the total density associated with
`boltzmannScaledMaxwellianPerturbation`. -/
lemma maxwellianPerturbation_boltzmannScaledMaxwellian_pos (d : ℕ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    0 < maxwellianPerturbation (boltzmannScaledMaxwellianPerturbation d t) x v := by
  rw [maxwellianPerturbation_boltzmannScaledMaxwellian]
  exact globalMaxwellian_pos (by norm_num) one_pos 0 v

/-- The Boltzmann collision operator vanishes identically on the density associated with
`boltzmannScaledMaxwellianPerturbation`. -/
theorem boltzmannCollisionOp_boltzmannScaledMaxwellian {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    boltzmannCollisionOp B (maxwellianPerturbation (boltzmannScaledMaxwellianPerturbation d t) x)
      v = 0 := by
  rw [maxwellianPerturbation_boltzmannScaledMaxwellian]
  exact boltzmannCollisionOp_globalMaxwellian B 2 0 1 v

/-- For every dimension $d$ and time $t$, `boltzmannScaledMaxwellianPerturbation d t` is not
almost-everywhere zero on $\mathbb{T}^d \times \mathbb{R}^d$. -/
lemma not_ae_eq_zero_boltzmannScaledMaxwellian (d : ℕ) (t : ℝ) :
    ¬ (Function.uncurry (boltzmannScaledMaxwellianPerturbation d t) =ᵐ[volume] 0) :=
  not_ae_eq_zero_of_continuous_ne_zero
    ((contDiff_sqrt_standardMaxwellian d).continuous.comp continuous_snd) (0, 0) <| by
    rw [Function.uncurry_apply_pair, boltzmannScaledMaxwellianPerturbation_apply]
    exact (sqrt_standardMaxwellian_pos (d := d) 0).ne'

private lemma torus_const_iter (i : Fin 2) (k : ℕ) (c : ℝ) :
    ∃ a : ℝ, ∀ x : UnitAddTorus (Fin 2),
      ((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦
        deriv (fun s : ℝ ↦ q (y + toUnitAddTorus (s • EuclideanSpace.single i 1))) 0)^[k])
        (fun _ ↦ c) x = a := by
  induction k generalizing c with
  | zero => exact ⟨c, fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih 0
    refine ⟨a, fun x ↦ ?_⟩
    rw [Function.iterate_succ_apply]
    convert ha x using 2
    ext y; simp

/-- For every Sobolev order $N \in \mathbb{N}$ and time $t \in \mathbb{R}$, the stationary
Boltzmann perturbation `boltzmannScaledMaxwellianPerturbation 2 t` has finite
$H^N(\mathbb{T}^2 \times \mathbb{R}^2)$ norm. -/
theorem phaseSobolevENorm_boltzmannScaledMaxwellian_lt_top (N : ℕ) (t : ℝ) :
    phaseSobolevENorm N (boltzmannScaledMaxwellianPerturbation 2 t) < ⊤ := by
  have heq : boltzmannScaledMaxwellianPerturbation 2 t =
      fun _ v ↦ (1 : ℝ) * Real.sqrt (standardMaxwellian 2 v) := by
    ext x v; simp [boltzmannScaledMaxwellianPerturbation_apply]
  rw [heq]
  refine phaseSobolevENorm_sep_sqrt_maxwellian_lt_top N (fun _ ↦ (1 : ℝ)) fun α₀ α₁ ↦ ?_
  obtain ⟨a₁, ha₁⟩ := torus_const_iter 1 α₁ 1
  obtain ⟨a₀, ha₀⟩ := torus_const_iter 0 α₀ a₁
  have htor : (((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦
      deriv (fun s : ℝ ↦ q (y + toUnitAddTorus (s • EuclideanSpace.single 0 1))) 0)^[α₀])
      (((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦
        deriv (fun s : ℝ ↦ q (y + toUnitAddTorus (s • EuclideanSpace.single 1 1))) 0)^[α₁])
        (fun _ ↦ (1 : ℝ)))) = fun _ ↦ a₀ := by
    ext x
    have hinner : ((fun q : UnitAddTorus (Fin 2) → ℝ ↦ fun y ↦
        deriv (fun s : ℝ ↦ q (y + toUnitAddTorus (s • EuclideanSpace.single 1 1))) 0)^[α₁])
        (fun _ ↦ (1 : ℝ)) = fun _ ↦ a₁ := by
      ext y; exact ha₁ y
    rw [hinner, ha₀ x]
  rw [htor]
  exact continuous_const

end VillaniGuoPerturbationWitnesses

end MeasureTheory
