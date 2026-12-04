module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import PaperLib.Analysis.Sobolev.PeriodicBox.Schrodinger
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Periodic Cubic Nonlinear Schrödinger Equation on a Square Torus

This module develops the functional-analytic and algebraic setup for the periodic cubic nonlinear
Schrödinger equation (NLS) on the $d$-dimensional square torus $\mathbb{T}_L^d = [0, L]^d$ with
normalized Laplacian $\Delta = \frac{1}{2\pi}(\partial_{x_1}^2 + \cdots + \partial_{x_d}^2)$,
built on the periodic box Sobolev spaces `PeriodicBox.PeriodicBoxSobolev`:

$$
  (i \partial_t - \Delta) u + \alpha |u|^2 u = 0,
$$

equivalently $\partial_t u = i ((-\Delta) u + \alpha |u|^2 u)$.

## Main declarations

* Square torus and rescaled Fourier lattice: `PeriodicNLS.squareSide`,
  `PeriodicNLS.scaledLattice`, `PeriodicNLS.freq_squareSide`, `PeriodicNLS.freqSq_squareSide`,
  `PeriodicNLS.boxChar_squareSide`.
* Normalized Laplacian, $L^{-d/2}$-normalized Fourier transform, and mass density:
  `PeriodicNLS.normalizedNegLaplacian`, `PeriodicNLS.normalizedNegLaplacian_coeff`,
  `PeriodicNLS.torusFourierCoeff`, `PeriodicNLS.torusFourierCoeff_eq_integral_of_boxFourierCoeff`,
  `PeriodicNLS.exists_toL2_torusFourierCoeff`, `PeriodicNLS.massDensity`,
  `PeriodicNLS.massDensity_eq_norm_sq_div`, `PeriodicNLS.massDensity_eq_tsum_torusFourierCoeff`,
  `PeriodicNLS.massDensity_smul_unit`.
* Kinetic timescale and smooth periodic cubic NLS solutions: `PeriodicNLS.kineticTime`,
  `PeriodicNLS.kineticTime_scaling`, `PeriodicNLS.IsSmoothPeriodicNLSSolution`,
  `PeriodicNLS.IsSmoothPeriodicNLSSolution.hasDerivWithinAt_coeff`,
  `PeriodicNLS.IsSmoothPeriodicNLSSolution.massDensity_const`.
* Wick-ordered gauge transformation, interaction-picture profile, 4-wave resonance factor, and
  Wick-ordered cubic support and coefficient: `PeriodicNLS.wickGauge`,
  `PeriodicNLS.IsSmoothPeriodicNLSSolution.hasDerivWithinAt_wickGauge`,
  `PeriodicNLS.interactionProfile`,
  `PeriodicNLS.interactionProfile_eq_torusFourierCoeff_schrodinger`,
  `PeriodicNLS.IsSmoothPeriodicNLSSolution.hasDerivWithinAt_interactionProfile`,
  `PeriodicNLS.resonanceFactor`, `PeriodicNLS.resonanceFactor_eq_two_inner`,
  `PeriodicNLS.wickCoeff`, `PeriodicNLS.WickSupport`, `PeriodicNLS.wickCoeff_ne_zero_iff`,
  `PeriodicNLS.wick_cubic_sum_eq`.
* Exact nonlinear plane-wave family and non-degenerate witnesses: `PeriodicNLS.planeWave`,
  `PeriodicNLS.isSmoothPeriodicNLSSolution_planeWave`,
  `PeriodicNLS.exists_isSmoothPeriodicNLSSolution_3d`,
  `PeriodicNLS.not_isSmoothPeriodicNLSSolution_const_single`.

All proofs use only standard Lean axioms.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

public section

noncomputable section

namespace PeriodicNLS

/-! ### 1. Square Torus and Rescaled Fourier Lattice -/

section Lattice

variable {d : ℕ}

/-- Constant side-length vector `(L, …, L) ∈ ℝ^d` for the square torus `𝕋_L^d = [0, L]^d`. -/
def squareSide (d : ℕ) (L : ℝ) : Fin d → ℝ := fun _ ↦ L

theorem squareSide_def (d : ℕ) (L : ℝ) : squareSide d L = fun _ ↦ L := by rfl

@[simp] theorem squareSide_apply (d : ℕ) (L : ℝ) (j : Fin d) : squareSide d L j = L := by rfl

/-- The volume of the square torus `𝕋_L^d` is `L ^ d` when `0 < L`. -/
theorem boxVol_squareSide (d : ℕ) {L : ℝ} (hL : 0 < L) :
    PeriodicBox.boxVol (squareSide d L) = L ^ d := by
  rw [PeriodicBox.boxVol_eq_prod (L := squareSide d L) (fun _ ↦ hL)]
  simp [squareSide_apply]

/-- The rescaled Fourier lattice embedding `ℤ^d → ℤ_L^d = (L⁻¹ ℤ)^d ⊂ ℝ^d`,
sending `m` to `(m₁ / L, …, m_d / L)`. -/
def scaledLattice (L : ℝ) (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (m j : ℝ) / L)

theorem scaledLattice_def (L : ℝ) (m : Fin d → ℤ) :
    scaledLattice L m = WithLp.toLp 2 (fun j ↦ (m j : ℝ) / L) := by rfl

@[simp] theorem scaledLattice_apply (L : ℝ) (m : Fin d → ℤ) (j : Fin d) :
    scaledLattice L m j = (m j : ℝ) / L := by rfl

@[simp] theorem scaledLattice_zero (L : ℝ) : scaledLattice (d := d) L 0 = 0 := by
  ext j
  simp [scaledLattice_apply]

@[simp] theorem scaledLattice_add (L : ℝ) (m n : Fin d → ℤ) :
    scaledLattice L (m + n) = scaledLattice L m + scaledLattice L n := by
  ext j
  simp [scaledLattice_apply, add_div]

@[simp] theorem scaledLattice_neg (L : ℝ) (m : Fin d → ℤ) :
    scaledLattice L (-m) = -scaledLattice L m := by
  ext j
  simp [scaledLattice_apply, neg_div]

@[simp] theorem scaledLattice_sub (L : ℝ) (m n : Fin d → ℤ) :
    scaledLattice L (m - n) = scaledLattice L m - scaledLattice L n := by
  ext j
  simp [scaledLattice_apply, sub_div]

/-- For `L ≠ 0`, `scaledLattice L` embeds `ℤ^d` injectively into `EuclideanSpace ℝ (Fin d)`. -/
theorem scaledLattice_injective {L : ℝ} (hL : L ≠ 0) :
    Function.Injective (scaledLattice (d := d) L) := by
  intro m n hmn
  ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hmn
  simp only [scaledLattice_apply] at hj
  exact Int.cast_injective ((div_left_inj₀ hL).mp hj)

/-- Squared Euclidean norm of a rescaled lattice vector. -/
theorem norm_sq_scaledLattice (L : ℝ) (m : Fin d → ℤ) :
    ‖scaledLattice L m‖ ^ 2 = ∑ j : Fin d, ((m j : ℝ) / L) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scaledLattice_apply, Real.norm_eq_abs, sq_abs]

/-- Relation between `PeriodicBox.freq` on the square torus and `scaledLattice`. -/
theorem freq_squareSide {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ) (j : Fin d) :
    PeriodicBox.freq (squareSide d L) m j = 2 * Real.pi * scaledLattice L m j := by
  rw [PeriodicBox.freq_of_pos (by simpa [squareSide_apply] using hL), squareSide_apply,
    scaledLattice_apply, mul_div_assoc]

/-- Relation between `PeriodicBox.freqSq` on the square torus and `‖scaledLattice L m‖²`. -/
theorem freqSq_squareSide {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ) :
    PeriodicBox.freqSq (squareSide d L) m = (2 * Real.pi) ^ 2 * ‖scaledLattice L m‖ ^ 2 := by
  rw [PeriodicBox.freqSq_def, norm_sq_scaledLattice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [freq_squareSide hL m j, scaledLattice_apply, mul_pow]

/-- Explicit plane-wave form of `PeriodicBox.boxChar 0 (squareSide d L)`. -/
theorem boxChar_squareSide {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ) (x : Fin d → ℝ) :
    PeriodicBox.boxChar 0 (squareSide d L) m x =
      Complex.exp (Complex.I *
        ((2 * Real.pi * ∑ j : Fin d, scaledLattice L m j * x j : ℝ) : ℂ)) := by
  rw [PeriodicBox.boxChar_def]
  congr 2
  norm_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (fun i : Fin d ↦ squareSide d L i - (0 : Fin d → ℝ) i) = squareSide d L := by
    ext i; simp [squareSide_apply]
  rw [hsub, freq_squareSide hL m j, Pi.zero_apply, sub_zero, mul_assoc]

end Lattice

/-! ### 2. Normalized Laplacian, Space Fourier Transform, and Conserved Mass Density -/

section Operators

variable {d : ℕ}

/-- The normalized negative Laplacian `-(1 / (2π)) (∂₁² + ⋯ + ∂_d²)` acting continuously from
`H^{s+2}(𝕋_L^d)` to `H^s(𝕋_L^d)`. -/
def normalizedNegLaplacian (d : ℕ) (L s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev (squareSide d L) (s + 2) →L[ℂ]
      PeriodicBox.PeriodicBoxSobolev (squareSide d L) s :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ • PeriodicBox.negLaplacian (squareSide d L) s

theorem normalizedNegLaplacian_def (d : ℕ) (L s : ℝ) :
    normalizedNegLaplacian d L s =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ • PeriodicBox.negLaplacian (squareSide d L) s := by rfl

@[simp] theorem normalizedNegLaplacian_apply (d : ℕ) (L s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) (s + 2)) :
    normalizedNegLaplacian d L s u =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ • PeriodicBox.negLaplacian (squareSide d L) s u := by rfl

/-- Exact Fourier multiplier of `normalizedNegLaplacian`: multiplication by `2π |k|²` for
`k ∈ ℤ_L^d`. -/
theorem normalizedNegLaplacian_coeff {L : ℝ} (hL : 0 < L) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) (s + 2)) (m : Fin d → ℤ) :
    (normalizedNegLaplacian d L s u).coeff m =
      ((2 * Real.pi * ‖scaledLattice L m‖ ^ 2 : ℝ) : ℂ) * u.coeff m := by
  rw [normalizedNegLaplacian_apply, PeriodicBox.smul_coeff, PeriodicBox.negLaplacian_coeff,
    freqSq_squareSide hL m, ← mul_assoc]
  congr 1
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  push_cast
  field_simp [hpi]

/-- Action of `normalizedNegLaplacian` on a single Fourier mode. -/
theorem normalizedNegLaplacian_single {L : ℝ} (hL : 0 < L) (s : ℝ)
    (m : Fin d → ℤ) (c : ℂ) :
    normalizedNegLaplacian d L s (PeriodicBox.single (squareSide d L) (s + 2) m c) =
      PeriodicBox.single (squareSide d L) s m
        (((2 * Real.pi * ‖scaledLattice L m‖ ^ 2 : ℝ) : ℂ) * c) := by
  ext k
  rw [normalizedNegLaplacian_coeff hL s, PeriodicBox.single_coeff, PeriodicBox.single_coeff]
  split_ifs with h
  · subst h; rfl
  · simp

/-- The `L^{-d/2}`-normalized torus Fourier transform `û(k) = L^{d/2} u.coeff m`, matching
`L^{-d/2} ∫_{𝕋_L^d} u(x) e^{-2π i k · x} dx`. -/
def torusFourierCoeff {L s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) : ℂ :=
  ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * u.coeff m

theorem torusFourierCoeff_def {L s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) :
    torusFourierCoeff u m = ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * u.coeff m := by rfl

@[simp] theorem torusFourierCoeff_zero {L s : ℝ} (m : Fin d → ℤ) :
    torusFourierCoeff (0 : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) m = 0 := by
  simp [torusFourierCoeff_def]

@[simp] theorem torusFourierCoeff_add {L s : ℝ}
    (u v : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) :
    torusFourierCoeff (u + v) m = torusFourierCoeff u m + torusFourierCoeff v m := by
  simp [torusFourierCoeff_def, mul_add]

@[simp] theorem torusFourierCoeff_sub {L s : ℝ}
    (u v : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) :
    torusFourierCoeff (u - v) m = torusFourierCoeff u m - torusFourierCoeff v m := by
  simp [torusFourierCoeff_def, mul_sub]

@[simp] theorem torusFourierCoeff_neg {L s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) :
    torusFourierCoeff (-u) m = -torusFourierCoeff u m := by
  simp [torusFourierCoeff_def]

@[simp] theorem torusFourierCoeff_smul {L s : ℝ} (c : ℂ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) :
    torusFourierCoeff (c • u) m = c * torusFourierCoeff u m := by
  simp only [torusFourierCoeff_def, PeriodicBox.smul_coeff]
  ring

@[simp] theorem torusFourierCoeff_inclusion {L r s : ℝ} (hrs : r ≤ s)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) :
    torusFourierCoeff (PeriodicBox.inclusion hrs u) m = torusFourierCoeff u m := by
  simp [torusFourierCoeff_def]

@[simp] theorem torusFourierCoeff_single {L s : ℝ} (k m : Fin d → ℤ) (c : ℂ) :
    torusFourierCoeff (PeriodicBox.single (squareSide d L) s k c) m =
      if m = k then ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * c else 0 := by
  rw [torusFourierCoeff_def, PeriodicBox.single_coeff]
  split_ifs <;> simp

private theorem rpow_half_mul_inv_pow {L : ℝ} (hL : 0 < L) (d : ℕ) :
    L ^ ((d : ℝ) / 2) * (L ^ d)⁻¹ = (L ^ ((d : ℝ) / 2))⁻¹ := by
  have hpow : L ^ d = L ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hL, add_halves, Real.rpow_natCast]
  have hpos : L ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  rw [hpow]
  field_simp [hpos]

/-- Integral representation of `torusFourierCoeff` for any function whose box Fourier coefficient
equals `u.coeff m`. -/
theorem torusFourierCoeff_eq_integral_of_boxFourierCoeff {L : ℝ} (hL : 0 < L)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0)
    (f : (Fin d → ℝ) → ℂ) (m : Fin d → ℤ)
    (hf : PeriodicBox.boxFourierCoeff 0 (squareSide d L) f m = u.coeff m) :
    torusFourierCoeff u m =
      ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ∫ x in PeriodicBox.boxDomain 0 (squareSide d L),
          f x * starRingEnd ℂ (PeriodicBox.boxChar 0 (squareSide d L) m x) := by
  have hsub : (fun i : Fin d ↦ squareSide d L i - (0 : Fin d → ℝ) i) = squareSide d L := by
    ext i; simp [squareSide_apply]
  rw [torusFourierCoeff_def, ← hf, PeriodicBox.boxFourierCoeff_def, hsub,
    boxVol_squareSide d hL, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, rpow_half_mul_inv_pow hL d, Complex.ofReal_inv]

private theorem exists_toL2_aux {L : ℝ} (hL : 0 < L)
    (L' : Fin d → ℝ) (hEq : L' = fun j ↦ squareSide d L j - (0 : Fin d → ℝ) j)
    (u : PeriodicBox.PeriodicBoxSobolev L' 0) :
    ∃ f : Lp ℂ 2 (volume.restrict (PeriodicBox.boxDomain 0 (squareSide d L))),
      ‖f‖ = ‖u‖ ∧
      ∀ m : Fin d → ℤ, PeriodicBox.boxFourierCoeff 0 (squareSide d L) f m = u.coeff m := by
  subst hEq
  have hab : ∀ j : Fin d, (0 : Fin d → ℝ) j < squareSide d L j := fun _ ↦ hL
  refine ⟨PeriodicBox.toL2 0 (squareSide d L) hab u, PeriodicBox.norm_toL2 0 _ hab u, ?_⟩
  intro m
  exact PeriodicBox.boxFourierCoeff_toL2 0 (squareSide d L) hab u m

/-- Every `u ∈ L²(𝕋_L^d)` has an `Lp ℂ 2` representative on `(0, L)^d` of equal norm whose
`L^{-d/2}`-normalized Fourier integrals equal `torusFourierCoeff u m`. -/
theorem exists_toL2_torusFourierCoeff {L : ℝ} (hL : 0 < L)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0) :
    ∃ f : Lp ℂ 2 (volume.restrict (PeriodicBox.boxDomain 0 (squareSide d L))),
      ‖f‖ = ‖u‖ ∧
      ∀ m : Fin d → ℤ,
        torusFourierCoeff u m =
          ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
            ∫ x in PeriodicBox.boxDomain 0 (squareSide d L),
              f x * starRingEnd ℂ (PeriodicBox.boxChar 0 (squareSide d L) m x) := by
  have hEq : squareSide d L = fun j : Fin d ↦ squareSide d L j - (0 : Fin d → ℝ) j := by
    ext j; simp [squareSide_apply]
  obtain ⟨f, hfnorm, hfcoeff⟩ := exists_toL2_aux hL (squareSide d L) hEq u
  refine ⟨f, hfnorm, fun m ↦ torusFourierCoeff_eq_integral_of_boxFourierCoeff hL u f m (hfcoeff m)⟩

/-- Conserved mass density `M(u) = L^{-d} ∫_{𝕋_L^d} |u(x)|² dx = ∑_m |u.coeff m|²`. -/
def massDensity {L : ℝ} (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0) : ℝ :=
  ∑' m : Fin d → ℤ, ‖u.coeff m‖ ^ 2

theorem massDensity_def {L : ℝ} (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0) :
    massDensity u = ∑' m : Fin d → ℤ, ‖u.coeff m‖ ^ 2 := by rfl

theorem massDensity_nonneg {L : ℝ} (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0) :
    0 ≤ massDensity u :=
  tsum_nonneg fun _ ↦ sq_nonneg _

@[simp] theorem massDensity_zero {L : ℝ} :
    massDensity (0 : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0) = 0 := by
  simp [massDensity_def]

/-- For `0 < L`, `massDensity u = ‖u‖² / L^d`. -/
theorem massDensity_eq_norm_sq_div {L : ℝ} (hL : 0 < L)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0) :
    massDensity u = ‖u‖ ^ 2 / L ^ d := by
  have hnorm := PeriodicBox.norm_sq_eq_tsum u
  rw [boxVol_squareSide d hL] at hnorm
  simp only [Real.rpow_zero, one_mul] at hnorm
  rw [hnorm, massDensity_def, mul_div_cancel_left₀ _ (pow_pos hL d).ne']

/-- Expression of `massDensity` in terms of `torusFourierCoeff`:
`M(u) = L^{-d} ∑_m |û(m/L)|²`. -/
theorem massDensity_eq_tsum_torusFourierCoeff {L : ℝ} (hL : 0 < L)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0) :
    massDensity u = (L ^ d)⁻¹ * ∑' m : Fin d → ℤ, ‖torusFourierCoeff u m‖ ^ 2 := by
  have hsq : (L ^ ((d : ℝ) / 2)) ^ 2 = L ^ d := by
    rw [sq, ← Real.rpow_add hL, add_halves, Real.rpow_natCast]
  have hterm : ∀ m, ‖torusFourierCoeff u m‖ ^ 2 = L ^ d * ‖u.coeff m‖ ^ 2 := fun m ↦ by
    rw [torusFourierCoeff_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), mul_pow, hsq]
  simp_rw [hterm, tsum_mul_left]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hL d).ne', one_mul, massDensity_def]

/-- Scaling behavior of `massDensity` under scalar multiplication. -/
theorem massDensity_smul {L : ℝ} (c : ℂ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0) :
    massDensity (c • u) = ‖c‖ ^ 2 * massDensity u := by
  simp only [massDensity_def, PeriodicBox.smul_coeff, norm_mul, mul_pow, tsum_mul_left]

/-- Unit-modulus phase rotations preserve `massDensity`. -/
theorem massDensity_smul_unit {L : ℝ} {c : ℂ} (hc : ‖c‖ = 1)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0) :
    massDensity (c • u) = massDensity u := by
  rw [massDensity_smul, hc, one_pow, one_mul]

/-- Mass density of a single Fourier mode. -/
@[simp] theorem massDensity_single (L : ℝ) (m : Fin d → ℤ) (c : ℂ) :
    massDensity (PeriodicBox.single (squareSide d L) 0 m c) = ‖c‖ ^ 2 := by
  rw [massDensity_def, tsum_eq_single m]
  · simp [PeriodicBox.single_coeff]
  · intro k hk
    simp [PeriodicBox.single_coeff, hk]

end Operators

/-! ### 3. Kinetic Timescale and Smooth Periodic Cubic NLS Solutions -/

section Equation

variable {d : ℕ}

/-- The kinetic (Van Hove) timescale `T_kin = (2 α²)⁻¹`. -/
def kineticTime (α : ℝ) : ℝ := (2 * α ^ 2)⁻¹

theorem kineticTime_def (α : ℝ) : kineticTime α = (2 * α ^ 2)⁻¹ := by rfl

theorem kineticTime_pos {α : ℝ} (hα : α ≠ 0) : 0 < kineticTime α := by
  rw [kineticTime_def]
  positivity

/-- Under weak-coupling scaling `α = L^{-γ}` (`L > 0`), `T_kin(L^{-γ}) = L^{2γ} / 2`. -/
theorem kineticTime_scaling {L : ℝ} (hL : 0 < L) (γ : ℝ) :
    kineticTime (L ^ (-γ)) = L ^ (2 * γ) / 2 := by
  rw [kineticTime_def, sq, ← Real.rpow_add hL, ← neg_add, ← two_mul, mul_inv,
    ← Real.rpow_neg hL.le, neg_neg, div_eq_mul_inv, mul_comm]

/-- A smooth solution family `u : ∀ s, ℝ → H^s(𝕋_L^d)` to the periodic cubic NLS equation
`(i ∂_t - Δ) u + α |u|² u = 0` on `[0, T]` with initial datum `u₀`, equivalently
`∂_t u = i ((-Δ) u + α |u|² u)`. -/
def IsSmoothPeriodicNLSSolution (L α T : ℝ)
    (u₀ : ∀ s : ℝ, PeriodicBox.PeriodicBoxSobolev (squareSide d L) s)
    (u : ∀ s : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) : Prop :=
  (∀ (r s : ℝ) (hrs : r ≤ s) (t : ℝ), PeriodicBox.inclusion hrs (u s t) = u r t) ∧
  (∀ s : ℝ, u s 0 = u₀ s) ∧
  (∀ (s : ℝ) (hs : (d : ℝ) / 2 < s) (t : ℝ), t ∈ Set.Icc 0 T →
    HasDerivWithinAt (u s)
      (Complex.I • (normalizedNegLaplacian d L s (u (s + 2) t) +
        (α : ℂ) • PeriodicBox.cubic hs (u s t)))
      (Set.Icc 0 T) t)

theorem isSmoothPeriodicNLSSolution_def (L α T : ℝ)
    (u₀ : ∀ s : ℝ, PeriodicBox.PeriodicBoxSobolev (squareSide d L) s)
    (u : ∀ s : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) :
    IsSmoothPeriodicNLSSolution L α T u₀ u ↔
      (∀ (r s : ℝ) (hrs : r ≤ s) (t : ℝ), PeriodicBox.inclusion hrs (u s t) = u r t) ∧
      (∀ s : ℝ, u s 0 = u₀ s) ∧
      (∀ (s : ℝ) (hs : (d : ℝ) / 2 < s) (t : ℝ), t ∈ Set.Icc 0 T →
        HasDerivWithinAt (u s)
          (Complex.I • (normalizedNegLaplacian d L s (u (s + 2) t) +
            (α : ℂ) • PeriodicBox.cubic hs (u s t)))
          (Set.Icc 0 T) t) := by rfl

namespace IsSmoothPeriodicNLSSolution

variable {L α T : ℝ}
variable {u₀ : ∀ s : ℝ, PeriodicBox.PeriodicBoxSobolev (squareSide d L) s}
variable {u : ∀ s : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev (squareSide d L) s}

theorem inclusion_eq (h : IsSmoothPeriodicNLSSolution L α T u₀ u) {r s : ℝ} (hrs : r ≤ s)
    (t : ℝ) : PeriodicBox.inclusion hrs (u s t) = u r t :=
  h.1 r s hrs t

theorem init_eq (h : IsSmoothPeriodicNLSSolution L α T u₀ u) (s : ℝ) : u s 0 = u₀ s :=
  h.2.1 s

theorem hasDerivWithinAt (h : IsSmoothPeriodicNLSSolution L α T u₀ u) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (u s)
      (Complex.I • (normalizedNegLaplacian d L s (u (s + 2) t) +
        (α : ℂ) • PeriodicBox.cubic hs (u s t)))
      (Set.Icc 0 T) t :=
  h.2.2 s hs t ht

/-- Fourier coefficients of a smooth solution family are independent of the Sobolev index `s`. -/
theorem coeff_eq (h : IsSmoothPeriodicNLSSolution L α T u₀ u) (r s : ℝ) (t : ℝ)
    (m : Fin d → ℤ) : (u r t).coeff m = (u s t).coeff m := by
  rcases le_total r s with hrs | hsr
  · rw [← h.inclusion_eq hrs t, PeriodicBox.inclusion_coeff]
  · rw [← h.inclusion_eq hsr t, PeriodicBox.inclusion_coeff]

/-- Modal ODE satisfied by each Fourier coefficient of a smooth periodic cubic NLS solution. -/
theorem hasDerivWithinAt_coeff (h : IsSmoothPeriodicNLSSolution L α T u₀ u)
    (hL : 0 < L) {s : ℝ} (hs : (d : ℝ) / 2 < s) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (m : Fin d → ℤ) :
    HasDerivWithinAt (fun τ ↦ (u s τ).coeff m)
      (Complex.I * (((2 * Real.pi * ‖scaledLattice L m‖ ^ 2 : ℝ) : ℂ) * (u s t).coeff m +
        (α : ℂ) * (PeriodicBox.cubic hs (u s t)).coeff m))
      (Set.Icc 0 T) t := by
  have hd := ((PeriodicBox.coeffCLM (squareSide d L) s m).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivWithinAt t (h.hasDerivWithinAt hs ht)
  have hfun : (⇑((PeriodicBox.coeffCLM (squareSide d L) s m).restrictScalars ℝ) ∘ u s) =
      fun τ ↦ (u s τ).coeff m :=
    funext fun τ ↦ PeriodicBox.coeffCLM_apply _ _ _ _
  rw [hfun] at hd
  convert hd using 1
  change _ = PeriodicBox.coeffCLM (squareSide d L) s m _
  rw [PeriodicBox.coeffCLM_apply, PeriodicBox.smul_coeff, PeriodicBox.add_coeff,
    normalizedNegLaplacian_coeff hL s, PeriodicBox.smul_coeff, h.coeff_eq (s + 2) s t m]

/-- Modal ODE for the `L^{-d/2}`-normalized space Fourier transform `torusFourierCoeff`. -/
theorem hasDerivWithinAt_torusFourierCoeff (h : IsSmoothPeriodicNLSSolution L α T u₀ u)
    (hL : 0 < L) {s : ℝ} (hs : (d : ℝ) / 2 < s) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (m : Fin d → ℤ) :
    HasDerivWithinAt (fun τ ↦ torusFourierCoeff (u s τ) m)
      (Complex.I * (((2 * Real.pi * ‖scaledLattice L m‖ ^ 2 : ℝ) : ℂ) *
          torusFourierCoeff (u s t) m +
        (α : ℂ) * torusFourierCoeff (PeriodicBox.cubic hs (u s t)) m))
      (Set.Icc 0 T) t := by
  have hfun : (fun τ ↦ torusFourierCoeff (u s τ) m) =
      fun τ ↦ ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (u s τ).coeff m :=
    funext fun _ ↦ torusFourierCoeff_def _ _
  rw [hfun]
  have hd := (h.hasDerivWithinAt_coeff hL hs ht m).const_mul ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ)
  convert hd using 1
  simp only [torusFourierCoeff_def]
  ring

private theorem im_inner_normalizedNegLaplacian_eq_zero {L : ℝ} (hL : 0 < L) {s : ℝ}
    (h0s : 0 ≤ s) (u0 : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0)
    (u2 : PeriodicBox.PeriodicBoxSobolev (squareSide d L) (s + 2))
    (hc : ∀ m, u2.coeff m = u0.coeff m) :
    (⟪u0, PeriodicBox.inclusion h0s (normalizedNegLaplacian d L s u2)⟫_ℂ).im = 0 := by
  have hsum := PeriodicBox.hasSum_inner u0
    (PeriodicBox.inclusion h0s (normalizedNegLaplacian d L s u2))
  have him := Complex.imCLM.hasSum hsum
  have hzero : (fun m : Fin d → ℤ ↦ Complex.imCLM
      (((PeriodicBox.boxVol (squareSide d L) *
          (1 + PeriodicBox.freqSq (squareSide d L) m) ^ (0 : ℝ) : ℝ) : ℂ) *
        starRingEnd ℂ (u0.coeff m) *
        (PeriodicBox.inclusion h0s (normalizedNegLaplacian d L s u2)).coeff m)) = 0 := by
    ext m
    simp only [Complex.imCLM_apply, Pi.zero_apply, PeriodicBox.inclusion_coeff,
      normalizedNegLaplacian_coeff hL s, hc m, Real.rpow_zero, mul_one]
    have hreal :
        ((PeriodicBox.boxVol (squareSide d L) : ℝ) : ℂ) * starRingEnd ℂ (u0.coeff m) *
            (((2 * Real.pi * ‖scaledLattice L m‖ ^ 2 : ℝ) : ℂ) * u0.coeff m) =
          (((PeriodicBox.boxVol (squareSide d L) *
            (2 * Real.pi * ‖scaledLattice L m‖ ^ 2) * ‖u0.coeff m‖ ^ 2 : ℝ) : ℂ)) := by
      have hcc : starRingEnd ℂ (u0.coeff m) * u0.coeff m = ((‖u0.coeff m‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        ((PeriodicBox.boxVol (squareSide d L) : ℝ) : ℂ) * starRingEnd ℂ (u0.coeff m) *
            (((2 * Real.pi * ‖scaledLattice L m‖ ^ 2 : ℝ) : ℂ) * u0.coeff m) =
            ((PeriodicBox.boxVol (squareSide d L) : ℝ) : ℂ) *
              ((2 * Real.pi * ‖scaledLattice L m‖ ^ 2 : ℝ) : ℂ) *
              (starRingEnd ℂ (u0.coeff m) * u0.coeff m) := by ring
        _ = ((PeriodicBox.boxVol (squareSide d L) : ℝ) : ℂ) *
              ((2 * Real.pi * ‖scaledLattice L m‖ ^ 2 : ℝ) : ℂ) *
              ((‖u0.coeff m‖ ^ 2 : ℝ) : ℂ) := by rw [hcc]
        _ = (((PeriodicBox.boxVol (squareSide d L) *
              (2 * Real.pi * ‖scaledLattice L m‖ ^ 2) * ‖u0.coeff m‖ ^ 2 : ℝ) : ℂ)) := by
          push_cast; ring
    rw [hreal, Complex.ofReal_im]
  rw [hzero] at him
  exact him.unique hasSum_zero

private theorem im_inner_cubic_eq_zero_aux {L : ℝ} (hL : 0 < L)
    (L' : Fin d → ℝ) (hEq : L' = fun j ↦ squareSide d L j - (0 : Fin d → ℝ) j)
    {s : ℝ} (hs : (d : ℝ) / 2 < s) (u : PeriodicBox.PeriodicBoxSobolev L' s) :
    (⟪PeriodicBox.inclusion (PeriodicBox.nonneg_of_div_two_lt hs) u,
      PeriodicBox.inclusion (PeriodicBox.nonneg_of_div_two_lt hs)
        (PeriodicBox.cubic hs u)⟫_ℂ).im = 0 := by
  subst hEq
  have hab : ∀ j : Fin d, (0 : Fin d → ℝ) j < squareSide d L j := fun _ ↦ hL
  rw [← PeriodicBox.inner_toL2 0 (squareSide d L) hab, L2.inner_def]
  have hae : (fun x ↦ inner ℂ
      ((PeriodicBox.toL2 0 (squareSide d L) hab
        (PeriodicBox.inclusion (PeriodicBox.nonneg_of_div_two_lt hs) u)) x)
      ((PeriodicBox.toL2 0 (squareSide d L) hab
        (PeriodicBox.inclusion (PeriodicBox.nonneg_of_div_two_lt hs)
          (PeriodicBox.cubic hs u))) x)) =ᵐ[
      volume.restrict (PeriodicBox.boxDomain 0 (squareSide d L))]
      (fun x ↦ (((‖PeriodicBox.eval 0 (squareSide d L) u x‖ ^ 4 : ℝ) : ℂ))) := by
    filter_upwards [PeriodicBox.toL2_inclusion_ae_eq_eval 0 (squareSide d L) hab hs u,
      PeriodicBox.toL2_inclusion_ae_eq_eval 0 (squareSide d L) hab hs
        (PeriodicBox.cubic hs u)] with x h1 h2
    rw [h1, h2, PeriodicBox.eval_cubic 0 (squareSide d L) hs u x, RCLike.inner_apply]
    set z := PeriodicBox.eval 0 (squareSide d L) u x
    have hzz : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      ((‖z‖ ^ 2 : ℝ) : ℂ) * z * starRingEnd ℂ z =
          ((‖z‖ ^ 2 : ℝ) : ℂ) * (z * starRingEnd ℂ z) := by ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
      _ = ((‖z‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
  rw [integral_congr_ae hae]
  have hre :
      (∫ a in PeriodicBox.boxDomain 0 (squareSide d L),
          ((‖PeriodicBox.eval 0 (squareSide d L) u a‖ ^ 4 : ℝ) : ℂ)) =
        ((∫ a in PeriodicBox.boxDomain 0 (squareSide d L),
          ‖PeriodicBox.eval 0 (squareSide d L) u a‖ ^ 4 : ℝ) : ℂ) :=
    integral_ofReal
  rw [hre, Complex.ofReal_im]

private theorem im_inner_cubic_eq_zero {L : ℝ} (hL : 0 < L) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) :
    (⟪PeriodicBox.inclusion (PeriodicBox.nonneg_of_div_two_lt hs) u,
      PeriodicBox.inclusion (PeriodicBox.nonneg_of_div_two_lt hs)
        (PeriodicBox.cubic hs u)⟫_ℂ).im = 0 := by
  have hEq : squareSide d L = fun j : Fin d ↦ squareSide d L j - (0 : Fin d → ℝ) j := by
    ext j; simp [squareSide_apply]
  exact im_inner_cubic_eq_zero_aux hL (squareSide d L) hEq hs u

private theorem hasDerivWithinAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f : ℝ → E} {f' : E} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' S t) :
    HasDerivWithinAt (fun r ↦ ‖f r‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) S t := by
  let B : E × E → ℝ := fun p ↦ (⟪p.1, p.2⟫_ℂ).re
  have hB : IsBoundedBilinearMap ℝ B :=
    { add_left := fun x₁ x₂ y ↦ by simp [B, inner_add_left]
      smul_left := fun r x y ↦ by
        change (⟪r • x, y⟫_ℂ).re = r * (⟪x, y⟫_ℂ).re
        rw [← algebraMap_smul ℂ r x, inner_smul_left]
        simp [Complex.mul_re]
      add_right := fun x y₁ y₂ ↦ by simp [B, inner_add_right]
      smul_right := fun r x y ↦ by
        change (⟪x, r • y⟫_ℂ).re = r * (⟪x, y⟫_ℂ).re
        rw [← algebraMap_smul ℂ r y, inner_smul_right]
        simp [Complex.mul_re]
      bound := ⟨1, zero_lt_one, fun x y ↦ by
        simpa [B, one_mul] using (Complex.abs_re_le_norm ⟪x, y⟫_ℂ).trans (norm_inner_le_norm x y)⟩ }
  have hfd := (hB.hasFDerivAt (f t, f t)).comp_hasFDerivWithinAt t
    (hf.hasFDerivWithinAt.prodMk hf.hasFDerivWithinAt)
  have hd := hfd.hasDerivWithinAt
  have hfun : (B ∘ fun r ↦ (f r, f r)) = fun r ↦ ‖f r‖ ^ 2 :=
    funext fun r ↦ by
      simp [B, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [hfun] at hd
  convert hd using 1
  have hsym : (⟪f', f t⟫_ℂ).re = (⟪f t, f'⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, IsBoundedBilinearMap.deriv_apply,
    B, hsym]
  ring

/-- Conservation of `L²` mass density `M(u(t)) = M(u₀)` along any smooth periodic cubic NLS
solution on `[0, T]`. -/
theorem massDensity_const (h : IsSmoothPeriodicNLSSolution L α T u₀ u)
    (hL : 0 < L) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    massDensity (u 0 t) = massDensity (u₀ 0) := by
  set s : ℝ := (d : ℝ) / 2 + 1
  have hs : (d : ℝ) / 2 < s := by simp [s]
  have h0s : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs
  have hderiv_sq : ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ ‖u 0 r‖ ^ 2) 0 (Set.Icc 0 T) τ := by
    intro τ hτ
    have hd_u0 : HasDerivWithinAt (u 0)
        (PeriodicBox.inclusion h0s
          (Complex.I • (normalizedNegLaplacian d L s (u (s + 2) τ) +
            (α : ℂ) • PeriodicBox.cubic hs (u s τ))))
        (Set.Icc 0 T) τ := by
      have hd := ((PeriodicBox.inclusion h0s).restrictScalars ℝ).hasFDerivAt
        |>.comp_hasDerivWithinAt τ (h.hasDerivWithinAt hs hτ)
      have hfun : (⇑((PeriodicBox.inclusion h0s).restrictScalars ℝ) ∘ u s) = u 0 :=
        funext fun r ↦ h.inclusion_eq h0s r
      rwa [hfun] at hd
    have hd_norm := hasDerivWithinAt_norm_sq_complex hd_u0
    convert hd_norm using 1
    set w := normalizedNegLaplacian d L s (u (s + 2) τ) +
      (α : ℂ) • PeriodicBox.cubic hs (u s τ)
    have him_lin : (⟪u 0 τ,
        PeriodicBox.inclusion h0s (normalizedNegLaplacian d L s (u (s + 2) τ))⟫_ℂ).im = 0 :=
      im_inner_normalizedNegLaplacian_eq_zero hL h0s (u 0 τ) (u (s + 2) τ)
        (fun m ↦ h.coeff_eq (s + 2) 0 τ m)
    have him_cub : (⟪u 0 τ,
        PeriodicBox.inclusion h0s (PeriodicBox.cubic hs (u s τ))⟫_ℂ).im = 0 := by
      rw [← h.inclusion_eq h0s τ]
      exact im_inner_cubic_eq_zero hL hs (u s τ)
    have him_w : (⟪u 0 τ, PeriodicBox.inclusion h0s w⟫_ℂ).im = 0 := by
      simp only [w, map_add, map_smul, inner_add_right, inner_smul_right,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        him_lin, him_cub, mul_zero, zero_mul, add_zero]
    have hre : (⟪u 0 τ, PeriodicBox.inclusion h0s (Complex.I • w)⟫_ℂ).re = 0 := by
      rw [map_smul, inner_smul_right, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, him_w, neg_zero]
    rw [hre, mul_zero]
  have hconst : ‖u 0 t‖ ^ 2 = ‖u 0 0‖ ^ 2 := by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0]
    · refine (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
        (fun τ hτ ↦ (hderiv_sq τ hτ).differentiableWithinAt) (fun τ hτ ↦ ?_) ht ⟨le_rfl, hT⟩
      rw [(hderiv_sq τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hTpos τ hτ)]
      simp
  rw [massDensity_eq_norm_sq_div hL, hconst, h.init_eq 0, ← massDensity_eq_norm_sq_div hL]

end IsSmoothPeriodicNLSSolution

end Equation

/-! ### 4. Wick-Ordered Gauge, Interaction Profile, Resonance Factor, and Wick Support -/

section WickAndResonance

variable {d : ℕ}

/-- The Wick-ordered phase gauge transformation `v(t) = e^{-2 i α M t} u(t)`. -/
def wickGauge {L s : ℝ} (α M t : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) :
    PeriodicBox.PeriodicBoxSobolev (squareSide d L) s :=
  Complex.exp (-2 * Complex.I * ((α * M * t : ℝ) : ℂ)) • u

theorem wickGauge_def {L s : ℝ} (α M t : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) :
    wickGauge α M t u = Complex.exp (-2 * Complex.I * ((α * M * t : ℝ) : ℂ)) • u := by rfl

@[simp] theorem wickGauge_zero {L s : ℝ} (α M : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) :
    wickGauge α M 0 u = u := by
  simp [wickGauge_def]

@[simp] theorem wickGauge_coeff {L s : ℝ} (α M t : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) :
    (wickGauge α M t u).coeff m =
      Complex.exp (-2 * Complex.I * ((α * M * t : ℝ) : ℂ)) * u.coeff m := by
  rw [wickGauge_def, PeriodicBox.smul_coeff]

private theorem norm_exp_neg_two_I (r : ℝ) :
    ‖Complex.exp (-2 * Complex.I * (r : ℂ))‖ = 1 := by
  have h : -2 * Complex.I * (r : ℂ) = (((-(2 * r) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The Wick gauge transformation is an isometry on `H^s(𝕋_L^d)`. -/
theorem norm_wickGauge {L s : ℝ} (α M t : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) :
    ‖wickGauge α M t u‖ = ‖u‖ := by
  rw [wickGauge_def, norm_smul, norm_exp_neg_two_I, one_mul]

/-- The Wick gauge transformation preserves mass density. -/
theorem massDensity_wickGauge {L : ℝ} (α M t : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) 0) :
    massDensity (wickGauge α M t u) = massDensity u :=
  massDensity_smul_unit (norm_exp_neg_two_I _) u

theorem wickGauge_inclusion {L r s : ℝ} (hrs : r ≤ s) (α M t : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) :
    PeriodicBox.inclusion hrs (wickGauge α M t u) =
      wickGauge α M t (PeriodicBox.inclusion hrs u) := by
  rw [wickGauge_def, wickGauge_def, map_smul]

theorem normalizedNegLaplacian_wickGauge (d : ℕ) (L s α M t : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) (s + 2)) :
    normalizedNegLaplacian d L s (wickGauge α M t u) =
      wickGauge α M t (normalizedNegLaplacian d L s u) := by
  rw [wickGauge_def, wickGauge_def, map_smul]

/-- The cubic nonlinearity `|u|² u` is covariant under global phase rotations `wickGauge`. -/
theorem cubic_wickGauge {L s : ℝ} (hs : (d : ℝ) / 2 < s) (α M t : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) :
    PeriodicBox.cubic hs (wickGauge α M t u) = wickGauge α M t (PeriodicBox.cubic hs u) := by
  set z := Complex.exp (-2 * Complex.I * ((α * M * t : ℝ) : ℂ))
  have hz : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_neg_two_I, one_pow,
      Complex.ofReal_one]
  rw [wickGauge_def, wickGauge_def, PeriodicBox.cubic_def, PeriodicBox.cubic_def,
    PeriodicBox.conj_smul, PeriodicBox.smul_mul, PeriodicBox.mul_smul, PeriodicBox.smul_mul,
    PeriodicBox.mul_smul, PeriodicBox.smul_mul, smul_smul, smul_smul]
  congr 1
  calc
    z * z * starRingEnd ℂ z = z * (z * starRingEnd ℂ z) := mul_assoc _ _ _
    _ = z * 1 := by rw [hz]
    _ = z := mul_one z

/-- Exact Wick-ordered PDE satisfied by `v(t) = wickGauge α M t (u t)`:
`(i ∂_t - Δ) v + α (|v|² v - 2 M v) = 0`. -/
theorem IsSmoothPeriodicNLSSolution.hasDerivWithinAt_wickGauge
    {L α T : ℝ}
    {u₀ : ∀ s : ℝ, PeriodicBox.PeriodicBoxSobolev (squareSide d L) s}
    {u : ∀ s : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev (squareSide d L) s}
    (h : IsSmoothPeriodicNLSSolution L α T u₀ u) (M : ℝ) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ wickGauge α M τ (u s τ))
      (Complex.I • (normalizedNegLaplacian d L s (wickGauge α M t (u (s + 2) t)) +
        (α : ℂ) • (PeriodicBox.cubic hs (wickGauge α M t (u s t)) -
          ((2 * M : ℝ) : ℂ) • wickGauge α M t (u s t))))
      (Set.Icc 0 T) t := by
  let φ : ℝ → ℂ := fun τ ↦ Complex.exp (-2 * Complex.I * ((α * M * τ : ℝ) : ℂ))
  have hφ : HasDerivAt φ
      (Complex.exp (-2 * Complex.I * ((α * M * t : ℝ) : ℂ)) *
        (-2 * Complex.I * ((α * M : ℝ) : ℂ))) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * Complex.I * ((α * M * τ : ℝ) : ℂ))
        (-2 * Complex.I * ((α * M : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ ((α * M : ℝ) : ℂ) * (τ : ℂ))
          (((α * M : ℝ) : ℂ) * 1) t :=
        (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul ((α * M : ℝ) : ℂ)
      have h2 := h1.const_mul (-2 * Complex.I)
      convert h2 using 1
      · ext τ; push_cast; ring
      · ring
    exact hlin.cexp
  have hfun : (fun τ ↦ wickGauge α M τ (u s τ)) = φ • u s :=
    funext fun τ ↦ wickGauge_def α M τ (u s τ)
  rw [hfun]
  have hsmul := hφ.hasDerivWithinAt.smul (h.hasDerivWithinAt hs ht)
  convert hsmul using 1
  rw [normalizedNegLaplacian_wickGauge, cubic_wickGauge hs]
  ext k
  simp only [PeriodicBox.add_coeff, PeriodicBox.sub_coeff, PeriodicBox.smul_coeff,
    wickGauge_coeff, φ]
  push_cast
  ring

/-- The interaction-picture Fourier profile on the kinetic timescale:
`a_m(t) = exp(-i π δ L^{2γ} |m / L|² t) v̂(m / L)`. -/
def interactionProfile {L s : ℝ} (δ γ t : ℝ)
    (v : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((Real.pi * δ * L ^ (2 * γ) * ‖scaledLattice L m‖ ^ 2 * t : ℝ) : ℂ)) *
    torusFourierCoeff v m

theorem interactionProfile_def {L s : ℝ} (δ γ t : ℝ)
    (v : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) :
    interactionProfile δ γ t v m =
      Complex.exp (-Complex.I *
          ((Real.pi * δ * L ^ (2 * γ) * ‖scaledLattice L m‖ ^ 2 * t : ℝ) : ℂ)) *
        torusFourierCoeff v m := by rfl

@[simp] theorem interactionProfile_zero {L s : ℝ} (δ γ : ℝ)
    (v : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) :
    interactionProfile δ γ 0 v m = torusFourierCoeff v m := by
  simp [interactionProfile_def]

theorem norm_interactionProfile {L s : ℝ} (δ γ t : ℝ)
    (v : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) :
    ‖interactionProfile δ γ t v m‖ = ‖torusFourierCoeff v m‖ := by
  rw [interactionProfile_def, norm_mul]
  have harg :
      -Complex.I * ((Real.pi * δ * L ^ (2 * γ) * ‖scaledLattice L m‖ ^ 2 * t : ℝ) : ℂ) =
        (((-(Real.pi * δ * L ^ (2 * γ) * ‖scaledLattice L m‖ ^ 2 * t) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Exact link between `interactionProfile` and the unitary free Schrödinger group
`PeriodicBox.schrodinger` at rescaled time `(4π)⁻¹ δ L^{2γ} t`. -/
theorem interactionProfile_eq_torusFourierCoeff_schrodinger {L s : ℝ} (hL : 0 < L)
    (δ γ t : ℝ) (v : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s) (m : Fin d → ℤ) :
    interactionProfile δ γ t v m =
      torusFourierCoeff
        (PeriodicBox.schrodinger (squareSide d L) s
          ((4 * Real.pi)⁻¹ * δ * L ^ (2 * γ) * t) v) m := by
  rw [interactionProfile_def, torusFourierCoeff_def, torusFourierCoeff_def,
    PeriodicBox.schrodinger_coeff, PeriodicBox.schrodingerPhase_def,
    freqSq_squareSide hL m]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hreal :
      (4 * Real.pi)⁻¹ * δ * L ^ (2 * γ) * t * ((2 * Real.pi) ^ 2 * ‖scaledLattice L m‖ ^ 2) =
        Real.pi * δ * L ^ (2 * γ) * ‖scaledLattice L m‖ ^ 2 * t := by
    field_simp [hpi]
    ring
  rw [hreal]
  ring

/-- Exact interaction-picture ODE showing complete cancellation of the linear dispersion term
for the Wick-ordered solution `v(τ) = wickGauge α M τ (u τ)` evaluated at the rescaled kinetic
time `τ(t) = (1/2) δ L^{2γ} t`. -/
theorem IsSmoothPeriodicNLSSolution.hasDerivWithinAt_interactionProfile
    {L α T : ℝ}
    {u₀ : ∀ s : ℝ, PeriodicBox.PeriodicBoxSobolev (squareSide d L) s}
    {u : ∀ s : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev (squareSide d L) s}
    (h : IsSmoothPeriodicNLSSolution L α T u₀ u) (hL : 0 < L)
    {δ γ M : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : (d : ℝ) / 2 < s) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (2 * T / (δ * L ^ (2 * γ)))) (m : Fin d → ℤ) :
    let c : ℝ := δ * L ^ (2 * γ) / 2
    let v : ℝ → PeriodicBox.PeriodicBoxSobolev (squareSide d L) s :=
      fun r ↦ wickGauge α M (c * r) (u s (c * r))
    HasDerivWithinAt (fun r ↦ interactionProfile δ γ r (v r) m)
      (Complex.I * (((α * c : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((Real.pi * δ * L ^ (2 * γ) * ‖scaledLattice L m‖ ^ 2 * t : ℝ) : ℂ)) *
        (torusFourierCoeff (PeriodicBox.cubic hs (v t)) m -
          ((2 * M : ℝ) : ℂ) * torusFourierCoeff (v t) m)))
      (Set.Icc 0 (2 * T / (δ * L ^ (2 * γ)))) t := by
  intro c v
  have hc_pos : 0 < c := by
    dsimp [c]
    have hpow : 0 < L ^ (2 * γ) := Real.rpow_pos_of_pos hL _
    positivity
  have hmaps : Set.MapsTo (fun r : ℝ ↦ c * r)
      (Set.Icc 0 (2 * T / (δ * L ^ (2 * γ)))) (Set.Icc 0 T) := by
    intro r hr
    refine ⟨mul_nonneg hc_pos.le hr.1, ?_⟩
    have hmul : c * (2 * T / (δ * L ^ (2 * γ))) = T := by
      have hden : δ * L ^ (2 * γ) ≠ 0 :=
        mul_ne_zero hδ.ne' (Real.rpow_pos_of_pos hL _).ne'
      dsimp [c]
      field_simp [hden]
    calc
      c * r ≤ c * (2 * T / (δ * L ^ (2 * γ))) := mul_le_mul_of_nonneg_left hr.2 hc_pos.le
      _ = T := hmul
  have hct : c * t ∈ Set.Icc 0 T := hmaps ht
  have hv_ode := h.hasDerivWithinAt_wickGauge M hs hct
  have hv_comp : HasDerivWithinAt v
      (c • (Complex.I • (normalizedNegLaplacian d L s (wickGauge α M (c * t) (u (s + 2) (c * t))) +
        (α : ℂ) • (PeriodicBox.cubic hs (v t) - ((2 * M : ℝ) : ℂ) • v t))))
      (Set.Icc 0 (2 * T / (δ * L ^ (2 * γ)))) t := by
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ c * r) c
        (Set.Icc 0 (2 * T / (δ * L ^ (2 * γ)))) t := by
      simpa using (hasDerivAt_id t).const_mul c |>.hasDerivWithinAt
    exact hv_ode.scomp t hlin hmaps
  have hcoeff := ((PeriodicBox.coeffCLM (squareSide d L) s m).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivWithinAt t hv_comp
  have hfun_coeff :
      (⇑((PeriodicBox.coeffCLM (squareSide d L) s m).restrictScalars ℝ) ∘ v) =
        fun r ↦ (v r).coeff m :=
    funext fun r ↦ PeriodicBox.coeffCLM_apply _ _ _ _
  rw [hfun_coeff] at hcoeff
  have htorus : HasDerivWithinAt (fun r ↦ torusFourierCoeff (v r) m)
      (((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        PeriodicBox.coeffCLM (squareSide d L) s m
          (c • (Complex.I • (normalizedNegLaplacian d L s
              (wickGauge α M (c * t) (u (s + 2) (c * t))) +
            (α : ℂ) • (PeriodicBox.cubic hs (v t) - ((2 * M : ℝ) : ℂ) • v t)))))
      (Set.Icc 0 (2 * T / (δ * L ^ (2 * γ)))) t := by
    have hfun : (fun r ↦ torusFourierCoeff (v r) m) =
        fun r ↦ ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (v r).coeff m :=
      funext fun _ ↦ torusFourierCoeff_def _ _
    rw [hfun]
    exact hcoeff.const_mul ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ)
  let ω : ℝ := Real.pi * δ * L ^ (2 * γ) * ‖scaledLattice L m‖ ^ 2
  have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-Complex.I * ((ω * r : ℝ) : ℂ)))
      (Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) * (-Complex.I * (ω : ℂ))) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -Complex.I * ((ω * r : ℝ) : ℂ))
        (-Complex.I * (ω : ℂ)) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (ω : ℂ) * (r : ℂ)) ((ω : ℂ) * 1) t :=
        (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul (ω : ℂ)
      have h2 := h1.const_mul (-Complex.I)
      convert h2 using 1
      · ext r; push_cast; ring
      · ring
    exact hlin.cexp
  have hfun_int : (fun r ↦ interactionProfile δ γ r (v r) m) =
      fun r ↦ Complex.exp (-Complex.I * ((ω * r : ℝ) : ℂ)) * torusFourierCoeff (v r) m := by
    ext r; exact interactionProfile_def δ γ r (v r) m
  rw [hfun_int]
  have hprod := hexp.hasDerivWithinAt.mul htorus
  convert hprod using 1
  have hvc : (wickGauge α M (c * t) (u (s + 2) (c * t))).coeff m = (v t).coeff m := by
    simp only [v, wickGauge_coeff, h.coeff_eq (s + 2) s (c * t) m]
  rw [PeriodicBox.coeffCLM_apply, PeriodicBox.real_smul_coeff, PeriodicBox.smul_coeff,
    PeriodicBox.add_coeff, normalizedNegLaplacian_coeff hL s, hvc, PeriodicBox.smul_coeff,
    PeriodicBox.sub_coeff, PeriodicBox.smul_coeff]
  simp only [torusFourierCoeff_def, ω, c]
  push_cast
  ring

/-- The 4-wave nonlinear Schrödinger resonance factor
`Ω(k₁, k₂, k₃, k) = |k₁|² - |k₂|² + |k₃|² - |k|²`. -/
def resonanceFactor (k₁ k₂ k₃ k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖k₁‖ ^ 2 - ‖k₂‖ ^ 2 + ‖k₃‖ ^ 2 - ‖k‖ ^ 2

theorem resonanceFactor_def (k₁ k₂ k₃ k : EuclideanSpace ℝ (Fin d)) :
    resonanceFactor k₁ k₂ k₃ k = ‖k₁‖ ^ 2 - ‖k₂‖ ^ 2 + ‖k₃‖ ^ 2 - ‖k‖ ^ 2 := by rfl

theorem resonanceFactor_swap13 (k₁ k₂ k₃ k : EuclideanSpace ℝ (Fin d)) :
    resonanceFactor k₃ k₂ k₁ k = resonanceFactor k₁ k₂ k₃ k := by
  simp only [resonanceFactor_def]; ring

/-- Exact inner-product factorization of the 4-wave resonance factor under momentum conservation
`k₁ - k₂ + k₃ = k`: `Ω(k₁, k₂, k₃, k) = 2 ⟨k₁ - k, k - k₃⟩`. -/
theorem resonanceFactor_eq_two_inner {k₁ k₂ k₃ k : EuclideanSpace ℝ (Fin d)}
    (hk : k₁ - k₂ + k₃ = k) :
    resonanceFactor k₁ k₂ k₃ k = 2 * ⟪k₁ - k, k - k₃⟫_ℝ := by
  have hk₂ : k₂ = k₁ + k₃ - k := by
    have h1 : k₁ - k₂ + k₃ + k₂ = k + k₂ := congrArg (· + k₂) hk
    have h2 : k₁ + k₃ = k + k₂ := by abel_nf at h1 ⊢; exact h1
    rw [h2]; abel
  have h1 : k₁ = k + (k₁ - k) := by abel
  have h3 : k₃ = k - (k - k₃) := by abel
  have h2 : k₂ = k + ((k₁ - k) - (k - k₃)) := by rw [hk₂]; abel
  rw [resonanceFactor_def]
  have hn1 : ‖k₁‖ ^ 2 = ‖k‖ ^ 2 + 2 * ⟪k, k₁ - k⟫_ℝ + ‖k₁ - k‖ ^ 2 := by
    conv_lhs => rw [h1]
    rw [norm_add_sq_real]
  have hn3 : ‖k₃‖ ^ 2 = ‖k‖ ^ 2 - 2 * ⟪k, k - k₃⟫_ℝ + ‖k - k₃‖ ^ 2 := by
    conv_lhs => rw [h3]
    rw [norm_sub_sq_real]
  have hn2 : ‖k₂‖ ^ 2 =
      ‖k‖ ^ 2 + 2 * ⟪k, k₁ - k⟫_ℝ - 2 * ⟪k, k - k₃⟫_ℝ +
        (‖k₁ - k‖ ^ 2 - 2 * ⟪k₁ - k, k - k₃⟫_ℝ + ‖k - k₃‖ ^ 2) := by
    conv_lhs => rw [h2]
    rw [norm_add_sq_real, inner_sub_right, norm_sub_sq_real]
    ring
  linarith

theorem resonanceFactor_eq_zero_of_eq_left {k₁ k₂ k₃ k : EuclideanSpace ℝ (Fin d)}
    (hk : k₁ - k₂ + k₃ = k) (h : k₁ = k) : resonanceFactor k₁ k₂ k₃ k = 0 := by
  rw [resonanceFactor_eq_two_inner hk, h, sub_self, inner_zero_left, mul_zero]

theorem resonanceFactor_eq_zero_of_eq_right {k₁ k₂ k₃ k : EuclideanSpace ℝ (Fin d)}
    (hk : k₁ - k₂ + k₃ = k) (h : k₃ = k) : resonanceFactor k₁ k₂ k₃ k = 0 := by
  rw [resonanceFactor_eq_two_inner hk, h, sub_self, inner_zero_right, mul_zero]

/-- Product of four interaction-picture oscillating phases collapses to
`exp(i θ Ω(k₁, k₂, k₃, k))`. -/
theorem exp_resonanceFactor (θ : ℝ) (k₁ k₂ k₃ k : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (Complex.I * ((θ * ‖k₁‖ ^ 2 : ℝ) : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * ((θ * ‖k₂‖ ^ 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((θ * ‖k₃‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((θ * ‖k‖ ^ 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((θ * resonanceFactor k₁ k₂ k₃ k : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, resonanceFactor_def]
  congr 1
  push_cast
  ring

/-- The Wick-ordered cubic coefficient `ε_{k₁ k₂ k₃}`: `+1` when `k₂ ∉ {k₁, k₃}`, `-1` when
`k₁ = k₂ = k₃`, and `0` on the two off-diagonal pairings. -/
def wickCoeff {α : Type*} [DecidableEq α] (k₁ k₂ k₃ : α) : ℤ :=
  if k₂ ≠ k₁ ∧ k₂ ≠ k₃ then 1 else if k₁ = k₂ ∧ k₂ = k₃ then -1 else 0

theorem wickCoeff_def {α : Type*} [DecidableEq α] (k₁ k₂ k₃ : α) :
    wickCoeff k₁ k₂ k₃ =
      if k₂ ≠ k₁ ∧ k₂ ≠ k₃ then 1 else if k₁ = k₂ ∧ k₂ = k₃ then -1 else 0 := by rfl

/-- The Wick-ordered support predicate `𝔖`: triples `(k₁, k₂, k₃)` that are either genuinely
non-paired (`k₂ ≠ k₁ ∧ k₂ ≠ k₃`) or completely diagonal (`k₁ = k₂ = k₃`). -/
def WickSupport {α : Type*} (k₁ k₂ k₃ : α) : Prop :=
  (k₂ ≠ k₁ ∧ k₂ ≠ k₃) ∨ (k₁ = k₂ ∧ k₂ = k₃)

theorem wickSupport_def {α : Type*} (k₁ k₂ k₃ : α) :
    WickSupport k₁ k₂ k₃ ↔ (k₂ ≠ k₁ ∧ k₂ ≠ k₃) ∨ (k₁ = k₂ ∧ k₂ = k₃) := by rfl

theorem wickCoeff_of_ne {α : Type*} [DecidableEq α] {k₁ k₂ k₃ : α}
    (h₁ : k₂ ≠ k₁) (h₃ : k₂ ≠ k₃) : wickCoeff k₁ k₂ k₃ = 1 := by
  simp [wickCoeff_def, h₁, h₃]

theorem wickCoeff_of_all_eq {α : Type*} [DecidableEq α] {k₁ k₂ k₃ : α}
    (h₁ : k₁ = k₂) (h₃ : k₂ = k₃) : wickCoeff k₁ k₂ k₃ = -1 := by
  simp [wickCoeff_def, h₁, h₃]

theorem wickCoeff_of_eq_left_ne_right {α : Type*} [DecidableEq α] {k₁ k₂ k₃ : α}
    (h₁ : k₂ = k₁) (h₃ : k₂ ≠ k₃) : wickCoeff k₁ k₂ k₃ = 0 := by
  subst h₁
  simp [wickCoeff_def, h₃]

theorem wickCoeff_of_ne_left_eq_right {α : Type*} [DecidableEq α] {k₁ k₂ k₃ : α}
    (h₁ : k₂ ≠ k₁) (h₃ : k₂ = k₃) : wickCoeff k₁ k₂ k₃ = 0 := by
  subst h₃
  simp [wickCoeff_def, Ne.symm h₁]

/-- Exact characterization of the support of `wickCoeff`. -/
theorem wickCoeff_ne_zero_iff {α : Type*} [DecidableEq α] (k₁ k₂ k₃ : α) :
    wickCoeff k₁ k₂ k₃ ≠ 0 ↔ WickSupport k₁ k₂ k₃ := by
  rw [wickCoeff_def, wickSupport_def]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ one_ne_zero⟩
  · exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ by decide⟩
  · constructor
    · intro h; exact (h rfl).elim
    · rintro (h | h)
      · exact (h1 h).elim
      · exact (h2 h).elim

/-- Symmetry of `wickCoeff` under swapping the first and third arguments. -/
theorem wickCoeff_swap13 {α : Type*} [DecidableEq α] (k₁ k₂ k₃ : α) :
    wickCoeff k₃ k₂ k₁ = wickCoeff k₁ k₂ k₃ := by
  rw [wickCoeff_def, wickCoeff_def]
  by_cases h1 : k₂ = k₁
  · subst h1
    by_cases h3 : k₂ = k₃
    · subst h3; simp
    · simp [h3, Ne.symm h3]
  · by_cases h3 : k₂ = k₃
    · subst h3; simp [h1, Ne.symm h1]
    · simp [h1, h3]

theorem wickSupport_swap13 {α : Type*} (k₁ k₂ k₃ : α) :
    WickSupport k₃ k₂ k₁ ↔ WickSupport k₁ k₂ k₃ := by
  simp only [wickSupport_def]
  constructor <;> rintro (⟨h1, h3⟩ | ⟨h1, h3⟩)
  · exact Or.inl ⟨h3, h1⟩
  · exact Or.inr ⟨h3.symm, h1.symm⟩
  · exact Or.inl ⟨h3, h1⟩
  · exact Or.inr ⟨h3.symm, h1.symm⟩

/-- Exact finite-sum Wick ordering identity: subtracting `2 (∑_{m ∈ S} |a_m|²) a_k` from the
cubic convolution sum over `S` yields the `wickCoeff`-weighted convolution sum. -/
theorem wick_cubic_sum_eq {α : Type*} [AddCommGroup α] [DecidableEq α]
    (S : Finset α) (a : α → ℂ) {k : α} (hk : k ∈ S) :
    (∑ k₁ ∈ S, ∑ k₂ ∈ S, ∑ k₃ ∈ S,
        if k₁ - k₂ + k₃ = k then a k₁ * starRingEnd ℂ (a k₂) * a k₃ else 0) -
      2 * ((∑ m ∈ S, ((‖a m‖ ^ 2 : ℝ) : ℂ)) * a k) =
      ∑ k₁ ∈ S, ∑ k₂ ∈ S, ∑ k₃ ∈ S,
        if k₁ - k₂ + k₃ = k then
          (wickCoeff k₁ k₂ k₃ : ℂ) * (a k₁ * starRingEnd ℂ (a k₂) * a k₃)
        else 0 := by
  have hdiff : ∀ k₁ k₂ k₃ : α,
      (1 - (wickCoeff k₁ k₂ k₃ : ℂ)) =
        (if k₂ = k₁ then (1 : ℂ) else 0) + (if k₂ = k₃ then (1 : ℂ) else 0) := by
    intro k₁ k₂ k₃
    by_cases h1 : k₂ = k₁
    · subst h1
      by_cases h3 : k₂ = k₃
      · subst h3; simp [wickCoeff_def]
      · simp [wickCoeff_def, h3]
    · by_cases h3 : k₂ = k₃
      · subst h3; simp [wickCoeff_def, h1, Ne.symm h1]
      · simp [wickCoeff_def, h1, h3]
  have hL :
      (∑ k₁ ∈ S, ∑ k₂ ∈ S, ∑ k₃ ∈ S,
          if k₁ - k₂ + k₃ = k then a k₁ * starRingEnd ℂ (a k₂) * a k₃ else 0) -
        (∑ k₁ ∈ S, ∑ k₂ ∈ S, ∑ k₃ ∈ S,
          if k₁ - k₂ + k₃ = k then
            (wickCoeff k₁ k₂ k₃ : ℂ) * (a k₁ * starRingEnd ℂ (a k₂) * a k₃)
          else 0) =
      (∑ k₁ ∈ S, ∑ k₂ ∈ S, ∑ k₃ ∈ S,
          if k₁ - k₂ + k₃ = k ∧ k₂ = k₁ then a k₁ * starRingEnd ℂ (a k₂) * a k₃ else 0) +
      (∑ k₁ ∈ S, ∑ k₂ ∈ S, ∑ k₃ ∈ S,
          if k₁ - k₂ + k₃ = k ∧ k₂ = k₃ then a k₁ * starRingEnd ℂ (a k₂) * a k₃ else 0) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun k₃ _ ↦ ?_
    by_cases heq : k₁ - k₂ + k₃ = k
    · simp only [heq, true_and, ↓reduceIte]
      have h := hdiff k₁ k₂ k₃
      calc
        a k₁ * starRingEnd ℂ (a k₂) * a k₃ -
            (wickCoeff k₁ k₂ k₃ : ℂ) * (a k₁ * starRingEnd ℂ (a k₂) * a k₃) =
            (1 - (wickCoeff k₁ k₂ k₃ : ℂ)) * (a k₁ * starRingEnd ℂ (a k₂) * a k₃) := by ring
        _ = ((if k₂ = k₁ then (1 : ℂ) else 0) + (if k₂ = k₃ then (1 : ℂ) else 0)) *
              (a k₁ * starRingEnd ℂ (a k₂) * a k₃) := by rw [h]
        _ = (if k₂ = k₁ then a k₁ * starRingEnd ℂ (a k₂) * a k₃ else 0) +
            (if k₂ = k₃ then a k₁ * starRingEnd ℂ (a k₂) * a k₃ else 0) := by
          split_ifs <;> ring
    · simp [heq]
  have hpair1 :
      (∑ k₁ ∈ S, ∑ k₂ ∈ S, ∑ k₃ ∈ S,
          if k₁ - k₂ + k₃ = k ∧ k₂ = k₁ then a k₁ * starRingEnd ℂ (a k₂) * a k₃ else 0) =
        (∑ m ∈ S, ((‖a m‖ ^ 2 : ℝ) : ℂ)) * a k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.sum_eq_single k₁]
    · rw [Finset.sum_eq_single k]
      · simp only [sub_self, zero_add, and_self, ↓reduceIte]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro k₃ _ hk₃
        simp [hk₃]
      · intro hnk; exact (hnk hk).elim
    · intro k₂ _ hk₂
      refine Finset.sum_eq_zero fun k₃ _ ↦ ?_
      simp [hk₂]
    · intro hnk₁; exact (hnk₁ hk₁).elim
  have hpair2 :
      (∑ k₁ ∈ S, ∑ k₂ ∈ S, ∑ k₃ ∈ S,
          if k₁ - k₂ + k₃ = k ∧ k₂ = k₃ then a k₁ * starRingEnd ℂ (a k₂) * a k₃ else 0) =
        (∑ m ∈ S, ((‖a m‖ ^ 2 : ℝ) : ℂ)) * a k := by
    rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k₂]
      · simp only [and_true]
        have hsub : k - k₂ + k₂ = k := sub_add_cancel k k₂
        simp only [hsub, ↓reduceIte]
        calc
          a k * starRingEnd ℂ (a k₂) * a k₂ = (a k₂ * starRingEnd ℂ (a k₂)) * a k := by ring
          _ = ((‖a k₂‖ ^ 2 : ℝ) : ℂ) * a k := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro k₃ _ hk₃
        simp [Ne.symm hk₃]
      · intro hnk₂; exact (hnk₂ hk₂).elim
    · intro k₁ _ hk₁
      refine Finset.sum_eq_zero fun k₃ _ ↦ ?_
      split_ifs with hcond
      · rcases hcond with ⟨h1, rfl⟩
        rw [sub_add_cancel] at h1
        exact (hk₁ h1).elim
      · rfl
    · intro hnk; exact (hnk hk).elim
  rw [hpair1, hpair2] at hL
  linear_combination hL

end WickAndResonance

/-! ### 5. Exact Nonlinear Plane-Wave Solutions and Non-Degenerate Witnesses -/

section PlaneWave

variable {d : ℕ}

/-- Action of the cubic nonlinearity `|u|² u` on a single Fourier mode `single L s m₀ c`:
since `|c e^{i k · x}|² = |c|²` is spatially constant, `|u|² u = |c|² u`. -/
theorem cubic_single {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (m₀ : Fin d → ℤ) (c : ℂ) :
    PeriodicBox.cubic hs (PeriodicBox.single L s m₀ c) =
      PeriodicBox.single L s m₀ (((‖c‖ ^ 2 : ℝ) : ℂ) * c) := by
  have hsq :
      PeriodicBox.mul hs (PeriodicBox.single L s m₀ c)
          (PeriodicBox.conj (PeriodicBox.single L s m₀ c)) =
        PeriodicBox.single L s 0 ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    ext k
    rw [PeriodicBox.mul_coeff, PeriodicBox.single_coeff]
    rw [tsum_eq_single m₀]
    · simp only [PeriodicBox.conj_coeff, PeriodicBox.single_coeff, ↓reduceIte]
      have hiff : -(k - m₀) = m₀ ↔ k = 0 := by
        constructor
        · intro h
          have : m₀ - k = m₀ := by abel_nf at h ⊢; exact h
          exact sub_eq_self.mp this
        · rintro rfl; simp
      by_cases hk : k = 0
      · subst hk; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp [hk]
    · intro m hm
      simp [PeriodicBox.single_coeff, hm]
  rw [PeriodicBox.cubic_def, hsq]
  ext k
  rw [PeriodicBox.mul_coeff, PeriodicBox.single_coeff]
  rw [tsum_eq_single (0 : Fin d → ℤ)]
  · simp [PeriodicBox.single_coeff]
  · intro m hm
    simp [PeriodicBox.single_coeff, hm]

/-- Exact single-mode nonlinear plane-wave family
`u(t) = c · exp(i (2π |m₀ / L|² + α |c|²) t) · e_{m₀}` on `𝕋_L^d`. -/
def planeWave (L α : ℝ) (m₀ : Fin d → ℤ) (c : ℂ) (s t : ℝ) :
    PeriodicBox.PeriodicBoxSobolev (squareSide d L) s :=
  PeriodicBox.single (squareSide d L) s m₀
    (c * Complex.exp (Complex.I *
      (((2 * Real.pi * ‖scaledLattice L m₀‖ ^ 2 + α * ‖c‖ ^ 2) * t : ℝ) : ℂ)))

theorem planeWave_def (L α : ℝ) (m₀ : Fin d → ℤ) (c : ℂ) (s t : ℝ) :
    planeWave L α m₀ c s t =
      PeriodicBox.single (squareSide d L) s m₀
        (c * Complex.exp (Complex.I *
          (((2 * Real.pi * ‖scaledLattice L m₀‖ ^ 2 + α * ‖c‖ ^ 2) * t : ℝ) : ℂ))) := by rfl

/-- Every single-mode plane wave `planeWave L α m₀ c` is an exact smooth solution of the
periodic cubic NLS equation for all `L > 0`, `α ∈ ℝ`, `T ∈ ℝ`, `m₀ ∈ ℤ^d`, and `c ∈ ℂ`. -/
theorem isSmoothPeriodicNLSSolution_planeWave {L : ℝ} (hL : 0 < L) (α T : ℝ)
    (m₀ : Fin d → ℤ) (c : ℂ) :
    IsSmoothPeriodicNLSSolution L α T
      (fun s ↦ PeriodicBox.single (squareSide d L) s m₀ c)
      (planeWave L α m₀ c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r s hrs t
    ext k
    simp [planeWave_def, PeriodicBox.inclusion_coeff, PeriodicBox.single_coeff]
  · intro s
    simp [planeWave_def]
  · intro s hs t _
    set ω : ℝ := 2 * Real.pi * ‖scaledLattice L m₀‖ ^ 2 + α * ‖c‖ ^ 2
    let φ : ℝ → ℂ := fun τ ↦ c * Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ))
    have hφ : HasDerivAt φ (Complex.I * (ω : ℂ) * φ t) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((ω * τ : ℝ) : ℂ))
          (Complex.I * (ω : ℂ)) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ (ω : ℂ) * (τ : ℂ)) ((ω : ℂ) * 1) t :=
          (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul (ω : ℂ)
        have h2 := h1.const_mul Complex.I
        convert h2 using 1
        · ext τ; push_cast; ring
        · ring
      have hexp := hlin.cexp.const_mul c
      convert hexp using 1
      dsimp [φ]
      ring
    have hfun : planeWave L α m₀ c s =
        fun τ ↦ φ τ • PeriodicBox.single (squareSide d L) s m₀ 1 := by
      ext τ k
      simp [planeWave_def, φ, ω, PeriodicBox.smul_coeff, PeriodicBox.single_coeff]
    have hderiv := (hφ.smul_const (PeriodicBox.single (squareSide d L) s m₀ 1)).hasDerivWithinAt
      (s := Set.Icc 0 T)
    rw [← hfun] at hderiv
    convert hderiv using 1
    have hnorm_φ : ‖φ t‖ = ‖c‖ := by
      have harg : Complex.I * ((ω * t : ℝ) : ℂ) = (((ω * t : ℝ) : ℂ) * Complex.I) := mul_comm _ _
      dsimp [φ]
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [planeWave_def, planeWave_def, normalizedNegLaplacian_single hL s, cubic_single hs]
    ext k
    simp only [PeriodicBox.smul_coeff, PeriodicBox.add_coeff, PeriodicBox.single_coeff,
      hnorm_φ, φ, ω]
    split_ifs <;> push_cast <;> ring

/-- Non-degenerate 3D positive witness: on the torus `𝕋_2^3` with `α = 1`, `T = 1`, the nonlinear
plane wave at mode `(1, 0, 0)` with amplitude `1` is an exact smooth solution with constant
nonzero mass density `1`. -/
theorem exists_isSmoothPeriodicNLSSolution_3d :
    ∃ (u₀ : ∀ s : ℝ, PeriodicBox.PeriodicBoxSobolev (squareSide 3 2) s)
      (u : ∀ s : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev (squareSide 3 2) s),
      IsSmoothPeriodicNLSSolution 2 1 1 u₀ u ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, massDensity (u 0 t) = 1) ∧
      u₀ 0 ≠ 0 := by
  let m₀ : Fin 3 → ℤ := ![1, 0, 0]
  refine ⟨fun s ↦ PeriodicBox.single (squareSide 3 2) s m₀ 1,
    planeWave 2 1 m₀ 1,
    isSmoothPeriodicNLSSolution_planeWave (by norm_num) 1 1 m₀ 1, ?_, ?_⟩
  · intro t ht
    rw [(isSmoothPeriodicNLSSolution_planeWave (by norm_num) 1 1 m₀ 1).massDensity_const
      (by norm_num) (by norm_num) ht, massDensity_single]
    simp
  · intro hzero
    have h1 := congrArg (fun v : PeriodicBox.PeriodicBoxSobolev (squareSide 3 2) 0 ↦ v.coeff m₀)
      hzero
    simp [PeriodicBox.single_coeff] at h1

/-- Non-degenerate negative witness: a time-independent single-mode state with nonzero amplitude
and nonzero nonlinear dispersion frequency `2π |m₀ / L|² + α |c|² ≠ 0` is not a solution of the
periodic cubic NLS equation on `[0, T]` (`T > 0`). -/
theorem not_isSmoothPeriodicNLSSolution_const_single {L α T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (m₀ : Fin d → ℤ) (c : ℂ) (hc : c ≠ 0)
    (hω : 2 * Real.pi * ‖scaledLattice L m₀‖ ^ 2 + α * ‖c‖ ^ 2 ≠ 0) :
    ¬ IsSmoothPeriodicNLSSolution L α T
        (fun s ↦ PeriodicBox.single (squareSide d L) s m₀ c)
        (fun s _ ↦ PeriodicBox.single (squareSide d L) s m₀ c) := by
  intro hsol
  set s : ℝ := (d : ℝ) / 2 + 1
  have hs : (d : ℝ) / 2 < s := by simp [s]
  have hd_sol := hsol.hasDerivWithinAt hs (t := 0) ⟨le_rfl, hT.le⟩
  have hd_zero : HasDerivWithinAt
      (fun _ : ℝ ↦ PeriodicBox.single (squareSide d L) s m₀ c) 0 (Set.Icc 0 T) 0 :=
    hasDerivWithinAt_const 0 (Set.Icc 0 T) _
  have hud : UniqueDiffWithinAt ℝ (Set.Icc 0 T) 0 := uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩
  have heq :
      Complex.I • (normalizedNegLaplacian d L s (PeriodicBox.single (squareSide d L) (s + 2) m₀ c) +
        (α : ℂ) • PeriodicBox.cubic hs (PeriodicBox.single (squareSide d L) s m₀ c)) = 0 := by
    rw [← hd_sol.derivWithin hud, hd_zero.derivWithin hud]
  have hm := congrArg (fun v : PeriodicBox.PeriodicBoxSobolev (squareSide d L) s ↦ v.coeff m₀) heq
  rw [PeriodicBox.smul_coeff, PeriodicBox.add_coeff, normalizedNegLaplacian_single hL s,
    cubic_single hs, PeriodicBox.smul_coeff, PeriodicBox.single_coeff, PeriodicBox.single_coeff,
    PeriodicBox.zero_coeff] at hm
  simp only [↓reduceIte] at hm
  have hfac : Complex.I * (((2 * Real.pi * ‖scaledLattice L m₀‖ ^ 2 + α * ‖c‖ ^ 2 : ℝ) : ℂ) * c) =
      0 := by
    convert hm using 1
    push_cast; ring
  have hωc : ((2 * Real.pi * ‖scaledLattice L m₀‖ ^ 2 + α * ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hω
  exact mul_ne_zero Complex.I_ne_zero (mul_ne_zero hωc hc) hfac

/-- Concrete negative witness: any stationary nonzero mode `m₀ ≠ 0` with `α ≥ 0` fails to satisfy
the periodic cubic NLS equation on `[0, T]` (`T > 0`). -/
theorem not_isSmoothPeriodicNLSSolution_const_nonzero_mode {L α T : ℝ}
    (hL : 0 < L) (hα : 0 ≤ α) (hT : 0 < T) {m₀ : Fin d → ℤ} (hm₀ : m₀ ≠ 0)
    {c : ℂ} (hc : c ≠ 0) :
    ¬ IsSmoothPeriodicNLSSolution L α T
        (fun s ↦ PeriodicBox.single (squareSide d L) s m₀ c)
        (fun s _ ↦ PeriodicBox.single (squareSide d L) s m₀ c) := by
  refine not_isSmoothPeriodicNLSSolution_const_single hL hT m₀ c hc ?_
  have hlat : scaledLattice L m₀ ≠ 0 := by
    intro h0
    rw [← scaledLattice_zero L] at h0
    exact hm₀ (scaledLattice_injective hL.ne' h0)
  have hnorm : 0 < ‖scaledLattice L m₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlat)
  have h1 : 0 < 2 * Real.pi * ‖scaledLattice L m₀‖ ^ 2 := by positivity
  have h2 : 0 ≤ α * ‖c‖ ^ 2 := by positivity
  linarith

end PlaneWave

end PeriodicNLS

end
