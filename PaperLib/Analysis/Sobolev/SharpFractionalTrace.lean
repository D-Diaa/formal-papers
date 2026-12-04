module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Sharp Fractional Sobolev, GJMS, and Moser–Trudinger–Onofri Inequalities

Foundational constants, fractional GJMS spectral multipliers, spherical harmonic decompositions,
extremal families, and canonical (under standard Lean axioms) predicate formulations for the sharp
inequalities of
Beckner (1993) on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` and Lieb (1983) on
`EuclideanSpace ℝ (Fin n)`, together with their classical order-$1$ and order-$2$ reductions.

## Main declarations

* `TauCeti.Sobolev.toSphere_real_univ_eq_roundSphereVolume`,
  `TauCeti.Sobolev.roundSphereVolume_zero`, `TauCeti.Sobolev.roundSphereVolume_one`,
  `TauCeti.Sobolev.roundSphereVolume_two`, `TauCeti.Sobolev.roundSphereVolume_three`
  (low-dimensional evaluations and `volume.toSphere` bridge for
  `TauCeti.roundSphereVolume`).
* `TauCeti.Sobolev.gjmsEigenvalue`, `TauCeti.Sobolev.gjmsEigenvalue_def`,
  `TauCeti.Sobolev.gjmsEigenvalue_pos`, `TauCeti.Sobolev.gjmsEigenvalue_zero`,
  `TauCeti.Sobolev.gjmsEigenvalue_critical_zero`, `TauCeti.Sobolev.gjmsEigenvalue_critical_succ`,
  `TauCeti.Sobolev.gjmsEigenvalue_half`, `TauCeti.Sobolev.gjmsEigenvalue_one`,
  `TauCeti.Sobolev.gjmsEigenvalue_three_halves`, `TauCeti.Sobolev.gjmsEigenvalue_nat_add_half`.
* `TauCeti.Sobolev.becknerSobolevConst`, `TauCeti.Sobolev.becknerSobolevConst_pos`,
  `TauCeti.Sobolev.becknerSobolevConst_half`, `TauCeti.Sobolev.becknerSobolevConst_one`,
  `TauCeti.Sobolev.becknerOnofriConst`, `TauCeti.Sobolev.becknerOnofriConst_pos`,
  `TauCeti.Sobolev.becknerOnofriConst_one`, `TauCeti.Sobolev.becknerOnofriConst_two`,
  `TauCeti.Sobolev.becknerOnofriConst_three`.
* `TauCeti.Sobolev.IsSphericalHarmonic`, `TauCeti.Sobolev.isSphericalHarmonic_const`,
  `TauCeti.Sobolev.isSphericalHarmonic_coord`, `TauCeti.Sobolev.not_isSphericalHarmonic_const_one`,
  `TauCeti.Sobolev.HasSphericalHarmonicExpansion`, `TauCeti.Sobolev.gjmsQuadraticForm`,
  `TauCeti.Sobolev.sphereMean`, `TauCeti.Sobolev.fractionalLaplacianEnergy`.
* `TauCeti.Sobolev.becknerSphereSobolevExtremal`, `TauCeti.Sobolev.IsBecknerSphereSobolevExtremal`,
  `TauCeti.Sobolev.becknerSphereOnofriExtremal`, `TauCeti.Sobolev.IsBecknerSphereOnofriExtremal`,
  `TauCeti.Sobolev.liebEuclideanSobolevExtremal`, `TauCeti.Sobolev.IsLiebEuclideanSobolevExtremal`,
  `TauCeti.Sobolev.isBecknerSphereSobolevExtremal_const`,
  `TauCeti.Sobolev.not_isBecknerSphereSobolevExtremal_coord`,
  `TauCeti.Sobolev.isBecknerSphereOnofriExtremal_const`,
  `TauCeti.Sobolev.not_isBecknerSphereOnofriExtremal_sq_coord`,
  `TauCeti.Sobolev.not_isLiebEuclideanSobolevExtremal_const_ne_zero`.
* `TauCeti.Sobolev.BecknerSphereSobolev`, `TauCeti.Sobolev.BecknerSphereOnofri`,
  `TauCeti.Sobolev.LiebEuclideanSobolev`, `TauCeti.Sobolev.becknerSphereOnofri_scaled`,
  `TauCeti.Sobolev.becknerSphereSobolev_one`, `TauCeti.Sobolev.becknerSphereSobolev_half`,
  `TauCeti.Sobolev.becknerSphereOnofri_two`, `TauCeti.Sobolev.becknerSphereOnofri_one`,
  `TauCeti.Sobolev.liebEuclideanSobolev_one`,
  `TauCeti.Sobolev.becknerSphereSobolev_const_eq`, `TauCeti.Sobolev.becknerSphereOnofri_const_eq`.
-/

public section

noncomputable section

namespace TauCeti.Sobolev

open Filter Finset MeasureTheory Metric Set
open scoped ContDiff FourierTransform Nat RealInnerProductSpace

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" n "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "σ[" n "]" =>
  MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))

/-! ### 1. Unit-Sphere Surface Area (`TauCeti.roundSphereVolume`) -/

/-- Total surface measure of $\mathbb{S}^n$ under `volume.toSphere` equals
`TauCeti.roundSphereVolume n`. -/
theorem toSphere_real_univ_eq_roundSphereVolume (n : ℕ) :
    σ[n].real Set.univ = TauCeti.roundSphereVolume n := by
  rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    Nat.cast_add, Nat.cast_one, ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos n).le]

/-- Surface area of $\mathbb{S}^0 = \{-1, 1\} \subset \mathbb{R}^1$: $\omega_0 = 2$. -/
@[simp, grind =]
theorem roundSphereVolume_zero : TauCeti.roundSphereVolume 0 = 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hpi : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  norm_num [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]; field_simp [hpi]

/-- Surface area of the unit circle $\mathbb{S}^1 \subset \mathbb{R}^2$: $\omega_1 = 2\pi$. -/
@[simp, grind =]
theorem roundSphereVolume_one : TauCeti.roundSphereVolume 1 = 2 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]; norm_num [Real.Gamma_one]

/-- Surface area of the unit $2$-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$: $\omega_2 = 4\pi$. -/
@[simp, grind =]
theorem roundSphereVolume_two : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have h32 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [show (((2 : ℕ) : ℝ) + 1) / 2 = (3 : ℝ) / 2 by norm_num, h32, hpi]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]; ring

/-- Surface area of the unit $3$-sphere $\mathbb{S}^3 \subset \mathbb{R}^4$: $\omega_3 = 2\pi^2$. -/
@[simp, grind =]
theorem roundSphereVolume_three : TauCeti.roundSphereVolume 3 = 2 * Real.pi ^ 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]; norm_num [Real.Gamma_two]

/-! ### 2. Fractional GJMS Spectral Multipliers -/

/-- Fractional GJMS spectral multiplier $\Gamma(l + n/2 + \gamma) / \Gamma(l + n/2 - \gamma)$. -/
def gjmsEigenvalue (n : ℕ) (γ : ℝ) (l : ℕ) : ℝ :=
  Real.Gamma ((l : ℝ) + (n : ℝ) / 2 + γ) / Real.Gamma ((l : ℝ) + (n : ℝ) / 2 - γ)

/-- Explicit formula for `gjmsEigenvalue`. -/
theorem gjmsEigenvalue_def (n : ℕ) (γ : ℝ) (l : ℕ) :
    gjmsEigenvalue n γ l =
      Real.Gamma ((l : ℝ) + (n : ℝ) / 2 + γ) /
        Real.Gamma ((l : ℝ) + (n : ℝ) / 2 - γ) := by
  rfl

/-- Positivity of the fractional GJMS multiplier whenever both Gamma arguments are positive. -/
theorem gjmsEigenvalue_pos {n l : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hsub : 0 < (l : ℝ) + (n : ℝ) / 2 - γ) : 0 < gjmsEigenvalue n γ l := by
  rw [gjmsEigenvalue_def]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hsub)

/-- Evaluation of the GJMS multiplier at degree $l = 0$ (constant functions). -/
@[simp, grind =]
theorem gjmsEigenvalue_zero (n : ℕ) (γ : ℝ) :
    gjmsEigenvalue n γ 0 = Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) := by
  simp [gjmsEigenvalue_def]

/-- At the critical order $\gamma = n/2$, the $l = 0$ GJMS multiplier vanishes. -/
@[grind =]
theorem gjmsEigenvalue_critical_zero (n : ℕ) : gjmsEigenvalue n ((n : ℝ) / 2) 0 = 0 := by
  simp [gjmsEigenvalue_def, Real.Gamma_zero]

/-- At the critical order $\gamma = n/2$, $\lambda_{n, n/2}(l + 1) = (l + n)! / l!$. -/
theorem gjmsEigenvalue_critical_succ (n l : ℕ) :
    gjmsEigenvalue n ((n : ℝ) / 2) (l + 1) =
      (Nat.factorial (l + n) : ℝ) / (Nat.factorial l : ℝ) := by
  rw [gjmsEigenvalue_def]
  have h1 : ((l + 1 : ℕ) : ℝ) + (n : ℝ) / 2 + (n : ℝ) / 2 = ((l + n : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have h2 : ((l + 1 : ℕ) : ℝ) + (n : ℝ) / 2 - (n : ℝ) / 2 = (l : ℝ) + 1 := by
    push_cast; ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

/-- Order-$1$ ($\gamma = 1/2$) GJMS multiplier on $\mathbb{S}^n$ ($n \ge 1$). -/
theorem gjmsEigenvalue_half {n : ℕ} (l : ℕ) (hn : 1 ≤ n) :
    gjmsEigenvalue n (1 / 2) l = (l : ℝ) + ((n : ℝ) - 1) / 2 := by
  rw [gjmsEigenvalue_def]
  have hbase : 0 ≤ (l : ℝ) + ((n : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) l]
  rcases eq_or_lt_of_le hbase with h0 | hpos
  · rw [show (l : ℝ) + (n : ℝ) / 2 - 1 / 2 = 0 by linarith, Real.Gamma_zero, div_zero, ← h0]
  · have harg : (l : ℝ) + (n : ℝ) / 2 + 1 / 2 = ((l : ℝ) + (n : ℝ) / 2 - 1 / 2) + 1 := by
      ring
    have hGne : Real.Gamma ((l : ℝ) + (n : ℝ) / 2 - 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [harg, Real.Gamma_add_one (by linarith), mul_div_cancel_right₀ _ hGne]; ring

/-- Order-$2$ ($\gamma = 1$, conformal Laplacian) GJMS multiplier on $\mathbb{S}^n$ ($n \ge 2$). -/
theorem gjmsEigenvalue_one {n : ℕ} (l : ℕ) (hn : 2 ≤ n) :
    gjmsEigenvalue n 1 l =
      (l : ℝ) * ((l : ℝ) + (n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 2) / 4 := by
  rw [gjmsEigenvalue_def]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hbase : 0 ≤ (l : ℝ) + (n : ℝ) / 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  rcases eq_or_lt_of_le hbase with h0 | hpos
  · have hl0 : l = 0 := by
      exact_mod_cast (show (l : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) l])
    have hn2 : n = 2 := by
      exact_mod_cast (show (n : ℝ) = 2 by linarith [Nat.cast_nonneg (α := ℝ) l])
    subst hl0; subst hn2; norm_num [Real.Gamma_zero]
  · have h1 : (l : ℝ) + (n : ℝ) / 2 + 1 = (((l : ℝ) + (n : ℝ) / 2 - 1) + 1) + 1 := by ring
    have hGne : Real.Gamma ((l : ℝ) + (n : ℝ) / 2 - 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
    rw [h1, Real.Gamma_add_one (by linarith), Real.Gamma_add_one hpos.ne', ← mul_assoc,
      mul_div_cancel_right₀ _ hGne]; ring

/-- Product formula for the half-odd-integer ($\gamma = m + 1/2$) GJMS multiplier. -/
theorem gjmsEigenvalue_nat_add_half {n m l : ℕ} (h : 2 * m + 1 ≤ n + 2 * l) :
    gjmsEigenvalue n ((m : ℝ) + 1 / 2) l =
      ∏ j ∈ Finset.range (2 * m + 1),
        ((l : ℝ) + ((n : ℝ) - 1) / 2 - (m : ℝ) + (j : ℝ)) := by
  rw [gjmsEigenvalue_def]
  set x : ℝ := (l : ℝ) + ((n : ℝ) - 1) / 2 - (m : ℝ)
  have hx_nonneg : 0 ≤ x := by
    have hcast : (2 * (m : ℝ) + 1) ≤ (n : ℝ) + 2 * (l : ℝ) := by exact_mod_cast h
    dsimp only [x]; linarith
  rw [show (l : ℝ) + (n : ℝ) / 2 - ((m : ℝ) + 1 / 2) = x by dsimp only [x]; ring,
    show (l : ℝ) + (n : ℝ) / 2 + ((m : ℝ) + 1 / 2) = x + ((2 * m + 1 : ℕ) : ℝ) by
      dsimp only [x]; push_cast; ring]
  rcases eq_or_lt_of_le hx_nonneg with hx0 | hxpos
  · rw [← hx0, Real.Gamma_zero, div_zero]
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos _)) (by simp)).symm
  · rw [← Real.prod_range_add_mul_Gamma hxpos (2 * m + 1),
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hxpos).ne']

/-- Order-$3$ ($\gamma = 3/2$) GJMS multiplier on $\mathbb{S}^n$ ($n \ge 3$). -/
theorem gjmsEigenvalue_three_halves {n : ℕ} (l : ℕ) (hn : 3 ≤ n) :
    gjmsEigenvalue n (3 / 2) l =
      ((l : ℝ) + ((n : ℝ) + 1) / 2) * ((l : ℝ) + ((n : ℝ) - 1) / 2) *
        ((l : ℝ) + ((n : ℝ) - 3) / 2) := by
  have h := gjmsEigenvalue_nat_add_half (n := n) (m := 1) (l := l) (by omega)
  rw [show ((1 : ℕ) : ℝ) + 1 / 2 = (3 : ℝ) / 2 by norm_num] at h
  rw [h, show 2 * 1 + 1 = 3 by norm_num, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]
  push_cast; ring

/-! ### 3. Sharp Beckner–Lieb–Onofri Constants -/

/-- Sharp Beckner–Lieb fractional Sobolev constant on $\mathbb{S}^n$ and $\mathbb{R}^n$. -/
def becknerSobolevConst (n : ℕ) (γ : ℝ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
    (TauCeti.roundSphereVolume n) ^ (2 * γ / (n : ℝ))

/-- Explicit formula for `becknerSobolevConst`. -/
theorem becknerSobolevConst_def (n : ℕ) (γ : ℝ) :
    becknerSobolevConst n γ =
      Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
        (TauCeti.roundSphereVolume n) ^ (2 * γ / (n : ℝ)) := by
  rfl

/-- Positivity of the sharp Beckner–Lieb constant for $0 \le \gamma < n/2$. -/
theorem becknerSobolevConst_pos {n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγn : γ < (n : ℝ) / 2) :
    0 < becknerSobolevConst n γ := by
  rw [becknerSobolevConst_def]
  exact mul_pos
    (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos n) _)

/-- Exact Beckner–Lieb constant at order $\gamma = 1/2$ ($n \ge 2$). -/
theorem becknerSobolevConst_half {n : ℕ} (hn : 2 ≤ n) :
    becknerSobolevConst n (1 / 2) =
      ((n : ℝ) - 1) / 2 * (TauCeti.roundSphereVolume n) ^ (1 / (n : ℝ)) := by
  rw [becknerSobolevConst_def]
  have h1 : Real.Gamma ((n : ℝ) / 2 + 1 / 2) / Real.Gamma ((n : ℝ) / 2 - 1 / 2) =
      ((n : ℝ) - 1) / 2 := by simpa [gjmsEigenvalue_zero] using gjmsEigenvalue_half 0 (by omega)
  rw [h1, show 2 * (1 / 2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) by ring]

/-- Exact Beckner–Lieb constant at order $\gamma = 1$ ($n \ge 3$). -/
theorem becknerSobolevConst_one {n : ℕ} (hn : 3 ≤ n) :
    becknerSobolevConst n 1 =
      (n : ℝ) * ((n : ℝ) - 2) / 4 * (TauCeti.roundSphereVolume n) ^ (2 / (n : ℝ)) := by
  rw [becknerSobolevConst_def]
  have h1 : Real.Gamma ((n : ℝ) / 2 + 1) / Real.Gamma ((n : ℝ) / 2 - 1) =
      (n : ℝ) * ((n : ℝ) - 2) / 4 := by
    simpa [gjmsEigenvalue_zero] using gjmsEigenvalue_one 0 (by omega)
  rw [h1, mul_one]

/-- Sharp Beckner–Onofri constant $(2\,n!\,\omega_n)^{-1}$ on $\mathbb{S}^n$. -/
def becknerOnofriConst (n : ℕ) : ℝ :=
  1 / (2 * (Nat.factorial n : ℝ) * TauCeti.roundSphereVolume n)

/-- Explicit formula for `becknerOnofriConst`. -/
theorem becknerOnofriConst_def (n : ℕ) :
    becknerOnofriConst n = 1 / (2 * (Nat.factorial n : ℝ) * TauCeti.roundSphereVolume n) := by rfl

/-- Positivity of the sharp Beckner–Onofri constant in every dimension $n \in \mathbb{N}$. -/
theorem becknerOnofriConst_pos (n : ℕ) : 0 < becknerOnofriConst n := by
  rw [becknerOnofriConst_def]
  have hfac : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have harea : 0 < TauCeti.roundSphereVolume n := TauCeti.roundSphereVolume_pos n
  positivity

/-- Lebedev–Milin constant on $\mathbb{S}^1$: $C_{\mathrm{BO}}(1) = 1 / (4\pi)$. -/
@[simp, grind =]
theorem becknerOnofriConst_one : becknerOnofriConst 1 = 1 / (4 * Real.pi) := by
  rw [becknerOnofriConst_def, roundSphereVolume_one]; norm_num; ring

/-- Moser–Onofri constant on $\mathbb{S}^2$: $C_{\mathrm{BO}}(2) = 1 / (16\pi)$. -/
@[simp, grind =]
theorem becknerOnofriConst_two : becknerOnofriConst 2 = 1 / (16 * Real.pi) := by
  rw [becknerOnofriConst_def, roundSphereVolume_two]; norm_num; ring

/-- Critical $3$-sphere Onofri constant on $\mathbb{S}^3$: $C_{\mathrm{BO}}(3) = 1 / (24\pi^2)$. -/
@[simp, grind =]
theorem becknerOnofriConst_three : becknerOnofriConst 3 = 1 / (24 * Real.pi ^ 2) := by
  rw [becknerOnofriConst_def, roundSphereVolume_three]; norm_num [Nat.factorial]; ring

/-! ### 4. Spherical Harmonics, GJMS Quadratic Form, and Euclidean Fractional Energy -/

/-- A function $Y : \mathbb{S}^n \to \mathbb{R}$ is a **spherical harmonic of degree $l$** if it
restricts a smooth, $l$-homogeneous harmonic function $P : \mathbb{R}^{n+1} \to \mathbb{R}$. -/
def IsSphericalHarmonic (n l : ℕ) (Y : 𝕊[n] → ℝ) : Prop :=
  ∃ P : 𝔼[n + 1] → ℝ, ContDiff ℝ ⊤ P ∧
    (∀ (t : ℝ) (x : 𝔼[n + 1]), P (t • x) = t ^ l * P x) ∧
    (∀ x, Laplacian.laplacian P x = 0) ∧ ∀ ξ : 𝕊[n], Y ξ = P ξ

@[simp, grind =]
theorem isSphericalHarmonic_iff (n l : ℕ) (Y : 𝕊[n] → ℝ) :
    IsSphericalHarmonic n l Y ↔
      ∃ P : 𝔼[n + 1] → ℝ, ContDiff ℝ ⊤ P ∧
        (∀ (t : ℝ) (x : 𝔼[n + 1]), P (t • x) = t ^ l * P x) ∧
        (∀ x, Laplacian.laplacian P x = 0) ∧ ∀ ξ : 𝕊[n], Y ξ = P ξ := by rfl

/-- Every constant function on $\mathbb{S}^n$ is a spherical harmonic of degree $0$. -/
theorem isSphericalHarmonic_const (n : ℕ) (c : ℝ) : IsSphericalHarmonic n 0 (fun _ ↦ c) :=
  ⟨fun _ ↦ c, contDiff_const, fun _ _ ↦ by simp,
    fun _ ↦ by simp [InnerProductSpace.laplacian_const], fun _ ↦ rfl⟩

/-- The zero function on $\mathbb{S}^n$ is a spherical harmonic of every degree $l$. -/
theorem isSphericalHarmonic_zero (n l : ℕ) : IsSphericalHarmonic n l (fun _ ↦ (0 : ℝ)) :=
  ⟨fun _ ↦ 0, contDiff_const, fun _ _ ↦ by simp,
    fun _ ↦ by simp [InnerProductSpace.laplacian_const], fun _ ↦ rfl⟩

/-- Negative witness: no nonzero constant function on $\mathbb{S}^n$ has degree $1$. -/
theorem not_isSphericalHarmonic_const_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    ¬ IsSphericalHarmonic n 1 (fun _ ↦ c) := by
  rintro ⟨P, -, hP_hom, -, hP_eq⟩
  let e0 : 𝔼[n + 1] := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let ξp : 𝕊[n] := ⟨e0, mem_sphere_zero_iff_norm.mpr he0⟩
  let ξm : 𝕊[n] := ⟨-e0, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he0])⟩
  have hp : P e0 = c := (hP_eq ξp).symm
  have hm : P (-e0) = c := (hP_eq ξm).symm
  have hodd : P (-e0) = -P e0 := by simpa using hP_hom (-1) e0
  exact hc (by linarith)

/-- Spherical harmonics of degree $l$ are closed under scalar multiplication. -/
theorem IsSphericalHarmonic.smul {n l : ℕ} {Y : 𝕊[n] → ℝ}
    (hY : IsSphericalHarmonic n l Y) (s : ℝ) :
    IsSphericalHarmonic n l (fun ξ ↦ s * Y ξ) := by
  rcases hY with ⟨P, hP_smooth, hP_hom, hP_lap, hP_eq⟩
  refine ⟨fun x ↦ s * P x, contDiff_const.mul hP_smooth,
    fun t x ↦ by dsimp only; rw [hP_hom]; ring,
    fun x ↦ ?_, fun ξ ↦ by dsimp only; rw [hP_eq]⟩
  have hsmul : (fun y ↦ s * P y) = s • P := rfl
  rw [hsmul, InnerProductSpace.laplacian_smul s (hP_smooth.of_le le_top).contDiffAt, hP_lap x,
    smul_zero]

/-- Each coordinate restriction $\xi \mapsto \xi_i$ on $\mathbb{S}^n$ has degree $1$. -/
theorem isSphericalHarmonic_coord (n : ℕ) (i : Fin (n + 1)) :
    IsSphericalHarmonic n 1 (fun ξ : 𝕊[n] ↦ (ξ : 𝔼[n + 1]) i) := by
  let L : 𝔼[n + 1] →L[ℝ] ℝ := EuclideanSpace.proj i
  refine ⟨L, L.contDiff, fun t x ↦ by simp [L], fun x ↦ ?_, fun _ ↦ rfl⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h2 : iteratedFDeriv ℝ 2 (⇑L) = 0 := by
    ext y v; rw [iteratedFDeriv_two_apply]
    have hfd : fderiv ℝ (⇑L) = Function.const _ L := by
      ext z w; exact congrArg (fun T ↦ T w) L.fderiv
    rw [hfd, fderiv_const]; simp
  simp [h2]

/-- Pointwise spherical harmonic decomposition $f(\xi) = \sum_{l=0}^\infty Y_l(\xi)$. -/
def HasSphericalHarmonicExpansion (n : ℕ) (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ) : Prop :=
  (∀ l, IsSphericalHarmonic n l (Y l)) ∧ ∀ ξ, HasSum (fun l ↦ Y l ξ) (f ξ)

@[simp, grind =]
theorem hasSphericalHarmonicExpansion_iff (n : ℕ) (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ) :
    HasSphericalHarmonicExpansion n f Y ↔
      (∀ l, IsSphericalHarmonic n l (Y l)) ∧ ∀ ξ, HasSum (fun l ↦ Y l ξ) (f ξ) := by rfl

/-- Scalar multiplication of a spherical harmonic expansion. -/
theorem HasSphericalHarmonicExpansion.const_mul {n : ℕ} {f : 𝕊[n] → ℝ}
    {Y : ℕ → 𝕊[n] → ℝ} (h : HasSphericalHarmonicExpansion n f Y) (s : ℝ) :
    HasSphericalHarmonicExpansion n (fun ξ ↦ s * f ξ) (fun l ξ ↦ s * Y l ξ) :=
  ⟨fun l ↦ (h.1 l).smul s, fun ξ ↦ (h.2 ξ).mul_left s⟩

/-- Single-mode spherical harmonic expansion of a constant function $c$ on $\mathbb{S}^n$. -/
def constHarmonicExpansion (n : ℕ) (c : ℝ) : ℕ → 𝕊[n] → ℝ
  | 0, _ => c
  | _ + 1, _ => 0

@[simp, grind =]
theorem constHarmonicExpansion_zero (n : ℕ) (c : ℝ) (ξ : 𝕊[n]) :
    constHarmonicExpansion n c 0 ξ = c := by rfl

@[simp, grind =]
theorem constHarmonicExpansion_succ (n : ℕ) (c : ℝ) (l : ℕ) (ξ : 𝕊[n]) :
    constHarmonicExpansion n c (l + 1) ξ = 0 := by rfl

/-- Every constant function $c$ on $\mathbb{S}^n$ has expansion `constHarmonicExpansion n c`. -/
theorem hasSphericalHarmonicExpansion_const (n : ℕ) (c : ℝ) :
    HasSphericalHarmonicExpansion n (fun _ ↦ c) (constHarmonicExpansion n c) := by
  refine ⟨fun l ↦ ?_, fun ξ ↦ ?_⟩
  · cases l with
    | zero => exact isSphericalHarmonic_const n c
    | succ l => exact isSphericalHarmonic_zero n (l + 1)
  · exact hasSum_single (f := fun l ↦ constHarmonicExpansion n c l ξ) 0 fun l hl ↦ by
      cases l with
      | zero => exact absurd rfl hl
      | succ l => rfl

/-- Spectral GJMS quadratic form $\sum_{l=0}^\infty \lambda_{n,\gamma}(l) \|Y_l\|_{L^2}^2$. -/
def gjmsQuadraticForm (n : ℕ) (γ : ℝ) (Y : ℕ → 𝕊[n] → ℝ) : ℝ :=
  ∑' l : ℕ, gjmsEigenvalue n γ l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]

/-- Explicit series formula for `gjmsQuadraticForm`. -/
theorem gjmsQuadraticForm_def (n : ℕ) (γ : ℝ) (Y : ℕ → 𝕊[n] → ℝ) :
    gjmsQuadraticForm n γ Y =
      ∑' l : ℕ, gjmsEigenvalue n γ l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n] := by rfl

/-- Quadratic homogeneity of `gjmsQuadraticForm` under scalar multiplication. -/
theorem gjmsQuadraticForm_const_mul (n : ℕ) (γ s : ℝ) (Y : ℕ → 𝕊[n] → ℝ) :
    gjmsQuadraticForm n γ (fun l ξ ↦ s * Y l ξ) = s ^ 2 * gjmsQuadraticForm n γ Y := by
  rw [gjmsQuadraticForm_def, gjmsQuadraticForm_def, ← tsum_mul_left]
  congr 1; ext l; simp_rw [mul_pow, MeasureTheory.integral_const_mul]; ring

/-- Normalized surface average $\overline{f} = \omega_n^{-1} \int_{\mathbb{S}^n} f\,d\sigma$. -/
def sphereMean (n : ℕ) (f : 𝕊[n] → ℝ) : ℝ :=
  (TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, f ξ ∂σ[n]

/-- Explicit integral formula for `sphereMean`. -/
theorem sphereMean_def (n : ℕ) (f : 𝕊[n] → ℝ) :
    sphereMean n f = (TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, f ξ ∂σ[n] := by rfl

@[simp]
theorem sphereMean_const (n : ℕ) (c : ℝ) : sphereMean n (fun _ ↦ c) = c := by
  rw [sphereMean_def, MeasureTheory.integral_const, smul_eq_mul,
    toSphere_real_univ_eq_roundSphereVolume, ← mul_assoc,
    inv_mul_cancel₀ (TauCeti.roundSphereVolume_pos n).ne', one_mul]

/-- Homogeneity of `sphereMean` under scalar multiplication. -/
theorem sphereMean_const_mul (n : ℕ) (s : ℝ) (f : 𝕊[n] → ℝ) :
    sphereMean n (fun ξ ↦ s * f ξ) = s * sphereMean n f := by
  rw [sphereMean_def, sphereMean_def, MeasureTheory.integral_const_mul]; ring

/-- Plancherel fractional energy $\int_{\mathbb{R}^n} (2\pi\|\xi\|)^{2\gamma} |\hat f(\xi)|^2$. -/
def fractionalLaplacianEnergy (n : ℕ) (γ : ℝ) (f : 𝔼[n] → ℝ) : ℝ :=
  ∫ ξ : 𝔼[n],
    (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * ‖FourierTransform.fourier (fun x ↦ (f x : ℂ)) ξ‖ ^ 2

/-- Explicit Plancherel integral formula for `fractionalLaplacianEnergy`. -/
theorem fractionalLaplacianEnergy_def (n : ℕ) (γ : ℝ) (f : 𝔼[n] → ℝ) :
    fractionalLaplacianEnergy n γ f =
      ∫ ξ : 𝔼[n], (2 * Real.pi * ‖ξ‖) ^ (2 * γ) *
        ‖FourierTransform.fourier (fun x ↦ (f x : ℂ)) ξ‖ ^ 2 := by
  rfl

/-- Nonnegativity of `fractionalLaplacianEnergy`. -/
theorem fractionalLaplacianEnergy_nonneg (n : ℕ) (γ : ℝ) (f : 𝔼[n] → ℝ) :
    0 ≤ fractionalLaplacianEnergy n γ f := by
  rw [fractionalLaplacianEnergy_def]
  exact MeasureTheory.integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)

@[simp, grind =]
theorem fractionalLaplacianEnergy_zero (n : ℕ) (γ : ℝ) :
    fractionalLaplacianEnergy n γ (fun _ ↦ 0) = 0 := by
  rw [fractionalLaplacianEnergy_def]
  have hf : ∀ ξ : 𝔼[n],
      FourierTransform.fourier (fun _ : 𝔼[n] ↦ ((0 : ℝ) : ℂ)) ξ = 0 := by
    intro ξ; simp [Real.fourier_eq]
  simp_rw [hf]; simp

/-! ### 5. Extremal Families and Non-Vacuity / Non-Tautology Witnesses -/

/-- Beckner's sphere Sobolev extremal $c |1 - \langle \zeta, \xi\rangle|^{(2\gamma - n)/2}$. -/
def becknerSphereSobolevExtremal (n : ℕ) (γ c : ℝ) (ζ : 𝔼[n + 1]) (ξ : 𝕊[n]) : ℝ :=
  c * |1 - ⟪ζ, (ξ : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2)

/-- Explicit formula for `becknerSphereSobolevExtremal`. -/
theorem becknerSphereSobolevExtremal_def (n : ℕ) (γ c : ℝ) (ζ : 𝔼[n + 1]) (ξ : 𝕊[n]) :
    becknerSphereSobolevExtremal n γ c ζ ξ =
      c * |1 - ⟪ζ, (ξ : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2) := by rfl

@[simp, grind =]
theorem becknerSphereSobolevExtremal_zero (n : ℕ) (γ c : ℝ) (ξ : 𝕊[n]) :
    becknerSphereSobolevExtremal n γ c 0 ξ = c := by
  simp [becknerSphereSobolevExtremal_def]

/-- Membership in Beckner's sphere Sobolev extremal family ($\|\zeta\| < 1$). -/
def IsBecknerSphereSobolevExtremal (n : ℕ) (γ : ℝ) (f : 𝕊[n] → ℝ) : Prop :=
  ∃ (c : ℝ) (ζ : 𝔼[n + 1]),
    ‖ζ‖ < 1 ∧ ∀ ξ, f ξ = becknerSphereSobolevExtremal n γ c ζ ξ

@[simp, grind =]
theorem isBecknerSphereSobolevExtremal_iff (n : ℕ) (γ : ℝ) (f : 𝕊[n] → ℝ) :
    IsBecknerSphereSobolevExtremal n γ f ↔
      ∃ (c : ℝ) (ζ : 𝔼[n + 1]),
        ‖ζ‖ < 1 ∧ ∀ ξ, f ξ = becknerSphereSobolevExtremal n γ c ζ ξ := by rfl

/-- Every constant function on $\mathbb{S}^n$ is a Beckner sphere Sobolev extremal. -/
theorem isBecknerSphereSobolevExtremal_const (n : ℕ) (γ c : ℝ) :
    IsBecknerSphereSobolevExtremal n γ (fun _ ↦ c) :=
  ⟨c, 0, by simp, fun _ ↦ by simp⟩

/-- Negative witness: $\xi \mapsto \xi_0$ is never a Beckner sphere Sobolev extremal. -/
theorem not_isBecknerSphereSobolevExtremal_coord (n : ℕ) (γ : ℝ) :
    ¬ IsBecknerSphereSobolevExtremal n γ (fun ξ : 𝕊[n] ↦ (ξ : 𝔼[n + 1]) 0) := by
  rintro ⟨c, ζ, hζ, hEq⟩
  let e0 : 𝔼[n + 1] := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let ξp : 𝕊[n] := ⟨e0, mem_sphere_zero_iff_norm.mpr he0⟩
  let ξm : 𝕊[n] := ⟨-e0, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he0])⟩
  have hcs : |⟪ζ, e0⟫| < 1 :=
    (abs_real_inner_le_norm ζ e0).trans_lt (by rw [he0, mul_one]; exact hζ)
  have hpos_p : 0 < |1 - ⟪ζ, (ξp : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2) :=
    Real.rpow_pos_of_pos (abs_pos.mpr (by dsimp [ξp]; linarith [(abs_lt.mp hcs).2])) _
  have hpos_m : 0 < |1 - ⟪ζ, (ξm : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2) :=
    Real.rpow_pos_of_pos
      (abs_pos.mpr (by dsimp [ξm]; rw [inner_neg_right]; linarith [(abs_lt.mp hcs).1])) _
  have hp : (1 : ℝ) = c * |1 - ⟪ζ, (ξp : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2) := by
    simpa [ξp, e0, becknerSphereSobolevExtremal_def] using hEq ξp
  have hm : (-1 : ℝ) = c * |1 - ⟪ζ, (ξm : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2) := by
    simpa [ξm, e0, becknerSphereSobolevExtremal_def] using hEq ξm
  have hc_pos : 0 < c := by nlinarith
  nlinarith

/-- Beckner's sphere Onofri extremal $\xi \mapsto -n \log |1 - \langle \zeta, \xi\rangle| + c$. -/
def becknerSphereOnofriExtremal (n : ℕ) (c : ℝ) (ζ : 𝔼[n + 1]) (ξ : 𝕊[n]) : ℝ :=
  -(n : ℝ) * Real.log |1 - ⟪ζ, (ξ : 𝔼[n + 1])⟫| + c

/-- Explicit formula for `becknerSphereOnofriExtremal`. -/
theorem becknerSphereOnofriExtremal_def (n : ℕ) (c : ℝ) (ζ : 𝔼[n + 1]) (ξ : 𝕊[n]) :
    becknerSphereOnofriExtremal n c ζ ξ =
      -(n : ℝ) * Real.log |1 - ⟪ζ, (ξ : 𝔼[n + 1])⟫| + c := by rfl

@[simp, grind =]
theorem becknerSphereOnofriExtremal_zero (n : ℕ) (c : ℝ) (ξ : 𝕊[n]) :
    becknerSphereOnofriExtremal n c 0 ξ = c := by
  simp [becknerSphereOnofriExtremal_def]

/-- Membership in Beckner's sphere Onofri extremal family ($\|\zeta\| < 1$). -/
def IsBecknerSphereOnofriExtremal (n : ℕ) (f : 𝕊[n] → ℝ) : Prop :=
  ∃ (c : ℝ) (ζ : 𝔼[n + 1]), ‖ζ‖ < 1 ∧ ∀ ξ, f ξ = becknerSphereOnofriExtremal n c ζ ξ

@[simp, grind =]
theorem isBecknerSphereOnofriExtremal_iff (n : ℕ) (f : 𝕊[n] → ℝ) :
    IsBecknerSphereOnofriExtremal n f ↔
      ∃ (c : ℝ) (ζ : 𝔼[n + 1]),
        ‖ζ‖ < 1 ∧ ∀ ξ, f ξ = becknerSphereOnofriExtremal n c ζ ξ := by rfl

/-- Every constant function on $\mathbb{S}^n$ is a Beckner sphere Onofri extremal. -/
theorem isBecknerSphereOnofriExtremal_const (n : ℕ) (c : ℝ) :
    IsBecknerSphereOnofriExtremal n (fun _ ↦ c) :=
  ⟨c, 0, by simp, fun _ ↦ by simp⟩

/-- Negative witness: for $n \ge 1$, $\xi \mapsto \xi_0^2$ is not a Beckner sphere Onofri extremal
on $\mathbb{S}^n$. -/
theorem not_isBecknerSphereOnofriExtremal_sq_coord {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsBecknerSphereOnofriExtremal n (fun ξ : 𝕊[n] ↦ ((ξ : 𝔼[n + 1]) 0) ^ 2) := by
  rintro ⟨c, ζ, hζ, hEq⟩
  let e0 : 𝔼[n + 1] := EuclideanSpace.single 0 1
  let e1 : 𝔼[n + 1] := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  let ξ0 : 𝕊[n] := ⟨e0, mem_sphere_zero_iff_norm.mpr he0_norm⟩
  let ξ0n : 𝕊[n] := ⟨-e0, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he0_norm])⟩
  let ξ1 : 𝕊[n] := ⟨e1, mem_sphere_zero_iff_norm.mpr he1_norm⟩
  let ξ1n : 𝕊[n] := ⟨-e1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he1_norm])⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hzero_ip : ∀ (u : 𝔼[n + 1]), ‖u‖ = 1 → ∀ (ξp ξm : 𝕊[n]),
      (ξp : 𝔼[n + 1]) = u → (ξm : 𝔼[n + 1]) = -u →
      becknerSphereOnofriExtremal n c ζ ξp = becknerSphereOnofriExtremal n c ζ ξm →
      ⟪ζ, u⟫ = 0 := by
    intro u hu ξp ξm hp hm heq
    rw [becknerSphereOnofriExtremal_def, becknerSphereOnofriExtremal_def, hp, hm,
      inner_neg_right, sub_neg_eq_add] at heq
    have hlog : Real.log |1 - ⟪ζ, u⟫| = Real.log |1 + ⟪ζ, u⟫| :=
      mul_left_cancel₀ (neg_ne_zero.mpr hn_pos.ne') (by linarith)
    have hcs : |⟪ζ, u⟫| < 1 :=
      (abs_real_inner_le_norm ζ u).trans_lt (by rw [hu, mul_one]; exact hζ)
    have h1m : 0 < 1 - ⟪ζ, u⟫ := by linarith [(abs_lt.mp hcs).2]
    have h1p : 0 < 1 + ⟪ζ, u⟫ := by linarith [(abs_lt.mp hcs).1]
    rw [abs_of_pos h1m, abs_of_pos h1p] at hlog
    linarith [Real.log_injOn_pos (Set.mem_Ioi.mpr h1m) (Set.mem_Ioi.mpr h1p) hlog]
  have hip0 : ⟪ζ, e0⟫ = 0 :=
    hzero_ip e0 he0_norm ξ0 ξ0n rfl rfl (by rw [← hEq ξ0, ← hEq ξ0n]; simp [ξ0, ξ0n, e0])
  have hne : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := fun h ↦
    Nat.zero_ne_one (congrArg Fin.val h)
  have hip1 : ⟪ζ, e1⟫ = 0 :=
    hzero_ip e1 he1_norm ξ1 ξ1n rfl rfl
      (by rw [← hEq ξ1, ← hEq ξ1n]; simp [ξ1, ξ1n, e1, hne])
  have hval0 := hEq ξ0
  have hval1 := hEq ξ1
  rw [becknerSphereOnofriExtremal_def] at hval0 hval1
  simp only [ξ0, ξ1, hip0, hip1, sub_zero, abs_one, Real.log_one, mul_zero,
    zero_add] at hval0 hval1
  have hv0 : (e0 0) ^ 2 = 1 := by simp [e0]
  have hv1 : (e1 0) ^ 2 = 0 := by simp [e1, hne]
  linarith

/-- Lieb's Euclidean Sobolev extremal $c (\lambda^2 + \|x - x_0\|^2)^{-(n - 2\gamma)/2}$. -/
def liebEuclideanSobolevExtremal (n : ℕ) (γ c lam : ℝ) (x₀ x : 𝔼[n]) : ℝ :=
  c * (lam ^ 2 + ‖x - x₀‖ ^ 2) ^ (-(((n : ℝ) - 2 * γ) / 2))

/-- Explicit formula for `liebEuclideanSobolevExtremal`. -/
theorem liebEuclideanSobolevExtremal_def (n : ℕ) (γ c lam : ℝ) (x₀ x : 𝔼[n]) :
    liebEuclideanSobolevExtremal n γ c lam x₀ x =
      c * (lam ^ 2 + ‖x - x₀‖ ^ 2) ^ (-(((n : ℝ) - 2 * γ) / 2)) := by rfl

@[simp, grind =]
theorem liebEuclideanSobolevExtremal_zero (n : ℕ) (γ lam : ℝ) (x₀ x : 𝔼[n]) :
    liebEuclideanSobolevExtremal n γ 0 lam x₀ x = 0 := by
  simp [liebEuclideanSobolevExtremal_def]

/-- Membership in Lieb's Euclidean fractional Sobolev extremal family ($\lambda > 0$). -/
def IsLiebEuclideanSobolevExtremal (n : ℕ) (γ : ℝ) (f : 𝔼[n] → ℝ) : Prop :=
  ∃ (c lam : ℝ) (x₀ : 𝔼[n]),
    0 < lam ∧ ∀ x, f x = liebEuclideanSobolevExtremal n γ c lam x₀ x

@[simp, grind =]
theorem isLiebEuclideanSobolevExtremal_iff (n : ℕ) (γ : ℝ) (f : 𝔼[n] → ℝ) :
    IsLiebEuclideanSobolevExtremal n γ f ↔
      ∃ (c lam : ℝ) (x₀ : 𝔼[n]),
        0 < lam ∧ ∀ x, f x = liebEuclideanSobolevExtremal n γ c lam x₀ x := by rfl

/-- The zero function on $\mathbb{R}^n$ is a Lieb Euclidean Sobolev extremal. -/
theorem isLiebEuclideanSobolevExtremal_zero (n : ℕ) (γ : ℝ) :
    IsLiebEuclideanSobolevExtremal n γ (fun _ ↦ 0) :=
  ⟨0, 1, 0, zero_lt_one, fun _ ↦ by simp⟩

/-- Negative witness: for $n \ge 1$ and $2\gamma < n$, no nonzero constant function on
$\mathbb{R}^n$ belongs to Lieb's Euclidean Sobolev extremal family. -/
theorem not_isLiebEuclideanSobolevExtremal_const_ne_zero {n : ℕ} {γ c : ℝ}
    (hn : 1 ≤ n) (hγ : 2 * γ < (n : ℝ)) (hc : c ≠ 0) :
    ¬ IsLiebEuclideanSobolevExtremal n γ (fun _ : 𝔼[n] ↦ c) := by
  rintro ⟨a, lam, x₀, hlam, hEq⟩
  let e : 𝔼[n] := EuclideanSpace.single ⟨0, by omega⟩ 1
  have h0 := hEq x₀
  have h1 := hEq (x₀ + e)
  rw [liebEuclideanSobolevExtremal_def] at h0 h1
  have he : ‖e‖ = 1 := by simp [e]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, add_sub_cancel_left, he, one_pow] at h0 h1
  have ha : a ≠ 0 := fun h ↦ hc (by rw [h, zero_mul] at h0; exact h0)
  have hpow : (lam ^ 2) ^ (-(((n : ℝ) - 2 * γ) / 2)) =
      (lam ^ 2 + 1) ^ (-(((n : ℝ) - 2 * γ) / 2)) :=
    mul_left_cancel₀ ha (h0.symm.trans h1)
  have hstrict : (lam ^ 2 + 1) ^ (-(((n : ℝ) - 2 * γ) / 2)) <
      (lam ^ 2) ^ (-(((n : ℝ) - 2 * γ) / 2)) :=
    Real.rpow_lt_rpow_of_neg (sq_pos_of_pos hlam) (by linarith) (by linarith)
  linarith

/-! ### 6. Canonical standard Lean axioms Predicates for Beckner (1993) and Lieb (1983) -/

/-- **Beckner's (1993) sharp fractional Sobolev inequality on $\mathbb{S}^n$** (canonical (Lean with
standard axioms)
`Prop` predicate) with equality characterized by `IsBecknerSphereSobolevExtremal`. -/
def BecknerSphereSobolev (n : ℕ) (γ : ℝ) : Prop :=
  ∀ (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ), Continuous f → HasSphericalHarmonicExpansion n f Y →
    Summable (fun l ↦ gjmsEigenvalue n γ l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) →
    becknerSobolevConst n γ *
        (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ)) ∂σ[n]) ^
          (((n : ℝ) - 2 * γ) / (n : ℝ)) ≤ gjmsQuadraticForm n γ Y ∧
    (becknerSobolevConst n γ *
        (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ)) ∂σ[n]) ^
          (((n : ℝ) - 2 * γ) / (n : ℝ)) =
      gjmsQuadraticForm n γ Y ↔ IsBecknerSphereSobolevExtremal n γ f)

@[simp, grind =]
theorem becknerSphereSobolev_iff (n : ℕ) (γ : ℝ) :
    BecknerSphereSobolev n γ ↔
      ∀ (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ), Continuous f → HasSphericalHarmonicExpansion n f Y →
        Summable (fun l ↦ gjmsEigenvalue n γ l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) →
        becknerSobolevConst n γ *
            (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ)) ∂σ[n]) ^
              (((n : ℝ) - 2 * γ) / (n : ℝ)) ≤ gjmsQuadraticForm n γ Y ∧
        (becknerSobolevConst n γ *
            (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ)) ∂σ[n]) ^
              (((n : ℝ) - 2 * γ) / (n : ℝ)) =
          gjmsQuadraticForm n γ Y ↔ IsBecknerSphereSobolevExtremal n γ f) := by rfl

/-- **Beckner's (1993) sharp Moser–Trudinger–Onofri inequality on $\mathbb{S}^n$** (canonical
(under standard Lean axioms) `Prop` predicate) with equality characterized by
`IsBecknerSphereOnofriExtremal`. -/
def BecknerSphereOnofri (n : ℕ) : Prop :=
  ∀ (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ), Continuous f → HasSphericalHarmonicExpansion n f Y →
    Summable (fun l ↦ gjmsEigenvalue n ((n : ℝ) / 2) l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) →
    Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean n f) ∂σ[n]) ≤
      becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ∧
    (Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean n f) ∂σ[n]) =
      becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ↔
      IsBecknerSphereOnofriExtremal n f)

@[simp, grind =]
theorem becknerSphereOnofri_iff (n : ℕ) :
    BecknerSphereOnofri n ↔
      ∀ (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ), Continuous f → HasSphericalHarmonicExpansion n f Y →
        Summable (fun l ↦ gjmsEigenvalue n ((n : ℝ) / 2) l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) →
        Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean n f) ∂σ[n]) ≤
          becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ∧
        (Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean n f) ∂σ[n]) =
          becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ↔
          IsBecknerSphereOnofriExtremal n f) := by rfl

/-- **Lieb's (1983) sharp fractional Sobolev inequality on $\mathbb{R}^n$** (canonical (Lean with
standard axioms)
`Prop` predicate) with equality characterized by `IsLiebEuclideanSobolevExtremal`. -/
def LiebEuclideanSobolev (n : ℕ) (γ : ℝ) : Prop :=
  ∀ f : 𝔼[n] → ℝ, Continuous f →
    Integrable (fun x ↦ |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) →
    Integrable (fun ξ : 𝔼[n] ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * γ) *
      ‖FourierTransform.fourier (fun x ↦ (f x : ℂ)) ξ‖ ^ 2) →
    becknerSobolevConst n γ *
        (∫ x : 𝔼[n], |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) ^
          (((n : ℝ) - 2 * γ) / (n : ℝ)) ≤ fractionalLaplacianEnergy n γ f ∧
    (becknerSobolevConst n γ *
        (∫ x : 𝔼[n], |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) ^
          (((n : ℝ) - 2 * γ) / (n : ℝ)) =
      fractionalLaplacianEnergy n γ f ↔ IsLiebEuclideanSobolevExtremal n γ f)

@[simp, grind =]
theorem liebEuclideanSobolev_iff (n : ℕ) (γ : ℝ) :
    LiebEuclideanSobolev n γ ↔
      ∀ f : 𝔼[n] → ℝ, Continuous f →
        Integrable (fun x ↦ |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) →
        Integrable (fun ξ : 𝔼[n] ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * γ) *
          ‖FourierTransform.fourier (fun x ↦ (f x : ℂ)) ξ‖ ^ 2) →
        becknerSobolevConst n γ *
            (∫ x : 𝔼[n], |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) ^
              (((n : ℝ) - 2 * γ) / (n : ℝ)) ≤ fractionalLaplacianEnergy n γ f ∧
        (becknerSobolevConst n γ *
            (∫ x : 𝔼[n], |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) ^
              (((n : ℝ) - 2 * γ) / (n : ℝ)) =
          fractionalLaplacianEnergy n γ f ↔ IsLiebEuclideanSobolevExtremal n γ f) := by rfl

/-! ### 7. Scaled Onofri, Classical Order-1/2 Consequences, and Constant-Mode Equalities -/

/-- **Scaled Beckner–Onofri inequality**: applying `BecknerSphereOnofri n` to $s f$ gives the
sharp $s$-scaled exponential trace bound and equality characterization. -/
theorem becknerSphereOnofri_scaled {n : ℕ} (hBO : BecknerSphereOnofri n) {s : ℝ}
    {f : 𝕊[n] → ℝ} {Y : ℕ → 𝕊[n] → ℝ} (hf : Continuous f)
    (hY : HasSphericalHarmonicExpansion n f Y)
    (hsum : Summable (fun l ↦
      gjmsEigenvalue n ((n : ℝ) / 2) l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n])) :
    Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (s * (f ξ - sphereMean n f)) ∂σ[n]) ≤
      s ^ 2 * becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ∧
    (Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (s * (f ξ - sphereMean n f)) ∂σ[n]) =
      s ^ 2 * becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ↔
      IsBecknerSphereOnofriExtremal n (s • f)) := by
  have hsum_s : Summable (fun l ↦ gjmsEigenvalue n ((n : ℝ) / 2) l *
      ∫ ξ, (s * Y l ξ) ^ 2 ∂σ[n]) := by
    have hcongr : (fun l ↦
          gjmsEigenvalue n ((n : ℝ) / 2) l * ∫ ξ, (s * Y l ξ) ^ 2 ∂σ[n]) =
        fun l ↦ s ^ 2 * (gjmsEigenvalue n ((n : ℝ) / 2) l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) := by
      ext l; simp_rw [mul_pow, MeasureTheory.integral_const_mul]; ring
    rw [hcongr]; exact hsum.mul_left (s ^ 2)
  have hinst := hBO (fun ξ ↦ s * f ξ) (fun l ξ ↦ s * Y l ξ)
    (continuous_const.mul hf) (hY.const_mul s) hsum_s
  have hmean : ∀ ξ,
      s * f ξ - sphereMean n (fun η ↦ s * f η) = s * (f ξ - sphereMean n f) := by
    intro ξ; rw [sphereMean_const_mul]; ring
  simp_rw [hmean] at hinst; rw [gjmsQuadraticForm_const_mul] at hinst
  have hrhs : becknerOnofriConst n * (s ^ 2 * gjmsQuadraticForm n ((n : ℝ) / 2) Y) =
      s ^ 2 * becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y := by ring
  rw [hrhs] at hinst; exact hinst

/-- **Classical order-$2$ conformal-Laplacian Sobolev inequality on $\mathbb{S}^n$ ($n \ge 3$)** as
the $\gamma = 1$ specialization of `BecknerSphereSobolev n 1`. -/
theorem becknerSphereSobolev_one {n : ℕ} (hn : 3 ≤ n) (hBS : BecknerSphereSobolev n 1)
    {f : 𝕊[n] → ℝ} {Y : ℕ → 𝕊[n] → ℝ} (hf : Continuous f)
    (hY : HasSphericalHarmonicExpansion n f Y)
    (hsum : Summable (fun l : ℕ ↦
      ((l : ℝ) * ((l : ℝ) + (n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 2) / 4) *
        ∫ ξ, (Y l ξ) ^ 2 ∂σ[n])) :
    (n : ℝ) * ((n : ℝ) - 2) / 4 * (TauCeti.roundSphereVolume n) ^ (2 / (n : ℝ)) *
        (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂σ[n]) ^ (((n : ℝ) - 2) / (n : ℝ)) ≤
      ∑' l : ℕ, ((l : ℝ) * ((l : ℝ) + (n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 2) / 4) *
        ∫ ξ, (Y l ξ) ^ 2 ∂σ[n] := by
  have heig : ∀ l, gjmsEigenvalue n 1 l =
      (l : ℝ) * ((l : ℝ) + (n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 2) / 4 :=
    fun l ↦ gjmsEigenvalue_one l (by omega)
  have hsum' : Summable (fun l ↦ gjmsEigenvalue n 1 l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) := by
    simpa only [heig] using hsum
  have h := (hBS f Y hf hY hsum').1
  rw [becknerSobolevConst_one hn, gjmsQuadraticForm_def, mul_one] at h
  simpa only [heig] using h

/-- **Classical order-$1$ Escobar fractional trace inequality on $\mathbb{S}^n$ ($n \ge 2$)** as
the $\gamma = 1/2$ specialization of `BecknerSphereSobolev n (1 / 2)`. -/
theorem becknerSphereSobolev_half {n : ℕ} (hn : 2 ≤ n) (hBS : BecknerSphereSobolev n (1 / 2))
    {f : 𝕊[n] → ℝ} {Y : ℕ → 𝕊[n] → ℝ} (hf : Continuous f)
    (hY : HasSphericalHarmonicExpansion n f Y)
    (hsum : Summable (fun l : ℕ ↦
      ((l : ℝ) + ((n : ℝ) - 1) / 2) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n])) :
    ((n : ℝ) - 1) / 2 * (TauCeti.roundSphereVolume n) ^ (1 / (n : ℝ)) *
        (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 1)) ∂σ[n]) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ∑' l : ℕ, ((l : ℝ) + ((n : ℝ) - 1) / 2) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n] := by
  have heig : ∀ l, gjmsEigenvalue n (1 / 2) l = (l : ℝ) + ((n : ℝ) - 1) / 2 :=
    fun l ↦ gjmsEigenvalue_half l (by omega)
  have hsum' : Summable (fun l ↦ gjmsEigenvalue n (1 / 2) l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) := by
    simpa only [heig] using hsum
  have h := (hBS f Y hf hY hsum').1
  rw [becknerSobolevConst_half hn, gjmsQuadraticForm_def,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num] at h
  simpa only [heig] using h

/-- **Classical Moser–Onofri inequality on $\mathbb{S}^2$** ($n = 2$ specialization of
`BecknerSphereOnofri 2`), with sharp constant $1 / (16\pi)$ and spectral multiplier $l(l + 1)$. -/
theorem becknerSphereOnofri_two (hBO : BecknerSphereOnofri 2)
    {f : 𝕊[2] → ℝ} {Y : ℕ → 𝕊[2] → ℝ} (hf : Continuous f)
    (hY : HasSphericalHarmonicExpansion 2 f Y)
    (hsum : Summable (fun l : ℕ ↦ (l : ℝ) * ((l : ℝ) + 1) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[2])) :
    Real.log ((4 * Real.pi)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean 2 f) ∂σ[2]) ≤
      1 / (16 * Real.pi) * ∑' l : ℕ, (l : ℝ) * ((l : ℝ) + 1) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[2] := by
  have heig : ∀ l, gjmsEigenvalue 2 (((2 : ℕ) : ℝ) / 2) l = (l : ℝ) * ((l : ℝ) + 1) := by
    intro l; rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, gjmsEigenvalue_one l (by omega)]
    push_cast; ring
  have hsum' : Summable (fun l ↦ gjmsEigenvalue 2 (((2 : ℕ) : ℝ) / 2) l *
      ∫ ξ, (Y l ξ) ^ 2 ∂σ[2]) := by simpa only [heig] using hsum
  have h := (hBO f Y hf hY hsum').1
  rw [roundSphereVolume_two, becknerOnofriConst_two, gjmsQuadraticForm_def] at h
  simpa only [heig] using h

/-- **Classical Lebedev–Milin inequality on $\mathbb{S}^1$** ($n = 1$ specialization of
`BecknerSphereOnofri 1`), with sharp constant $1 / (4\pi)$ and spectral multiplier $l$. -/
theorem becknerSphereOnofri_one (hBO : BecknerSphereOnofri 1)
    {f : 𝕊[1] → ℝ} {Y : ℕ → 𝕊[1] → ℝ} (hf : Continuous f)
    (hY : HasSphericalHarmonicExpansion 1 f Y)
    (hsum : Summable (fun l : ℕ ↦ (l : ℝ) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[1])) :
    Real.log ((2 * Real.pi)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean 1 f) ∂σ[1]) ≤
      1 / (4 * Real.pi) * ∑' l : ℕ, (l : ℝ) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[1] := by
  have heig : ∀ l, gjmsEigenvalue 1 (((1 : ℕ) : ℝ) / 2) l = (l : ℝ) := by
    intro l; rw [show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num, gjmsEigenvalue_half l (by omega)]
    push_cast; ring
  have hsum' : Summable (fun l ↦ gjmsEigenvalue 1 (((1 : ℕ) : ℝ) / 2) l *
      ∫ ξ, (Y l ξ) ^ 2 ∂σ[1]) := by simpa only [heig] using hsum
  have h := (hBO f Y hf hY hsum').1
  rw [roundSphereVolume_one, becknerOnofriConst_one, gjmsQuadraticForm_def] at h
  simpa only [heig] using h

/-- **Classical Aubin–Talenti Euclidean Sobolev inequality on $\mathbb{R}^n$ ($n \ge 3$)** as the
$\gamma = 1$ specialization of `LiebEuclideanSobolev n 1`. -/
theorem liebEuclideanSobolev_one {n : ℕ} (hn : 3 ≤ n) (hL : LiebEuclideanSobolev n 1)
    {f : 𝔼[n] → ℝ} (hf : Continuous f)
    (hLp : Integrable (fun x ↦ |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))))
    (hE : Integrable (fun ξ : 𝔼[n] ↦ (2 * Real.pi * ‖ξ‖) ^ (2 : ℝ) *
      ‖FourierTransform.fourier (fun x ↦ (f x : ℂ)) ξ‖ ^ 2)) :
    (n : ℝ) * ((n : ℝ) - 2) / 4 * (TauCeti.roundSphereVolume n) ^ (2 / (n : ℝ)) *
        (∫ x : 𝔼[n], |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))) ^ (((n : ℝ) - 2) / (n : ℝ)) ≤
      fractionalLaplacianEnergy n 1 f := by
  have hLp' : Integrable (fun x ↦ |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * 1))) := by
    simpa only [mul_one] using hLp
  have hE' : Integrable (fun ξ : 𝔼[n] ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * (1 : ℝ)) *
      ‖FourierTransform.fourier (fun x ↦ (f x : ℂ)) ξ‖ ^ 2) := by
    simpa only [mul_one] using hE
  have h := (hL f hf hLp' hE').1
  rw [becknerSobolevConst_one hn, mul_one] at h; exact h

/-- **Unconditional constant-function equality in Beckner's sphere Sobolev inequality**: for
$0 < \gamma < n/2$ and any constant $f \equiv c$ with expansion `constHarmonicExpansion n c`,
both sides of the Beckner sphere Sobolev inequality are unconditionally equal. -/
theorem becknerSphereSobolev_const_eq {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγn : γ < (n : ℝ) / 2)
    (c : ℝ) :
    becknerSobolevConst n γ *
        (∫ _ξ : 𝕊[n], |c| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ)) ∂σ[n]) ^
          (((n : ℝ) - 2 * γ) / (n : ℝ)) =
      gjmsQuadraticForm n γ (constHarmonicExpansion n c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 2 * γ := by linarith
  have harea_pos : 0 < TauCeti.roundSphereVolume n := TauCeti.roundSphereVolume_pos n
  have hrhs : gjmsQuadraticForm n γ (constHarmonicExpansion n c) =
      Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
        (TauCeti.roundSphereVolume n * c ^ 2) := by
    rw [gjmsQuadraticForm_def, tsum_eq_single 0]
    · rw [gjmsEigenvalue_zero]
      simp only [constHarmonicExpansion_zero, MeasureTheory.integral_const, smul_eq_mul,
        toSphere_real_univ_eq_roundSphereVolume]
    · intro l hl; cases l with
      | zero => exact absurd rfl hl
      | succ l => simp
  rw [hrhs, MeasureTheory.integral_const, smul_eq_mul, toSphere_real_univ_eq_roundSphereVolume,
    Real.mul_rpow harea_pos.le (Real.rpow_nonneg (abs_nonneg c) _),
    ← Real.rpow_mul (abs_nonneg c)]
  have hexp_c : 2 * (n : ℝ) / ((n : ℝ) - 2 * γ) * (((n : ℝ) - 2 * γ) / (n : ℝ)) = 2 := by
    field_simp [hn_pos.ne', hsub_pos.ne']
  have hexp_ω : 2 * γ / (n : ℝ) + ((n : ℝ) - 2 * γ) / (n : ℝ) = 1 := by
    field_simp [hn_pos.ne']; ring
  rw [hexp_c, Real.rpow_two, sq_abs, becknerSobolevConst_def]
  calc Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
        TauCeti.roundSphereVolume n ^ (2 * γ / (n : ℝ)) *
        (TauCeti.roundSphereVolume n ^ (((n : ℝ) - 2 * γ) / (n : ℝ)) * c ^ 2)
      = Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
        ((TauCeti.roundSphereVolume n ^ (2 * γ / (n : ℝ)) *
          TauCeti.roundSphereVolume n ^ (((n : ℝ) - 2 * γ) / (n : ℝ))) * c ^ 2) := by ring
    _ = Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
        (TauCeti.roundSphereVolume n * c ^ 2) := by
        rw [← Real.rpow_add harea_pos, hexp_ω, Real.rpow_one]

/-- **Unconditional constant-function equality in Beckner's sphere Onofri inequality**: for any
$n \in \mathbb{N}$ and constant $f \equiv c$ with expansion `constHarmonicExpansion n c`, both
sides of the Beckner–Onofri inequality unconditionally equal $0$. -/
theorem becknerSphereOnofri_const_eq (n : ℕ) (c : ℝ) :
    Real.log ((TauCeti.roundSphereVolume n)⁻¹ *
        ∫ _ξ : 𝕊[n], Real.exp (c - sphereMean n (fun _ ↦ c)) ∂σ[n]) = 0 ∧
      becknerOnofriConst n *
        gjmsQuadraticForm n ((n : ℝ) / 2) (constHarmonicExpansion n c) = 0 := by
  constructor
  · rw [sphereMean_const, sub_self, Real.exp_zero, MeasureTheory.integral_const, smul_eq_mul,
      mul_one, toSphere_real_univ_eq_roundSphereVolume,
      inv_mul_cancel₀ (TauCeti.roundSphereVolume_pos n).ne', Real.log_one]
  · have hq : gjmsQuadraticForm n ((n : ℝ) / 2) (constHarmonicExpansion n c) = 0 := by
      rw [gjmsQuadraticForm_def, tsum_eq_single 0]
      · simp
      · intro l hl; cases l with
        | zero => exact absurd rfl hl
        | succ l => simp
    rw [hq, mul_zero]

end TauCeti.Sobolev
