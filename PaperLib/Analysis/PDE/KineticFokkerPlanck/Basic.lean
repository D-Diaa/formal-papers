module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Basis

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Oscillator

/-!
# Linearized Kinetic Fokker–Planck Operator and Hermite Spectral Coercivity

Velocity-space spectral theory of $\mathcal{L} g = \Delta_v g - \frac{1}{4}|v|^2 g + \frac{d}{2} g$
on $L^2(\mathbb{R}^d, \mathbb{C})$ relative to the standard Maxwellian
$M_d(v) = (2\pi)^{-d/2} e^{-|v|^2/2}$: dilated Hermite Hilbert basis and ladder identities, exact
eigenvalues and divergence form, macro–micro orthogonal projections, sharp Dirichlet coercivity,
harmonic-oscillator identity, and two-sided physical-vs-spectral weighted energy equivalence.

## Main declarations

* `maxwellian`, `sqrtMaxwellian`, `velWeight`, `integral_maxwellian`,
  `hasFDerivAt_sqrtMaxwellian`: standard Maxwellian density, square root, and velocity weight.
* `kfpHermite1D`, `deriv_kfpHermite1D_add_half_mul`, `neg_deriv_kfpHermite1D_add_half_mul`,
  `mul_kfpHermite1D`, `deriv_kfpHermite1D`, `kfpHermiteFun`,
  `fderiv_kfpHermiteFun_single_add_half`, `neg_fderiv_kfpHermiteFun_single_add_half`,
  `mul_coord_kfpHermiteFun`, `fderiv_kfpHermiteFun_single`, `kfpDilation1D`, `kfpHermiteBasis1D`,
  `kfpHermiteBasis`, `coeFn_kfpHermiteBasis`, `coeFn_mul_coord_kfpHermiteBasis`: unitary velocity
  dilation, $d$-dimensional dilated Hermite basis, and creation/position/derivative ladders.
* `kfpOpPt`, `kfpOpPt_kfpHermiteFun`, `kfpOpPt_eq_divergence`: pointwise operator $\mathcal{L}$,
  Hermite eigenvalue identity, and weighted divergence representation.
* `macroA`, `macroB`, `projP0`, `projP1`, `projP`, `microP0`, `microP`,
  `norm_sq_eq_macro_add_micro`, `norm_sq_microP0`: macro–micro orthogonal projections and
  Pythagorean identities.
* `kfpDirichletForm`, `kfpNuEnergy`, `kfpDirichletForm_eq_zero_iff`,
  `kfpDirichletForm_ge_half_kfpNuEnergy_microP0`,
  `kfpDirichletForm_ge_two_thirds_kfpNuEnergy_microP`,
  `kfpDirichletForm_finset_sum_eq_integral`, `kfpDirichletForm_finset_sum_eq_grad_integral`,
  `integral_grad_sq_add_quarter_vel_sq_finset_sum`, `kfpNuEnergy_finset_sum_equiv_physical`:
  spectral Dirichlet form, sharp coercivity, finite-combination integration by parts, harmonic
  oscillator identity, and physical weighted energy equivalence.
* `kfp_witness_dim3_kernel`, `kfp_witness_dim3_first_shell`, `kfp_witness_dim3_micro`:
  non-vacuity and sharpness witnesses in dimension $d = 3$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Real
open scoped ENNReal InnerProductSpace Topology

local notation "μ[" d "]" => Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)

/-! ### Maxwellian, velocity weight, and dilated Hermite functions -/

section Maxwellian

/-- Standard $d$-dimensional Maxwellian density $M_d(v) = (2\pi)^{-d/2} \exp(-|v|^2/2)$. -/
def maxwellian (d : ℕ) (v : Fin d → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(∑ i : Fin d, (v i) ^ 2) / 2)

/-- Defining formula for `maxwellian`. -/
lemma maxwellian_def (d : ℕ) (v : Fin d → ℝ) :
    maxwellian d v = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      Real.exp (-(∑ i : Fin d, (v i) ^ 2) / 2) := maxwellian.eq_1 d v

/-- Positive square root $\sqrt{M_d(v)} = (2\pi)^{-d/4} \exp(-|v|^2/4)$. -/
def sqrtMaxwellian (d : ℕ) (v : Fin d → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 4) * Real.exp (-(∑ i : Fin d, (v i) ^ 2) / 4)

/-- Defining formula for `sqrtMaxwellian`. -/
lemma sqrtMaxwellian_def (d : ℕ) (v : Fin d → ℝ) :
    sqrtMaxwellian d v = (2 * Real.pi) ^ (-(d : ℝ) / 4) *
      Real.exp (-(∑ i : Fin d, (v i) ^ 2) / 4) := sqrtMaxwellian.eq_1 d v

/-- `maxwellian` is strictly positive everywhere. -/
lemma maxwellian_pos (d : ℕ) (v : Fin d → ℝ) : 0 < maxwellian d v := by
  rw [maxwellian_def]; exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- `sqrtMaxwellian` is strictly positive everywhere. -/
lemma sqrtMaxwellian_pos (d : ℕ) (v : Fin d → ℝ) : 0 < sqrtMaxwellian d v := by
  rw [sqrtMaxwellian_def]; exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- Squaring `sqrtMaxwellian` recovers `maxwellian`. -/
@[simp] lemma sqrtMaxwellian_sq (d : ℕ) (v : Fin d → ℝ) :
    (sqrtMaxwellian d v) ^ 2 = maxwellian d v := by
  rw [sqrtMaxwellian_def, maxwellian_def, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), sq (Real.exp _), ← Real.exp_add]
  congr 1 <;> congr 1 <;> [push_cast; skip] <;> ring

/-- Product factorization of `maxwellian`. -/
lemma maxwellian_eq_prod (d : ℕ) (v : Fin d → ℝ) :
    maxwellian d v = ∏ i : Fin d, ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(v i) ^ 2 / 2)) := by
  rw [maxwellian_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Finset.sum_div,
    ← Finset.sum_neg_distrib]; congr 1; congr 1; ring

/-- Product factorization of `sqrtMaxwellian`. -/
lemma sqrtMaxwellian_eq_prod (d : ℕ) (v : Fin d → ℝ) :
    sqrtMaxwellian d v =
      ∏ i : Fin d, ((2 * Real.pi) ^ (-(1 / 4 : ℝ)) * Real.exp (-(v i) ^ 2 / 4)) := by
  rw [sqrtMaxwellian_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Finset.sum_div,
    ← Finset.sum_neg_distrib]; congr 1; congr 1; ring

/-- The standard Maxwellian integrates to $1$ over $\mathbb{R}^d$. -/
theorem integral_maxwellian (d : ℕ) : ∫ v : Fin d → ℝ, maxwellian d v ∂μ[d] = 1 := by
  simp_rw [maxwellian_eq_prod]
  rw [integral_fintype_prod_eq_prod
    (f := fun (_ : Fin d) (x : ℝ) ↦ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2))]
  have h1d : ∫ x : ℝ, (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [integral_const_mul, show ∫ x : ℝ, Real.exp (-x ^ 2 / 2) = Real.sqrt (2 * Real.pi) from by
      have h := integral_gaussian (1 / 2 : ℝ)
      rw [show (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) = fun x ↦ Real.exp (-x ^ 2 / 2) from
        funext fun x ↦ by congr 1; ring] at h
      rw [h]; congr 1; ring,
      Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]; norm_num
  rw [Finset.prod_const, h1d, one_pow]

/-- Fréchet derivative of `sqrtMaxwellian d` at $v \in \mathbb{R}^d$. -/
lemma hasFDerivAt_sqrtMaxwellian (d : ℕ) (v : Fin d → ℝ) :
    HasFDerivAt (sqrtMaxwellian d)
      ((-(1 / 2 : ℝ) * sqrtMaxwellian d v) •
        ∑ j : Fin d, (v j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) v := by
  have hsq : HasFDerivAt (fun w : Fin d → ℝ ↦ ∑ j : Fin d, (w j) ^ 2)
      (∑ j : Fin d,
        (2 * v j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) v := by
    simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ by
      simpa [pow_one, mul_comm] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).hasFDerivAt (x := v)).pow 2
  have hinner : HasFDerivAt (fun w : Fin d → ℝ ↦ -(∑ j : Fin d, (w j) ^ 2) / 4)
      ((-(1 / 4 : ℝ)) • ∑ j : Fin d,
        (2 * v j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) v := by
    have h := hsq.const_mul (-(1 / 4 : ℝ))
    rwa [show (fun w : Fin d → ℝ ↦ -(1 / 4 : ℝ) * ∑ j : Fin d, (w j) ^ 2) =
      fun w ↦ -(∑ j : Fin d, (w j) ^ 2) / 4 from funext fun w ↦ by ring] at h
  rw [show sqrtMaxwellian d = fun w ↦ (2 * Real.pi) ^ (-(d : ℝ) / 4) *
    Real.exp (-(∑ j : Fin d, (w j) ^ 2) / 4) from funext (sqrtMaxwellian_def d)]
  convert (hinner.exp).const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 4)) using 1
  ext u
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic velocity weight $\nu(v) = 1 + \sum_i v_i^2$. -/
def velWeight {d : ℕ} (v : Fin d → ℝ) : ℝ := 1 + ∑ i : Fin d, (v i) ^ 2

/-- Defining formula for `velWeight`. -/
lemma velWeight_def {d : ℕ} (v : Fin d → ℝ) : velWeight v = 1 + ∑ i : Fin d, (v i) ^ 2 :=
  velWeight.eq_1 v

/-- `velWeight` is bounded below by $1$. -/
lemma one_le_velWeight {d : ℕ} (v : Fin d → ℝ) : 1 ≤ velWeight v := by
  rw [velWeight_def]; linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (v i)]

/-- `velWeight` is strictly positive everywhere. -/
lemma velWeight_pos {d : ℕ} (v : Fin d → ℝ) : 0 < velWeight v :=
  lt_of_lt_of_le zero_lt_one (one_le_velWeight v)

/-- One-dimensional dilated Hermite eigenfunction $\phi_n(v) = 2^{-1/4} \psi_n(v / \sqrt{2})$. -/
def kfpHermite1D (n : ℕ) (v : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 / 4 : ℝ)) * TauCeti.hermiteFunction n (v / Real.sqrt 2)

/-- Defining formula for `kfpHermite1D`. -/
lemma kfpHermite1D_def (n : ℕ) (v : ℝ) :
    kfpHermite1D n v = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * TauCeti.hermiteFunction n (v / Real.sqrt 2) :=
  kfpHermite1D.eq_1 n v

/-- Zeroth dilated Hermite function equals the one-dimensional $\sqrt{M_1(v)}$. -/
@[simp] lemma kfpHermite1D_zero (v : ℝ) :
    kfpHermite1D 0 v = (2 * Real.pi) ^ (-(1 / 4 : ℝ)) * Real.exp (-v ^ 2 / 4) := by
  rw [kfpHermite1D_def, TauCeti.hermiteFunction_zero,
    show -((v / Real.sqrt 2) ^ 2 / 2) = -v ^ 2 / 4 by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring]
  have hconst : (2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt (Real.sqrt Real.pi) =
      (2 * Real.pi) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le]; congr 2; norm_num
  linear_combination Real.exp (-v ^ 2 / 4) * hconst

/-- First dilated Hermite function equals $v \phi_0(v)$. -/
@[simp] lemma kfpHermite1D_one (v : ℝ) : kfpHermite1D 1 v = v * kfpHermite1D 0 v := by
  rw [kfpHermite1D_def, kfpHermite1D_def, TauCeti.hermiteFunction_one]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num); field_simp

/-- Second dilated Hermite function equals $((v^2 - 1) / \sqrt{2}) \phi_0(v)$. -/
lemma kfpHermite1D_two (v : ℝ) :
    kfpHermite1D 2 v = (v ^ 2 - 1) / Real.sqrt 2 * kfpHermite1D 0 v := by
  rw [kfpHermite1D_def, kfpHermite1D_def, TauCeti.hermiteFunction_two, TauCeti.hermiteFunction_zero,
    div_mul_cancel₀ v (Real.sqrt_ne_zero'.mpr (by norm_num)), Real.sqrt_mul (by norm_num)]; ring

/-- Smoothness of `kfpHermite1D n`. -/
lemma contDiff_kfpHermite1D (n : ℕ) : ContDiff ℝ ⊤ (kfpHermite1D n) := by
  rw [show kfpHermite1D n = fun v : ℝ ↦ (2 : ℝ) ^ (-(1 / 4 : ℝ)) *
      TauCeti.hermiteFunction n (v / Real.sqrt 2) from funext (kfpHermite1D_def n)]
  exact contDiff_const.mul ((TauCeti.contDiff_hermiteFunction n).comp
    (contDiff_id.div_const (Real.sqrt 2)))

private lemma deriv_kfpHermite1D_eq_scaled (n : ℕ) (v : ℝ) :
    deriv (kfpHermite1D n) v = (2 : ℝ) ^ (-(1 / 4 : ℝ)) *
      ((Real.sqrt 2)⁻¹ * deriv (TauCeti.hermiteFunction n) (v / Real.sqrt 2)) := by
  rw [show kfpHermite1D n = fun y : ℝ ↦ (2 : ℝ) ^ (-(1 / 4 : ℝ)) *
      TauCeti.hermiteFunction n ((Real.sqrt 2)⁻¹ * y) from
    funext fun y ↦ by rw [kfpHermite1D_def, div_eq_inv_mul y (Real.sqrt 2)],
    deriv_const_mul_field']; dsimp only
  rw [deriv_comp_mul_left, smul_eq_mul, ← div_eq_inv_mul v (Real.sqrt 2)]

private lemma inv_sqrt_two_mul_div (v : ℝ) :
    (Real.sqrt 2)⁻¹ * (v / Real.sqrt 2) = (1 / 2 : ℝ) * v := by
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm (Real.sqrt 2)⁻¹, mul_assoc, ← mul_inv,
    Real.mul_self_sqrt (by norm_num)]; ring

/-- Annihilation identity: $\phi_n'(v) + \frac{1}{2} v \phi_n(v) = \sqrt{n}\,\phi_{n-1}(v)$. -/
lemma deriv_kfpHermite1D_add_half_mul (n : ℕ) (v : ℝ) :
    deriv (kfpHermite1D n) v + (1 / 2 : ℝ) * v * kfpHermite1D n v =
      Real.sqrt (n : ℝ) * kfpHermite1D (n - 1) v := by
  rw [deriv_kfpHermite1D_eq_scaled, kfpHermite1D_def, kfpHermite1D_def]
  have hann := TauCeti.mul_add_deriv_hermiteFunction n (v / Real.sqrt 2)
  rw [Real.sqrt_mul (by norm_num)] at hann
  have hmul := congrArg ((Real.sqrt 2)⁻¹ * ·) hann
  rw [mul_add, ← mul_assoc, inv_sqrt_two_mul_div, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul] at hmul
  linear_combination (2 : ℝ) ^ (-(1 / 4 : ℝ)) * hmul

/-- Creation identity: $-\phi_n'(v) + \frac{1}{2} v \phi_n(v) = \sqrt{n + 1}\,\phi_{n+1}(v)$. -/
lemma neg_deriv_kfpHermite1D_add_half_mul (n : ℕ) (v : ℝ) :
    -deriv (kfpHermite1D n) v + (1 / 2 : ℝ) * v * kfpHermite1D n v =
      Real.sqrt ((n : ℝ) + 1) * kfpHermite1D (n + 1) v := by
  rw [deriv_kfpHermite1D_eq_scaled, kfpHermite1D_def, kfpHermite1D_def]
  have hcr := TauCeti.mul_sub_deriv_hermiteFunction n (v / Real.sqrt 2)
  rw [Real.sqrt_mul (by norm_num)] at hcr
  have hmul := congrArg ((Real.sqrt 2)⁻¹ * ·) hcr
  rw [mul_sub, ← mul_assoc, inv_sqrt_two_mul_div, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul] at hmul
  linear_combination (2 : ℝ) ^ (-(1 / 4 : ℝ)) * hmul

/-- Position ladder: $v \phi_n(v) = \sqrt{n + 1}\,\phi_{n+1}(v) + \sqrt{n}\,\phi_{n-1}(v)$. -/
lemma mul_kfpHermite1D (n : ℕ) (v : ℝ) :
    v * kfpHermite1D n v =
      Real.sqrt ((n : ℝ) + 1) * kfpHermite1D (n + 1) v +
        Real.sqrt (n : ℝ) * kfpHermite1D (n - 1) v := by
  linear_combination neg_deriv_kfpHermite1D_add_half_mul n v + deriv_kfpHermite1D_add_half_mul n v

/-- Derivative ladder:
$\phi_n'(v) = \frac{1}{2}\bigl(\sqrt{n}\,\phi_{n-1}(v) - \sqrt{n + 1}\,\phi_{n+1}(v)\bigr)$. -/
lemma deriv_kfpHermite1D (n : ℕ) (v : ℝ) :
    deriv (kfpHermite1D n) v =
      (1 / 2 : ℝ) * (Real.sqrt (n : ℝ) * kfpHermite1D (n - 1) v -
        Real.sqrt ((n : ℝ) + 1) * kfpHermite1D (n + 1) v) := by
  linear_combination
    (1 / 2 : ℝ) * deriv_kfpHermite1D_add_half_mul n v -
      (1 / 2 : ℝ) * neg_deriv_kfpHermite1D_add_half_mul n v

/-- Multi-index $d$-dimensional dilated Hermite function $\phi_k(v) = \prod_i \phi_{k_i}(v_i)$. -/
def kfpHermiteFun (d : ℕ) (k : Fin d → ℕ) (v : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, kfpHermite1D (k i) (v i)

/-- Defining formula for `kfpHermiteFun`. -/
lemma kfpHermiteFun_def (d : ℕ) (k : Fin d → ℕ) (v : Fin d → ℝ) :
    kfpHermiteFun d k v = ∏ i : Fin d, kfpHermite1D (k i) (v i) := kfpHermiteFun.eq_1 d k v

/-- Zeroth multi-index Hermite function equals `sqrtMaxwellian`. -/
@[simp] lemma kfpHermiteFun_zero (d : ℕ) (v : Fin d → ℝ) :
    kfpHermiteFun d 0 v = sqrtMaxwellian d v := by
  rw [kfpHermiteFun_def, sqrtMaxwellian_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ kfpHermite1D_zero (v i)

private lemma kfpHermiteFun_single_eq (d : ℕ) (i : Fin d) (m : ℕ) (v : Fin d → ℝ) :
    kfpHermiteFun d (Pi.single i m) v * kfpHermite1D 0 (v i) =
      kfpHermite1D m (v i) * sqrtMaxwellian d v := by
  rw [kfpHermiteFun_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.single_eq_same,
    ← kfpHermiteFun_zero, kfpHermiteFun_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    show ∏ j ∈ Finset.univ.erase i, kfpHermite1D ((Pi.single i m : Fin d → ℕ) j) (v j) =
      ∏ j ∈ Finset.univ.erase i, kfpHermite1D 0 (v j) from
      Finset.prod_congr rfl fun j hj ↦ by rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]]
  simp only [Pi.zero_apply]; ring

/-- First-order multi-index Hermite function `Pi.single i 1` equals $v_i \sqrt{M_d(v)}$. -/
@[simp] lemma kfpHermiteFun_single (d : ℕ) (i : Fin d) (v : Fin d → ℝ) :
    kfpHermiteFun d (Pi.single i 1) v = v i * sqrtMaxwellian d v := by
  have h := kfpHermiteFun_single_eq d i 1 v; rw [kfpHermite1D_one] at h
  exact mul_right_cancel₀ (b := kfpHermite1D 0 (v i))
    (by rw [kfpHermite1D_zero]; positivity) (by linarith)

/-- Diagonal second-order Hermite function equals $((v_i^2 - 1)/\sqrt{2}) \sqrt{M_d(v)}$. -/
lemma kfpHermiteFun_single_two (d : ℕ) (i : Fin d) (v : Fin d → ℝ) :
    kfpHermiteFun d (Pi.single i 2) v = ((v i) ^ 2 - 1) / Real.sqrt 2 * sqrtMaxwellian d v := by
  have h := kfpHermiteFun_single_eq d i 2 v; rw [kfpHermite1D_two] at h
  exact mul_right_cancel₀ (b := kfpHermite1D 0 (v i))
    (by rw [kfpHermite1D_zero]; positivity) (by linarith)

/-- Off-diagonal second-order Hermite function ($i \ne j$) equals $v_i v_j \sqrt{M_d(v)}$. -/
lemma kfpHermiteFun_single_add_single (d : ℕ) {i j : Fin d} (hij : i ≠ j) (v : Fin d → ℝ) :
    kfpHermiteFun d (Pi.single i 1 + Pi.single j 1) v = v i * v j * sqrtMaxwellian d v := by
  rw [kfpHermiteFun_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    show (Pi.single i 1 + Pi.single j 1 : Fin d → ℕ) i = 1 by simp [hij],
    show (Pi.single i 1 + Pi.single j 1 : Fin d → ℕ) j = 1 by simp [hij.symm],
    kfpHermite1D_one, kfpHermite1D_one,
    show ∏ l ∈ (Finset.univ.erase i).erase j,
        kfpHermite1D ((Pi.single i 1 + Pi.single j 1 : Fin d → ℕ) l) (v l) =
      ∏ l ∈ (Finset.univ.erase i).erase j, kfpHermite1D 0 (v l) from
      Finset.prod_congr rfl fun l hl ↦ by
        simp [Finset.ne_of_mem_erase hl, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)],
    ← kfpHermiteFun_zero, kfpHermiteFun_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [Pi.zero_apply]; ring

/-- Smoothness of `kfpHermiteFun d k`. -/
lemma contDiff_kfpHermiteFun (d : ℕ) (k : Fin d → ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (kfpHermiteFun d k) := by
  rw [show kfpHermiteFun d k = fun v : Fin d → ℝ ↦ ∏ i : Fin d, kfpHermite1D (k i) (v i) from
    funext (kfpHermiteFun_def d k)]
  exact contDiff_prod fun i _ ↦
    ((contDiff_kfpHermite1D (k i)).of_le le_top).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)

end Maxwellian

/-! ### Unitary dilation and the dilated Hermite Hilbert basis -/

section HilbertBasis

private lemma qmp_mul_left_vol {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun v : ℝ ↦ c * v) volume volume := by
  simpa [smul_eq_mul] using Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) hc

private lemma memLp_scale_comp (a c : ℝ) (hc : c ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun v : ℝ ↦ (a : ℂ) * f (c * v)) 2 (volume : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun v : ℝ ↦ (a : ℂ) * f (c * v)) (volume : Measure ℝ) :=
    aestronglyMeasurable_const.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_mul_left_vol hc))
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  exact ((hf.comp_mul_left' hc).const_mul (|a| ^ 2)).congr (.of_forall fun v ↦ by simp [mul_pow])

private lemma scale_comp_comp (a₁ c₁ a₂ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (ha : a₁ * a₂ = 1) (hc : c₂ * c₁ = 1) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (memLp_scale_comp a₁ c₁ hc₁ ((memLp_scale_comp a₂ c₂ hc₂ f).toLp _)).toLp _ = f := by
  apply Lp.ext
  filter_upwards [(memLp_scale_comp a₁ c₁ hc₁ _).coeFn_toLp,
    (qmp_mul_left_vol hc₁).ae_eq_comp (memLp_scale_comp a₂ c₂ hc₂ f).coeFn_toLp] with v h1 h2
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ha, Complex.ofReal_one, one_mul,
    ← mul_assoc, hc, one_mul]

/-- Unitary dilation $(U f)(v) = 2^{-1/4} f(v / \sqrt{2})$ on $L^2(\mathbb{R}, \mathbb{C})$. -/
def kfpDilation1D : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  let a : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  let a' : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hc' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have ha_mul : a' * a = 1 := by
    dsimp only [a, a']; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hnorm_sq : ∀ g : Lp ℂ 2 (volume : Measure ℝ), ‖g‖ ^ 2 = ∫ v : ℝ, ‖g v‖ ^ 2 := fun g ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) g, MeasureTheory.L2.inner_def,
      ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) g g)]
    exact integral_congr_ae (.of_forall fun v ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g v))
  { toFun := fun f ↦ (memLp_scale_comp a c hc f).toLp _
    invFun := fun f ↦ (memLp_scale_comp a' (Real.sqrt 2) hc' f).toLp _
    left_inv := scale_comp_comp a' (Real.sqrt 2) a c hc' hc ha_mul (inv_mul_cancel₀ hc')
    right_inv := scale_comp_comp a c a' (Real.sqrt 2) hc hc' (mul_comm a a' ▸ ha_mul)
      (mul_inv_cancel₀ hc')
    map_add' := fun f g ↦ Lp.ext (by
      filter_upwards [(memLp_scale_comp a c hc (f + g)).coeFn_toLp,
        Lp.coeFn_add ((memLp_scale_comp a c hc f).toLp _) ((memLp_scale_comp a c hc g).toLp _),
        (memLp_scale_comp a c hc f).coeFn_toLp, (memLp_scale_comp a c hc g).coeFn_toLp,
        (qmp_mul_left_vol hc).ae_eq_comp (Lp.coeFn_add f g)] with v h1 h2 h3 h4 h5
      dsimp only [Function.comp_apply] at h5
      rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add])
    map_smul' := fun z f ↦ Lp.ext (by
      filter_upwards [(memLp_scale_comp a c hc (z • f)).coeFn_toLp,
        Lp.coeFn_smul z ((memLp_scale_comp a c hc f).toLp _),
        (memLp_scale_comp a c hc f).coeFn_toLp,
        (qmp_mul_left_vol hc).ae_eq_comp (Lp.coeFn_smul z f)] with v h1 h2 h3 h4
      dsimp only [Function.comp_apply] at h4
      rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul]; ring)
    norm_map' := fun f ↦ by
      change ‖(memLp_scale_comp a c hc f).toLp _‖ = ‖f‖
      have hac : a ^ 2 / |c| = 1 := by
        dsimp only [a, c]; rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))),
          div_inv_eq_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
      have hsq : ‖(memLp_scale_comp a c hc f).toLp _‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [hnorm_sq, hnorm_sq, show ∫ v : ℝ, ‖(memLp_scale_comp a c hc f).toLp _ v‖ ^ 2 =
            ∫ v : ℝ, a ^ 2 * ‖f (c * v)‖ ^ 2 from
          integral_congr_ae ((memLp_scale_comp a c hc f).coeFn_toLp.mono fun v hv ↦ by
            dsimp only; rw [hv, norm_mul, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _)]),
          integral_const_mul, Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖f u‖ ^ 2) c,
          smul_eq_mul, ← mul_assoc, abs_inv, ← div_eq_mul_inv, hac, one_mul]
      nlinarith [norm_nonneg ((memLp_scale_comp a c hc f).toLp _), norm_nonneg f] }

/-- Almost-everywhere representative of `kfpDilation1D f`. -/
lemma coeFn_kfpDilation1D (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(kfpDilation1D f) =ᵐ[volume] fun v : ℝ ↦
      (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * f (v / Real.sqrt 2) := by
  have hc : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  filter_upwards [(memLp_scale_comp ((2 : ℝ) ^ (-(1 / 4 : ℝ))) (Real.sqrt 2)⁻¹ hc f).coeFn_toLp]
    with v hv
  change ((memLp_scale_comp ((2 : ℝ) ^ (-(1 / 4 : ℝ))) (Real.sqrt 2)⁻¹ hc f).toLp _) v = _
  rw [hv, div_eq_inv_mul v (Real.sqrt 2)]

/-- One-dimensional dilated Hermite Hilbert basis of $L^2(\mathbb{R}, \mathbb{C})$. -/
def kfpHermiteBasis1D : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (TauCeti.hermiteHilbertBasis ℂ).mapₗᵢ kfpDilation1D

/-- Almost-everywhere representative of `kfpHermiteBasis1D n`. -/
lemma coeFn_kfpHermiteBasis1D (n : ℕ) :
    ⇑(kfpHermiteBasis1D n) =ᵐ[volume] fun v : ℝ ↦ (kfpHermite1D n v : ℂ) := by
  rw [kfpHermiteBasis1D, HilbertBasis.mapₗᵢ_apply]
  have hc : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have h1 : ⇑(TauCeti.hermiteHilbertBasis ℂ n) =ᵐ[volume]
      fun x : ℝ ↦ (TauCeti.hermiteFunction n x : ℂ) := by
    rw [TauCeti.coe_hermiteHilbertBasis]
    simpa [RCLike.algebraMap_eq_ofReal] using TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n
  filter_upwards [coeFn_kfpDilation1D (TauCeti.hermiteHilbertBasis ℂ n),
    (qmp_mul_left_vol hc).ae_eq_comp h1] with v hv hcomp
  rw [hv, kfpHermite1D_def, Complex.ofReal_mul, div_eq_inv_mul v (Real.sqrt 2)]
  exact congrArg ((((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ·) hcomp

/-- Multi-index $d$-dimensional dilated Hermite Hilbert basis of $L^2(\mathbb{R}^d, \mathbb{C})$. -/
def kfpHermiteBasis (d : ℕ) : HilbertBasis (Fin d → ℕ) ℂ (Lp ℂ 2 μ[d]) :=
  TauCeti.piHilbertBasis fun _ : Fin d ↦ kfpHermiteBasis1D

/-- Almost-everywhere representative of `kfpHermiteBasis d k`. -/
theorem coeFn_kfpHermiteBasis (d : ℕ) (k : Fin d → ℕ) :
    ⇑(kfpHermiteBasis d k) =ᵐ[μ[d]] fun v : Fin d → ℝ ↦ (kfpHermiteFun d k v : ℂ) := by
  have hcoord : ∀ i : Fin d, ∀ᵐ v : Fin d → ℝ ∂μ[d],
      kfpHermiteBasis1D (k i) (v i) = (kfpHermite1D (k i) (v i) : ℂ) := fun i ↦
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) (i := i)).eventually
      (coeFn_kfpHermiteBasis1D (k i))
  rw [kfpHermiteBasis]
  filter_upwards [TauCeti.coeFn_piHilbertBasis (fun _ : Fin d ↦ kfpHermiteBasis1D) k,
    ae_all_iff.2 hcoord] with v hv hall
  rw [hv, kfpHermiteFun_def, Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ ↦ hall i

/-- Zeroth basis vector `kfpHermiteBasis d 0` is a.e. equal to `sqrtMaxwellian d`. -/
theorem coeFn_kfpHermiteBasis_zero (d : ℕ) :
    ⇑(kfpHermiteBasis d 0) =ᵐ[μ[d]] fun v : Fin d → ℝ ↦ (sqrtMaxwellian d v : ℂ) :=
  (coeFn_kfpHermiteBasis d 0).mono fun v hv ↦ by dsimp only at hv ⊢; rw [hv, kfpHermiteFun_zero]

/-- First-order basis vector `kfpHermiteBasis d (Pi.single i 1)` is a.e. $v_i \sqrt{M_d(v)}$. -/
theorem coeFn_kfpHermiteBasis_single (d : ℕ) (i : Fin d) :
    ⇑(kfpHermiteBasis d (Pi.single i 1)) =ᵐ[μ[d]]
      fun v : Fin d → ℝ ↦ ((v i * sqrtMaxwellian d v : ℝ) : ℂ) :=
  (coeFn_kfpHermiteBasis d (Pi.single i 1)).mono fun v hv ↦ by
    dsimp only at hv ⊢; rw [hv, kfpHermiteFun_single]

end HilbertBasis

/-! ### Pointwise kinetic Fokker–Planck operator, eigenvalues, and divergence form -/

section PointwiseOperator

/-- Pointwise linearized kinetic Fokker–Planck operator
$\mathcal{L} g(v) = \Delta_v g(v) - \frac{1}{4} |v|^2 g(v) + \frac{d}{2} g(v)$. -/
def kfpOpPt (d : ℕ) (g : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, fderiv ℝ (fderiv ℝ g) v (Pi.single i 1) (Pi.single i 1)) -
    (1 / 4 : ℝ) * (∑ i : Fin d, (v i) ^ 2) * g v + ((d : ℝ) / 2) * g v

/-- Defining formula for `kfpOpPt`. -/
lemma kfpOpPt_def (d : ℕ) (g : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) :
    kfpOpPt d g v = (∑ i : Fin d, fderiv ℝ (fderiv ℝ g) v (Pi.single i 1) (Pi.single i 1)) -
      (1 / 4 : ℝ) * (∑ i : Fin d, (v i) ^ 2) * g v + ((d : ℝ) / 2) * g v := kfpOpPt.eq_1 d g v

/-- Eigenvalue identity: $\mathcal{L} \phi_k(v) = -(\sum_i k_i)\,\phi_k(v)$. -/
theorem kfpOpPt_kfpHermiteFun (d : ℕ) (k : Fin d → ℕ) (v : Fin d → ℝ) :
    kfpOpPt d (kfpHermiteFun d k) v = -((∑ i : Fin d, k i : ℕ) : ℝ) * kfpHermiteFun d k v := by
  set α : ℝ := ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ d
  let ψ : (Fin d → ℝ) → ℝ :=
    fun w ↦ ∏ j : Fin d, TauCeti.hermiteFunction (k j) ((Real.sqrt 2)⁻¹ * w j)
  have hfun : kfpHermiteFun d k = fun w ↦ α * ψ w := funext fun w ↦ by
    rw [kfpHermiteFun_def]
    simp_rw [fun j ↦ (kfpHermite1D_def (k j) (w j)).trans (by rw [div_eq_inv_mul (w j)])]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hψ : ContDiff ℝ 2 ψ :=
    TauCeti.contDiff_prod_hermiteFunction_comp_mul (fun _ : Fin d ↦ (Real.sqrt 2)⁻¹) k
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fderiv ℝ (kfpHermiteFun d k)) v (Pi.single i 1) (Pi.single i 1) =
        ((1 / 4 : ℝ) * (v i) ^ 2 - (k i : ℝ) - 1 / 2) * kfpHermiteFun d k v := fun i ↦ by
    rw [hfun, show fderiv ℝ (fun w ↦ α * ψ w) = fun w ↦ α • fderiv ℝ ψ w from
      funext fun w ↦ fderiv_const_mul (hψ.differentiable (by norm_num) w) α,
      show fderiv ℝ (fun w ↦ α • fderiv ℝ ψ w) v = α • fderiv ℝ (fderiv ℝ ψ) v from
        (((hψ.contDiffAt.fderiv_right (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt.const_smul α).fderiv]
    change α * fderiv ℝ (fderiv ℝ ψ) v (Pi.single i 1) (Pi.single i 1) = _
    rw [TauCeti.fderiv_fderiv_prod_hermiteFunction_comp_mul_apply_single_single
      (fun _ : Fin d ↦ (Real.sqrt 2)⁻¹) k v i, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]; ring
  rw [kfpOpPt_def]; simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]; ring

private lemma hasFDerivAt_inv_sqrtMaxwellian (d : ℕ) (v : Fin d → ℝ) :
    HasFDerivAt (fun w ↦ (sqrtMaxwellian d w)⁻¹)
      (((1 / 2 : ℝ) * (sqrtMaxwellian d v)⁻¹) •
        ∑ j : Fin d, (v j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) v := by
  change HasFDerivAt ((fun y : ℝ ↦ y⁻¹) ∘ sqrtMaxwellian d) _ v
  convert (hasDerivAt_inv (sqrtMaxwellian_pos d v).ne').comp_hasFDerivAt v
    (hasFDerivAt_sqrtMaxwellian d v) using 1
  rw [smul_smul]; congr 1
  have hne : sqrtMaxwellian d v ≠ 0 := (sqrtMaxwellian_pos d v).ne'; field_simp

/-- Divergence form of $\mathcal{L}$ on $C^2$ functions:
$\mathcal{L} g(v) = M(v)^{-1/2} \nabla_v \cdot \bigl(M(v) \nabla_v (M(v)^{-1/2} g(v))\bigr)$. -/
theorem kfpOpPt_eq_divergence {d : ℕ} {g : (Fin d → ℝ) → ℝ} {v : Fin d → ℝ}
    (hg : ContDiffAt ℝ 2 g v) :
    kfpOpPt d g v = (sqrtMaxwellian d v)⁻¹ *
      ∑ i : Fin d, fderiv ℝ (fun w ↦ maxwellian d w *
        fderiv ℝ (fun u ↦ (sqrtMaxwellian d u)⁻¹ * g u) w (Pi.single i 1)) v (Pi.single i 1) := by
  have hg1 : ∀ᶠ w in 𝓝 v, DifferentiableAt ℝ g w :=
    (hg.eventually (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).mono fun w hw ↦
      hw.differentiableAt (by norm_num)
  have hterm : ∀ i : Fin d, fderiv ℝ (fun w ↦ maxwellian d w *
        fderiv ℝ (fun u ↦ (sqrtMaxwellian d u)⁻¹ * g u) w (Pi.single i 1)) v (Pi.single i 1) =
      sqrtMaxwellian d v * (fderiv ℝ (fderiv ℝ g) v (Pi.single i 1) (Pi.single i 1) -
        (1 / 4 : ℝ) * (v i) ^ 2 * g v + (1 / 2 : ℝ) * g v) := fun i ↦ by
    have heq : (fun w ↦ maxwellian d w *
        fderiv ℝ (fun u ↦ (sqrtMaxwellian d u)⁻¹ * g u) w (Pi.single i 1)) =ᶠ[𝓝 v]
        (fun w ↦ sqrtMaxwellian d w * (fderiv ℝ g w (Pi.single i 1) + (1 / 2 : ℝ) * w i * g w)) :=
      hg1.mono fun w hw ↦ by
        dsimp only; rw [((hasFDerivAt_inv_sqrtMaxwellian d w).fun_mul hw.hasFDerivAt).fderiv]
        simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
          Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        have hne : sqrtMaxwellian d w ≠ 0 := (sqrtMaxwellian_pos d w).ne'
        rw [← sqrtMaxwellian_sq d w]; field_simp
    have hwi : HasFDerivAt (fun w : Fin d → ℝ ↦ (1 / 2 : ℝ) * w i)
        ((1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) v :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
        (x := v)).const_mul (1 / 2 : ℝ)
    rw [heq.fderiv_eq, ((hasFDerivAt_sqrtMaxwellian d v).fun_mul
      ((hg.hasFDerivAt_fderiv_apply le_rfl (Pi.single i 1)).fun_add
        (hwi.fun_mul (hg.differentiableAt (by norm_num)).hasFDerivAt))).fderiv]
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.flip_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ (sqrtMaxwellian_pos d v).ne', one_mul, kfpOpPt_def,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    show ∑ i : Fin d, (1 / 4 : ℝ) * (v i) ^ 2 * g v = (1 / 4 : ℝ) * (∑ i, (v i) ^ 2) * g v by
      rw [Finset.mul_sum, Finset.sum_mul],
    show ∑ _i : Fin d, (1 / 2 : ℝ) * g v = ((d : ℝ) / 2) * g v by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]

end PointwiseOperator

/-! ### Macro–micro projections, spectral Dirichlet form, and coercivity -/

section MacroMicro

/-- Macroscopic density functional $a(f) = \langle \sqrt{M_d}, f \rangle$. -/
def macroA (d : ℕ) : Lp ℂ 2 μ[d] →L[ℂ] ℂ := innerSL ℂ (kfpHermiteBasis d 0)

/-- Evaluation formula for `macroA`. -/
@[simp] lemma macroA_apply (d : ℕ) (f : Lp ℂ 2 μ[d]) :
    macroA d f = inner ℂ (kfpHermiteBasis d 0) f := by rw [macroA.eq_1]; rfl

/-- `macroA d f` is the zeroth coordinate in `kfpHermiteBasis d`. -/
lemma macroA_eq_repr (d : ℕ) (f : Lp ℂ 2 μ[d]) : macroA d f = (kfpHermiteBasis d).repr f 0 :=
  ((kfpHermiteBasis d).repr_apply_apply f 0).symm

/-- Integral representation of `macroA d f`. -/
lemma macroA_eq_integral (d : ℕ) (f : Lp ℂ 2 μ[d]) :
    macroA d f = ∫ v : Fin d → ℝ, (sqrtMaxwellian d v : ℂ) * f v ∂μ[d] := by
  rw [macroA_apply, MeasureTheory.L2.inner_def]
  exact integral_congr_ae ((coeFn_kfpHermiteBasis_zero d).mono fun v hv ↦ by
    dsimp only; rw [hv, RCLike.inner_apply, Complex.conj_ofReal, mul_comm])

/-- Macroscopic $i$-th momentum functional $b_i(f) = \langle v_i \sqrt{M_d}, f \rangle$. -/
def macroB (d : ℕ) (i : Fin d) : Lp ℂ 2 μ[d] →L[ℂ] ℂ :=
  innerSL ℂ (kfpHermiteBasis d (Pi.single i 1))

/-- Evaluation formula for `macroB`. -/
@[simp] lemma macroB_apply (d : ℕ) (i : Fin d) (f : Lp ℂ 2 μ[d]) :
    macroB d i f = inner ℂ (kfpHermiteBasis d (Pi.single i 1)) f := by rw [macroB.eq_1]; rfl

/-- `macroB d i f` is the `Pi.single i 1` coordinate in `kfpHermiteBasis d`. -/
lemma macroB_eq_repr (d : ℕ) (i : Fin d) (f : Lp ℂ 2 μ[d]) :
    macroB d i f = (kfpHermiteBasis d).repr f (Pi.single i 1) :=
  ((kfpHermiteBasis d).repr_apply_apply f (Pi.single i 1)).symm

/-- Integral representation of `macroB d i f`. -/
lemma macroB_eq_integral (d : ℕ) (i : Fin d) (f : Lp ℂ 2 μ[d]) :
    macroB d i f = ∫ v : Fin d → ℝ, ((v i * sqrtMaxwellian d v : ℝ) : ℂ) * f v ∂μ[d] := by
  rw [macroB_apply, MeasureTheory.L2.inner_def]
  exact integral_congr_ae ((coeFn_kfpHermiteBasis_single d i).mono fun v hv ↦ by
    dsimp only; rw [hv, RCLike.inner_apply, Complex.conj_ofReal, mul_comm])

/-- Orthogonal projection onto $\mathrm{ker}\,\mathcal{L} = \mathbb{C}\sqrt{M_d}$. -/
def projP0 (d : ℕ) : Lp ℂ 2 μ[d] →L[ℂ] Lp ℂ 2 μ[d] := (macroA d).smulRight (kfpHermiteBasis d 0)

/-- Evaluation formula for `projP0`. -/
lemma projP0_apply (d : ℕ) (f : Lp ℂ 2 μ[d]) :
    projP0 d f = macroA d f • kfpHermiteBasis d 0 := by rw [projP0.eq_1]; rfl

/-- Orthogonal projection onto the first Hermite shell $\mathrm{span}\{v_i \sqrt{M_d}\}$. -/
def projP1 (d : ℕ) : Lp ℂ 2 μ[d] →L[ℂ] Lp ℂ 2 μ[d] :=
  ∑ i : Fin d, (macroB d i).smulRight (kfpHermiteBasis d (Pi.single i 1))

/-- Evaluation formula for `projP1`. -/
lemma projP1_apply (d : ℕ) (f : Lp ℂ 2 μ[d]) :
    projP1 d f = ∑ i : Fin d, macroB d i f • kfpHermiteBasis d (Pi.single i 1) := by
  rw [projP1.eq_1]; simp

/-- Orthogonal projection onto the macroscopic subspace $\mathrm{Range}(P_0 + P_1)$. -/
def projP (d : ℕ) : Lp ℂ 2 μ[d] →L[ℂ] Lp ℂ 2 μ[d] := projP0 d + projP1 d

/-- Evaluation formula for `projP`. -/
lemma projP_apply (d : ℕ) (f : Lp ℂ 2 μ[d]) : projP d f = projP0 d f + projP1 d f := by
  rw [projP.eq_1]; rfl

/-- Microscopic remainder orthogonal to $\mathrm{ker}\,\mathcal{L}$. -/
def microP0 (d : ℕ) : Lp ℂ 2 μ[d] →L[ℂ] Lp ℂ 2 μ[d] := ContinuousLinearMap.id ℂ _ - projP0 d

/-- Evaluation formula for `microP0`. -/
lemma microP0_apply (d : ℕ) (f : Lp ℂ 2 μ[d]) : microP0 d f = f - projP0 d f := by
  rw [microP0.eq_1]; rfl

/-- Microscopic remainder orthogonal to the macroscopic subspace `Range (projP d)`. -/
def microP (d : ℕ) : Lp ℂ 2 μ[d] →L[ℂ] Lp ℂ 2 μ[d] := ContinuousLinearMap.id ℂ _ - projP d

/-- Evaluation formula for `microP`. -/
lemma microP_apply (d : ℕ) (f : Lp ℂ 2 μ[d]) : microP d f = f - projP d f := by
  rw [microP.eq_1]; rfl

private lemma single_one_injective {d : ℕ} {i j : Fin d}
    (h : (Pi.single i 1 : Fin d → ℕ) = Pi.single j 1) : i = j := by
  by_contra hne; have hv := congrFun h i; simp [hne] at hv

private lemma sum_eq_zero_iff {d : ℕ} (k : Fin d → ℕ) : (∑ i : Fin d, k i) = 0 ↔ k = 0 := by
  rw [Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ by simp [h]⟩

private lemma sum_eq_one_iff {d : ℕ} (k : Fin d → ℕ) :
    (∑ i : Fin d, k i) = 1 ↔ ∃ i : Fin d, k = Pi.single i 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ by subst hi; simp⟩
  have ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin d, k i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i; omega
  have hsplit : k i + ∑ j ∈ Finset.univ.erase i, k j = 1 := by
    rwa [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine ⟨i, funext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp; omega
  · simp only [Pi.single_eq_of_ne hji]
    exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ l ∈ Finset.univ.erase i, k l = 0))
      j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

/-- Hermite coordinate formula for `projP0`. -/
@[simp] lemma repr_projP0 (d : ℕ) (f : Lp ℂ 2 μ[d]) (k : Fin d → ℕ) :
    (kfpHermiteBasis d).repr (projP0 d f) k =
      if k = 0 then (kfpHermiteBasis d).repr f k else 0 := by
  rw [projP0_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, (kfpHermiteBasis d).repr_self,
    lp.single_apply, smul_eq_mul, macroA_eq_repr]
  split_ifs with hk <;> [subst hk; skip]
  · simp
  · rw [Pi.single_eq_of_ne hk, mul_zero]

/-- Hermite coordinate formula for `projP1`. -/
@[simp] lemma repr_projP1 (d : ℕ) (f : Lp ℂ 2 μ[d]) (k : Fin d → ℕ) :
    (kfpHermiteBasis d).repr (projP1 d f) k =
      if (∑ i : Fin d, k i) = 1 then (kfpHermiteBasis d).repr f k else 0 := by
  rw [projP1_apply, (kfpHermiteBasis d).repr_apply_apply, inner_sum]
  have hterm : ∀ i : Fin d,
      inner ℂ (kfpHermiteBasis d k) (macroB d i f • kfpHermiteBasis d (Pi.single i 1)) =
        if k = Pi.single i 1 then (kfpHermiteBasis d).repr f k else 0 := fun i ↦ by
    rw [inner_smul_right, orthonormal_iff_ite.mp (kfpHermiteBasis d).orthonormal, macroB_eq_repr]
    split_ifs with hk <;> [subst hk; skip] <;> simp
  simp_rw [hterm]
  split_ifs with h1
  · obtain ⟨i, rfl⟩ := (sum_eq_one_iff k).mp h1
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      simp [show (Pi.single i 1 : Fin d → ℕ) ≠ Pi.single j 1 from
        fun h ↦ hji (single_one_injective h).symm]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp
  · exact Finset.sum_eq_zero fun i _ ↦ by
      simp [show k ≠ Pi.single i 1 from fun h ↦ h1 ((sum_eq_one_iff k).mpr ⟨i, h⟩)]

/-- Hermite coordinate formula for `projP`. -/
@[simp] lemma repr_projP (d : ℕ) (f : Lp ℂ 2 μ[d]) (k : Fin d → ℕ) :
    (kfpHermiteBasis d).repr (projP d f) k =
      if (∑ i : Fin d, k i) ≤ 1 then (kfpHermiteBasis d).repr f k else 0 := by
  rw [projP_apply, map_add, lp.coeFn_add, Pi.add_apply, repr_projP0, repr_projP1]
  by_cases h0 : ∑ i : Fin d, k i = 0
  · simp [(sum_eq_zero_iff k).mp h0]
  · have hk0 : k ≠ 0 := fun h ↦ h0 ((sum_eq_zero_iff k).mpr h)
    by_cases h1 : ∑ i : Fin d, k i = 1 <;>
      [simp [h1, hk0]; simp [hk0, h1, show ¬ (∑ i : Fin d, k i) ≤ 1 by omega]]

/-- Hermite coordinate formula for `microP0`. -/
@[simp] lemma repr_microP0 (d : ℕ) (f : Lp ℂ 2 μ[d]) (k : Fin d → ℕ) :
    (kfpHermiteBasis d).repr (microP0 d f) k =
      if 1 ≤ ∑ i : Fin d, k i then (kfpHermiteBasis d).repr f k else 0 := by
  rw [microP0_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, repr_projP0]
  by_cases h0 : k = 0
  · subst h0; simp
  · have hne : ∑ i : Fin d, k i ≠ 0 := fun h ↦ h0 ((sum_eq_zero_iff k).mp h)
    simp [h0, show 1 ≤ ∑ i : Fin d, k i by omega]

/-- Hermite coordinate formula for `microP`. -/
@[simp] lemma repr_microP (d : ℕ) (f : Lp ℂ 2 μ[d]) (k : Fin d → ℕ) :
    (kfpHermiteBasis d).repr (microP d f) k =
      if 2 ≤ ∑ i : Fin d, k i then (kfpHermiteBasis d).repr f k else 0 := by
  rw [microP_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, repr_projP]
  by_cases hle : ∑ i : Fin d, k i ≤ 1 <;>
    [simp [hle, show ¬ 2 ≤ ∑ i : Fin d, k i by omega];
      simp [hle, show 2 ≤ ∑ i : Fin d, k i by omega]]

private lemma clm_eq_of_repr {d : ℕ} {A B : Lp ℂ 2 μ[d] →L[ℂ] Lp ℂ 2 μ[d]}
    (h : ∀ f k, (kfpHermiteBasis d).repr (A f) k = (kfpHermiteBasis d).repr (B f) k) : A = B :=
  ContinuousLinearMap.ext fun f ↦ (kfpHermiteBasis d).repr.injective (lp.ext (funext (h f)))

/-- Idempotence of `projP0 d`. -/
@[simp] lemma projP0_comp_projP0 (d : ℕ) : (projP0 d).comp (projP0 d) = projP0 d :=
  clm_eq_of_repr fun f k ↦ by
    simp only [ContinuousLinearMap.comp_apply, repr_projP0]; split_ifs <;> rfl

/-- Idempotence of `projP1 d`. -/
@[simp] lemma projP1_comp_projP1 (d : ℕ) : (projP1 d).comp (projP1 d) = projP1 d :=
  clm_eq_of_repr fun f k ↦ by
    simp only [ContinuousLinearMap.comp_apply, repr_projP1]; split_ifs <;> rfl

/-- Idempotence of `projP d`. -/
@[simp] lemma projP_comp_projP (d : ℕ) : (projP d).comp (projP d) = projP d :=
  clm_eq_of_repr fun f k ↦ by
    simp only [ContinuousLinearMap.comp_apply, repr_projP]; split_ifs <;> rfl

/-- Idempotence of `microP0 d`. -/
@[simp] lemma microP0_comp_microP0 (d : ℕ) : (microP0 d).comp (microP0 d) = microP0 d :=
  clm_eq_of_repr fun f k ↦ by
    simp only [ContinuousLinearMap.comp_apply, repr_microP0]; split_ifs <;> rfl

/-- Idempotence of `microP d`. -/
@[simp] lemma microP_comp_microP (d : ℕ) : (microP d).comp (microP d) = microP d :=
  clm_eq_of_repr fun f k ↦ by
    simp only [ContinuousLinearMap.comp_apply, repr_microP]; split_ifs <;> rfl

/-- Orthogonality: `projP0 d ∘L projP1 d = 0`. -/
@[simp] lemma projP0_comp_projP1 (d : ℕ) : (projP0 d).comp (projP1 d) = 0 :=
  clm_eq_of_repr fun f k ↦ by
    simp only [ContinuousLinearMap.comp_apply, zero_apply, repr_projP0, repr_projP1, map_zero,
      lp.coeFn_zero, Pi.zero_apply]
    split_ifs with h0 h1 <;> [exact absurd h1 (by subst h0; simp); rfl; rfl]

/-- Orthogonality: `projP1 d ∘L projP0 d = 0`. -/
@[simp] lemma projP1_comp_projP0 (d : ℕ) : (projP1 d).comp (projP0 d) = 0 :=
  clm_eq_of_repr fun f k ↦ by
    simp only [ContinuousLinearMap.comp_apply, zero_apply, repr_projP1, repr_projP0, map_zero,
      lp.coeFn_zero, Pi.zero_apply]
    split_ifs with h1 h0 <;> [exact absurd h1 (by subst h0; simp); rfl; rfl]

/-- Orthogonality: `projP d ∘L microP d = 0`. -/
@[simp] lemma projP_comp_microP (d : ℕ) : (projP d).comp (microP d) = 0 :=
  clm_eq_of_repr fun f k ↦ by
    simp only [ContinuousLinearMap.comp_apply, zero_apply, repr_projP, repr_microP, map_zero,
      lp.coeFn_zero, Pi.zero_apply]; split_ifs <;> [omega; rfl; rfl]

/-- Orthogonality: `microP d ∘L projP d = 0`. -/
@[simp] lemma microP_comp_projP (d : ℕ) : (microP d).comp (projP d) = 0 :=
  clm_eq_of_repr fun f k ↦ by
    simp only [ContinuousLinearMap.comp_apply, zero_apply, repr_microP, repr_projP, map_zero,
      lp.coeFn_zero, Pi.zero_apply]; split_ifs <;> [omega; rfl; rfl]

/-- Self-adjointness of `projP0 d`. -/
lemma inner_projP0_left (d : ℕ) (f g : Lp ℂ 2 μ[d]) :
    inner ℂ (projP0 d f) g = inner ℂ f (projP0 d g) := by
  rw [projP0_apply, projP0_apply, inner_smul_left, inner_smul_right, macroA_apply, macroA_apply,
    inner_conj_symm, mul_comm]

/-- Self-adjointness of `projP1 d`. -/
lemma inner_projP1_left (d : ℕ) (f g : Lp ℂ 2 μ[d]) :
    inner ℂ (projP1 d f) g = inner ℂ f (projP1 d g) := by
  rw [projP1_apply, projP1_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_smul_left, inner_smul_right, macroB_apply, macroB_apply, inner_conj_symm, mul_comm]

/-- Self-adjointness of `projP d`. -/
lemma inner_projP_left (d : ℕ) (f g : Lp ℂ 2 μ[d]) :
    inner ℂ (projP d f) g = inner ℂ f (projP d g) := by
  rw [projP_apply, projP_apply, inner_add_left, inner_add_right, inner_projP0_left,
    inner_projP1_left]

/-- Self-adjointness of `microP0 d`. -/
lemma inner_microP0_left (d : ℕ) (f g : Lp ℂ 2 μ[d]) :
    inner ℂ (microP0 d f) g = inner ℂ f (microP0 d g) := by
  rw [microP0_apply, microP0_apply, inner_sub_left, inner_sub_right, inner_projP0_left]

/-- Self-adjointness of `microP d`. -/
lemma inner_microP_left (d : ℕ) (f g : Lp ℂ 2 μ[d]) :
    inner ℂ (microP d f) g = inner ℂ f (microP d g) := by
  rw [microP_apply, microP_apply, inner_sub_left, inner_sub_right, inner_projP_left]

private lemma norm_sq_add_of_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {x y : H} (h : inner ℂ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hyx : inner ℂ y x = 0 := by rw [← inner_conj_symm, h, map_zero]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
    h, hyx, add_zero, zero_add, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

/-- Squared norm of `projP0 d f`. -/
lemma norm_sq_projP0 (d : ℕ) (f : Lp ℂ 2 μ[d]) : ‖projP0 d f‖ ^ 2 = ‖macroA d f‖ ^ 2 := by
  rw [projP0_apply, norm_smul, (kfpHermiteBasis d).orthonormal.norm_eq_one 0, mul_one]

/-- Squared norm of `projP1 d f`. -/
lemma norm_sq_projP1 (d : ℕ) (f : Lp ℂ 2 μ[d]) :
    ‖projP1 d f‖ ^ 2 = ∑ i : Fin d, ‖macroB d i f‖ ^ 2 := by
  rw [projP1_apply, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  have hinner : ∀ i : Fin d, inner ℂ (macroB d i f • kfpHermiteBasis d (Pi.single i 1))
      (∑ j : Fin d, macroB d j f • kfpHermiteBasis d (Pi.single j 1)) =
      RCLike.ofReal (‖macroB d i f‖ ^ 2) := fun i ↦ by
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [inner_smul_left, inner_smul_right,
          orthonormal_iff_ite.mp (kfpHermiteBasis d).orthonormal,
          ite_eq_right (fun h ↦ hji (single_one_injective h).symm), mul_zero, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp (kfpHermiteBasis d).orthonormal, ite_eq_left rfl, mul_one, mul_comm,
      RCLike.mul_conj, ← RCLike.ofReal_pow]
  simp_rw [hinner, map_sum, RCLike.ofReal_re]

/-- Macro–micro Pythagorean identity:
$\|f\|^2 = |a(f)|^2 + \sum_i |b_i(f)|^2 + \|(I - P) f\|^2$. -/
theorem norm_sq_eq_macro_add_micro (d : ℕ) (f : Lp ℂ 2 μ[d]) :
    ‖f‖ ^ 2 = ‖macroA d f‖ ^ 2 + (∑ i : Fin d, ‖macroB d i f‖ ^ 2) + ‖microP d f‖ ^ 2 := by
  have horth1 : inner ℂ (projP d f) (microP d f) = 0 := by
    rw [inner_projP_left, show projP d (microP d f) = 0 by
      simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
        DFunLike.congr_fun (projP_comp_microP d) f, inner_zero_right]
  have horth2 : inner ℂ (projP0 d f) (projP1 d f) = 0 := by
    rw [inner_projP0_left, show projP0 d (projP1 d f) = 0 by
      simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
        DFunLike.congr_fun (projP0_comp_projP1 d) f, inner_zero_right]
  calc ‖f‖ ^ 2 = ‖projP d f + microP d f‖ ^ 2 := by rw [microP_apply, add_sub_cancel]
    _ = ‖projP0 d f‖ ^ 2 + ‖projP1 d f‖ ^ 2 + ‖microP d f‖ ^ 2 := by
        rw [norm_sq_add_of_inner_eq_zero horth1, projP_apply, norm_sq_add_of_inner_eq_zero horth2]
    _ = ‖macroA d f‖ ^ 2 + (∑ i : Fin d, ‖macroB d i f‖ ^ 2) + ‖microP d f‖ ^ 2 := by
        rw [norm_sq_projP0, norm_sq_projP1]

/-- Norm-square decomposition of `(I - P_0) f`. -/
theorem norm_sq_microP0 (d : ℕ) (f : Lp ℂ 2 μ[d]) :
    ‖microP0 d f‖ ^ 2 = (∑ i : Fin d, ‖macroB d i f‖ ^ 2) + ‖microP d f‖ ^ 2 := by
  have horth : inner ℂ (projP0 d f) (microP0 d f) = 0 := by
    rw [inner_projP0_left, show projP0 d (microP0 d f) = 0 from
      (kfpHermiteBasis d).repr.injective (lp.ext <| funext fun k ↦ by
        simp only [repr_projP0, repr_microP0, map_zero, lp.coeFn_zero, Pi.zero_apply]
        split_ifs with h0 h1 <;> [exact absurd h1 (by subst h0; simp); rfl; rfl]), inner_zero_right]
  have h1 : ‖f‖ ^ 2 = ‖macroA d f‖ ^ 2 + ‖microP0 d f‖ ^ 2 := by
    calc ‖f‖ ^ 2 = ‖projP0 d f + microP0 d f‖ ^ 2 := by rw [microP0_apply, add_sub_cancel]
      _ = ‖macroA d f‖ ^ 2 + ‖microP0 d f‖ ^ 2 := by
          rw [norm_sq_add_of_inner_eq_zero horth, norm_sq_projP0]
  linarith [norm_sq_eq_macro_add_micro d f]

/-! ### Spectral Dirichlet form, weighted energy, and coercivity -/

/-- Hermite-spectral Dirichlet form $\sum_k |k|\,|\langle \phi_k, f \rangle|^2$. -/
def kfpDirichletForm (d : ℕ) (f : Lp ℂ 2 μ[d]) : ℝ :=
  ∑' k : Fin d → ℕ, ((∑ i : Fin d, k i : ℕ) : ℝ) * ‖(kfpHermiteBasis d).repr f k‖ ^ 2

/-- Defining formula for `kfpDirichletForm`. -/
lemma kfpDirichletForm_def (d : ℕ) (f : Lp ℂ 2 μ[d]) :
    kfpDirichletForm d f =
      ∑' k : Fin d → ℕ, ((∑ i : Fin d, k i : ℕ) : ℝ) * ‖(kfpHermiteBasis d).repr f k‖ ^ 2 :=
  kfpDirichletForm.eq_1 d f

/-- Spectral weighted velocity energy $\sum_k (1 + |k|)\,|\langle \phi_k, f \rangle|^2$. -/
def kfpNuEnergy (d : ℕ) (f : Lp ℂ 2 μ[d]) : ℝ :=
  ∑' k : Fin d → ℕ, (1 + ((∑ i : Fin d, k i : ℕ) : ℝ)) * ‖(kfpHermiteBasis d).repr f k‖ ^ 2

/-- Defining formula for `kfpNuEnergy`. -/
lemma kfpNuEnergy_def (d : ℕ) (f : Lp ℂ 2 μ[d]) :
    kfpNuEnergy d f = ∑' k : Fin d → ℕ,
      (1 + ((∑ i : Fin d, k i : ℕ) : ℝ)) * ‖(kfpHermiteBasis d).repr f k‖ ^ 2 :=
  kfpNuEnergy.eq_1 d f

/-- Non-negativity of `kfpDirichletForm`. -/
lemma kfpDirichletForm_nonneg (d : ℕ) (f : Lp ℂ 2 μ[d]) : 0 ≤ kfpDirichletForm d f := by
  rw [kfpDirichletForm_def]; exact tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Non-negativity of `kfpNuEnergy`. -/
lemma kfpNuEnergy_nonneg (d : ℕ) (f : Lp ℂ 2 μ[d]) : 0 ≤ kfpNuEnergy d f := by
  rw [kfpNuEnergy_def]; exact tsum_nonneg fun k ↦ mul_nonneg (by positivity) (sq_nonneg _)

/-- Kernel characterization: `kfpDirichletForm d f = 0 ↔ microP0 d f = 0` on the spectral domain. -/
theorem kfpDirichletForm_eq_zero_iff (d : ℕ) (f : Lp ℂ 2 μ[d])
    (hf : Summable fun k : Fin d → ℕ ↦
      ((∑ i : Fin d, k i : ℕ) : ℝ) * ‖(kfpHermiteBasis d).repr f k‖ ^ 2) :
    kfpDirichletForm d f = 0 ↔ microP0 d f = 0 := by
  rw [kfpDirichletForm_def]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply (kfpHermiteBasis d).repr.injective; ext k
    rw [repr_microP0, map_zero, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with h1
    · have h0 : ((∑ i : Fin d, k i : ℕ) : ℝ) * ‖(kfpHermiteBasis d).repr f k‖ ^ 2 = 0 :=
        le_antisymm (h ▸ hf.le_tsum k fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      have hpos : (0 : ℝ) < ((∑ i : Fin d, k i : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < ∑ i, k i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hpos.ne'))
    · rfl
  · rw [show (fun k : Fin d → ℕ ↦
          ((∑ i : Fin d, k i : ℕ) : ℝ) * ‖(kfpHermiteBasis d).repr f k‖ ^ 2) =
        fun _ ↦ 0 from funext fun k ↦ by
      have hk := congrArg (fun g ↦ (kfpHermiteBasis d).repr g k) h
      rw [repr_microP0, map_zero, lp.coeFn_zero, Pi.zero_apply] at hk
      by_cases h1 : 1 ≤ ∑ i : Fin d, k i
      · rw [ite_eq_left h1] at hk; simp [hk]
      · simp [show ∑ i : Fin d, k i = 0 by omega], tsum_zero]

/-- Spectral coercivity on `(I - P_0) f`:
$\frac{1}{2} \mathcal{E}_\nu((I - P_0) f) \le \langle -\mathcal{L} f, f \rangle$. -/
theorem kfpDirichletForm_ge_half_kfpNuEnergy_microP0 (d : ℕ) (f : Lp ℂ 2 μ[d])
    (hf : Summable fun k : Fin d → ℕ ↦
      ((∑ i : Fin d, k i : ℕ) : ℝ) * ‖(kfpHermiteBasis d).repr f k‖ ^ 2) :
    (1 / 2 : ℝ) * kfpNuEnergy d (microP0 d f) ≤ kfpDirichletForm d f := by
  rw [kfpNuEnergy_def, kfpDirichletForm_def, ← tsum_mul_left]
  have hle : ∀ k : Fin d → ℕ, (1 / 2 : ℝ) * ((1 + ((∑ i : Fin d, k i : ℕ) : ℝ)) *
      ‖(kfpHermiteBasis d).repr (microP0 d f) k‖ ^ 2) ≤
      ((∑ i : Fin d, k i : ℕ) : ℝ) * ‖(kfpHermiteBasis d).repr f k‖ ^ 2 := fun k ↦ by
    rw [repr_microP0]; split_ifs with h1
    · have hm : (1 : ℝ) ≤ ((∑ i : Fin d, k i : ℕ) : ℝ) := by exact_mod_cast h1
      nlinarith [sq_nonneg ‖(kfpHermiteBasis d).repr f k‖]
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  exact (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hf).tsum_le_tsum hle hf

/-- Sharp coercivity:
$\frac{2}{3} \mathcal{E}_\nu((I - P) f) + \sum_i |b_i(f)|^2 \le \mathcal{D}(f)$. -/
theorem kfpDirichletForm_ge_two_thirds_kfpNuEnergy_microP (d : ℕ) (f : Lp ℂ 2 μ[d])
    (hf : Summable fun k : Fin d → ℕ ↦
      ((∑ i : Fin d, k i : ℕ) : ℝ) * ‖(kfpHermiteBasis d).repr f k‖ ^ 2) :
    (2 / 3 : ℝ) * kfpNuEnergy d (microP d f) + ∑ i : Fin d, ‖macroB d i f‖ ^ 2 ≤
      kfpDirichletForm d f := by
  let S1 : Finset (Fin d → ℕ) := Finset.univ.image fun i : Fin d ↦ Pi.single i (1 : ℕ)
  let g1 : (Fin d → ℕ) → ℝ := fun k ↦
    if (∑ i : Fin d, k i) = 1 then ‖(kfpHermiteBasis d).repr f k‖ ^ 2 else 0
  have hsupp : ∀ k ∉ S1, g1 k = 0 := fun k hk ↦ by
    by_contra hne
    obtain ⟨i, rfl⟩ := (sum_eq_one_iff k).mp (by by_contra hnot; exact hne (ite_eq_right hnot))
    exact hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hg1_sum : ∑' k : Fin d → ℕ, g1 k = ∑ i : Fin d, ‖macroB d i f‖ ^ 2 := by
    rw [tsum_eq_sum hsupp, Finset.sum_image (fun _ _ _ _ hij ↦ single_one_injective hij)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [macroB_eq_repr]; dsimp only [g1]; simp
  have hg1_summable : Summable g1 := summable_of_ne_finset_zero hsupp
  let g2 : (Fin d → ℕ) → ℝ := fun k ↦ (2 / 3 : ℝ) * ((1 + ((∑ i : Fin d, k i : ℕ) : ℝ)) *
    ‖(kfpHermiteBasis d).repr (microP d f) k‖ ^ 2)
  have hle : ∀ k : Fin d → ℕ,
      g2 k + g1 k ≤ ((∑ i : Fin d, k i : ℕ) : ℝ) * ‖(kfpHermiteBasis d).repr f k‖ ^ 2 := fun k ↦ by
    dsimp only [g2, g1]; rw [repr_microP]; by_cases h2 : 2 ≤ ∑ i : Fin d, k i
    · rw [ite_eq_left h2, ite_eq_right (by omega : ∑ i : Fin d, k i ≠ 1), add_zero]
      have hm : (2 : ℝ) ≤ ((∑ i : Fin d, k i : ℕ) : ℝ) := by exact_mod_cast h2
      nlinarith [sq_nonneg ‖(kfpHermiteBasis d).repr f k‖]
    · rw [ite_eq_right h2, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero, zero_add]
      split_ifs with h1 <;> [simp [h1]; exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)]
  have hg2_summable : Summable g2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [g2]; positivity)
      (fun k ↦ le_trans (le_add_of_nonneg_right (by dsimp only [g1]; split_ifs <;> positivity))
        (hle k)) hf
  rw [kfpNuEnergy_def, kfpDirichletForm_def, ← tsum_mul_left, ← hg1_sum,
    ← hg2_summable.tsum_add hg1_summable]
  exact (hg2_summable.add hg1_summable).tsum_le_tsum hle hf

private lemma integral_kfpHermiteFun_mul (d : ℕ) (k l : Fin d → ℕ) :
    ∫ v : Fin d → ℝ, kfpHermiteFun d k v * kfpHermiteFun d l v ∂μ[d] =
      if k = l then 1 else 0 := by
  have hre := congrArg (RCLike.re (K := ℂ))
    (orthonormal_iff_ite.mp (kfpHermiteBasis d).orthonormal k l)
  rw [MeasureTheory.L2.inner_def, ← integral_re
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (kfpHermiteBasis d k) (kfpHermiteBasis d l))] at hre
  have hcongr : ∫ v : Fin d → ℝ, RCLike.re (inner ℂ (kfpHermiteBasis d k v)
      (kfpHermiteBasis d l v)) ∂μ[d] =
      ∫ v : Fin d → ℝ, kfpHermiteFun d k v * kfpHermiteFun d l v ∂μ[d] :=
    integral_congr_ae ((coeFn_kfpHermiteBasis d k).mp ((coeFn_kfpHermiteBasis d l).mono
      fun v hl hk ↦ by
        dsimp only; rw [hk, hl, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
          mul_comm]; exact Complex.ofReal_re _))
  rw [hcongr] at hre; rw [hre]; split_ifs <;> simp

private lemma integrable_kfpHermiteFun_mul (d : ℕ) (k l : Fin d → ℕ) :
    Integrable (fun v : Fin d → ℝ ↦ kfpHermiteFun d k v * kfpHermiteFun d l v) μ[d] :=
  (Complex.reCLM.integrable_comp (MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
    (kfpHermiteBasis d k) (kfpHermiteBasis d l))).congr
    ((coeFn_kfpHermiteBasis d k).mp ((coeFn_kfpHermiteBasis d l).mono fun v hl hk ↦ by
      change (inner ℂ _ _).re = _
      rw [hk, hl, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_comm]))

private lemma repr_finset_sum_kfpHermiteBasis (d : ℕ) (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) (k : Fin d → ℕ) :
    (kfpHermiteBasis d).repr (∑ l ∈ s, (c l : ℂ) • kfpHermiteBasis d l) k =
      if k ∈ s then (c k : ℂ) else 0 := by
  rw [(kfpHermiteBasis d).repr_apply_apply, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp (kfpHermiteBasis d).orthonormal]
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk]) (fun h ↦ (h hk).elim)]; simp
  · exact Finset.sum_eq_zero fun l hl ↦ by simp [show k ≠ l from fun h ↦ hk (h ▸ hl)]

private lemma kfpDirichletForm_finset_sum (d : ℕ) (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    kfpDirichletForm d (∑ k ∈ s, (c k : ℂ) • kfpHermiteBasis d k) =
      ∑ k ∈ s, ((∑ i : Fin d, k i : ℕ) : ℝ) * (c k) ^ 2 := by
  rw [kfpDirichletForm_def]; simp_rw [repr_finset_sum_kfpHermiteBasis]
  rw [tsum_eq_sum (s := s) (fun k hk ↦ by simp [hk])]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]

private lemma fderiv_kfpHermiteFun_single_eq (d : ℕ) (k : Fin d → ℕ) (i : Fin d)
    (v : Fin d → ℝ) :
    fderiv ℝ (kfpHermiteFun d k) v (Pi.single i 1) =
      deriv (kfpHermite1D (k i)) (v i) *
        ∏ j ∈ Finset.univ.erase i, kfpHermite1D (k j) (v j) := by
  have hupd : HasDerivAt (fun t : ℝ ↦ Function.update v i t) (Pi.single i 1) (v i) := by
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_pi']; intro j
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
      exact (hasDerivAt_id (v j)).hasFDerivAt.congr_fderiv (by ext; simp)
    · simp only [Function.update_of_ne hji]
      exact (hasDerivAt_const (v i) (v j)).hasFDerivAt.congr_fderiv
        (by ext; simp [Pi.single_eq_of_ne hji])
  have hpath : HasDerivAt (fun t : ℝ ↦ kfpHermiteFun d k (Function.update v i t))
      (fderiv ℝ (kfpHermiteFun d k) v (Pi.single i 1)) (v i) := by
    have hf := ((contDiff_kfpHermiteFun d k (n := 1)).differentiable one_ne_zero v).hasFDerivAt
    rw [← Function.update_eq_self i v] at hf
    simpa [Function.comp_def, Function.update_eq_self] using hf.comp_hasDerivAt (v i) hupd
  have hsep : (fun t : ℝ ↦ kfpHermiteFun d k (Function.update v i t)) =
      fun t : ℝ ↦ kfpHermite1D (k i) t *
        ∏ j ∈ Finset.univ.erase i, kfpHermite1D (k j) (v j) := funext fun t ↦ by
    rw [kfpHermiteFun_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  exact hpath.unique (hsep ▸
    (((contDiff_kfpHermite1D (k i)).differentiable (by simp) (v i)).hasDerivAt).mul_const _)

/-- $d$-dimensional velocity annihilation ladder:
$(\partial_{v_i} + \frac{1}{2} v_i)\phi_k(v) = \sqrt{k_i}\,\phi_{k - e_i}(v)$. -/
theorem fderiv_kfpHermiteFun_single_add_half (d : ℕ) (k : Fin d → ℕ) (i : Fin d)
    (v : Fin d → ℝ) :
    fderiv ℝ (kfpHermiteFun d k) v (Pi.single i 1) + (1 / 2 : ℝ) * v i * kfpHermiteFun d k v =
      Real.sqrt (k i : ℝ) * kfpHermiteFun d (k - Pi.single i 1) v := by
  have hprod : ∏ j ∈ Finset.univ.erase i, kfpHermite1D ((k - Pi.single i 1 : Fin d → ℕ) j) (v j) =
      ∏ j ∈ Finset.univ.erase i, kfpHermite1D (k j) (v j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [fderiv_kfpHermiteFun_single_eq, kfpHermiteFun_def,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), kfpHermiteFun_def,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.sub_apply, Pi.single_eq_same, hprod,
    ← mul_assoc, ← add_mul, deriv_kfpHermite1D_add_half_mul, mul_assoc]

/-- $d$-dimensional velocity creation ladder:
$(-\partial_{v_i} + \frac{1}{2} v_i)\phi_k(v) = \sqrt{k_i + 1}\,\phi_{k + e_i}(v)$. -/
theorem neg_fderiv_kfpHermiteFun_single_add_half (d : ℕ) (k : Fin d → ℕ) (i : Fin d)
    (v : Fin d → ℝ) :
    -fderiv ℝ (kfpHermiteFun d k) v (Pi.single i 1) + (1 / 2 : ℝ) * v i * kfpHermiteFun d k v =
      Real.sqrt ((k i : ℝ) + 1) * kfpHermiteFun d (k + Pi.single i 1) v := by
  have hprod : ∏ j ∈ Finset.univ.erase i, kfpHermite1D ((k + Pi.single i 1 : Fin d → ℕ) j) (v j) =
      ∏ j ∈ Finset.univ.erase i, kfpHermite1D (k j) (v j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [fderiv_kfpHermiteFun_single_eq, kfpHermiteFun_def,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), kfpHermiteFun_def,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.add_apply, Pi.single_eq_same, hprod,
    ← neg_mul, ← mul_assoc, ← add_mul, neg_deriv_kfpHermite1D_add_half_mul, mul_assoc]

/-- $d$-dimensional position multiplication ladder:
$v_i \phi_k(v) = \sqrt{k_i + 1}\,\phi_{k + e_i}(v) + \sqrt{k_i}\,\phi_{k - e_i}(v)$. -/
theorem mul_coord_kfpHermiteFun (d : ℕ) (k : Fin d → ℕ) (i : Fin d) (v : Fin d → ℝ) :
    v i * kfpHermiteFun d k v =
      Real.sqrt ((k i : ℝ) + 1) * kfpHermiteFun d (k + Pi.single i 1) v +
        Real.sqrt (k i : ℝ) * kfpHermiteFun d (k - Pi.single i 1) v := by
  linear_combination neg_fderiv_kfpHermiteFun_single_add_half d k i v +
    fderiv_kfpHermiteFun_single_add_half d k i v

/-- $d$-dimensional velocity derivative ladder:
$\partial_{v_i}\phi_k(v) = \frac{1}{2}(\sqrt{k_i}\,\phi_{k - e_i}(v) -
\sqrt{k_i + 1}\,\phi_{k + e_i}(v))$. -/
theorem fderiv_kfpHermiteFun_single (d : ℕ) (k : Fin d → ℕ) (i : Fin d) (v : Fin d → ℝ) :
    fderiv ℝ (kfpHermiteFun d k) v (Pi.single i 1) =
      (1 / 2 : ℝ) * (Real.sqrt (k i : ℝ) * kfpHermiteFun d (k - Pi.single i 1) v -
        Real.sqrt ((k i : ℝ) + 1) * kfpHermiteFun d (k + Pi.single i 1) v) := by
  linear_combination (1 / 2 : ℝ) * fderiv_kfpHermiteFun_single_add_half d k i v -
    (1 / 2 : ℝ) * neg_fderiv_kfpHermiteFun_single_add_half d k i v

/-- Almost-everywhere position ladder on the $L^2$ basis `kfpHermiteBasis d`. -/
theorem coeFn_mul_coord_kfpHermiteBasis (d : ℕ) (k : Fin d → ℕ) (i : Fin d) :
    (fun v : Fin d → ℝ ↦ (v i : ℂ) * kfpHermiteBasis d k v) =ᵐ[μ[d]]
      ⇑(((Real.sqrt ((k i : ℝ) + 1) : ℝ) : ℂ) • kfpHermiteBasis d (k + Pi.single i 1) +
        ((Real.sqrt (k i : ℝ) : ℝ) : ℂ) • kfpHermiteBasis d (k - Pi.single i 1)) := by
  filter_upwards [coeFn_kfpHermiteBasis d k, coeFn_kfpHermiteBasis d (k + Pi.single i 1),
    coeFn_kfpHermiteBasis d (k - Pi.single i 1), Lp.coeFn_add
      (((Real.sqrt ((k i : ℝ) + 1) : ℝ) : ℂ) • kfpHermiteBasis d (k + Pi.single i 1))
      (((Real.sqrt (k i : ℝ) : ℝ) : ℂ) • kfpHermiteBasis d (k - Pi.single i 1)),
    Lp.coeFn_smul ((Real.sqrt ((k i : ℝ) + 1) : ℝ) : ℂ) (kfpHermiteBasis d (k + Pi.single i 1)),
    Lp.coeFn_smul ((Real.sqrt (k i : ℝ) : ℝ) : ℂ) (kfpHermiteBasis d (k - Pi.single i 1))]
    with v hk hkp hkm hadd hsp hsm
  rw [hk, hadd, Pi.add_apply, hsp, hsm, Pi.smul_apply, Pi.smul_apply, hkp, hkm, smul_eq_mul,
    smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, mul_coord_kfpHermiteFun]

private lemma finset_hermite_sq_expand (d : ℕ) (s : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → ℝ)
    (σ : (Fin d → ℕ) → (Fin d → ℕ)) (v : Fin d → ℝ) :
    (∑ k ∈ s, a k * kfpHermiteFun d (σ k) v) ^ 2 =
      ∑ k ∈ s, ∑ l ∈ s, (a k * a l) * (kfpHermiteFun d (σ k) v * kfpHermiteFun d (σ l) v) := by
  rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma integrable_finset_hermite_sq (d : ℕ) (s : Finset (Fin d → ℕ))
    (a : (Fin d → ℕ) → ℝ) (σ : (Fin d → ℕ) → (Fin d → ℕ)) :
    Integrable (fun v : Fin d → ℝ ↦ (∑ k ∈ s, a k * kfpHermiteFun d (σ k) v) ^ 2) μ[d] := by
  simp_rw [finset_hermite_sq_expand]
  exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
    (integrable_kfpHermiteFun_mul d _ _).const_mul _

private lemma integrable_sq_of_two_hermite_sums (d : ℕ) (s : Finset (Fin d → ℕ))
    (f : (Fin d → ℝ) → ℝ) (a₁ a₂ : (Fin d → ℕ) → ℝ) (σ₁ σ₂ : (Fin d → ℕ) → (Fin d → ℕ))
    (hf : ∀ v, f v =
      (∑ k ∈ s, a₁ k * kfpHermiteFun d (σ₁ k) v) + ∑ k ∈ s, a₂ k * kfpHermiteFun d (σ₂ k) v) :
    Integrable (fun v : Fin d → ℝ ↦ (f v) ^ 2) μ[d] := by
  have hmeas : AEStronglyMeasurable (fun v : Fin d → ℝ ↦ (f v) ^ 2) μ[d] := by
    simp_rw [hf]
    exact (((continuous_finsetSum s fun k _ ↦ continuous_const.mul
        (contDiff_kfpHermiteFun d _ (n := 0)).continuous).add
      (continuous_finsetSum s fun k _ ↦ continuous_const.mul
        (contDiff_kfpHermiteFun d _ (n := 0)).continuous)).pow 2).aestronglyMeasurable
  refine ((integrable_finset_hermite_sq d s a₁ σ₁).add (integrable_finset_hermite_sq d s a₂ σ₂)
    |>.const_mul 2).mono' hmeas (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, hf v]
  nlinarith [sq_nonneg ((∑ k ∈ s, a₁ k * kfpHermiteFun d (σ₁ k) v) -
    ∑ k ∈ s, a₂ k * kfpHermiteFun d (σ₂ k) v)]

private lemma integral_finset_orthog_sq (d : ℕ) (s : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → ℝ)
    (σ : (Fin d → ℕ) → (Fin d → ℕ)) (hσ : ∀ {k l}, a k ≠ 0 → a l ≠ 0 → σ k = σ l → k = l) :
    ∫ v : Fin d → ℝ, (∑ k ∈ s, a k * kfpHermiteFun d (σ k) v) ^ 2 ∂μ[d] =
      ∑ k ∈ s, (a k) ^ 2 := by
  simp_rw [finset_hermite_sq_expand]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
    (integrable_kfpHermiteFun_mul d _ _).const_mul _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ (integrable_kfpHermiteFun_mul d _ _).const_mul _]
  simp_rw [integral_const_mul, integral_kfpHermiteFun_mul]
  by_cases hak : a k = 0
  · simp [hak]
  · rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
      by_cases hal : a l = 0
      · simp [hal]
      · rw [ite_eq_right (fun heq ↦ hlk (hσ hak hal heq).symm), mul_zero]) (fun h ↦ (h hk).elim)]
    simp [sq]

private lemma norm_sq_finset_sum_kfpHermiteBasis (d : ℕ) (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    ‖∑ k ∈ s, (c k : ℂ) • kfpHermiteBasis d k‖ ^ 2 = ∑ k ∈ s, (c k) ^ 2 := by
  set gLp := ∑ l ∈ s, (c l : ℂ) • kfpHermiteBasis d l
  have hre : ‖gLp‖ ^ 2 = RCLike.re (∑' k : Fin d → ℕ,
      inner ℂ gLp (kfpHermiteBasis d k) * inner ℂ (kfpHermiteBasis d k) gLp) := by
    rw [(kfpHermiteBasis d).tsum_inner_mul_inner gLp gLp, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hterm : ∀ k : Fin d → ℕ,
      inner ℂ gLp (kfpHermiteBasis d k) * inner ℂ (kfpHermiteBasis d k) gLp =
        if k ∈ s then (((c k) ^ 2 : ℝ) : ℂ) else 0 := fun k ↦ by
    rw [← inner_conj_symm gLp (kfpHermiteBasis d k),
      ← (kfpHermiteBasis d).repr_apply_apply gLp k, repr_finset_sum_kfpHermiteBasis]
    split_ifs with hk <;> [rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]; simp]
  simp_rw [hterm] at hre
  rwa [tsum_eq_sum (s := s) (fun k hk ↦ by simp [hk]),
    show ∑ k ∈ s, (if k ∈ s then (((c k) ^ 2 : ℝ) : ℂ) else 0) =
      (((∑ k ∈ s, (c k) ^ 2 : ℝ) : ℂ)) by
      rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun k hk ↦ by simp [hk],
    RCLike.re_to_complex, Complex.ofReal_re] at hre

/-- Exact spectral-to-integral Dirichlet identity on finite Hermite linear combinations:
$-\int_{\mathbb{R}^d} g(v)\,(\mathcal{L} g)(v)\,dv = \mathcal{D}(g_{L^2})$. -/
theorem kfpDirichletForm_finset_sum_eq_integral (d : ℕ) (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    -∫ v : Fin d → ℝ, (∑ k ∈ s, c k * kfpHermiteFun d k v) *
        kfpOpPt d (fun w ↦ ∑ k ∈ s, c k * kfpHermiteFun d k w) v ∂μ[d] =
      kfpDirichletForm d (∑ k ∈ s, (c k : ℂ) • kfpHermiteBasis d k) := by
  have hop : ∀ v : Fin d → ℝ, kfpOpPt d (fun w ↦ ∑ k ∈ s, c k * kfpHermiteFun d k w) v =
      ∑ k ∈ s, c k * (-((∑ i : Fin d, k i : ℕ) : ℝ) * kfpHermiteFun d k v) := fun v ↦ by
    have hf1 : fderiv ℝ (fun w ↦ ∑ k ∈ s, c k * kfpHermiteFun d k w) =
        fun w ↦ ∑ k ∈ s, c k • fderiv ℝ (kfpHermiteFun d k) w := funext fun w ↦
      (HasFDerivAt.fun_sum fun k _ ↦ ((contDiff_kfpHermiteFun d k (n := 2)).differentiable
        (by norm_num) w).hasFDerivAt.const_mul (c k)).fderiv
    have hf2 : fderiv ℝ (fderiv ℝ fun w ↦ ∑ k ∈ s, c k * kfpHermiteFun d k w) v =
        ∑ k ∈ s, c k • fderiv ℝ (fderiv ℝ (kfpHermiteFun d k)) v := by
      rw [hf1]; exact (HasFDerivAt.fun_sum fun k _ ↦
        (((contDiff_kfpHermiteFun d k (n := 2)).contDiffAt.fderiv_right
          (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.const_smul (c k)).fderiv
    rw [kfpOpPt_def, hf2]; simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, Finset.mul_sum s _ ((1 / 4 : ℝ) * ∑ i : Fin d, (v i) ^ 2),
      Finset.mul_sum s _ ((d : ℝ) / 2), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← kfpOpPt_kfpHermiteFun d k v, kfpOpPt_def, ← Finset.mul_sum]; ring
  simp_rw [hop]
  have hexpand : ∀ v : Fin d → ℝ, (∑ k ∈ s, c k * kfpHermiteFun d k v) *
      (∑ l ∈ s, c l * (-((∑ i : Fin d, l i : ℕ) : ℝ) * kfpHermiteFun d l v)) =
      ∑ k ∈ s, ∑ l ∈ s, (-(c k * c l * ((∑ i : Fin d, l i : ℕ) : ℝ))) *
        (kfpHermiteFun d k v * kfpHermiteFun d l v) := fun v ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
    (integrable_kfpHermiteFun_mul d k l).const_mul _]
  have hinner : ∀ k ∈ s, ∫ v : Fin d → ℝ, (∑ l ∈ s, (-(c k * c l * ((∑ i : Fin d, l i : ℕ) : ℝ))) *
      (kfpHermiteFun d k v * kfpHermiteFun d l v)) ∂μ[d] =
      -(((∑ i : Fin d, k i : ℕ) : ℝ) * (c k) ^ 2) := fun k hk ↦ by
    rw [integral_finsetSum _ fun l _ ↦ (integrable_kfpHermiteFun_mul d k l).const_mul _]
    simp_rw [integral_const_mul, integral_kfpHermiteFun_mul]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk]) (fun h ↦ (h hk).elim)]
    simp; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_neg_distrib, neg_neg, kfpDirichletForm_finset_sum]

private lemma fderiv_finset_sum_kfpHermiteFun (d : ℕ) (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) (v : Fin d → ℝ) :
    fderiv ℝ (fun w ↦ ∑ k ∈ s, c k * kfpHermiteFun d k w) v =
      ∑ k ∈ s, c k • fderiv ℝ (kfpHermiteFun d k) v :=
  (HasFDerivAt.fun_sum fun k _ ↦
    ((contDiff_kfpHermiteFun d k (n := 1)).differentiable one_ne_zero v).hasFDerivAt.const_mul
      (c k)).fderiv

private lemma fderiv_finset_sum_add_half (d : ℕ) (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) (i : Fin d) (v : Fin d → ℝ) :
    fderiv ℝ (fun w ↦ ∑ k ∈ s, c k * kfpHermiteFun d k w) v (Pi.single i 1) +
      (1 / 2 : ℝ) * v i * (∑ k ∈ s, c k * kfpHermiteFun d k v) =
    ∑ k ∈ s, (c k * Real.sqrt (k i : ℝ)) * kfpHermiteFun d (k - Pi.single i 1) v := by
  rw [fderiv_finset_sum_kfpHermiteFun, sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_apply, smul_eq_mul]
    linear_combination c k * fderiv_kfpHermiteFun_single_add_half d k i v

/-- Exact integration-by-parts Dirichlet gradient identity on finite Hermite linear combinations:
$\int_{\mathbb{R}^d} \sum_i (\partial_i g + \frac{1}{2} v_i g)^2\,dv = \mathcal{D}(g_{L^2})$. -/
theorem kfpDirichletForm_finset_sum_eq_grad_integral (d : ℕ) (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    ∫ v : Fin d → ℝ,
        (∑ i : Fin d,
          (fderiv ℝ (fun w ↦ ∑ k ∈ s, c k * kfpHermiteFun d k w) v (Pi.single i 1) +
            (1 / 2 : ℝ) * v i * (∑ k ∈ s, c k * kfpHermiteFun d k v)) ^ 2) ∂μ[d] =
      kfpDirichletForm d (∑ k ∈ s, (c k : ℂ) • kfpHermiteBasis d k) := by
  have hinj : ∀ i : Fin d, ∀ {k l : Fin d → ℕ},
      c k * Real.sqrt (k i : ℝ) ≠ 0 → c l * Real.sqrt (l i : ℝ) ≠ 0 →
      k - Pi.single i 1 = l - Pi.single i 1 → k = l := fun i {k l} hk hl heq ↦ by
    have hki : k i ≠ 0 := fun h ↦ hk (by simp [h])
    have hli : l i ≠ 0 := fun h ↦ hl (by simp [h])
    funext j; have hv := congrFun heq j
    by_cases hji : j = i
    · subst hji; simp only [Pi.sub_apply, Pi.single_eq_same] at hv; omega
    · simpa [Pi.single_eq_of_ne hji] using hv
  simp_rw [fderiv_finset_sum_add_half]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finset_hermite_sq d s _ _]
  simp_rw [fun i ↦ integral_finset_orthog_sq d s _ _ (hinj i)]
  have hsq_c : ∀ i : Fin d, ∑ k ∈ s, (c k * Real.sqrt (k i : ℝ)) ^ 2 =
      ∑ k ∈ s, (k i : ℝ) * (c k) ^ 2 := fun i ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  simp_rw [hsq_c]; rw [Finset.sum_comm, kfpDirichletForm_finset_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, Nat.cast_sum]

/-- Exact physical harmonic-oscillator energy identity on finite Hermite linear combinations:
$\int_{\mathbb{R}^d} (\sum_i |\partial_i g|^2 + \frac{1}{4}\sum_i v_i^2 |g|^2)\,dv =
\mathcal{D}(g_{L^2}) + \frac{d}{2}\|g_{L^2}\|^2$. -/
theorem integral_grad_sq_add_quarter_vel_sq_finset_sum (d : ℕ) (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    ∫ v : Fin d → ℝ,
        (∑ i : Fin d,
          ((fderiv ℝ (fun w ↦ ∑ k ∈ s, c k * kfpHermiteFun d k w) v (Pi.single i 1)) ^ 2 +
            (1 / 4 : ℝ) * (v i) ^ 2 * (∑ k ∈ s, c k * kfpHermiteFun d k v) ^ 2)) ∂μ[d] =
      kfpDirichletForm d (∑ k ∈ s, (c k : ℂ) • kfpHermiteBasis d k) +
        ((d : ℝ) / 2) * ‖∑ k ∈ s, (c k : ℂ) • kfpHermiteBasis d k‖ ^ 2 := by
  set g : (Fin d → ℝ) → ℝ := fun w ↦ ∑ k ∈ s, c k * kfpHermiteFun d k w
  set gLp : Lp ℂ 2 μ[d] := ∑ k ∈ s, (c k : ℂ) • kfpHermiteBasis d k
  have hcr : ∀ i : Fin d, ∀ v : Fin d → ℝ,
      -fderiv ℝ g v (Pi.single i 1) + (1 / 2 : ℝ) * v i * g v =
        ∑ k ∈ s, (c k * Real.sqrt ((k i : ℝ) + 1)) * kfpHermiteFun d (k + Pi.single i 1) v :=
    fun i v ↦ by
      rw [fderiv_finset_sum_kfpHermiteFun, sum_apply, ← Finset.sum_neg_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_apply, smul_eq_mul]
        linear_combination c k * neg_fderiv_kfpHermiteFun_single_add_half d k i v
  have hpara : ∀ v : Fin d → ℝ,
      ∑ i : Fin d, ((fderiv ℝ g v (Pi.single i 1)) ^ 2 + (1 / 4 : ℝ) * (v i) ^ 2 * (g v) ^ 2) =
        (1 / 2 : ℝ) * (∑ i : Fin d, (fderiv ℝ g v (Pi.single i 1) + (1 / 2 : ℝ) * v i * g v) ^ 2) +
        (1 / 2 : ℝ) * ∑ i : Fin d, (-fderiv ℝ g v (Pi.single i 1) + (1 / 2 : ℝ) * v i * g v) ^ 2 :=
    fun v ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_cr : Integrable (fun v : Fin d → ℝ ↦
      ∑ i : Fin d, (-fderiv ℝ g v (Pi.single i 1) + (1 / 2 : ℝ) * v i * g v) ^ 2) μ[d] := by
    simp_rw [hcr]; exact integrable_finsetSum _ fun i _ ↦ integrable_finset_hermite_sq d s _ _
  have hint_ann : Integrable (fun v : Fin d → ℝ ↦
      ∑ i : Fin d, (fderiv ℝ g v (Pi.single i 1) + (1 / 2 : ℝ) * v i * g v) ^ 2) μ[d] := by
    simp_rw [show ∀ (i : Fin d) v, fderiv ℝ g v (Pi.single i 1) + (1 / 2 : ℝ) * v i * g v = _ from
      fderiv_finset_sum_add_half d s c]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finset_hermite_sq d s _ _
  have hcr_int : ∫ v : Fin d → ℝ,
      (∑ i : Fin d, (-fderiv ℝ g v (Pi.single i 1) + (1 / 2 : ℝ) * v i * g v) ^ 2) ∂μ[d] =
        kfpDirichletForm d gLp + (d : ℝ) * ‖gLp‖ ^ 2 := by
    simp_rw [hcr]; rw [integral_finsetSum _ fun i _ ↦ integrable_finset_hermite_sq d s _ _]
    have hterm_i : ∀ i : Fin d, ∫ v : Fin d → ℝ,
        (∑ k ∈ s, (c k * Real.sqrt ((k i : ℝ) + 1)) * kfpHermiteFun d (k + Pi.single i 1) v) ^ 2
        ∂μ[d] = ∑ k ∈ s, ((k i : ℝ) + 1) * (c k) ^ 2 := fun i ↦ by
      rw [integral_finset_orthog_sq d s _ _ fun {_ _} _ _ heq ↦ add_right_cancel heq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
    simp_rw [hterm_i]
    rw [Finset.sum_comm, kfpDirichletForm_finset_sum, norm_sq_finset_sum_kfpHermiteBasis,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]; ring
  rw [integral_congr_ae (.of_forall hpara),
    integral_add (hint_ann.const_mul _) (hint_cr.const_mul _), integral_const_mul,
    integral_const_mul, kfpDirichletForm_finset_sum_eq_grad_integral, hcr_int]; ring

/-- Two-sided equivalence between the spectral weighted energy `kfpNuEnergy` and the physical
velocity-weighted + velocity-gradient energy on finite Hermite linear combinations:
$\mathcal{E}_\nu(g_{L^2}) \le \int_{\mathbb{R}^d} (\nu(v) g(v)^2 + |\nabla_v g(v)|^2)\,dv \le
(2d + 5)\,\mathcal{E}_\nu(g_{L^2})$. -/
theorem kfpNuEnergy_finset_sum_equiv_physical (d : ℕ) (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    let g : (Fin d → ℝ) → ℝ := fun w ↦ ∑ k ∈ s, c k * kfpHermiteFun d k w
    let gLp : Lp ℂ 2 μ[d] := ∑ k ∈ s, (c k : ℂ) • kfpHermiteBasis d k
    kfpNuEnergy d gLp ≤
      (∫ v : Fin d → ℝ, velWeight v * (g v) ^ 2 ∂μ[d]) +
        (∫ v : Fin d → ℝ, (∑ i : Fin d, (fderiv ℝ g v (Pi.single i 1)) ^ 2) ∂μ[d]) ∧
    (∫ v : Fin d → ℝ, velWeight v * (g v) ^ 2 ∂μ[d]) +
        (∫ v : Fin d → ℝ, (∑ i : Fin d, (fderiv ℝ g v (Pi.single i 1)) ^ 2) ∂μ[d]) ≤
      (2 * (d : ℝ) + 5) * kfpNuEnergy d gLp := by
  intro g gLp
  have hnu : kfpNuEnergy d gLp = ‖gLp‖ ^ 2 + kfpDirichletForm d gLp := by
    rw [kfpNuEnergy_def, tsum_eq_sum (s := s) (fun k hk ↦ by
        rw [repr_finset_sum_kfpHermiteBasis, ite_eq_right hk, norm_zero, sq, mul_zero, mul_zero]),
      norm_sq_finset_sum_kfpHermiteBasis, kfpDirichletForm_finset_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [repr_finset_sum_kfpHermiteBasis, ite_eq_left hk, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]; ring
  have hint_g2 : Integrable (fun v : Fin d → ℝ ↦ (g v) ^ 2) μ[d] :=
    integrable_finset_hermite_sq d s c id
  have hg2_int : ∫ v : Fin d → ℝ, (g v) ^ 2 ∂μ[d] = ‖gLp‖ ^ 2 := by
    rw [show g = fun v ↦ ∑ k ∈ s, c k * kfpHermiteFun d (id k) v from rfl,
      integral_finset_orthog_sq d s c id fun {_ _} _ _ h ↦ h, norm_sq_finset_sum_kfpHermiteBasis]
  have hint_grad : Integrable (fun v : Fin d → ℝ ↦
      ∑ i : Fin d, (fderiv ℝ g v (Pi.single i 1)) ^ 2) μ[d] :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_sq_of_two_hermite_sums d s (fun v ↦ fderiv ℝ g v (Pi.single i 1))
        (fun k ↦ (1 / 2 : ℝ) * c k * Real.sqrt (k i : ℝ))
        (fun k ↦ -((1 / 2 : ℝ) * c k * Real.sqrt ((k i : ℝ) + 1)))
        (· - Pi.single i 1) (· + Pi.single i 1) fun v ↦ by
          rw [fderiv_finset_sum_kfpHermiteFun, sum_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [smul_apply, smul_eq_mul, fderiv_kfpHermiteFun_single]; ring
  have hint_vsq : Integrable (fun v : Fin d → ℝ ↦ ∑ i : Fin d, (v i) ^ 2 * (g v) ^ 2) μ[d] :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_sq_of_two_hermite_sums d s (fun v ↦ v i * g v)
        (fun k ↦ c k * Real.sqrt ((k i : ℝ) + 1)) (fun k ↦ c k * Real.sqrt (k i : ℝ))
        (· + Pi.single i 1) (· - Pi.single i 1) fun v ↦ by
          dsimp only [g]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [← mul_assoc, mul_comm (v i) (c k), mul_assoc, mul_coord_kfpHermiteFun]; ring
        ).congr (.of_forall fun v ↦ by dsimp only; ring)
  have hosc := integral_grad_sq_add_quarter_vel_sq_finset_sum d s c
  rw [show (fun v : Fin d → ℝ ↦
        ∑ i : Fin d, ((fderiv ℝ g v (Pi.single i 1)) ^ 2 + (1 / 4 : ℝ) * (v i) ^ 2 * (g v) ^ 2)) =
      fun v ↦ (∑ i : Fin d, (fderiv ℝ g v (Pi.single i 1)) ^ 2) +
        (1 / 4 : ℝ) * ∑ i : Fin d, (v i) ^ 2 * (g v) ^ 2 from funext fun v ↦ by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring),
    integral_add hint_grad (hint_vsq.const_mul _), integral_const_mul] at hosc
  have hvel_split : ∫ v : Fin d → ℝ, velWeight v * (g v) ^ 2 ∂μ[d] =
      ‖gLp‖ ^ 2 + ∫ v : Fin d → ℝ, (∑ i : Fin d, (v i) ^ 2 * (g v) ^ 2) ∂μ[d] := by
    rw [show (fun v : Fin d → ℝ ↦ velWeight v * (g v) ^ 2) =
        fun v ↦ (g v) ^ 2 + ∑ i : Fin d, (v i) ^ 2 * (g v) ^ 2 from funext fun v ↦ by
          rw [velWeight_def, add_mul, one_mul, Finset.sum_mul],
      integral_add hint_g2 hint_vsq, hg2_int]
  have hgrad_nn : 0 ≤ ∫ v : Fin d → ℝ, (∑ i : Fin d, (fderiv ℝ g v (Pi.single i 1)) ^ 2) ∂μ[d] :=
    integral_nonneg fun v ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hvsq_nn : 0 ≤ ∫ v : Fin d → ℝ, (∑ i : Fin d, (v i) ^ 2 * (g v) ^ 2) ∂μ[d] :=
    integral_nonneg fun v ↦ Finset.sum_nonneg fun i _ ↦ by positivity
  have hdnneg : (0 : ℝ) ≤ (d : ℝ) * ‖gLp‖ ^ 2 := mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)
  change kfpNuEnergy d gLp ≤ _ ∧ _ ≤ _
  rw [hvel_split, hnu]
  exact ⟨by linarith, by nlinarith [sq_nonneg ‖gLp‖, kfpDirichletForm_nonneg d gLp]⟩

end MacroMicro

/-! ### Non-vacuity and sharpness witnesses in dimension $d = 3$ -/

section Witnesses

private lemma kfpDirichletForm_basis (d : ℕ) (k : Fin d → ℕ) :
    kfpDirichletForm d (kfpHermiteBasis d k) = ((∑ i : Fin d, k i : ℕ) : ℝ) := by
  rw [kfpDirichletForm_def, tsum_eq_single k]
  · rw [(kfpHermiteBasis d).repr_self, lp.single_apply_self]; simp
  · intro l hl; rw [(kfpHermiteBasis d).repr_self, lp.single_apply, Pi.single_eq_of_ne hl]; simp

/-- Kernel witness in $d = 3$: `k = 0` lies in $\mathrm{ker}\,\mathcal{L}$ with vanishing
Dirichlet form and unit density moment. -/
theorem kfp_witness_dim3_kernel (v : Fin 3 → ℝ) :
    kfpOpPt 3 (kfpHermiteFun 3 0) v = 0 ∧ kfpDirichletForm 3 (kfpHermiteBasis 3 0) = 0 ∧
      microP0 3 (kfpHermiteBasis 3 0) = 0 ∧ macroA 3 (kfpHermiteBasis 3 0) = 1 := by
  have hmic : microP0 3 (kfpHermiteBasis 3 0) = 0 := by
    apply (kfpHermiteBasis 3).repr.injective; ext k
    rw [repr_microP0, (kfpHermiteBasis 3).repr_self, lp.single_apply, map_zero, lp.coeFn_zero,
      Pi.zero_apply]
    split_ifs with h1
    · simp [Pi.single_eq_of_ne (show k ≠ 0 by rintro rfl; simp at h1)]
    · rfl
  refine ⟨by simpa using kfpOpPt_kfpHermiteFun 3 0 v, by simp [kfpDirichletForm_basis], hmic, ?_⟩
  rw [macroA_eq_repr, (kfpHermiteBasis 3).repr_self, lp.single_apply_self]

/-- First-shell witness in $d = 3$: `Pi.single 0 1` has eigenvalue $-1$, Dirichlet form $1$,
vanishes under `microP`, and is nonzero under `microP0`. -/
theorem kfp_witness_dim3_first_shell (v : Fin 3 → ℝ) :
    kfpOpPt 3 (kfpHermiteFun 3 (Pi.single 0 1)) v = -kfpHermiteFun 3 (Pi.single 0 1) v ∧
      kfpDirichletForm 3 (kfpHermiteBasis 3 (Pi.single 0 1)) = 1 ∧
      microP 3 (kfpHermiteBasis 3 (Pi.single 0 1)) = 0 ∧
      microP0 3 (kfpHermiteBasis 3 (Pi.single 0 1)) ≠ 0 := by
  have hmic : microP 3 (kfpHermiteBasis 3 (Pi.single 0 1)) = 0 := by
    apply (kfpHermiteBasis 3).repr.injective; ext k
    rw [repr_microP, (kfpHermiteBasis 3).repr_self, lp.single_apply, map_zero, lp.coeFn_zero,
      Pi.zero_apply]
    split_ifs with h2
    · simp [Pi.single_eq_of_ne (show k ≠ Pi.single 0 1 by rintro rfl; simp at h2)]
    · rfl
  have hne : microP0 3 (kfpHermiteBasis 3 (Pi.single 0 1)) ≠ 0 := fun h ↦ by
    have hv := congrArg (fun g ↦ (kfpHermiteBasis 3).repr g (Pi.single 0 1)) h
    rw [repr_microP0, (kfpHermiteBasis 3).repr_self, lp.single_apply_self] at hv; simp at hv
  exact ⟨by simpa using kfpOpPt_kfpHermiteFun 3 (Pi.single 0 1) v,
    by simp [kfpDirichletForm_basis], hmic, hne⟩

/-- Microscopic sharpness witness in $d = 3$: `Pi.single 0 2` has eigenvalue $-2$, strictly
positive Dirichlet form $2$, nonzero `microP`, and saturates the sharp $2/3$ coercivity bound. -/
theorem kfp_witness_dim3_micro (v : Fin 3 → ℝ) :
    kfpOpPt 3 (kfpHermiteFun 3 (Pi.single 0 2)) v = -2 * kfpHermiteFun 3 (Pi.single 0 2) v ∧
      kfpDirichletForm 3 (kfpHermiteBasis 3 (Pi.single 0 2)) = 2 ∧
      (2 / 3 : ℝ) * kfpNuEnergy 3 (microP 3 (kfpHermiteBasis 3 (Pi.single 0 2))) = 2 ∧
      microP 3 (kfpHermiteBasis 3 (Pi.single 0 2)) ≠ 0 := by
  have hnu : (2 / 3 : ℝ) * kfpNuEnergy 3 (microP 3 (kfpHermiteBasis 3 (Pi.single 0 2))) = 2 := by
    rw [kfpNuEnergy_def, tsum_eq_single (Pi.single 0 2) fun k hk ↦ by
      rw [repr_microP, (kfpHermiteBasis 3).repr_self, lp.single_apply, Pi.single_eq_of_ne hk]; simp]
    rw [repr_microP, (kfpHermiteBasis 3).repr_self, lp.single_apply_self]; simp; norm_num
  have hne : microP 3 (kfpHermiteBasis 3 (Pi.single 0 2)) ≠ 0 := fun h ↦ by
    have hv := congrArg (fun g ↦ (kfpHermiteBasis 3).repr g (Pi.single 0 2)) h
    rw [repr_microP, (kfpHermiteBasis 3).repr_self, lp.single_apply_self] at hv; simp at hv
  exact ⟨by simpa using kfpOpPt_kfpHermiteFun 3 (Pi.single 0 2) v,
    by simp [kfpDirichletForm_basis], hnu, hne⟩

end Witnesses

end TauCeti.PDE
