module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Siegel Unipotent Fourier Characters, Moment-Matrix Fibers, and Witt-Orbit Unfolding

Develops unipotent character orthogonality, moment-fiber theta extraction, unitary invariance on
$\Omega_\beta(V)$, single-orbit unfolding into stabilizer volume times the global orbital Whittaker
integral, Euler factorization across places, Gaussian-integer fiber witnesses, and the singular
multi-orbit obstruction (Weil 1965 §§37--42, Kudla--Rallis 1994 §4, Ichino 2004 §4).

## Main declarations

* `stdAddChar`, `integral_exp_two_pi_I_int_mul`, `multiUnipotentChar`,
  `integral_multiUnipotentChar_unitCube`, `siegelHermitianUnipotent`,
  `trace_mul_siegelHermitianUnipotent`, `integral_hermitianTrace_orthogonality`, `unipotentTheta`,
  `fourierThetaCoeff`, `fourierThetaCoeff_eq_tsum_fiber`, `multiFourierThetaCoeff_eq_tsum_fiber`.
* `hermitianGramMatrix`, `momentFiber`, `unitaryIsometrySubgroup`, `hermitianGramMatrix_conj_symm`,
  `hermitianGramMatrix_comp_isometry`, `comp_mem_momentFiber_iff_of_isometry`,
  `linearIndependent_of_mem_momentFiber_det_ne_zero`,
  `isometry_eq_refl_of_fixes_spanning_momentFiber`.
* `rationalStabilizer`, `countable_rationalStabilizer`, `momentFiberQuotientEquiv`,
  `orbitalWhittakerIntegral`, `setIntegral_tsum_momentFiber_eq_setIntegral_stabilizer`,
  `orbital_unfolding_identity`, `orbitalWhittakerIntegral_fintype_prod`.
* `QuadGauss`, `gaussRank1Space`, `gaussNorm1_eq_units`, `gaussNorm5_eq_eight_points`,
  `gaussRank2Space`, `gaussPythagUnitary_mem_isometry`,
  `not_single_orbit_zero_momentFiber_of_isotropic`, `gaussSplitSpace_singular_multi_orbit`.
-/

@[expose] public section
noncomputable section

open Complex Function MeasureTheory Set
open scoped Matrix Pointwise Real Topology

namespace UnitaryShimura.OrbitalFourier

/-! ### 1. Siegel Unipotent Characters, Matrix Orthogonality, and Moment-Fiber Extraction -/

/-- The standard additive character $e(t) = \exp(2\pi i t)$ on $\mathbb{R}$
(\label{def:us-of-std-add-char}). -/
def stdAddChar (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

@[simp] theorem stdAddChar_zero : stdAddChar 0 = 1 := by simp [stdAddChar]

theorem stdAddChar_add (s t : ℝ) : stdAddChar (s + t) = stdAddChar s * stdAddChar t := by
  simp only [stdAddChar, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

theorem stdAddChar_neg (t : ℝ) : stdAddChar (-t) = (stdAddChar t)⁻¹ := by
  simp only [stdAddChar, ofReal_neg, mul_neg, Complex.exp_neg]

@[simp] theorem stdAddChar_intCast (k : ℤ) : stdAddChar (k : ℝ) = 1 := by
  simp only [stdAddChar, ofReal_intCast]
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑k = ↑k * (2 * ↑Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

@[simp] theorem norm_stdAddChar (t : ℝ) : ‖stdAddChar t‖ = 1 := by
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by
    push_cast
    ring
  rw [stdAddChar, h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

theorem continuous_stdAddChar : Continuous stdAddChar := by
  unfold stdAddChar
  fun_prop

/-- Concrete evaluation $e(1 / 2) = -1$ at the half-period. -/
theorem stdAddChar_half : stdAddChar (1 / 2 : ℝ) = -1 := by
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(1 / 2 : ℝ) = ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [stdAddChar, h, Complex.exp_pi_mul_I]

/-- Concrete evaluation $e(1 / 4) = i$ at the quarter-period. -/
theorem stdAddChar_quarter : stdAddChar (1 / 4 : ℝ) = Complex.I := by
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(1 / 4 : ℝ) = ↑(Real.pi / 2) * Complex.I := by
    push_cast
    ring
  rw [stdAddChar, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Fundamental one-dimensional unipotent character orthogonality on $[0, 1]$
(\label{lem:us-of-char-orthogonality-1d}). -/
@[simp] theorem integral_exp_two_pi_I_int_mul (k : ℤ) :
    (∫ b in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℤ) * b)) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · let c : ℂ := 2 * ↑Real.pi * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ b ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * x) / c) (Complex.exp (c * b)) b := fun b _ => by
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c b := by
        simpa [mul_one] using ((hasDerivAt_id b).ofReal_comp).const_mul c
      simpa [mul_div_cancel_right₀ _ hc_ne] using h1.cexp.div_const c
    have hint : IntervalIntegrable (fun b : ℝ => Complex.exp (c * b)) volume 0 1 :=
      (by fun_prop : Continuous fun b : ℝ => Complex.exp (c * b)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hc1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      have heq : c * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        dsimp only [c]
        push_cast
        ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I k
    change (∫ b in (0 : ℝ)..1, Complex.exp (c * b)) = 0
    rw [hftc, hc1, show Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 by simp, sub_self]

/-- Companion `stdAddChar` formulation of 1D character orthogonality on $[0, 1]$
(\label{lem:us-of-char-orthogonality-1d}). -/
@[simp] theorem integral_stdAddChar_int_mul (k : ℤ) :
    (∫ b in (0 : ℝ)..1, stdAddChar ((k : ℝ) * b)) = if k = 0 then 1 else 0 := by
  have heq : (fun b : ℝ => stdAddChar ((k : ℝ) * b)) =
      fun b : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℤ) * b) := by
    ext b
    simp only [stdAddChar, ofReal_mul, ofReal_intCast]
    ring_nf
  rw [heq, integral_exp_two_pi_I_int_mul]

/-- The unit unipotent cube $[0, 1]^\iota \subseteq \mathbb{R}^\iota$
(\label{def:us-of-multi-unipotent-char}). -/
def unitCube (ι : Type*) : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1

@[simp] theorem mem_unitCube_iff {ι : Type*} {b : ι → ℝ} :
    b ∈ unitCube ι ↔ ∀ i : ι, 0 ≤ b i ∧ b i ≤ 1 := by
  simp only [unitCube, Set.mem_univ_pi, Set.mem_Icc]

theorem zero_mem_unitCube (ι : Type*) : (0 : ι → ℝ) ∈ unitCube ι :=
  mem_unitCube_iff.mpr fun _ => ⟨le_rfl, zero_le_one⟩

theorem const_half_mem_unitCube (ι : Type*) : (fun _ : ι => (1 / 2 : ℝ)) ∈ unitCube ι :=
  mem_unitCube_iff.mpr fun _ => ⟨by norm_num, by norm_num⟩

@[simp] theorem volume_unitCube (ι : Type*) [Fintype ι] : volume (unitCube ι) = 1 := by
  have heq : unitCube ι = Set.Icc (0 : ι → ℝ) 1 := by
    ext b
    simp [mem_unitCube_iff, Pi.le_def, forall_and]
  rw [heq, Real.volume_Icc_pi]
  simp

/-- The multivariable unipotent additive character $e_\iota(m, b) = e(\sum_i m_i b_i)$
(\label{def:us-of-multi-unipotent-char}). -/
def multiUnipotentChar {ι : Type*} [Fintype ι] (m : ι → ℤ) (b : ι → ℝ) : ℂ :=
  stdAddChar (∑ i : ι, (m i : ℝ) * b i)

@[simp] theorem multiUnipotentChar_zero_left {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    multiUnipotentChar (0 : ι → ℤ) b = 1 := by simp [multiUnipotentChar]

@[simp] theorem norm_multiUnipotentChar {ι : Type*} [Fintype ι] (m : ι → ℤ) (b : ι → ℝ) :
    ‖multiUnipotentChar m b‖ = 1 := norm_stdAddChar _

theorem multiUnipotentChar_add_left {ι : Type*} [Fintype ι] (m₁ m₂ : ι → ℤ) (b : ι → ℝ) :
    multiUnipotentChar (m₁ + m₂) b = multiUnipotentChar m₁ b * multiUnipotentChar m₂ b := by
  have hsum : (∑ i : ι, (((m₁ + m₂) i : ℤ) : ℝ) * b i) =
      (∑ i : ι, (m₁ i : ℝ) * b i) + ∑ i : ι, (m₂ i : ℝ) * b i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [add_mul]
  simp only [multiUnipotentChar, hsum, stdAddChar_add]

theorem multiUnipotentChar_eq_prod {ι : Type*} [Fintype ι] (m : ι → ℤ) (b : ι → ℝ) :
    multiUnipotentChar m b = ∏ i : ι, stdAddChar ((m i : ℝ) * b i) := by
  simp only [multiUnipotentChar, stdAddChar, ofReal_sum, Finset.mul_sum, Complex.exp_sum]

/-- Concrete evaluation of `multiUnipotentChar` on `Fin 2` at half-period coordinates. -/
theorem multiUnipotentChar_fin2_half :
    multiUnipotentChar ![1, 0] ![(1 / 2 : ℝ), (1 / 3 : ℝ)] = -1 := by
  rw [multiUnipotentChar, show (∑ i : Fin 2, ((![1, 0] i : ℤ) : ℝ) *
    ![(1 / 2 : ℝ), (1 / 3 : ℝ)] i) = 1 / 2 by simp [Fin.sum_univ_two], stdAddChar_half]

/-- Concrete evaluation of `multiUnipotentChar` on `Fin 2` at eighth-period coordinates. -/
theorem multiUnipotentChar_fin2_quarter :
    multiUnipotentChar ![1, 1] ![(1 / 8 : ℝ), (1 / 8 : ℝ)] = Complex.I := by
  have h : (∑ i : Fin 2, ((![1, 1] i : ℤ) : ℝ) * ![(1 / 8 : ℝ), (1 / 8 : ℝ)] i) = 1 / 4 := by
    simp [Fin.sum_univ_two]
    norm_num
  rw [multiUnipotentChar, h, stdAddChar_quarter]

/-- Multivariable unipotent character orthogonality over the unit cube $[0, 1]^\iota$
(\label{thm:us-of-multi-char-orthogonality}). -/
theorem integral_multiUnipotentChar_unitCube {ι : Type*} [Fintype ι] (m : ι → ℤ) :
    (∫ b in unitCube ι, multiUnipotentChar m b) = if m = 0 then 1 else 0 := by
  have hmeas : (volume : Measure (ι → ℝ)).restrict (unitCube ι) =
      Measure.pi fun _ : ι => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
    rw [MeasureTheory.volume_pi, unitCube, Measure.restrict_pi_pi]
  rw [hmeas]
  simp_rw [multiUnipotentChar_eq_prod]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i (x : ℝ) => stdAddChar ((m i : ℝ) * x))]
  have h1d : ∀ i : ι, (∫ x in Set.Icc (0 : ℝ) 1, stdAddChar ((m i : ℝ) * x)) =
      if m i = 0 then 1 else 0 := fun i => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_stdAddChar_int_mul]
  simp_rw [h1d]
  split_ifs with hm
  · subst hm
    simp
  · have hex : ∃ i : ι, m i ≠ 0 := by
      by_contra hall
      exact hm (funext fun i => not_ne_iff.mp fun hi => hall ⟨i, hi⟩)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Real coordinate parameterization $B_{\mathrm{Herm}}(u) \in \mathrm{Herm}_n(\mathbb{C})$ of the
Siegel unipotent radical of $U(n, n)$ (\label{def:us-of-siegel-hermitian-unipotent}). -/
def siegelHermitianUnipotent {n : ℕ} (u : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i = j then (u (i, i) : ℂ)
    else if i < j then ((u (i, j) : ℂ) + Complex.I * (u (j, i) : ℂ)) / 2
    else ((u (j, i) : ℂ) - Complex.I * (u (i, j) : ℂ)) / 2

/-- Trace-dual coordinate map $\mathrm{coord}_{\mathrm{Herm}}(M) \in \mathbb{R}^{n \times n}$ on
complex matrices (\label{def:us-of-siegel-hermitian-unipotent}). -/
def hermitianDualCoord {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p : Fin n × Fin n) : ℝ :=
  if p.1 = p.2 then (M p.1 p.1).re else if p.1 < p.2 then (M p.1 p.2).re else (M p.2 p.1).im

/-- Real coordinate parameterization $B_{\mathrm{Sym}}(v) \in \mathrm{Sym}_n(\mathbb{R})$ of the
symplectic Siegel unipotent radical (\label{def:us-of-siegel-hermitian-unipotent}). -/
def siegelSymmUnipotent {n : ℕ} (v : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if hij : i = j then v ⟨(i, i), le_rfl⟩
    else if hlt : i < j then v ⟨(i, j), hlt.le⟩ / 2
    else v ⟨(j, i), (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)).le⟩ / 2

theorem siegelHermitianUnipotent_fin1_two :
    siegelHermitianUnipotent (fun _ : Fin 1 × Fin 1 => (2 : ℝ)) 0 0 = 2 := by
  simp [siegelHermitianUnipotent]

theorem siegelHermitianUnipotent_fin2_offDiag :
    siegelHermitianUnipotent (fun p : Fin 2 × Fin 2 => if p = (0, 1) then 2 else 4) 0 1 =
      1 + 2 * Complex.I := by
  simp [siegelHermitianUnipotent]
  ring_nf

theorem hermitianDualCoord_one_diag :
    hermitianDualCoord (1 : Matrix (Fin 2) (Fin 2) ℂ) (0, 0) = 1 := by simp [hermitianDualCoord]

theorem hermitianDualCoord_offDiag_im :
    hermitianDualCoord (Matrix.of ![![(2 : ℂ), 3 + 4 * Complex.I], ![3 - 4 * Complex.I, 5]])
      (1, 0) = 4 := by simp [hermitianDualCoord]

theorem siegelSymmUnipotent_fin1_three :
    siegelSymmUnipotent (fun _ : {p : Fin 1 × Fin 1 // p.1 ≤ p.2} => (3 : ℝ)) 0 0 = 3 := by
  simp [siegelSymmUnipotent]

theorem siegelSymmUnipotent_fin2_offDiag :
    siegelSymmUnipotent (fun _ : {p : Fin 2 × Fin 2 // p.1 ≤ p.2} => (6 : ℝ)) 0 1 = 3 := by
  simp [siegelSymmUnipotent]
  norm_num

theorem isSymm_siegelSymmUnipotent {n : ℕ} (v : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :
    (siegelSymmUnipotent v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, siegelSymmUnipotent, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hlt : i < j
    · simp [hij, Ne.symm hij, hlt, not_lt_of_gt hlt]
    · simp [hij, Ne.symm hij, hlt, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)]

/-- Every Siegel Hermitian unipotent matrix $B_{\mathrm{Herm}}(u)$ is Hermitian
(\label{thm:us-of-hermitian-trace-orthogonality}). -/
theorem isHermitian_siegelHermitianUnipotent {n : ℕ} (u : Fin n × Fin n → ℝ) :
    (siegelHermitianUnipotent u).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, siegelHermitianUnipotent, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hlt : i < j
    · simp only [hij, Ne.symm hij, hlt, not_lt_of_gt hlt, ↓reduceIte, RCLike.star_def, map_div₀,
        map_sub, map_mul, conj_ofReal, conj_I, map_ofNat]
      ring
    · simp only [hij, Ne.symm hij, hlt, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij), ↓reduceIte,
        RCLike.star_def, map_div₀, map_add, map_mul, conj_ofReal, conj_I, map_ofNat]
      ring

private lemma diag_eq_re_of_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (i : Fin n) : M i i = ((M i i).re : ℂ) := by
  have h := congrFun (congrFun hM i) i
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.ext_iff, conj_re, conj_im] at h
  apply Complex.ext
  · simp
  · simp only [ofReal_im]
    linarith [h.2]

/-- Exact Euclidean trace duality $\mathrm{Tr}(M B_{\mathrm{Herm}}(u)) =
\sum_p \mathrm{coord}(M)_p u_p$ for Hermitian matrices $M \in \mathrm{Herm}_n(\mathbb{C})$
(\label{thm:us-of-hermitian-trace-orthogonality}). -/
theorem trace_mul_siegelHermitianUnipotent {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (u : Fin n × Fin n → ℝ) :
    Matrix.trace (M * siegelHermitianUnipotent u) =
      ∑ p : Fin n × Fin n, (hermitianDualCoord M p : ℂ) * (u p : ℂ) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hconj : ∀ i j : Fin n, M j i = star (M i j) := fun i j => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM j) i).symm
  let term : Fin n → Fin n → ℂ := fun i j =>
    M i j * siegelHermitianUnipotent u j i - (hermitianDualCoord M (i, j) : ℂ) * (u (i, j) : ℂ)
  suffices hzero : (∑ i : Fin n, ∑ j : Fin n, term i j) = 0 by
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, term i j) =
        (∑ i : Fin n, ∑ j : Fin n, M i j * siegelHermitianUnipotent u j i) -
          ∑ i : Fin n, ∑ j : Fin n, (hermitianDualCoord M (i, j) : ℂ) * (u (i, j) : ℂ) := by
      simp only [term, Finset.sum_sub_distrib]
    exact sub_eq_zero.mp (hsplit ▸ hzero)
  have hanti : ∀ i j : Fin n, term i j + term j i = 0 := fun i j => by
    by_cases hij : i = j
    · subst hij
      simp only [term, siegelHermitianUnipotent, Matrix.of_apply, ↓reduceIte, hermitianDualCoord]
      rw [diag_eq_re_of_isHermitian hM i]
      simp only [ofReal_re]
      ring
    · wlog hlt : i < j generalizing i j
      · rw [add_comm]
        exact this j i (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))
      let a : ℝ := (M i j).re
      let b : ℝ := (M i j).im
      have hmij : M i j = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im (M i j)).symm
      have hmji : M j i = (a : ℂ) - (b : ℂ) * Complex.I := by
        rw [hconj i j, RCLike.star_def, hmij, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
        ring
      have hca : hermitianDualCoord M (i, j) = a := by simp [hermitianDualCoord, hij, hlt, a]
      have hcb : hermitianDualCoord M (j, i) = b := by
        simp [hermitianDualCoord, Ne.symm hij, not_lt_of_gt hlt, b]
      simp only [term, siegelHermitianUnipotent, Matrix.of_apply, hij, Ne.symm hij, hlt,
        not_lt_of_gt hlt, ↓reduceIte, hca, hcb]
      rw [hmij, hmji]
      linear_combination -(b : ℂ) * (u (j, i) : ℂ) * Complex.I_sq
  have hdouble : (2 : ℂ) * (∑ i : Fin n, ∑ j : Fin n, term i j) = 0 := by
    have hswap : (∑ i : Fin n, ∑ j : Fin n, term i j) = ∑ i : Fin n, ∑ j : Fin n, term j i :=
      Finset.sum_comm
    have hsum : (∑ i : Fin n, ∑ j : Fin n, term i j) +
        (∑ i : Fin n, ∑ j : Fin n, term j i) = 0 := by
      simp_rw [← Finset.sum_add_distrib, hanti, Finset.sum_const_zero]
    linear_combination hsum + hswap
  exact (mul_eq_zero.mp hdouble).resolve_left two_ne_zero

theorem hermitianDualCoord_inj_on_isHermitian {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℂ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (heq : hermitianDualCoord M₁ = hermitianDualCoord M₂) : M₁ = M₂ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hc := congrFun heq (i, i)
    simp only [hermitianDualCoord, ↓reduceIte] at hc
    rw [diag_eq_re_of_isHermitian hM₁ i, diag_eq_re_of_isHermitian hM₂ i, hc]
  · by_cases hlt : i < j
    · have hre := congrFun heq (i, j)
      have him := congrFun heq (j, i)
      simp only [hermitianDualCoord, hij, hlt, ↓reduceIte] at hre
      simp only [hermitianDualCoord, Ne.symm hij, not_lt_of_gt hlt, ↓reduceIte] at him
      exact Complex.ext hre him
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
      have hre := congrFun heq (j, i)
      have him := congrFun heq (i, j)
      simp only [hermitianDualCoord, Ne.symm hij, hgt, ↓reduceIte] at hre
      simp only [hermitianDualCoord, hij, hlt, ↓reduceIte] at him
      have hc1 : M₁ i j = star (M₁ j i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM₁ i) j).symm
      have hc2 : M₂ i j = star (M₂ j i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM₂ i) j).symm
      rw [hc1, hc2, show M₁ j i = M₂ j i from Complex.ext hre him]

/-- Siegel Hermitian matrix unipotent character orthogonality over $[0, 1]^{n^2}$
(\label{thm:us-of-hermitian-trace-orthogonality}). -/
theorem integral_hermitianTrace_orthogonality {n : ℕ} {M β : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (hβ : β.IsHermitian) {m b₀ : Fin n × Fin n → ℤ}
    (hm : ∀ p, hermitianDualCoord M p = m p) (hb₀ : ∀ p, hermitianDualCoord β p = b₀ p) :
    (∫ u in unitCube (Fin n × Fin n),
      Complex.exp (2 * Real.pi * Complex.I *
        Matrix.trace ((M - β) * siegelHermitianUnipotent u))) =
      if M = β then 1 else 0 := by
  have hsub : (M - β).IsHermitian := hM.sub hβ
  have hcoord : ∀ p : Fin n × Fin n, hermitianDualCoord (M - β) p = ((m - b₀) p : ℝ) := by
    rintro ⟨i, j⟩
    have hpM := hm (i, j)
    have hpβ := hb₀ (i, j)
    by_cases h1 : i = j
    · subst h1
      simp only [hermitianDualCoord, ↓reduceIte, Matrix.sub_apply, sub_re, Pi.sub_apply,
        Int.cast_sub] at hpM hpβ ⊢
      rw [hpM, hpβ]
    · by_cases h2 : i < j
      · simp only [hermitianDualCoord, h1, h2, ↓reduceIte, Matrix.sub_apply, sub_re, Pi.sub_apply,
          Int.cast_sub] at hpM hpβ ⊢
        rw [hpM, hpβ]
      · simp only [hermitianDualCoord, h1, h2, ↓reduceIte, Matrix.sub_apply, sub_im, Pi.sub_apply,
          Int.cast_sub] at hpM hpβ ⊢
        rw [hpM, hpβ]
  have heq_fn : (fun u : Fin n × Fin n → ℝ =>
      Complex.exp (2 * Real.pi * Complex.I *
        Matrix.trace ((M - β) * siegelHermitianUnipotent u))) =
      fun u => multiUnipotentChar (m - b₀) u := by
    ext u
    rw [trace_mul_siegelHermitianUnipotent hsub u]
    simp only [hcoord, multiUnipotentChar, stdAddChar, ofReal_sum, ofReal_mul, Finset.mul_sum]
  rw [heq_fn, integral_multiUnipotentChar_unitCube]
  have hiff : m - b₀ = 0 ↔ M = β := by
    rw [sub_eq_zero]
    refine ⟨fun hmb => hermitianDualCoord_inj_on_isHermitian hM hβ ?_, fun h => ?_⟩
    · ext p
      rw [hm p, hb₀ p, hmb]
    · subst h
      ext p
      exact Int.cast_injective (α := ℝ) ((hm p).symm.trans (hb₀ p))
  simp [hiff]

/-- The 1D unipotent theta series $\Theta_{\mu, \varphi}(b) = \sum_x \varphi(x) e(\mu(x) b)$
(\label{def:us-of-unipotent-theta}). -/
def unipotentTheta {X : Type*} (gramMoment : X → ℤ) (φ : X → ℂ) (b : ℝ) : ℂ :=
  ∑' x : X, φ x * Complex.exp (2 * Real.pi * Complex.I * (gramMoment x : ℤ) * b)

/-- The $\beta$-th unipotent Fourier coefficient of `unipotentTheta`
(\label{def:us-of-unipotent-theta}). -/
def fourierThetaCoeff {X : Type*} (gramMoment : X → ℤ) (φ : X → ℂ) (β : ℤ) : ℂ :=
  ∫ b in (0 : ℝ)..1,
    unipotentTheta gramMoment φ b * Complex.exp (-2 * Real.pi * Complex.I * (β : ℤ) * b)

/-- Multivariable / matrix-coordinate unipotent theta series on $\mathbb{R}^\iota$
(\label{def:us-of-unipotent-theta}). -/
def multiUnipotentTheta {X B ι : Type*} [Fintype ι] (coord : B → (ι → ℤ))
    (gramMoment : X → B) (φ : X → ℂ) (b : ι → ℝ) : ℂ :=
  ∑' x : X, φ x * multiUnipotentChar (coord (gramMoment x)) b

/-- The $\beta$-th Fourier coefficient of `multiUnipotentTheta` over $[0, 1]^\iota$
(\label{def:us-of-unipotent-theta}). -/
def multiFourierThetaCoeff {X B ι : Type*} [Fintype ι] (coord : B → (ι → ℤ))
    (gramMoment : X → B) (φ : X → ℂ) (β : B) : ℂ :=
  ∫ b in unitCube ι,
    multiUnipotentTheta coord gramMoment φ b * multiUnipotentChar (-coord β) b

@[simp] theorem unipotentTheta_zero {X : Type*} (gramMoment : X → ℤ) (b : ℝ) :
    unipotentTheta gramMoment (0 : X → ℂ) b = 0 := by simp [unipotentTheta]

@[simp] theorem unipotentTheta_at_zero {X : Type*} (gramMoment : X → ℤ) (φ : X → ℂ) :
    unipotentTheta gramMoment φ 0 = ∑' x : X, φ x := by simp [unipotentTheta]

theorem unipotentTheta_fin2_at_zero : unipotentTheta ![1, 2] ![(3 : ℂ), 5] 0 = 8 := by
  rw [unipotentTheta_at_zero, tsum_fintype, Fin.sum_univ_two]
  norm_num

theorem unipotentTheta_fin2_at_half : unipotentTheta ![1, 2] ![(3 : ℂ), 5] (1 / 2) = 2 := by
  rw [unipotentTheta, tsum_fintype, Fin.sum_univ_two]
  have h1 : Complex.exp (2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ↑(1 / 2 : ℝ)) = -1 := by
    simpa [stdAddChar] using stdAddChar_half
  have h2 : Complex.exp (2 * ↑Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ↑(1 / 2 : ℝ)) = 1 := by
    have heq : (2 : ℂ) * ↑Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ↑(1 / 2 : ℝ) =
        2 * ↑Real.pi * Complex.I * ↑((1 : ℤ) : ℝ) := by
      push_cast
      ring
    rw [heq]
    exact stdAddChar_intCast 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2]
  norm_num

theorem multiUnipotentTheta_fin2_at_zero :
    multiUnipotentTheta id ![![1, 0], ![0, 2]] ![(3 : ℂ), 5] 0 = 8 := by
  simp [multiUnipotentTheta, multiUnipotentChar, tsum_fintype, Fin.sum_univ_two]
  norm_num

theorem multiUnipotentTheta_fin2_at_half :
    multiUnipotentTheta id ![![1, 0], ![0, 2]] ![(3 : ℂ), 5] ![(1 / 2 : ℝ), 0] = 2 := by
  rw [multiUnipotentTheta, tsum_fintype, Fin.sum_univ_two]
  have h1 : multiUnipotentChar (![1, 0] : Fin 2 → ℤ) ![(1 / 2 : ℝ), 0] = -1 := by
    rw [multiUnipotentChar, show (∑ i : Fin 2, ((![1, 0] i : ℤ) : ℝ) *
      ![(1 / 2 : ℝ), 0] i) = 1 / 2 by simp [Fin.sum_univ_two], stdAddChar_half]
  have h2 : multiUnipotentChar (![0, 2] : Fin 2 → ℤ) ![(1 / 2 : ℝ), 0] = 1 := by
    simp [multiUnipotentChar, Fin.sum_univ_two]
  simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2]
  norm_num

private lemma integral_tsum_extract_fiber {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hμ_fin : μ Set.univ ≠ ⊤) (hμ_one : μ.real Set.univ = 1) (P : X → Prop) (φ : X → ℂ)
    (hφ : Summable fun x => ‖φ x‖) (χ : X → Ω → ℂ)
    (hmeas : ∀ x, AEStronglyMeasurable (χ x) μ) (hnorm : ∀ x ω, ‖χ x ω‖ = 1)
    (horth : ∀ x, (∫ ω, χ x ω ∂μ) = ({x : X | P x} : Set X).indicator (fun _ => (1 : ℂ)) x) :
    (∫ ω, (∑' x : X, φ x * χ x ω) ∂μ) = ∑' x : {x : X // P x}, φ x.1 := by
  let A : Set X := {x : X | P x}
  let S : Set X := Function.support φ
  have hCount : Countable S := hφ.of_norm.countable_support
  let F : S → Ω → ℂ := fun s ω => φ s.1 * χ s.1 ω
  have htsum_S : ∀ ω : Ω, (∑' x : X, φ x * χ x ω) = ∑' s : S, F s ω := fun ω => by
    refine (tsum_subtype_eq_of_support_subset (s := S) ?_).symm
    intro x hx
    rw [Function.mem_support] at hx
    by_contra h0
    rw [show x ∈ S ↔ φ x ≠ 0 from Iff.rfl, not_not] at h0
    exact hx (by simp [h0])
  have hF_norm : ∀ (s : S) (ω : Ω), ‖F s ω‖ = ‖φ s.1‖ := fun s ω => by simp [F, hnorm s.1 ω]
  have hF_int : ∀ s : S, Integrable (F s) μ := fun s => by
    have hconst : Integrable (fun _ : Ω => ‖φ s.1‖) μ := by
      rw [← Measure.restrict_univ (μ := μ)]
      exact integrableOn_const (hs := hμ_fin)
    exact hconst.mono' ((hmeas s.1).const_mul (φ s.1))
      (Filter.Eventually.of_forall fun ω => (hF_norm s ω).le)
  have hF_sum : Summable fun s : S => ∫ ω, ‖F s ω‖ ∂μ := by
    have heq : (fun s : S => ∫ ω, ‖F s ω‖ ∂μ) = fun s : S => ‖φ s.1‖ :=
      funext fun s => by simp [hF_norm s, integral_const, hμ_one]
    rw [heq]
    exact hφ.comp_injective Subtype.val_injective
  have htsum_int : (∑' s : S, ∫ ω, F s ω ∂μ) = ∫ ω, (∑' s : S, F s ω) ∂μ :=
    @MeasureTheory.integral_tsum_of_summable_integral_norm Ω ℂ _ _ _ μ S hCount F hF_int hF_sum
  simp_rw [htsum_S]
  rw [← htsum_int]
  let g : X → ℂ := A.indicator φ
  have hterm : ∀ s : S, (∫ ω, F s ω ∂μ) = g s.1 := fun s => by
    dsimp only [F, g, A]
    rw [MeasureTheory.integral_const_mul, horth s.1]
    by_cases hs : P s.1
    · simp [hs]
    · simp [hs]
  have hg_supp : Function.support g ⊆ S := by
    intro x hx
    rw [Function.mem_support] at hx
    by_cases hmem : x ∈ A
    · exact Function.mem_support.mpr (by simpa [g, hmem] using hx)
    · exact False.elim (hx (by simp [g, hmem]))
  simp_rw [hterm]
  exact (tsum_subtype_eq_of_support_subset hg_supp).trans (tsum_subtype A φ).symm

/-- **Moment-Fiber Extraction Theorem (1D)** via dominated-convergence interchange of
`intervalIntegral` and unconditional `tsum` (\label{thm:us-of-fourier-moment-fiber}). -/
theorem fourierThetaCoeff_eq_tsum_fiber {X : Type*} (gramMoment : X → ℤ) (φ : X → ℂ)
    (hφ : Summable fun x => ‖φ x‖) (β : ℤ) :
    fourierThetaCoeff gramMoment φ β = ∑' x : {x : X // gramMoment x = β}, φ x.1 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let χ : X → ℝ → ℂ := fun x b =>
    Complex.exp (2 * ↑Real.pi * Complex.I * ((gramMoment x - β : ℤ) : ℂ) * b)
  rw [fourierThetaCoeff, intervalIntegral.integral_of_le zero_le_one]
  have hrew : ∀ b : ℝ,
      unipotentTheta gramMoment φ b * Complex.exp (-2 * ↑Real.pi * Complex.I * (β : ℂ) * b) =
        ∑' x : X, φ x * χ x b := fun b => by
    rw [unipotentTheta, ← tsum_mul_right]
    refine tsum_congr fun x => ?_
    dsimp only [χ]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hrew]
  refine integral_tsum_extract_fiber μ (by simp [μ, Real.volume_Ioc])
    (by simp [μ, measureReal_def, Real.volume_Ioc]) (fun x => gramMoment x = β) φ hφ χ
    (fun x => (by
      dsimp only [χ]
      fun_prop : Continuous (χ x)).aestronglyMeasurable)
    (fun x b => ?_) (fun x => ?_)
  · have heq : (2 : ℂ) * ↑Real.pi * Complex.I * ((gramMoment x - β : ℤ) : ℂ) * (b : ℂ) =
        2 * ↑Real.pi * Complex.I * ↑(((gramMoment x - β : ℤ) : ℝ) * b) := by
      push_cast
      ring
    dsimp only [χ]
    rw [heq]
    exact norm_stdAddChar _
  · change (∫ b in Set.Ioc (0 : ℝ) 1, χ x b) = _
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [χ]
    rw [integral_exp_two_pi_I_int_mul (gramMoment x - β)]
    by_cases hx : gramMoment x = β
    · simp [hx]
    · simp [sub_eq_zero, hx]

/-- **Multivariable / Matrix Moment-Fiber Extraction Theorem** over $[0, 1]^\iota$
(\label{thm:us-of-fourier-moment-fiber}). -/
theorem multiFourierThetaCoeff_eq_tsum_fiber {X B ι : Type*} [Fintype ι]
    {coord : B → (ι → ℤ)} (hcoord : Function.Injective coord)
    (gramMoment : X → B) (φ : X → ℂ) (hφ : Summable fun x => ‖φ x‖) (β : B) :
    multiFourierThetaCoeff coord gramMoment φ β =
      ∑' x : {x : X // gramMoment x = β}, φ x.1 := by
  let μ : Measure (ι → ℝ) := volume.restrict (unitCube ι)
  let χ : X → (ι → ℝ) → ℂ := fun x b => multiUnipotentChar (coord (gramMoment x) - coord β) b
  rw [multiFourierThetaCoeff]
  have hrew : ∀ b : ι → ℝ,
      multiUnipotentTheta coord gramMoment φ b * multiUnipotentChar (-coord β) b =
        ∑' x : X, φ x * χ x b := fun b => by
    rw [multiUnipotentTheta, ← tsum_mul_right]
    refine tsum_congr fun x => ?_
    dsimp only [χ]
    rw [sub_eq_add_neg, multiUnipotentChar_add_left, mul_assoc]
  simp_rw [hrew]
  refine integral_tsum_extract_fiber μ (by simp [μ, volume_unitCube])
    (by simp [μ, measureReal_def, volume_unitCube]) (fun x => gramMoment x = β) φ hφ χ
    (fun x => ?_) (fun x b => norm_multiUnipotentChar _ b) (fun x => ?_)
  · have hcont : Continuous (χ x) := by
      dsimp only [χ, multiUnipotentChar]
      exact continuous_stdAddChar.comp (by fun_prop)
    exact hcont.aestronglyMeasurable
  · change (∫ b in unitCube ι, multiUnipotentChar (coord (gramMoment x) - coord β) b) = _
    rw [integral_multiUnipotentChar_unitCube]
    by_cases hx : gramMoment x = β
    · simp [hx]
    · simp [sub_eq_zero, hcoord.eq_iff, hx]

theorem multiFourierThetaCoeff_fin2_witness1 :
    multiFourierThetaCoeff id ![![1, 0], ![0, 2]] ![(3 : ℂ), 5] ![1, 0] = 3 := by
  rw [multiFourierThetaCoeff_eq_tsum_fiber Function.injective_id _ _ (hasSum_fintype _).summable]
  change (∑' x : ({x : Fin 2 | ![![1, 0], ![0, 2]] x = ![1, 0]} : Set (Fin 2)),
    ![(3 : ℂ), 5] x.1) = 3
  rw [tsum_subtype, tsum_fintype, Fin.sum_univ_two]
  simp [funext_iff, Fin.forall_fin_two]

theorem multiFourierThetaCoeff_fin2_witness2 :
    multiFourierThetaCoeff id ![![1, 0], ![0, 2]] ![(3 : ℂ), 5] ![0, 2] = 5 := by
  rw [multiFourierThetaCoeff_eq_tsum_fiber Function.injective_id _ _ (hasSum_fintype _).summable]
  change (∑' x : ({x : Fin 2 | ![![1, 0], ![0, 2]] x = ![0, 2]} : Set (Fin 2)),
    ![(3 : ℂ), 5] x.1) = 5
  rw [tsum_subtype, tsum_fintype, Fin.sum_univ_two]
  simp [funext_iff, Fin.forall_fin_two]

/-! ### 2. Hermitian Moment-Matrix Fibers, Unitary Invariance, and Basis Rigidity -/

section MomentFibers
variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}

/-- The $n \times n$ Hermitian Gram matrix $h_V(x, x)_{i, j} = h_V(x_i, x_j)$ of $x \in V^n$
(\label{def:us-of-hermitian-gram-moment}). -/
def hermitianGramMatrix (H : HermitianSpace K σ V) (x : Fin n → V) : Matrix (Fin n) (Fin n) K :=
  fun i j => H.form (x i) (x j)

@[simp] theorem hermitianGramMatrix_apply (H : HermitianSpace K σ V) (x : Fin n → V)
    (i j : Fin n) : hermitianGramMatrix H x i j = H.form (x i) (x j) := rfl

@[simp] theorem hermitianGramMatrix_zero (H : HermitianSpace K σ V) :
    hermitianGramMatrix H (0 : Fin n → V) = 0 := Matrix.ext fun _ _ => by simp [hermitianGramMatrix]

/-- Conjugate-symmetry $(h_V(x, x))_{j, i} = \sigma((h_V(x, x))_{i, j})$ of `hermitianGramMatrix`
(\label{prop:us-of-gram-symm-invariance}). -/
theorem hermitianGramMatrix_conj_symm (H : HermitianSpace K σ V) (x : Fin n → V) (i j : Fin n) :
    (hermitianGramMatrix H x) j i = σ ((hermitianGramMatrix H x) i j) := H.symm (x i) (x j)

/-- Levi right-multiplication congruence covariance
$h_V(x A, x A) = A^{\mathsf{T}} h_V(x, x) \sigma(A)$
(\label{prop:us-of-gram-symm-invariance}). -/
theorem hermitianGramMatrix_right_congruence (H : HermitianSpace K σ V) (x : Fin n → V)
    (A : Matrix (Fin n) (Fin n) K) :
    hermitianGramMatrix H (fun i => ∑ k : Fin n, A k i • x k) =
      Aᵀ * hermitianGramMatrix H x * σ.toRingHom.mapMatrix A := by
  refine Matrix.ext fun i j => ?_
  simp only [hermitianGramMatrix_apply, map_sum, LinearMap.sum_apply, H.form_smul_left,
    H.form_smul_right, Matrix.mul_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change A k i * (σ (A l j) * H.form (x k) (x l)) = A k i * H.form (x k) (x l) * σ (A l j)
  ring

/-- Unitary invariance $h_V(u \circ x, u \circ x) = h_V(x, x)$ under every linear $H$-isometry
(\label{prop:us-of-gram-symm-invariance}). -/
theorem hermitianGramMatrix_comp_isometry (H : HermitianSpace K σ V) {u : V ≃ₗ[K] V}
    (hu : ∀ v w : V, H.form (u v) (u w) = H.form v w) (x : Fin n → V) :
    hermitianGramMatrix H (u ∘ x) = hermitianGramMatrix H x :=
  Matrix.ext fun i j => hu (x i) (x j)

/-- The moment-matrix fiber $\Omega_\beta(V) = \{x \in V^n \mid h_V(x, x) = \beta\}$
(\label{def:us-of-hermitian-gram-moment}). -/
def momentFiber (H : HermitianSpace K σ V) (β : Matrix (Fin n) (Fin n) K) : Set (Fin n → V) :=
  {x : Fin n → V | hermitianGramMatrix H x = β}

@[simp] theorem mem_momentFiber_iff (H : HermitianSpace K σ V) (β : Matrix (Fin n) (Fin n) K)
    (x : Fin n → V) : x ∈ momentFiber H β ↔ hermitianGramMatrix H x = β := Iff.rfl

theorem zero_mem_momentFiber_iff (H : HermitianSpace K σ V) (β : Matrix (Fin n) (Fin n) K) :
    (0 : Fin n → V) ∈ momentFiber H β ↔ β = 0 := by simp [eq_comm]

theorem conj_symm_of_momentFiber_nonempty (H : HermitianSpace K σ V)
    {β : Matrix (Fin n) (Fin n) K} (hne : (momentFiber H β).Nonempty) (i j : Fin n) :
    β j i = σ (β i j) := by
  obtain ⟨x, rfl⟩ := hne
  exact hermitianGramMatrix_conj_symm H x i j

/-- The subgroup $U(H) \le \mathrm{GL}_K(V)$ of $K$-linear equivalences preserving $H.form$
(\label{def:us-of-hermitian-gram-moment}). -/
def unitaryIsometrySubgroup (H : HermitianSpace K σ V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {u : V ≃ₗ[K] V | ∀ v w : V, H.form (u v) (u w) = H.form v w}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {u₁ u₂} hu₁ hu₂ v w => (hu₁ (u₂ v) (u₂ w)).trans (hu₂ v w)
  inv_mem' := fun {u} hu v w => by
    have h := hu (u.symm v) (u.symm w)
    simp only [LinearEquiv.apply_symm_apply] at h
    exact h.symm

@[simp] theorem mem_unitaryIsometrySubgroup_iff (H : HermitianSpace K σ V) {u : V ≃ₗ[K] V} :
    u ∈ unitaryIsometrySubgroup H ↔ ∀ v w : V, H.form (u v) (u w) = H.form v w := Iff.rfl

theorem neg_mem_unitaryIsometrySubgroup (H : HermitianSpace K σ V) :
    LinearEquiv.neg K ∈ unitaryIsometrySubgroup H := fun _ _ => by simp

/-- Unitary invariance of `momentFiber H β` under every linear $H$-isometry
(\label{prop:us-of-gram-symm-invariance}). -/
theorem comp_mem_momentFiber_iff_of_isometry (H : HermitianSpace K σ V) {u : V ≃ₗ[K] V}
    (hu : ∀ v w : V, H.form (u v) (u w) = H.form v w)
    {β : Matrix (Fin n) (Fin n) K} (x : Fin n → V) :
    u ∘ x ∈ momentFiber H β ↔ x ∈ momentFiber H β := by
  simp [hermitianGramMatrix_comp_isometry H hu x]

/-- Every tuple $x \in \Omega_\beta(V)$ over a nonsingular moment matrix ($\det \beta \ne 0$) is
$K$-linearly independent in $V$ (\label{prop:us-of-nonsingular-rigidity}). -/
theorem linearIndependent_of_mem_momentFiber_det_ne_zero (H : HermitianSpace K σ V)
    {β : Matrix (Fin n) (Fin n) K} (hdet : β.det ≠ 0) {x : Fin n → V}
    (hx : x ∈ momentFiber H β) : LinearIndependent K x := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : βᵀ.mulVec c = 0 := funext fun j => by
    have h0 : H.form (∑ i : Fin n, c i • x i) (x j) = 0 := by rw [hc, H.form_zero_left]
    rw [map_sum, LinearMap.sum_apply] at h0
    have hsum : (∑ i : Fin n, H.form (c i • x i) (x j)) = ∑ i : Fin n, βᵀ j i * c i :=
      Finset.sum_congr rfl fun i _ => by
        rw [H.form_smul_left, Matrix.transpose_apply, ← hx, hermitianGramMatrix_apply, mul_comm]
    change (∑ i : Fin n, βᵀ j i * c i) = 0
    rw [← hsum, h0]
  have hdetT : βᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul) i

end MomentFibers

/-- Full-rank stabilizer rigidity: any linear equivalence fixing a spanning moment tuple is the
identity (\label{prop:us-of-nonsingular-rigidity}). -/
theorem isometry_eq_refl_of_fixes_spanning_momentFiber {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} {u : V ≃ₗ[K] V} {x : Fin n → V}
    (hspan : Submodule.span K (Set.range x) = ⊤) (hfix : u ∘ x = x) :
    u = LinearEquiv.refl K V :=
  LinearEquiv.toLinearMap_inj.mp (LinearMap.ext_on_range hspan fun i => congrFun hfix i)

/-! ### 3. Witt Single-Orbit Unfolding and Local Orbital Whittaker Factorization -/

section OrbitalUnfolding

/-- The rational stabilizer $\Gamma_{x_0} = \Gamma \cap \mathrm{Stab}_G(x_0) \le G$
(\label{def:us-of-stabilizer-whittaker}). -/
def rationalStabilizer {G X : Type*} [Group G] [MulAction G X]
    (Γ : Subgroup G) (x₀ : X) : Subgroup G := Γ ⊓ MulAction.stabilizer G x₀

@[simp] theorem mem_rationalStabilizer_iff {G X : Type*} [Group G] [MulAction G X]
    {Γ : Subgroup G} {x₀ : X} {g : G} :
    g ∈ rationalStabilizer Γ x₀ ↔ g ∈ Γ ∧ g • x₀ = x₀ := Iff.rfl

theorem countable_rationalStabilizer {G X : Type*} [Group G] [MulAction G X]
    (Γ : Subgroup G) [Countable Γ] (x₀ : X) : Countable (rationalStabilizer Γ x₀) := by
  refine Function.Injective.countable (f := fun g : rationalStabilizer Γ x₀ => (⟨g.1, g.2.1⟩ : Γ))
    fun a b h => Subtype.ext ?_
  simpa using congrArg Subtype.val h

theorem rationalStabilizer_zero_eq_self {K : Type*} [Field K] (Γ : Subgroup (K ≃ₗ[K] K)) :
    rationalStabilizer Γ (0 : K) = Γ := by
  ext g
  simp [rationalStabilizer]

theorem rationalStabilizer_bot {G X : Type*} [Group G] [MulAction G X] (x₀ : X) :
    rationalStabilizer (⊥ : Subgroup G) x₀ = ⊥ := by
  ext g
  simp [rationalStabilizer]

/-- Canonical single-orbit bijection $\Gamma \mathbin{\!/\!} \mathrm{Stab}_\Gamma(x_0) \simeq
\Omega_\beta(V)$ (\label{def:us-of-stabilizer-whittaker}). -/
def momentFiberQuotientEquiv {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}
    {H : HermitianSpace K σ V} {β : Matrix (Fin n) (Fin n) K}
    {Γ : Type*} [Group Γ] [MulAction Γ (Fin n → V)]
    (hinv : ∀ (γ : Γ) {x : Fin n → V}, x ∈ momentFiber H β → γ • x ∈ momentFiber H β)
    {x₀ : momentFiber H β} (htrans : ∀ x : momentFiber H β, ∃ γ : Γ, γ • x₀.1 = x.1) :
    (Γ ⧸ MulAction.stabilizer Γ x₀.1) ≃ momentFiber H β where
  toFun := Quotient.lift (fun γ : Γ => ⟨γ • x₀.1, hinv γ x₀.2⟩) fun a b hab => Subtype.ext <| by
    have hfix : (a⁻¹ * b) • x₀.1 = x₀.1 := QuotientGroup.leftRel_apply.mp hab
    calc
      a • x₀.1 = a • ((a⁻¹ * b) • x₀.1) := by rw [hfix]
      _ = b • x₀.1 := by rw [← mul_smul, mul_inv_cancel_left]
  invFun x := QuotientGroup.mk (htrans x).choose
  left_inv q := by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    apply QuotientGroup.eq.mpr
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    exact ((htrans ⟨γ • x₀.1, hinv γ x₀.2⟩).choose_spec).symm
  right_inv x := Subtype.ext (htrans x).choose_spec

@[simp] theorem momentFiberQuotientEquiv_mk {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}
    {H : HermitianSpace K σ V} {β : Matrix (Fin n) (Fin n) K}
    {Γ : Type*} [Group Γ] [MulAction Γ (Fin n → V)]
    (hinv : ∀ (γ : Γ) {x : Fin n → V}, x ∈ momentFiber H β → γ • x ∈ momentFiber H β)
    {x₀ : momentFiber H β} (htrans : ∀ x : momentFiber H β, ∃ γ : Γ, γ • x₀.1 = x.1) (γ : Γ) :
    (momentFiberQuotientEquiv hinv htrans (QuotientGroup.mk γ)).1 = γ • x₀.1 := rfl

/-- The orbital Whittaker integral $\int_Q \Phi(s(q)^{-1} \cdot x_0)\, d\mu_Q(q)$
(\label{def:us-of-stabilizer-whittaker}). -/
def orbitalWhittakerIntegral {G X Q : Type*} [Group G] [MulAction G X]
    [MeasurableSpace Q] (μQ : Measure Q) (sec : Q → G) (Φ : X → ℂ) (x₀ : X) : ℂ :=
  ∫ q : Q, Φ ((sec q)⁻¹ • x₀) ∂μQ

@[simp] theorem orbitalWhittakerIntegral_zero {G X Q : Type*} [Group G] [MulAction G X]
    [MeasurableSpace Q] (μQ : Measure Q) (sec : Q → G) (x₀ : X) :
    orbitalWhittakerIntegral μQ sec (0 : X → ℂ) x₀ = 0 := by simp [orbitalWhittakerIntegral]

private lemma measurableConstSMul_subgroup {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (L : Subgroup G) : MeasurableConstSMul L G where
  measurable_const_smul γ := measurable_const_mul (γ : G)

private lemma smulInvariantMeasure_subgroup {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μG : Measure G) [Measure.IsMulLeftInvariant μG] (L : Subgroup G) :
    SMulInvariantMeasure L G μG where
  measure_preimage_smul γ _ hs :=
    (measurePreserving_mul_left μG (γ : G)).measure_preimage hs.nullMeasurableSet

/-- Fundamental-domain coset unfolding from $\Gamma \backslash G$ to $\Gamma_{x_0} \backslash G$ on
a transitive moment fiber (\label{lem:us-of-coset-unfolding}). -/
theorem setIntegral_tsum_momentFiber_eq_setIntegral_stabilizer
    {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}
    {H : HermitianSpace K σ V} {β : Matrix (Fin n) (Fin n) K}
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μG : Measure G) [Measure.IsMulLeftInvariant μG] [MulAction G (Fin n → V)]
    (Γ : Subgroup G) [Countable Γ]
    (hinv : ∀ γ : Γ, ∀ {x : Fin n → V}, x ∈ momentFiber H β → (γ : G) • x ∈ momentFiber H β)
    {x₀ : momentFiber H β} (htrans : ∀ x : momentFiber H β, ∃ γ : Γ, (γ : G) • x₀.1 = x.1)
    {F_Γ F_stab : Set G} (hF_Γ : IsFundamentalDomain Γ F_Γ μG)
    (hF_stab : IsFundamentalDomain (rationalStabilizer Γ x₀.1) F_stab μG)
    (Φ : (Fin n → V) → ℂ) (hInt : IntegrableOn (fun h : G => Φ (h⁻¹ • x₀.1)) F_stab μG) :
    (∫ h in F_Γ, (∑' x : momentFiber H β, Φ (h⁻¹ • x.1)) ∂μG) =
      ∫ h in F_stab, Φ (h⁻¹ • x₀.1) ∂μG := by
  let Γ₀ : Subgroup G := rationalStabilizer Γ x₀.1
  have _ : Countable Γ₀ := countable_rationalStabilizer Γ x₀.1
  let Γ₀_sub : Subgroup Γ := MulAction.stabilizer Γ x₀.1
  have _ : Countable (Γ ⧸ Γ₀_sub) := QuotientGroup.mk_surjective.countable
  let rep : (Γ ⧸ Γ₀_sub) → Γ := Quotient.out
  have hrep_mk : ∀ q : Γ ⧸ Γ₀_sub, QuotientGroup.mk (rep q) = q := Quotient.out_eq
  let eFib : (Γ ⧸ Γ₀_sub) ≃ momentFiber H β := momentFiberQuotientEquiv hinv htrans
  let f : G → ℂ := fun h => Φ (h⁻¹ • x₀.1)
  have hf_inv : ∀ (δ : Γ₀) (h : G), f (δ • h) = f h := fun δ h => by
    change Φ (((δ : G) * h)⁻¹ • x₀.1) = Φ (h⁻¹ • x₀.1)
    have hfix : (δ : G)⁻¹ • x₀.1 = x₀.1 := by
      calc
        (δ : G)⁻¹ • x₀.1 = (δ : G)⁻¹ • ((δ : G) • x₀.1) := by rw [δ.2.2]
        _ = x₀.1 := inv_smul_smul (δ : G) x₀.1
    rw [mul_inv_rev, mul_smul, hfix]
  have htsum_eq : ∀ h : G,
      (∑' x : momentFiber H β, Φ (h⁻¹ • x.1)) =
        ∑' q : Γ ⧸ Γ₀_sub, f ((rep q : G)⁻¹ * h) := fun h => by
    rw [← eFib.tsum_eq]
    refine tsum_congr fun q => ?_
    have hmk : (eFib (QuotientGroup.mk (rep q))).1 = (rep q : G) • x₀.1 :=
      momentFiberQuotientEquiv_mk hinv htrans (rep q)
    rw [hrep_mk q] at hmk
    rw [hmk]
    dsimp only [f]
    rw [mul_inv_rev, inv_inv, mul_smul]
  let S_q : (Γ ⧸ Γ₀_sub) → Set G := fun q => ((rep q)⁻¹ : Γ) • F_Γ
  let F_un : Set G := ⋃ q : Γ ⧸ Γ₀_sub, S_q q
  have hmΓ₀ : MeasurableConstSMul Γ₀ G := measurableConstSMul_subgroup Γ₀
  have hinvΓ₀ : SMulInvariantMeasure Γ₀ G μG := smulInvariantMeasure_subgroup μG Γ₀
  have hpsi_inj : Function.Injective (fun p : Γ₀ × (Γ ⧸ Γ₀_sub) =>
      (⟨(p.1 : G) * (rep p.2 : G)⁻¹, Γ.mul_mem p.1.2.1 (Γ.inv_mem (rep p.2).2)⟩ : Γ)) := by
    rintro ⟨δ₁, q₁⟩ ⟨δ₂, q₂⟩ heq
    have hval : (δ₁ : G) * (rep q₁ : G)⁻¹ = (δ₂ : G) * (rep q₂ : G)⁻¹ := congrArg Subtype.val heq
    have hrel_G : ((rep q₁)⁻¹ * rep q₂) ∈ Γ₀_sub := by
      rw [MulAction.mem_stabilizer_iff]
      change ((rep q₁ : G)⁻¹ * (rep q₂ : G)) • x₀.1 = x₀.1
      have hmul : (rep q₁ : G)⁻¹ * (rep q₂ : G) = (δ₁ : G)⁻¹ * (δ₂ : G) := by
        calc
          (rep q₁ : G)⁻¹ * (rep q₂ : G)
              = (δ₁ : G)⁻¹ * ((δ₁ : G) * (rep q₁ : G)⁻¹) * (rep q₂ : G) := by group
          _ = (δ₁ : G)⁻¹ * ((δ₂ : G) * (rep q₂ : G)⁻¹) * (rep q₂ : G) := by rw [hval]
          _ = (δ₁ : G)⁻¹ * (δ₂ : G) := by group
      rw [hmul, mul_smul, δ₂.2.2]
      calc
        (δ₁ : G)⁻¹ • x₀.1 = (δ₁ : G)⁻¹ • ((δ₁ : G) • x₀.1) := by rw [δ₁.2.2]
        _ = x₀.1 := inv_smul_smul (δ₁ : G) x₀.1
    have hq_eq : q₁ = q₂ := by
      rw [← hrep_mk q₁, ← hrep_mk q₂]
      exact QuotientGroup.eq.mpr hrel_G
    subst hq_eq
    exact Prod.ext (Subtype.ext (mul_right_cancel hval)) rfl
  have hSq_meas : ∀ q : Γ ⧸ Γ₀_sub, NullMeasurableSet (S_q q) μG := fun q => by
    have hpre : S_q q = (fun x : G => (rep q : G) * x) ⁻¹' F_Γ := by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
      rfl
    rw [hpre]
    exact hF_Γ.nullMeasurableSet.preimage
      (measurePreserving_mul_left μG (rep q : G)).quasiMeasurePreserving
  have hSq_disj : Pairwise (AEDisjoint μG on S_q) := fun q₁ q₂ hne => by
    have hne_pair : ((1 : Γ₀), q₁) ≠ ((1 : Γ₀), q₂) := fun h => hne (congrArg Prod.snd h)
    have hne_γ := hpsi_inj.ne hne_pair
    have h1 : (⟨((1 : Γ₀) : G) * (rep q₁ : G)⁻¹,
        Γ.mul_mem (1 : Γ₀).2.1 (Γ.inv_mem (rep q₁).2)⟩ : Γ) = (rep q₁)⁻¹ :=
      Subtype.ext (one_mul _)
    have h2 : (⟨((1 : Γ₀) : G) * (rep q₂ : G)⁻¹,
        Γ.mul_mem (1 : Γ₀).2.1 (Γ.inv_mem (rep q₂).2)⟩ : Γ) = (rep q₂)⁻¹ :=
      Subtype.ext (one_mul _)
    rw [h1, h2] at hne_γ
    exact hF_Γ.aedisjoint hne_γ
  have hFun_fd : IsFundamentalDomain Γ₀ F_un μG := by
    refine ⟨NullMeasurableSet.iUnion hSq_meas, ?_, ?_⟩
    · refine hF_Γ.ae_covers.mono fun h ⟨γ, hγ⟩ => ?_
      let q : Γ ⧸ Γ₀_sub := QuotientGroup.mk γ
      have hrel : (rep q)⁻¹ * γ ∈ Γ₀_sub := QuotientGroup.eq.mp (hrep_mk q)
      let δ : Γ₀ := ⟨(rep q : G)⁻¹ * (γ : G), Γ.mul_mem (Γ.inv_mem (rep q).2) γ.2, hrel⟩
      refine ⟨δ, Set.mem_iUnion.mpr ⟨q, ?_⟩⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
      have heq_h : (rep q) • (δ • h) = γ • h := by
        change (rep q : G) * (((rep q : G)⁻¹ * (γ : G)) * h) = (γ : G) * h
        group
      rwa [heq_h]
    · intro δ₁ δ₂ hne
      dsimp only [Function.onFun]
      have hsmul : ∀ δ : Γ₀, δ • F_un =
          ⋃ q : Γ ⧸ Γ₀_sub, (⟨(δ : G) * (rep q : G)⁻¹,
            Γ.mul_mem δ.2.1 (Γ.inv_mem (rep q).2)⟩ : Γ) • F_Γ := fun δ => by
        ext x
        simp only [F_un, S_q, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_iUnion, inv_inv]
        refine exists_congr fun q => ?_
        have hg : (rep q) • (δ⁻¹ • x) =
            (⟨(δ : G) * (rep q : G)⁻¹, Γ.mul_mem δ.2.1 (Γ.inv_mem (rep q).2)⟩ : Γ)⁻¹ • x := by
          change (rep q : G) * ((δ : G)⁻¹ * x) = ((δ : G) * (rep q : G)⁻¹)⁻¹ * x
          group
        rw [hg]
      rw [hsmul δ₁, hsmul δ₂]
      refine AEDisjoint.iUnion_left_iff.mpr fun q₁ => AEDisjoint.iUnion_right_iff.mpr fun q₂ => ?_
      have hne_pair : (δ₁, q₁) ≠ (δ₂, q₂) := fun h => hne (congrArg Prod.fst h)
      exact hF_Γ.aedisjoint (hpsi_inj.ne hne_pair)
  have hInt_un : IntegrableOn f F_un μG :=
    (@IsFundamentalDomain.integrableOn_iff Γ₀ G ℂ _ _ _ _ _ _ μG hmΓ₀ hinvΓ₀ _
      hFun_fd hF_stab f hf_inv).mpr hInt
  have hEq_stab : (∫ h in F_un, f h ∂μG) = ∫ h in F_stab, f h ∂μG :=
    @IsFundamentalDomain.setIntegral_eq Γ₀ G ℂ _ _ _ _ _ _ μG hmΓ₀ hinvΓ₀ _ _
      hFun_fd hF_stab f hf_inv
  have hshift_eq : ∀ (q : Γ ⧸ Γ₀_sub) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : G → E), (∫ h in S_q q, g h ∂μG) = ∫ h in F_Γ, g ((rep q : G)⁻¹ * h) ∂μG :=
    fun q _ _ _ g => (measurePreserving_mul_left μG (rep q : G)⁻¹).setIntegral_image_emb
      (MeasurableEquiv.mulLeft (rep q : G)⁻¹).measurableEmbedding g F_Γ
  have hq_int : ∀ q : Γ ⧸ Γ₀_sub,
      Integrable (fun h : G => f ((rep q : G)⁻¹ * h)) (μG.restrict F_Γ) := fun q => by
    have hmp := (measurePreserving_mul_left μG (rep q : G)⁻¹).restrict_image_emb
      (MeasurableEquiv.mulLeft (rep q : G)⁻¹).measurableEmbedding F_Γ
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.mulLeft (rep q : G)⁻¹).measurableEmbedding).mpr
      (hInt_un.mono_set (Set.subset_iUnion S_q q))
  have hq_sum : Summable fun q : Γ ⧸ Γ₀_sub => ∫ h, ‖f ((rep q : G)⁻¹ * h)‖ ∂(μG.restrict F_Γ) := by
    have hhas := MeasureTheory.hasSum_integral_iUnion_ae hSq_meas hSq_disj hInt_un.norm
    have hcongr : (fun q : Γ ⧸ Γ₀_sub => ∫ h in S_q q, ‖f h‖ ∂μG) =
        fun q : Γ ⧸ Γ₀_sub => ∫ h, ‖f ((rep q : G)⁻¹ * h)‖ ∂(μG.restrict F_Γ) :=
      funext fun q => hshift_eq q fun h => ‖f h‖
    rw [← hcongr]
    exact hhas.summable
  calc
    (∫ h in F_Γ, (∑' x : momentFiber H β, Φ (h⁻¹ • x.1)) ∂μG)
        = ∫ h, (∑' q : Γ ⧸ Γ₀_sub, f ((rep q : G)⁻¹ * h)) ∂(μG.restrict F_Γ) := by
          simp_rw [htsum_eq]
    _ = ∑' q : Γ ⧸ Γ₀_sub, ∫ h in F_Γ, f ((rep q : G)⁻¹ * h) ∂μG :=
          (MeasureTheory.integral_tsum_of_summable_integral_norm hq_int hq_sum).symm
    _ = ∑' q : Γ ⧸ Γ₀_sub, ∫ h in S_q q, f h ∂μG := tsum_congr fun q => (hshift_eq q f).symm
    _ = ∫ h in F_un, f h ∂μG := (MeasureTheory.integral_iUnion_ae hSq_meas hSq_disj hInt_un).symm
    _ = ∫ h in F_stab, f h ∂μG := hEq_stab

/-- **Transitive Single-Orbit Unfolding Theorem**: unfolds the integral over $\Gamma \backslash G$
of the $\Omega_\beta(V)$ fiber sum into $\mathrm{vol}(\Gamma_{x_0} \backslash G_{x_0})$ times the
global orbital Whittaker integral (\label{thm:us-of-orbital-unfolding}). -/
theorem orbital_unfolding_identity
    {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}
    {H : HermitianSpace K σ V} {β : Matrix (Fin n) (Fin n) K}
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μG : Measure G) [Measure.IsMulLeftInvariant μG] [MulAction G (Fin n → V)]
    (Γ : Subgroup G) [Countable Γ]
    (hinv : ∀ γ : Γ, ∀ {x : Fin n → V}, x ∈ momentFiber H β → (γ : G) • x ∈ momentFiber H β)
    {x₀ : momentFiber H β} (htrans : ∀ x : momentFiber H β, ∃ γ : Γ, (γ : G) • x₀.1 = x.1)
    {F_Γ F_stab : Set G} (hF_Γ : IsFundamentalDomain Γ F_Γ μG)
    (hF_stab : IsFundamentalDomain (rationalStabilizer Γ x₀.1) F_stab μG)
    {G_stab : Subgroup G} [MeasurableSpace G_stab] (hG_stab : ∀ u : G_stab, (u : G) • x₀.1 = x₀.1)
    (μ_stab : Measure G_stab) [SFinite μ_stab] {F_stab_sub : Set G_stab}
    (hfin : μ_stab F_stab_sub ≠ ⊤)
    {Q : Type*} [MeasurableSpace Q] (μQ : Measure Q) [SFinite μQ] (sec : Q → G)
    (hemb : MeasurableEmbedding (fun p : G_stab × Q => (p.1 : G) * sec p.2))
    (hmap : Measure.map (fun p : G_stab × Q => (p.1 : G) * sec p.2)
      ((μ_stab.restrict F_stab_sub).prod μQ) = μG.restrict F_stab)
    (Φ : (Fin n → V) → ℂ) (hIntQ : Integrable (fun q : Q => Φ ((sec q)⁻¹ • x₀.1)) μQ) :
    (∫ h in F_Γ, (∑' x : momentFiber H β, Φ (h⁻¹ • x.1)) ∂μG) =
      (μ_stab.real F_stab_sub : ℂ) * orbitalWhittakerIntegral μQ sec Φ x₀.1 := by
  let ν : Measure (G_stab × Q) := (μ_stab.restrict F_stab_sub).prod μQ
  have hprod_int : Integrable (fun p : G_stab × Q => (1 : ℂ) * Φ ((sec p.2)⁻¹ • x₀.1)) ν :=
    (integrableOn_const (hs := hfin)).mul_prod hIntQ
  have hpt : ∀ p : G_stab × Q,
      Φ (((p.1 : G) * sec p.2)⁻¹ • x₀.1) = (1 : ℂ) * Φ ((sec p.2)⁻¹ • x₀.1) := fun ⟨u, q⟩ => by
    simp only [mul_inv_rev, mul_smul, one_mul]
    have hu_inv : (u : G)⁻¹ • x₀.1 = x₀.1 := by
      calc
        (u : G)⁻¹ • x₀.1 = (u : G)⁻¹ • ((u : G) • x₀.1) := by rw [hG_stab u]
        _ = x₀.1 := inv_smul_smul (u : G) x₀.1
    rw [hu_inv]
  have hInt_stab : IntegrableOn (fun h : G => Φ (h⁻¹ • x₀.1)) F_stab μG := by
    change Integrable (fun h : G => Φ (h⁻¹ • x₀.1)) (μG.restrict F_stab)
    rw [← hmap, hemb.integrable_map_iff]
    exact hprod_int.congr (Filter.Eventually.of_forall fun p => (hpt p).symm)
  rw [setIntegral_tsum_momentFiber_eq_setIntegral_stabilizer μG Γ hinv htrans hF_Γ hF_stab Φ
    hInt_stab]
  change (∫ h, Φ (h⁻¹ • x₀.1) ∂(μG.restrict F_stab)) = _
  rw [← hmap, hemb.integral_map]
  simp_rw [hpt]
  rw [MeasureTheory.integral_prod_mul (μ := μ_stab.restrict F_stab_sub) (ν := μQ)
    (fun _ : G_stab => (1 : ℂ)) (fun q : Q => Φ ((sec q)⁻¹ • x₀.1))]
  simp [orbitalWhittakerIntegral, integral_const, measureReal_def]

/-- **Euler Factorization of the Global Orbital Whittaker Integral** across a finite set of places
$S$ for pure-tensor Schwartz--Bruhat amplitudes (\label{cor:us-of-whittaker-euler-product}). -/
theorem orbitalWhittakerIntegral_fintype_prod {S : Type*} [Fintype S]
    {Gv Xv Qv : S → Type*} [∀ v, Group (Gv v)] [∀ v, MulAction (Gv v) (Xv v)]
    [∀ v, MeasurableSpace (Qv v)] (μv : ∀ v, Measure (Qv v)) [∀ v, SigmaFinite (μv v)]
    (sec_v : ∀ v, Qv v → Gv v) (Φv : ∀ v, Xv v → ℂ) (x₀ : ∀ v, Xv v) :
    orbitalWhittakerIntegral (Measure.pi μv) (fun q v => sec_v v (q v))
      (fun x => ∏ v : S, Φv v (x v)) x₀ =
      ∏ v : S, orbitalWhittakerIntegral (μv v) (sec_v v) (Φv v) (x₀ v) :=
  MeasureTheory.integral_fintype_prod_eq_prod (fun v qv => Φv v ((sec_v v qv)⁻¹ • x₀ v))

end OrbitalUnfolding

/-! ### 4. Concrete Gaussian-Integer Fiber Witnesses and Singular Multi-Orbit Obstruction -/

section ConcreteGaussianWitnesses

theorem factGaussNoRatSqrtNegOne : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + (0 : ℚ) * r) :=
  ⟨fun r hr => by nlinarith [sq_nonneg r]⟩

local instance instFactGaussNoRatSqrtNegOne : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + (0 : ℚ) * r) :=
  factGaussNoRatSqrtNegOne

/-- The Gaussian rational field $K = \mathbb{Q}(i)$ realized as `QuadraticAlgebra ℚ (-1) 0`
(\label{ex:us-of-gaussian-fibers}). -/
abbrev QuadGauss : Type := QuadraticAlgebra ℚ (-1 : ℚ) 0

@[simp] private lemma qg_zero_re : (0 : QuadGauss).re = 0 := rfl

@[simp] private lemma qg_zero_im : (0 : QuadGauss).im = 0 := rfl

@[simp] private lemma qg_one_re : (1 : QuadGauss).re = 1 := rfl

@[simp] private lemma qg_one_im : (1 : QuadGauss).im = 0 := rfl

/-- Complex conjugation $a + b i \mapsto a - b i$ on $\mathbb{Q}(i)$
(\label{ex:us-of-gaussian-fibers}). -/
def conjGauss : QuadGauss ≃ₐ[ℚ] QuadGauss where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := QuadraticAlgebra.ext rfl (neg_neg z.im)
  right_inv z := QuadraticAlgebra.ext rfl (neg_neg z.im)
  map_mul' x y := QuadraticAlgebra.ext (by simp) (by simp [mul_comm, add_comm])
  map_add' x y := QuadraticAlgebra.ext rfl (by simp [add_comm])
  commutes' q := QuadraticAlgebra.ext rfl (by simp)

@[simp] theorem conjGauss_re (z : QuadGauss) : (conjGauss z).re = z.re := rfl

@[simp] theorem conjGauss_im (z : QuadGauss) : (conjGauss z).im = -z.im := rfl

theorem conjGauss_involutive : Function.Involutive conjGauss := fun z => conjGauss.left_inv z

/-- Canonical ring embedding $\mathbb{Z}[i] \hookrightarrow \mathbb{Q}(i)$. -/
def gaussIntToQuad : GaussianInt →+* QuadGauss where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := QuadraticAlgebra.ext (by simp) (by simp)
  map_mul' x y := QuadraticAlgebra.ext (by simp) (by simp)
  map_zero' := QuadraticAlgebra.ext (by simp) (by simp)
  map_add' x y := QuadraticAlgebra.ext (by simp) (by simp)

theorem gaussIntToQuad_injective : Function.Injective gaussIntToQuad := fun _ _ h =>
  Zsqrtd.ext (Int.cast_injective (congrArg QuadraticAlgebra.re h))
    (Int.cast_injective (congrArg QuadraticAlgebra.im h))

/-- The standard positive-definite rank-1 Hermitian space $h_1(z, w) = z \overline{w}$ over
$\mathbb{Q}(i)$ (\label{ex:us-of-gaussian-fibers}). -/
def gaussRank1Space : HermitianSpace QuadGauss conjGauss QuadGauss where
  form :=
    { toFun := fun z =>
        { toFun := fun w => z * conjGauss w
          map_add' := fun w₁ w₂ => by rw [map_add, mul_add]
          map_smul' := fun a w => by
            simp only [smul_eq_mul, map_mul, RingHom.coe_coe]
            ring }
      map_add' := fun z₁ z₂ => LinearMap.ext fun w => add_mul z₁ z₂ (conjGauss w)
      map_smul' := fun a z => LinearMap.ext fun w => mul_assoc a z (conjGauss w) }
  symm := fun z w => by
    change w * conjGauss z = conjGauss (z * conjGauss w)
    rw [map_mul, conjGauss_involutive w, mul_comm]
  nondegenerate := fun z hz => by
    have h1 : z * conjGauss 1 = 0 := hz 1
    simpa using h1

@[simp] theorem gaussRank1Space_form (z w : QuadGauss) :
    gaussRank1Space.form z w = z * conjGauss w := rfl

theorem hermitianGramMatrix_gaussRank1_one :
    hermitianGramMatrix gaussRank1Space (fun _ : Fin 1 => (1 : QuadGauss)) = 1 :=
  Matrix.ext fun i j => by
    fin_cases i
    fin_cases j
    simp [hermitianGramMatrix]

/-- Integral Gaussian norm-$m$ moment fiber $\Omega_m(\mathbb{Z}[i])$
(\label{ex:us-of-gaussian-fibers}). -/
def gaussNormFiber (m : ℤ) : Set GaussianInt :=
  {z : GaussianInt | (fun _ : Fin 1 => gaussIntToQuad z) ∈
    momentFiber gaussRank1Space (Matrix.of fun _ _ => (m : QuadGauss))}

theorem mem_gaussNormFiber_iff (m : ℤ) (z : GaussianInt) :
    z ∈ gaussNormFiber m ↔ z.re ^ 2 + z.im ^ 2 = m := by
  simp only [gaussNormFiber, Set.mem_ofPred_eq, mem_momentFiber_iff, ← Matrix.ext_iff,
    Fin.forall_fin_one, hermitianGramMatrix_apply, gaussRank1Space_form, Matrix.of_apply]
  rw [QuadraticAlgebra.ext_iff]
  have hre : (gaussIntToQuad z * conjGauss (gaussIntToQuad z)).re =
      (z.re : ℚ) ^ 2 + (z.im : ℚ) ^ 2 := by
    simp [gaussIntToQuad]
    ring
  have him : (gaussIntToQuad z * conjGauss (gaussIntToQuad z)).im = 0 := by
    simp [gaussIntToQuad]
    ring
  rw [hre, him, show ((m : QuadGauss)).re = (m : ℚ) by simp, show ((m : QuadGauss)).im = 0 by simp]
  simp only [and_true]
  exact_mod_cast Iff.rfl

/-- Explicit 4-element unit `Finset` $\{1, -1, i, -i\} \subset \mathbb{Z}[i]$. -/
def gaussUnitsFinset : Finset GaussianInt := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩}

/-- The norm-$1$ fiber $\Omega_1(\mathbb{Z}[i])$ consists of the exact $4$ Gaussian units
$\{\pm 1, \pm i\}$ (\label{ex:us-of-gaussian-fibers}). -/
theorem gaussNorm1_eq_units :
    gaussNormFiber 1 = (gaussUnitsFinset : Set GaussianInt) ∧ gaussUnitsFinset.card = 4 := by
  refine ⟨?_, by decide⟩
  ext ⟨a, b⟩
  rw [mem_gaussNormFiber_iff, Finset.mem_coe]
  refine ⟨fun h => ?_, (by decide : ∀ z ∈ gaussUnitsFinset, z.re ^ 2 + z.im ^ 2 = 1) ⟨a, b⟩⟩
  simp only [gaussUnitsFinset, Finset.mem_insert, Finset.mem_singleton, Zsqrtd.ext_iff]
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  interval_cases a
  · simp [show b = 0 by nlinarith]
  · rcases sq_eq_one_iff.mp (by linear_combination h : b ^ 2 = 1) with rfl | rfl
    · simp
    · simp
  · simp [show b = 0 by nlinarith]

/-- Explicit 8-element norm-$5$ `Finset` $\{\pm 1 \pm 2i, \pm 2 \pm i\} \subset \mathbb{Z}[i]$. -/
def gaussNorm5Finset : Finset GaussianInt :=
  {⟨1, 2⟩, ⟨1, -2⟩, ⟨-1, 2⟩, ⟨-1, -2⟩, ⟨2, 1⟩, ⟨2, -1⟩, ⟨-2, 1⟩, ⟨-2, -1⟩}

/-- The norm-$5$ fiber $\Omega_5(\mathbb{Z}[i])$ has exact cardinality $8$
(\label{ex:us-of-gaussian-fibers}). -/
theorem gaussNorm5_eq_eight_points :
    gaussNormFiber 5 = (gaussNorm5Finset : Set GaussianInt) ∧ gaussNorm5Finset.card = 8 := by
  refine ⟨?_, by decide⟩
  ext ⟨a, b⟩
  rw [mem_gaussNormFiber_iff, Finset.mem_coe]
  refine ⟨fun h => ?_, (by decide : ∀ z ∈ gaussNorm5Finset, z.re ^ 2 + z.im ^ 2 = 5) ⟨a, b⟩⟩
  simp only [gaussNorm5Finset, Finset.mem_insert, Finset.mem_singleton, Zsqrtd.ext_iff]
  have ha1 : -2 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 2 := by nlinarith [sq_nonneg b]
  interval_cases a
  · rcases sq_eq_one_iff.mp (by linear_combination h : b ^ 2 = 1) with rfl | rfl
    · simp
    · simp
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (by linear_combination h : b ^ 2 = (2 : ℤ) ^ 2) with rfl | rfl
    · simp
    · simp
  · exact False.elim ((by decide : ∀ x ∈ Finset.Icc (-2 : ℤ) 2, 0 ^ 2 + x ^ 2 ≠ 5) b
      (Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩) h)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (by linear_combination h : b ^ 2 = (2 : ℤ) ^ 2) with rfl | rfl
    · simp
    · simp
  · rcases sq_eq_one_iff.mp (by linear_combination h : b ^ 2 = 1) with rfl | rfl
    · simp
    · simp

/-- The rational Pythagorean unitary scalar $u_{3,4,5} = (3 + 4i)/5 \in U(1)(\mathbb{Q})$ maps
$2 - i \mapsto 2 + i$ inside the norm-$5$ fiber (\label{ex:us-of-gaussian-fibers}). -/
theorem gaussPythagScalar_maps_norm5 :
    let u : QuadGauss := QuadraticAlgebra.mk (3 / 5) (4 / 5)
    gaussRank1Space.form u u = 1 ∧
      u * gaussIntToQuad ⟨2, -1⟩ = gaussIntToQuad ⟨2, 1⟩ := by
  refine ⟨QuadraticAlgebra.ext ?_ ?_, QuadraticAlgebra.ext ?_ ?_⟩
  · simp [gaussRank1Space]
    norm_num
  · simp [gaussRank1Space]
    ring
  · simp [gaussIntToQuad]
    norm_num
  · simp [gaussIntToQuad]
    norm_num

/-- Diagonal unit-sign Hermitian space on $\mathbb{Q}(i)^n$. -/
def gaussDiagSpace {n : ℕ} (sgn : Fin n → ℤˣ) :
    HermitianSpace QuadGauss conjGauss (Fin n → QuadGauss) where
  form :=
    { toFun := fun x =>
        { toFun := fun y => ∑ i : Fin n, ((sgn i : ℤ) : QuadGauss) * x i * conjGauss (y i)
          map_add' := fun y₁ y₂ => by
            simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a y => by
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        change (∑ i : Fin n, ((sgn i : ℤ) : QuadGauss) * (x₁ i + x₂ i) * conjGauss (y i)) =
          (∑ i : Fin n, ((sgn i : ℤ) : QuadGauss) * x₁ i * conjGauss (y i)) +
            ∑ i : Fin n, ((sgn i : ℤ) : QuadGauss) * x₂ i * conjGauss (y i)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := fun a x => LinearMap.ext fun y => by
        change (∑ i : Fin n, ((sgn i : ℤ) : QuadGauss) * (a * x i) * conjGauss (y i)) =
          a * ∑ i : Fin n, ((sgn i : ℤ) : QuadGauss) * x i * conjGauss (y i)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  symm := fun x y => by
    change (∑ i : Fin n, ((sgn i : ℤ) : QuadGauss) * y i * conjGauss (x i)) =
      conjGauss (∑ i : Fin n, ((sgn i : ℤ) : QuadGauss) * x i * conjGauss (y i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_intCast, conjGauss_involutive]
    ring
  nondegenerate := fun x hx => funext fun i => by
    have hi : (∑ j : Fin n, ((sgn j : ℤ) : QuadGauss) * x j *
        conjGauss ((Pi.single i (1 : QuadGauss) : Fin n → QuadGauss) j)) = 0 :=
      hx (Pi.single i 1)
    rw [Finset.sum_eq_single i] at hi
    · rw [Pi.single_eq_same, map_one, mul_one] at hi
      have hsgn : ((sgn i : ℤ) : QuadGauss) ≠ 0 := by
        rcases Int.units_eq_one_or (sgn i) with h | h
        · simp [h]
        · simp [h]
      exact (mul_eq_zero.mp hi).resolve_left hsgn
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, map_zero, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ i))

@[simp] theorem gaussDiagSpace_form {n : ℕ} (sgn : Fin n → ℤˣ) (x y : Fin n → QuadGauss) :
    (gaussDiagSpace sgn).form x y =
      ∑ i : Fin n, ((sgn i : ℤ) : QuadGauss) * x i * conjGauss (y i) := rfl

/-- The standard positive-definite rank-2 Hermitian space over $\mathbb{Q}(i)$
(\label{ex:us-of-rank2-unitary-unfolding}). -/
def gaussRank2Space : HermitianSpace QuadGauss conjGauss (Fin 2 → QuadGauss) :=
  gaussDiagSpace ![1, 1]

@[simp] theorem gaussRank2Space_form (v w : Fin 2 → QuadGauss) :
    gaussRank2Space.form v w = v 0 * conjGauss (w 0) + v 1 * conjGauss (w 1) := by
  simp [gaussRank2Space, Fin.sum_univ_two]

/-- Concrete $2 \times 2$ off-diagonal Pythagorean unitary equivalence
$(v_0, v_1) \mapsto (\frac{3 + 4i}{5} v_1, \frac{3 - 4i}{5} v_0)$ on `gaussRank2Space`
(\label{ex:us-of-rank2-unitary-unfolding}). -/
def gaussPythagUnitary : (Fin 2 → QuadGauss) ≃ₗ[QuadGauss] (Fin 2 → QuadGauss) :=
  let u : QuadGauss := QuadraticAlgebra.mk (3 / 5) (4 / 5)
  have hu : u * conjGauss u = 1 := gaussPythagScalar_maps_norm5.1
  have hu' : conjGauss u * u = 1 := (mul_comm (conjGauss u) u).trans hu
  { toFun := fun v => ![u * v 1, conjGauss u * v 0]
    invFun := fun v => ![u * v 1, conjGauss u * v 0]
    map_add' := fun v₁ v₂ => funext <| Fin.forall_fin_two.mpr
      ⟨mul_add u (v₁ 1) (v₂ 1), mul_add (conjGauss u) (v₁ 0) (v₂ 0)⟩
    map_smul' := fun a v => funext <| Fin.forall_fin_two.mpr
      ⟨by dsimp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, RingHom.id_apply]
          ring,
       by dsimp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
            RingHom.id_apply]
          ring⟩
    left_inv := fun v => funext <| Fin.forall_fin_two.mpr
      ⟨by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← mul_assoc, hu, one_mul],
       by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← mul_assoc, hu', one_mul]⟩
    right_inv := fun v => funext <| Fin.forall_fin_two.mpr
      ⟨by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← mul_assoc, hu, one_mul],
       by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← mul_assoc, hu', one_mul]⟩ }

/-- `gaussPythagUnitary` belongs to `unitaryIsometrySubgroup gaussRank2Space` and preserves all
$2 \times 2$ Hermitian Gram matrices (\label{ex:us-of-rank2-unitary-unfolding}). -/
theorem gaussPythagUnitary_mem_isometry :
    gaussPythagUnitary ∈ unitaryIsometrySubgroup gaussRank2Space ∧
      ∀ x : Fin 2 → Fin 2 → QuadGauss,
        hermitianGramMatrix gaussRank2Space (gaussPythagUnitary ∘ x) =
          hermitianGramMatrix gaussRank2Space x := by
  let u : QuadGauss := QuadraticAlgebra.mk (3 / 5) (4 / 5)
  have hu_norm : u * conjGauss u = 1 := gaussPythagScalar_maps_norm5.1
  have hu : gaussPythagUnitary ∈ unitaryIsometrySubgroup gaussRank2Space := fun v w => by
    rw [gaussRank2Space_form, gaussRank2Space_form]
    change (u * v 1) * conjGauss (u * w 1) + (conjGauss u * v 0) * conjGauss (conjGauss u * w 0) =
      v 0 * conjGauss (w 0) + v 1 * conjGauss (w 1)
    rw [map_mul, map_mul, conjGauss_involutive u]
    linear_combination (v 0 * conjGauss (w 0) + v 1 * conjGauss (w 1)) * hu_norm
  exact ⟨hu, fun x => hermitianGramMatrix_comp_isometry gaussRank2Space hu x⟩

theorem hermitianGramMatrix_gaussRank2_stdBasis :
    hermitianGramMatrix gaussRank2Space ![![(1 : QuadGauss), 0], ![0, 1]] = 1 :=
  Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by simp [hermitianGramMatrix], by simp [hermitianGramMatrix]⟩,
     Fin.forall_fin_two.mpr ⟨by simp [hermitianGramMatrix], by simp [hermitianGramMatrix]⟩⟩

/-- Concrete infinite-series moment-fiber extraction on $X = \mathbb{Z}$ with $\mu(k) = k^2$ and
$\varphi(k) = 2^{-|k|}$ at $\beta = 0$ and $\beta = 1$
(\label{ex:us-of-rank2-unitary-unfolding}). -/
theorem fourierThetaCoeff_int_sq_one :
    let φ : ℤ → ℂ := fun k => (1 / 2 : ℂ) ^ k.natAbs
    Summable (fun k : ℤ => ‖φ k‖) ∧
      fourierThetaCoeff (fun k : ℤ => k ^ 2) φ 0 = 1 ∧
      fourierThetaCoeff (fun k : ℤ => k ^ 2) φ 1 = 1 := by
  intro φ
  have hgeom : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable fun k : ℤ => ‖φ k‖ := by
    have heq : (fun k : ℤ => ‖φ k‖) = fun k : ℤ => (1 / 2 : ℝ) ^ k.natAbs := funext fun k => by
      simp [φ]
    rw [heq, summable_int_iff_summable_nat_and_neg]
    exact ⟨hgeom, by simpa using hgeom⟩
  have h0 : fourierThetaCoeff (fun k : ℤ => k ^ 2) φ 0 = 1 := by
    rw [fourierThetaCoeff_eq_tsum_fiber _ φ hsum 0]
    change (∑' x : ({k : ℤ | k ^ 2 = 0} : Set ℤ), φ x.1) = 1
    rw [tsum_subtype, tsum_eq_single (0 : ℤ)]
    · simp [φ]
    · intro k hk
      simp [hk]
  have h1 : fourierThetaCoeff (fun k : ℤ => k ^ 2) φ 1 = 1 := by
    rw [fourierThetaCoeff_eq_tsum_fiber _ φ hsum 1]
    change (∑' x : ({k : ℤ | k ^ 2 = 1} : Set ℤ), φ x.1) = 1
    rw [tsum_subtype, tsum_eq_sum (s := ({1, -1} : Finset ℤ))]
    · rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
      simp [φ]
      norm_num
    · intro k hk
      have hk' : k ∉ ({x : ℤ | x ^ 2 = 1} : Set ℤ) := by
        rw [Set.mem_ofPred, sq_eq_one_iff]
        simpa using hk
      exact Set.indicator_of_notMem hk' φ
  exact ⟨hsum, h0, h1⟩

/-- Concrete orbital Whittaker evaluations over finite counting measures and 2-place products
(\label{ex:us-of-rank2-unitary-unfolding}). -/
theorem finite_unit_orbital_unfolding_witness :
    orbitalWhittakerIntegral (Measure.count : Measure (Fin 4))
      (fun _ => (1 : QuadGauss ≃ₗ[QuadGauss] QuadGauss))
      (fun _ : QuadGauss => (1 : ℂ)) 1 = 4 ∧
    orbitalWhittakerIntegral (Measure.pi fun _ : Fin 2 => (Measure.count : Measure (Fin 1)))
      (fun _ (_ : Fin 2) => (1 : QuadGauss ≃ₗ[QuadGauss] QuadGauss))
      (fun x : Fin 2 → QuadGauss =>
        ∏ v : Fin 2, (if v = 0 then fun _ => (2 : ℂ) else fun _ => 3) (x v))
      (fun _ => 1) = 6 := by
  refine ⟨?_, ?_⟩
  · rw [orbitalWhittakerIntegral,
      MeasureTheory.integral_fintype (Integrable.of_finite (μ := Measure.count))]
    simp
  · rw [orbitalWhittakerIntegral_fintype_prod
      (Gv := fun _ : Fin 2 => QuadGauss ≃ₗ[QuadGauss] QuadGauss)
      (Xv := fun _ : Fin 2 => QuadGauss) (Qv := fun _ : Fin 2 => Fin 1)
      (fun _ => Measure.count) (fun _ _ => 1)
      (fun v => if v = 0 then fun _ => (2 : ℂ) else fun _ => 3) (fun _ => 1)]
    simp [Fin.prod_univ_two, orbitalWhittakerIntegral,
      MeasureTheory.integral_fintype Integrable.of_finite]
    norm_num

/-- **General Singular Moment-Fiber Multi-Orbit Theorem**: in any isotropic Hermitian space with
$v_0 \ne 0$ and $h_V(v_0, v_0) = 0$, the singular fiber $\Omega_0(V)$ contains both $0$ and a
nonzero tuple that no $K$-linear equivalence can link (\label{thm:us-of-singular-multi-orbit}). -/
theorem not_single_orbit_zero_momentFiber_of_isotropic
    {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} [NeZero n]
    (H : HermitianSpace K σ V) {v₀ : V} (hv₀_ne : v₀ ≠ 0) (hv₀_iso : H.form v₀ v₀ = 0) :
    let x₁ : Fin n → V := fun _ => v₀
    (0 : Fin n → V) ∈ momentFiber H 0 ∧
      x₁ ∈ momentFiber H 0 ∧
      x₁ ≠ 0 ∧
      ¬ (∃ u : V ≃ₗ[K] V, u 0 = v₀) ∧
      ¬ (∃ u ∈ unitaryIsometrySubgroup H, u ∘ (0 : Fin n → V) = x₁) := by
  intro x₁
  have hx1 : x₁ ∈ momentFiber H 0 :=
    Matrix.ext fun _ _ => by simp [hermitianGramMatrix, x₁, hv₀_iso]
  have hno_lin : ¬ ∃ u : V ≃ₗ[K] V, u 0 = v₀ := by
    rintro ⟨u, hu⟩
    rw [map_zero] at hu
    exact hv₀_ne hu.symm
  refine ⟨by simp, hx1, fun h => hv₀_ne (congrFun h (0 : Fin n)), hno_lin, ?_⟩
  rintro ⟨u, _, hu0⟩
  exact hno_lin ⟨u, congrFun hu0 (0 : Fin n)⟩

/-- Concrete split signature-$(1, 1)$ Hermitian space $v_0 \overline{w_0} - v_1 \overline{w_1}$ over
$\mathbb{Q}(i)$ (\label{thm:us-of-singular-multi-orbit}). -/
def gaussSplitSpace : HermitianSpace QuadGauss conjGauss (Fin 2 → QuadGauss) :=
  gaussDiagSpace ![1, -1]

@[simp] theorem gaussSplitSpace_form (v w : Fin 2 → QuadGauss) :
    gaussSplitSpace.form v w = v 0 * conjGauss (w 0) - v 1 * conjGauss (w 1) := by
  simp [gaussSplitSpace, Fin.sum_univ_two, sub_eq_add_neg]

/-- Unconditional concrete sharpness counterexample on `gaussSplitSpace`: the singular fiber
$\Omega_0(\mathbb{Q}(i)^{1,1})$ contains both $0$ and the nonzero isotropic vector $(1, 1)$ in
distinct $U(1, 1)$-orbits (\label{thm:us-of-singular-multi-orbit}). -/
theorem gaussSplitSpace_singular_multi_orbit :
    let x₁ : Fin 1 → Fin 2 → QuadGauss := fun _ => ![(1 : QuadGauss), 1]
    (0 : Fin 1 → Fin 2 → QuadGauss) ∈ momentFiber gaussSplitSpace 0 ∧
      x₁ ∈ momentFiber gaussSplitSpace 0 ∧
      x₁ ≠ 0 ∧
      ¬ (∃ u : (Fin 2 → QuadGauss) ≃ₗ[QuadGauss] (Fin 2 → QuadGauss), u 0 = ![1, 1]) ∧
      ¬ (∃ u ∈ unitaryIsometrySubgroup gaussSplitSpace,
          u ∘ (0 : Fin 1 → Fin 2 → QuadGauss) = x₁) := by
  apply not_single_orbit_zero_momentFiber_of_isotropic gaussSplitSpace
  · intro h
    exact one_ne_zero (congrFun h 0)
  · simp

end ConcreteGaussianWitnesses

end UnitaryShimura.OrbitalFourier
