module

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Radial
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Complex Zernike Unit-Disk Basis and $L^2$ Completeness

This module defines the $L^2$-normalized complex Zernike basis functions $Z_n^m(z)$ on the closed
unit disk $\overline{\mathbb{D}} = \{z \in \mathbb{C} : |z| \le 1\}$, proves their global
$C^\infty$ smoothness, polar representation, symmetries, unit-disk $L^2$ orthonormality, and
completeness as a `HilbertBasis` of $L^2(\overline{\mathbb{D}}, \mathrm{d}A)$:

1. **Admissible Zernike indices and globally smooth disk basis**: `Zernike.Admissible`,
   `Zernike.Index`, and the polynomial-azimuthal definition `Zernike.basis`
   $$Z_n^m(z) = \sqrt{\frac{n+1}{\pi}}\, P_n^{|m|}(|z|^2) \cdot
     \begin{cases} z^m, & m \ge 0, \\ \bar{z}^{|m|}, & m < 0, \end{cases}$$
   with global smoothness `Zernike.contDiff_basis`, polar identity `Zernike.basis_circleMap`,
   conjugation `Zernike.basis_conj`, parity `Zernike.basis_neg`, and rotation equivariance
   `Zernike.basis_rot`.
2. **Zernike moments**: `Zernike.moment` as the $L^2(\overline{\mathbb{D}})$ inner-product
   pairing $\int_{\overline{\mathbb{D}}} f(z)\,\overline{Z_n^m(z)}\,\mathrm{d}A(z)$, its polar
   decomposition `Zernike.moment_eq_circleMap`, rotation equivariance `Zernike.moment_rot`, and
   conjugate symmetry for real-valued functions `Zernike.moment_conj_of_realValued`.
3. **Unit-disk $L^2$ orthonormality**: `Zernike.integral_conj_basis_mul_basis` and its
   unconditional form `Zernike.integral_conj_basis_mul_basis_general` via polar Fubini and the
   shifted Jacobi orthogonality on $[-1, 1]$.
4. **Uniform polynomial density and $L^2$ Hilbert basis**: `Zernike.basisContinuousMap`,
   `Zernike.basisLp`, Stone–Weierstrass density
   `Zernike.topologicalClosure_span_basisContinuousMap_eq_top`, trivial orthogonal complement
   `Zernike.orthogonal_span_basisLp_eq_bot`, and the complete orthonormal Hilbert basis
   `Zernike.hilbertBasis` with unconditional expansion `Zernike.hasSum_repr`.

## Main declarations

* `Zernike.Admissible`, `Zernike.admissible_def`, `Zernike.admissible_iff`,
  `Zernike.admissible_neg`, `Zernike.Index`.
* `Zernike.basis`, `Zernike.basis_def`, `Zernike.basis_apply`, `Zernike.basis_of_not_admissible`,
  `Zernike.contDiff_basis`, `Zernike.continuous_basis`, `Zernike.basis_circleMap`,
  `Zernike.basis_conj`, `Zernike.basis_neg`, `Zernike.basis_rot`.
* `Zernike.moment`, `Zernike.moment_def`, `Zernike.moment_eq_circleMap`, `Zernike.moment_rot`,
  `Zernike.moment_conj_of_realValued`.
* `Zernike.integral_conj_basis_mul_basis`, `Zernike.integral_conj_basis_mul_basis_general`.
* `Zernike.basisContinuousMap`, `Zernike.basisLp`, `Zernike.orthonormal_basisLp`,
  `Zernike.topologicalClosure_span_basisContinuousMap_eq_top`,
  `Zernike.orthogonal_span_basisLp_eq_bot`, `Zernike.hilbertBasis`, `Zernike.coe_hilbertBasis`,
  `Zernike.hasSum_repr`, `Zernike.inner_basisLp_eq_moment`.
* `Zernike.basis_zero_zero`, `Zernike.normSq_basis_zero_zero_integral_eq_one`,
  `Zernike.basis_one_zero_eq_zero`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace Zernike

/-! ### Section 1: Valid Indices and Smooth Complex Zernike Basis -/

/-- Admissibility condition for Zernike indices `(n, m) : ℕ × ℤ`: $|m| \le n$ and $n - |m|$ is
even. -/
@[expose] def Admissible (n : ℕ) (m : ℤ) : Prop :=
  m.natAbs ≤ n ∧ Even (n - m.natAbs)

/-- Unapplied definitional expansion of `Zernike.Admissible`. -/
theorem admissible_def :
    Admissible = fun (n : ℕ) (m : ℤ) ↦ m.natAbs ≤ n ∧ Even (n - m.natAbs) :=
  rfl

/-- Characterization of `Zernike.Admissible n m`. -/
@[simp, grind =]
theorem admissible_iff (n : ℕ) (m : ℤ) :
    Admissible n m ↔ m.natAbs ≤ n ∧ Even (n - m.natAbs) :=
  Iff.rfl

/-- Negating the azimuthal index preserves `Zernike.Admissible`. -/
@[grind =]
theorem admissible_neg (n : ℕ) (m : ℤ) : Admissible n (-m) ↔ Admissible n m := by
  simp

/-- Decidability of `Zernike.Admissible n m`. -/
instance instDecidableAdmissible (n : ℕ) (m : ℤ) : Decidable (Admissible n m) :=
  decidable_of_iff (m.natAbs ≤ n ∧ Even (n - m.natAbs)) (admissible_iff n m).symm

/-- The subtype of valid Zernike index pairs `(n, m) : ℕ × ℤ`. -/
abbrev Index : Type :=
  { p : ℕ × ℤ // Admissible p.1 p.2 }

/-- The $L^2$-normalized complex Zernike disk basis function $Z_n^m(z)$ on $\mathbb{C}$, defined
globally via the radial-square factor $P_n^{|m|}(|z|^2)$ so that $Z_n^m \in C^\infty(\mathbb{C})$
with no coordinate singularity at the origin. -/
@[expose] def basis (n : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  ((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
      (radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) *
    (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs)

/-- Unapplied definitional expansion of `Zernike.basis`. -/
theorem basis_def (n : ℕ) (m : ℤ) :
    basis n m = fun z : ℂ ↦
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
          (radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) *
        (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) :=
  rfl

/-- Pointwise evaluation formula for `Zernike.basis`. -/
@[simp, grind =]
theorem basis_apply (n : ℕ) (m : ℤ) (z : ℂ) :
    basis n m z =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        (((radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) *
        (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) := by
  simp [basis_def, Complex.ofReal_mul]

/-- Vanishing of `Zernike.basis n m` outside the admissible index regime
`Zernike.Admissible n m`. -/
theorem basis_of_not_admissible {n : ℕ} {m : ℤ} (h : ¬ Admissible n m) (z : ℂ) :
    basis n m z = 0 := by
  simp [radialSqPart_of_not_valid ℝ (mt (admissible_iff n m).mpr h)]

/-- Global $C^\infty$ smoothness of `Zernike.basis n m` on $\mathbb{C}$ over $\mathbb{R}$. -/
theorem contDiff_basis (n : ℕ) (m : ℤ) : ContDiff ℝ ∞ (basis n m) := by
  have hnormSq : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.normSq z) := by
    have heq : (fun z : ℂ ↦ Complex.normSq z) =
        fun z : ℂ ↦ (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
      ext z
      simp [Complex.normSq_apply, sq]
    rw [heq]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have hrad : ContDiff ℝ ∞
      (fun z : ℂ ↦ (((radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ)) := by
    have heval : ContDiff ℝ ∞
        (fun x : ℝ ↦ (radialSqPart ℝ n m).eval x) := by
      have hsum : (fun x : ℝ ↦ (radialSqPart ℝ n m).eval x) =
          fun x : ℝ ↦ ∑ i ∈ Finset.range ((radialSqPart ℝ n m).natDegree + 1),
            (radialSqPart ℝ n m).coeff i * x ^ i := by
        ext x
        exact Polynomial.eval_eq_sum_range _
      rw [hsum]
      exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
    have hcoe : (fun z : ℂ ↦
          (((radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ)) =
        (RCLike.ofRealCLM (K := ℂ)) ∘
          ((fun x : ℝ ↦ (radialSqPart ℝ n m).eval x) ∘
            (fun z : ℂ ↦ Complex.normSq z)) := by
      ext z
      simp [RCLike.ofRealCLM_apply]
    rw [hcoe]
    exact (RCLike.ofRealCLM (K := ℂ)).contDiff.comp (heval.comp hnormSq)
  have haz : ContDiff ℝ ∞
      (fun z : ℂ ↦ if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte]
      exact contDiff_id.pow m.natAbs
    · simp only [hm, ↓reduceIte]
      have hconj : ContDiff ℝ ∞ (fun z : ℂ ↦ starRingEnd ℂ z) := Complex.conjCLE.contDiff
      exact hconj.pow m.natAbs
  have hfun : basis n m = fun z : ℂ ↦
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        (((radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) *
        (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) := by
    ext z
    exact basis_apply n m z
  rw [hfun]
  exact (contDiff_const.mul hrad).mul haz

/-- Continuity of `Zernike.basis n m` on $\mathbb{C}$. -/
theorem continuous_basis (n : ℕ) (m : ℤ) : Continuous (basis n m) :=
  (contDiff_basis n m).continuous

/-- Polar coordinate formula
$Z_n^m(r e^{i\theta}) = \sqrt{\frac{n+1}{\pi}}\, R_n^{|m|}(r)\, e^{i m \theta}$ for $r \ge 0$. -/
theorem basis_circleMap {n : ℕ} {m : ℤ} {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    basis n m (circleMap 0 r θ) =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
          (radialPoly ℝ n m).eval r : ℝ) : ℂ) *
        Complex.exp (Complex.I * m * θ) := by
  let _ := hr
  have hnormSq : Complex.normSq (circleMap 0 r θ) = r ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_circleMap_zero, sq_abs]
  have hrad : (radialPoly ℝ n m).eval r =
      r ^ m.natAbs * (radialSqPart ℝ n m).eval (r ^ 2) := by
    rw [radialPoly_eq_X_pow_mul_sqPart ℝ n m, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X]
  have haz : (if 0 ≤ m then (circleMap 0 r θ) ^ m.natAbs
        else (starRingEnd ℂ (circleMap 0 r θ)) ^ m.natAbs) =
      ((r ^ m.natAbs : ℝ) : ℂ) * Complex.exp (Complex.I * m * θ) := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte, circleMap_zero, mul_pow, ← Complex.ofReal_pow,
        ← Complex.exp_nat_mul]
      have hmcast : ((m.natAbs : ℕ) : ℂ) = (m : ℂ) :=
        congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_of_nonneg hm)
      rw [hmcast]
      ring_nf
    · simp only [hm, ↓reduceIte, circleMap_zero, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_I, mul_pow, ← Complex.ofReal_pow,
        ← Complex.exp_nat_mul]
      have hmcast : -((m.natAbs : ℕ) : ℂ) = (m : ℂ) := by
        have h1 : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm)
        exact_mod_cast (show -((m.natAbs : ℕ) : ℤ) = m by omega)
      congr 1
      calc Complex.exp ((m.natAbs : ℂ) * ((θ : ℂ) * -Complex.I))
          = Complex.exp (Complex.I * (-((m.natAbs : ℕ) : ℂ)) * (θ : ℂ)) := by ring_nf
        _ = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by rw [hmcast]
  rw [basis_def]
  dsimp only
  rw [hnormSq, hrad, haz]
  simp only [Complex.ofReal_mul]
  ring

/-- Complex conjugation symmetry $\overline{Z_n^m(z)} = Z_n^{-m}(z)$. -/
theorem basis_conj (n : ℕ) (m : ℤ) (z : ℂ) :
    starRingEnd ℂ (basis n m z) = basis n (-m) z := by
  rw [basis_def, basis_def]
  dsimp only
  rw [map_mul, Complex.conj_ofReal, radialSqPart_neg, Int.natAbs_neg]
  congr 1
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have h1 : ¬ 0 ≤ m := not_le.mpr hm
    simp [h1, hm.le]
  · simp
  · have h1 : 0 ≤ m := le_of_lt hm
    simp [h1, not_le.mpr hm]

/-- Spatial parity $Z_n^m(-z) = (-1)^n Z_n^m(z)$. -/
theorem basis_neg (n : ℕ) (m : ℤ) (z : ℂ) :
    basis n m (-z) = (-1 : ℂ) ^ n * basis n m z := by
  by_cases hv : Admissible n m
  · rw [basis_def]
    dsimp only
    rw [Complex.normSq_neg]
    have hpar : (-1 : ℂ) ^ m.natAbs = (-1 : ℂ) ^ n := by
      have h1 := hv.1
      obtain ⟨k, hk⟩ := hv.2
      have hnk : n = m.natAbs + 2 * k := by omega
      rw [hnk, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have haz : (if 0 ≤ m then (-z) ^ m.natAbs else (starRingEnd ℂ (-z)) ^ m.natAbs) =
        (-1 : ℂ) ^ m.natAbs *
          (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) := by
      split_ifs
      · rw [neg_eq_neg_one_mul, mul_pow]
      · rw [map_neg, neg_eq_neg_one_mul, mul_pow]
    rw [haz, hpar]
    ring
  · rw [basis_of_not_admissible hv, basis_of_not_admissible hv, mul_zero]

/-- Rotational equivariance $Z_n^m(e^{i\alpha} z) = e^{i m \alpha} Z_n^m(z)$. -/
theorem basis_rot (n : ℕ) (m : ℤ) (α : ℝ) (z : ℂ) :
    basis n m (Complex.exp (Complex.I * α) * z) =
      Complex.exp (Complex.I * m * α) * basis n m z := by
  have hnormSq : Complex.normSq (Complex.exp (Complex.I * α) * z) = Complex.normSq z := by
    rw [map_mul, Complex.normSq_eq_norm_sq, mul_comm (Complex.I : ℂ),
      Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  rw [basis_def]
  dsimp only
  rw [hnormSq]
  have haz : (if 0 ≤ m then (Complex.exp (Complex.I * α) * z) ^ m.natAbs
        else (starRingEnd ℂ (Complex.exp (Complex.I * α) * z)) ^ m.natAbs) =
      Complex.exp (Complex.I * m * α) *
        (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte, mul_pow, ← Complex.exp_nat_mul]
      have hmcast : ((m.natAbs : ℕ) : ℂ) = (m : ℂ) :=
        congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_of_nonneg hm)
      rw [hmcast]
      ring_nf
    · simp only [hm, ↓reduceIte, map_mul, ← Complex.exp_conj, Complex.conj_I,
        Complex.conj_ofReal, mul_pow, ← Complex.exp_nat_mul]
      have hmcast : -((m.natAbs : ℕ) : ℂ) = (m : ℂ) := by
        have h1 : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm)
        exact_mod_cast (show -((m.natAbs : ℕ) : ℤ) = m by omega)
      congr 1
      calc Complex.exp ((m.natAbs : ℂ) * (-Complex.I * (α : ℂ)))
          = Complex.exp (Complex.I * (-((m.natAbs : ℕ) : ℂ)) * (α : ℂ)) := by ring_nf
        _ = Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) := by rw [hmcast]
  rw [haz]
  ring

/-! ### Section 2: Continuous Zernike Moments -/

/-- The $(n, m)$-th Zernike moment of $f \colon \mathbb{C} \to \mathbb{C}$ over the closed unit
disk: $c_n^m(f) = \int_{|z| \le 1} f(z)\,\overline{Z_n^m(z)}\,\mathrm{d}A(z)$. -/
@[expose] def moment (n : ℕ) (m : ℤ) (f : ℂ → ℂ) : ℂ :=
  ∫ z in Metric.closedBall (0 : ℂ) 1, f z * starRingEnd ℂ (basis n m z)

/-- Definitional expansion of `Zernike.moment`. -/
theorem moment_def (n : ℕ) (m : ℤ) (f : ℂ → ℂ) :
    moment n m f =
      ∫ z in Metric.closedBall (0 : ℂ) 1, f z * starRingEnd ℂ (basis n m z) :=
  rfl

private lemma closedBall_zero_eq_annulus (R : ℝ) :
    Metric.closedBall (0 : ℂ) R = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} := by
  ext z
  simp [dist_eq_norm]

/-- Polar integral representation of `Zernike.moment n m f` for functions continuous on the
closed unit disk. -/
theorem moment_eq_circleMap {n : ℕ} {m : ℤ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)) :
    moment n m f =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        ∫ r in (0 : ℝ)..1,
          (r * (radialPoly ℝ n m).eval r : ℝ) •
            ∫ θ in -Real.pi..Real.pi,
              f (circleMap 0 r θ) * Complex.exp (-Complex.I * m * θ) := by
  have hcont0 : ContinuousOn (fun z : ℂ ↦ f z * starRingEnd ℂ (basis n m z))
      (Metric.closedBall (0 : ℂ) 1) :=
    ContinuousOn.mul hf
      (Complex.conjCLE.continuous.comp (continuous_basis n m)).continuousOn
  rw [moment_def, closedBall_zero_eq_annulus]
  have hcont : ContinuousOn (fun z : ℂ ↦ f z * starRingEnd ℂ (basis n m z))
      {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} := by
    rwa [← closedBall_zero_eq_annulus]
  rw [TauCeti.integral_annulus_eq_integral_circleMap (le_rfl (a := (0 : ℝ))) zero_le_one hcont]
  have hcongr : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      r • (∫ θ in -Real.pi..Real.pi,
        f (circleMap 0 r θ) * starRingEnd ℂ (basis n m (circleMap 0 r θ))) =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        ((r * (radialPoly ℝ n m).eval r : ℝ) •
          ∫ θ in -Real.pi..Real.pi,
            f (circleMap 0 r θ) * Complex.exp (-Complex.I * m * θ)) := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hθ : (fun θ : ℝ ↦ f (circleMap 0 r θ) * starRingEnd ℂ (basis n m (circleMap 0 r θ))) =
        fun θ : ℝ ↦
          (((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
              (((radialPoly ℝ n m).eval r : ℝ) : ℂ)) *
            (f (circleMap 0 r θ) * Complex.exp (-Complex.I * m * θ)) := by
      ext θ
      rw [basis_circleMap hr.1 θ, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
        ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
      ring_nf
    rw [hθ, intervalIntegral.integral_const_mul, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

private def rotEquiv (α : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := Complex.exp (Complex.I * α) * z
  invFun z := Complex.exp (-Complex.I * α) * z
  left_inv z := by
    simp only [← mul_assoc, ← Complex.exp_add]
    ring_nf
    simp
  right_inv z := by
    simp only [← mul_assoc, ← Complex.exp_add]
    ring_nf
    simp
  map_add' z w := mul_add _ _ _
  map_smul' r z := by
    simp only [Complex.real_smul, RingHom.id_apply]
    ring
  norm_map' z := by
    dsimp
    rw [norm_mul, mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Rotational equivariance of Zernike moments:
$c_n^m(z \mapsto f(e^{-i\alpha} z)) = e^{-i m \alpha} c_n^m(f)$. -/
theorem moment_rot (n : ℕ) (m : ℤ) (α : ℝ) (f : ℂ → ℂ) :
    moment n m (fun z ↦ f (Complex.exp (-Complex.I * α) * z)) =
      Complex.exp (-Complex.I * m * α) * moment n m f := by
  let e := rotEquiv (-α)
  have hemp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpre : e ⁻¹' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, e, rotEquiv,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_mul, mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  let g : ℂ → ℂ := fun w ↦
    Complex.exp (-Complex.I * m * α) * (f w * starRingEnd ℂ (basis n m w))
  have hset := hemp.setIntegral_preimage_emb hemb g (Metric.closedBall (0 : ℂ) 1)
  rw [hpre] at hset
  rw [moment_def, moment_def, ← integral_const_mul]
  refine Eq.trans ?_ hset
  refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
  have hez : e z = Complex.exp (-Complex.I * α) * z := by
    simp [e, rotEquiv]
  have hz : z = Complex.exp (Complex.I * α) * (e z) := by
    rw [hez]
    simp only [← mul_assoc, ← Complex.exp_add]
    ring_nf
    simp
  have hbas : starRingEnd ℂ (basis n m z) =
      Complex.exp (-Complex.I * m * α) * starRingEnd ℂ (basis n m (e z)) := by
    conv_lhs => rw [hz]
    rw [basis_rot, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  rw [hbas]
  dsimp [g]
  rw [hez]
  ring

/-- Conjugate symmetry of Zernike moments for real-valued functions: if $(f(z)).\mathrm{im} = 0$
for all $z$, then $c_n^{-m}(f) = \overline{c_n^m(f)}$. -/
theorem moment_conj_of_realValued (n : ℕ) (m : ℤ) {f : ℂ → ℂ} (hf : ∀ z, (f z).im = 0) :
    moment n (-m) f = starRingEnd ℂ (moment n m f) := by
  rw [moment_def, moment_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
  have hfconj : starRingEnd ℂ (f z) = f z := Complex.conj_eq_iff_im.mpr (hf z)
  rw [map_mul, hfconj, ← basis_conj, Complex.conj_conj]

/-! ### Section 3: Unit-Disk $L^2$ Orthonormality -/

private lemma integral_exp_I_int_mul_negPi_pi (k : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [two_mul]
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hfun : (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
        fun θ : ℝ ↦ Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) := by
      ext θ
      push_cast
      ring_nf
    rw [hfun,
      intervalIntegral.integral_comp_mul_left (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) hkR]
    have hneg : (k : ℝ) * (-Real.pi) = -((k : ℝ) * Real.pi) := by ring
    rw [hneg, integral_exp_mul_I_eq_sin]
    have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := by
      simpa [mul_comm] using Real.sin_int_mul_pi k
    simp [hsin]

private lemma integral_r_mul_radialPoly_mul_eq {n p : ℕ} {m : ℤ}
    (hn : Admissible n m) (hp : Admissible p m) :
    (∫ r in (0 : ℝ)..1,
        r * (radialPoly ℝ n m).eval r *
          (radialPoly ℝ p m).eval r) =
      if n = p then 1 / (2 * ((n : ℝ) + 1)) else 0 := by
  set q : ℕ := m.natAbs
  set j₁ : ℕ := (n - q) / 2
  set j₂ : ℕ := (p - q) / 2
  have hnq : n = q + 2 * j₁ := by
    have h1 := hn.1
    obtain ⟨t, ht⟩ := hn.2
    dsimp [q, j₁] at *
    omega
  have hpq : p = q + 2 * j₂ := by
    have h1 := hp.1
    obtain ⟨t, ht⟩ := hp.2
    dsimp [q, j₂] at *
    omega
  have hJ1 : ∀ r : ℝ, (radialPoly ℝ n m).eval r =
      (-1 : ℝ) ^ j₁ * r ^ q *
        (Polynomial.jacobiPoly ℝ (q : ℝ) 0 j₁).eval (1 - 2 * r ^ 2) := by
    intro r
    rw [radialPoly_eq_jacobiPoly ℝ hn.1 hn.2]
    simp [q, j₁]
  have hJ2 : ∀ r : ℝ, (radialPoly ℝ p m).eval r =
      (-1 : ℝ) ^ j₂ * r ^ q *
        (Polynomial.jacobiPoly ℝ (q : ℝ) 0 j₂).eval (1 - 2 * r ^ 2) := by
    intro r
    rw [radialPoly_eq_jacobiPoly ℝ hp.1 hp.2]
    simp [q, j₂]
  let g : ℝ → ℝ := fun x : ℝ ↦
    (1 - x) ^ (q : ℝ) * (1 + x) ^ (0 : ℝ) *
      (Polynomial.jacobiPoly ℝ (q : ℝ) 0 j₁).eval x *
      (Polynomial.jacobiPoly ℝ (q : ℝ) 0 j₂).eval x
  have hsub : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      r * (radialPoly ℝ n m).eval r *
        (radialPoly ℝ p m).eval r =
      -((-1 : ℝ) ^ (j₁ + j₂) * (1 / 2 ^ (q + 2))) *
        ((g ∘ fun r : ℝ ↦ 1 - 2 * r ^ 2) r * (-4 * r)) := by
    intro r _
    rw [hJ1 r, hJ2 r]
    simp only [g, Function.comp_apply, Real.rpow_natCast, Real.rpow_zero, mul_one]
    have h1x : 1 - (1 - 2 * r ^ 2) = 2 * r ^ 2 := by ring
    rw [h1x, mul_pow, ← pow_mul]
    have hpowr : r * r ^ q * r ^ q = r ^ (2 * q) * r := by ring
    have hpow2 : (2 : ℝ) ^ (q + 2) ≠ 0 := by positivity
    rw [pow_add (-1 : ℝ) j₁ j₂]
    calc r * ((-1 : ℝ) ^ j₁ * r ^ q *
            (Polynomial.jacobiPoly ℝ (q : ℝ) 0 j₁).eval (1 - 2 * r ^ 2)) *
          ((-1 : ℝ) ^ j₂ * r ^ q *
            (Polynomial.jacobiPoly ℝ (q : ℝ) 0 j₂).eval (1 - 2 * r ^ 2))
        = (-1 : ℝ) ^ j₁ * (-1 : ℝ) ^ j₂ * (r * r ^ q * r ^ q) *
            (Polynomial.jacobiPoly ℝ (q : ℝ) 0 j₁).eval (1 - 2 * r ^ 2) *
            (Polynomial.jacobiPoly ℝ (q : ℝ) 0 j₂).eval (1 - 2 * r ^ 2) := by ring
      _ = -((-1 : ℝ) ^ j₁ * (-1 : ℝ) ^ j₂ * (1 / 2 ^ (q + 2))) *
            ((2 ^ q * r ^ (2 * q)) *
              (Polynomial.jacobiPoly ℝ (q : ℝ) 0 j₁).eval (1 - 2 * r ^ 2) *
              (Polynomial.jacobiPoly ℝ (q : ℝ) 0 j₂).eval (1 - 2 * r ^ 2) * (-4 * r)) := by
          rw [hpowr, pow_add (2 : ℝ) q 2]
          field_simp [hpow2]
          ring
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 1 - 2 * t ^ 2) (-4 * r) r := by
    intro r _
    convert ((hasDerivAt_pow 2 r).const_mul 2).const_sub 1 using 1
    ring
  have hderivCont : ContinuousOn (fun r : ℝ ↦ -4 * r) (Set.uIcc (0 : ℝ) 1) := by fun_prop
  have hgCont : Continuous g := by
    have h1 : Continuous (fun x : ℝ ↦ (1 - x) ^ (q : ℝ)) := by
      simp_rw [Real.rpow_natCast]
      fun_prop
    have h2 : Continuous (fun x : ℝ ↦ (1 + x) ^ (0 : ℝ)) := by
      simp_rw [Real.rpow_zero]
      exact continuous_const
    exact ((h1.mul h2).mul (Polynomial.continuous _)).mul (Polynomial.continuous _)
  have hint := intervalIntegral.integral_comp_mul_deriv hderiv hderivCont hgCont
  have h0 : (1 : ℝ) - 2 * 0 ^ 2 = 1 := by norm_num
  have h1 : (1 : ℝ) - 2 * 1 ^ 2 = -1 := by norm_num
  rw [h0, h1, intervalIntegral.integral_symm (-1) 1] at hint
  rw [intervalIntegral.integral_congr hsub, intervalIntegral.integral_const_mul, hint]
  have hα : (-1 : ℝ) < (q : ℝ) := by
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  have hβ : (-1 : ℝ) < (0 : ℝ) := by norm_num
  split_ifs with hnp
  · subst hnp
    have hj_eq : j₂ = j₁ := rfl
    rw [hj_eq]
    have hsq : ∫ x in (-1 : ℝ)..1, g x =
        ∫ x in (-1 : ℝ)..1, (1 - x) ^ (q : ℝ) * (1 + x) ^ (0 : ℝ) *
          ((Polynomial.jacobiPoly ℝ (q : ℝ) 0 j₁).eval x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [g, sq]
      ring
    rw [hsq]
    have hsign : (-1 : ℝ) ^ (j₁ + j₁) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsign, one_mul]
    rcases eq_or_ne j₁ 0 with hj0 | hj0
    · rw [hj0, Polynomial.integral_jacobiPoly_zero_sq hα hβ, ProbabilityTheory.beta]
      have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
      have hq2 : (q : ℝ) + 2 ≠ 0 := by positivity
      have hΓ : Real.Gamma ((q : ℝ) + 1 + 1) = ((q : ℝ) + 1) * Real.Gamma ((q : ℝ) + 1) :=
        Real.Gamma_add_one hq1
      have hΓ1 : Real.Gamma ((0 : ℝ) + 1) = 1 := by rw [zero_add, Real.Gamma_one]
      have hΓne : Real.Gamma ((q : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have h2q : (2 : ℝ) ^ (q + 2) ≠ 0 := by positivity
      have hn_cast : (n : ℝ) = (q : ℝ) := by
        have : n = q := by omega
        exact_mod_cast this
      have hqcast0 : (2 : ℝ) ^ ((q : ℝ) + 0 + 1) = (2 : ℝ) ^ (q + 1) := by
        have h1 : (q : ℝ) + 0 + 1 = ((q + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, Real.rpow_natCast]
      rw [hΓ1, mul_one, zero_add, hΓ, hn_cast, hqcast0, pow_add (2 : ℝ) q 2]
      field_simp [hq1, hq2, hΓne, h2q]
      ring
    · rw [Polynomial.integral_jacobiPoly_sq hα hβ j₁ (Or.inl hj0)]
      have hΓq : Real.Gamma ((j₁ : ℝ) + (q : ℝ) + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hΓ1 : Real.Gamma ((j₁ : ℝ) + 0 + 1) = (j₁.factorial : ℝ) := by
        rw [add_zero, Real.Gamma_nat_eq_factorial]
      have h2j : 2 * (j₁ : ℝ) + (q : ℝ) + 0 + 1 = (n : ℝ) + 1 := by
        have : 2 * j₁ + q + 1 = n + 1 := by omega
        exact_mod_cast this
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (j₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j₁.factorial_ne_zero
      have h2q : (2 : ℝ) ^ (q + 2) ≠ 0 := by positivity
      have hqcast : (2 : ℝ) ^ ((q : ℝ) + 1) = (2 : ℝ) ^ (q + 1) := by
        have h1 : (q : ℝ) + 1 = ((q + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, Real.rpow_natCast]
      rw [hΓ1, h2j, show (j₁ : ℝ) + (q : ℝ) + 0 + 1 = (j₁ : ℝ) + (q : ℝ) + 1 by ring,
        add_zero, hqcast, pow_add (2 : ℝ) q 2]
      field_simp [hΓq, hn1, hfac, h2q]
      ring
  · have hjne : j₁ ≠ j₂ := by omega
    rw [Polynomial.integral_jacobiPoly_mul_eq_zero hα hβ hjne, neg_zero, mul_zero]

/-- **Unit-disk $L^2$ orthonormality** of valid Zernike basis functions:
$$\int_{|z| \le 1} \overline{Z_n^m(z)}\, Z_p^q(z)\,\mathrm{d}A(z) =
\delta_{n, p}\,\delta_{m, q}.$$ -/
theorem integral_conj_basis_mul_basis {n p : ℕ} {m q : ℤ}
    (hn : Admissible n m) (hp : Admissible p q) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, starRingEnd ℂ (basis n m z) * basis p q z) =
      if n = p ∧ m = q then 1 else 0 := by
  rw [closedBall_zero_eq_annulus]
  have hcont : ContinuousOn (fun z : ℂ ↦ starRingEnd ℂ (basis n m z) * basis p q z)
      {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} :=
    ContinuousOn.mul
      (Complex.conjCLE.continuous.comp (continuous_basis n m)).continuousOn
      (continuous_basis p q).continuousOn
  rw [TauCeti.integral_annulus_eq_integral_circleMap (le_rfl (a := (0 : ℝ))) zero_le_one hcont]
  set c : ℂ := ((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
      Real.sqrt (((p : ℝ) + 1) / Real.pi) : ℝ) : ℂ)
  have hcongr : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      r • (∫ θ in -Real.pi..Real.pi,
        starRingEnd ℂ (basis n m (circleMap 0 r θ)) * basis p q (circleMap 0 r θ)) =
      (c * ((r * (radialPoly ℝ n m).eval r *
          (radialPoly ℝ p q).eval r : ℝ) : ℂ)) *
        ∫ θ in -Real.pi..Real.pi, Complex.exp (Complex.I * ((q - m : ℤ) : ℂ) * (θ : ℂ)) := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hθ : (fun θ : ℝ ↦
          starRingEnd ℂ (basis n m (circleMap 0 r θ)) * basis p q (circleMap 0 r θ)) =
        fun θ : ℝ ↦
          (((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
              (radialPoly ℝ n m).eval r : ℝ) : ℂ) *
            ((Real.sqrt (((p : ℝ) + 1) / Real.pi) *
              (radialPoly ℝ p q).eval r : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((q - m : ℤ) : ℂ) * (θ : ℂ)) := by
      ext θ
      rw [basis_circleMap hr.1 θ, basis_circleMap hr.1 θ, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
      have hexp : Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * ((q - m : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
              (radialPoly ℝ n m).eval r : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) *
          (((Real.sqrt (((p : ℝ) + 1) / Real.pi) *
              (radialPoly ℝ p q).eval r : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ)))
          = (((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
                (radialPoly ℝ n m).eval r : ℝ) : ℂ) *
              ((Real.sqrt (((p : ℝ) + 1) / Real.pi) *
                (radialPoly ℝ p q).eval r : ℝ) : ℂ)) *
              (Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) *
                Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ))) := by ring
        _ = _ := by rw [hexp]
    rw [hθ, intervalIntegral.integral_const_mul, Complex.real_smul]
    simp only [c, Complex.ofReal_mul]
    ring
  rw [intervalIntegral.integral_congr hcongr, integral_exp_I_int_mul_negPi_pi (q - m)]
  by_cases hmq : m = q
  · subst hmq
    rw [sub_self]
    simp only [↓reduceIte, and_true]
    have hconst_mul : ∀ r : ℝ,
        c * (((r * (radialPoly ℝ n m).eval r *
            (radialPoly ℝ p m).eval r : ℝ) : ℂ)) * (2 * Real.pi : ℂ) =
          (c * (2 * Real.pi : ℂ)) *
            (RCLike.ofRealCLM (K := ℂ) (r * (radialPoly ℝ n m).eval r *
              (radialPoly ℝ p m).eval r)) := by
      intro r
      change c * (((r * (radialPoly ℝ n m).eval r *
          (radialPoly ℝ p m).eval r : ℝ) : ℂ)) * (2 * Real.pi : ℂ) =
        (c * (2 * Real.pi : ℂ)) *
          (((r * (radialPoly ℝ n m).eval r *
            (radialPoly ℝ p m).eval r : ℝ) : ℂ))
      ring
    have hint_r : IntervalIntegrable (fun r : ℝ ↦
        r * (radialPoly ℝ n m).eval r *
          (radialPoly ℝ p m).eval r) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    simp_rw [hconst_mul]
    rw [intervalIntegral.integral_const_mul,
      (RCLike.ofRealCLM (K := ℂ)).intervalIntegral_comp_comm hint_r]
    change (c * (2 * Real.pi : ℂ)) *
        ((∫ r in (0 : ℝ)..1,
          r * (radialPoly ℝ n m).eval r *
            (radialPoly ℝ p m).eval r : ℝ) : ℂ) =
      if n = p then 1 else 0
    rw [integral_r_mul_radialPoly_mul_eq hn hp]
    split_ifs with hnp
    · subst hnp
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hsq : Real.sqrt (((n : ℝ) + 1) / Real.pi) * Real.sqrt (((n : ℝ) + 1) / Real.pi) =
          ((n : ℝ) + 1) / Real.pi :=
        Real.mul_self_sqrt (by positivity)
      change ((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
          Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) * (2 * Real.pi : ℂ) *
        ((1 / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) = 1
      rw [hsq]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
      field_simp [hpi, hn1]
    · simp
  · have hsub : q - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmq)
    simp [hsub, hmq]

/-- Unconditional unit-disk $L^2$ inner-product formula for `Zernike.basis` for arbitrary indices
`n, p : ℕ` and `m, q : ℤ` (vanishing automatically if either index pair is inadmissible). -/
theorem integral_conj_basis_mul_basis_general (n p : ℕ) (m q : ℤ) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, starRingEnd ℂ (basis n m z) * basis p q z) =
      if Admissible n m ∧ n = p ∧ m = q then 1 else 0 := by
  by_cases hn : Admissible n m
  · by_cases hp : Admissible p q
    · rw [integral_conj_basis_mul_basis hn hp]
      split_ifs with h1 h2 <;> simp_all
    · have hzero : ∀ z : ℂ, starRingEnd ℂ (basis n m z) * basis p q z = 0 := fun z ↦ by
        rw [basis_of_not_admissible hp, mul_zero]
      simp_rw [hzero]
      rw [integral_zero, ite_eq_right_iff.mpr]
      rintro ⟨_, rfl, rfl⟩
      exact False.elim (hp hn)
  · have hzero : ∀ z : ℂ, starRingEnd ℂ (basis n m z) * basis p q z = 0 := fun z ↦ by
      rw [basis_of_not_admissible hn, map_zero, zero_mul]
    simp_rw [hzero]
    rw [integral_zero, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h.1))]

/-! ### Section 4: Uniform Polynomial Density and $L^2$ Hilbert Basis -/

/-- Restriction of `Zernike.basis n m` to the compact closed unit disk
`Metric.closedBall (0 : ℂ) 1` as a continuous map. -/
@[expose] def basisContinuousMap (n : ℕ) (m : ℤ) : C(Metric.closedBall (0 : ℂ) 1, ℂ) where
  toFun z := basis n m z
  continuous_toFun := (continuous_basis n m).comp continuous_subtype_val

/-- Pointwise evaluation of `Zernike.basisContinuousMap`. -/
@[simp, grind =]
theorem basisContinuousMap_apply (n : ℕ) (m : ℤ) (z : Metric.closedBall (0 : ℂ) 1) :
    basisContinuousMap n m z = basis n m z :=
  rfl

/-- Square-integrability of `Zernike.basis n m` on the compact closed unit disk. -/
theorem memLp_basis (n : ℕ) (m : ℤ) :
    MemLp (basis n m) 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
  (continuous_basis n m).continuousOn.memLp_restrict_of_subset_isCompact
    (isCompact_closedBall 0 1) measurableSet_closedBall Subset.rfl 2

/-- The $L^2(\overline{\mathbb{D}})$ element represented by `Zernike.basis idx.1.1 idx.1.2`. -/
@[expose] def basisLp (idx : Index) : Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
  (memLp_basis idx.1.1 idx.1.2).toLp (basis idx.1.1 idx.1.2)

/-- Almost-everywhere representative of `Zernike.basisLp idx`. -/
theorem coeFn_basisLp (idx : Index) :
    ⇑(basisLp idx) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) 1)]
      basis idx.1.1 idx.1.2 :=
  (memLp_basis idx.1.1 idx.1.2).coeFn_toLp

/-- Inner product of two Zernike $L^2(\overline{\mathbb{D}})$ basis vectors. -/
theorem inner_basisLp_basisLp (i j : Index) :
    ⟪basisLp i, basisLp j⟫_ℂ = if i = j then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (fun z : ℂ ↦ ⟪basisLp i z, basisLp j z⟫_ℂ) =ᵐ[
        volume.restrict (Metric.closedBall (0 : ℂ) 1)]
      fun z : ℂ ↦ starRingEnd ℂ (basis i.1.1 i.1.2 z) * basis j.1.1 j.1.2 z := by
    filter_upwards [coeFn_basisLp i, coeFn_basisLp j] with z hzi hzj
    rw [hzi, hzj, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hcongr, integral_conj_basis_mul_basis i.2 j.2]
  by_cases hij : i = j
  · subst hij
    simp
  · have hpair : ¬ (i.1.1 = j.1.1 ∧ i.1.2 = j.1.2) := by
      rintro ⟨h1, h2⟩
      exact hij (Subtype.ext (Prod.ext h1 h2))
    simp [hij, hpair]

/-- Orthonormality of `Zernike.basisLp` in $L^2(\overline{\mathbb{D}})$. -/
theorem orthonormal_basisLp :
    Orthonormal ℂ basisLp := by
  rw [orthonormal_iff_ite]
  intro i j
  exact inner_basisLp_basisLp i j

private def diskCoord : C(Metric.closedBall (0 : ℂ) 1, ℂ) where
  toFun z := (z : ℂ)
  continuous_toFun := continuous_subtype_val

private def monomialContinuousMap (a b : ℕ) : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
  diskCoord ^ a * (star diskCoord) ^ b

private lemma monomialContinuousMap_apply (a b : ℕ) (z : Metric.closedBall (0 : ℂ) 1) :
    monomialContinuousMap a b z = (z : ℂ) ^ a * (starRingEnd ℂ (z : ℂ)) ^ b := by
  simp [monomialContinuousMap, diskCoord]

private def monomialSubmodule : Submodule ℂ C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
  Submodule.span ℂ (Set.range fun p : ℕ × ℕ ↦ monomialContinuousMap p.1 p.2)

private lemma monomialContinuousMap_mem_monomialSubmodule (a b : ℕ) :
    monomialContinuousMap a b ∈ monomialSubmodule :=
  Submodule.subset_span ⟨(a, b), rfl⟩

private lemma monomialContinuousMap_mul (a₁ b₁ a₂ b₂ : ℕ) :
    monomialContinuousMap a₁ b₁ * monomialContinuousMap a₂ b₂ =
      monomialContinuousMap (a₁ + a₂) (b₁ + b₂) := by
  ext z
  simp only [ContinuousMap.mul_apply, monomialContinuousMap_apply, pow_add]
  ring

private lemma star_monomialContinuousMap (a b : ℕ) :
    star (monomialContinuousMap a b) = monomialContinuousMap b a := by
  ext z
  simp only [ContinuousMap.star_apply, monomialContinuousMap_apply, Complex.star_def,
    map_mul, map_pow, Complex.conj_conj, mul_comm]

private def monomialStarSubalgebra : StarSubalgebra ℂ C(Metric.closedBall (0 : ℂ) 1, ℂ) where
  carrier := monomialSubmodule
  zero_mem' := monomialSubmodule.zero_mem
  add_mem' ha hb := monomialSubmodule.add_mem ha hb
  one_mem' := by
    simpa [monomialContinuousMap] using monomialContinuousMap_mem_monomialSubmodule 0 0
  mul_mem' {f g} hf hg := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨a₁, b₁⟩, rfl⟩
      induction hg using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨⟨a₂, b₂⟩, rfl⟩
        rw [monomialContinuousMap_mul]
        exact monomialContinuousMap_mem_monomialSubmodule _ _
      | zero => simp
      | add y₁ y₂ _ _ ihy₁ ihy₂ =>
        rw [mul_add]
        exact monomialSubmodule.add_mem ihy₁ ihy₂
      | smul c y _ ihy =>
        rw [mul_smul_comm]
        exact monomialSubmodule.smul_mem c ihy
    | zero => simp
    | add x₁ x₂ _ _ ihx₁ ihx₂ =>
      rw [add_mul]
      exact monomialSubmodule.add_mem ihx₁ ihx₂
    | smul c x _ ihx =>
      rw [smul_mul_assoc]
      exact monomialSubmodule.smul_mem c ihx
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    refine monomialSubmodule.smul_mem c ?_
    simpa [monomialContinuousMap] using monomialContinuousMap_mem_monomialSubmodule 0 0
  star_mem' {f} hf := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨a, b⟩, rfl⟩
      rw [star_monomialContinuousMap]
      exact monomialContinuousMap_mem_monomialSubmodule _ _
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [star_add]
      exact monomialSubmodule.add_mem ihx ihy
    | smul c x _ ihx =>
      rw [star_smul]
      exact monomialSubmodule.smul_mem (star c) ihx

private lemma diskCoord_mem_monomialStarSubalgebra : diskCoord ∈ monomialStarSubalgebra := by
  change diskCoord ∈ monomialSubmodule
  simpa [monomialContinuousMap] using monomialContinuousMap_mem_monomialSubmodule 1 0

private lemma radialPowAzimuth_mem_span (k : ℕ) (m : ℤ) :
    (⟨fun z : Metric.closedBall (0 : ℂ) 1 ↦
        ((Complex.normSq (z : ℂ) ^ k : ℝ) : ℂ) *
          (if 0 ≤ m then (z : ℂ) ^ m.natAbs else (starRingEnd ℂ (z : ℂ)) ^ m.natAbs),
      by
        have hnsq : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
            ((Complex.normSq (z : ℂ) ^ k : ℝ) : ℂ)) := by fun_prop
        have haz : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
            if 0 ≤ m then (z : ℂ) ^ m.natAbs else (starRingEnd ℂ (z : ℂ)) ^ m.natAbs) := by
          by_cases hm : 0 ≤ m
          · simp only [hm, ↓reduceIte]; fun_prop
          · simp only [hm, ↓reduceIte]; fun_prop
        exact hnsq.mul haz⟩ : C(Metric.closedBall (0 : ℂ) 1, ℂ)) ∈
      Submodule.span ℂ (Set.range fun idx : Index ↦ basisContinuousMap idx.1.1 idx.1.2) := by
  set S := Submodule.span ℂ (Set.range fun idx : Index ↦ basisContinuousMap idx.1.1 idx.1.2)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let n : ℕ := m.natAbs + 2 * k
    have hn : Admissible n m := ⟨by omega, ⟨k, by omega⟩⟩
    have hndiv : (n - m.natAbs) / 2 = k := by omega
    have hcoeff0 : radialCoeff n m.natAbs 0 = n.choose k := by
      rw [radialCoeff_zero_idx hn.1 hn.2, hndiv]
    have hc_ne : ((Real.sqrt (((n : ℝ) + 1) / Real.pi) * (n.choose k : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have hpos : 0 < Real.sqrt (((n : ℝ) + 1) / Real.pi) * (n.choose k : ℝ) := by
        have hch : 0 < n.choose k := Nat.choose_pos (by omega)
        positivity
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have hbas : basisContinuousMap n m ∈ S :=
      Submodule.subset_span ⟨⟨(n, m), hn⟩, rfl⟩
    let lead : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
      ⟨fun z ↦ ((Complex.normSq (z : ℂ) ^ k : ℝ) : ℂ) *
        (if 0 ≤ m then (z : ℂ) ^ m.natAbs else (starRingEnd ℂ (z : ℂ)) ^ m.natAbs), by
        have hnsq : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
            ((Complex.normSq (z : ℂ) ^ k : ℝ) : ℂ)) := by fun_prop
        have haz : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
            if 0 ≤ m then (z : ℂ) ^ m.natAbs else (starRingEnd ℂ (z : ℂ)) ^ m.natAbs) := by
          by_cases hm : 0 ≤ m
          · simp only [hm, ↓reduceIte]; fun_prop
          · simp only [hm, ↓reduceIte]; fun_prop
        exact hnsq.mul haz⟩
    let tail : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
      ∑ j ∈ Finset.Ico 1 (k + 1),
        (((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
            ((-1 : ℝ) ^ j * (radialCoeff n m.natAbs j : ℝ)) : ℝ) : ℂ)) •
          ⟨fun z ↦ ((Complex.normSq (z : ℂ) ^ (k - j) : ℝ) : ℂ) *
            (if 0 ≤ m then (z : ℂ) ^ m.natAbs else (starRingEnd ℂ (z : ℂ)) ^ m.natAbs), by
            have hnsq : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
                ((Complex.normSq (z : ℂ) ^ (k - j) : ℝ) : ℂ)) := by fun_prop
            have haz : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
                if 0 ≤ m then (z : ℂ) ^ m.natAbs else (starRingEnd ℂ (z : ℂ)) ^ m.natAbs) := by
              by_cases hm : 0 ≤ m
              · simp only [hm, ↓reduceIte]; fun_prop
              · simp only [hm, ↓reduceIte]; fun_prop
            exact hnsq.mul haz⟩
    have htail_mem : tail ∈ S := by
      refine Submodule.sum_mem S fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      exact Submodule.smul_mem S _ (ih (k - j) (by omega))
    have hdecomp : basisContinuousMap n m =
        (((Real.sqrt (((n : ℝ) + 1) / Real.pi) * (n.choose k : ℝ) : ℝ) : ℂ)) • lead + tail := by
      ext z
      simp only [basisContinuousMap_apply, basis_def, radialSqPart_def,
        hn.1, hn.2, and_self, ↓reduceIte, hndiv, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul,
        lead, tail]
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k),
        ← Polynomial.coe_evalRingHom, map_add, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.sub_zero, pow_zero, one_mul, hcoeff0,
        zero_add, Nat.succ_eq_add_one, ContinuousMap.coe_mk, Complex.ofReal_add,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
      rw [mul_add, add_mul]
      congr 1
      · ring
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    have hsmul_mem :
        (((Real.sqrt (((n : ℝ) + 1) / Real.pi) * (n.choose k : ℝ) : ℝ) : ℂ)) • lead ∈ S := by
      have hsub := S.sub_mem hbas htail_mem
      rwa [hdecomp, add_sub_cancel_right] at hsub
    have hfin := S.smul_mem
      (((Real.sqrt (((n : ℝ) + 1) / Real.pi) * (n.choose k : ℝ) : ℝ) : ℂ))⁻¹ hsmul_mem
    rwa [inv_smul_smul₀ hc_ne] at hfin

private lemma monomialContinuousMap_mem_span (a b : ℕ) :
    monomialContinuousMap a b ∈
      Submodule.span ℂ (Set.range fun idx : Index ↦ basisContinuousMap idx.1.1 idx.1.2) := by
  by_cases hba : b ≤ a
  · have heq : monomialContinuousMap a b =
        ⟨fun z : Metric.closedBall (0 : ℂ) 1 ↦
          ((Complex.normSq (z : ℂ) ^ b : ℝ) : ℂ) *
            (if 0 ≤ ((a - b : ℕ) : ℤ) then (z : ℂ) ^ ((a - b : ℕ) : ℤ).natAbs
              else (starRingEnd ℂ (z : ℂ)) ^ ((a - b : ℕ) : ℤ).natAbs), by
          have hnsq : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
              ((Complex.normSq (z : ℂ) ^ b : ℝ) : ℂ)) := by fun_prop
          have haz : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
              if 0 ≤ ((a - b : ℕ) : ℤ) then (z : ℂ) ^ ((a - b : ℕ) : ℤ).natAbs
              else (starRingEnd ℂ (z : ℂ)) ^ ((a - b : ℕ) : ℤ).natAbs) := by
            have hm0 : (0 : ℤ) ≤ ((a - b : ℕ) : ℤ) := Nat.cast_nonneg _
            simp only [hm0, ↓reduceIte]; fun_prop
          exact hnsq.mul haz⟩ := by
      ext z
      have hm0 : (0 : ℤ) ≤ ((a - b : ℕ) : ℤ) := Nat.cast_nonneg _
      simp only [monomialContinuousMap_apply, hm0, ↓reduceIte, Int.natAbs_natCast,
        Complex.ofReal_pow, Complex.normSq_eq_conj_mul_self, mul_pow]
      calc (z : ℂ) ^ a * (starRingEnd ℂ (z : ℂ)) ^ b
          = (starRingEnd ℂ (z : ℂ)) ^ b * (z : ℂ) ^ (b + (a - b)) := by
              rw [Nat.add_sub_of_le hba]; ring
        _ = (starRingEnd ℂ (z : ℂ)) ^ b * ((z : ℂ) ^ b * (z : ℂ) ^ (a - b)) := by rw [pow_add]
        _ = (starRingEnd ℂ (z : ℂ)) ^ b * (z : ℂ) ^ b * (z : ℂ) ^ (a - b) := by ring
    rw [heq]
    exact radialPowAzimuth_mem_span b ((a - b : ℕ) : ℤ)
  · have hab : a < b := Nat.lt_of_not_ge hba
    let m : ℤ := (a : ℤ) - (b : ℤ)
    have hm : ¬ 0 ≤ m := by omega
    have hmabs : m.natAbs = b - a := by omega
    have heq : monomialContinuousMap a b =
        ⟨fun z : Metric.closedBall (0 : ℂ) 1 ↦
          ((Complex.normSq (z : ℂ) ^ a : ℝ) : ℂ) *
            (if 0 ≤ m then (z : ℂ) ^ m.natAbs
              else (starRingEnd ℂ (z : ℂ)) ^ m.natAbs), by
          have hnsq : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
              ((Complex.normSq (z : ℂ) ^ a : ℝ) : ℂ)) := by fun_prop
          have haz : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
              if 0 ≤ m then (z : ℂ) ^ m.natAbs
              else (starRingEnd ℂ (z : ℂ)) ^ m.natAbs) := by
            simp only [hm, ↓reduceIte]; fun_prop
          exact hnsq.mul haz⟩ := by
      ext z
      simp only [monomialContinuousMap_apply, hm, ↓reduceIte, hmabs, Complex.ofReal_pow,
        Complex.normSq_eq_conj_mul_self, mul_pow]
      calc (z : ℂ) ^ a * (starRingEnd ℂ (z : ℂ)) ^ b
          = (z : ℂ) ^ a * (starRingEnd ℂ (z : ℂ)) ^ (a + (b - a)) := by
              rw [Nat.add_sub_of_le hab.le]
        _ = (z : ℂ) ^ a * ((starRingEnd ℂ (z : ℂ)) ^ a * (starRingEnd ℂ (z : ℂ)) ^ (b - a)) := by
              rw [pow_add]
        _ = (starRingEnd ℂ (z : ℂ)) ^ a * (z : ℂ) ^ a * (starRingEnd ℂ (z : ℂ)) ^ (b - a) := by
              ring
    rw [heq]
    exact radialPowAzimuth_mem_span a m

/-- **Uniform Stone–Weierstrass density** of the complex linear span of valid Zernike basis
functions in $C(\overline{\mathbb{D}}, \mathbb{C})$. -/
theorem topologicalClosure_span_basisContinuousMap_eq_top :
    (Submodule.span ℂ
      (Set.range fun idx : Index ↦ basisContinuousMap idx.1.1 idx.1.2)).topologicalClosure =
      ⊤ := by
  let S := Submodule.span ℂ (Set.range fun idx : Index ↦ basisContinuousMap idx.1.1 idx.1.2)
  have hsep : monomialStarSubalgebra.SeparatesPoints := by
    intro z₁ z₂ hne
    refine ⟨diskCoord, Set.mem_image_of_mem _ diskCoord_mem_monomialStarSubalgebra, ?_⟩
    exact Subtype.coe_ne_coe.mpr hne
  have hSW : monomialStarSubalgebra.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      monomialStarSubalgebra hsep
  have hsub : monomialSubmodule ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact monomialContinuousMap_mem_span a b
  rw [eq_top_iff]
  rintro f -
  have hf : f ∈ (monomialStarSubalgebra.topologicalClosure :
      Set C(Metric.closedBall (0 : ℂ) 1, ℂ)) := by
    rw [hSW]
    trivial
  rw [StarSubalgebra.topologicalClosure_coe] at hf
  have hcl : closure (monomialSubmodule : Set C(Metric.closedBall (0 : ℂ) 1, ℂ)) ⊆
      closure (S : Set C(Metric.closedBall (0 : ℂ) 1, ℂ)) :=
    closure_mono hsub
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact hcl hf

/-- **Completeness of Zernike basis functions in $L^2(\overline{\mathbb{D}})$**: the orthogonal
complement of their complex linear span is trivial. -/
theorem orthogonal_span_basisLp_eq_bot :
    (Submodule.span ℂ (Set.range basisLp))ᗮ = ⊥ := by
  classical
  let μ : Measure ℂ := volume.restrict (Metric.closedBall (0 : ℂ) 1)
  have hμfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : ℂ) 1).measure_lt_top
  rw [Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  let toLpMap : BoundedContinuousFunction ℂ ℂ →L[ℂ] Lp ℂ 2 μ :=
    BoundedContinuousFunction.toLp 2 μ ℂ
  suffices hinner : ∀ φ : BoundedContinuousFunction ℂ ℂ, ⟪toLpMap φ, g⟫_ℂ = 0 by
    have hd : DenseRange toLpMap :=
      BoundedContinuousFunction.toLp_denseRange ℂ μ (p := 2) ℂ ENNReal.ofNat_ne_top
    have horth : ∀ v : Lp ℂ 2 μ, ⟪v, g⟫_ℂ = 0 := by
      intro v
      have hcont : Continuous fun u : Lp ℂ 2 μ ↦ ⟪u, g⟫_ℂ :=
        Continuous.inner continuous_id continuous_const
      have hvan : ∀ u ∈ Set.range toLpMap, ⟪u, g⟫_ℂ = 0 := by
        rintro _ ⟨φ, rfl⟩
        exact hinner φ
      have hclosure := hd.closure_range
      have hmem : v ∈ closure (Set.range toLpMap) := by
        rw [hclosure]
        trivial
      exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hvan hmem
    exact inner_self_eq_zero.mp (horth g)
  intro φ
  let φD : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
    φ.toContinuousMap.restrict (Metric.closedBall (0 : ℂ) 1)
  have hφD_mem : φD ∈
      (Submodule.span ℂ
        (Set.range fun idx : Index ↦ basisContinuousMap idx.1.1 idx.1.2)).topologicalClosure := by
    rw [topologicalClosure_span_basisContinuousMap_eq_top]
    trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hφD_mem
  have hnorm_zero : ‖⟪toLpMap φ, g⟫_ℂ‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let C : ℝ := (μ.real Set.univ) ^ ((1 : ℝ) / 2) * ‖g‖ + 1
    have hCpos : 0 < C := by
      dsimp [C]
      positivity
    have hlift : ∀ q ∈ Submodule.span ℂ
        (Set.range fun idx : Index ↦ basisContinuousMap idx.1.1 idx.1.2),
        ∃ P ∈ Submodule.span ℂ (Set.range basisLp),
          ∀ᵐ z ∂μ, P z = if hz : z ∈ Metric.closedBall (0 : ℂ) 1 then q ⟨z, hz⟩ else 0 := by
      intro q hqS
      induction hqS using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨idx, rfl⟩
        refine ⟨basisLp idx, Submodule.subset_span ⟨idx, rfl⟩, ?_⟩
        filter_upwards [coeFn_basisLp idx, ae_restrict_mem measurableSet_closedBall] with z hz hmem
        simp only [hz, hmem, ↓reduceDIte, basisContinuousMap_apply]
      | zero =>
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        filter_upwards [Lp.coeFn_zero ℂ 2 μ] with z hz
        simp only [hz, Pi.zero_apply, ContinuousMap.zero_apply, dite_eq_ite, ite_self]
      | add x y _ _ ihx ihy =>
        rcases ihx with ⟨P₁, hP₁, hae₁⟩
        rcases ihy with ⟨P₂, hP₂, hae₂⟩
        refine ⟨P₁ + P₂, Submodule.add_mem _ hP₁ hP₂, ?_⟩
        filter_upwards [Lp.coeFn_add P₁ P₂, hae₁, hae₂] with z hadd h1 h2
        rw [Pi.add_apply] at hadd
        rw [hadd, h1, h2]
        split_ifs <;> simp
      | smul c x _ ihx =>
        rcases ihx with ⟨P₁, hP₁, hae₁⟩
        refine ⟨c • P₁, Submodule.smul_mem _ c hP₁, ?_⟩
        filter_upwards [Lp.coeFn_smul c P₁, hae₁] with z hsmul h1
        rw [Pi.smul_apply, smul_eq_mul] at hsmul
        rw [hsmul, h1]
        split_ifs <;> simp
    obtain ⟨p, hpS, hpdist⟩ := Metric.mem_closure_iff.mp hφD_mem (ε / C) (div_pos hε hCpos)
    rcases hlift p hpS with ⟨P, hP, hae⟩
    have hPg : ⟪P, g⟫_ℂ = 0 := hg P hP
    have hbound : ∀ᵐ z ∂μ,
        ‖(toLpMap φ - P) z‖ ≤ ε / C := by
      filter_upwards [Lp.coeFn_sub (toLpMap φ) P,
        BoundedContinuousFunction.coeFn_toLp 2 μ ℂ φ, hae,
        ae_restrict_mem measurableSet_closedBall] with z hsub hφ hPeq hmem
      rw [hsub, Pi.sub_apply]
      dsimp only [toLpMap]
      rw [hφ, hPeq]
      split_ifs
      have hpt : ‖φD ⟨z, hmem⟩ - p ⟨z, hmem⟩‖ ≤ ‖φD - p‖ :=
        ContinuousMap.norm_coe_le_norm (φD - p) ⟨z, hmem⟩
      have hφeq : φD ⟨z, hmem⟩ = φ z := rfl
      rw [← hφeq]
      exact hpt.trans (by simpa [dist_eq_norm] using hpdist.le)
    have hLp_le : ‖toLpMap φ - P‖ ≤
        (μ.real Set.univ) ^ ((1 : ℝ) / 2) * (ε / C) := by
      rw [Lp.norm_def]
      have heLp : eLpNorm (toLpMap φ - P) 2 μ ≤
          μ Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal (ε / C) :=
        eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable (toLpMap φ - P)) hbound
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
          ENNReal.ofReal_ne_top) heLp
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (div_pos hε hCpos).le] at htoReal
      simpa [Measure.real] using htoReal
    calc ‖⟪toLpMap φ, g⟫_ℂ‖
        = ‖⟪toLpMap φ - P, g⟫_ℂ‖ := by
            rw [inner_sub_left, hPg, sub_zero]
      _ ≤ ‖toLpMap φ - P‖ * ‖g‖ := norm_inner_le_norm _ _
      _ ≤ ((μ.real Set.univ) ^ ((1 : ℝ) / 2) * (ε / C)) * ‖g‖ :=
            mul_le_mul_of_nonneg_right hLp_le (norm_nonneg _)
      _ = ((μ.real Set.univ) ^ ((1 : ℝ) / 2) * ‖g‖) * (ε / C) := by ring
      _ ≤ C * (ε / C) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_pos hε hCpos).le
            dsimp [C]
            linarith
      _ = ε := mul_div_cancel₀ _ hCpos.ne'
  exact norm_eq_zero.mp hnorm_zero

/-- Complete orthonormal Hilbert basis of $L^2(\overline{\mathbb{D}}, \mathrm{d}A)$ consisting
of the complex Zernike disk functions $Z_n^m$ for valid indices $(n, m)$. -/
@[expose] def hilbertBasis :
    HilbertBasis Index ℂ (Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_basisLp orthogonal_span_basisLp_eq_bot

/-- Coercion of `Zernike.hilbertBasis` to a family of $L^2(\overline{\mathbb{D}})$ vectors
coincides with `Zernike.basisLp`. -/
@[simp, grind =]
theorem coe_hilbertBasis : ⇑hilbertBasis = basisLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_basisLp orthogonal_span_basisLp_eq_bot

/-- Inner product with `Zernike.basisLp idx` equals the Zernike moment `Zernike.moment`. -/
theorem inner_basisLp_eq_moment (idx : Index)
    (f : Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1))) :
    ⟪basisLp idx, f⟫_ℂ = moment idx.1.1 idx.1.2 f := by
  rw [MeasureTheory.L2.inner_def, moment_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_basisLp idx] with z hz
  rw [hz, RCLike.inner_apply, mul_comm]

/-- Unconditional $L^2(\overline{\mathbb{D}})$ Zernike expansion: every
$f \in L^2(\overline{\mathbb{D}})$ equals $\sum_{(n, m)} c_n^m(f)\, Z_n^m$ unconditionally in
$L^2(\overline{\mathbb{D}})$. -/
theorem hasSum_repr (f : Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1))) :
    HasSum (fun idx : Index ↦ moment idx.1.1 idx.1.2 f • basisLp idx) f := by
  have h := hilbertBasis.hasSum_repr f
  have hfn : (fun idx : Index ↦ hilbertBasis.repr f idx • hilbertBasis idx) =
      fun idx : Index ↦ moment idx.1.1 idx.1.2 f • basisLp idx := by
    ext idx
    rw [hilbertBasis.repr_apply_apply, coe_hilbertBasis, inner_basisLp_eq_moment]
  rwa [hfn] at h

/-! ### Section 5: Explicit Witnesses -/

/-- Explicit piston mode $Z_0^0(z) = \sqrt{\pi^{-1}}$. -/
theorem basis_zero_zero (z : ℂ) :
    basis 0 0 z = ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) := by
  rw [basis_def]
  dsimp only
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, radialSqPart_self]
  simp

/-- Unit $L^2(\overline{\mathbb{D}})$ norm witness for the piston mode $Z_0^0$. -/
theorem normSq_basis_zero_zero_integral_eq_one :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      starRingEnd ℂ (basis 0 0 z) * basis 0 0 z) = 1 := by
  simpa using integral_conj_basis_mul_basis (n := 0) (p := 0) (m := 0) (q := 0)
    ((admissible_iff 0 0).mpr (by decide)) ((admissible_iff 0 0).mpr (by decide))

/-- Parity-forbidden vanishing witness $Z_1^0(z) = 0$. -/
theorem basis_one_zero_eq_zero (z : ℂ) :
    basis 1 0 z = 0 :=
  basis_of_not_admissible (fun h ↦ by have := (admissible_iff 1 0).mp h; simp at this) z

end Zernike
