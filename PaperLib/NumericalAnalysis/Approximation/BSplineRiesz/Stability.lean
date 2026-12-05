module

public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Polynomial

/-!
# Dual Riesz Kernels, De Boor $L^2$ Stability, and Weighted B-Spline Gram Eigenvalues

Develops $L^2$-dual Riesz kernels (`BSpline.rieszKernel`, `BSpline.dualKernel`) via the inverse
Hilbert matrix, uniform $L^1$ and $L^2$ kernel bounds (`BSpline.dualL1Const`,
`BSpline.dualL2Const`), $L^\infty \to \ell^\infty$ coefficient control, de Boor's mesh-independent
$L^2$ Riesz stability (`BSpline.rieszLowerConst`, `BSpline.l2_riesz_stability_clampedUniformKnot`),
measure-weighted Gram matrices (`BSpline.weightedGramMatrix`), bounded-density $L^2(W)$ eigenvalue
sandwiches, and concrete non-vacuity / sharpness witnesses.

## Main declarations

* `BSpline.rieszKernel`, `BSpline.dualKernel`, `BSpline.dualL1Const`, `BSpline.dualL2Const`,
  `BSpline.longestSpan`, `BSpline.rieszLowerConst`.
* `BSpline.integral_eval_mul_rieszKernel`, `BSpline.integral_eval_mul_dualKernel`,
  `BSpline.integral_basis_mul_dualKernel`, `BSpline.integral_clampedBasis_mul_dualKernel`,
  `BSpline.integral_abs_dualKernel_le`, `BSpline.integral_sq_dualKernel_le`,
  `BSpline.abs_coeff_le_of_sum_basis_le`, `BSpline.abs_coeff_le_of_sum_clampedBasis_le`.
* `BSpline.rieszLowerConst_pos`, `BSpline.rieszLowerConst_mul_sum_le_integral_sq`,
  `BSpline.l2_riesz_stability_of_bounds`, `BSpline.l2_riesz_stability_clampedUniformKnot`,
  `BSpline.l2_riesz_stability_clampedUniformKnot_inv_card`, `BSpline.l2_riesz_stability_knotVector`.
* `BSpline.weightedGramMatrix`, `BSpline.gramMatrix_clampedBasis_posSemidef`,
  `BSpline.gramMatrix_clampedBasis_posDef`, `BSpline.eigenvalues_gramMatrix_clampedUniformKnot`,
  `BSpline.weightedGramMatrix_posSemidef`, `BSpline.eigenvalues_weightedGramMatrix_nonneg`,
  `BSpline.integral_sq_clampedBasis_comp_bounds`,
  `BSpline.eigenvalues_weightedGramMatrix_clampedUniformKnot_bounds`.
* `BSpline.exists_hat_basis_gramMatrix_posDef`,
  `BSpline.exists_repeated_knot_gramMatrix_not_posDef`,
  `BSpline.exists_dirac_weightedGramMatrix_not_posDef`.
-/

@[expose] public section

open Polynomial Finset
open scoped Matrix Polynomial
open MeasureTheory hiding integral_add integral_sub integral_const_mul integral_finsetSum
  integral_zero integral_nonneg

namespace BSpline

section IntervalCore
open intervalIntegral

private lemma knot_free_of_monotone {k : ℕ → ℝ} (hk : Monotone k) (q : ℕ) :
    ∀ j, k j ≤ k q ∨ k (q + 1) ≤ k j := fun j ↦ (le_or_gt j q).imp (hk ·) (hk ·)

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  simp only [integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_mono_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Set.Ioo a b, f x ≤ g x) : ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  simp only [integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_mono_on (hf.1.mono_set Set.Ioo_subset_Ioc_self)
    (hg.1.mono_set Set.Ioo_subset_Ioc_self) measurableSet_Ioo h

private lemma sq_integral_mul_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  have hd := discrim_le_zero (a := ∫ x in a..b, f x ^ 2) (b := 2 * ∫ x in a..b, f x * g x)
    (c := ∫ x in a..b, g x ^ 2) fun t ↦ by
    have h0 : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 := integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rw [show (fun x ↦ (t * f x + g x) ^ 2) = fun x ↦ t ^ 2 * f x ^ 2 +
        (2 * t * (f x * g x) + g x ^ 2) by ext; ring,
      integral_add (hf2.const_mul _) ((hfg.const_mul _).add hg2),
      integral_add (hfg.const_mul _) hg2,
      integral_const_mul, integral_const_mul] at h0; linarith
  rw [discrim] at hd; linarith

private lemma integral_rescale_unit {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ x in a..b, f ((x - a) / (b - a)) = (b - a) * ∫ u in (0 : ℝ)..1, f u := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h := integral_comp_mul_add (f := fun y ↦ f ((y - a) / (b - a))) (a := (0 : ℝ)) (b := 1) hne a
  simp only [mul_zero, zero_add, mul_one, show b - a + a = b by ring, smul_eq_mul] at h
  rw [show (fun u : ℝ ↦ f (((b - a) * u + a - a) / (b - a))) = f by
    ext; congr 1; field_simp [hne]; ring] at h; field_simp [hne] at h ⊢; linarith

private lemma factorial_mul_descFactorial_cast {p ν : ℕ} (hν : ν ≤ p) :
    (ν.factorial : ℝ) * (p.descFactorial (p - ν) : ℝ) = (p.factorial : ℝ) := by
  have h := Nat.factorial_mul_descFactorial (show p - ν ≤ p by omega)
  rw [Nat.sub_sub_self hν] at h; exact_mod_cast h


private lemma iterate_derivative_add (m : ℕ) (f g : ℝ[X]) :
    derivative^[m] (f + g) = derivative^[m] f + derivative^[m] g := by
  induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma iterate_derivative_smul (m : ℕ) (c : ℝ) (f : ℝ[X]) :
    derivative^[m] (c • f) = c • (derivative^[m] f) := by
  induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma iterate_derivative_sum {ι : Type*} (s : Finset ι) (m : ℕ) (g : ι → ℝ[X]) :
    derivative^[m] (∑ a ∈ s, g a) = ∑ a ∈ s, derivative^[m] (g a) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, iterate_derivative_add, ih, sum_insert ha]

private lemma poly_eq_sum_fin {p : ℕ} {f : ℝ[X]} (hf : f.natDegree ≤ p) :
    f = ∑ c : Fin (p + 1), C (f.coeff c.val) * X ^ c.val := by
  have h := as_sum_range' f (p + 1) (by omega)
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ monomial r (f.coeff r)) (p + 1)] at h
  conv_lhs => rw [h]; exact sum_congr rfl fun _ _ ↦ C_mul_X_pow_eq_monomial.symm

private lemma intervalIntegrable_of_unit_bound {f : ℝ → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (IntegrableOn.of_bound measure_Icc_lt_top (hm.aestronglyMeasurable (μ := volume)).restrict 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)).intervalIntegrable

private lemma intervalIntegrable_mul_of_unit_bound {f g : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hg : Measurable g) {a b C : ℝ}
    (hgC : ∀ x ∈ Set.uIcc a b, |g x| ≤ C) : IntervalIntegrable (fun x ↦ g x * f x) volume a b :=
  (IntegrableOn.of_bound measure_Icc_lt_top ((hg.mul hf).aestronglyMeasurable
    (μ := volume)).restrict (max C 0) ((ae_restrict_mem measurableSet_uIcc).mono fun x hx ↦ by
      dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 x)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf1 x)).trans
        ((hgC x hx).trans (le_max_left _ _)))).intervalIntegrable


private lemma sq_sum_abs_bound {n : ℕ} {φ : Fin (n + 1) → ℝ → ℝ}
    (h0 : ∀ i x, 0 ≤ φ i x) (h1 : ∀ i x, φ i x ≤ 1) (η : Fin (n + 1) → ℝ) (x : ℝ) :
    (∑ i : Fin (n + 1), η i * φ i x) ^ 2 ≤ (∑ i : Fin (n + 1), |η i|) ^ 2 := by
  have habs : |∑ i : Fin (n + 1), η i * φ i x| ≤ ∑ i : Fin (n + 1), |η i| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (h0 i x)]; exact mul_le_of_le_one_right (abs_nonneg _) (h1 i x))
  rw [← sq_abs (∑ i : Fin (n + 1), η i * φ i x)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2


/-! ### 4. $L^2$-Dual Riesz Kernels on `[0, 1]`, Scaled Dual Weights, and $L^\infty$ Bound -/

/-- Reference $L^2([0, 1])$ Riesz kernel polynomial reproducing `g ↦ (derivative^[ν] g).eval (1/2)`
on polynomials of degree `≤ p` via the inverse Hilbert matrix. -/
noncomputable def rieszKernel (p ν : ℕ) : ℝ[X] :=
  let H := gramMatrix 0 1 (monomialBasis (p + 1))
  let d : Fin (p + 1) → ℝ := fun k ↦ (derivative^[ν] (X ^ k.val)).eval (1 / 2)
  ∑ j : Fin (p + 1), C ((H⁻¹ *ᵥ d) j) * X ^ j.val

theorem rieszKernel_def (p ν : ℕ) :
    rieszKernel p ν = ∑ j : Fin (p + 1), C (((gramMatrix 0 1 (monomialBasis (p + 1)))⁻¹ *ᵥ
      fun k : Fin (p + 1) ↦ (derivative^[ν] (X ^ k.val)).eval (1 / 2)) j) * X ^ j.val := rfl

/-- Exact derivative reproduction on `[0, 1]` by `BSpline.rieszKernel p ν`. -/
theorem integral_eval_mul_rieszKernel {p : ℕ} (ν : ℕ) {g : ℝ[X]} (hg : g.natDegree ≤ p) :
    ∫ u in (0 : ℝ)..1, g.eval u * (rieszKernel p ν).eval u = (derivative^[ν] g).eval (1 / 2) := by
  let H := gramMatrix 0 1 (monomialBasis (p + 1))
  let d : Fin (p + 1) → ℝ := fun k ↦ (derivative^[ν] (X ^ k.val)).eval (1 / 2)
  let w : Fin (p + 1) → ℝ := H⁻¹ *ᵥ d
  have hHw : H *ᵥ w = d := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_gramMatrix_monomialBasis _).isUnit),
      Matrix.one_mulVec]
  have hmon (k : Fin (p + 1)) : ∫ u in (0 : ℝ)..1, u ^ k.val * (rieszKernel p ν).eval u = d k := by
    rw [show (fun u : ℝ ↦ u ^ k.val * (rieszKernel p ν).eval u) = fun u ↦ ∑ j : Fin (p + 1),
          w j * (monomialBasis (p + 1) k u * monomialBasis (p + 1) j u) by
        ext; rw [rieszKernel_def, eval_finsetSum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by
          simp only [eval_mul, eval_C, eval_pow, eval_X, monomialBasis_apply]
          dsimp [w, H, d]; ring,
      integral_finsetSum fun _ _ ↦ by
        simp_rw [monomialBasis_apply]; exact Continuous.intervalIntegrable (by fun_prop) _ _]
    rw [show ∑ j : Fin (p + 1), ∫ u in (0 : ℝ)..1, w j * (monomialBasis (p + 1) k u *
          monomialBasis (p + 1) j u) = (H *ᵥ w) k by
        simp only [Matrix.mulVec, dotProduct, H, gramMatrix_apply]
        exact sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, mul_comm], hHw]
  rw [show (fun u ↦ g.eval u * (rieszKernel p ν).eval u) = fun u ↦ ∑ c : Fin (p + 1),
        g.coeff c.val * (u ^ c.val * (rieszKernel p ν).eval u) by
      ext; conv_lhs => rw [poly_eq_sum_fin hg]
      rw [eval_finsetSum, sum_mul]; exact sum_congr rfl fun _ _ ↦ by simp; ring,
    integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _,
    sum_congr rfl fun c _ ↦ by rw [integral_const_mul, hmon c]]
  conv_rhs => rw [poly_eq_sum_fin hg]; rw [iterate_derivative_sum, eval_finsetSum]
  exact sum_congr rfl fun _ _ ↦ by
    rw [← smul_eq_C_mul, iterate_derivative_smul, eval_smul, smul_eq_mul]

private lemma integral_rieszKernel_zero_ge (p : ℕ) :
    1 ≤ ∫ u in (0 : ℝ)..1, |(rieszKernel p 0).eval u| ∧
      1 ≤ ∫ u in (0 : ℝ)..1, (rieszKernel p 0).eval u ^ 2 := by
  have h1 : ∫ u in (0 : ℝ)..1, (rieszKernel p 0).eval u = 1 := by
    simpa using integral_eval_mul_rieszKernel (p := p) 0 (g := 1) (by simp)
  have hcs := sq_integral_mul_le zero_le_one (f := fun _ ↦ (1 : ℝ))
    (g := fun u ↦ (rieszKernel p 0).eval u) intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  constructor
  · have := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun u ↦ (rieszKernel p 0).eval u) zero_le_one
    rwa [h1, abs_one] at this
  · simpa [h1] using hcs

private noncomputable def dualKernelPoly (k : ℕ → ℝ) (p i : ℕ) (a b x : ℝ) : ℝ :=
  ∑ ν ∈ range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
    ((derivative^[p - ν] (marsdenPoly k p i)).eval ((a + b) / 2)) *
    ((b - a) ^ (ν + 1))⁻¹ * (rieszKernel p ν).eval ((x - a) / (b - a))

private lemma continuous_dualKernelPoly (k : ℕ → ℝ) (p i : ℕ) (a b : ℝ) :
    Continuous (dualKernelPoly k p i a b) := continuous_finsetSum _ fun _ _ ↦ by fun_prop

/-- Scaled **dual weight kernel** supported on `[a, b)`, realizing `deBoorFixDual k p i ((a+b)/2)`
against all polynomials of degree `≤ p` via $L^2([a, b])$ inner product. -/
noncomputable def dualKernel (k : ℕ → ℝ) (p i : ℕ) (a b x : ℝ) : ℝ :=
  if a ≤ x ∧ x < b then
    ∑ ν ∈ range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
      ((derivative^[p - ν] (marsdenPoly k p i)).eval ((a + b) / 2)) *
      ((b - a) ^ (ν + 1))⁻¹ * (rieszKernel p ν).eval ((x - a) / (b - a)) else 0

theorem dualKernel_def (k : ℕ → ℝ) (p i : ℕ) (a b x : ℝ) :
    dualKernel k p i a b x = if a ≤ x ∧ x < b then
      ∑ ν ∈ range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
        ((derivative^[p - ν] (marsdenPoly k p i)).eval ((a + b) / 2)) *
        ((b - a) ^ (ν + 1))⁻¹ * (rieszKernel p ν).eval ((x - a) / (b - a)) else 0 := rfl

private lemma dualKernel_eq_ite_poly (k : ℕ → ℝ) (p i : ℕ) (a b x : ℝ) :
    dualKernel k p i a b x = if a ≤ x ∧ x < b then dualKernelPoly k p i a b x else 0 := rfl

theorem dualKernel_eq_zero_of_notMem (k : ℕ → ℝ) (p i : ℕ) {a b x : ℝ}
    (hx : x ∉ Set.Ico a b) : dualKernel k p i a b x = 0 :=
  ite_eq_right (show ¬ (a ≤ x ∧ x < b) from hx)

private lemma iterate_derivative_comp_affine (f : ℝ[X]) (a h : ℝ) (ν : ℕ) :
    derivative^[ν] (f.comp (C a + C h * X)) =
      C (h ^ ν) * ((derivative^[ν] f).comp (C a + C h * X)) := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    have hd : (C a + C h * X).derivative = C h := by simp
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp, hd,
      Function.iterate_succ_apply', pow_succ, C_mul]; ring

/-- Scaled kernel reproduction: `dualKernel` represents `deBoorFixDual k p i ((a + b) / 2)`
on every polynomial `f` of degree `≤ p`. -/
theorem integral_eval_mul_dualKernel (k : ℕ → ℝ) {p i : ℕ} {a b : ℝ} (hab : a < b)
    {f : ℝ[X]} (hf : f.natDegree ≤ p) :
    ∫ x in a..b, f.eval x * dualKernel k p i a b x = deBoorFixDual k p i ((a + b) / 2) f := by
  set h := b - a; have hne : h ≠ 0 := (sub_pos.mpr hab).ne'
  let g : ℝ[X] := f.comp (C a + C h * X)
  have hg_deg : g.natDegree ≤ p := natDegree_comp_le.trans (by
    have : (C a + C h * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    nlinarith)
  rw [intervalIntegral_congr_Ioo hab.le (g := fun x ↦ ∑ ν ∈ range (p + 1),
      ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ) *
        (derivative^[p - ν] (marsdenPoly k p i)).eval ((a + b) / 2) * (h ^ (ν + 1))⁻¹) *
        (g.eval ((x - a) / h) * (rieszKernel p ν).eval ((x - a) / h))) fun x hx ↦ by
      rw [dualKernel_def, ite_eq_left ⟨hx.1.le, hx.2⟩, mul_sum]
      have hg : g.eval ((x - a) / h) = f.eval x := by
        simp only [g, eval_comp, eval_add, eval_C, eval_mul, eval_X]
        congr 1; field_simp [hne]; ring
      exact sum_congr rfl fun _ _ ↦ by rw [hg]; ring,
    integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _, deBoorFixDual_def]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [integral_const_mul, integral_rescale_unit hab (fun u ↦ g.eval u * (rieszKernel p ν).eval u),
    integral_eval_mul_rieszKernel ν hg_deg]
  have hder := congrArg (eval (1 / 2 : ℝ)) (iterate_derivative_comp_affine f a h ν)
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X,
    show a + h * (1 / 2) = (a + b) / 2 by dsimp [h]; ring] at hder
  rw [hder, pow_succ]; dsimp only [h]; field_simp [hne]

/-- **Biorthogonality on a knot span** `(k q, k (q + 1))` against `basis`. -/
theorem integral_basis_mul_dualKernel {k : ℕ → ℝ} (hk : Monotone k) {p q : ℕ} (hpq : p ≤ q)
    (hq : k q < k (q + 1)) {i : ℕ} (hi : i ∈ activeSpanIndices p q) (m : ℕ) :
    ∫ x in k q..k (q + 1), basis k p m x * dualKernel k p i (k q) (k (q + 1)) x =
      if i = m then 1 else 0 := by
  rw [intervalIntegral_congr_Ioo hq.le fun _ hx ↦ by
      rw [basis_eq_eval_basisPoly (knot_free_of_monotone hk q) p m hx],
    integral_eval_mul_dualKernel k hq (natDegree_basisPoly_le _ _ _ _ _)]
  exact deBoorFixDual_basisPoly hk hpq hq _ hi m

/-- **Global biorthogonality over `[k p, k (n + 1)]`** against `clampedBasis`. -/
theorem integral_clampedBasis_mul_dualKernel {k : ℕ → ℝ} (hk : Monotone k) {p n q : ℕ}
    (hpq : p ≤ q) (hqn : q ≤ n) (hq : k q < k (q + 1))
    {i : ℕ} (hi : i ∈ activeSpanIndices p q) (m : ℕ) :
    ∫ x in k p..k (n + 1), clampedBasis k p n m x * dualKernel k p i (k q) (k (q + 1)) x =
      if i = m then 1 else 0 := by
  have h1 : k p ≤ k q := hk hpq; have h2 : k (q + 1) ≤ k (n + 1) := hk (by omega)
  have hd_meas : Measurable (dualKernel k p i (k q) (k (q + 1))) := by
    rw [show dualKernel k p i (k q) (k (q + 1)) = fun x ↦ if x ∈ Set.Ico (k q) (k (q + 1))
      then dualKernelPoly k p i (k q) (k (q + 1)) x else 0 by
      ext x; exact dualKernel_eq_ite_poly k p i (k q) (k (q + 1)) x]
    exact (continuous_dualKernelPoly k p i (k q) (k (q + 1))).measurable.ite
      measurableSet_Ico measurable_const
  have hint (u v : ℝ) : IntervalIntegrable
      (fun x ↦ clampedBasis k p n m x * dualKernel k p i (k q) (k (q + 1)) x) volume u v := by
    obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (continuous_dualKernelPoly k p i (k q) (k (q + 1))).continuousOn (s := Set.uIcc u v)
    simpa only [mul_comm] using intervalIntegrable_mul_of_unit_bound
      (measurable_clampedBasis k p n m) (clampedBasis_nonneg hk p n m)
      (clampedBasis_le_one hk p n m) hd_meas (C := max M 0) (fun x hx ↦ by
        rw [dualKernel_eq_ite_poly]; split_ifs
        · exact (by simpa [Real.norm_eq_abs] using hM x hx : |dualKernelPoly ..| ≤ M).trans
            (le_max_left _ _)
        · rw [abs_zero]; exact le_max_right _ _)
  rw [← integral_add_adjacent_intervals ((hint (k p) (k q)).trans (hint (k q) (k (q + 1))))
      (hint (k (q + 1)) (k (n + 1))),
    ← integral_add_adjacent_intervals (hint (k p) (k q)) (hint (k q) (k (q + 1))),
    intervalIntegral_congr_Ioo h1 fun _ hx ↦ by
      rw [dualKernel_eq_zero_of_notMem k p i (fun hm ↦ not_le_of_gt hx.2 hm.1), mul_zero],
    intervalIntegral_congr_Ioo h2 fun _ hx ↦ by
      rw [dualKernel_eq_zero_of_notMem k p i (fun hm ↦ not_lt_of_ge hx.1.le hm.2), mul_zero],
    integral_zero, integral_zero, zero_add, add_zero, intervalIntegral_congr_Ioo hq.le fun _ hx ↦ by
      rw [clampedBasis_eq_basis_of_lt k p n m (hx.2.trans_le h2)]]
  exact integral_basis_mul_dualKernel hk hpq hq hi m

private lemma iterate_derivative_linear_mul (α : ℝ) (P : ℝ[X]) (d : ℕ) :
    derivative^[d + 1] ((C α - X) * P) =
      (C α - X) * (derivative^[d + 1] P) - ((d + 1 : ℕ) : ℝ) • (derivative^[d] P) := by
  induction d with
  | zero => simp; ring
  | succ d ih =>
    rw [Function.iterate_succ_apply' (n := d + 1), ih, derivative_sub, derivative_mul,
      derivative_smul]
    simp only [derivative_sub, derivative_C, derivative_X, zero_sub, Function.iterate_succ_apply']
    push_cast; simp only [smul_eq_C_mul, C_add, C_1]; ring

private lemma abs_eval_iterate_derivative_prod_le (S : Finset ℕ) (c : ℕ → ℝ) (τ R : ℝ)
    (hR : 0 ≤ R) (hc : ∀ r ∈ S, |c r - τ| ≤ R) (d : ℕ) :
    |(derivative^[d] (∏ r ∈ S, (C (c r) - X))).eval τ| ≤
      (S.card.descFactorial d : ℝ) * R ^ (S.card - d) := by
  classical induction S using Finset.induction_on generalizing d with
  | empty => cases d with | zero => simp | succ d =>
      rw [prod_empty, Function.iterate_succ_apply, derivative_one]
      simp
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]; set P : ℝ[X] := ∏ r ∈ s, (C (c r) - X)
    have hcs : ∀ r ∈ s, |c r - τ| ≤ R := fun r hr ↦ hc r (mem_insert_of_mem hr)
    cases d with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.descFactorial_zero, Nat.cast_one, one_mul,
        Nat.sub_zero, eval_mul, eval_sub, eval_C, eval_X, abs_mul, pow_succ']
      exact mul_le_mul (hc a (mem_insert_self _ _)) (by simpa using ih hcs 0) (abs_nonneg _) hR
    | succ d =>
      rw [iterate_derivative_linear_mul, eval_sub, eval_mul, eval_sub, eval_C, eval_X, eval_smul,
        smul_eq_mul]
      have h1 : |c a - τ| * |(derivative^[d + 1] P).eval τ| ≤
          (s.card.descFactorial (d + 1) : ℝ) * R ^ (s.card + 1 - (d + 1)) := by
        rcases le_or_gt (d + 1) s.card with _ | hgt
        · rw [show s.card + 1 - (d + 1) = (s.card - (d + 1)) + 1 by omega, pow_succ']
          exact (mul_le_mul (hc a (mem_insert_self _ _)) (ih hcs (d + 1)) (abs_nonneg _)
            hR).trans_eq (by ring)
        · have hz : s.card.descFactorial (d + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
          have h0 := ih hcs (d + 1); rw [hz, Nat.cast_zero, zero_mul] at h0
          rw [le_antisymm h0 (abs_nonneg _), mul_zero, hz, Nat.cast_zero, zero_mul]
      have h2 : ((d + 1 : ℕ) : ℝ) * |(derivative^[d] P).eval τ| ≤
          ((d + 1 : ℕ) : ℝ) * (s.card.descFactorial d : ℝ) * R ^ (s.card + 1 - (d + 1)) := by
        rw [show s.card + 1 - (d + 1) = s.card - d by omega, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih hcs d) (by positivity)
      have hdesc : (s.card + 1).descFactorial (d + 1) =
          s.card.descFactorial (d + 1) + (d + 1) * s.card.descFactorial d := by
        rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
        rcases le_or_gt d s.card with h | h
        · rw [← Nat.add_mul]; congr 1; omega
        · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (a := ((d + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)]
      exact (add_le_add h1 h2).trans_eq (by rw [hdesc]; push_cast; ring)

/-- Explicit $L^1$ bound constant `dualL1Const p M` for `dualKernel`. -/
noncomputable def dualL1Const (p : ℕ) (M : ℝ) : ℝ :=
  ∑ ν ∈ range (p + 1), (M ^ ν / (ν.factorial : ℝ)) * ∫ u in (0 : ℝ)..1, |(rieszKernel p ν).eval u|

theorem dualL1Const_def (p : ℕ) (M : ℝ) :
    dualL1Const p M = ∑ ν ∈ range (p + 1),
      (M ^ ν / (ν.factorial : ℝ)) * ∫ u in (0 : ℝ)..1, |(rieszKernel p ν).eval u| := rfl

theorem dualL1Const_pos (p : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 < dualL1Const p M := by
  have h0 : 1 ≤ (M ^ 0 / ((0 : ℕ).factorial : ℝ)) * ∫ u in (0 : ℝ)..1,
      |(rieszKernel p 0).eval u| := by simpa using (integral_rieszKernel_zero_ge p).1
  have h1 : 1 ≤ dualL1Const p M := h0.trans <| single_le_sum
    (f := fun ν ↦ (M ^ ν / (ν.factorial : ℝ)) * ∫ u in (0 : ℝ)..1, |(rieszKernel p ν).eval u|)
    (fun ν _ ↦ mul_nonneg (div_nonneg (pow_nonneg hM ν) (by positivity))
      (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)) (mem_range.mpr (Nat.succ_pos p))
  linarith

/-- Explicit $L^2$ bound constant `dualL2Const p M` for `dualKernel`. -/
noncomputable def dualL2Const (p : ℕ) (M : ℝ) : ℝ :=
  ((p + 1 : ℕ) : ℝ) * ∑ ν ∈ range (p + 1),
    (M ^ ν / (ν.factorial : ℝ)) ^ 2 * ∫ u in (0 : ℝ)..1, (rieszKernel p ν).eval u ^ 2

theorem dualL2Const_def (p : ℕ) (M : ℝ) :
    dualL2Const p M = ((p + 1 : ℕ) : ℝ) * ∑ ν ∈ range (p + 1),
      (M ^ ν / (ν.factorial : ℝ)) ^ 2 * ∫ u in (0 : ℝ)..1, (rieszKernel p ν).eval u ^ 2 := rfl

theorem dualL2Const_pos (p : ℕ) (M : ℝ) : 0 < dualL2Const p M := by
  have h0 : 1 ≤ (M ^ 0 / ((0 : ℕ).factorial : ℝ)) ^ 2 * ∫ u in (0 : ℝ)..1,
      (rieszKernel p 0).eval u ^ 2 := by simpa using (integral_rieszKernel_zero_ge p).2
  have h1 : 1 ≤ ∑ ν ∈ range (p + 1), (M ^ ν / (ν.factorial : ℝ)) ^ 2 *
      ∫ u in (0 : ℝ)..1, (rieszKernel p ν).eval u ^ 2 := h0.trans <|
    single_le_sum (f := fun ν ↦ (M ^ ν / (ν.factorial : ℝ)) ^ 2 *
        ∫ u in (0 : ℝ)..1, (rieszKernel p ν).eval u ^ 2)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _))
      (mem_range.mpr (Nat.succ_pos p))
  have : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
  rw [dualL2Const_def]; nlinarith

private lemma abs_dualKernelPoly_le {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ}
    {a b M : ℝ} (hab : a < b) (ha : k i ≤ a) (hb : b ≤ k (i + p + 1))
    (hM : k (i + p + 1) - k i ≤ M * (b - a)) (x : ℝ) :
    |dualKernelPoly k p i a b x| ≤ (b - a)⁻¹ * ∑ ν ∈ range (p + 1),
      (M ^ ν / (ν.factorial : ℝ)) * |(rieszKernel p ν).eval ((x - a) / (b - a))| := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hR : 0 ≤ k (i + p + 1) - k i := sub_nonneg.mpr (hk (by omega))
  rw [dualKernelPoly, mul_sum]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν hν ↦ ?_)
  have hνle : ν ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hν)
  have hbd := abs_eval_iterate_derivative_prod_le (Icc 1 p) (fun r ↦ k (i + r)) ((a + b) / 2)
    (k (i + p + 1) - k i) hR (fun r hr ↦ by
      rw [mem_Icc] at hr; rw [abs_le]; constructor <;>
        linarith [hk (by omega : i ≤ i + r), hk (by omega : i + r ≤ i + p + 1)])
    (p - ν)
  rw [show (Icc 1 p).card = p by rw [Nat.card_Icc]; omega, Nat.sub_sub_self hνle] at hbd
  have hdesc_div : (p.descFactorial (p - ν) : ℝ) / (p.factorial : ℝ) = 1 / (ν.factorial : ℝ) := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)]
    linarith [factorial_mul_descFactorial_cast hνle]
  simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_inv,
    abs_of_nonneg (show 0 ≤ (p.factorial : ℝ) by positivity), abs_of_nonneg (pow_nonneg hpos.le _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hM ν) (by positivity)))
    (by positivity)) (by positivity)) (abs_nonneg _)).trans_eq ?_
  rw [show 1 / (p.factorial : ℝ) * ((p.descFactorial (p - ν) : ℝ) * (M * (b - a)) ^ ν) =
    ((p.descFactorial (p - ν) : ℝ) / (p.factorial : ℝ)) * (M * (b - a)) ^ ν by ring,
    hdesc_div, mul_pow, pow_succ]; field_simp [hpos.ne']

/-- **$L^1$ norm bound for `BSpline.dualKernel`**. -/
theorem integral_abs_dualKernel_le {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ}
    {a b M : ℝ} (hab : a < b) (ha : k i ≤ a) (hb : b ≤ k (i + p + 1))
    (hM : k (i + p + 1) - k i ≤ M * (b - a)) :
    ∫ x in a..b, |dualKernel k p i a b x| ≤ dualL1Const p M := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [intervalIntegral_congr_Ioo hab.le (g := fun x ↦ |dualKernelPoly k p i a b x|) fun _ hx ↦ by
    rw [dualKernel_eq_ite_poly, ite_eq_left ⟨hx.1.le, hx.2⟩]]
  refine (intervalIntegral_mono_Ioo hab.le
    ((continuous_dualKernelPoly k p i a b).abs.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    fun x _ ↦ abs_dualKernelPoly_le hk hab ha hb hM x).trans_eq ?_
  rw [dualL1Const_def, integral_const_mul,
    integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _, mul_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [integral_const_mul, integral_rescale_unit hab (fun u ↦ |(rieszKernel p ν).eval u|)]
  field_simp [hne]

/-- **$L^2$ norm bound for `BSpline.dualKernel`**. -/
theorem integral_sq_dualKernel_le {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ}
    {a b M : ℝ} (hab : a < b) (ha : k i ≤ a) (hb : b ≤ k (i + p + 1))
    (hM : k (i + p + 1) - k i ≤ M * (b - a)) :
    ∫ x in a..b, dualKernel k p i a b x ^ 2 ≤ dualL2Const p M / (b - a) := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [intervalIntegral_congr_Ioo hab.le (g := fun x ↦ dualKernelPoly k p i a b x ^ 2) fun _ hx ↦ by
    rw [dualKernel_eq_ite_poly, ite_eq_left ⟨hx.1.le, hx.2⟩]]
  refine (intervalIntegral_mono_Ioo hab.le
    (((continuous_dualKernelPoly k p i a b).pow 2).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (g := fun x ↦ (b - a)⁻¹ ^ 2 *
      ((p + 1 : ℕ) : ℝ) * ∑ ν ∈ range (p + 1),
        (M ^ ν / (ν.factorial : ℝ)) ^ 2 * (rieszKernel p ν).eval ((x - a) / (b - a)) ^ 2)
    fun x _ ↦ by
      have hsq : dualKernelPoly k p i a b x ^ 2 ≤ (b - a)⁻¹ ^ 2 * (∑ ν ∈ range (p + 1),
          (M ^ ν / (ν.factorial : ℝ)) * |(rieszKernel p ν).eval ((x - a) / (b - a))|) ^ 2 := by
        rw [← sq_abs (dualKernelPoly k p i a b x), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_dualKernelPoly_le hk hab ha hb hM x) 2
      have hcs := sq_sum_le_card_mul_sum_sq (s := range (p + 1))
        (f := fun ν ↦ (M ^ ν / (ν.factorial : ℝ)) * |(rieszKernel p ν).eval ((x - a) / (b - a))|)
      rw [card_range] at hcs
      exact hsq.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by
        rw [← mul_assoc]; congr 1; exact sum_congr rfl fun _ _ ↦ by rw [mul_pow, sq_abs]))).trans_eq
    ?_
  rw [dualL2Const_def, integral_const_mul,
    integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _,
    sum_congr rfl fun ν _ ↦ by rw [integral_const_mul,
      integral_rescale_unit hab (fun u ↦ (rieszKernel p ν).eval u ^ 2)],
    show ∑ ν ∈ range (p + 1), (M ^ ν / (ν.factorial : ℝ)) ^ 2 *
        ((b - a) * ∫ u in (0 : ℝ)..1, (rieszKernel p ν).eval u ^ 2) = (b - a) *
        ∑ ν ∈ range (p + 1), (M ^ ν / (ν.factorial : ℝ)) ^ 2 *
          ∫ u in (0 : ℝ)..1, (rieszKernel p ν).eval u ^ 2 by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
  field_simp [hne]

/-- Longest knot span index `q ∈ Finset.Icc i (i + p)` maximizing `k (q + 1) - k q`. -/
noncomputable def longestSpan (k : ℕ → ℝ) (p i : ℕ) : ℕ :=
  (exists_max_image (Icc i (i + p)) (fun q ↦ k (q + 1) - k q)
    ⟨i, mem_Icc.mpr ⟨le_rfl, Nat.le_add_right i p⟩⟩).choose

theorem longestSpan_mem_Icc (k : ℕ → ℝ) (p i : ℕ) : longestSpan k p i ∈ Icc i (i + p) :=
  (exists_max_image (Icc i (i + p)) (fun q ↦ k (q + 1) - k q)
    ⟨i, mem_Icc.mpr ⟨le_rfl, Nat.le_add_right i p⟩⟩).choose_spec.1

theorem knot_step_le_longestSpan (k : ℕ → ℝ) (p i q : ℕ) (hq : q ∈ Icc i (i + p)) :
    k (q + 1) - k q ≤ k (longestSpan k p i + 1) - k (longestSpan k p i) :=
  (exists_max_image (Icc i (i + p)) (fun q ↦ k (q + 1) - k q)
    ⟨i, mem_Icc.mpr ⟨le_rfl, Nat.le_add_right i p⟩⟩).choose_spec.2 q hq

theorem mem_activeSpanIndices_longestSpan (k : ℕ → ℝ) (p i : ℕ) :
    i ∈ activeSpanIndices p (longestSpan k p i) := by
  have hm := mem_Icc.mp (longestSpan_mem_Icc k p i); rw [mem_activeSpanIndices]; omega

/-- Support-length bound: `k (i + p + 1) - k i ≤ (p + 1) * (k (q + 1) - k q)` for `longestSpan`. -/
theorem knot_span_le_mul_longestSpan (k : ℕ → ℝ) (p i : ℕ) :
    k (i + p + 1) - k i ≤
      ((p + 1 : ℕ) : ℝ) * (k (longestSpan k p i + 1) - k (longestSpan k p i)) := by
  rw [show k (i + p + 1) - k i = ∑ r ∈ range (p + 1), (k (i + r + 1) - k (i + r)) by
    simpa [Nat.add_assoc] using (sum_range_sub (fun r ↦ k (i + r)) (p + 1)).symm]
  exact (sum_le_sum fun r hr ↦ knot_step_le_longestSpan k p i (i + r)
    (mem_Icc.mpr ⟨by omega, by have := mem_range.mp hr; omega⟩)).trans (by simp; ring_nf; rfl)

private noncomputable def spanPoly (k : ℕ → ℝ) (p q : ℕ) {n : ℕ} (η : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ m : Fin (n + 1), C (η m) * basisPoly k (k q) (k (q + 1)) p m.val

private lemma eval_spanPoly {k : ℕ → ℝ} (hk : Monotone k) {p q n : ℕ} (η : Fin (n + 1) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo (k q) (k (q + 1))) :
    (spanPoly k p q η).eval x = ∑ m : Fin (n + 1), η m * basis k p m.val x := by
  simp only [spanPoly, eval_finsetSum, eval_mul, eval_C]
  exact sum_congr rfl fun m _ ↦ by
    rw [basis_eq_eval_basisPoly (knot_free_of_monotone hk q) p m.val hx]

private lemma integral_spanPoly_mul_dualKernelPoly {k : ℕ → ℝ} (hk : Monotone k) {p n q : ℕ}
    (hpq : p ≤ q) (hq : k q < k (q + 1)) {i : Fin (n + 1)} (hi : i.val ∈ activeSpanIndices p q)
    (η : Fin (n + 1) → ℝ) :
    ∫ x in k q..k (q + 1), (spanPoly k p q η).eval x * dualKernelPoly k p i.val (k q) (k (q + 1)) x
      = η i := by
  have hdeg : (spanPoly k p q η).natDegree ≤ p := (natDegree_sum_le _ _).trans
    (Finset.sup_le fun _ _ ↦ (natDegree_C_mul_le _ _).trans (natDegree_basisPoly_le _ _ _ _ _))
  rw [intervalIntegral_congr_Ioo hq.le
      (g := fun x ↦ (spanPoly k p q η).eval x * dualKernel k p i.val (k q) (k (q + 1)) x)
      fun _ hx ↦ by rw [dualKernel_eq_ite_poly, ite_eq_left ⟨hx.1.le, hx.2⟩],
    integral_eval_mul_dualKernel k hq hdeg,
    show spanPoly k p q η = ∑ m : Fin (n + 1), η m • basisPoly k (k q) (k (q + 1)) p m.val by
      simp only [spanPoly, smul_eq_C_mul], deBoorFixDual_sum]
  simp_rw [deBoorFixDual_smul, deBoorFixDual_basisPoly hk hpq hq _ hi]
  rw [sum_eq_single i (fun _ _ hm ↦ by rw [ite_eq_right (fun h ↦ hm (Fin.ext h.symm)), mul_zero])
    (fun h ↦ absurd (mem_univ _) h), ite_eq_left rfl, mul_one]

private lemma longestSpan_lt_and_ge {k : ℕ → ℝ} {p i : ℕ}
    (hleft : ∀ j ≤ p, k j = k p) (hi_pos : k i < k (i + p + 1)) :
    k (longestSpan k p i) < k (longestSpan k p i + 1) ∧ p ≤ longestSpan k p i := by
  set q := longestSpan k p i
  have hq : k q < k (q + 1) := by
    have := lt_of_lt_of_le (sub_pos.mpr hi_pos) (knot_span_le_mul_longestSpan k p i)
    nlinarith [show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) by positivity]
  exact ⟨hq, by
    by_contra hlt; push Not at hlt; linarith [hleft q (by omega), hleft (q + 1) (by omega)]⟩

/-- **De Boor's mesh-independent $L^\infty \to \ell^\infty$ local coefficient bound**. -/
theorem abs_coeff_le_of_sum_basis_le {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ}
    (hleft : ∀ j ≤ p, k j = k p) {i : Fin (n + 1)} (hi_pos : k i.val < k (i.val + p + 1))
    {η : Fin (n + 1) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ Set.Ioo (k (longestSpan k p i.val)) (k (longestSpan k p i.val + 1)),
      |∑ m : Fin (n + 1), η m * basis k p m.val x| ≤ B) :
    |η i| ≤ dualL1Const p ((p + 1 : ℕ) : ℝ) * B := by
  set q := longestSpan k p i.val; obtain ⟨hq, hpq⟩ := longestSpan_lt_and_ge hleft hi_pos
  have hqmem := mem_Icc.mp (longestSpan_mem_Icc k p i.val)
  have hBnn : 0 ≤ B := (abs_nonneg _).trans (hB ((k q + k (q + 1)) / 2) ⟨by linarith, by linarith⟩)
  let Q := dualKernelPoly k p i.val (k q) (k (q + 1))
  have hQc : Continuous Q := continuous_dualKernelPoly k p i.val (k q) (k (q + 1))
  rw [← integral_spanPoly_mul_dualKernelPoly hk hpq hq
    (mem_activeSpanIndices_longestSpan k p i.val) η]
  refine (abs_integral_le_integral_abs hq.le).trans <| (intervalIntegral_mono_Ioo hq.le
    (g := fun x ↦ B * |Q x|) (((spanPoly k p q η).continuous.mul hQc).abs.intervalIntegrable _ _)
    ((continuous_const.mul hQc.abs).intervalIntegrable _ _) fun x hx ↦ by
      dsimp only [Pi.mul_apply]; rw [abs_mul, eval_spanPoly hk η hx]
      exact mul_le_mul_of_nonneg_right (hB x hx) (abs_nonneg _)).trans ?_
  rw [integral_const_mul, intervalIntegral_congr_Ioo hq.le
      (g := fun x ↦ |dualKernel k p i.val (k q) (k (q + 1)) x|) fun _ hx ↦ by
        rw [dualKernel_eq_ite_poly, ite_eq_left ⟨hx.1.le, hx.2⟩], mul_comm B]
  exact mul_le_mul_of_nonneg_right (integral_abs_dualKernel_le hk hq (hk hqmem.1) (hk (by omega))
    (knot_span_le_mul_longestSpan k p i.val)) hBnn

/-- **Global $L^\infty \to \ell^\infty$ stability bound** for `BSpline.clampedBasis`. -/
theorem abs_coeff_le_of_sum_clampedBasis_le {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ}
    (hleft : ∀ j ≤ p, k j = k p)
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1))
    {i : Fin (n + 1)} (hi_pos : k i.val < k (i.val + p + 1)) {η : Fin (n + 1) → ℝ} {B : ℝ}
    (hB : ∀ x ∈ Set.Icc (k p) (k (n + 1)),
      |∑ m : Fin (n + 1), η m * clampedBasis k p n m.val x| ≤ B) :
    |η i| ≤ dualL1Const p ((p + 1 : ℕ) : ℝ) * B := by
  refine abs_coeff_le_of_sum_basis_le hk hleft hi_pos fun x hx ↦ ?_
  set q := longestSpan k p i.val; have hqmem := mem_Icc.mp (longestSpan_mem_Icc k p i.val)
  have hq_lo : k p ≤ k q := by rcases le_or_gt q p with h | h <;> [rw [hleft q h]; exact hk h.le]
  have hq_hi : k (q + 1) ≤ k (n + 1) := by
    rcases le_or_gt (q + 1) (n + 1) with h | h <;> [exact hk h; rw [hright _ h.le (by omega)]]
  have hlt : x < k (n + 1) := hx.2.trans_le hq_hi
  rw [sum_congr rfl fun m _ ↦ by rw [← clampedBasis_eq_basis_of_lt k p n m.val hlt]]
  exact hB x ⟨hq_lo.trans hx.1.le, hlt.le⟩

/-! ### 5. De Boor's $L^2$ Riesz Stability Theorem -/

/-- Pure degree-dependent $L^2$ Riesz lower stability constant
`1 / ((p + 1) * dualL2Const p (p + 1))`. -/
noncomputable def rieszLowerConst (p : ℕ) : ℝ :=
  1 / (((p + 1 : ℕ) : ℝ) * dualL2Const p ((p + 1 : ℕ) : ℝ))

theorem rieszLowerConst_def (p : ℕ) :
    rieszLowerConst p = 1 / (((p + 1 : ℕ) : ℝ) * dualL2Const p ((p + 1 : ℕ) : ℝ)) := rfl

theorem rieszLowerConst_pos (p : ℕ) : 0 < rieszLowerConst p :=
  div_pos one_pos (mul_pos (by positivity) (dualL2Const_pos p _))

/-- **De Boor's general weighted $L^2$ Riesz lower bound** (zero mesh-ratio hypothesis!):
`rieszLowerConst p * ∑ i, ((k (i + p + 1) - k i) / (p + 1)) * (η i) ^ 2
  ≤ ∫ x in k p..k (n + 1), (∑ i, η i * clampedBasis k p n i x) ^ 2`. -/
theorem rieszLowerConst_mul_sum_le_integral_sq {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ}
    (hpn : p ≤ n) (hleft : ∀ j ≤ p, k j = k p)
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1)) (η : Fin (n + 1) → ℝ) :
    rieszLowerConst p *
        ∑ i : Fin (n + 1), ((k (i.val + p + 1) - k i.val) / ((p + 1 : ℕ) : ℝ)) * (η i) ^ 2 ≤
      ∫ x in k p..k (n + 1), (∑ i : Fin (n + 1), η i * clampedBasis k p n i.val x) ^ 2 := by
  let S : ℝ → ℝ := fun x ↦ (∑ m : Fin (n + 1), η m * basis k p m.val x) ^ 2
  rw [intervalIntegral_congr_Ioo (hk (by omega)) (g := S) fun _ hx ↦ by
    dsimp [S]; congr 1; exact sum_congr rfl fun i _ ↦ by
      rw [clampedBasis_eq_basis_of_lt k p n i.val hx.2]]
  have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  have hd2_pos : 0 < dualL2Const p ((p + 1 : ℕ) : ℝ) := dualL2Const_pos p _
  have hterm (i : Fin (n + 1)) :
      ((k (i.val + p + 1) - k i.val) / ((p + 1 : ℕ) : ℝ)) * (η i) ^ 2 ≤
        dualL2Const p ((p + 1 : ℕ) : ℝ) *
          ∫ x in k (longestSpan k p i.val)..k (longestSpan k p i.val + 1), S x := by
    set q := longestSpan k p i.val
    rcases eq_or_lt_of_le (hk (by omega : i.val ≤ i.val + p + 1)) with heq | hpos
    · rw [heq, sub_self, zero_div, zero_mul]
      exact mul_nonneg hd2_pos.le (integral_nonneg (hk (Nat.le_succ q)) fun _ _ ↦ sq_nonneg _)
    · obtain ⟨hq, hpq⟩ := longestSpan_lt_and_ge hleft hpos
      have hqmem := mem_Icc.mp (longestSpan_mem_Icc k p i.val)
      let P := spanPoly k p q η; let Q := dualKernelPoly k p i.val (k q) (k (q + 1))
      have hQc := continuous_dualKernelPoly k p i.val (k q) (k (q + 1))
      have hcs := sq_integral_mul_le hq.le ((P.continuous.pow 2).intervalIntegrable _ _)
        ((hQc.pow 2).intervalIntegrable _ _) ((P.continuous.mul hQc).intervalIntegrable _ _)
      have hP : ∫ x in k q..k (q + 1), P.eval x ^ 2 = ∫ x in k q..k (q + 1), S x :=
        intervalIntegral_congr_Ioo hq.le fun _ hx ↦ by dsimp [S, P]; rw [eval_spanPoly hk η hx]
      have hQ : ∫ x in k q..k (q + 1), Q x ^ 2 =
          ∫ x in k q..k (q + 1), dualKernel k p i.val (k q) (k (q + 1)) x ^ 2 :=
        intervalIntegral_congr_Ioo hq.le fun _ hx ↦ by
          rw [dualKernel_eq_ite_poly, ite_eq_left ⟨hx.1.le, hx.2⟩]
      rw [integral_spanPoly_mul_dualKernelPoly hk hpq hq
        (mem_activeSpanIndices_longestSpan k p i.val) η, hP, hQ] at hcs
      have h1 := hcs.trans (mul_le_mul_of_nonneg_left (integral_sq_dualKernel_le hk hq (hk hqmem.1)
        (hk (by omega)) (knot_span_le_mul_longestSpan k p i.val))
        (integral_nonneg hq.le fun _ _ ↦ sq_nonneg _))
      rw [mul_div_assoc', le_div_iff₀ (sub_pos.mpr hq)] at h1
      have hdiv : (k (i.val + p + 1) - k i.val) / ((p + 1 : ℕ) : ℝ) ≤ k (q + 1) - k q :=
        (div_le_iff₀ hp1_pos).mpr (by linarith [knot_span_le_mul_longestSpan k p i.val])
      exact (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)).trans (by linarith)
  have hsum_spans : ∑ i : Fin (n + 1),
        ∫ x in k (longestSpan k p i.val)..k (longestSpan k p i.val + 1), S x ≤
      ((p + 1 : ℕ) : ℝ) * ∫ x in k p..k (n + 1), S x := by
    let active (i : Fin (n + 1)) : ℕ := longestSpan k p i.val
    have hsplit : ∑ q ∈ Icc p n, ∫ x in k q..k (q + 1), S x = ∫ x in k p..k (n + 1), S x := by
      have hI : Icc p n = (range (n - p + 1)).image (fun r ↦ p + r) := by
        ext q; simp only [mem_Icc, mem_image, mem_range]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨q - p, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
      rw [hI, sum_image (fun _ _ _ _ h ↦ by omega)]
      have hadj := sum_integral_adjacent_intervals (f := S) (a := fun r ↦ k (p + r))
        (n := n - p + 1) fun _ _ ↦ intervalIntegrable_sq_sum_basis hk η _ _
      simp only [Nat.add_zero, show p + (n - p + 1) = n + 1 by omega] at hadj
      rw [← hadj]; exact sum_congr rfl fun _ _ ↦ by congr 1
    have hzero (i : Fin (n + 1)) (hi : active i ∉ Icc p n) :
        ∫ x in k (active i)..k (active i + 1), S x = 0 := by
      have hqmem := mem_Icc.mp (longestSpan_mem_Icc k p i.val)
      rw [mem_Icc] at hi; dsimp only [active] at hi ⊢
      rcases lt_or_ge (longestSpan k p i.val) p with _ | _
      · rw [hleft (longestSpan k p i.val) (by omega),
          hleft (longestSpan k p i.val + 1) (by omega), integral_same]
      · rw [hright (longestSpan k p i.val) (by omega) (by omega),
          hright (longestSpan k p i.val + 1) (by omega) (by omega), integral_same]
    rw [← hsplit, mul_sum, ← sum_subset (filter_subset (fun i : Fin (n + 1) ↦ active i ∈ Icc p n)
        univ) fun i _ hi ↦ hzero i (fun hm ↦ hi (mem_filter.mpr ⟨mem_univ _, hm⟩)),
      ← sum_fiberwise_of_maps_to (t := Icc p n) (g := active) (fun _ hi ↦ (mem_filter.mp hi).2)]
    refine sum_le_sum fun q hq ↦ ?_
    rw [show (univ.filter fun i : Fin (n + 1) ↦ active i ∈ Icc p n).filter (fun i ↦ active i = q) =
        univ.filter fun i : Fin (n + 1) ↦ active i = q by
        ext; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hq, h⟩⟩,
      sum_congr rfl fun _ hi ↦ by rw [(mem_filter.mp hi).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_
      (integral_nonneg (hk (Nat.le_succ q)) fun _ _ ↦ sq_nonneg _)
    have hle_img : (univ.filter fun i : Fin (n + 1) ↦ active i = q).card ≤
        (activeSpanIndices p q).card := by
      rw [← card_image_of_injective _ Fin.val_injective]
      exact card_le_card fun _ hm ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
        rw [← (mem_filter.mp hi).2]; exact mem_activeSpanIndices_longestSpan k p i.val
    exact_mod_cast (hle_img.trans (card_activeSpanIndices_le p q))
  have hsum : ∑ i : Fin (n + 1), ((k (i.val + p + 1) - k i.val) / ((p + 1 : ℕ) : ℝ)) * (η i) ^ 2 ≤
      dualL2Const p ((p + 1 : ℕ) : ℝ) * (((p + 1 : ℕ) : ℝ) * ∫ x in k p..k (n + 1), S x) :=
    (sum_le_sum fun i _ ↦ hterm i).trans <| by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum_spans hd2_pos.le
  rw [rieszLowerConst_def, one_div_mul_eq_div, div_le_iff₀ (mul_pos hp1_pos hd2_pos)]; linarith

/-- **General quasi-uniform two-sided $L^2$ Riesz stability theorem** on `[k p, k (n + 1)]`. -/
theorem l2_riesz_stability_of_bounds {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hpn : p ≤ n)
    (hleft : ∀ j ≤ p, k j = k p)
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1)) {h_min h_max : ℝ}
    (hlo : ∀ i : Fin (n + 1), h_min ≤ k (i.val + p + 1) - k i.val)
    (hhi : ∀ q < n + p + 1, k (q + 1) - k q ≤ h_max) (η : Fin (n + 1) → ℝ) :
    (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * h_min * ∑ i : Fin (n + 1), (η i) ^ 2 ≤
        ∫ x in k p..k (n + 1), (∑ i : Fin (n + 1), η i * clampedBasis k p n i.val x) ^ 2 ∧
      ∫ x in k p..k (n + 1), (∑ i : Fin (n + 1), η i * clampedBasis k p n i.val x) ^ 2 ≤
        h_max * ∑ i : Fin (n + 1), (η i) ^ 2 := by
  refine ⟨le_trans ?_ (rieszLowerConst_mul_sum_le_integral_sq hk hpn hleft hright η),
    integral_sq_sum_clampedBasis_le_of_step_le hk hpn hhi η⟩
  rw [show (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * h_min * ∑ i : Fin (n + 1), (η i) ^ 2 =
    rieszLowerConst p * ∑ i : Fin (n + 1), (h_min / ((p + 1 : ℕ) : ℝ)) * (η i) ^ 2 by
      rw [← mul_sum]; ring]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hlo i) (by positivity)) (sq_nonneg _)) (rieszLowerConst_pos p).le

/-- **Two-sided $L^2$ Riesz stability for clamped uniform B-splines on `[a, b]`** (`h` scaling). -/
theorem l2_riesz_stability_clampedUniformKnot {n p : ℕ} (hpn : p ≤ n) {a b : ℝ} (hab : a ≤ b)
    (η : Fin (n + 1) → ℝ) :
    (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * ((b - a) / ((n - p + 1 : ℕ) : ℝ)) *
        ∑ i : Fin (n + 1), (η i) ^ 2 ≤
      ∫ x in a..b,
          (∑ i : Fin (n + 1), η i * clampedBasis (clampedUniformKnot n p a b) p n i.val x) ^ 2 ∧
      ∫ x in a..b,
          (∑ i : Fin (n + 1), η i * clampedBasis (clampedUniformKnot n p a b) p n i.val x) ^ 2 ≤
        ((b - a) / ((n - p + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), (η i) ^ 2 := by
  have hlo (i : Fin (n + 1)) : (b - a) / ((n - p + 1 : ℕ) : ℝ) ≤
      clampedUniformKnot n p a b (i.val + p + 1) - clampedUniformKnot n p a b i.val := by
    rw [clampedUniformKnot_sub hpn a b i.val (i.val + p + 1)]
    refine le_mul_of_one_le_left (div_nonneg (sub_nonneg.mpr hab) (by positivity)) ?_
    have : (((min i.val (n + 1) - min i.val p) + 1 : ℕ) : ℝ) ≤
        ((min (i.val + p + 1) (n + 1) - min (i.val + p + 1) p : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    push_cast at this; linarith
  simpa [clampedUniformKnot_of_le n p a b le_rfl, clampedUniformKnot_of_ge hpn a b le_rfl] using
    l2_riesz_stability_of_bounds (monotone_clampedUniformKnot n p hab) hpn
      (fun j hj ↦ by rw [clampedUniformKnot_of_le n p a b hj,
        clampedUniformKnot_of_le n p a b le_rfl])
      (fun j hj _ ↦ by rw [clampedUniformKnot_of_ge hpn a b hj,
        clampedUniformKnot_of_ge hpn a b le_rfl])
      hlo (fun q _ ↦ clampedUniformKnot_step_le hpn hab q) η

/-- **Two-sided $L^2$ Riesz stability in `1 / (n + 1)` scaling** for clamped uniform B-splines. -/
theorem l2_riesz_stability_clampedUniformKnot_inv_card {n p : ℕ} (hpn : p ≤ n) {a b : ℝ}
    (hab : a ≤ b) (η : Fin (n + 1) → ℝ) :
    (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * ((b - a) / ((n + 1 : ℕ) : ℝ)) *
        ∑ i : Fin (n + 1), (η i) ^ 2 ≤
      ∫ x in a..b,
          (∑ i : Fin (n + 1), η i * clampedBasis (clampedUniformKnot n p a b) p n i.val x) ^ 2 ∧
      ∫ x in a..b,
          (∑ i : Fin (n + 1), η i * clampedBasis (clampedUniformKnot n p a b) p n i.val x) ^ 2 ≤
        (((p + 1 : ℕ) : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), (η i) ^ 2 := by
  have ⟨hlo, hhi⟩ := l2_riesz_stability_clampedUniformKnot hpn hab η
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1 : (b - a) / ((n + 1 : ℕ) : ℝ) ≤ (b - a) / ((n - p + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hba (by positivity) (by exact_mod_cast (by omega : n - p + 1 ≤ n + 1))
  have h2 : (b - a) / ((n - p + 1 : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ) := by
    have hmul : ((n + 1 : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) * ((n - p + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n + 1 ≤ (p + 1) * (n - p + 1) by
        have := (Nat.sub_add_cancel hpn).symm; nlinarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hba, hmul]
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
      (div_nonneg (rieszLowerConst_pos p).le (by positivity)))
      (sum_nonneg fun _ _ ↦ sq_nonneg _)) hlo,
    hhi.trans (mul_le_mul_of_nonneg_right h2 (sum_nonneg fun _ _ ↦ sq_nonneg _))⟩

/-- Specialization of weighted $L^2$ Riesz stability to an open `BSpline.KnotVector`. -/
theorem l2_riesz_stability_knotVector {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (η : Fin Ξ.numBasis → ℝ) :
    rieszLowerConst Ξ.degree * ∑ i : Fin Ξ.numBasis,
        ((Ξ.expandedKnot (i.val + Ξ.degree + 1) - Ξ.expandedKnot i.val) /
          ((Ξ.degree + 1 : ℕ) : ℝ)) * (η i) ^ 2 ≤
      ∫ x in Ξ.firstKnot..Ξ.lastKnot,
        (∑ i : Fin Ξ.numBasis,
          η i * clampedBasis Ξ.expandedKnot Ξ.degree (Ξ.numBasis - 1) i.val x) ^ 2 ∧
      ∫ x in Ξ.firstKnot..Ξ.lastKnot,
        (∑ i : Fin Ξ.numBasis,
          η i * clampedBasis Ξ.expandedKnot Ξ.degree (Ξ.numBasis - 1) i.val x) ^ 2 ≤
        ∑ i : Fin Ξ.numBasis,
          ((Ξ.expandedKnot (i.val + Ξ.degree + 1) - Ξ.expandedKnot i.val) /
            ((Ξ.degree + 1 : ℕ) : ℝ)) * (η i) ^ 2 := by
  set k := Ξ.expandedKnot; set p := Ξ.degree; set n := Ξ.numBasis - 1
  have htot := hΞ.two_mul_degree_add_one_le_totalKnots
  have hnb_pos : p + 1 ≤ Ξ.numBasis := by rw [KnotVector.numBasis_def]; omega
  have hn_eq : n + 1 = Ξ.numBasis := by dsimp [n]; omega
  have hmono : Monotone k := KnotVector.expandedKnot_monotone hΞ.isAdmissible
  have hleft (j : ℕ) (hj : j ≤ p) : k j = Ξ.firstKnot := by
    simpa [k, KnotVector.firstKnot_def] using Ξ.expandedKnot_eq_of_mem_block (i := 0) (by simp)
      (by rw [KnotVector.cumMult_zero, hΞ.mult_zero]; omega)
  have hright (j : ℕ) (hj : n + 1 ≤ j) (_ : j ≤ n + p + 1) : k j = Ξ.lastKnot := by
    rcases lt_or_ge j Ξ.totalKnots with hlt | hge
    · have hprev : Ξ.prevCumMult (Fin.last Ξ.numIntervals) = Ξ.numBasis := by
        rw [KnotVector.prevCumMult_def, KnotVector.cumMult_last, hΞ.mult_last,
          KnotVector.numBasis_def]; omega
      simpa [k, KnotVector.lastKnot_def] using Ξ.expandedKnot_eq_of_mem_block
        (i := Fin.last Ξ.numIntervals) (by omega) (by rw [KnotVector.cumMult_last]; exact hlt)
    · simpa [k, KnotVector.lastKnot_def] using Ξ.expandedKnot_eq_last_of_ge hge
  let e : Fin (n + 1) ≃ Fin Ξ.numBasis := finCongr hn_eq; let η' : Fin (n + 1) → ℝ := η ∘ e
  have hsum_w := (Equiv.sum_comp e fun i : Fin Ξ.numBasis ↦
    ((k (i.val + p + 1) - k i.val) / ((p + 1 : ℕ) : ℝ)) * (η i) ^ 2).symm
  have hsum_b (x : ℝ) := (Equiv.sum_comp e fun i : Fin Ξ.numBasis ↦
    η i * clampedBasis k p n i.val x).symm
  simp_rw [hsum_w, hsum_b, ← hleft p le_rfl, ← hright (n + 1) le_rfl (by omega)]
  exact ⟨rieszLowerConst_mul_sum_le_integral_sq hmono (by omega)
      (fun j hj ↦ by rw [hleft j hj, hleft p le_rfl])
      (fun j h1 h2 ↦ by rw [hright j h1 h2, hright (n + 1) le_rfl (by omega)]) η',
    integral_sq_sum_clampedBasis_le hmono (by omega) η'⟩

end IntervalCore

open MeasureTheory

/-! ### 6. Gram Matrices, Bounded-Density $L^2(W)$ Eigenvalue Bounds, and Witnesses -/

section WeightedGram
variable {Ω : Type*} [MeasurableSpace Ω]

/-- General measure-weighted Gram matrix `G_{i j} = ∫ ω, φ i ω * φ j ω ∂μ`. -/
noncomputable def weightedGramMatrix (μ : Measure Ω) {m : ℕ} (φ : Fin m → Ω → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ∫ ω, φ i ω * φ j ω ∂μ

theorem weightedGramMatrix_def (μ : Measure Ω) {m : ℕ} (φ : Fin m → Ω → ℝ) :
    weightedGramMatrix μ φ = Matrix.of fun i j ↦ ∫ ω, φ i ω * φ j ω ∂μ := rfl

@[simp, grind =]
theorem weightedGramMatrix_apply (μ : Measure Ω) {m : ℕ} (φ : Fin m → Ω → ℝ) (i j : Fin m) :
    weightedGramMatrix μ φ i j = ∫ ω, φ i ω * φ j ω ∂μ := rfl

theorem weightedGramMatrix_isHermitian (μ : Measure Ω) {m : ℕ} (φ : Fin m → Ω → ℝ) :
    (weightedGramMatrix μ φ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; simp [weightedGramMatrix_apply, mul_comm]

theorem dotProduct_weightedGramMatrix_mulVec_self {μ : Measure Ω} {m : ℕ} {φ : Fin m → Ω → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ φ i ω * φ j ω) μ) (η : Fin m → ℝ) :
    dotProduct η (weightedGramMatrix μ φ *ᵥ η) = ∫ ω, (∑ i : Fin m, η i * φ i ω) ^ 2 ∂μ := by
  rw [show (fun ω ↦ (∑ i : Fin m, η i * φ i ω) ^ 2) = fun ω ↦ ∑ i : Fin m, ∑ j : Fin m,
        (η i * η j) * (φ i ω * φ j ω) by
      ext; rw [sq, sum_mul]; exact sum_congr rfl fun _ _ ↦ by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, weightedGramMatrix_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint i j).const_mul _, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [integral_const_mul]; ring

/-- Unconditional positive semidefiniteness of `weightedGramMatrix μ φ`. -/
theorem weightedGramMatrix_posSemidef {μ : Measure Ω} {m : ℕ} {φ : Fin m → Ω → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ φ i ω * φ j ω) μ) : (weightedGramMatrix μ φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (weightedGramMatrix_isHermitian μ φ)
    fun _ ↦ ?_
  rw [star_trivial, dotProduct_weightedGramMatrix_mulVec_self hint]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Unconditional nonnegativity of all eigenvalues of `weightedGramMatrix μ φ`. -/
theorem eigenvalues_weightedGramMatrix_nonneg {μ : Measure Ω} {m : ℕ} {φ : Fin m → Ω → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ φ i ω * φ j ω) μ) (j : Fin m) :
    0 ≤ (weightedGramMatrix_isHermitian μ φ).eigenvalues j :=
  (weightedGramMatrix_posSemidef hint).eigenvalues_nonneg j
end WeightedGram

private lemma eigenvalues_bounds_of_quad {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {c_lo c_hi : ℝ}
    (hquad : ∀ η : Fin m → ℝ, c_lo * ∑ i : Fin m, (η i) ^ 2 ≤ dotProduct η (A *ᵥ η) ∧
      dotProduct η (A *ᵥ η) ≤ c_hi * ∑ i : Fin m, (η i) ^ 2)
    (j : Fin m) : c_lo ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ c_hi := by
  let v : Fin m → ℝ := hA.eigenvectorBasis j
  have hnorm : ∑ i : Fin m, (v i) ^ 2 = 1 := by
    have h2 : ‖hA.eigenvectorBasis j‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [v]
    rw [hA.eigenvectorBasis.orthonormal.1 j, one_pow] at h2; exact h2.symm
  have heig : hA.eigenvalues j = dotProduct v (A *ᵥ v) := by
    simpa [v, star_trivial] using hA.eigenvalues_eq j
  simpa [hnorm, heig] using hquad v

private lemma posDef_of_quad_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    {c_lo : ℝ} (hc : 0 < c_lo)
    (hquad : ∀ η : Fin m → ℝ, c_lo * ∑ i : Fin m, (η i) ^ 2 ≤ dotProduct η (A *ᵥ η)) :
    A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hA, fun η hη ↦ ?_⟩; rw [star_trivial]
  obtain ⟨i, hi⟩ : ∃ i, η i ≠ 0 := by by_contra h; push Not at h; exact hη (funext h)
  exact lt_of_lt_of_le (mul_pos hc (sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩)) (hquad η)

private lemma not_posDef_of_diag_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {i : Fin m}
    (h0 : A i i = 0) : ¬ A.PosDef := fun hpd ↦ by
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2
    (x := Pi.single (M := fun _ ↦ ℝ) i 1) (by intro h; have := congrFun h i; simp at this)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at hpos; linarith

private lemma dotProduct_gramMatrix_clampedBasis {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ}
    {a b : ℝ} (η : Fin (n + 1) → ℝ) :
    dotProduct η (gramMatrix a b (fun i : Fin (n + 1) ↦ clampedBasis k p n i.val) *ᵥ η) =
      ∫ x in a..b, (∑ i : Fin (n + 1), η i * clampedBasis k p n i.val x) ^ 2 := by
  have hint (i j : Fin (n + 1)) : IntervalIntegrable
      (fun x ↦ clampedBasis k p n i.val x * clampedBasis k p n j.val x) volume a b :=
    intervalIntegrable_of_unit_bound
      ((measurable_clampedBasis k p n i.val).mul (measurable_clampedBasis k p n j.val))
      (fun x ↦ mul_nonneg (clampedBasis_nonneg hk p n i.val x) (clampedBasis_nonneg hk p n j.val x))
      (fun x ↦ (mul_le_mul (clampedBasis_le_one hk p n i.val x) (clampedBasis_le_one hk p n j.val x)
        (clampedBasis_nonneg hk p n j.val x) zero_le_one).trans (by norm_num)) a b
  rw [show (fun x ↦ (∑ i : Fin (n + 1), η i * clampedBasis k p n i.val x) ^ 2) = fun x ↦
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (η i * η j) * (clampedBasis k p n i.val x * clampedBasis k p n j.val x) by
      ext; rw [sq, sum_mul]; exact sum_congr rfl fun _ _ ↦ by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun i _ ↦ by
      rw [show (fun x ↦ ∑ j : Fin (n + 1), (η i * η j) *
            (clampedBasis k p n i.val x * clampedBasis k p n j.val x)) = ∑ j : Fin (n + 1),
          fun x ↦ (η i * η j) * (clampedBasis k p n i.val x * clampedBasis k p n j.val x) by
        ext; simp]
      exact IntervalIntegrable.sum univ fun j _ ↦ (hint i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply]; refine sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint i j).const_mul _, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [intervalIntegral.integral_const_mul]; ring

/-- Unconditional positive semidefiniteness of the Lebesgue Gram matrix of `clampedBasis`. -/
theorem gramMatrix_clampedBasis_posSemidef {k : ℕ → ℝ} (hk : Monotone k) (p n : ℕ)
    {a b : ℝ} (hab : a ≤ b) :
    (gramMatrix a b (fun i : Fin (n + 1) ↦ clampedBasis k p n i.val)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (gramMatrix_isHermitian a b (fun i : Fin (n + 1) ↦ clampedBasis k p n i.val)) fun _ ↦ ?_
  rw [star_trivial, dotProduct_gramMatrix_clampedBasis hk]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

/-- Positive definiteness of the Lebesgue Gram matrix of clamped B-splines when every basis
function has nondegenerate support `k i < k (i + p + 1)`. -/
theorem gramMatrix_clampedBasis_posDef {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hpn : p ≤ n)
    (hleft : ∀ j ≤ p, k j = k p)
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1))
    (hsupp : ∀ i : Fin (n + 1), k i.val < k (i.val + p + 1)) :
    (gramMatrix (k p) (k (n + 1)) (fun i : Fin (n + 1) ↦ clampedBasis k p n i.val)).PosDef := by
  obtain ⟨i₀, _, hi₀_min⟩ := exists_min_image (univ : Finset (Fin (n + 1)))
    (fun i ↦ k (i.val + p + 1) - k i.val) ⟨⟨0, Nat.succ_pos n⟩, mem_univ _⟩
  refine posDef_of_quad_pos
    (gramMatrix_isHermitian (k p) (k (n + 1)) (fun i : Fin (n + 1) ↦ clampedBasis k p n i.val))
    (c_lo := (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * (k (i₀.val + p + 1) - k i₀.val))
    (mul_pos (div_pos (rieszLowerConst_pos p) (by positivity)) (sub_pos.mpr (hsupp i₀))) fun η ↦ ?_
  rw [dotProduct_gramMatrix_clampedBasis hk]
  exact (l2_riesz_stability_of_bounds hk hpn hleft hright
    (h_min := k (i₀.val + p + 1) - k i₀.val) (h_max := k (n + 1) - k 0)
    (fun i ↦ hi₀_min i (mem_univ i)) (fun q _ ↦ by
      have : k 0 ≤ k q := hk (Nat.zero_le q)
      rcases le_or_gt (q + 1) (n + 1) with h | h <;>
        [linarith [hk h]; linarith [hright (q + 1) h.le (by omega)]]) η).1

/-- Eigenvalue bounds for the Lebesgue Gram matrix of clamped uniform B-splines on `[a, b]`. -/
theorem eigenvalues_gramMatrix_clampedUniformKnot {n p : ℕ} (hpn : p ≤ n) {a b : ℝ} (hab : a < b) :
    let φ : Fin (n + 1) → ℝ → ℝ := fun i ↦ clampedBasis (clampedUniformKnot n p a b) p n i.val
    (gramMatrix a b φ).PosDef ∧ ∀ j : Fin (n + 1),
      (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * ((b - a) / ((n + 1 : ℕ) : ℝ)) ≤
        (gramMatrix_isHermitian a b φ).eigenvalues j ∧
      (gramMatrix_isHermitian a b φ).eigenvalues j ≤
        (((p + 1 : ℕ) : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ)) := by
  intro φ; have hhk := monotone_clampedUniformKnot n p hab.le
  have hquad (η : Fin (n + 1) → ℝ) := l2_riesz_stability_clampedUniformKnot_inv_card hpn hab.le η
  refine ⟨posDef_of_quad_pos (gramMatrix_isHermitian a b φ)
      (c_lo := (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * ((b - a) / ((n + 1 : ℕ) : ℝ)))
      (mul_pos (div_pos (rieszLowerConst_pos p) (by positivity))
        (div_pos (sub_pos.mpr hab) (by positivity))) fun η ↦ by
          rw [dotProduct_gramMatrix_clampedBasis hhk]; exact (hquad η).1,
    fun j ↦ eigenvalues_bounds_of_quad (gramMatrix_isHermitian a b φ) (fun η ↦ by
      rw [dotProduct_gramMatrix_clampedBasis hhk]; exact hquad η) j⟩

section WeightedBounds
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ} {a b b₁ b₂ : ℝ} {f : ℝ → ℝ}

private lemma integral_pushforward_density_bounds (hW : AEMeasurable W P) (hab : a ≤ b)
    (hb₁ : 0 ≤ b₁) (hf_meas : AEMeasurable f (volume.restrict (Set.Icc a b)))
    (hmap : P.map W = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), b₁ ≤ f x ∧ f x ≤ b₂)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) {M : ℝ} (hg_bd : ∀ x, g x ≤ M) :
    Integrable (fun ω ↦ g (W ω)) P ∧
      b₁ * (∫ x in a..b, g x) ≤ ∫ ω, g (W ω) ∂P ∧ ∫ ω, g (W ω) ∂P ≤ b₂ * (∫ x in a..b, g x) := by
  let μ := volume.restrict (Set.Icc a b); have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hf_lt_top : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hfg_int : Integrable (fun x ↦ f x * g x) μ := by
    refine Integrable.of_bound (μ := μ)
      (hf_meas.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable) (max |b₁| |b₂| * M) ?_
    filter_upwards [hf_bd] with x hx; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn x)]
    have hf_abs : |f x| ≤ max |b₁| |b₂| := by
      rw [abs_of_nonneg (hb₁.trans hx.1)]
      exact hx.2.trans ((le_abs_self b₂).trans (le_max_right _ _))
    exact mul_le_mul hf_abs (hg_bd x) (hg_nn x) ((abs_nonneg _).trans (le_max_left _ _))
  have hg_int_μ : Integrable g μ := Integrable.of_bound hg_meas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]; exact hg_bd x)
  have htoReal : ∀ᵐ x ∂μ, (ENNReal.ofReal (f x)).toReal = f x :=
    hf_bd.mono fun _ hx ↦ ENNReal.toReal_ofReal (hb₁.trans hx.1)
  have hg_int_map : Integrable g (P.map W) := by
    rw [hmap, integrable_withDensity_iff_integrable_smul₀' hf_meas.ennreal_ofReal hf_lt_top]
    exact hfg_int.congr (htoReal.mono fun _ hx ↦ by simp [hx])
  have heq_int : ∫ ω, g (W ω) ∂P = ∫ x, f x * g x ∂μ := by
    rw [← integral_map hW hg_meas.aestronglyMeasurable, hmap,
      integral_withDensity_eq_integral_toReal_smul₀ hf_meas.ennreal_ofReal hf_lt_top]
    exact integral_congr_ae (htoReal.mono fun _ hx ↦ by simp [hx])
  have hIcc_eq : ∫ x in a..b, g x = ∫ x, g x ∂μ := by
    rw [intervalIntegral.integral_of_le hab]; exact (setIntegral_congr_set Ioc_ae_eq_Icc.symm).symm
  refine ⟨(integrable_map_measure hg_int_map.aestronglyMeasurable hW).mp hg_int_map,
    by rw [heq_int, hIcc_eq, ← integral_const_mul]; exact integral_mono_ae (hg_int_μ.const_mul b₁)
        hfg_int (hf_bd.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx.1 (hg_nn x)),
    by rw [heq_int, hIcc_eq, ← integral_const_mul]; exact integral_mono_ae hfg_int
        (hg_int_μ.const_mul b₂) (hf_bd.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx.2 (hg_nn x))⟩

/-- **Bounded-density `W`-measure Gram eigenvalue theorem** for clamped uniform B-splines on
`[a, b]`. If `P.map W` has density `f` on `Set.Icc a b` with `0 < b₁ ≤ f ≤ b₂` a.e., then
`G = weightedGramMatrix P (fun i ω ↦ B_i (W ω))` is `PosDef` with eigenvalues in
`[T₁ / (n + 1), T₂ / (n + 1)]`. -/
theorem eigenvalues_weightedGramMatrix_clampedUniformKnot_bounds
    (hW : AEMeasurable W P) {n p : ℕ} (hpn : p ≤ n) (hab : a < b) (hb₁ : 0 < b₁)
    (hf_meas : AEMeasurable f (volume.restrict (Set.Icc a b)))
    (hmap : P.map W = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), b₁ ≤ f x ∧ f x ≤ b₂) :
    let φ : Fin (n + 1) → Ω → ℝ := fun i ω ↦
      clampedBasis (clampedUniformKnot n p a b) p n i.val (W ω)
    let G := weightedGramMatrix P φ
    let T₁ := b₁ * (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * (b - a)
    let T₂ := b₂ * ((p + 1 : ℕ) : ℝ) * (b - a)
    G.PosDef ∧
      (∀ η : Fin (n + 1) → ℝ,
        (T₁ / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), (η i) ^ 2 ≤ dotProduct η (G *ᵥ η) ∧
        dotProduct η (G *ᵥ η) ≤ (T₂ / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), (η i) ^ 2) ∧
      (∀ j : Fin (n + 1),
        T₁ / ((n + 1 : ℕ) : ℝ) ≤ (weightedGramMatrix_isHermitian P φ).eigenvalues j ∧
        (weightedGramMatrix_isHermitian P φ).eigenvalues j ≤ T₂ / ((n + 1 : ℕ) : ℝ)) := by
  intro φ G T₁ T₂; have hk := monotone_clampedUniformKnot n p hab.le
  have hint_prod (i j : Fin (n + 1)) : Integrable (fun ω ↦ φ i ω * φ j ω) P :=
    (integral_pushforward_density_bounds hW hab.le hb₁.le hf_meas hmap hf_bd
      ((measurable_clampedBasis _ _ _ _).mul (measurable_clampedBasis _ _ _ _))
      (fun x ↦ mul_nonneg (clampedBasis_nonneg hk p n i.val x) (clampedBasis_nonneg hk p n j.val x))
      (M := 1) (fun x ↦ (mul_le_mul (clampedBasis_le_one hk p n i.val x)
        (clampedBasis_le_one hk p n j.val x) (clampedBasis_nonneg hk p n j.val x)
        zero_le_one).trans (by norm_num))).1
  have hb₂_nn : 0 ≤ b₂ := by
    have : (ae (volume.restrict (Set.Icc a b))).NeBot := ae_neBot.2 fun h0 ↦ by
      have hv : volume (Set.Icc a b) = 0 := by
        simpa using congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0
      rw [Real.volume_Icc] at hv
      exact absurd (ENNReal.ofReal_eq_zero.mp hv) (not_le.mpr (sub_pos.mpr hab))
    obtain ⟨_, hx⟩ := hf_bd.exists; exact (hb₁.le.trans hx.1).trans hx.2
  have hquad (η : Fin (n + 1) → ℝ) :
      (T₁ / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), (η i) ^ 2 ≤ dotProduct η (G *ᵥ η) ∧
      dotProduct η (G *ᵥ η) ≤ (T₂ / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), (η i) ^ 2 := by
    rw [dotProduct_weightedGramMatrix_mulVec_self hint_prod]
    let g : ℝ → ℝ := fun x ↦
      (∑ i : Fin (n + 1), η i * clampedBasis (clampedUniformKnot n p a b) p n i.val x) ^ 2
    have ⟨_, hlo_P, hhi_P⟩ := integral_pushforward_density_bounds hW hab.le hb₁.le hf_meas hmap
      hf_bd (g := g) ((measurable_sum univ fun (i : Fin (n + 1)) _ ↦
        measurable_const.mul (measurable_clampedBasis _ _ _ _)).pow_const 2) (fun _ ↦ sq_nonneg _)
      (fun x ↦ sq_sum_abs_bound (fun i ↦ clampedBasis_nonneg hk p n i.val)
        (fun i ↦ clampedBasis_le_one hk p n i.val) η x)
    have ⟨hlo_L, hhi_L⟩ := l2_riesz_stability_clampedUniformKnot_inv_card hpn hab.le η
    exact ⟨((by dsimp [T₁]; ring : (T₁ / ((n + 1 : ℕ) : ℝ)) * _ = b₁ * _).trans_le
        (mul_le_mul_of_nonneg_left hlo_L hb₁.le)).trans hlo_P,
      hhi_P.trans ((mul_le_mul_of_nonneg_left hhi_L hb₂_nn).trans_eq (by dsimp [T₂]; ring))⟩
  have hT1_pos : 0 < T₁ / ((n + 1 : ℕ) : ℝ) := div_pos
    (mul_pos (mul_pos hb₁ (div_pos (rieszLowerConst_pos p) (by positivity))) (sub_pos.mpr hab))
    (by positivity)
  exact ⟨posDef_of_quad_pos (weightedGramMatrix_isHermitian P φ) hT1_pos (fun η ↦ (hquad η).1),
    hquad, fun j ↦ eigenvalues_bounds_of_quad (weightedGramMatrix_isHermitian P φ) hquad j⟩

/-- **Diagonal second-moment sandwich** `E[B_k(W)^2] ∈ [T₁ / (n + 1), T₂ / (n + 1)]`. -/
theorem integral_sq_clampedBasis_comp_bounds (hW : AEMeasurable W P) {n p : ℕ} (hpn : p ≤ n)
    (hab : a < b) (hb₁ : 0 < b₁) (hf_meas : AEMeasurable f (volume.restrict (Set.Icc a b)))
    (hmap : P.map W = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), b₁ ≤ f x ∧ f x ≤ b₂) (k_idx : Fin (n + 1)) :
    (b₁ * (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * (b - a)) / ((n + 1 : ℕ) : ℝ) ≤
        ∫ ω, (clampedBasis (clampedUniformKnot n p a b) p n k_idx.val (W ω)) ^ 2 ∂P ∧
      ∫ ω, (clampedBasis (clampedUniformKnot n p a b) p n k_idx.val (W ω)) ^ 2 ∂P ≤
        (b₂ * ((p + 1 : ℕ) : ℝ) * (b - a)) / ((n + 1 : ℕ) : ℝ) := by
  have ⟨_, hquad, _⟩ := eigenvalues_weightedGramMatrix_clampedUniformKnot_bounds
    hW hpn hab hb₁ hf_meas hmap hf_bd
  let e : Fin (n + 1) → ℝ := Pi.single (M := fun _ ↦ ℝ) k_idx 1
  have hsum : ∑ i : Fin (n + 1), (e i) ^ 2 = 1 := by
    rw [sum_eq_single k_idx (fun _ _ hj ↦ by simp [e, Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (mem_univ _) h)]; simp [e]
  have hdiag : dotProduct e (weightedGramMatrix P
        (fun i ω ↦ clampedBasis (clampedUniformKnot n p a b) p n i.val (W ω)) *ᵥ e) =
      ∫ ω, (clampedBasis (clampedUniformKnot n p a b) p n k_idx.val (W ω)) ^ 2 ∂P := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply, weightedGramMatrix_apply, sq]
  simpa [hsum, hdiag] using hquad e

end WeightedBounds

/-! #### Non-Vacuity and Sharpness Witnesses -/

/-- **Non-vacuity witness**: linear (`p = 1`) clamped hat basis on `[0, 1]` with `n = 1`
has exact positive-definite Gram matrix `[[1/3, 1/6], [1/6, 1/3]]`. -/
theorem exists_hat_basis_gramMatrix_posDef :
    let k := clampedUniformKnot 1 1 0 1
    let G := gramMatrix 0 1 (fun i : Fin 2 ↦ clampedBasis k 1 1 i.val)
    G.PosDef ∧ G 0 0 = 1 / 3 ∧ G 0 1 = 1 / 6 ∧ G 1 1 = 1 / 3 := by
  intro k G
  have hk0 : k 0 = 0 := clampedUniformKnot_of_le 1 1 0 1 (by decide)
  have hk1 : k 1 = 0 := clampedUniformKnot_of_le 1 1 0 1 le_rfl
  have hk2 : k 2 = 1 := clampedUniformKnot_of_ge le_rfl 0 1 le_rfl
  have hk3 : k 3 = 1 := clampedUniformKnot_of_ge le_rfl 0 1 (by decide)
  have hb0 (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : clampedBasis k 1 1 0 x = 1 - x := by
    rw [clampedBasis_eq_basis_of_lt k 1 1 0 (by rw [hk2]; exact hx.2), basis_succ_apply,
      basis_zero_apply, basis_zero_apply, hk0, hk1, hk2]; simp [hx.1.le, hx.2]
  have hb1 (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : clampedBasis k 1 1 1 x = x := by
    rw [clampedBasis_eq_basis_of_lt k 1 1 1 (by rw [hk2]; exact hx.2), basis_succ_apply,
      basis_zero_apply, basis_zero_apply, hk1, hk2, hk3]; simp [hx.1.le, hx.2]
  refine ⟨(eigenvalues_gramMatrix_clampedUniformKnot (n := 1) (p := 1) le_rfl zero_lt_one).1,
    ?_, ?_, ?_⟩
  · dsimp only [G]; rw [gramMatrix_apply, intervalIntegral_congr_Ioo zero_le_one
      (g := fun x ↦ (1 : ℝ) - 2 * x + x ^ 2) fun x hx ↦ by
        simp only [Fin.val_zero]; rw [hb0 x hx]; ring,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      integral_id, integral_pow]; norm_num
  · dsimp only [G]; rw [gramMatrix_apply, intervalIntegral_congr_Ioo zero_le_one
      (g := fun x ↦ x - x ^ 2) fun x hx ↦ by
        simp only [Fin.val_zero, Fin.val_one]; rw [hb0 x hx, hb1 x hx]; ring,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id, integral_pow]; norm_num
  · dsimp only [G]; rw [gramMatrix_apply, intervalIntegral_congr_Ioo zero_le_one
      (g := fun x ↦ x ^ 2) fun x hx ↦ by simp only [Fin.val_one]; rw [hb1 x hx]; ring,
      integral_pow]; norm_num

/-- **Sharpness witness (collapsed support)**: on `k = (0, 0, 0, 1, 1, ...)`, `p = 1`, `n = 2`,
the Gram matrix is `PosSemidef` with `G 0 0 = 0` and fails `PosDef`. -/
theorem exists_repeated_knot_gramMatrix_not_posDef :
    ∃ (k : ℕ → ℝ), Monotone k ∧ k 1 = 0 ∧ k 3 = 1 ∧
      (gramMatrix 0 1 (fun i : Fin 3 ↦ clampedBasis k 1 2 i.val)).PosSemidef ∧
      ¬ (gramMatrix 0 1 (fun i : Fin 3 ↦ clampedBasis k 1 2 i.val)).PosDef := by
  let k : ℕ → ℝ := fun j ↦ if j ≤ 2 then 0 else 1
  have hk : Monotone k := fun _ _ _ ↦ by
    dsimp [k]; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  refine ⟨k, hk, by simp [k], by simp [k], gramMatrix_clampedBasis_posSemidef hk 1 2 zero_le_one,
    not_posDef_of_diag_zero (i := 0) ?_⟩
  rw [gramMatrix_apply, intervalIntegral_congr_Ioo zero_le_one (g := fun _ ↦ (0 : ℝ))
      fun x hx ↦ by
        simp only [Fin.val_zero]; have hlt : x < k 3 := by simpa [k] using hx.2
        rw [clampedBasis_eq_basis_of_lt k 1 2 0 hlt,
          basis_eq_zero_of_eq hk (show k 0 = k (0 + 1 + 1) by simp [k]) x, zero_mul],
    intervalIntegral.integral_zero]

/-- **Sharpness witness (degenerate probability measure)**: under `Measure.dirac (0 : ℝ)`, the
weighted Gram matrix of the linear hat basis is `PosSemidef` with `G 1 1 = 0`, not `PosDef`. -/
theorem exists_dirac_weightedGramMatrix_not_posDef :
    let k := clampedUniformKnot 1 1 0 1
    let μ : Measure ℝ := Measure.dirac 0
    IsProbabilityMeasure μ ∧
      (weightedGramMatrix μ (fun i : Fin 2 ↦ clampedBasis k 1 1 i.val)).PosSemidef ∧
      ¬ (weightedGramMatrix μ (fun i : Fin 2 ↦ clampedBasis k 1 1 i.val)).PosDef := by
  intro k μ
  have hint (i j : Fin 2) :
      Integrable (fun x ↦ clampedBasis k 1 1 i.val x * clampedBasis k 1 1 j.val x) μ :=
    integrable_dirac eNorm_lt_top
  refine ⟨Measure.dirac.isProbabilityMeasure, weightedGramMatrix_posSemidef hint,
    not_posDef_of_diag_zero (i := 1) ?_⟩
  have hk1 : k 1 = 0 := clampedUniformKnot_of_le 1 1 0 1 le_rfl
  have hk2 : k 2 = 1 := clampedUniformKnot_of_ge le_rfl 0 1 le_rfl
  have hk3 : k 3 = 1 := clampedUniformKnot_of_ge le_rfl 0 1 (by decide)
  have h1_zero : clampedBasis k 1 1 1 0 = 0 := by
    rw [clampedBasis_eq_basis_of_lt k 1 1 1 (by rw [hk2]; norm_num), basis_succ_apply,
      basis_zero_apply, basis_zero_apply, hk1, hk2, hk3]; norm_num
  rw [weightedGramMatrix_apply, integral_dirac]; simp [h1_zero]

end BSpline
