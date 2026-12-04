module

public import PaperLib.Analysis.Fourier.HeisenbergFourier.LadderOperator
public import PaperLib.Analysis.HomogeneousHardy.Polynomial

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Homogeneous Bargmann Taylor Remainder Bounds

This module establishes the Fréchet differentiability of the Bargmann–Fock representation rays
$s \mapsto \Pi_\lambda(s z, 0) F_{\alpha, |\lambda|}$, constructs the homogeneous degree-$\le J$
Bargmann Taylor vector $T_{J, \lambda}(z, t) F_{\alpha, |\lambda|}$, and proves that its matrix
coefficients belong to $\mathcal{P}_J(\mathbb{H}^n)$ and satisfy the homogeneous remainder bound
$\|\Pi_\lambda(z, t) F_{\alpha, |\lambda|} - T_{J, \lambda}(z, t) F_{\alpha, |\lambda|}\| \le
C(n, J) ((2|\alpha| + n)|\lambda|)^{(J + 1)/2} (\|z\|^4 + 4 t^2)^{(J + 1)/4}$.

## Main declarations

- `PaperLib.CRHeisenberg.hasDerivAt_bargmannRep_ray_basis`,
  `PaperLib.CRHeisenberg.hasDerivAt_bargmannRep_ray_of_mem`,
  `PaperLib.CRHeisenberg.contDiff_bargmannRep_ray_basis`,
  `PaperLib.CRHeisenberg.norm_bargmannRep_horiz_sub_sum_le`:
  differentiation of horizontal Bargmann–Fock rays against `bargmannGeneratorOn` and Banach-valued
  Taylor remainder estimates.
- `PaperLib.CRHeisenberg.bargmannTaylorVec`, `PaperLib.CRHeisenberg.bargmannTaylorVec_mem`,
  `PaperLib.CRHeisenberg.inner_bargmannTaylorVec_mem_homogPolySubmodule`,
  `PaperLib.CRHeisenberg.inner_left_bargmannTaylorVec_mem_homogPolySubmodule`:
  homogeneous Taylor polynomial vector $T_{J, \lambda}(z, t) F_{\alpha, |\lambda|}$ and polynomial
  membership of its matrix coefficients in `homogPolySubmodule n J`.
- `PaperLib.CRHeisenberg.bargmannTaylorConst`, `PaperLib.CRHeisenberg.bargmannTaylorConst_pos`,
  `PaperLib.CRHeisenberg.norm_bargmannRep_sub_bargmannTaylorVec_le`:
  the explicit homogeneous Taylor remainder bound on `bargmannSpace lam n`.
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal

namespace PaperLib.CRHeisenberg

/-! ### 1. Differentiation of Horizontal Bargmann–Fock Rays -/

section RayDifferentiation

private lemma integrable_pow_mul_exp_gaussianPlanarMeasure' {α : ℝ} (hα : 0 < α) (k : ℕ)
    (c : ℝ) :
    Integrable (fun w : ℂ ↦ (‖w‖ + 1) ^ k * Real.exp (c * ‖w‖)) (gaussianPlanarMeasure α) := by
  have hbase : Integrable (fun w : ℂ ↦ ((k.factorial : ℝ) * Real.exp 1) * Real.exp ((1 + c) * ‖w‖))
      (gaussianPlanarMeasure α) := by
    have hhalf : (0 : ℝ) < α / 2 := half_pos hα
    have hg : Integrable
        (fun w : ℂ ↦ ((α / 2) / Real.pi) * Real.exp (-(α / 2) * ‖w‖ ^ 2)) volume := by
      simpa using (integrable_gaussianPlanarMeasure_iff hhalf.le).mp
        (integrable_norm_pow_gaussianPlanarMeasure hhalf 0)
    rw [integrable_gaussianPlanarMeasure_iff hα.le]
    refine (hg.const_mul (((k.factorial : ℝ) * Real.exp 1) *
        (2 * Real.exp ((1 + c) ^ 2 / (2 * α))))).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
    rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    have hsq : (1 + c) * ‖w‖ ≤ (α / 2) * ‖w‖ ^ 2 + (1 + c) ^ 2 / (2 * α) := by
      have hnn : 0 ≤ (α * ‖w‖ - (1 + c)) ^ 2 := sq_nonneg _
      have hmul : 2 * α * ((1 + c) * ‖w‖) ≤
          2 * α * ((α / 2) * ‖w‖ ^ 2 + (1 + c) ^ 2 / (2 * α)) := by
        have h2α : 2 * α ≠ 0 := by positivity
        calc 2 * α * ((1 + c) * ‖w‖)
            ≤ 2 * α * ((1 + c) * ‖w‖) + (α * ‖w‖ - (1 + c)) ^ 2 := by linarith
          _ = α ^ 2 * ‖w‖ ^ 2 + (1 + c) ^ 2 := by ring
          _ = 2 * α * ((α / 2) * ‖w‖ ^ 2 + (1 + c) ^ 2 / (2 * α)) := by field_simp [h2α]
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hexp_le : Real.exp (-α * ‖w‖ ^ 2) * Real.exp ((1 + c) * ‖w‖) ≤
        Real.exp ((1 + c) ^ 2 / (2 * α)) * Real.exp (-(α / 2) * ‖w‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc (α / Real.pi) * Real.exp (-α * ‖w‖ ^ 2) *
          (((k.factorial : ℝ) * Real.exp 1) * Real.exp ((1 + c) * ‖w‖))
        = ((k.factorial : ℝ) * Real.exp 1) *
            ((α / Real.pi) * (Real.exp (-α * ‖w‖ ^ 2) * Real.exp ((1 + c) * ‖w‖))) := by ring
      _ ≤ ((k.factorial : ℝ) * Real.exp 1) *
            ((α / Real.pi) *
              (Real.exp ((1 + c) ^ 2 / (2 * α)) * Real.exp (-(α / 2) * ‖w‖ ^ 2))) := by
          gcongr
      _ = ((k.factorial : ℝ) * Real.exp 1) * (2 * Real.exp ((1 + c) ^ 2 / (2 * α))) *
            ((α / 2 / Real.pi) * Real.exp (-(α / 2) * ‖w‖ ^ 2)) := by ring
  refine hbase.mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (‖w‖ + 1) ^ k / (k.factorial : ℝ) ≤ Real.exp (‖w‖ + 1) :=
    Real.pow_div_factorial_le_exp (‖w‖ + 1) (by positivity) k
  have hpow' : (‖w‖ + 1) ^ k ≤ (k.factorial : ℝ) * Real.exp 1 * Real.exp ‖w‖ := by
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc (‖w‖ + 1) ^ k ≤ Real.exp (‖w‖ + 1) * k.factorial := (div_le_iff₀ hfac).mp hpow
      _ = (k.factorial : ℝ) * Real.exp 1 * Real.exp ‖w‖ := by rw [Real.exp_add]; ring
  calc (‖w‖ + 1) ^ k * Real.exp (c * ‖w‖)
      ≤ ((k.factorial : ℝ) * Real.exp 1 * Real.exp ‖w‖) * Real.exp (c * ‖w‖) :=
        mul_le_mul_of_nonneg_right hpow' (by positivity)
    _ = ((k.factorial : ℝ) * Real.exp 1) * Real.exp ((1 + c) * ‖w‖) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

private noncomputable def weylMonomialCurve (a : ℝ) {n : ℕ} (u ζ : Fin n → ℂ) (α : Fin n → ℕ)
    (s : ℝ) : ℂ :=
  (∏ j : Fin n, (ζ j - (s : ℂ) * u j) ^ α j) *
    Complex.exp ((a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) * (s : ℂ) -
      ((a / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)

private noncomputable def weylMonomialCurveDeriv (a : ℝ) {n : ℕ} (u ζ : Fin n → ℂ)
    (α : Fin n → ℕ) (h : ℝ) : ℂ :=
  (∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, (ζ j - (h : ℂ) * u j) ^ α j) *
      (-(if α k = 0 then 0 else (α k : ℂ) * (ζ k - (h : ℂ) * u k) ^ (α k - 1)) * u k)) *
    Complex.exp ((a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) * (h : ℂ) -
      ((a / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ) ^ 2) +
    (∏ j : Fin n, (ζ j - (h : ℂ) * u j) ^ α j) *
      (Complex.exp ((a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) * (h : ℂ) -
        ((a / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ) ^ 2) *
        ((a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) -
          (a : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ)))

private lemma hasDerivAt_weylMonomialCurve {a : ℝ} {n : ℕ} (u ζ : Fin n → ℂ) (α : Fin n → ℕ)
    (h : ℝ) :
    HasDerivAt (weylMonomialCurve a u ζ α) (weylMonomialCurveDeriv a u ζ α h) h := by
  unfold weylMonomialCurve weylMonomialCurveDeriv
  have hcast : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) h := Complex.ofRealCLM.hasDerivAt
  have hfactor : ∀ k : Fin n,
      HasDerivAt (fun s : ℝ ↦ (ζ k - (s : ℂ) * u k) ^ α k)
        (-(if α k = 0 then 0 else (α k : ℂ) * (ζ k - (h : ℂ) * u k) ^ (α k - 1)) * u k) h := by
    intro k
    have hlin : HasDerivAt (fun s : ℝ ↦ ζ k - (s : ℂ) * u k) (-u k) h := by
      convert (hasDerivAt_const h (ζ k)).sub (hcast.mul_const (u k)) using 1
      ring
    rcases Nat.eq_zero_or_pos (α k) with hk0 | hk_pos
    · simp only [hk0, pow_zero, ↓reduceIte, neg_zero, zero_mul]
      exact hasDerivAt_const h 1
    · have hk_ne : α k ≠ 0 := hk_pos.ne'
      have hp := hlin.pow (α k)
      convert hp using 1
      simp only [hk_ne, ↓reduceIte]
      ring
  have hprod : HasDerivAt (fun s : ℝ ↦ ∏ j : Fin n, (ζ j - (s : ℂ) * u j) ^ α j)
      (∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, (ζ j - (h : ℂ) * u j) ^ α j) *
        (-(if α k = 0 then 0 else (α k : ℂ) * (ζ k - (h : ℂ) * u k) ^ (α k - 1)) * u k)) h := by
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ) (fun k _ ↦ hfactor k)
  have hexp_arg : HasDerivAt (fun s : ℝ ↦
      (a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) * (s : ℂ) -
        ((a / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)
      ((a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) -
        (a : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ)) h := by
    have h1 := hcast.const_mul ((a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j))
    have h2 := (hcast.pow 2).const_mul (((a / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ))
    refine (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · dsimp
    · push_cast; ring
  exact hprod.mul hexp_arg.cexp

private lemma norm_weylMonomialCurveDeriv_le {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (u ζ : Fin n → ℂ)
    (α : Fin n → ℕ) {h : ℝ} (hh : |h| ≤ 1) :
    ‖weylMonomialCurveDeriv a u ζ α h‖ ≤
      ((∑ k : Fin n, ((α k : ℝ) * ‖u‖ + a * ‖u‖ + a * ‖u‖ ^ 2)) *
        (∏ j : Fin n, (‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1))) *
        ∏ j : Fin n, Real.exp (a * ‖u‖ * ‖ζ j‖) := by
  have hu_le : ∀ j : Fin n, ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u
  have hshift_le : ∀ j : Fin n, ‖ζ j - (h : ℂ) * u j‖ ≤ ‖ζ j‖ + ‖u‖ + 1 := fun j ↦ by
    have hmul : ‖(h : ℂ) * u j‖ ≤ ‖u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |h| * ‖u j‖ ≤ 1 * ‖u‖ := mul_le_mul hh (hu_le j) (norm_nonneg _) zero_le_one
        _ = ‖u‖ := one_mul _
    calc ‖ζ j - (h : ℂ) * u j‖ ≤ ‖ζ j‖ + ‖(h : ℂ) * u j‖ := norm_sub_le _ _
      _ ≤ ‖ζ j‖ + ‖u‖ := by gcongr
      _ ≤ ‖ζ j‖ + ‖u‖ + 1 := by linarith
  have hbase_ge1 : ∀ j : Fin n, 1 ≤ ‖ζ j‖ + ‖u‖ + 1 :=
    fun j ↦ by linarith [norm_nonneg (ζ j), norm_nonneg u]
  have hexp_le : ‖Complex.exp ((a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) * (h : ℂ) -
        ((a / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ) ^ 2)‖ ≤
      ∏ j : Fin n, Real.exp (a * ‖u‖ * ‖ζ j‖) := by
    rw [Complex.norm_exp, ← Real.exp_sum, Real.exp_le_exp]
    have hre1 : ((a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) * (h : ℂ)).re ≤
        ∑ j : Fin n, a * ‖u‖ * ‖ζ j‖ := by
      calc ((a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) * (h : ℂ)).re
          ≤ ‖(a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) * (h : ℂ)‖ := Complex.re_le_norm _
        _ = a * ‖∑ j : Fin n, conj (u j) * ζ j‖ * |h| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, Complex.norm_real,
              Real.norm_eq_abs]
        _ ≤ a * (∑ j : Fin n, ‖conj (u j) * ζ j‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha) hh (abs_nonneg h)
              (by positivity)
        _ = ∑ j : Fin n, a * ‖u j‖ * ‖ζ j‖ := by
            rw [mul_one, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_conj, mul_assoc]
        _ ≤ ∑ j : Fin n, a * ‖u‖ * ‖ζ j‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu_le j) ha)
              (norm_nonneg _)
    have hre2 : 0 ≤ (((a / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ) ^ 2).re := by
      have hc : ((a / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ) ^ 2 =
          (((a / 2) * (∑ j : Fin n, ‖u j‖ ^ 2) * h ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.ofReal_re]
      exact mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (sq_nonneg h)
    rw [Complex.sub_re]
    linarith
  set P : ℝ := ∏ j : Fin n, (‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1)
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hterm1 : ‖∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, (ζ j - (h : ℂ) * u j) ^ α j) *
        (-(if α k = 0 then 0 else (α k : ℂ) * (ζ k - (h : ℂ) * u k) ^ (α k - 1)) * u k)‖ ≤
      (∑ k : Fin n, (α k : ℝ) * ‖u‖) * P := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_neg]
    have herase : ‖∏ j ∈ Finset.univ.erase k, (ζ j - (h : ℂ) * u j) ^ α j‖ ≤
        ∏ j ∈ Finset.univ.erase k, (‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1) := by
      rw [norm_prod]
      gcongr with j
      rw [norm_pow]
      calc ‖ζ j - (h : ℂ) * u j‖ ^ α j
          ≤ (‖ζ j‖ + ‖u‖ + 1) ^ α j := pow_le_pow_left₀ (norm_nonneg _) (hshift_le j) _
        _ ≤ (‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1) :=
            pow_le_pow_right₀ (hbase_ge1 j) (Nat.le_succ _)
    have hk_pow : ‖if α k = 0 then (0 : ℂ) else (α k : ℂ) * (ζ k - (h : ℂ) * u k) ^ (α k - 1)‖ *
          ‖u k‖ ≤
        ((α k : ℝ) * ‖u‖) * (‖ζ k‖ + ‖u‖ + 1) ^ (α k + 1) := by
      split_ifs with hk0
      · simp [hk0]
      · rw [norm_mul, Complex.norm_natCast, norm_pow]
        have h1 : ‖ζ k - (h : ℂ) * u k‖ ^ (α k - 1) ≤ (‖ζ k‖ + ‖u‖ + 1) ^ (α k + 1) :=
          (pow_le_pow_left₀ (norm_nonneg _) (hshift_le k) _).trans
            (pow_le_pow_right₀ (hbase_ge1 k) (by omega))
        calc (α k : ℝ) * ‖ζ k - (h : ℂ) * u k‖ ^ (α k - 1) * ‖u k‖
            = ((α k : ℝ) * ‖u k‖) * ‖ζ k - (h : ℂ) * u k‖ ^ (α k - 1) := by ring
          _ ≤ ((α k : ℝ) * ‖u‖) * (‖ζ k‖ + ‖u‖ + 1) ^ (α k + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hu_le k) (Nat.cast_nonneg _)) h1
                (by positivity) (by positivity)
    have hP_split : P = (∏ j ∈ Finset.univ.erase k, (‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1)) *
        (‖ζ k‖ + ‖u‖ + 1) ^ (α k + 1) := by
      dsimp [P]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1))
        (Finset.mem_univ k), mul_comm]
    calc ‖∏ j ∈ Finset.univ.erase k, (ζ j - (h : ℂ) * u j) ^ α j‖ *
          (‖if α k = 0 then (0 : ℂ) else (α k : ℂ) * (ζ k - (h : ℂ) * u k) ^ (α k - 1)‖ * ‖u k‖)
        ≤ (∏ j ∈ Finset.univ.erase k, (‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1)) *
            (((α k : ℝ) * ‖u‖) * (‖ζ k‖ + ‖u‖ + 1) ^ (α k + 1)) :=
          mul_le_mul herase hk_pow (by positivity)
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = (α k : ℝ) * ‖u‖ * P := by rw [hP_split]; ring
  have hterm2 : ‖∏ j : Fin n, (ζ j - (h : ℂ) * u j) ^ α j‖ *
        ‖(a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) -
          (a : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ)‖ ≤
      (∑ k : Fin n, (a * ‖u‖ + a * ‖u‖ ^ 2)) * P := by
    rw [Finset.sum_mul]
    have hlin : ‖(a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) -
          (a : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ)‖ ≤
        ∑ k : Fin n, (a * ‖u‖ * ‖ζ k‖ + a * ‖u‖ ^ 2) := by
      have h1 : ‖(a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j)‖ ≤
          ∑ k : Fin n, a * ‖u‖ * ‖ζ k‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, Complex.norm_conj, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu_le k) ha) (norm_nonneg _)
      have h2 : ‖(a : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ)‖ ≤
          ∑ _k : Fin n, a * ‖u‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Complex.norm_real,
          Real.norm_eq_abs]
        calc a * (∑ j : Fin n, ‖u j‖ ^ 2) * |h|
            ≤ a * (∑ j : Fin n, ‖u‖ ^ 2) * 1 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hu_le j) 2) ha)
                hh (abs_nonneg _) (by positivity)
          _ = ∑ _k : Fin n, a * ‖u‖ ^ 2 := by rw [mul_one, Finset.mul_sum]
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq Finset.sum_add_distrib.symm)
    calc ‖∏ j : Fin n, (ζ j - (h : ℂ) * u j) ^ α j‖ *
          ‖(a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) -
            (a : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ)‖
        ≤ ‖∏ j : Fin n, (ζ j - (h : ℂ) * u j) ^ α j‖ *
            ∑ k : Fin n, (a * ‖u‖ * ‖ζ k‖ + a * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlin (norm_nonneg _)
      _ = ∑ k : Fin n, ‖∏ j : Fin n, (ζ j - (h : ℂ) * u j) ^ α j‖ *
            (a * ‖u‖ * ‖ζ k‖ + a * ‖u‖ ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin n, (a * ‖u‖ + a * ‖u‖ ^ 2) * P := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hprod_k : ‖∏ j : Fin n, (ζ j - (h : ℂ) * u j) ^ α j‖ * (‖ζ k‖ + 1) ≤ P := by
            dsimp [P]
            rw [norm_prod,
              ← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖(ζ j - (h : ℂ) * u j) ^ α j‖)
                (Finset.mem_univ k),
              ← Finset.mul_prod_erase Finset.univ (fun j ↦ (‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1))
                (Finset.mem_univ k)]
            have hk1 : ‖(ζ k - (h : ℂ) * u k) ^ α k‖ * (‖ζ k‖ + 1) ≤
                (‖ζ k‖ + ‖u‖ + 1) ^ (α k + 1) := by
              rw [norm_pow, pow_succ]
              exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hshift_le k) _)
                (by linarith [norm_nonneg u]) (by positivity) (by positivity)
            have her : (∏ j ∈ Finset.univ.erase k, ‖(ζ j - (h : ℂ) * u j) ^ α j‖) ≤
                ∏ j ∈ Finset.univ.erase k, (‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1) := by
              gcongr with j
              rw [norm_pow]
              exact (pow_le_pow_left₀ (norm_nonneg _) (hshift_le j) _).trans
                (pow_le_pow_right₀ (hbase_ge1 j) (Nat.le_succ _))
            calc (‖(ζ k - (h : ℂ) * u k) ^ α k‖ *
                    ∏ j ∈ Finset.univ.erase k, ‖(ζ j - (h : ℂ) * u j) ^ α j‖) * (‖ζ k‖ + 1)
                = (‖(ζ k - (h : ℂ) * u k) ^ α k‖ * (‖ζ k‖ + 1)) *
                    ∏ j ∈ Finset.univ.erase k, ‖(ζ j - (h : ℂ) * u j) ^ α j‖ := by ring
              _ ≤ (‖ζ k‖ + ‖u‖ + 1) ^ (α k + 1) *
                    ∏ j ∈ Finset.univ.erase k, (‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1) :=
                  mul_le_mul hk1 her (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
          have hlin_k : a * ‖u‖ * ‖ζ k‖ + a * ‖u‖ ^ 2 ≤
              (a * ‖u‖ + a * ‖u‖ ^ 2) * (‖ζ k‖ + 1) := by
            have : 0 ≤ a * ‖u‖ ^ 2 * ‖ζ k‖ + a * ‖u‖ := by positivity
            linarith
          calc ‖∏ j : Fin n, (ζ j - (h : ℂ) * u j) ^ α j‖ * (a * ‖u‖ * ‖ζ k‖ + a * ‖u‖ ^ 2)
              ≤ ‖∏ j : Fin n, (ζ j - (h : ℂ) * u j) ^ α j‖ *
                  ((a * ‖u‖ + a * ‖u‖ ^ 2) * (‖ζ k‖ + 1)) :=
                mul_le_mul_of_nonneg_left hlin_k (norm_nonneg _)
            _ = (a * ‖u‖ + a * ‖u‖ ^ 2) *
                  (‖∏ j : Fin n, (ζ j - (h : ℂ) * u j) ^ α j‖ * (‖ζ k‖ + 1)) := by ring
            _ ≤ (a * ‖u‖ + a * ‖u‖ ^ 2) * P :=
                mul_le_mul_of_nonneg_left hprod_k (by positivity)
  unfold weylMonomialCurveDeriv
  set E := Complex.exp ((a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) * (h : ℂ) -
    ((a / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ) ^ 2)
  calc ‖(∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, (ζ j - (h : ℂ) * u j) ^ α j) *
          (-(if α k = 0 then 0 else (α k : ℂ) * (ζ k - (h : ℂ) * u k) ^ (α k - 1)) * u k)) * E +
        (∏ j : Fin n, (ζ j - (h : ℂ) * u j) ^ α j) *
          (E * ((a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) -
            (a : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ)))‖
      ≤ ‖∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, (ζ j - (h : ℂ) * u j) ^ α j) *
            (-(if α k = 0 then 0 else (α k : ℂ) * (ζ k - (h : ℂ) * u k) ^ (α k - 1)) * u k)‖ * ‖E‖ +
          (‖∏ j : Fin n, (ζ j - (h : ℂ) * u j) ^ α j‖ *
            ‖(a : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) -
              (a : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (h : ℂ)‖) * ‖E‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul]
        exact le_of_eq (by ring)
    _ ≤ ((∑ k : Fin n, (α k : ℝ) * ‖u‖) * P +
          (∑ k : Fin n, (a * ‖u‖ + a * ‖u‖ ^ 2)) * P) * ‖E‖ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hterm1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hterm2 (norm_nonneg _))
    _ ≤ ((∑ k : Fin n, ((α k : ℝ) * ‖u‖ + a * ‖u‖ + a * ‖u‖ ^ 2)) * P) *
          ∏ j : Fin n, Real.exp (a * ‖u‖ * ‖ζ j‖) := by
        have hsum_eq : (∑ k : Fin n, (α k : ℝ) * ‖u‖) * P +
            (∑ k : Fin n, (a * ‖u‖ + a * ‖u‖ ^ 2)) * P =
            (∑ k : Fin n, ((α k : ℝ) * ‖u‖ + a * ‖u‖ + a * ‖u‖ ^ 2)) * P := by
          rw [← add_mul, ← Finset.sum_add_distrib]
          refine congrArg (· * P) (Finset.sum_congr rfl fun k _ ↦ by ring)
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left hexp_le (mul_nonneg
          (Finset.sum_nonneg fun _ _ ↦ by positivity) hP_nn)

private lemma multiBargmann_sum_apply {α : ℝ} [Fact (0 < α)] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MultiBargmannFockSpace α n) (ζ : Fin n → ℂ) :
    (∑ i ∈ s, f i) ζ = ∑ i ∈ s, f i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MultiBargmannFockSpace.zero_apply]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, MultiBargmannFockSpace.add_apply, ih]

/-- Derivative at `s = 0` of the horizontal Bargmann–Fock ray
$s \mapsto \Pi_\lambda(s z, 0) F_{\alpha, |\lambda|}$ on a basis element. -/
theorem hasDerivAt_bargmannRep_ray_basis {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) :
    HasDerivAt (fun s : ℝ ↦ bargmannRep lam n ⟨s • z, 0⟩ (bargmannBasis lam hlam n α))
      (bargmannGeneratorOn lam hlam (∑ k : Fin n, α k) z (bargmannBasis lam hlam n α)) 0 := by
  set a : ℝ := 2 * |lam|
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have : Fact (0 < 2 * |lam|) := ⟨ha_pos⟩
  let u : Fin n → ℂ := fun j ↦ if 0 < lam then -conj (z j) else z j
  let Cα : ℝ := Real.sqrt (a ^ (∑ j, α j) / (∏ j, (α j).factorial : ℝ))
  let G : bargmannSpace lam n :=
    bargmannGeneratorOn lam hlam (∑ k : Fin n, α k) z (bargmannBasis lam hlam n α)
  have hpoint_ray : ∀ (s : ℝ) (ζ : Fin n → ℂ),
      bargmannRep lam n ⟨s • z, 0⟩ (bargmannBasis lam hlam n α) ζ =
        (Cα : ℂ) * weylMonomialCurve a u ζ α s := fun s ζ ↦ by
    rw [bargmannRep_apply hlam]
    have hexp0 : Complex.exp (I * (lam : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
    have hvec : ∀ j : Fin n,
        (if 0 < lam then -conj ((s • z) j) else (s • z) j) = (s : ℂ) * u j := fun j ↦ by
      by_cases hpos : 0 < lam <;> simp [u, hpos, PiLp.smul_apply, Complex.real_smul]
    have hnorm_sq : (∑ j : Fin n, ‖(s • z) j‖ ^ 2) = s ^ 2 * ∑ j : Fin n, ‖u j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hu_norm : ‖u j‖ = ‖z j‖ := by by_cases hpos : 0 < lam <;> simp [u, hpos]
      rw [PiLp.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm]
    have hconj_sum : (∑ j : Fin n,
          conj (if 0 < lam then -conj ((s • z) j) else (s • z) j) * ζ j) =
        (∑ j : Fin n, conj (u j) * ζ j) * (s : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hvec j, map_mul, Complex.conj_ofReal]
      ring
    rw [hexp0, one_mul, bargmannBasis_apply hlam]
    have harg : (ζ - fun j ↦ if 0 < lam then -conj ((s • z) j) else (s • z) j) =
        fun j ↦ ζ j - (s : ℂ) * u j := by
      ext j; rw [Pi.sub_apply, hvec j]
    rw [harg, hconj_sum, hnorm_sq]
    dsimp only [Cα, weylMonomialCurve]
    have ha_eq : (2 * |lam| : ℝ) = a := rfl
    have hhalf_eq : ((|lam| : ℝ) : ℂ) = ((a / 2 : ℝ) : ℂ) := by
      congr 1; dsimp [a]; ring
    rw [ha_eq]
    have hexp_arg :
        ((a : ℝ) : ℂ) * ((∑ j : Fin n, conj (u j) * ζ j) * (s : ℂ)) -
          ((|lam| : ℝ) : ℂ) * ((s ^ 2 * ∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) =
        ((a : ℝ) : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) * (s : ℂ) -
          ((a / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 := by
      rw [hhalf_eq]; push_cast; ring
    rw [hexp_arg, mul_assoc]
  have hpoint_G : ∀ ζ : Fin n → ℂ, G ζ = (Cα : ℂ) * weylMonomialCurveDeriv a u ζ α 0 := fun ζ ↦ by
    dsimp [G]
    rw [bargmannGeneratorOn_def, sum_apply, multiBargmann_sum_apply]
    simp_rw [add_apply, smul_apply, bargmannCreateOn_basis_of_le hlam _ le_rfl,
      bargmannAnnihilateOn_basis_of_le hlam _ le_rfl, MultiBargmannFockSpace.add_apply,
      MultiBargmannFockSpace.smul_apply]
    unfold weylMonomialCurveDeriv
    simp only [Complex.ofReal_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
      Complex.exp_zero, mul_one, one_mul]
    have hprod_split : ∀ k : Fin n, (∏ j : Fin n, ζ j ^ α j) =
        ζ k ^ α k * ∏ j ∈ Finset.univ.erase k, ζ j ^ α j := fun k ↦
      (Finset.mul_prod_erase Finset.univ (fun j ↦ ζ j ^ α j) (Finset.mem_univ k)).symm
    by_cases hpos : 0 < lam
    · have hc_eq : ∀ k : Fin n, bargmannCreateVec lam hlam k α =
          bargmannRaiseBasis lam hlam k α := fun k ↦ by simp [bargmannCreateVec_def, hpos]
      have ha_eq : ∀ k : Fin n, bargmannAnnihilateVec lam hlam k α =
          bargmannLowerBasis lam hlam k α := fun k ↦ by simp [bargmannAnnihilateVec_def, hpos]
      simp_rw [hc_eq, ha_eq, bargmannRaiseBasis_apply hlam, bargmannLowerBasis_apply hlam]
      have hu_eq : ∀ k : Fin n, u k = -conj (z k) := fun k ↦ by simp [u, hpos]
      simp_rw [hu_eq, map_neg, Complex.conj_conj]
      simp only [zero_mul, sub_zero]
      rw [mul_add, Finset.mul_sum, ← mul_assoc, ← mul_assoc, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hprod_split k, pow_succ]
      dsimp [Cα, a]
      ring
    · have hc_eq : ∀ k : Fin n, bargmannCreateVec lam hlam k α =
          bargmannLowerBasis lam hlam k α := fun k ↦ by simp [bargmannCreateVec_def, hpos]
      have ha_eq : ∀ k : Fin n, bargmannAnnihilateVec lam hlam k α =
          bargmannRaiseBasis lam hlam k α := fun k ↦ by simp [bargmannAnnihilateVec_def, hpos]
      simp_rw [hc_eq, ha_eq, bargmannRaiseBasis_apply hlam, bargmannLowerBasis_apply hlam]
      have hu_eq : ∀ k : Fin n, u k = z k := fun k ↦ by simp [u, hpos]
      simp_rw [hu_eq]
      simp only [zero_mul, sub_zero]
      rw [mul_add, Finset.mul_sum, ← mul_assoc, ← mul_assoc, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hprod_split k, pow_succ]
      dsimp [Cα, a]
      ring
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t : ℝ ↦
      ‖t⁻¹ • (bargmannRep lam n ⟨(0 + t) • z, 0⟩ (bargmannBasis lam hlam n α) -
        bargmannRep lam n ⟨(0 : ℝ) • z, 0⟩ (bargmannBasis lam hlam n α)) - G‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    let Kconst : ℝ := ∑ k : Fin n, ((α k : ℝ) * ‖u‖ + a * ‖u‖ + a * ‖u‖ ^ 2)
    let Mfun : (Fin n → ℂ) → ℝ := fun ζ ↦
      (Cα * Kconst) *
        ∏ j : Fin n, ((‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1) * Real.exp (a * ‖u‖ * ‖ζ j‖))
    let bound : (Fin n → ℂ) → ℝ := fun ζ ↦ 4 * (Mfun ζ) ^ 2
    have hbound_int : Integrable bound (gaussianPiMeasure a n) := by
      have hfactor_int : ∀ j : Fin n, Integrable (fun w : ℂ ↦
          ((‖w‖ + ‖u‖ + 1) ^ (2 * (α j + 1))) * Real.exp ((2 * a * ‖u‖) * ‖w‖))
          (gaussianPlanarMeasure a) := fun j ↦ by
        let Cj : ℝ := (‖u‖ + 1) ^ (2 * (α j + 1))
        refine ((integrable_pow_mul_exp_gaussianPlanarMeasure' ha_pos (2 * (α j + 1))
          (2 * a * ‖u‖)).const_mul Cj).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hw : ‖w‖ + ‖u‖ + 1 ≤ (‖u‖ + 1) * (‖w‖ + 1) := by
          nlinarith [norm_nonneg w, norm_nonneg u]
        calc (‖w‖ + ‖u‖ + 1) ^ (2 * (α j + 1)) * Real.exp (2 * a * ‖u‖ * ‖w‖)
            ≤ ((‖u‖ + 1) * (‖w‖ + 1)) ^ (2 * (α j + 1)) * Real.exp (2 * a * ‖u‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw _) (by positivity)
          _ = Cj * ((‖w‖ + 1) ^ (2 * (α j + 1)) * Real.exp (2 * a * ‖u‖ * ‖w‖)) := by
              dsimp [Cj]; rw [mul_pow]; ring
      have hprod_int : Integrable (fun ζ : Fin n → ℂ ↦
          ∏ j : Fin n, ((‖ζ j‖ + ‖u‖ + 1) ^ (2 * (α j + 1))) *
            Real.exp ((2 * a * ‖u‖) * ‖ζ j‖)) (gaussianPiMeasure a n) := by
        rw [gaussianPiMeasure_def]
        exact Integrable.fintype_prod
          (f := fun j (w : ℂ) ↦
            ((‖w‖ + ‖u‖ + 1) ^ (2 * (α j + 1))) * Real.exp ((2 * a * ‖u‖) * ‖w‖))
          hfactor_int
      have hbound_eq : bound = fun ζ ↦ (4 * (Cα * Kconst) ^ 2) *
          ∏ j : Fin n, ((‖ζ j‖ + ‖u‖ + 1) ^ (2 * (α j + 1))) *
            Real.exp ((2 * a * ‖u‖) * ‖ζ j‖) := by
        ext ζ
        dsimp [bound, Mfun]
        rw [mul_pow, ← Finset.prod_pow, ← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [mul_pow, ← pow_mul, mul_comm (α j + 1) 2, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hbound_eq]
      exact hprod_int.const_mul _
    let Fslope : ℝ → (Fin n → ℂ) → ℝ := fun t ζ ↦
      ‖(t⁻¹ • (bargmannRep lam n ⟨(0 + t) • z, 0⟩ (bargmannBasis lam hlam n α) -
        bargmannRep lam n ⟨(0 : ℝ) • z, 0⟩ (bargmannBasis lam hlam n α)) - G) ζ‖ ^ 2
    have h_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (Fslope t) (gaussianPiMeasure a n) :=
      Eventually.of_forall fun t ↦
        (((t⁻¹ • (bargmannRep lam n ⟨(0 + t) • z, 0⟩ (bargmannBasis lam hlam n α) -
          bargmannRep lam n ⟨(0 : ℝ) • z, 0⟩ (bargmannBasis lam hlam n α)) -
          G).continuous.norm.pow 2)).aestronglyMeasurable
    have h_le : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ ζ ∂gaussianPiMeasure a n,
        ‖Fslope t ζ‖ ≤ bound ζ := by
      have hball : Metric.closedBall (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 0 zero_lt_one)
      filter_upwards [hball, self_mem_nhdsWithin] with t ht ht_ne
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
      have ht_ne' : t ≠ 0 := ht_ne
      refine ae_of_all _ fun ζ ↦ ?_
      rw [Real.norm_of_nonneg (by dsimp [Fslope]; positivity)]
      dsimp [Fslope]
      rw [MultiBargmannFockSpace.sub_apply,
        ← Complex.coe_smul (t⁻¹ : ℝ), MultiBargmannFockSpace.smul_apply,
        MultiBargmannFockSpace.sub_apply, zero_add, hpoint_ray t ζ, hpoint_ray 0 ζ, hpoint_G ζ]
      let φ : ℝ → ℂ := fun s ↦ (Cα : ℂ) * weylMonomialCurve a u ζ α s
      let φ' : ℝ → ℂ := fun s ↦ (Cα : ℂ) * weylMonomialCurveDeriv a u ζ α s
      have hφ_deriv : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt φ (φ' s) (Set.Icc (-1) 1) s :=
        fun s _ ↦ ((hasDerivAt_weylMonomialCurve u ζ α s).const_mul (Cα : ℂ)).hasDerivWithinAt
      have hφ'_bound : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖φ' s‖ ≤ Mfun ζ := fun s hs ↦ by
        dsimp [φ', Mfun]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hs_abs : |s| ≤ 1 := abs_le.mpr hs
        calc Cα * ‖weylMonomialCurveDeriv a u ζ α s‖
            ≤ Cα * ((Kconst * ∏ j : Fin n, (‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1)) *
                ∏ j : Fin n, Real.exp (a * ‖u‖ * ‖ζ j‖)) :=
              mul_le_mul_of_nonneg_left (norm_weylMonomialCurveDeriv_le ha_pos.le u ζ α hs_abs)
                (Real.sqrt_nonneg _)
          _ = (Cα * Kconst) *
                ∏ j : Fin n, ((‖ζ j‖ + ‖u‖ + 1) ^ (α j + 1) * Real.exp (a * ‖u‖ * ‖ζ j‖)) := by
              rw [Finset.prod_mul_distrib]; ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ'_bound
        (convex_Icc (-1) 1) (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
        (abs_le.mp ht : t ∈ Set.Icc (-1) 1)
      have hslope_le : ‖t⁻¹ • (φ t - φ 0)‖ ≤ Mfun ζ := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs]
        have hmvt' : ‖φ t - φ 0‖ ≤ Mfun ζ * |t| := by simpa [Real.norm_eq_abs] using hmvt
        calc |t|⁻¹ * ‖φ t - φ 0‖ ≤ |t|⁻¹ * (Mfun ζ * |t|) :=
              mul_le_mul_of_nonneg_left hmvt' (by positivity)
          _ = Mfun ζ := by
              have habs_ne : |t| ≠ 0 := abs_ne_zero.mpr ht_ne'
              field_simp [habs_ne]
      have h0_le : ‖φ' 0‖ ≤ Mfun ζ := hφ'_bound 0 (by norm_num)
      have hsum_le : ‖t⁻¹ • (φ t - φ 0) - φ' 0‖ ≤ 2 * Mfun ζ :=
        (norm_sub_le _ _).trans (by linarith)
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
      dsimp [φ, φ', bound] at hsq_le ⊢
      nlinarith
    have h_lim : ∀ᵐ ζ ∂gaussianPiMeasure a n,
        Tendsto (fun t ↦ Fslope t ζ) (𝓝[≠] 0) (𝓝 0) := by
      refine ae_of_all _ fun ζ ↦ ?_
      have hd : HasDerivAt (fun s : ℝ ↦ (Cα : ℂ) * weylMonomialCurve a u ζ α s)
          ((Cα : ℂ) * weylMonomialCurveDeriv a u ζ α 0) 0 :=
        (hasDerivAt_weylMonomialCurve u ζ α 0).const_mul (Cα : ℂ)
      rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero] at hd
      have hsq_pt := (hd.pow 2)
      simp only [zero_pow (by decide : 2 ≠ 0)] at hsq_pt
      refine hsq_pt.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp [Fslope]
      rw [MultiBargmannFockSpace.sub_apply, ← Complex.coe_smul (t⁻¹ : ℝ),
        MultiBargmannFockSpace.smul_apply, MultiBargmannFockSpace.sub_apply,
        hpoint_ray (0 + t) ζ, hpoint_ray 0 ζ, hpoint_G ζ]
    have hlim := tendsto_integral_filter_of_dominated_convergence bound h_meas h_le hbound_int h_lim
    simp only [integral_zero] at hlim
    refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
    have hsq_norm : ‖t⁻¹ • ((bargmannRep lam n) { horiz := (0 + t) • z, vert := 0 }
        (bargmannBasis lam hlam n α) -
        (bargmannRep lam n) { horiz := (0 : ℝ) • z, vert := 0 }
        (bargmannBasis lam hlam n α)) - G‖ ^ 2 =
          ∫ ζ : Fin n → ℂ, Fslope t ζ ∂gaussianPiMeasure a n :=
      MultiBargmannFockSpace.norm_sq_eq_integral _
    dsimp only
    rw [hsq_norm]
  have hsqrt := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Derivative at `s = 0` of $s \mapsto \Pi_\lambda(s z, 0) F$ for any finite-degree vector
$F \in \mathcal{H}_{|\lambda|}^N$. -/
theorem hasDerivAt_bargmannRep_ray_of_mem {lam : ℝ} (hlam : lam ≠ 0) {n N : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) {F : bargmannSpace lam n}
    (hF : F ∈ bargmannPolySubmodule lam hlam n N) :
    HasDerivAt (fun s : ℝ ↦ bargmannRep lam n ⟨s • z, 0⟩ F)
      (bargmannGeneratorOn lam hlam N z F) 0 := by
  let b := bargmannBasis lam hlam n
  have hF_eq := eq_sum_multiIdxLe_of_mem_bargmannPolySubmodule hlam hF
  have hterm : ∀ α ∈ multiIdxLe n N,
      HasDerivAt (fun s : ℝ ↦ ⟪b α, F⟫_ℂ • bargmannRep lam n ⟨s • z, 0⟩ (b α))
        (⟪b α, F⟫_ℂ • bargmannGeneratorOn lam hlam N z (b α)) 0 := fun α hα ↦ by
    have hα_le := mem_multiIdxLe.mp hα
    have hd := hasDerivAt_bargmannRep_ray_basis hlam z α
    rw [← bargmannGeneratorOn_eq_of_le hlam hα_le z
      (bargmannBasis_mem_bargmannPolySubmodule hlam le_rfl)] at hd
    exact hd.const_smul ⟪b α, F⟫_ℂ
  have hsum := HasDerivAt.sum hterm
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · rw [Finset.sum_apply]
    conv_lhs => rw [hF_eq]
    rw [map_sum]
    simp_rw [map_smul]
    rfl
  · conv_rhs => rw [hF_eq]
    rw [map_sum]
    simp_rw [map_smul]
    rfl

private lemma bargmannRep_horiz_ray_add (lam : ℝ) {n : ℕ} (z : EuclideanSpace ℂ (Fin n))
    (s h : ℝ) :
    bargmannRep lam n ⟨(s + h) • z, 0⟩ =
      (bargmannRep lam n ⟨s • z, 0⟩).comp (bargmannRep lam n ⟨h • z, 0⟩) := by
  change bargmannRep lam n ⟨(s + h) • z, 0⟩ =
    bargmannRep lam n ⟨s • z, 0⟩ * bargmannRep lam n ⟨h • z, 0⟩
  rw [← map_mul]
  congr 1
  ext
  · simp [add_smul]
  · simp only [mul_vert, add_zero, zero_add]
    have him : (inner ℂ (h • z) (s • z)).im = 0 := by
      simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul]
      rw [Complex.mul_im, Complex.ofReal_im,
        show (⟪z, z⟫_ℂ).im = 0 from inner_self_im (𝕜 := ℂ) z, mul_zero, zero_mul, add_zero]
    rw [him, mul_zero]

/-- Derivative at arbitrary `s : ℝ` of
$t \mapsto \Pi_\lambda(t z, 0) (A_\lambda(z)^\ell F_\alpha)$. -/
theorem hasDerivAt_bargmannRep_iter {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) (ℓ : ℕ) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ bargmannRep lam n ⟨t • z, 0⟩ (bargmannGeneratorIter lam hlam z α ℓ))
      (bargmannRep lam n ⟨s • z, 0⟩ (bargmannGeneratorIter lam hlam z α (ℓ + 1))) s := by
  have hd0 := hasDerivAt_bargmannRep_ray_of_mem hlam z
    (bargmannGeneratorIter_mem lam hlam z α ℓ)
  rw [← bargmannGeneratorIter_succ] at hd0
  have hcomp :=
    ((bargmannRep lam n ⟨s • z, 0⟩).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hcomp
  have hshift := hcomp.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
  simp only [one_smul] at hshift
  refine hshift.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp
  have hts : t = s + (t - s) := by ring
  conv_lhs => rw [hts]
  rw [bargmannRep_horiz_ray_add, ContinuousLinearMap.comp_apply]

private lemma contDiff_of_iterated_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {D : ℕ → ℝ → E} (h0 : D 0 = f)
    (hd : ∀ k s, HasDerivAt (D k) (D (k + 1) s) s) :
    ContDiff ℝ ∞ f := by
  suffices ∀ m : ℕ, ∀ k : ℕ, ContDiff ℝ (m : ℕ) (D k) by
    exact h0 ▸ contDiff_infty.mpr fun m ↦ this m 0
  intro m
  induction m with
  | zero =>
      intro k
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s ↦ (hd k s).continuousAt)
  | succ m ih =>
      intro k
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (hd k s).differentiableAt, fun h ↦ by simp at h, ?_⟩
      have hderiv : deriv (D k) = D (k + 1) := funext fun s ↦ (hd k s).deriv
      rw [hderiv]
      exact ih (k + 1)

/-- The horizontal ray $s \mapsto \Pi_\lambda(s z, 0) F_{\alpha, |\lambda|}$ is $C^\infty$ on
$\mathbb{R}$. -/
theorem contDiff_bargmannRep_ray_basis {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ bargmannRep lam n ⟨s • z, 0⟩ (bargmannBasis lam hlam n α)) :=
  contDiff_of_iterated_hasDerivAt (D := fun ℓ s ↦
    bargmannRep lam n ⟨s • z, 0⟩ (bargmannGeneratorIter lam hlam z α ℓ))
    (by simp [bargmannGeneratorIter_zero]) (fun ℓ s ↦ hasDerivAt_bargmannRep_iter hlam z α ℓ s)

/-- Iterated derivative of the horizontal Bargmann–Fock ray on $F_{\alpha, |\lambda|}$. -/
theorem iteratedDeriv_bargmannRep_ray_basis {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) :
    ∀ ℓ : ℕ, iteratedDeriv ℓ
      (fun s : ℝ ↦ bargmannRep lam n ⟨s • z, 0⟩ (bargmannBasis lam hlam n α)) =
      fun s ↦ bargmannRep lam n ⟨s • z, 0⟩ (bargmannGeneratorIter lam hlam z α ℓ)
  | 0 => by simp [bargmannGeneratorIter_zero]
  | ℓ + 1 => by
      rw [iteratedDeriv_succ, iteratedDeriv_bargmannRep_ray_basis hlam z α ℓ]
      exact funext fun s ↦ (hasDerivAt_bargmannRep_iter hlam z α ℓ s).deriv

/-- Horizontal Taylor remainder estimate on `bargmannSpace lam n`:
$\|\Pi_\lambda(z, 0) F_{\alpha, |\lambda|} - \sum_{\ell=0}^m \frac{1}{\ell!} A_\lambda(z)^\ell
F_{\alpha, |\lambda|}\| \le \frac{\|A_\lambda(z)^{m+1} F_{\alpha, |\lambda|}\|}{m!}$. -/
theorem norm_bargmannRep_horiz_sub_sum_le {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) (m : ℕ) :
    ‖bargmannRep lam n ⟨z, 0⟩ (bargmannBasis lam hlam n α) -
        ∑ ℓ ∈ Finset.range (m + 1),
          ((ℓ.factorial : ℝ)⁻¹ : ℂ) • bargmannGeneratorIter lam hlam z α ℓ‖ ≤
      ‖bargmannGeneratorIter lam hlam z α (m + 1)‖ / (m.factorial : ℝ) := by
  let γ : ℝ → bargmannSpace lam n :=
    fun s ↦ bargmannRep lam n ⟨s • z, 0⟩ (bargmannBasis lam hlam n α)
  have hcont : ContDiff ℝ ∞ γ := contDiff_bargmannRep_ray_basis hlam z α
  have hbound : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (m + 1) γ (Set.Icc 0 1) y‖ ≤
        ‖bargmannGeneratorIter lam hlam z α (m + 1)‖ := fun y hy ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hcont.contDiffAt.of_le (by exact_mod_cast le_top)) hy,
      iteratedDeriv_bargmannRep_ray_basis hlam z α (m + 1), norm_bargmannRep_apply]
  have ht := taylor_mean_remainder_bound (n := m)
    (hcont.contDiffOn.of_le (by exact_mod_cast le_top)) (Set.right_mem_Icc.mpr zero_le_one) hbound
  simp only [sub_zero, one_pow, mul_one] at ht
  have hγ1 : γ 1 = bargmannRep lam n ⟨z, 0⟩ (bargmannBasis lam hlam n α) := by
    dsimp [γ]; rw [one_smul]
  have hT : taylorWithinEval γ m (Set.Icc 0 1) 0 1 =
      ∑ ℓ ∈ Finset.range (m + 1),
        ((ℓ.factorial : ℝ)⁻¹ : ℂ) • bargmannGeneratorIter lam hlam z α ℓ := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
    rw [sub_zero, one_pow, mul_one,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hcont.contDiffAt.of_le (by exact_mod_cast le_top)) h0_mem,
      iteratedDeriv_bargmannRep_ray_basis hlam z α ℓ]
    have hp0 : (⟨(0 : ℝ) • z, 0⟩ : CRHeisenberg n) = 1 := by ext <;> simp
    dsimp only
    rw [hp0, map_one, one_apply_eq_self, ← Complex.coe_smul, Complex.ofReal_inv]
  rwa [hγ1, hT] at ht

end RayDifferentiation

/-! ### 2. Homogeneous Bargmann Taylor Vector and Remainder Estimate -/

section HomogeneousTaylor

/-- The homogeneous degree-$\le J$ Bargmann Taylor vector
$T_{J, \lambda}(z, t) F_{\alpha, |\lambda|} =
\sum_{k = 0}^{\lfloor J/2 \rfloor} \sum_{\ell = 0}^{J - 2k}
\frac{(i\lambda t)^k}{k!} \frac{A_\lambda(z)^\ell}{\ell!} F_{\alpha, |\lambda|}$. -/
def bargmannTaylorVec (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (J : ℕ) (p : CRHeisenberg n)
    (α : Fin n → ℕ) : bargmannSpace lam n :=
  ∑ k ∈ Finset.range (J / 2 + 1),
    ∑ ℓ ∈ Finset.range (J - 2 * k + 1),
      ((Complex.I * (lam : ℂ) * (p.vert : ℂ)) ^ k / (k.factorial : ℂ)) •
        (((ℓ.factorial : ℝ)⁻¹ : ℂ) • bargmannGeneratorIter lam hlam p.horiz α ℓ)

/-- Definitional unfolding of `PaperLib.CRHeisenberg.bargmannTaylorVec`. -/
theorem bargmannTaylorVec_def (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (J : ℕ) (p : CRHeisenberg n)
    (α : Fin n → ℕ) :
    bargmannTaylorVec lam hlam J p α =
      ∑ k ∈ Finset.range (J / 2 + 1),
        ∑ ℓ ∈ Finset.range (J - 2 * k + 1),
          ((Complex.I * (lam : ℂ) * (p.vert : ℂ)) ^ k / (k.factorial : ℂ)) •
            (((ℓ.factorial : ℝ)⁻¹ : ℂ) • bargmannGeneratorIter lam hlam p.horiz α ℓ) := by rfl

/-- `bargmannTaylorVec lam hlam J p α` lies in $\mathcal{H}_{|\lambda|}^{|\alpha| + J}$. -/
theorem bargmannTaylorVec_mem {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (J : ℕ) (p : CRHeisenberg n)
    (α : Fin n → ℕ) :
    bargmannTaylorVec lam hlam J p α ∈
      bargmannPolySubmodule lam hlam n ((∑ j : Fin n, α j) + J) := by
  rw [bargmannTaylorVec_def]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun ℓ hℓ ↦ ?_
  have hℓ_le : ℓ ≤ J := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)).trans (Nat.sub_le J (2 * k))
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  exact bargmannPolySubmodule_mono hlam (Nat.add_le_add_left hℓ_le _)
    (bargmannGeneratorIter_mem lam hlam p.horiz α ℓ)

private lemma coord_horiz_mem_homogPolySubmodule {n : ℕ} (k : Fin n) :
    (fun p : CRHeisenberg n ↦ p.horiz k) ∈ homogPolySubmodule n 1 := by
  let K : HomogMultiIndex n := ⟨Pi.single k 1, 0, 0⟩
  have hK : K.homogDegree ≤ 1 := by
    simp [K, HomogMultiIndex.homogDegree_def]
  have heq : (fun p : CRHeisenberg n ↦ p.horiz k) = homogMonomial K := by
    ext p
    rw [homogMonomial_def]
    simp only [K, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hnot; exact (hnot (Finset.mem_univ k)).elim
  rw [heq]
  exact homogMonomial_mem_homogPolySubmodule hK

private lemma coord_conj_horiz_mem_homogPolySubmodule {n : ℕ} (k : Fin n) :
    (fun p : CRHeisenberg n ↦ conj (p.horiz k)) ∈ homogPolySubmodule n 1 := by
  let K : HomogMultiIndex n := ⟨0, Pi.single k 1, 0⟩
  have hK : K.homogDegree ≤ 1 := by
    simp [K, HomogMultiIndex.homogDegree_def]
  have heq : (fun p : CRHeisenberg n ↦ conj (p.horiz k)) = homogMonomial K := by
    ext p
    rw [homogMonomial_def]
    simp only [K, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, mul_one]
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hnot; exact (hnot (Finset.mem_univ k)).elim
  rw [heq]
  exact homogMonomial_mem_homogPolySubmodule hK

private lemma vert_pow_mem_homogPolySubmodule {n : ℕ} (k : ℕ) :
    (fun p : CRHeisenberg n ↦ (p.vert : ℂ) ^ k) ∈ homogPolySubmodule n (2 * k) := by
  let K : HomogMultiIndex n := ⟨0, 0, k⟩
  have hK : K.homogDegree ≤ 2 * k := by
    simp [K, HomogMultiIndex.homogDegree_def]
  have heq : (fun p : CRHeisenberg n ↦ (p.vert : ℂ) ^ k) = homogMonomial K := by
    ext p; simp [K, homogMonomial_def]
  rw [heq]
  exact homogMonomial_mem_homogPolySubmodule hK

private lemma inner_bargmannGeneratorIter_mem_homogPolySubmodule {lam : ℝ} (hlam : lam ≠ 0)
    {n : ℕ} (α : Fin n → ℕ) :
    ∀ (ℓ : ℕ) (v : bargmannSpace lam n),
      (fun p : CRHeisenberg n ↦ ⟪v, bargmannGeneratorIter lam hlam p.horiz α ℓ⟫_ℂ) ∈
        homogPolySubmodule n ℓ
  | 0, v => by
      simpa using const_mem_homogPolySubmodule ⟪v, bargmannBasis lam hlam n α⟫_ℂ 0
  | ℓ + 1, v => by
      let b := bargmannBasis lam hlam n
      let N := (∑ k : Fin n, α k) + ℓ
      have hfn : (fun p : CRHeisenberg n ↦
          ⟪v, bargmannGeneratorIter lam hlam p.horiz α (ℓ + 1)⟫_ℂ) =
          ∑ k : Fin n,
            ((fun p : CRHeisenberg n ↦ (-(p.horiz k)) *
                ∑ β ∈ multiIdxLe n N,
                  ⟪v, bargmannCreateVec lam hlam k β⟫_ℂ *
                    ⟪b β, bargmannGeneratorIter lam hlam p.horiz α ℓ⟫_ℂ) +
              (fun p : CRHeisenberg n ↦ conj (p.horiz k) *
                ∑ β ∈ multiIdxLe n N,
                  ⟪v, bargmannAnnihilateVec lam hlam k β⟫_ℂ *
                    ⟪b β, bargmannGeneratorIter lam hlam p.horiz α ℓ⟫_ℂ)) := by
        ext p
        simp only [Finset.sum_apply, Pi.add_apply]
        rw [bargmannGeneratorIter_succ, bargmannGeneratorOn_def, sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right, inner_smul_right,
          bargmannCreateOn_def, bargmannAnnihilateOn_def, sum_apply, sum_apply, inner_sum,
          inner_sum]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right, mul_comm]
        · congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right, mul_comm]
      rw [hfn]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.add_mem _ ?_ ?_
      · have h1 : (fun p : CRHeisenberg n ↦ -(p.horiz k)) ∈ homogPolySubmodule n 1 := by
          exact Submodule.neg_mem (homogPolySubmodule n 1) (coord_horiz_mem_homogPolySubmodule k)
        have h2 : (fun p : CRHeisenberg n ↦ ∑ β ∈ multiIdxLe n N,
            ⟪v, bargmannCreateVec lam hlam k β⟫_ℂ *
              ⟪b β, bargmannGeneratorIter lam hlam p.horiz α ℓ⟫_ℂ) ∈ homogPolySubmodule n ℓ := by
          have hsum_fn : (fun p : CRHeisenberg n ↦ ∑ β ∈ multiIdxLe n N,
              ⟪v, bargmannCreateVec lam hlam k β⟫_ℂ *
                ⟪b β, bargmannGeneratorIter lam hlam p.horiz α ℓ⟫_ℂ) =
              ∑ β ∈ multiIdxLe n N,
                ⟪v, bargmannCreateVec lam hlam k β⟫_ℂ •
                  (fun p : CRHeisenberg n ↦ ⟪b β, bargmannGeneratorIter lam hlam p.horiz α ℓ⟫_ℂ) :=
            by ext p; simp [Finset.sum_apply]
          rw [hsum_fn]
          exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _
            (inner_bargmannGeneratorIter_mem_homogPolySubmodule hlam α ℓ (b β))
        simpa [Nat.add_comm 1 ℓ] using mul_mem_homogPolySubmodule h1 h2
      · have h1 : (fun p : CRHeisenberg n ↦ conj (p.horiz k)) ∈ homogPolySubmodule n 1 :=
          coord_conj_horiz_mem_homogPolySubmodule k
        have h2 : (fun p : CRHeisenberg n ↦ ∑ β ∈ multiIdxLe n N,
            ⟪v, bargmannAnnihilateVec lam hlam k β⟫_ℂ *
              ⟪b β, bargmannGeneratorIter lam hlam p.horiz α ℓ⟫_ℂ) ∈ homogPolySubmodule n ℓ := by
          have hsum_fn : (fun p : CRHeisenberg n ↦ ∑ β ∈ multiIdxLe n N,
              ⟪v, bargmannAnnihilateVec lam hlam k β⟫_ℂ *
                ⟪b β, bargmannGeneratorIter lam hlam p.horiz α ℓ⟫_ℂ) =
              ∑ β ∈ multiIdxLe n N,
                ⟪v, bargmannAnnihilateVec lam hlam k β⟫_ℂ •
                  (fun p : CRHeisenberg n ↦ ⟪b β, bargmannGeneratorIter lam hlam p.horiz α ℓ⟫_ℂ) :=
            by ext p; simp [Finset.sum_apply]
          rw [hsum_fn]
          exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _
            (inner_bargmannGeneratorIter_mem_homogPolySubmodule hlam α ℓ (b β))
        simpa [Nat.add_comm 1 ℓ] using mul_mem_homogPolySubmodule h1 h2

/-- For every vector $v \in \mathcal{H}_{|\lambda|}$, the matrix coefficient
$p \mapsto \langle v, T_{J, \lambda}(p) F_{\alpha, |\lambda|} \rangle_{\mathbb{C}}$ belongs to
$\mathcal{P}_J(\mathbb{H}^n)$. -/
theorem inner_bargmannTaylorVec_mem_homogPolySubmodule {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (J : ℕ) (α : Fin n → ℕ) (v : bargmannSpace lam n) :
    (fun p : CRHeisenberg n ↦ ⟪v, bargmannTaylorVec lam hlam J p α⟫_ℂ) ∈
      homogPolySubmodule n J := by
  have hfn : (fun p : CRHeisenberg n ↦ ⟪v, bargmannTaylorVec lam hlam J p α⟫_ℂ) =
      ∑ k ∈ Finset.range (J / 2 + 1),
        ∑ ℓ ∈ Finset.range (J - 2 * k + 1),
          (((Complex.I * (lam : ℂ)) ^ k / (k.factorial : ℂ)) * ((ℓ.factorial : ℝ)⁻¹ : ℂ)) •
            (fun p : CRHeisenberg n ↦ (p.vert : ℂ) ^ k *
              ⟪v, bargmannGeneratorIter lam hlam p.horiz α ℓ⟫_ℂ) := by
    ext p
    simp only [bargmannTaylorVec_def, inner_sum, inner_smul_right, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_right_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  rw [hfn]
  refine Submodule.sum_mem _ fun k hk ↦ Submodule.sum_mem _ fun ℓ hℓ ↦ Submodule.smul_mem _ _ ?_
  have hk_le : 2 * k ≤ J := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega
  have hℓ_le : ℓ ≤ J - 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  have hdeg : 2 * k + ℓ ≤ J := by omega
  exact homogPolySubmodule_mono hdeg (mul_mem_homogPolySubmodule
    (vert_pow_mem_homogPolySubmodule k)
    (inner_bargmannGeneratorIter_mem_homogPolySubmodule hlam α ℓ v))

private lemma conj_mem_homogPolySubmodule {n s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) :
    (fun p : CRHeisenberg n ↦ conj (P p)) ∈ homogPolySubmodule n s := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨K, hK, rfl⟩
      let K' : HomogMultiIndex n := ⟨K.anti, K.hol, K.vert⟩
      have hK' : K'.homogDegree ≤ s := by
        rw [HomogMultiIndex.homogDegree_def]
        have hdeg : K.homogDegree ≤ s := hK
        rw [HomogMultiIndex.homogDegree_def] at hdeg
        dsimp [K']; omega
      have heq : (fun p : CRHeisenberg n ↦ conj (homogMonomial K p)) = homogMonomial K' := by
        ext p
        simp only [K', homogMonomial_def, map_mul, map_pow, map_prod, Complex.conj_conj,
          Complex.conj_ofReal]
        ring
      rw [heq]
      exact homogMonomial_mem_homogPolySubmodule hK'
  | zero =>
      have h0 : (fun p : CRHeisenberg n ↦ conj ((0 : CRHeisenberg n → ℂ) p)) = 0 := by ext; simp
      rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
      have hadd : (fun p : CRHeisenberg n ↦ conj ((x + y) p)) =
          (fun p ↦ conj (x p)) + (fun p ↦ conj (y p)) := by ext; simp
      rw [hadd]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
      have hsm : (fun p : CRHeisenberg n ↦ conj ((c • x) p)) =
          conj c • (fun p ↦ conj (x p)) := by ext; simp
      rw [hsm]; exact Submodule.smul_mem _ _ hx

/-- Conjugate-symmetric companion: $p \mapsto \langle T_{J, \lambda}(p) F_{\alpha, |\lambda|},
v \rangle_{\mathbb{C}}$ also belongs to $\mathcal{P}_J(\mathbb{H}^n)$. -/
theorem inner_left_bargmannTaylorVec_mem_homogPolySubmodule {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (J : ℕ) (α : Fin n → ℕ) (v : bargmannSpace lam n) :
    (fun p : CRHeisenberg n ↦ ⟪bargmannTaylorVec lam hlam J p α, v⟫_ℂ) ∈
      homogPolySubmodule n J := by
  have heq : (fun p : CRHeisenberg n ↦ ⟪bargmannTaylorVec lam hlam J p α, v⟫_ℂ) =
      fun p ↦ conj ⟪v, bargmannTaylorVec lam hlam J p α⟫_ℂ := by
    ext p; exact (inner_conj_symm _ _).symm
  rw [heq]
  exact conj_mem_homogPolySubmodule (inner_bargmannTaylorVec_mem_homogPolySubmodule hlam J α v)

private lemma norm_exp_I_mul_sub_sum_le_rpow (x : ℝ) (J : ℕ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ k ∈ Finset.range (J / 2 + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
      2 * |x| ^ (((J + 1 : ℕ) : ℝ) / 2) := by
  have h_taylor_step : ∀ m : ℕ,
      ‖Complex.exp (Complex.I * (x : ℂ)) -
          ∑ k ∈ Finset.range (m + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
        |x| ^ (m + 1) / (m.factorial : ℝ) := fun m ↦ by
    let g : ℝ → ℂ := fun s ↦ Complex.exp (s • (Complex.I * (x : ℂ)))
    let D : ℕ → ℝ → ℂ := fun k s ↦ (Complex.I * (x : ℂ)) ^ k * g s
    have hd : ∀ k s, HasDerivAt (D k) (D (k + 1) s) s := fun k s ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ t • (Complex.I * (x : ℂ)))
          (Complex.I * (x : ℂ)) s := by
        simpa using (hasDerivAt_id s).smul_const (Complex.I * (x : ℂ))
      have hexp := hlin.cexp.const_mul ((Complex.I * (x : ℂ)) ^ k)
      refine hexp.congr_deriv ?_
      dsimp [D, g]; rw [pow_succ]; ring
    have hcont : ContDiff ℝ ∞ g :=
      contDiff_of_iterated_hasDerivAt (D := D) (by ext s; simp [D, g]) hd
    have hiter : ∀ k : ℕ, iteratedDeriv k g = D k := by
      intro k
      induction k with
      | zero => ext s; simp [D, g]
      | succ k ih =>
          rw [iteratedDeriv_succ, ih]
          exact funext fun s ↦ (hd k s).deriv
    have hbound : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin (m + 1) g (Set.Icc 0 1) y‖ ≤ |x| ^ (m + 1) := fun y hy ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hcont.contDiffAt.of_le (by exact_mod_cast le_top)) hy, hiter (m + 1)]
      dsimp [D, g]
      have hg1 : ‖Complex.exp ((y : ℂ) * (Complex.I * (x : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [norm_mul, hg1, mul_one, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    have ht := taylor_mean_remainder_bound (n := m)
      (hcont.contDiffOn.of_le (by exact_mod_cast le_top)) (Set.right_mem_Icc.mpr zero_le_one) hbound
    simp only [sub_zero, one_pow, mul_one] at ht
    have hg1 : g 1 = Complex.exp (Complex.I * (x : ℂ)) := by simp [g]
    have hT : taylorWithinEval g m (Set.Icc 0 1) 0 1 =
        ∑ k ∈ Finset.range (m + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
      rw [sub_zero, one_pow, mul_one,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (hcont.contDiffAt.of_le (by exact_mod_cast le_top)) h0,
        hiter k]
      dsimp [D, g]
      simp [div_eq_inv_mul]
    rwa [hg1, hT] at ht
  set M := J / 2
  have h1 : ‖Complex.exp (Complex.I * (x : ℂ)) -
      ∑ k ∈ Finset.range (M + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
      |x| ^ (M + 1) := by
    have hfac1 : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast M.factorial_pos
    exact (h_taylor_step M).trans (div_le_self (by positivity) hfac1)
  have h2 : ‖Complex.exp (Complex.I * (x : ℂ)) -
      ∑ k ∈ Finset.range (M + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
      2 * |x| ^ M := by
    rcases M with _ | M'
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one]
      have hexp1 : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      calc ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖
          ≤ ‖Complex.exp (Complex.I * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hexp1, norm_one]; norm_num
    · rw [Finset.sum_range_succ, ← sub_sub]
      have hfac1 : (1 : ℝ) ≤ (M'.factorial : ℝ) := by exact_mod_cast M'.factorial_pos
      have hfac2 : (1 : ℝ) ≤ ((M' + 1).factorial : ℝ) := by exact_mod_cast (M' + 1).factorial_pos
      have hprev : ‖Complex.exp (Complex.I * (x : ℂ)) -
          ∑ k ∈ Finset.range (M' + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
          |x| ^ (M' + 1) := (h_taylor_step M').trans (div_le_self (by positivity) hfac1)
      have hlast : ‖(Complex.I * (x : ℂ)) ^ (M' + 1) / ((M' + 1).factorial : ℂ)‖ ≤
          |x| ^ (M' + 1) := by
        rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
        exact div_le_self (by positivity) hfac2
      exact (norm_sub_le _ _).trans ((add_le_add hprev hlast).trans_eq (by ring))
  have hM_le : (M : ℝ) ≤ ((J + 1 : ℕ) : ℝ) / 2 := by
    have hnat : 2 * M ≤ J + 1 := by dsimp [M]; omega
    have hcast : (2 : ℝ) * (M : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hM1_ge : ((J + 1 : ℕ) : ℝ) / 2 ≤ ((M + 1 : ℕ) : ℝ) := by
    have hnat : J + 1 ≤ 2 * (M + 1) := by dsimp [M]; omega
    have hcast : ((J + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  by_cases hx1 : |x| ≤ 1
  · by_cases hx0 : |x| = 0
    · calc _ ≤ |x| ^ (M + 1) := h1
        _ = 0 := by rw [hx0, zero_pow (Nat.succ_ne_zero M)]
        _ ≤ 2 * |x| ^ (((J + 1 : ℕ) : ℝ) / 2) := by positivity
    · have hx_pos : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) (Ne.symm hx0)
      calc _ ≤ |x| ^ (M + 1) := h1
        _ = |x| ^ (((M + 1 : ℕ) : ℝ)) := (Real.rpow_natCast |x| (M + 1)).symm
        _ ≤ |x| ^ (((J + 1 : ℕ) : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hM1_ge
        _ ≤ 2 * |x| ^ (((J + 1 : ℕ) : ℝ) / 2) := by
            linarith [Real.rpow_nonneg (abs_nonneg x) (((J + 1 : ℕ) : ℝ) / 2)]
  · have hx_gt1 : 1 ≤ |x| := le_of_not_ge hx1
    calc _ ≤ 2 * |x| ^ M := h2
      _ = 2 * |x| ^ (M : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ 2 * |x| ^ (((J + 1 : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_gt1 hM_le) (by positivity)

/-- Explicit constant $C(n, J) > 0$ in
`PaperLib.CRHeisenberg.norm_bargmannRep_sub_bargmannTaylorVec_le`. -/
def bargmannTaylorConst (_n J : ℕ) : ℝ :=
  2 + ∑ k ∈ Finset.range (J / 2 + 1),
    (2 * Real.sqrt (2 * ((J - 2 * k + 1 : ℕ) : ℝ) + 1)) ^ (J - 2 * k + 1) /
      ((k.factorial : ℝ) * ((J - 2 * k).factorial : ℝ))

/-- Positivity of `PaperLib.CRHeisenberg.bargmannTaylorConst`. -/
theorem bargmannTaylorConst_pos (n J : ℕ) : 0 < bargmannTaylorConst n J := by
  unfold bargmannTaylorConst
  refine add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun k _ ↦ ?_)
  exact div_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Homogeneous Bargmann Taylor remainder estimate (`\label{thm:hf-taylor-remainder}`, part (3)):
for all $n \ge 1$, $\lambda \neq 0$, $J \in \mathbb{N}$, $p = (z, t) \in \mathbb{H}^n$, and
$\alpha \in \mathbb{N}^n$,
$\|\Pi_\lambda(p) F_{\alpha, |\lambda|} - T_{J, \lambda}(p) F_{\alpha, |\lambda|}\| \le
C(n, J) ((2|\alpha| + n)|\lambda|)^{(J + 1)/2} (\|z\|^4 + 4t^2)^{(J + 1)/4}$. -/
theorem norm_bargmannRep_sub_bargmannTaylorVec_le {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (J : ℕ) (p : CRHeisenberg n) (α : Fin n → ℕ) :
    ‖bargmannRep lam n p (bargmannBasis lam hlam n α) -
        bargmannTaylorVec lam hlam J p α‖ ≤
      bargmannTaylorConst n J *
        (((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (((J + 1 : ℕ) : ℝ) / 2) *
        (‖p.horiz‖ ^ 4 + 4 * p.vert ^ 2) ^ (((J + 1 : ℕ) : ℝ) / 4) := by
  have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
  let b := bargmannBasis lam hlam n
  have hp_split : bargmannRep lam n p (b α) =
      Complex.exp (Complex.I * ((lam * p.vert : ℝ) : ℂ)) •
        bargmannRep lam n ⟨p.horiz, 0⟩ (b α) := by
    ext ζ
    rw [MultiBargmannFockSpace.smul_apply, bargmannRep_apply hlam, bargmannRep_apply hlam]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_mul,
      mul_assoc]
  set B : ℝ := ((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|
  have hB_pos : 0 < B := by
    have hdeg_pos : 0 < 2 * ∑ j : Fin n, α j + n := by omega
    dsimp [B]
    exact mul_pos (Nat.cast_pos.mpr hdeg_pos) (abs_pos.mpr hlam)
  set H4 : ℝ := ‖p.horiz‖ ^ 4 + 4 * p.vert ^ 2
  have hH4_nn : 0 ≤ H4 := by dsimp [H4]; positivity
  set H : ℝ := H4 ^ ((1 : ℝ) / 4)
  have hH_nn : 0 ≤ H := by dsimp [H]; positivity
  have hH_pow4 : H ^ 4 = H4 := by
    dsimp [H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH4_nn]
    norm_num
  have hz_le_H : ‖p.horiz‖ ≤ H := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hH_nn ?_
    rw [hH_pow4]; dsimp [H4]; linarith [sq_nonneg p.vert]
  have ht_le_H2 : |p.vert| ≤ H ^ 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (sq_nonneg H) ?_
    rw [sq_abs, ← pow_mul, show 2 * 2 = 4 by rfl, hH_pow4]
    dsimp [H4]
    nlinarith [pow_nonneg (norm_nonneg p.horiz) 4, sq_nonneg p.vert]
  have hH_rpow : ∀ r : ℝ, 0 ≤ r → H ^ r = H4 ^ (r / 4) := fun r _ ↦ by
    dsimp [H]
    rw [← Real.rpow_mul hH4_nn]
    congr 1; ring
  have hlam_le_B : |lam| ≤ B := by
    dsimp [B]
    have h1 : (1 : ℝ) ≤ ((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) := by exact_mod_cast (by omega)
    calc |lam| = 1 * |lam| := (one_mul _).symm
      _ ≤ ((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  let E_sum : ℂ := ∑ k ∈ Finset.range (J / 2 + 1),
    (Complex.I * ((lam * p.vert : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)
  have hdecomp : bargmannRep lam n p (b α) - bargmannTaylorVec lam hlam J p α =
      (Complex.exp (Complex.I * ((lam * p.vert : ℝ) : ℂ)) - E_sum) •
        bargmannRep lam n ⟨p.horiz, 0⟩ (b α) +
      ∑ k ∈ Finset.range (J / 2 + 1),
        ((Complex.I * (lam : ℂ) * (p.vert : ℂ)) ^ k / (k.factorial : ℂ)) •
          (bargmannRep lam n ⟨p.horiz, 0⟩ (b α) -
            ∑ ℓ ∈ Finset.range (J - 2 * k + 1),
              ((ℓ.factorial : ℝ)⁻¹ : ℂ) • bargmannGeneratorIter lam hlam p.horiz α ℓ) := by
    rw [hp_split, bargmannTaylorVec_def, sub_smul]
    have hE_smul : E_sum • bargmannRep lam n ⟨p.horiz, 0⟩ (b α) =
        ∑ k ∈ Finset.range (J / 2 + 1),
          ((Complex.I * (lam : ℂ) * (p.vert : ℂ)) ^ k / (k.factorial : ℂ)) •
            bargmannRep lam n ⟨p.horiz, 0⟩ (b α) := by
      dsimp [E_sum]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; rw [mul_assoc]
    have hinner_smul : (∑ k ∈ Finset.range (J / 2 + 1),
          ((Complex.I * (lam : ℂ) * (p.vert : ℂ)) ^ k / (k.factorial : ℂ)) •
            ∑ ℓ ∈ Finset.range (J - 2 * k + 1),
              ((ℓ.factorial : ℝ)⁻¹ : ℂ) • bargmannGeneratorIter lam hlam p.horiz α ℓ) =
        ∑ k ∈ Finset.range (J / 2 + 1),
          ∑ ℓ ∈ Finset.range (J - 2 * k + 1),
            ((Complex.I * (lam : ℂ) * (p.vert : ℂ)) ^ k / (k.factorial : ℂ)) •
              (((ℓ.factorial : ℝ)⁻¹ : ℂ) • bargmannGeneratorIter lam hlam p.horiz α ℓ) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.smul_sum
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← hE_smul, hinner_smul]
    abel
  have hpart1 : ‖(Complex.exp (Complex.I * ((lam * p.vert : ℝ) : ℂ)) - E_sum) •
        bargmannRep lam n ⟨p.horiz, 0⟩ (b α)‖ ≤
      2 * B ^ (((J + 1 : ℕ) : ℝ) / 2) * H4 ^ (((J + 1 : ℕ) : ℝ) / 4) := by
    rw [norm_smul, norm_bargmannRep_apply, b.orthonormal.1 α, mul_one]
    have hexp_rem := norm_exp_I_mul_sub_sum_le_rpow (lam * p.vert) J
    have habs_prod : |lam * p.vert| ≤ B * H ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul hlam_le_B ht_le_H2 (abs_nonneg _) hB_pos.le
    have hrpow_prod : |lam * p.vert| ^ (((J + 1 : ℕ) : ℝ) / 2) ≤
        B ^ (((J + 1 : ℕ) : ℝ) / 2) * H4 ^ (((J + 1 : ℕ) : ℝ) / 4) := by
      calc |lam * p.vert| ^ (((J + 1 : ℕ) : ℝ) / 2)
          ≤ (B * H ^ 2) ^ (((J + 1 : ℕ) : ℝ) / 2) :=
            Real.rpow_le_rpow (abs_nonneg _) habs_prod (by positivity)
        _ = B ^ (((J + 1 : ℕ) : ℝ) / 2) * (H ^ 2) ^ (((J + 1 : ℕ) : ℝ) / 2) :=
            Real.mul_rpow hB_pos.le (sq_nonneg H)
        _ = B ^ (((J + 1 : ℕ) : ℝ) / 2) * H ^ ((J + 1 : ℕ) : ℝ) := by
            congr 1
            rw [← Real.rpow_natCast H 2, ← Real.rpow_mul hH_nn]
            congr 1; push_cast; ring
        _ = B ^ (((J + 1 : ℕ) : ℝ) / 2) * H4 ^ (((J + 1 : ℕ) : ℝ) / 4) := by
            rw [hH_rpow _ (by positivity)]
    calc ‖Complex.exp (Complex.I * ((lam * p.vert : ℝ) : ℂ)) - E_sum‖
        ≤ 2 * |lam * p.vert| ^ (((J + 1 : ℕ) : ℝ) / 2) := hexp_rem
      _ ≤ 2 * (B ^ (((J + 1 : ℕ) : ℝ) / 2) * H4 ^ (((J + 1 : ℕ) : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hrpow_prod (by positivity)
      _ = 2 * B ^ (((J + 1 : ℕ) : ℝ) / 2) * H4 ^ (((J + 1 : ℕ) : ℝ) / 4) := by ring
  have hpart2 : ‖∑ k ∈ Finset.range (J / 2 + 1),
        ((Complex.I * (lam : ℂ) * (p.vert : ℂ)) ^ k / (k.factorial : ℂ)) •
          (bargmannRep lam n ⟨p.horiz, 0⟩ (b α) -
            ∑ ℓ ∈ Finset.range (J - 2 * k + 1),
              ((ℓ.factorial : ℝ)⁻¹ : ℂ) • bargmannGeneratorIter lam hlam p.horiz α ℓ)‖ ≤
      (∑ k ∈ Finset.range (J / 2 + 1),
        (2 * Real.sqrt (2 * ((J - 2 * k + 1 : ℕ) : ℝ) + 1)) ^ (J - 2 * k + 1) /
          ((k.factorial : ℝ) * ((J - 2 * k).factorial : ℝ))) *
        B ^ (((J + 1 : ℕ) : ℝ) / 2) * H4 ^ (((J + 1 : ℕ) : ℝ) / 4) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_le : 2 * k ≤ J := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
    set m := J - 2 * k
    have hm_eq : 2 * k + (m + 1) = J + 1 := by omega
    rw [norm_smul]
    have hcoeff : ‖(Complex.I * (lam : ℂ) * (p.vert : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
        (B ^ k * H ^ (2 * k)) / (k.factorial : ℝ) := by
      rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_natCast, mul_pow,
        pow_mul]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hlam_le_B k)
        (pow_le_pow_left₀ (abs_nonneg _) ht_le_H2 k) (by positivity) (by positivity)
    have hrem_m := norm_bargmannRep_horiz_sub_sum_le hlam p.horiz α m
    have hiter_m := norm_bargmannGeneratorIter_le hlam hn p.horiz α (m + 1)
    set Cm : ℝ := (2 * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ (m + 1)
    have hrem_m' : ‖bargmannRep lam n ⟨p.horiz, 0⟩ (b α) -
          ∑ ℓ ∈ Finset.range (m + 1),
            ((ℓ.factorial : ℝ)⁻¹ : ℂ) • bargmannGeneratorIter lam hlam p.horiz α ℓ‖ ≤
        (Cm * B ^ (((m + 1 : ℕ) : ℝ) / 2) * H ^ (m + 1)) / (m.factorial : ℝ) := by
      refine hrem_m.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      refine hiter_m.trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hz_le_H (m + 1)) (by dsimp [Cm]; positivity)
    have hB_comb : B ^ k * B ^ (((m + 1 : ℕ) : ℝ) / 2) = B ^ (((J + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast B k, ← Real.rpow_add hB_pos]
      congr 1
      have hcast : (2 : ℝ) * (k : ℝ) + ((m + 1 : ℕ) : ℝ) = ((J + 1 : ℕ) : ℝ) := by
        exact_mod_cast hm_eq
      linarith
    have hH_comb : H ^ (2 * k) * H ^ (m + 1) = H4 ^ (((J + 1 : ℕ) : ℝ) / 4) := by
      rw [← pow_add, hm_eq, ← Real.rpow_natCast H (J + 1), hH_rpow _ (by positivity)]
    calc ‖(Complex.I * (lam : ℂ) * (p.vert : ℂ)) ^ k / (k.factorial : ℂ)‖ *
          ‖bargmannRep lam n ⟨p.horiz, 0⟩ (b α) -
            ∑ ℓ ∈ Finset.range (m + 1),
              ((ℓ.factorial : ℝ)⁻¹ : ℂ) • bargmannGeneratorIter lam hlam p.horiz α ℓ‖
        ≤ ((B ^ k * H ^ (2 * k)) / (k.factorial : ℝ)) *
            ((Cm * B ^ (((m + 1 : ℕ) : ℝ) / 2) * H ^ (m + 1)) / (m.factorial : ℝ)) :=
          mul_le_mul hcoeff hrem_m' (norm_nonneg _) (by positivity)
      _ = (Cm / ((k.factorial : ℝ) * (m.factorial : ℝ))) *
            (B ^ k * B ^ (((m + 1 : ℕ) : ℝ) / 2)) *
            (H ^ (2 * k) * H ^ (m + 1)) := by ring
      _ = (Cm / ((k.factorial : ℝ) * (m.factorial : ℝ))) *
            B ^ (((J + 1 : ℕ) : ℝ) / 2) * H4 ^ (((J + 1 : ℕ) : ℝ) / 4) := by
          rw [hB_comb, hH_comb]
  rw [hdecomp]
  refine (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq ?_)
  unfold bargmannTaylorConst
  ring

end HomogeneousTaylor

end PaperLib.CRHeisenberg
