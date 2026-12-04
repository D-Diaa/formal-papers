module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.Analysis.Approximation.LegendreProjection

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fourier and Legendre Spectral Approximation

Core approximation and differentiation theory for periodic Fourier and orthogonal Legendre
spectral methods on canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms:

1. Periodic Fourier–Galerkin projection `fourierTrunc`, Sobolev seminorms `fourierSobolevSeminorm`,
   Parseval at `s = 0`, periodic derivative identity, and `fourierTruncation_sobolev_algebraicRate`.
2. Analytic-strip predicate `IsAnalyticInStrip`, Cauchy contour-shift coefficient decay, and
   geometric `L^2` decay `fourierTruncation_analyticStrip_exponentialRate`.
3. `2N × 2N` periodic Fourier pseudospectral differentiation matrix `fourierDiffMatrix`,
   `fourierDiffMatrix_skewHermitian_exactOnTrig`, and `discreteFourierCoeff_aliasing`.
4. Legendre Sturm–Liouville operator `legendreSturmLiouvilleOp`, formal self-adjointness,
   `legendreProjection_sturmLiouville_decay`, odd-order weighted `H^1` decay, and witnesses.
-/

public section

noncomputable section

open scoped ComplexConjugate Matrix Polynomial Real Topology
open MeasureTheory Filter

namespace NumericalAnalysis.SpectralApprox

local instance instSpectralApproxTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Section 1: Periodic Fourier–Galerkin Projection and Sobolev Seminorms -/

/-- Symmetric degree-`N` Fourier–Galerkin truncation on `AddCircle (2 * Real.pi)`. -/
def fourierTrunc (N : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierCoeff f k * fourier k x

/-- Definitional unfolding of `fourierTrunc`. -/
theorem fourierTrunc_def (N : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) :
    fourierTrunc N f = fun x ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierCoeff f k * fourier k x := by
  ext x; simp [fourierTrunc]

/-- Pointwise evaluation of `fourierTrunc`. -/
@[simp] theorem fourierTrunc_apply (N : ℕ) (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) :
    fourierTrunc N f x = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierCoeff f k * fourier k x := by
  simp [fourierTrunc]

/-- Continuity of `fourierTrunc N f`. -/
theorem continuous_fourierTrunc (N : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) :
    Continuous (fourierTrunc N f) := by rw [fourierTrunc_def]; fun_prop

/-- Integrability of `fourierTrunc N f` against `AddCircle.haarAddCircle`. -/
theorem integrable_fourierTrunc (N : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) :
    Integrable (fourierTrunc N f) AddCircle.haarAddCircle :=
  (continuous_fourierTrunc N f).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Fourier coefficients of the symmetric truncation `fourierTrunc N f`. -/
theorem fourierCoeff_fourierTrunc (N : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) (k : ℤ) :
    fourierCoeff (fourierTrunc N f) k = if |k| ≤ (N : ℤ) then fourierCoeff f k else 0 := by
  rw [show fourierTrunc N f =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (fun x ↦ fourierCoeff f m * fourier m x) by
      ext x; simp [Finset.sum_apply], fourierCoeff.sum]
  · simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_Icc, abs_le]
  · exact fun m _ ↦ (continuous_const.mul (fourier m).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Additivity of `fourierTrunc` on integrable functions. -/
theorem fourierTrunc_add (N : ℕ) {f g : AddCircle (2 * Real.pi) → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) (hg : Integrable g AddCircle.haarAddCircle)
    (x : AddCircle (2 * Real.pi)) :
    fourierTrunc N (f + g) x = fourierTrunc N f x + fourierTrunc N g x := by
  simp only [fourierTrunc_apply, fourierCoeff.add hf hg, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `fourierTrunc`. -/
theorem fourierTrunc_smul (N : ℕ) (c : ℂ) (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) : fourierTrunc N (c • f) x = c * fourierTrunc N f x := by
  simp only [fourierTrunc_apply, fourierCoeff.const_smul, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Exactness of `fourierTrunc N` on trigonometric modes with `|k| ≤ N`. -/
theorem fourierTrunc_fourier (N : ℕ) {k : ℤ} (hk : |k| ≤ (N : ℤ)) (x : AddCircle (2 * Real.pi)) :
    fourierTrunc N (fourier k) x = fourier k x := by
  simp only [fourierTrunc_apply, fourierCoeff_fourier, Pi.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp [Finset.mem_Icc, abs_le.mp hk]

/-- Idempotence of the Fourier–Galerkin projection `fourierTrunc N`. -/
theorem fourierTrunc_idempotent (N : ℕ) (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) : fourierTrunc N (fourierTrunc N f) x = fourierTrunc N f x := by
  simp only [fourierTrunc_apply]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [fourierCoeff_fourierTrunc]; simp [abs_le.mpr (Finset.mem_Icc.mp hk)]

/-- Fourier coefficients of the truncation remainder `f - fourierTrunc N f`. -/
theorem fourierCoeff_sub_fourierTrunc (N : ℕ) {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) (k : ℤ) :
    fourierCoeff (f - fourierTrunc N f) k = if (N : ℤ) < |k| then fourierCoeff f k else 0 := by
  rw [show f - fourierTrunc N f = f + (-1 : ℂ) • fourierTrunc N f by ext x; simp [sub_eq_add_neg],
    fourierCoeff.add hf ((integrable_fourierTrunc N f).smul (-1 : ℂ)), Pi.add_apply,
    fourierCoeff.const_smul, fourierCoeff_fourierTrunc, smul_eq_mul]
  split_ifs <;> [omega; ring; ring; omega]

/-- Squared periodic Sobolev `H^s` seminorm defined via Fourier multipliers, with explicit `k = 0`
convention: weight `1` at `(k, s) = (0, 0)`, weight `0` (omitting the zero mode) when `k = 0` and
`s ≠ 0`, and `|k| ^ (2 * s)` for `k ≠ 0`. -/
def fourierSobolevSeminormSq (s : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) : ℝ :=
  ∑' k : ℤ,
    (if k = 0 then (if s = 0 then (1 : ℝ) else 0) else |(k : ℝ)| ^ (2 * s)) *
      ‖fourierCoeff f k‖ ^ 2

/-- Definitional unfolding of `fourierSobolevSeminormSq`. -/
theorem fourierSobolevSeminormSq_def (s : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) :
    fourierSobolevSeminormSq s f =
      ∑' k : ℤ,
        (if k = 0 then (if s = 0 then (1 : ℝ) else 0) else |(k : ℝ)| ^ (2 * s)) *
          ‖fourierCoeff f k‖ ^ 2 := by
  unfold fourierSobolevSeminormSq; rfl

/-- Periodic Sobolev `H^s` seminorm `|f|_{H^s}` on `AddCircle (2 * Real.pi)`. -/
def fourierSobolevSeminorm (s : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) : ℝ :=
  Real.sqrt (fourierSobolevSeminormSq s f)

/-- Definitional unfolding of `fourierSobolevSeminorm`. -/
theorem fourierSobolevSeminorm_def (s : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) :
    fourierSobolevSeminorm s f = Real.sqrt (fourierSobolevSeminormSq s f) := by
  unfold fourierSobolevSeminorm; rfl

/-- Nonnegativity of `fourierSobolevSeminormSq`. -/
theorem fourierSobolevSeminormSq_nonneg (s : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) :
    0 ≤ fourierSobolevSeminormSq s f := by
  rw [fourierSobolevSeminormSq_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _)

/-- Nonnegativity of `fourierSobolevSeminorm`. -/
theorem fourierSobolevSeminorm_nonneg (s : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) :
    0 ≤ fourierSobolevSeminorm s f := Real.sqrt_nonneg _

/-- At `s = 0`, `fourierSobolevSeminormSq 0 f` equals `∑' k, ‖f̂(k)‖^2`. -/
theorem fourierSobolevSeminormSq_zero (f : AddCircle (2 * Real.pi) → ℂ) :
    fourierSobolevSeminormSq 0 f = ∑' k : ℤ, ‖fourierCoeff f k‖ ^ 2 := by
  rw [fourierSobolevSeminormSq_def]; congr 1; ext k; split_ifs <;> simp_all [Real.rpow_zero]

/-- Parseval identity at `s = 0`: `fourierSobolevSeminormSq 0 f = ∫ t, ‖f t‖^2 ∂haarAddCircle`. -/
theorem fourierSobolevSeminormSq_zero_eq_integral {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    fourierSobolevSeminormSq 0 f =
      ∫ t : AddCircle (2 * Real.pi), ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [fourierSobolevSeminormSq_zero]
  have htsum := tsum_sq_fourierCoeff (hf.toLp f)
  simp_rw [fun k ↦ congr_fun (fourierCoeff_congr_ae hf.coeFn_toLp) k] at htsum
  rw [htsum]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht; rw [ht]

/-- Fourier coefficients of a periodic derivative satisfy `ĝ(k) = (i k) f̂(k)`. -/
theorem fourierCoeff_deriv_eq {f g : AddCircle (2 * Real.pi) → ℂ}
    (hfg : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ f (y : AddCircle (2 * Real.pi)))
      (g (x : AddCircle (2 * Real.pi))) x)
    (hg : IntervalIntegrable (fun x : ℝ ↦ g (x : AddCircle (2 * Real.pi)))
      volume 0 (2 * Real.pi)) (k : ℤ) :
    fourierCoeff g k = (Complex.I * (k : ℂ)) * fourierCoeff f k := by
  have hper : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (0 : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_period (2 * Real.pi)
  have hmk0 : ((0 : ℝ) : AddCircle (2 * Real.pi)) = (0 : AddCircle (2 * Real.pi)) :=
    QuotientAddGroup.mk_zero _
  by_cases hk : k = 0
  · subst hk; simp only [Int.cast_zero, mul_zero, zero_mul]
    rw [fourierCoeff_eq_intervalIntegral g 0 0, zero_add]
    simp only [neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hfg x) hg, hper, hmk0,
      sub_self, smul_zero]
  · have hcoeff (h : AddCircle (2 * Real.pi) → ℂ) : fourierCoeff h k =
        fourierCoeffOn Real.two_pi_pos (fun x : ℝ ↦ h (x : AddCircle (2 * Real.pi))) k := by
      rw [fourierCoeff_eq_intervalIntegral h k 0, fourierCoeffOn_eq_integral, zero_add, sub_zero]
    rw [hcoeff g, hcoeff f, fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hk (fun x _ ↦ hfg x) hg,
      hper, hmk0, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    push_cast; field_simp [hpi, hkC, Complex.I_ne_zero]

/-- Sharper algebraic Sobolev truncation rate with factor `(N + 1) ^ (-(s - r))`. -/
theorem fourierTruncation_sobolev_algebraicRate_succ {r s : ℝ} (hrs : r ≤ s) (N : ℕ)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf_int : Integrable f AddCircle.haarAddCircle)
    (hf_sum : Summable fun k : ℤ ↦
      (if k = 0 then (if s = 0 then (1 : ℝ) else 0) else |(k : ℝ)| ^ (2 * s)) *
        ‖fourierCoeff f k‖ ^ 2) :
    fourierSobolevSeminorm r (f - fourierTrunc N f) ≤
      ((N : ℝ) + 1) ^ (-(s - r)) * fourierSobolevSeminorm s f := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let wr : ℤ → ℝ := fun k ↦ if k = 0 then (if r = 0 then (1 : ℝ) else 0) else |(k : ℝ)| ^ (2 * r)
  let ws : ℤ → ℝ := fun k ↦ if k = 0 then (if s = 0 then (1 : ℝ) else 0) else |(k : ℝ)| ^ (2 * s)
  have hwr_nn (k : ℤ) : 0 ≤ wr k := by dsimp only [wr]; split_ifs <;> positivity
  have hws_nn (k : ℤ) : 0 ≤ ws k := by dsimp only [ws]; split_ifs <;> positivity
  have hpw : ∀ k : ℤ, wr k * ‖fourierCoeff (f - fourierTrunc N f) k‖ ^ 2 ≤
      ((N : ℝ) + 1) ^ (-(2 * (s - r))) * (ws k * ‖fourierCoeff f k‖ ^ 2) :=
    fun k ↦ by
      rw [fourierCoeff_sub_fourierTrunc N hf_int k]; split_ifs with hk
      · have hk0 : k ≠ 0 := by intro h; subst h; simp at hk; omega
        have hk1 : (N : ℝ) + 1 ≤ |(k : ℝ)| := by exact_mod_cast (show (N : ℤ) + 1 ≤ |k| by omega)
        simp only [wr, ws, hk0, ↓reduceIte]
        rw [show |(k : ℝ)| ^ (2 * r) = |(k : ℝ)| ^ (-(2 * (s - r))) * |(k : ℝ)| ^ (2 * s) by
          rw [← Real.rpow_add (lt_of_lt_of_le hN1_pos hk1)]; congr 1; ring, mul_assoc]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hN1_pos hk1 (by linarith))
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact mul_nonneg (Real.rpow_nonneg hN1_pos.le _) (mul_nonneg (hws_nn k) (sq_nonneg _))
  have hsq : fourierSobolevSeminormSq r (f - fourierTrunc N f) ≤
      ((N : ℝ) + 1) ^ (-(2 * (s - r))) * fourierSobolevSeminormSq s f := by
    rw [fourierSobolevSeminormSq_def, fourierSobolevSeminormSq_def, ← tsum_mul_left]
    exact (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hwr_nn k) (sq_nonneg _))
      hpw (hf_sum.mul_left _)).tsum_le_tsum hpw (hf_sum.mul_left _)
  rw [fourierSobolevSeminorm_def, fourierSobolevSeminorm_def]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (Real.rpow_nonneg hN1_pos.le _),
    show Real.sqrt (((N : ℝ) + 1) ^ (-(2 * (s - r)))) = ((N : ℝ) + 1) ^ (-(s - r)) by
      rw [show -(2 * (s - r)) = -(s - r) + -(s - r) by ring, Real.rpow_add hN1_pos,
        Real.sqrt_mul_self (Real.rpow_nonneg hN1_pos.le _)]] at hsqrt

/-- Algebraic Sobolev truncation rate for periodic Fourier–Galerkin projection:
for `r ≤ s` and `1 ≤ N`, `|f - P_N f|_{H^r} ≤ N^{-(s - r)} |f|_{H^s}`. -/
theorem fourierTruncation_sobolev_algebraicRate {r s : ℝ} (hrs : r ≤ s)
    {N : ℕ} (hN : 1 ≤ N) {f : AddCircle (2 * Real.pi) → ℂ}
    (hf_int : Integrable f AddCircle.haarAddCircle)
    (hf_sum : Summable fun k : ℤ ↦
      (if k = 0 then (if s = 0 then (1 : ℝ) else 0) else |(k : ℝ)| ^ (2 * s)) *
        ‖fourierCoeff f k‖ ^ 2) :
    fourierSobolevSeminorm r (f - fourierTrunc N f) ≤
      (N : ℝ) ^ (-(s - r)) * fourierSobolevSeminorm s f :=
  (fourierTruncation_sobolev_algebraicRate_succ hrs N hf_int hf_sum).trans
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
      (fourierSobolevSeminorm_nonneg s f))

/-! ### Section 2: Exponential Spectral Decay for Functions Analytic in a Strip -/

/-- Lift of a function `f : ℂ → ℂ` along `ℝ` to `AddCircle (2 * Real.pi)` via `[0, 2π)`. -/
def lift2π (f : ℂ → ℂ) : AddCircle (2 * Real.pi) → ℂ :=
  AddCircle.liftIco (2 * Real.pi) 0 (fun x : ℝ ↦ f (x : ℂ))

/-- Definitional unfolding of `lift2π`. -/
theorem lift2π_def (f : ℂ → ℂ) :
    lift2π f = AddCircle.liftIco (2 * Real.pi) 0 (fun x : ℝ ↦ f (x : ℂ)) := by unfold lift2π; rfl

/-- Predicate that `f : ℂ → ℂ` is `2π`-periodic, holomorphic on `{z | |z.im| < α}` (`α > 0`),
and uniformly bounded by `M ≥ 0` on that strip. -/
def IsAnalyticInStrip (f : ℂ → ℂ) (α M : ℝ) : Prop :=
  0 < α ∧ 0 ≤ M ∧ (∀ z : ℂ, f (z + 2 * Real.pi) = f z) ∧
    DifferentiableOn ℂ f {z : ℂ | |z.im| < α} ∧ (∀ z : ℂ, |z.im| < α → ‖f z‖ ≤ M)

/-- Definitional characterization of `IsAnalyticInStrip`. -/
theorem isAnalyticInStrip_iff (f : ℂ → ℂ) (α M : ℝ) :
    IsAnalyticInStrip f α M ↔ 0 < α ∧ 0 ≤ M ∧ (∀ z : ℂ, f (z + 2 * Real.pi) = f z) ∧
      DifferentiableOn ℂ f {z : ℂ | |z.im| < α} ∧ (∀ z : ℂ, |z.im| < α → ‖f z‖ ≤ M) := Iff.rfl

private lemma periodic_int_shift {f : ℂ → ℂ} (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z)
    (k : ℤ) (z : ℂ) : f (z + (k : ℂ) * (2 * Real.pi)) = f z := by
  refine Int.induction_on k (by simp) (fun n ih ↦ ?_) (fun n ih ↦ ?_)
  · rw [show z + (((n : ℤ) + 1 : ℤ) : ℂ) * (2 * Real.pi) =
      (z + (n : ℂ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hper]; simpa using ih
  · have hstep := hper (z + (-(n : ℂ) - 1) * (2 * Real.pi))
    rw [show z + (-(n : ℂ) - 1) * (2 * Real.pi) + 2 * Real.pi = z + -(n : ℂ) * (2 * Real.pi)
      by ring] at hstep
    simpa [Int.cast_sub, Int.cast_neg, Int.cast_natCast] using hstep.symm.trans (by simpa using ih)

/-- For a `2π`-periodic function `f : ℂ → ℂ`, `lift2π f` agrees with `f` on real arguments. -/
theorem lift2π_coe_eq {f : ℂ → ℂ} (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z) (x : ℝ) :
    lift2π f (x : AddCircle (2 * Real.pi)) = f (x : ℂ) := by
  change f ((AddCircle.equivIco (2 * Real.pi) 0 (x : AddCircle (2 * Real.pi)) : ℝ) : ℂ) = f (x : ℂ)
  set y : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (x : AddCircle (2 * Real.pi)) : ℝ)
  have hcoe : (y : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIco (y := (x : AddCircle (2 * Real.pi)))
  rw [QuotientAddGroup.eq] at hcoe; obtain ⟨k, hk⟩ := hcoe
  have hy : y = x + (-(k : ℝ)) * (2 * Real.pi) := by simp only [zsmul_eq_mul] at hk; linarith
  rw [show (y : ℂ) = (x : ℂ) + (((-k : ℤ) : ℂ)) * (2 * Real.pi) by push_cast [hy]; ring,
    periodic_int_shift hper (-k) (x : ℂ)]

/-- Continuity of `lift2π f` when `f` is `2π`-periodic and holomorphic on a strip. -/
theorem continuous_lift2π_of_isAnalyticInStrip {f : ℂ → ℂ} {α M : ℝ}
    (hf : IsAnalyticInStrip f α M) : Continuous (lift2π f) := by
  rcases hf with ⟨hα, _, hper, hdiff, _⟩
  rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff,
    show (lift2π f ∘ QuotientAddGroup.mk) = fun x : ℝ ↦ f (x : ℂ) from funext (lift2π_coe_eq hper)]
  exact hdiff.continuousOn.comp_continuous Complex.continuous_ofReal (fun x ↦ by simp [hα])

/-- Integral formula for the Fourier coefficients of `lift2π f`. -/
theorem fourierCoeff_lift2π (f : ℂ → ℂ) (k : ℤ) :
    fourierCoeff (lift2π f) k = (1 / (2 * Real.pi)) •
      ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * f (x : ℂ) := by
  rw [lift2π_def, fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]; simp only [zero_add,
    sub_zero]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_coe_apply, smul_eq_mul]; congr 1; congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast; field_simp [hpi]; ring

/-- Cauchy contour-shift coefficient decay: `‖f̂(k)‖ ≤ M exp(-β |k|)` for `0 < β < α`. -/
theorem fourierCoeff_analyticStrip_decay {f : ℂ → ℂ} {α M β : ℝ}
    (hf : IsAnalyticInStrip f α M) (hβ0 : 0 < β) (hβα : β < α) (k : ℤ) :
    ‖fourierCoeff (lift2π f) k‖ ≤ M * Real.exp (-β * |(k : ℝ)|) := by
  rcases hf with ⟨_, hM, hper, hdiff, hbd⟩
  let y : ℝ := if 0 ≤ k then -β else β
  have hy_abs : |y| = β := by dsimp only [y]; split_ifs <;> simp [abs_of_pos hβ0]
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-Complex.I * (k : ℂ) * z) * f z
  have hg_per (z : ℂ) : g (z + 2 * Real.pi) = g z := by
    dsimp only [g]
    rw [hper z, show -Complex.I * (k : ℂ) * (z + 2 * Real.pi) =
        -Complex.I * (k : ℂ) * z + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0
    ((2 * Real.pi : ℝ) + y * Complex.I) (DifferentiableOn.mul
      (((differentiable_const _).mul differentiable_id).cexp.differentiableOn)
      (hdiff.mono fun z hz ↦ by
        simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add] at hz
        refine lt_of_le_of_lt ?_ hβα
        rcases Set.mem_uIcc.mp hz.2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
          exact abs_le.mpr ⟨by linarith [neg_abs_le y, hy_abs], by linarith [le_abs_self y,
            hy_abs]⟩))
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, Complex.ofReal_zero, zero_mul] at hrect
  rw [show (∫ t : ℝ in (0 : ℝ)..y, g ((2 * Real.pi : ℝ) + t * Complex.I)) =
      ∫ t : ℝ in (0 : ℝ)..y, g (t * Complex.I) from intervalIntegral.integral_congr fun t _ ↦ by
        rw [add_comm, Complex.ofReal_mul, Complex.ofReal_ofNat, hg_per],
    add_sub_cancel_right] at hrect
  have hshift : (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g (x : ℂ)) =
      ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g ((x : ℂ) + (y : ℂ) * Complex.I) := sub_eq_zero.mp hrect
  rw [fourierCoeff_lift2π, show (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * f (x : ℂ)) =
      ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g ((x : ℂ) + (y : ℂ) * Complex.I) from hshift,
    norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr Real.two_pi_pos)]
  have hbound : ‖∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (M * Real.exp (-β * |(k : ℝ)|)) * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ by
      dsimp only [g]; rw [norm_mul, Complex.norm_exp,
        show (-Complex.I * (k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)).re = (k : ℝ) * y by
          simp [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im],
        show (k : ℝ) * y = -β * |(k : ℝ)| by
          dsimp only [y]; split_ifs with hk
          · rw [abs_of_nonneg (Int.cast_nonneg hk)]; ring
          · rw [abs_of_neg (Int.cast_lt_zero.mpr (not_le.mp hk))]; ring]
      exact (mul_le_mul_of_nonneg_left (hbd _ (by simp [hy_abs, hβα])) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hbound
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  calc (1 / (2 * Real.pi)) * ‖∫ x in (0 : ℝ)..(2 * Real.pi), g ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (1 / (2 * Real.pi)) * (M * Real.exp (-β * |(k : ℝ)|) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hbound (one_div_pos.mpr Real.two_pi_pos).le
    _ = M * Real.exp (-β * |(k : ℝ)|) := by field_simp [hpi]

private def intEquivNatSumNat : ℕ ⊕ ℕ ≃ ℤ where
  toFun | Sum.inl n => (n : ℤ) | Sum.inr n => -((n + 1 : ℕ) : ℤ)
  invFun | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
  left_inv x := by cases x <;> rfl
  right_inv k := by cases k <;> rfl

private lemma summable_and_tsum_int_tail_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    Summable (fun k : ℤ ↦ if (N : ℤ) < |k| then q ^ k.natAbs else 0) ∧
    (∑' k : ℤ, if (N : ℤ) < |k| then q ^ k.natAbs else 0) = 2 * q ^ (N + 1) * (1 - q)⁻¹ := by
  set F : ℕ ⊕ ℕ → ℝ := fun c ↦
    if (N : ℤ) < |intEquivNatSumNat c| then q ^ (intEquivNatSumNat c).natAbs else 0
  have hF_inl : F ∘ Sum.inl = fun n : ℕ ↦ if N < n then q ^ n else 0 := by
    ext n; simp only [Function.comp_apply, F, intEquivNatSumNat, Equiv.coe_fn_mk,
      abs_of_nonneg (Int.natCast_nonneg n), Int.ofNat_lt, Int.natAbs_natCast]
  have hF_inr : F ∘ Sum.inr = fun n : ℕ ↦ if N < n + 1 then q ^ (n + 1) else 0 := by
    ext n; simp only [Function.comp_apply, F, intEquivNatSumNat, Equiv.coe_fn_mk, abs_neg,
      abs_of_nonneg (Int.natCast_nonneg (n + 1)), Int.ofNat_lt, Int.natAbs_neg, Int.natAbs_natCast]
  have hsum_pos : Summable fun n : ℕ ↦ if N < n then q ^ n else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hq0 n])
      (summable_geometric_of_lt_one hq0 hq1)
  have hsum_neg : Summable fun n : ℕ ↦ if N < n + 1 then q ^ (n + 1) else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hq0 (n + 1)])
      ((summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective)
  have hF_sum_inl : Summable (F ∘ Sum.inl) := by rw [hF_inl]; exact hsum_pos
  have hF_sum_inr : Summable (F ∘ Sum.inr) := by rw [hF_inr]; exact hsum_neg
  refine ⟨intEquivNatSumNat.summable_iff.mp (Summable.sum F hF_sum_inl hF_sum_inr), ?_⟩
  have htsum_nat : (∑' n : ℕ, q ^ (N + 1 + n)) = q ^ (N + 1) * (1 - q)⁻¹ := by
    simp_rw [pow_add, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hpos_eq : (∑' n : ℕ, if N < n then q ^ n else 0) = ∑' n : ℕ, q ^ (N + 1 + n) := by
    have hs := hsum_pos.sum_add_tsum_nat_add (N + 1)
    rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by
      rw [Finset.mem_range] at hi; omega, zero_add] at hs
    rw [← hs]; congr 1; ext n; rw [ite_eq_left_iff.mpr fun h ↦ by omega]; congr 1; omega
  have hneg_eq : (∑' n : ℕ, if N < n + 1 then q ^ (n + 1) else 0) = ∑' n : ℕ, q ^ (N + 1 + n) := by
    have hs := hsum_neg.sum_add_tsum_nat_add N
    rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by
      rw [Finset.mem_range] at hi; omega, zero_add] at hs
    rw [← hs]; congr 1; ext n; rw [ite_eq_left_iff.mpr fun h ↦ by omega]; congr 1; omega
  rw [← intEquivNatSumNat.tsum_eq]; change (∑' c : ℕ ⊕ ℕ, F c) = _
  rw [Summable.tsum_sum hF_sum_inl hF_sum_inr]
  change (∑' n : ℕ, (F ∘ Sum.inl) n) + (∑' n : ℕ, (F ∘ Sum.inr) n) = _
  rw [hF_inl, hF_inr, hpos_eq, hneg_eq, htsum_nat]; ring

/-- Exponential geometric `L^2` Fourier truncation decay for functions analytic in a strip:
`‖f - P_N f‖_{L^2} ≤ √(2 / (1 - e^{-2β})) * M * e^{-β(N + 1)}`. -/
theorem fourierTruncation_analyticStrip_exponentialRate {f : ℂ → ℂ} {α M β : ℝ}
    (hf : IsAnalyticInStrip f α M) (hβ0 : 0 < β) (hβα : β < α) (N : ℕ) :
    fourierSobolevSeminorm 0 (lift2π f - fourierTrunc N (lift2π f)) ≤
      Real.sqrt (2 / (1 - Real.exp (-2 * β))) * M * Real.exp (-β * ((N : ℝ) + 1)) := by
  have hM : 0 ≤ M := hf.2.1
  have hf_int : Integrable (lift2π f) AddCircle.haarAddCircle :=
    (continuous_lift2π_of_isAnalyticInStrip hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set q : ℝ := Real.exp (-2 * β)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpw : ∀ k : ℤ, ‖fourierCoeff (lift2π f - fourierTrunc N (lift2π f)) k‖ ^ 2 ≤
      M ^ 2 * (if (N : ℤ) < |k| then q ^ k.natAbs else 0) := fun k ↦ by
    rw [fourierCoeff_sub_fourierTrunc N hf_int k]; split_ifs with hk
    · have hsq := pow_le_pow_left₀ (norm_nonneg _) (fourierCoeff_analyticStrip_decay hf hβ0 hβα k) 2
      rwa [mul_pow, show (Real.exp (-β * |(k : ℝ)|)) ^ 2 = q ^ k.natAbs by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1
        rw [show |(k : ℝ)| = (k.natAbs : ℝ) by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]; ring] at hsq
    · simp
  obtain ⟨hgeom_sum, hgeom_tsum⟩ := summable_and_tsum_int_tail_geom hq0 hq1 N
  have hsq_bound : fourierSobolevSeminormSq 0 (lift2π f - fourierTrunc N (lift2π f)) ≤
      (2 / (1 - q)) * (M * Real.exp (-β * ((N : ℝ) + 1))) ^ 2 := by
    rw [fourierSobolevSeminormSq_zero]
    calc ∑' k : ℤ, ‖fourierCoeff (lift2π f - fourierTrunc N (lift2π f)) k‖ ^ 2
        ≤ ∑' k : ℤ, M ^ 2 * (if (N : ℤ) < |k| then q ^ k.natAbs else 0) :=
          (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpw (hgeom_sum.mul_left _)).tsum_le_tsum
            hpw (hgeom_sum.mul_left _)
      _ = M ^ 2 * (2 * q ^ (N + 1) * (1 - q)⁻¹) := by rw [tsum_mul_left, hgeom_tsum]
      _ = (2 / (1 - q)) * (M * Real.exp (-β * ((N : ℝ) + 1))) ^ 2 := by
          rw [show q ^ (N + 1) = (Real.exp (-β * ((N : ℝ) + 1))) ^ 2 by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring,
            div_eq_mul_inv]; ring
  rw [fourierSobolevSeminorm_def]
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_mul (div_nonneg (by norm_num) (sub_nonneg.mpr hq1.le)),
    Real.sqrt_sq (mul_nonneg hM (Real.exp_pos _).le)] at hsqrt
  simpa [mul_assoc] using hsqrt

/-- Coarser exponential `L^2` Fourier truncation bound with factor `e^{-β N}`. -/
theorem fourierTruncation_analyticStrip_exponentialRate_le {f : ℂ → ℂ} {α M β : ℝ}
    (hf : IsAnalyticInStrip f α M) (hβ0 : 0 < β) (hβα : β < α) (N : ℕ) :
    fourierSobolevSeminorm 0 (lift2π f - fourierTrunc N (lift2π f)) ≤
      Real.sqrt (2 / (1 - Real.exp (-2 * β))) * M * Real.exp (-β * (N : ℝ)) :=
  (fourierTruncation_analyticStrip_exponentialRate hf hβ0 hβα N).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (mul_nonneg (Real.sqrt_nonneg _) hf.2.1))

/-- Positive witness for `IsAnalyticInStrip`: `z ↦ exp(i z)` on `|Im z| < 1`. -/
theorem isAnalyticInStrip_exp_I :
    IsAnalyticInStrip (fun z : ℂ ↦ Complex.exp (Complex.I * z)) 1 (Real.exp 1) := by
  refine ⟨by norm_num, (Real.exp_pos 1).le, ?_, ?_, ?_⟩
  · intro z; dsimp only
    rw [show Complex.I * (z + 2 * Real.pi) = Complex.I * z + 2 * Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · exact ((differentiable_const Complex.I).mul differentiable_id).cexp.differentiableOn
  · intro z hz; dsimp only
    rw [Complex.norm_exp, show (Complex.I * z).re = -z.im by simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le z.im])

/-- Negative witness for `IsAnalyticInStrip`: bound `M = 1 / 2` fails for `z ↦ exp(i z)`. -/
theorem not_isAnalyticInStrip_exp_I_half :
    ¬ IsAnalyticInStrip (fun z : ℂ ↦ Complex.exp (Complex.I * z)) 1 (1 / 2) := by
  rintro ⟨_, _, _, _, hbd⟩; have h0 := hbd 0 (by simp); norm_num at h0

/-- Negative witness for `IsAnalyticInStrip`: the identity map fails `2π`-periodicity. -/
theorem not_isAnalyticInStrip_id (α M : ℝ) : ¬ IsAnalyticInStrip (fun z : ℂ ↦ z) α M := by
  rintro ⟨_, _, hper, _, _⟩
  have h0 := hper 0; simp only [zero_add] at h0
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) h0

/-! ### Section 3: Fourier Pseudospectral Differentiation Matrix and Discrete Aliasing -/

/-- Uniform `2N`-point periodic Fourier collocation grid nodes `x_j = j π / N`. -/
def fourierGridNode (N : ℕ) (j : Fin (2 * N)) : ℝ :=
  (j : ℝ) * Real.pi / (N : ℝ)

/-- Definitional unfolding of `fourierGridNode`. -/
theorem fourierGridNode_def (N : ℕ) :
    fourierGridNode N = fun j : Fin (2 * N) ↦ (j : ℝ) * Real.pi / (N : ℝ) := by
  ext j; simp [fourierGridNode]

/-- Pointwise evaluation of `fourierGridNode`. -/
@[simp] theorem fourierGridNode_apply (N : ℕ) (j : Fin (2 * N)) :
    fourierGridNode N j = (j : ℝ) * Real.pi / (N : ℝ) := by simp [fourierGridNode]

/-- Explicit `2N × 2N` periodic Fourier pseudospectral differentiation matrix. -/
def fourierDiffMatrix (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun j k ↦ if j = k then 0
    else (1 / 2 : ℝ) * (-1 : ℝ) ^ ((j : ℤ) - (k : ℤ)) *
      (Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi / (2 * (N : ℝ))) /
        Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (2 * (N : ℝ))))

/-- Entrywise formula for `fourierDiffMatrix`. -/
@[simp] theorem fourierDiffMatrix_apply (N : ℕ) (j k : Fin (2 * N)) :
    fourierDiffMatrix N j k = if j = k then 0
      else (1 / 2 : ℝ) * (-1 : ℝ) ^ ((j : ℤ) - (k : ℤ)) *
        (Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi / (2 * (N : ℝ))) /
          Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (2 * (N : ℝ)))) := by simp [fourierDiffMatrix]

private lemma neg_one_zpow_neg (a : ℤ) : (-1 : ℝ) ^ (-a) = (-1 : ℝ) ^ a := by
  rw [zpow_neg, inv_eq_one_div, div_eq_iff (zpow_ne_zero a (by norm_num)),
    ← zpow_add₀ (by norm_num), show a + a = 2 * a by ring, zpow_mul]; norm_num

private lemma neg_one_zpow_sub_even (r N : ℕ) :
    (-1 : ℝ) ^ ((r : ℤ) - 2 * (N : ℤ)) = (-1 : ℝ) ^ r := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast, neg_one_zpow_neg, zpow_mul]; norm_num

/-- Real skew-symmetry of `fourierDiffMatrix N`: `Dᵀ = -D`. -/
theorem fourierDiffMatrix_transpose (N : ℕ) :
    (fourierDiffMatrix N)ᵀ = -(fourierDiffMatrix N) := by
  ext j k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, fourierDiffMatrix_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [hjk, Ne.symm hjk, ↓reduceIte]
    rw [show (k : ℤ) - (j : ℤ) = -((j : ℤ) - (k : ℤ)) by ring, neg_one_zpow_neg,
      show ((k : ℝ) - (j : ℝ)) * Real.pi / (2 * (N : ℝ)) =
        -(((j : ℝ) - (k : ℝ)) * Real.pi / (2 * (N : ℝ))) by ring,
      Real.cos_neg, Real.sin_neg, div_neg]; ring

/-- Complex skew-Hermitianity of `(fourierDiffMatrix N).map Complex.ofReal`: `Dᴴ = -D`. -/
theorem fourierDiffMatrix_conjTranspose (N : ℕ) :
    ((fourierDiffMatrix N).map Complex.ofReal)ᴴ = -((fourierDiffMatrix N).map Complex.ofReal) := by
  ext j k
  have htr := congr_fun (congr_fun (fourierDiffMatrix_transpose N) j) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at htr
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.neg_apply, Complex.star_def,
    htr, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]

private lemma sum_exp_grid_raw {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    (∑ j ∈ Finset.range (2 * N),
      Complex.exp (Complex.I * (k : ℂ) * ((j : ℝ) * Real.pi / (N : ℝ)))) =
      if (2 * (N : ℤ)) ∣ k then (2 * (N : ℂ)) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ω : ℂ := Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ) / (N : ℂ))
  simp_rw [show ∀ j : ℕ, Complex.exp (Complex.I * (k : ℂ) * ((j : ℝ) * Real.pi / (N : ℝ))) =
    ω ^ j from fun j ↦ by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
  split_ifs with hdvd
  · obtain ⟨r, rfl⟩ := hdvd
    have hω1 : ω = 1 := by
      dsimp only [ω]
      rw [show Complex.I * (((2 * (N : ℤ)) * r : ℤ) : ℂ) * (Real.pi : ℂ) / (N : ℂ) =
          (r : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN0],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hω1]
  · have hω_ne : ω ≠ 1 := fun h1 ↦ by
      obtain ⟨r, hr⟩ := Complex.exp_eq_one_iff.mp h1
      have hIpi : Complex.I * (Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hk' := mul_left_cancel₀ hIpi (show (Complex.I * (Real.pi : ℂ)) * (k : ℂ) =
          (Complex.I * (Real.pi : ℂ)) * (2 * (N : ℂ) * (r : ℂ)) by
            linear_combination (div_eq_iff hN0).mp hr)
      exact hdvd ⟨r, by exact_mod_cast (show (k : ℂ) =
        (2 * (N : ℤ) * r : ℤ) by push_cast; exact hk')⟩
    rw [geom_sum_eq hω_ne, show ω ^ (2 * N) = 1 by
      rw [← Complex.exp_nat_mul, show ((2 * N : ℕ) : ℂ) *
          (Complex.I * (k : ℂ) * (Real.pi : ℂ) / (N : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN0],
        Complex.exp_int_mul_two_pi_mul_I], sub_self, zero_div]

private lemma sum_exp_grid_Ico {N : ℕ} (hN : 1 ≤ N) {k : ℤ} (hk : ¬ (2 * (N : ℤ)) ∣ k) :
    (∑ r ∈ Finset.Ico 1 (2 * N),
      Complex.exp (-Complex.I * (k : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ)))) = -1 := by
  have hfull := sum_exp_grid_raw hN (-k)
  rw [ite_eq_right_iff.mpr fun h ↦ (hk (dvd_neg.mp h)).elim,
    ← Finset.sum_range_add_sum_Ico
      (fun r : ℕ ↦ Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ))))
      (show 1 ≤ 2 * N by omega),
    show (∑ r ∈ Finset.range 1,
        Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ)))) = 1 by simp]
    at hfull
  have hcongr : (∑ r ∈ Finset.Ico 1 (2 * N),
        Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ)))) =
      ∑ r ∈ Finset.Ico 1 (2 * N),
        Complex.exp (-Complex.I * (k : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ))) :=
    Finset.sum_congr rfl fun r _ ↦ by congr 1; push_cast; ring
  rw [hcongr] at hfull; linear_combination hfull

private def trigDiffSum (N : ℕ) (m : ℤ) : ℂ :=
  ∑ r ∈ Finset.Ico 1 (2 * N), (1 / 2 : ℂ) * (-1 : ℂ) ^ r *
    ((Real.cos ((r : ℝ) * Real.pi / (2 * (N : ℝ))) /
      Real.sin ((r : ℝ) * Real.pi / (2 * (N : ℝ))) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (m : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ)))

private lemma cot_mul_one_sub_exp_neg_two_I {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (1 - Complex.exp (-2 * Complex.I * (θ : ℂ))) =
      Complex.I * (1 + Complex.exp (-2 * Complex.I * (θ : ℂ))) := by
  have hsinC : Complex.sin (θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hsin
  rw [Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin, div_mul_eq_mul_div,
    div_eq_iff hsinC, Complex.cos, Complex.sin]
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set v : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have huv : u * v = 1 := by
    dsimp only [u, v]; rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0
      by ring, Complex.exp_zero]
  rw [show Complex.exp (-2 * Complex.I * (θ : ℂ)) = v * v by
    dsimp only [v]; rw [← Complex.exp_add]; congr 1; ring]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [h2I]
  linear_combination (-2 * v) * huv + (u + u * v ^ 2 - v - v ^ 3) * Complex.I_sq

private lemma trigDiffSum_zero (N : ℕ) : trigDiffSum N 0 = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [trigDiffSum]
  have hinv : trigDiffSum N 0 = -trigDiffSum N 0 := by
    unfold trigDiffSum; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun r _ ↦ 2 * N - r)
      (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
      (fun r1 hr1 r2 hr2 h ↦ by rw [Finset.mem_Ico] at hr1 hr2; omega)
      (fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        exact ⟨2 * N - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩) (fun r hr ↦ ?_)
    rw [Finset.mem_Ico] at hr
    have hpow : (-1 : ℂ) ^ (2 * N - r) = (-1 : ℂ) ^ r := by
      have h1 : (-1 : ℂ) ^ (2 * N - r) * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, show 2 * N - r + r = 2 * N by omega, pow_mul]; norm_num
      have h2 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, show r + r = 2 * r by ring, pow_mul]; norm_num
      linear_combination (-1 : ℂ) ^ r * h1 - (-1 : ℂ) ^ (2 * N - r) * h2
    have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    rw [hpow, show ((2 * N - r : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) =
        Real.pi - (r : ℝ) * Real.pi / (2 * (N : ℝ)) by
          rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hNpos.ne'],
      Real.cos_pi_sub, Real.sin_pi_sub, neg_div, Complex.ofReal_neg]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]; ring
  have h2 : (2 : ℂ) * trigDiffSum N 0 = 0 := by linear_combination hinv
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma trigDiffSum_step {N : ℕ} (hN : 1 ≤ N) {m : ℤ}
    (hm_lo : -(N : ℤ) < m) (hm_hi : m + 1 < (N : ℤ)) :
    trigDiffSum N (m + 1) = trigDiffSum N m + Complex.I := by
  have hdiff : trigDiffSum N m - trigDiffSum N (m + 1) = -Complex.I := by
    unfold trigDiffSum; rw [← Finset.sum_sub_distrib]
    have hterm : ∀ r ∈ Finset.Ico 1 (2 * N),
        (1 / 2 : ℂ) * (-1 : ℂ) ^ r *
          ((Real.cos ((r : ℝ) * Real.pi / (2 * (N : ℝ))) /
            Real.sin ((r : ℝ) * Real.pi / (2 * (N : ℝ))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (m : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ))) -
        (1 / 2 : ℂ) * (-1 : ℂ) ^ r *
          ((Real.cos ((r : ℝ) * Real.pi / (2 * (N : ℝ))) /
            Real.sin ((r : ℝ) * Real.pi / (2 * (N : ℝ))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((m + 1 : ℤ) : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ))) =
        (Complex.I / 2) * (Complex.exp (-Complex.I * ((N + m : ℤ) : ℂ) *
            ((r : ℝ) * Real.pi / (N : ℝ))) +
          Complex.exp (-Complex.I * ((N + m + 1 : ℤ) : ℂ) *
            ((r : ℝ) * Real.pi / (N : ℝ)))) := fun r hr ↦ by
      rw [Finset.mem_Ico] at hr
      set θ : ℝ := (r : ℝ) * Real.pi / (2 * (N : ℝ))
      have hN_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
      have hθ_pos : 0 < θ :=
        div_pos (mul_pos (by exact_mod_cast (show 0 < r by omega)) Real.pi_pos) hN_pos
      have hθ_lt : θ < Real.pi := by
        dsimp only [θ]; rw [div_lt_iff₀ hN_pos]
        have : (r : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hr.2
        nlinarith [Real.pi_pos]
      have hcot := cot_mul_one_sub_exp_neg_two_I (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
      rw [show -2 * Complex.I * (θ : ℂ) = -Complex.I * ((r : ℝ) * Real.pi / (N : ℝ)) by
        dsimp only [θ]; push_cast; ring] at hcot
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hneg1 : (-1 : ℂ) ^ r =
          Complex.exp (-Complex.I * (N : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ))) := by
        rw [show -Complex.I * (N : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ)) =
            (r : ℂ) * (-(Real.pi * Complex.I)) by push_cast; field_simp [hN0],
          Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      set ω : ℂ := Complex.exp (-Complex.I * ((r : ℝ) * Real.pi / (N : ℝ)))
      set em : ℂ := Complex.exp (-Complex.I * (m : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ)))
      rw [show Complex.exp (-Complex.I * ((m + 1 : ℤ) : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ))) =
          em * ω by dsimp only [em, ω]; rw [← Complex.exp_add]; congr 1; push_cast; ring,
        show Complex.exp (-Complex.I * ((N + m : ℤ) : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ))) =
          (-1 : ℂ) ^ r * em by
            dsimp only [em]; rw [hneg1, ← Complex.exp_add]; congr 1; push_cast; ring,
        show Complex.exp (-Complex.I * ((N + m + 1 : ℤ) : ℂ) * ((r : ℝ) * Real.pi / (N : ℝ))) =
          (-1 : ℂ) ^ r * em * ω by
            dsimp only [em, ω]; rw [hneg1, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; push_cast; ring]
      linear_combination (1 / 2 : ℂ) * (-1 : ℂ) ^ r * em * hcot
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hnd (a : ℤ) (h1 : 0 < a) (h2 : a < 2 * (N : ℤ)) : ¬ (2 * (N : ℤ)) ∣ a := by
      rintro ⟨q, hq⟩
      have hq1 : 1 ≤ q := by nlinarith
      nlinarith
    rw [sum_exp_grid_Ico hN (hnd _ (by omega) (by omega)),
      sum_exp_grid_Ico hN (hnd _ (by omega) (by omega))]; ring
  linear_combination -hdiff

private lemma trigDiffSum_eq {N : ℕ} (hN : 1 ≤ N) {m : ℤ} (hm : |m| < (N : ℤ)) :
    trigDiffSum N m = Complex.I * (m : ℂ) := by
  have hpos : ∀ n : ℕ, n < N → trigDiffSum N (n : ℤ) = Complex.I * (n : ℂ) := fun n ↦ by
    induction n with
    | zero => intro _; simpa using trigDiffSum_zero N
    | succ k ih =>
      intro hk; rw [Nat.cast_succ, trigDiffSum_step hN (by omega) (by omega), ih (by omega)]
      push_cast; ring
  have hneg : ∀ n : ℕ, n < N → trigDiffSum N (-(n : ℤ)) = Complex.I * (-(n : ℤ) : ℂ) := fun n ↦ by
    induction n with
    | zero => intro _; simpa using trigDiffSum_zero N
    | succ k ih =>
      intro hk
      have hst := trigDiffSum_step hN (m := -((k + 1 : ℕ) : ℤ)) (by omega) (by omega)
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring, ih (by omega)] at hst
      rw [show trigDiffSum N (-((k + 1 : ℕ) : ℤ)) = Complex.I * (-(k : ℤ) : ℂ) - Complex.I by
        linear_combination -hst]; push_cast; ring
  have := abs_lt.mp hm
  by_cases h0 : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0; simpa using hpos n (by omega)
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    rw [show m = -(n : ℤ) by omega]; simpa [Int.cast_neg] using hneg n (by omega)

/-- The `2N × 2N` Fourier pseudospectral differentiation matrix is real skew-symmetric (`Dᵀ = -D`),
complex skew-Hermitian (`Dᴴ = -D`), and differentiates every trigonometric mode `e^{i m x_k}` with
`|m| < N` exactly. -/
theorem fourierDiffMatrix_skewHermitian_exactOnTrig {N : ℕ} (hN : 1 ≤ N) :
    (fourierDiffMatrix N)ᵀ = -(fourierDiffMatrix N) ∧
    ((fourierDiffMatrix N).map Complex.ofReal)ᴴ = -((fourierDiffMatrix N).map Complex.ofReal) ∧
    ∀ m : ℤ, |m| < (N : ℤ) →
      ((fourierDiffMatrix N).map Complex.ofReal) *ᵥ
          (fun k : Fin (2 * N) ↦
            Complex.exp (Complex.I * (m : ℂ) * (fourierGridNode N k : ℂ))) =
        fun j : Fin (2 * N) ↦
          (Complex.I * (m : ℂ)) *
            Complex.exp (Complex.I * (m : ℂ) * (fourierGridNode N j : ℂ)) := by
  refine ⟨fourierDiffMatrix_transpose N, fourierDiffMatrix_conjTranspose N, fun m hm ↦ ?_⟩
  ext j
  have hrow :
      ((fourierDiffMatrix N).map Complex.ofReal *ᵥ
        fun k : Fin (2 * N) ↦ Complex.exp (Complex.I * (m : ℂ) * (fourierGridNode N k : ℂ))) j =
      trigDiffSum N m * Complex.exp (Complex.I * (m : ℂ) * (fourierGridNode N j : ℂ)) := by
    rw [Matrix.mulVec, dotProduct, show (∑ k : Fin (2 * N),
          ((fourierDiffMatrix N).map Complex.ofReal) j k *
            Complex.exp (Complex.I * (m : ℂ) * (fourierGridNode N k : ℂ))) =
        ∑ k ∈ Finset.univ.erase j, ((fourierDiffMatrix N).map Complex.ofReal) j k *
          Complex.exp (Complex.I * (m : ℂ) * (fourierGridNode N k : ℂ)) by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; simp, trigDiffSum, Finset.sum_mul]
    refine Finset.sum_bij
      (fun k _ ↦ if k.val < j.val then j.val - k.val else 2 * N + j.val - k.val)
      (fun k hk ↦ by
        have := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)
        rw [Finset.mem_Ico]; split_ifs <;> omega)
      (fun k1 hk1 k2 hk2 h ↦ by
        have := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk1)
        have := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk2)
        apply Fin.ext; split_ifs at h <;> omega)
      (fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        by_cases hrj : r ≤ j.val
        · refine ⟨⟨j.val - r, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
          dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ by omega]; omega
        · refine ⟨⟨2 * N + j.val - r, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
          dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ by omega]; omega) (fun k hk ↦ ?_)
    have hjk : j ≠ k := Ne.symm (Finset.ne_of_mem_erase hk)
    have hkj_val : k.val ≠ j.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)
    simp only [Matrix.map_apply, fourierDiffMatrix_apply, hjk, ↓reduceIte, fourierGridNode_apply]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    split_ifs with hlt
    · rw [show (j : ℤ) - (k : ℤ) = ((j.val - k.val : ℕ) : ℤ) by omega, zpow_natCast,
        show (j : ℝ) - (k : ℝ) = ((j.val - k.val : ℕ) : ℝ) by rw [Nat.cast_sub hlt.le]]
      push_cast
      rw [show Complex.exp (Complex.I * (m : ℂ) * ((k.val : ℂ) * Real.pi / (N : ℂ))) =
          Complex.exp (-Complex.I * (m : ℂ) * (((j.val - k.val : ℕ) : ℂ) * Real.pi / (N : ℂ))) *
            Complex.exp (Complex.I * (m : ℂ) * ((j.val : ℂ) * Real.pi / (N : ℂ))) by
          rw [← Complex.exp_add]; congr 1; rw [Nat.cast_sub hlt.le]; field_simp [hN0C]; ring]; ring
    · have hsubR : (j : ℝ) - (k : ℝ) = ((2 * N + j.val - k.val : ℕ) : ℝ) - 2 * (N : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [show (j : ℤ) - (k : ℤ) = ((2 * N + j.val - k.val : ℕ) : ℤ) - 2 * (N : ℤ) by omega,
        neg_one_zpow_sub_even, show Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi / (2 * (N : ℝ))) /
            Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (2 * (N : ℝ))) =
          Real.cos (((2 * N + j.val - k.val : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) /
            Real.sin (((2 * N + j.val - k.val : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) by
          rw [show ((j : ℝ) - (k : ℝ)) * Real.pi / (2 * (N : ℝ)) =
              ((2 * N + j.val - k.val : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) - Real.pi by
                rw [hsubR]; field_simp [hN0], Real.cos_sub_pi, Real.sin_sub_pi, neg_div_neg_eq]]
      push_cast
      rw [show Complex.exp (Complex.I * (m : ℂ) * ((k.val : ℂ) * Real.pi / (N : ℂ))) =
          Complex.exp (-Complex.I * (m : ℂ) *
              (((2 * N + j.val - k.val : ℕ) : ℂ) * Real.pi / (N : ℂ))) *
            Complex.exp (Complex.I * (m : ℂ) * ((j.val : ℂ) * Real.pi / (N : ℂ))) by
          rw [← Complex.exp_add, show Complex.I * (m : ℂ) * ((k.val : ℂ) * Real.pi / (N : ℂ)) =
              (-Complex.I * (m : ℂ) * (((2 * N + j.val - k.val : ℕ) : ℂ) * Real.pi / (N : ℂ)) +
                Complex.I * (m : ℂ) * ((j.val : ℂ) * Real.pi / (N : ℂ))) +
                (m : ℂ) * (2 * Real.pi * Complex.I) by
              rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hN0C]; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]]; ring
  rw [hrow, trigDiffSum_eq hN hm]

/-- Discrete Fourier coefficient on the `2N`-point uniform grid. -/
def discreteFourierCoeff (N : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) (m : ℤ) : ℂ :=
  (1 / (2 * (N : ℂ))) * ∑ j : Fin (2 * N),
    f (fourierGridNode N j : AddCircle (2 * Real.pi)) *
      Complex.exp (-Complex.I * (m : ℂ) * (fourierGridNode N j : ℂ))

/-- Definitional unfolding of `discreteFourierCoeff`. -/
theorem discreteFourierCoeff_def (N : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) (m : ℤ) :
    discreteFourierCoeff N f m = (1 / (2 * (N : ℂ))) * ∑ j : Fin (2 * N),
      f (fourierGridNode N j : AddCircle (2 * Real.pi)) *
        Complex.exp (-Complex.I * (m : ℂ) * (fourierGridNode N j : ℂ)) := by
  unfold discreteFourierCoeff; rfl

/-- Discrete orthogonality of complex exponentials on the `2N`-point uniform grid. -/
theorem discreteFourierCoeff_fourier {N : ℕ} (hN : 1 ≤ N) (k m : ℤ) :
    discreteFourierCoeff N (fourier k) m = if (2 * (N : ℤ)) ∣ (k - m) then 1 else 0 := by
  rw [discreteFourierCoeff_def]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsum_eq :
      (∑ j : Fin (2 * N), fourier k (fourierGridNode N j : AddCircle (2 * Real.pi)) *
          Complex.exp (-Complex.I * (m : ℂ) * (fourierGridNode N j : ℂ))) =
      ∑ j ∈ Finset.range (2 * N),
        Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * ((j : ℝ) * Real.pi / (N : ℝ))) := by
    simp_rw [fourierGridNode_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      fourier k (((j : ℝ) * Real.pi / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi)) *
        Complex.exp (-Complex.I * (m : ℂ) * (((j : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ)))]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [fourier_coe_apply, ← Complex.exp_add]; congr 1; push_cast; field_simp [hpi]; ring
  rw [hsum_eq, sum_exp_grid_raw hN (k - m)]; split_ifs <;> [field_simp [hN0]; simp]

/-- Discrete aliasing formula: `discreteFourierCoeff N f m = ∑' r : ℤ, f̂(m + 2 N r)`. -/
theorem discreteFourierCoeff_aliasing {N : ℕ} (hN : 1 ≤ N)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fourierCoeff f)) (m : ℤ) :
    discreteFourierCoeff N f m = ∑' r : ℤ, fourierCoeff f (m + r * (2 * (N : ℤ))) := by
  let fC : C(AddCircle (2 * Real.pi), ℂ) := ⟨f, hf_cont⟩
  have hpt : ∀ j : Fin (2 * N),
      HasSum (fun k : ℤ ↦ fourierCoeff f k *
          (fourier k (fourierGridNode N j : AddCircle (2 * Real.pi)) *
            Complex.exp (-Complex.I * (m : ℂ) * (fourierGridNode N j : ℂ))))
        (f (fourierGridNode N j : AddCircle (2 * Real.pi)) *
          Complex.exp (-Complex.I * (m : ℂ) * (fourierGridNode N j : ℂ))) := fun j ↦ by
    simpa [fC, smul_eq_mul, mul_assoc] using
      (has_pointwise_sum_fourier_series_of_summable (f := fC) hf_sum
        (fourierGridNode N j : AddCircle (2 * Real.pi))).mul_right
        (Complex.exp (-Complex.I * (m : ℂ) * (fourierGridNode N j : ℂ)))
  have hscaled := (hasSum_sum (s := Finset.univ) fun j _ ↦ hpt j).mul_left (1 / (2 * (N : ℂ)))
  have hcoeff_eq :
      discreteFourierCoeff N f m =
        ∑' k : ℤ, if (2 * (N : ℤ)) ∣ (k - m) then fourierCoeff f k else 0 := by
    rw [discreteFourierCoeff_def, ← hscaled.tsum_eq]
    congr 1; ext k; rw [← Finset.mul_sum, mul_left_comm]
    have hd := discreteFourierCoeff_fourier hN k m
    rw [discreteFourierCoeff_def] at hd; rw [hd]; split_ifs <;> ring
  rw [hcoeff_eq]
  refine tsum_eq_tsum_of_ne_zero_bij (fun r : Function.support (fun r : ℤ ↦
      fourierCoeff f (m + r * (2 * (N : ℤ)))) ↦ m + r.1 * (2 * (N : ℤ)))
    (fun r1 r2 h ↦ Subtype.ext (mul_right_cancel₀ (show (2 * (N : ℤ)) ≠ 0 by omega)
      (show r1.1 * (2 * (N : ℤ)) = r2.1 * (2 * (N : ℤ)) by linarith)))
    (fun k hk ↦ by
      simp only [Function.mem_support, ne_eq] at hk
      obtain ⟨r, hr⟩ : (2 * (N : ℤ)) ∣ (k - m) := by
        by_contra hnot; exact hk (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
      have hk_eq : m + r * (2 * (N : ℤ)) = k := by linarith
      refine ⟨⟨r, ?_⟩, hk_eq⟩
      simp only [Function.mem_support, ne_eq, hk_eq]; intro h0; exact hk (by simp [h0]))
    (fun r ↦ ite_eq_left_iff.mpr fun h ↦ (h ⟨r.1, by ring⟩).elim)

/-! ### Section 4: Orthogonal Legendre Polynomials and Sturm–Liouville Decay -/

/-- The singular Legendre Sturm–Liouville operator `(L u)(x) = -d/dx ((1 - x^2) u'(x))`. -/
def legendreSturmLiouvilleOp (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun t ↦ (1 - t ^ 2) * deriv u t) x

/-- Definitional unfolding of `legendreSturmLiouvilleOp`. -/
theorem legendreSturmLiouvilleOp_def (u : ℝ → ℝ) :
    legendreSturmLiouvilleOp u = fun x ↦ -deriv (fun t ↦ (1 - t ^ 2) * deriv u t) x := by
  ext x; simp [legendreSturmLiouvilleOp]

/-- Pointwise evaluation of `legendreSturmLiouvilleOp`. -/
@[simp] theorem legendreSturmLiouvilleOp_apply (u : ℝ → ℝ) (x : ℝ) :
    legendreSturmLiouvilleOp u x = -deriv (fun t ↦ (1 - t ^ 2) * deriv u t) x := by
  simp [legendreSturmLiouvilleOp]

private lemma contDiff_eval_poly (p : ℝ[X]) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun t : ℝ ↦ p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a => simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi_int := hf i (Finset.mem_insert_self i t)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi_int.add ht_int, by rw [intervalIntegral.integral_add hi_int ht_int, ht_eq]⟩

/-- Scalar homogeneity of `legendreSturmLiouvilleOp`. -/
theorem legendreSturmLiouvilleOp_const_mul (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    legendreSturmLiouvilleOp (fun t ↦ c * u t) x = c * legendreSturmLiouvilleOp u x := by
  simp only [legendreSturmLiouvilleOp_apply]
  rw [show (fun t ↦ (1 - t ^ 2) * deriv (fun s ↦ c * u s) t) =
      fun t ↦ c * ((1 - t ^ 2) * deriv u t) by ext t; rw [deriv_const_mul_field c]; ring,
    deriv_const_mul_field]; ring

/-- Eigenfunction identity: `L P_n = n (n + 1) P_n`. -/
theorem legendreSturmLiouvilleOp_legendre (n : ℕ) (x : ℝ) :
    legendreSturmLiouvilleOp (fun t ↦ (Polynomial.legendre n).eval t) x =
      (n : ℝ) * ((n : ℝ) + 1) * (Polynomial.legendre n).eval x := by
  rw [legendreSturmLiouvilleOp_apply,
    show (fun t ↦ (1 - t ^ 2) * deriv (fun s ↦ (Polynomial.legendre n).eval s) t) =
      fun t ↦ (1 - t ^ 2) * (Polynomial.derivative (Polynomial.legendre n)).eval t by
      ext t; rw [((Polynomial.legendre n).hasDerivAt t).deriv]]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
  rw [(h1.fun_mul ((Polynomial.derivative (Polynomial.legendre n)).hasDerivAt x)).deriv]
  have hode := congr_arg (Polynomial.eval x) (Polynomial.legendre_ode n)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hode
  linarith

/-- Iterated eigenfunction identity `L^[m] P_n = (n (n + 1))^m P_n`. -/
theorem legendreSturmLiouvilleOp_iterate_legendre (m n : ℕ) (x : ℝ) :
    (legendreSturmLiouvilleOp^[m]) (fun t ↦ (Polynomial.legendre n).eval t) x =
      ((n : ℝ) * ((n : ℝ) + 1)) ^ m * (Polynomial.legendre n).eval x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      show (legendreSturmLiouvilleOp^[m]) (fun t ↦ (Polynomial.legendre n).eval t) =
        fun t ↦ ((n : ℝ) * ((n : ℝ) + 1)) ^ m * (Polynomial.legendre n).eval t from funext ih,
      legendreSturmLiouvilleOp_const_mul, legendreSturmLiouvilleOp_legendre, pow_succ]; ring

/-- Smoothness preservation: `L` maps `C^{n + 2}(ℝ)` into `C^n(ℝ)`. -/
theorem contDiff_legendreSturmLiouvilleOp {n : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) u) :
    ContDiff ℝ (n : WithTop ℕ∞) (legendreSturmLiouvilleOp u) := by
  have hu1 : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (deriv u) := by
    rw [show ((n + 2 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv] at hu; exact hu.2.2
  have hmul : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun t : ℝ ↦ (1 - t ^ 2) * deriv u t) :=
    (contDiff_const.sub (contDiff_id.pow 2)).mul hu1
  rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
    contDiff_succ_iff_deriv] at hmul
  rw [legendreSturmLiouvilleOp_def]; exact hmul.2.2.neg

/-- Iterated smoothness preservation: `L^[k]` maps `C^{n + 2k}(ℝ)` into `C^n(ℝ)`. -/
theorem contDiff_iterate_legendreSturmLiouvilleOp (k n : ℕ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ((n + 2 * k : ℕ) : WithTop ℕ∞) u) :
    ContDiff ℝ (n : WithTop ℕ∞) (legendreSturmLiouvilleOp^[k] u) := by
  induction k generalizing n with
  | zero => simpa using hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_legendreSturmLiouvilleOp (ih (n + 2)
      (by rwa [show n + 2 + 2 * k = n + 2 * (k + 1) by omega]))

private lemma continuous_deriv_of_contDiff_one {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (deriv v) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hv
  exact hv.2.2.continuous

/-- First-order Green's integration-by-parts identity for `legendreSturmLiouvilleOp` on `[-1,1]`. -/
theorem integral_legendreSturmLiouvilleOp_mul {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) :
    ∫ x in (-1 : ℝ)..1, legendreSturmLiouvilleOp u x * v x =
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * deriv u x * deriv v x := by
  have hu1 : ContDiff ℝ 1 (deriv u) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hu
    exact hu.2.2
  set w : ℝ → ℝ := fun t ↦ (1 - t ^ 2) * deriv u t
  have hw_c1 : ContDiff ℝ 1 w := (contDiff_const.sub (contDiff_id.pow 2)).mul hu1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1)
    (fun x _ ↦ (hw_c1.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    (fun x _ ↦ (hv.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    ((continuous_deriv_of_contDiff_one hw_c1).intervalIntegrable _ _)
    ((continuous_deriv_of_contDiff_one hv).intervalIntegrable _ _)
  simp only [w, show (1 : ℝ) - (1 : ℝ) ^ 2 = 0 by norm_num,
    show (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 by norm_num, zero_mul, sub_self, zero_sub] at hibp
  rw [show (∫ x in (-1 : ℝ)..1, legendreSturmLiouvilleOp u x * v x) =
      -(∫ x in (-1 : ℝ)..1, deriv w x * v x) by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [legendreSturmLiouvilleOp_apply, w],
    ← hibp]

/-- Formal self-adjointness of `legendreSturmLiouvilleOp` on `[-1, 1]` for `u, v ∈ C^2(ℝ)`. -/
theorem legendreSturmLiouvilleOp_selfAdjoint {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ∫ x in (-1 : ℝ)..1, legendreSturmLiouvilleOp u x * v x =
      ∫ x in (-1 : ℝ)..1, u x * legendreSturmLiouvilleOp v x := by
  rw [integral_legendreSturmLiouvilleOp_mul hu (hv.of_le (by norm_num)),
    show (∫ x in (-1 : ℝ)..1, u x * legendreSturmLiouvilleOp v x) =
      ∫ x in (-1 : ℝ)..1, legendreSturmLiouvilleOp v x * u x from
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _,
    integral_legendreSturmLiouvilleOp_mul hv (hu.of_le (by norm_num))]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Reference Legendre coefficient on `[-1, 1]`. -/
def legendreCoeffRef (u : ℝ → ℝ) (n : ℕ) : ℝ :=
  ((2 * (n : ℝ) + 1) / 2) * ∫ x in (-1 : ℝ)..1, u x * (Polynomial.legendre n).eval x

/-- Definitional unfolding of `legendreCoeffRef`. -/
theorem legendreCoeffRef_def (u : ℝ → ℝ) (n : ℕ) : legendreCoeffRef u n =
    ((2 * (n : ℝ) + 1) / 2) * ∫ x in (-1 : ℝ)..1, u x * (Polynomial.legendre n).eval x := by
  unfold legendreCoeffRef; rfl

/-- Degree-`N` orthogonal Legendre projection on `[-1, 1]`. -/
def legendreProjRef (N : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), legendreCoeffRef u n * (Polynomial.legendre n).eval x

/-- Definitional unfolding of `legendreProjRef`. -/
theorem legendreProjRef_def (N : ℕ) (u : ℝ → ℝ) : legendreProjRef N u = fun x ↦
    ∑ n ∈ Finset.range (N + 1), legendreCoeffRef u n * (Polynomial.legendre n).eval x := by
  ext x; simp [legendreProjRef]

/-- Pointwise evaluation of `legendreProjRef`. -/
@[simp] theorem legendreProjRef_apply (N : ℕ) (u : ℝ → ℝ) (x : ℝ) : legendreProjRef N u x =
    ∑ n ∈ Finset.range (N + 1), legendreCoeffRef u n * (Polynomial.legendre n).eval x := by
  simp [legendreProjRef]

/-- `L^2([-1, 1])` orthogonality of classical Legendre polynomials with norm `2 / (2n + 1)`. -/
theorem legendre_orthogonality (m k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.legendre m).eval x * (Polynomial.legendre k).eval x =
      if m = k then 2 / (2 * (m : ℝ) + 1) else 0 :=
  Polynomial.integral_legendre_mul_legendre m k

private lemma integral_shift_unit (g : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, g (2 * x - 1) = (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, g t := by
  have h := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1) (c := 2) (d := 1) g
    (by norm_num)
  rwa [show (2 : ℝ) * 0 - 1 = -1 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
    smul_eq_mul] at h

private lemma shifted_legendreCoeff_eq (u : ℝ → ℝ) (n : ℕ) :
    Polynomial.legendreCoeff (fun x ↦ u (2 * x - 1)) n =
      (1 / Real.sqrt (2 * (n : ℝ) + 1)) * legendreCoeffRef u n := by
  rw [Polynomial.legendreCoeff_eq_sqrt_mul_legendreIP, Polynomial.legendreIP_def,
    legendreCoeffRef_def, integral_shift_unit (fun t ↦ u t * (Polynomial.legendre n).eval t)]
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hsq : Real.sqrt (2 * (n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hmul := congr_arg (fun a ↦ a * ∫ t in (-1 : ℝ)..1, u t * (Polynomial.legendre n).eval t)
    (Real.mul_self_sqrt hpos.le)
  field_simp [hsq]; linarith

private lemma shifted_legendreProj_eq (N : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    Polynomial.legendreProj (N + 1) (fun y ↦ u (2 * y - 1)) x =
      legendreProjRef N u (2 * x - 1) := by
  rw [Polynomial.legendreProj_apply, legendreProjRef_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [shifted_legendreCoeff_eq, Polynomial.shiftedLegendreOrthonormal_apply]
  have hsq : Real.sqrt (2 * (n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq]

private lemma integral_sub_legendreProjRef_eq_two_mul_shifted (N : ℕ) (u : ℝ → ℝ) :
    ∫ y in (0 : ℝ)..1, (u (2 * y - 1) -
        Polynomial.legendreProj (N + 1) (fun t ↦ u (2 * t - 1)) y) ^ 2 =
      (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, (u t - legendreProjRef N u t) ^ 2 := by
  rw [← integral_shift_unit (fun t ↦ (u t - legendreProjRef N u t) ^ 2)]
  exact intervalIntegral.integral_congr fun y _ ↦ by rw [shifted_legendreProj_eq]

/-- Pythagoras identity on `[-1, 1]` for `legendreProjRef`. -/
theorem integral_sub_legendreProjRef_sq_add_sum_sq {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc (-1 : ℝ) 1)) (N : ℕ) :
    (∫ x in (-1 : ℝ)..1, (u x - legendreProjRef N u x) ^ 2) +
      ∑ n ∈ Finset.range (N + 1), (2 / (2 * (n : ℝ) + 1)) * (legendreCoeffRef u n) ^ 2 =
      ∫ x in (-1 : ℝ)..1, (u x) ^ 2 := by
  let v : ℝ → ℝ := fun y ↦ u (2 * y - 1)
  have hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) 1) :=
    hu.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpyth2 := congr_arg (fun a ↦ 2 * a) (Polynomial.integral_sub_legendreProj_sq_add_sum_sq
    (hv_cont.intervalIntegrable_of_Icc zero_le_one)
    ((hv_cont.pow 2).intervalIntegrable_of_Icc zero_le_one) (N + 1))
  have hsum_eq : 2 * (∑ n ∈ Finset.range (N + 1), (Polynomial.legendreCoeff v n) ^ 2) =
      ∑ n ∈ Finset.range (N + 1), (2 / (2 * (n : ℝ) + 1)) * (legendreCoeffRef u n) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [v]; rw [shifted_legendreCoeff_eq, mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1)]; ring
  rw [mul_add, integral_sub_legendreProjRef_eq_two_mul_shifted N u, hsum_eq,
    integral_shift_unit (fun t ↦ (u t) ^ 2)] at hpyth2
  linarith

/-- `L^2([-1, 1])` convergence of `legendreProjRef N u` to `u` for continuous `u`. -/
theorem tendsto_integral_sub_legendreProjRef_sq {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc (-1 : ℝ) 1)) :
    Tendsto (fun N ↦ ∫ x in (-1 : ℝ)..1, (u x - legendreProjRef N u x) ^ 2) atTop (𝓝 0) := by
  have hv_cont : ContinuousOn (fun y ↦ u (2 * y - 1)) (Set.Icc (0 : ℝ) 1) :=
    hu.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have ht2 := ((Polynomial.tendsto_integral_sub_legendreProj_sq hv_cont).comp
    (tendsto_add_atTop_nat 1)).const_mul (2 : ℝ)
  rw [mul_zero] at ht2
  exact ht2.congr fun N ↦ by
    dsimp only [Function.comp_apply]; rw [integral_sub_legendreProjRef_eq_two_mul_shifted N u]; ring

/-- Parseval identity on `[-1, 1]` for classical Legendre expansions of continuous functions. -/
theorem hasSum_legendreCoeffRef_sq {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc (-1 : ℝ) 1)) :
    HasSum (fun n : ℕ ↦ (2 / (2 * (n : ℝ) + 1)) * (legendreCoeffRef u n) ^ 2)
      (∫ x in (-1 : ℝ)..1, (u x) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦
    mul_nonneg (div_nonneg (by norm_num) (by positivity)) (sq_nonneg _)]
  have ht := (tendsto_integral_sub_legendreProjRef_sq hu).const_sub (∫ x in (-1 : ℝ)..1, (u x) ^ 2)
  rw [sub_zero] at ht; rw [← tendsto_add_atTop_iff_nat 1]
  exact ht.congr fun N ↦ by linarith [integral_sub_legendreProjRef_sq_add_sum_sq hu N]

/-- Tail Parseval identity on `[-1, 1]`. -/
theorem integral_sub_legendreProjRef_sq_eq_tsum {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc (-1 : ℝ) 1)) (N : ℕ) :
    ∫ x in (-1 : ℝ)..1, (u x - legendreProjRef N u x) ^ 2 =
      ∑' k : ℕ, (2 / (2 * ((k + (N + 1) : ℕ) : ℝ) + 1)) *
        (legendreCoeffRef u (k + (N + 1))) ^ 2 := by
  have hhs := hasSum_legendreCoeffRef_sq hu
  have hsplit := hhs.summable.sum_add_tsum_nat_add (N + 1)
  rw [hhs.tsum_eq] at hsplit; linarith [integral_sub_legendreProjRef_sq_add_sum_sq hu N]

/-- Single-step Sturm–Liouville coefficient identity: `û(L u)_n = n (n + 1) û_n`. -/
theorem legendreCoeffRef_legendreSturmLiouvilleOp {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (n : ℕ) :
    legendreCoeffRef (legendreSturmLiouvilleOp u) n =
      (n : ℝ) * ((n : ℝ) + 1) * legendreCoeffRef u n := by
  rw [legendreCoeffRef_def, legendreCoeffRef_def,
    legendreSturmLiouvilleOp_selfAdjoint hu (contDiff_eval_poly (Polynomial.legendre n) 2),
    show (∫ x in (-1 : ℝ)..1,
        u x * legendreSturmLiouvilleOp (fun t ↦ (Polynomial.legendre n).eval t) x) =
      ((n : ℝ) * ((n : ℝ) + 1)) * ∫ x in (-1 : ℝ)..1, u x * (Polynomial.legendre n).eval x by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [legendreSturmLiouvilleOp_legendre]; ring]
  ring

/-- Iterated Sturm–Liouville coefficient identity for `u ∈ C^{2m}(ℝ)`. -/
theorem legendreCoeffRef_iterate_legendreSturmLiouvilleOp (m : ℕ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ((2 * m : ℕ) : WithTop ℕ∞) u) (n : ℕ) :
    legendreCoeffRef (legendreSturmLiouvilleOp^[m] u) n =
      ((n : ℝ) * ((n : ℝ) + 1)) ^ m * legendreCoeffRef u n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h2 : ContDiff ℝ 2 (legendreSturmLiouvilleOp^[m] u) := by
      simpa using contDiff_iterate_legendreSturmLiouvilleOp m 2
        (by rwa [show 2 + 2 * m = 2 * (m + 1) by omega] : ContDiff ℝ ((2 + 2 * m : ℕ) : _) u)
    rw [legendreCoeffRef_legendreSturmLiouvilleOp h2 n,
      ih (hu.of_le (by exact_mod_cast (show 2 * m ≤ 2 * (m + 1) by omega))), pow_succ]; ring

private lemma legendre_tail_le_iterate (m N : ℕ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ((2 * m : ℕ) : WithTop ℕ∞) u) :
    ∫ x in (-1 : ℝ)..1, (u x - legendreProjRef N u x) ^ 2 ≤
      ((((N : ℝ) + 1) * ((N : ℝ) + 2)) ^ m)⁻¹ ^ 2 *
        ∫ x in (-1 : ℝ)..1, (legendreSturmLiouvilleOp^[m] u x -
            legendreProjRef N (legendreSturmLiouvilleOp^[m] u) x) ^ 2 := by
  have hu_cont : ContinuousOn u (Set.Icc (-1 : ℝ) 1) := hu.continuous.continuousOn
  have hLm_cont : ContinuousOn (legendreSturmLiouvilleOp^[m] u) (Set.Icc (-1 : ℝ) 1) :=
    (contDiff_iterate_legendreSturmLiouvilleOp m 0 (by simpa using hu)).continuous.continuousOn
  set lamN : ℝ := ((N : ℝ) + 1) * ((N : ℝ) + 2)
  have hlamN_pos : 0 < lamN := by positivity
  rw [integral_sub_legendreProjRef_sq_eq_tsum hu_cont N,
    integral_sub_legendreProjRef_sq_eq_tsum hLm_cont N, ← tsum_mul_left]
  refine ((hasSum_legendreCoeffRef_sq hu_cont).summable.comp_injective
    (add_left_injective (N + 1))).tsum_le_tsum (fun k ↦ ?_)
    (((hasSum_legendreCoeffRef_sq hLm_cont).summable.comp_injective
      (add_left_injective (N + 1))).mul_left _)
  set n : ℕ := k + (N + 1)
  have hn_ge : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show N + 1 ≤ n by omega)
  have hpow_le : lamN ^ m ≤ ((n : ℝ) * ((n : ℝ) + 1)) ^ m :=
    pow_le_pow_left₀ hlamN_pos.le (by dsimp only [lamN]; nlinarith) m
  rw [legendreCoeffRef_iterate_legendreSturmLiouvilleOp m hu n]
  have hinv_le : (1 : ℝ) ≤ (lamN ^ m)⁻¹ ^ 2 * (((n : ℝ) * ((n : ℝ) + 1)) ^ m) ^ 2 := by
    have h1 : lamN ^ m ≠ 0 := (pow_pos hlamN_pos m).ne'
    exact (show (1 : ℝ) = (lamN ^ m)⁻¹ ^ 2 * (lamN ^ m) ^ 2 by field_simp [h1]).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos hlamN_pos m).le hpow_le 2)
        (sq_nonneg _))
  have := mul_le_mul_of_nonneg_right hinv_le (mul_nonneg
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1))
    (sq_nonneg (legendreCoeffRef u n)))
  linarith [show (lamN ^ m)⁻¹ ^ 2 * (((n : ℝ) * ((n : ℝ) + 1)) ^ m) ^ 2 *
      ((2 / (2 * (n : ℝ) + 1)) * (legendreCoeffRef u n) ^ 2) =
    (lamN ^ m)⁻¹ ^ 2 * ((2 / (2 * (n : ℝ) + 1)) *
      (((n : ℝ) * ((n : ℝ) + 1)) ^ m * legendreCoeffRef u n) ^ 2) by ring]

/-- Even-order Sturm–Liouville Legendre spectral decay: for `u ∈ C^{2m}(ℝ)` and `N : ℕ`,
`‖u - π_N u‖_{L^2(-1, 1)} ≤ ((N + 1)(N + 2))^{-m} ‖L^m u‖_{L^2(-1, 1)}`. -/
theorem legendreProjection_sturmLiouville_decay (m N : ℕ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ((2 * m : ℕ) : WithTop ℕ∞) u) :
    Real.sqrt (∫ x in (-1 : ℝ)..1, (u x - legendreProjRef N u x) ^ 2) ≤
      (((N : ℝ) + 1) * ((N : ℝ) + 2)) ^ (-(m : ℝ)) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, (legendreSturmLiouvilleOp^[m] u x) ^ 2) := by
  have hLm_cont : ContinuousOn (legendreSturmLiouvilleOp^[m] u) (Set.Icc (-1 : ℝ) 1) :=
    (contDiff_iterate_legendreSturmLiouvilleOp m 0 (by simpa using hu)).continuous.continuousOn
  set lamN : ℝ := ((N : ℝ) + 1) * ((N : ℝ) + 2)
  have hlamN_pos : 0 < lamN := by positivity
  have hproj_le : ∫ x in (-1 : ℝ)..1, (legendreSturmLiouvilleOp^[m] u x -
        legendreProjRef N (legendreSturmLiouvilleOp^[m] u) x) ^ 2 ≤
      ∫ x in (-1 : ℝ)..1, (legendreSturmLiouvilleOp^[m] u x) ^ 2 := by
    have : 0 ≤ ∑ n ∈ Finset.range (N + 1), (2 / (2 * (n : ℝ) + 1)) *
        (legendreCoeffRef (legendreSturmLiouvilleOp^[m] u) n) ^ 2 :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (div_nonneg (by norm_num) (by positivity))
        (sq_nonneg _)
    linarith [integral_sub_legendreProjRef_sq_add_sum_sq hLm_cont N]
  have hsqrt := Real.sqrt_le_sqrt ((legendre_tail_le_iterate m N hu).trans
    (mul_le_mul_of_nonneg_left hproj_le (sq_nonneg _)))
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (pow_pos hlamN_pos m).le),
    ← Real.rpow_natCast lamN m, ← Real.rpow_neg hlamN_pos.le] at hsqrt

private lemma integral_weighted_deriv_mul_legendre {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * deriv u x *
        deriv (fun t ↦ (Polynomial.legendre n).eval t) x =
      (n : ℝ) * ((n : ℝ) + 1) * (2 / (2 * (n : ℝ) + 1)) * legendreCoeffRef u n := by
  rw [show (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * deriv u x *
        deriv (fun t ↦ (Polynomial.legendre n).eval t) x) =
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) *
        deriv (fun t ↦ (Polynomial.legendre n).eval t) x * deriv u x from
      intervalIntegral.integral_congr fun x _ ↦ by ring,
    ← integral_legendreSturmLiouvilleOp_mul (contDiff_eval_poly (Polynomial.legendre n) 2) hu,
    show (∫ x in (-1 : ℝ)..1,
        legendreSturmLiouvilleOp (fun t ↦ (Polynomial.legendre n).eval t) x * u x) =
      ((n : ℝ) * ((n : ℝ) + 1)) * ∫ x in (-1 : ℝ)..1, u x * (Polynomial.legendre n).eval x by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [legendreSturmLiouvilleOp_legendre]; ring, legendreCoeffRef_def]
  have hpos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

/-- Weighted `H^1` Bessel inequality for Legendre expansions of `u ∈ C^1(ℝ)`. -/
theorem sum_weightedH1_legendreCoeffRef_le {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1),
        (n : ℝ) * ((n : ℝ) + 1) * (2 / (2 * (n : ℝ) + 1)) * (legendreCoeffRef u n) ^ 2 ≤
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (deriv u x) ^ 2 := by
  set p : ℝ → ℝ := legendreProjRef M u
  have hp_deriv (x : ℝ) : deriv p x = ∑ n ∈ Finset.range (M + 1),
      legendreCoeffRef u n * deriv (fun t ↦ (Polynomial.legendre n).eval t) x :=
    (HasDerivAt.fun_sum fun n _ ↦ by
      have hPn := (Polynomial.legendre n).hasDerivAt x
      rw [hPn.deriv]; exact hPn.const_mul (legendreCoeffRef u n)).deriv
  have hPn'_cont (n : ℕ) : Continuous (fun x ↦ deriv (fun t ↦ (Polynomial.legendre n).eval t) x) :=
    (Polynomial.derivative (Polynomial.legendre n)).continuous.congr fun x ↦
      ((Polynomial.legendre n).hasDerivAt x).deriv.symm
  have hp_c1 : ContDiff ℝ 1 p := by
    dsimp only [p]; rw [legendreProjRef_def]
    exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_eval_poly (Polynomial.legendre n) 1)
  have hu'_cont : Continuous (deriv u) := continuous_deriv_of_contDiff_one hu
  have hp'_cont : Continuous (deriv p) := continuous_deriv_of_contDiff_one hp_c1
  have hinner {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
      (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * deriv v x * deriv p x) =
        ∑ n ∈ Finset.range (M + 1), (n : ℝ) * ((n : ℝ) + 1) * (2 / (2 * (n : ℝ) + 1)) *
          legendreCoeffRef u n * legendreCoeffRef v n := by
    have hv'_cont : Continuous (deriv v) := continuous_deriv_of_contDiff_one hv
    rw [show (fun x : ℝ ↦ (1 - x ^ 2) * deriv v x * deriv p x) =
        fun x ↦ ∑ n ∈ Finset.range (M + 1), legendreCoeffRef u n *
          ((1 - x ^ 2) * deriv v x * deriv (fun t ↦ (Polynomial.legendre n).eval t) x) by
      ext x; rw [hp_deriv x, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      (intervalIntegral_finset_sum_aux (Finset.range (M + 1)) fun n _ ↦
        (by fun_prop : Continuous fun x : ℝ ↦ legendreCoeffRef u n *
          ((1 - x ^ 2) * deriv v x *
            deriv (fun t ↦ (Polynomial.legendre n).eval t) x)).intervalIntegrable _ _).2]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_weighted_deriv_mul_legendre hv n]; ring
  have hcoeff_p : ∀ n ∈ Finset.range (M + 1), legendreCoeffRef p n = legendreCoeffRef u n := by
    intro n hn; dsimp only [p]; rw [legendreCoeffRef_def, legendreProjRef_def]
    rw [show (fun x ↦ (∑ k ∈ Finset.range (M + 1),
          legendreCoeffRef u k * (Polynomial.legendre k).eval x) *
          (Polynomial.legendre n).eval x) =
        fun x ↦ ∑ k ∈ Finset.range (M + 1), legendreCoeffRef u k *
          ((Polynomial.legendre k).eval x * (Polynomial.legendre n).eval x) by
      ext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      (intervalIntegral_finset_sum_aux (Finset.range (M + 1)) (f := fun k x ↦
        legendreCoeffRef u k * ((Polynomial.legendre k).eval x * (Polynomial.legendre n).eval x))
        fun k _ ↦ (continuous_const.mul ((Polynomial.legendre k).continuous.mul
          (Polynomial.legendre n).continuous)).intervalIntegrable _ _).2]
    simp_rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre,
      mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range (M + 1)) n, ite_eq_left_iff.mpr fun h ↦ (h hn).elim]
    have hpos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
  have hnonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (deriv u x - deriv p x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
      mul_nonneg (by nlinarith [hx.1, hx.2]) (sq_nonneg _)
  have hint {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-1) 1 :=
    hf.intervalIntegrable _ _
  have hexpand : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (deriv u x - deriv p x) ^ 2) =
      (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (deriv u x) ^ 2) -
        2 * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * deriv u x * deriv p x) +
        (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (deriv p x) ^ 2) := by
    simp_rw [show ∀ x : ℝ, (1 - x ^ 2) * (deriv u x - deriv p x) ^ 2 =
        (1 - x ^ 2) * (deriv u x) ^ 2 - 2 * ((1 - x ^ 2) * deriv u x * deriv p x) +
          (1 - x ^ 2) * (deriv p x) ^ 2 from fun x ↦ by ring]
    rw [intervalIntegral.integral_add ((hint (by fun_prop)).sub (hint (by fun_prop)))
      (hint (by fun_prop)), intervalIntegral.integral_sub (hint (by fun_prop)) (hint (by fun_prop)),
      intervalIntegral.integral_const_mul]
  have hpp : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (deriv p x) ^ 2) =
      ∑ n ∈ Finset.range (M + 1), (n : ℝ) * ((n : ℝ) + 1) * (2 / (2 * (n : ℝ) + 1)) *
        (legendreCoeffRef u n) ^ 2 := by
    rw [intervalIntegral.integral_congr fun x _ ↦ show (1 - x ^ 2) * (deriv p x) ^ 2 =
      (1 - x ^ 2) * deriv p x * deriv p x by ring, hinner hp_c1]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hcoeff_p n hn]; ring
  have hcross : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * deriv u x * deriv p x) =
      ∑ n ∈ Finset.range (M + 1), (n : ℝ) * ((n : ℝ) + 1) * (2 / (2 * (n : ℝ) + 1)) *
        (legendreCoeffRef u n) ^ 2 := by
    rw [hinner hu]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- First-order weighted `H^1` Legendre spectral decay for `u ∈ C^1(ℝ)`. -/
theorem legendreProjection_weightedH1_decay (N : ℕ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    Real.sqrt (∫ x in (-1 : ℝ)..1, (u x - legendreProjRef N u x) ^ 2) ≤
      (((N : ℝ) + 1) * ((N : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (deriv u x) ^ 2) := by
  have hu_cont : ContinuousOn u (Set.Icc (-1 : ℝ) 1) := hu.continuous.continuousOn
  set lamN : ℝ := ((N : ℝ) + 1) * ((N : ℝ) + 2)
  have hlamN_pos : 0 < lamN := by positivity
  have htail (K : ℕ) :
      ∑ k ∈ Finset.range K,
          (2 / (2 * ((k + (N + 1) : ℕ) : ℝ) + 1)) * (legendreCoeffRef u (k + (N + 1))) ^ 2 ≤
        lamN⁻¹ * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (deriv u x) ^ 2 := by
    have h1 : ∑ k ∈ Finset.range K,
          (2 / (2 * ((k + (N + 1) : ℕ) : ℝ) + 1)) * (legendreCoeffRef u (k + (N + 1))) ^ 2 ≤
        lamN⁻¹ * ∑ k ∈ Finset.range K,
          ((k + (N + 1) : ℕ) : ℝ) * (((k + (N + 1) : ℕ) : ℝ) + 1) *
            (2 / (2 * ((k + (N + 1) : ℕ) : ℝ) + 1)) * (legendreCoeffRef u (k + (N + 1))) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      set n : ℕ := k + (N + 1)
      have hn_ge : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show N + 1 ≤ n by omega)
      have hmul : 1 ≤ lamN⁻¹ * ((n : ℝ) * ((n : ℝ) + 1)) :=
        (inv_mul_cancel₀ hlamN_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (by dsimp only [lamN]; nlinarith)
            (inv_nonneg.mpr hlamN_pos.le))
      have := mul_le_mul_of_nonneg_right hmul (mul_nonneg
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1))
        (sq_nonneg (legendreCoeffRef u n)))
      linarith
    have h2 : (∑ k ∈ Finset.range K,
          ((k + (N + 1) : ℕ) : ℝ) * (((k + (N + 1) : ℕ) : ℝ) + 1) *
            (2 / (2 * ((k + (N + 1) : ℕ) : ℝ) + 1)) * (legendreCoeffRef u (k + (N + 1))) ^ 2) ≤
        ∑ n ∈ Finset.range (K + N + 2),
          (n : ℝ) * ((n : ℝ) + 1) * (2 / (2 * (n : ℝ) + 1)) * (legendreCoeffRef u n) ^ 2 := by
      rw [← Finset.sum_image (f := fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) + 1) *
        (2 / (2 * (n : ℝ) + 1)) * (legendreCoeffRef u n) ^ 2) (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun _ _ _ ↦ by positivity)
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk ⊢; omega
    exact h1.trans (mul_le_mul_of_nonneg_left
      (h2.trans (sum_weightedH1_legendreCoeffRef_le hu (K + N + 1))) (inv_nonneg.mpr hlamN_pos.le))
  have hsq : ∫ x in (-1 : ℝ)..1, (u x - legendreProjRef N u x) ^ 2 ≤
      lamN⁻¹ * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (deriv u x) ^ 2 := by
    rw [integral_sub_legendreProjRef_sq_eq_tsum hu_cont N]
    exact le_of_tendsto ((hasSum_legendreCoeffRef_sq hu_cont).summable.comp_injective
      (add_left_injective (N + 1))).hasSum.tendsto_sum_nat (Eventually.of_forall htail)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (inv_nonneg.mpr hlamN_pos.le), show Real.sqrt lamN⁻¹ = lamN ^ (-(1 / 2 : ℝ))
    by rw [Real.rpow_neg hlamN_pos.le, Real.sqrt_inv, Real.sqrt_eq_rpow]] at hsqrt

/-- Odd-order Sturm–Liouville Legendre spectral decay for `u ∈ C^{2m + 1}(ℝ)`. -/
theorem legendreProjection_sturmLiouville_odd_decay (m N : ℕ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ((2 * m + 1 : ℕ) : WithTop ℕ∞) u) :
    Real.sqrt (∫ x in (-1 : ℝ)..1, (u x - legendreProjRef N u x) ^ 2) ≤
      (((N : ℝ) + 1) * ((N : ℝ) + 2)) ^ (-((m : ℝ) + 1 / 2)) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) *
          (deriv (legendreSturmLiouvilleOp^[m] u) x) ^ 2) := by
  have hu_2m : ContDiff ℝ ((2 * m : ℕ) : WithTop ℕ∞) u :=
    hu.of_le (by exact_mod_cast (show 2 * m ≤ 2 * m + 1 by omega))
  have hLm_c1 : ContDiff ℝ 1 (legendreSturmLiouvilleOp^[m] u) := by
    simpa using contDiff_iterate_legendreSturmLiouvilleOp m 1
      (by rwa [show 1 + 2 * m = 2 * m + 1 by omega] : ContDiff ℝ ((1 + 2 * m : ℕ) : _) u)
  set lamN : ℝ := ((N : ℝ) + 1) * ((N : ℝ) + 2)
  have hlamN_pos : 0 < lamN := by positivity
  have hsqrt1 := Real.sqrt_le_sqrt (legendre_tail_le_iterate m N hu_2m)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (pow_pos hlamN_pos m).le)] at hsqrt1
  have hcomb := hsqrt1.trans (mul_le_mul_of_nonneg_left
    (legendreProjection_weightedH1_decay N hLm_c1) (inv_nonneg.mpr (pow_pos hlamN_pos m).le))
  rwa [← mul_assoc, show (lamN ^ m)⁻¹ * lamN ^ (-(1 / 2 : ℝ)) = lamN ^ (-((m : ℝ) + 1 / 2)) by
    rw [← Real.rpow_natCast lamN m, ← Real.rpow_neg hlamN_pos.le, ← Real.rpow_add hlamN_pos]
    congr 1; ring] at hcomb

/-! ### Section 5: Concrete Sharpness and Non-Vacuity Witnesses -/

/-- Sharpness witness for `fourierTruncation_sobolev_algebraicRate_succ` on `fourier (N + 1)`. -/
theorem fourierTruncation_sobolev_sharpness_witness (N : ℕ) :
    fourierSobolevSeminorm 0 ((fourier ((N : ℤ) + 1) : AddCircle (2 * Real.pi) → ℂ) -
        fourierTrunc N (fourier ((N : ℤ) + 1))) =
      ((N : ℝ) + 1) ^ (-(1 - 0 : ℝ)) * fourierSobolevSeminorm 1 (fourier ((N : ℤ) + 1)) := by
  set e : AddCircle (2 * Real.pi) → ℂ := ⇑(fourier ((N : ℤ) + 1) : C(AddCircle (2 * Real.pi), ℂ))
  have he_int : Integrable e AddCircle.haarAddCircle :=
    (fourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub (k : ℤ) : fourierCoeff (e - fourierTrunc N e) k = if k = (N : ℤ) + 1 then 1 else 0 := by
    rw [fourierCoeff_sub_fourierTrunc N he_int k, fourierCoeff_fourier, Pi.single_apply]
    by_cases hk : k = (N : ℤ) + 1
    · subst hk; simp [show (N : ℤ) < |(N : ℤ) + 1| by rw [abs_of_nonneg (by omega)]; omega]
    · simp [hk]
  have hlhs : fourierSobolevSeminormSq 0 (e - fourierTrunc N e) = 1 := by
    rw [fourierSobolevSeminormSq_zero]; simp_rw [hsub]
    rw [tsum_eq_single ((N : ℤ) + 1) (fun k hk ↦ by simp [hk])]; simp
  have hrhs : fourierSobolevSeminormSq 1 e = ((N : ℝ) + 1) ^ 2 := by
    rw [fourierSobolevSeminormSq_def, tsum_eq_single ((N : ℤ) + 1)
      (fun k hk ↦ by rw [fourierCoeff_fourier, Pi.single_eq_of_ne hk]; simp),
      fourierCoeff_fourier, Pi.single_eq_same, norm_one, one_pow, mul_one]
    have hne : ((N : ℤ) + 1) ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    push_cast; rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]; norm_num
  rw [fourierSobolevSeminorm_def, fourierSobolevSeminorm_def, hlhs, hrhs, Real.sqrt_one,
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1), show -(1 - 0 : ℝ) = -1 by ring,
    Real.rpow_neg_one, inv_mul_cancel₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne']

/-- Concrete non-vacuity witness for `fourierDiffMatrix_skewHermitian_exactOnTrig` and
`discreteFourierCoeff_aliasing` at `N = 2`, mode `m = 1`. -/
theorem fourierDiffMatrix_aliasing_witness :
    ((fourierDiffMatrix 2).map Complex.ofReal) *ᵥ
        (fun k : Fin (2 * 2) ↦
          Complex.exp (Complex.I * (1 : ℤ) * (fourierGridNode 2 k : ℂ))) =
      (fun j : Fin (2 * 2) ↦
        (Complex.I * (1 : ℤ)) *
          Complex.exp (Complex.I * (1 : ℤ) * (fourierGridNode 2 j : ℂ))) ∧
    discreteFourierCoeff 2 (fourier 1) 1 = 1 :=
  ⟨(fourierDiffMatrix_skewHermitian_exactOnTrig (N := 2) (by omega)).2.2 1 (by norm_num),
    by rw [discreteFourierCoeff_fourier (N := 2) (by omega) 1 1]; simp⟩

/-- Exact sharpness witness for `legendreProjection_sturmLiouville_decay` on `u = P_{N + 1}`. -/
theorem legendreProjection_sturmLiouville_sharpness_witness (m N : ℕ) :
    Real.sqrt (∫ x in (-1 : ℝ)..1,
        ((Polynomial.legendre (N + 1)).eval x -
          legendreProjRef N (fun t ↦ (Polynomial.legendre (N + 1)).eval t) x) ^ 2) =
      (((N : ℝ) + 1) * ((N : ℝ) + 2)) ^ (-(m : ℝ)) *
        Real.sqrt (∫ x in (-1 : ℝ)..1,
          (legendreSturmLiouvilleOp^[m] (fun t ↦ (Polynomial.legendre (N + 1)).eval t) x) ^ 2) := by
  set Pn : ℝ → ℝ := fun t ↦ (Polynomial.legendre (N + 1)).eval t
  have hproj0 (x : ℝ) : legendreProjRef N Pn x = 0 := by
    rw [legendreProjRef_apply]; refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [legendreCoeffRef_def, Polynomial.integral_legendre_mul_legendre,
      ite_eq_right_iff.mpr fun h ↦ by omega]; ring
  set lamN : ℝ := ((N : ℝ) + 1) * ((N : ℝ) + 2)
  have hlamN_pos : 0 < lamN := by positivity
  have hlhs : (∫ x in (-1 : ℝ)..1, (Pn x - legendreProjRef N Pn x) ^ 2) =
      2 / (2 * ((N + 1 : ℕ) : ℝ) + 1) := by
    rw [show (∫ x in (-1 : ℝ)..1, (Pn x - legendreProjRef N Pn x) ^ 2) =
        ∫ x in (-1 : ℝ)..1, Pn x * Pn x from
        intervalIntegral.integral_congr fun x _ ↦ by rw [hproj0 x, sub_zero, sq],
      Polynomial.integral_legendre_mul_legendre]; simp
  have hrhs : (∫ x in (-1 : ℝ)..1, (legendreSturmLiouvilleOp^[m] Pn x) ^ 2) =
      (lamN ^ m) ^ 2 * (2 / (2 * ((N + 1 : ℕ) : ℝ) + 1)) := by
    rw [show (∫ x in (-1 : ℝ)..1, (legendreSturmLiouvilleOp^[m] Pn x) ^ 2) =
        (lamN ^ m) ^ 2 * ∫ x in (-1 : ℝ)..1, Pn x * Pn x by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by
          rw [legendreSturmLiouvilleOp_iterate_legendre,
            show ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1) = lamN by
              dsimp only [lamN]; push_cast; ring, mul_pow, sq (Pn x)],
      Polynomial.integral_legendre_mul_legendre]; simp
  rw [hlhs, hrhs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_pos hlamN_pos m).le,
    show lamN ^ (-(m : ℝ)) = (lamN ^ m)⁻¹ by rw [Real.rpow_neg hlamN_pos.le, Real.rpow_natCast],
    ← mul_assoc, inv_mul_cancel₀ (pow_pos hlamN_pos m).ne', one_mul]

end NumericalAnalysis.SpectralApprox
end
