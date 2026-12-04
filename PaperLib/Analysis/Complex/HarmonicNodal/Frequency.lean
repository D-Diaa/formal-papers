module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Almgren Frequency of Holomorphic Functions on Disks

Complex Dirichlet energy, boundary $L^2$-oscillation, and Almgren frequency $\mathcal{N}_f(r)$
for functions $f \colon \mathbb{C} \to \mathbb{C}$ holomorphic on `Metric.ball (0 : ℂ) R`:
Parseval expansions, denominator positivity for nonconstant functions, monotonicity on `(0, R)`,
the lower bound `1 ≤ almgrenFreq f r`, imaginary-part boundary oscillation halving, Euclidean
gradient identification via `Complex.orthonormalBasisOneI.repr`, and exact monomial witnesses.

## Main declarations

* `Complex.complexDirichletEnergy`, `Complex.complexBoundaryOsc`, `Complex.almgrenFreq`,
  `Complex.almgrenFreq_comp_real_mul`.
* `Complex.complexBoundaryOsc_eq_tsum`, `Complex.complexDirichletEnergy_eq_tsum`,
  `Complex.complexBoundaryOsc_pos`, `Complex.almgrenFreq_eq_tsum`.
* `Complex.almgrenFreq_mono`, `Complex.monotoneOn_almgrenFreq`, `Complex.one_le_almgrenFreq`.
* `Complex.integral_im_sub_sq_eq_half_integral_norm_sq`,
  `Complex.norm_gradient_im_eq_norm_deriv`, `Complex.norm_fderiv_im_eq_norm_deriv`,
  `Complex.norm_gradient_im_comp_orthonormalBasisOneI_symm`,
  `Complex.integral_ball_norm_gradient_im_sq`.
* `Complex.complexBoundaryOsc_pow`, `Complex.complexDirichletEnergy_pow`,
  `Complex.almgrenFreq_pow`.
-/

@[expose] public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Nat NNReal Real

namespace Complex

/-! ### 1. Complex Dirichlet Energy, Boundary Oscillation, and Almgren Frequency -/

section DefinitionsAndBasicAPI

/-- Complex Dirichlet energy $\int_{B_r(0)} |f'(z)|^2\,dA(z)$ of $f \colon \mathbb{C} \to
\mathbb{C}$ on the open disk `Metric.ball (0 : ℂ) r`. -/
def complexDirichletEnergy (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2

/-- Unfolding identity for `Complex.complexDirichletEnergy`. -/
theorem complexDirichletEnergy_def (f : ℂ → ℂ) (r : ℝ) :
    complexDirichletEnergy f r = ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 := rfl

/-- Complex boundary $L^2$-oscillation $r \int_0^{2\pi} |f(r e^{i\theta}) - f(0)|^2\,d\theta$ on
the circle of radius $r$ centered at $0$. -/
def complexBoundaryOsc (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  r * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ) - f 0‖ ^ 2

/-- Unfolding identity for `Complex.complexBoundaryOsc`. -/
theorem complexBoundaryOsc_def (f : ℂ → ℂ) (r : ℝ) :
    complexBoundaryOsc f r = r * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ) - f 0‖ ^ 2 := rfl

/-- Almgren frequency $\mathcal{N}_f(r) = 2r\,D(r)/H(r)$ of $f \colon \mathbb{C} \to \mathbb{C}$
at radius $r$. -/
def almgrenFreq (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  2 * r * complexDirichletEnergy f r / complexBoundaryOsc f r

/-- Unfolding identity for `Complex.almgrenFreq`. -/
theorem almgrenFreq_def (f : ℂ → ℂ) (r : ℝ) :
    almgrenFreq f r = 2 * r * complexDirichletEnergy f r / complexBoundaryOsc f r := rfl

@[simp] theorem complexDirichletEnergy_const (c : ℂ) (r : ℝ) :
    complexDirichletEnergy (fun _ ↦ c) r = 0 := by simp [complexDirichletEnergy_def]

@[simp] theorem complexBoundaryOsc_const (c : ℂ) (r : ℝ) :
    complexBoundaryOsc (fun _ ↦ c) r = 0 := by simp [complexBoundaryOsc_def]

@[simp] theorem almgrenFreq_const_zero (c : ℂ) (r : ℝ) :
    almgrenFreq (fun _ ↦ c) r = 0 := by simp [almgrenFreq_def]

@[simp] theorem complexDirichletEnergy_zero_fun (r : ℝ) :
    complexDirichletEnergy (0 : ℂ → ℂ) r = 0 := by simp [complexDirichletEnergy_def]

@[simp] theorem complexBoundaryOsc_zero_fun (r : ℝ) :
    complexBoundaryOsc (0 : ℂ → ℂ) r = 0 := by simp [complexBoundaryOsc_def]

@[simp] theorem almgrenFreq_zero_fun (r : ℝ) :
    almgrenFreq (0 : ℂ → ℂ) r = 0 := by simp [almgrenFreq_def]

@[simp] theorem complexDirichletEnergy_nonneg (f : ℂ → ℂ) (r : ℝ) :
    0 ≤ complexDirichletEnergy f r :=
  setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _

@[simp] theorem complexBoundaryOsc_nonneg (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ complexBoundaryOsc f r :=
  mul_nonneg hr (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)

@[simp] theorem almgrenFreq_nonneg (f : ℂ → ℂ) (r : ℝ) :
    0 ≤ almgrenFreq f r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [almgrenFreq_def, complexDirichletEnergy_def, ball_eq_empty.mpr hr]; simp
  · exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hr.le)
      (complexDirichletEnergy_nonneg f r)) (complexBoundaryOsc_nonneg f hr.le)

@[simp] theorem complexDirichletEnergy_of_nonpos (f : ℂ → ℂ) {r : ℝ} (hr : r ≤ 0) :
    complexDirichletEnergy f r = 0 := by
  rw [complexDirichletEnergy_def, ball_eq_empty.mpr hr, setIntegral_empty]

@[simp, grind =] theorem complexBoundaryOsc_zero_radius (f : ℂ → ℂ) :
    complexBoundaryOsc f 0 = 0 := by simp [complexBoundaryOsc_def]

@[simp] theorem almgrenFreq_of_nonpos (f : ℂ → ℂ) {r : ℝ} (hr : r ≤ 0) :
    almgrenFreq f r = 0 := by simp [almgrenFreq_def, complexDirichletEnergy_of_nonpos f hr]

/-- Adding a constant to $f$ leaves `complexDirichletEnergy` invariant. -/
theorem complexDirichletEnergy_add_const (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    complexDirichletEnergy (fun z ↦ f z + c) r = complexDirichletEnergy f r := by
  simp [complexDirichletEnergy_def, deriv_add_const]

/-- Adding a constant to $f$ leaves `complexBoundaryOsc` invariant. -/
theorem complexBoundaryOsc_add_const (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    complexBoundaryOsc (fun z ↦ f z + c) r = complexBoundaryOsc f r := by
  simp [complexBoundaryOsc_def]

/-- Adding a constant to $f$ leaves `almgrenFreq` invariant. -/
theorem almgrenFreq_add_const (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    almgrenFreq (fun z ↦ f z + c) r = almgrenFreq f r := by
  simp [almgrenFreq_def, complexDirichletEnergy_add_const, complexBoundaryOsc_add_const]

private lemma deriv_comp_real_mul (f : ℂ → ℂ) {s : ℝ} (hs : s ≠ 0) (z : ℂ) :
    deriv (fun w : ℂ ↦ f ((s : ℂ) * w)) z = (s : ℂ) * deriv f ((s : ℂ) * z) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  by_cases hfd : DifferentiableAt ℂ f ((s : ℂ) * z)
  · have hlin : HasDerivAt (fun w : ℂ ↦ (s : ℂ) * w) (s : ℂ) z := by
      simpa using (hasDerivAt_id' z).const_mul (s : ℂ)
    have hcomp : HasDerivAt (fun w : ℂ ↦ f ((s : ℂ) * w)) (deriv f ((s : ℂ) * z) * (s : ℂ)) z :=
      hfd.hasDerivAt.comp z hlin
    rw [hcomp.deriv, mul_comm]
  · have hnd : ¬ DifferentiableAt ℂ (fun w ↦ f ((s : ℂ) * w)) z := fun hd ↦ hfd (by
      have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ (s : ℂ)⁻¹ * w) ((s : ℂ) * z) :=
        differentiableAt_id.const_mul (s : ℂ)⁻¹
      have hz_eq : (s : ℂ)⁻¹ * ((s : ℂ) * z) = z := by
        rw [← mul_assoc, inv_mul_cancel₀ hsC, one_mul]
      have hd' : DifferentiableAt ℂ (fun w : ℂ ↦ f ((s : ℂ) * w)) ((s : ℂ)⁻¹ * ((s : ℂ) * z)) :=
        hz_eq.symm ▸ hd
      have hcomp := hd'.comp ((s : ℂ) * z) hlin
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      simp only [Function.comp_apply, ← mul_assoc, mul_inv_cancel₀ hsC, one_mul])
    rw [deriv_zero_of_not_differentiableAt hfd, deriv_zero_of_not_differentiableAt hnd, mul_zero]

/-- Scale invariance of `complexDirichletEnergy` under radial dilation $z \mapsto s z$ ($s > 0$). -/
theorem complexDirichletEnergy_comp_real_mul (f : ℂ → ℂ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    complexDirichletEnergy (fun z ↦ f ((s : ℂ) * z)) r = complexDirichletEnergy f (s * r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [complexDirichletEnergy_of_nonpos _ hr,
      complexDirichletEnergy_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos hs.le hr)]
  · let ψ : ℂ → ℂ := fun z ↦ (s : ℂ) * z
    have hψ_diff : ∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ ψ z := fun _ _ ↦
      differentiableAt_id.const_mul (s : ℂ)
    have hψ_inj : InjOn ψ (ball (0 : ℂ) r) := fun _ _ _ _ h ↦
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') h
    have himg : ψ '' ball (0 : ℂ) r = ball (0 : ℂ) (s * r) := by
      ext w; constructor
      · rintro ⟨z, hz, hz_eq⟩
        rw [← hz_eq]
        dsimp only [ψ]
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.le]
        exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hs
      · intro hw
        refine ⟨(s : ℂ)⁻¹ * w, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_of_nonneg hs.le]
          calc s⁻¹ * ‖w‖ < s⁻¹ * (s * r) :=
                mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) (inv_pos.mpr hs)
            _ = r := by field_simp [hs.ne']
        · simp [ψ, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')]
    have hderiv_ψ : ∀ z : ℂ, ‖deriv ψ z‖ ^ 2 = s ^ 2 := fun z ↦ by
      have hd : HasDerivAt ψ (s : ℂ) z := by
        simpa [ψ] using (hasDerivAt_id' z).const_mul (s : ℂ)
      rw [hd.deriv, Complex.norm_of_nonneg hs.le]
    have hcov := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hψ_diff
      measurableSet_ball hψ_inj (fun w ↦ ‖deriv f w‖ ^ 2)
    rw [himg] at hcov
    rw [complexDirichletEnergy_def, complexDirichletEnergy_def, hcov]
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    rw [hderiv_ψ z, smul_eq_mul, deriv_comp_real_mul f hs.ne' z, norm_mul,
      Complex.norm_of_nonneg hs.le, mul_pow]

/-- Radial dilation transformation of `complexBoundaryOsc` under $z \mapsto s z$ ($s > 0$). -/
theorem complexBoundaryOsc_comp_real_mul (f : ℂ → ℂ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    complexBoundaryOsc (fun z ↦ f ((s : ℂ) * z)) r = s⁻¹ * complexBoundaryOsc f (s * r) := by
  rw [complexBoundaryOsc_def, complexBoundaryOsc_def]
  have hcm : ∀ θ : ℝ, (s : ℂ) * circleMap 0 r θ = circleMap 0 (s * r) θ := fun θ ↦ by
    simp [circleMap, mul_assoc]
  simp_rw [mul_zero, hcm]
  field_simp [hs.ne']

/-- Full scale invariance of `almgrenFreq` under radial dilation $z \mapsto s z$ ($s > 0$). -/
theorem almgrenFreq_comp_real_mul (f : ℂ → ℂ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    almgrenFreq (fun z ↦ f ((s : ℂ) * z)) r = almgrenFreq f (s * r) := by
  rw [almgrenFreq_def, almgrenFreq_def, complexDirichletEnergy_comp_real_mul f hs r,
    complexBoundaryOsc_comp_real_mul f hs r]
  field_simp [hs.ne']

end DefinitionsAndBasicAPI

/-! ### 2. Parseval Expansions, Positivity, and Monotonicity -/

section ParsevalAndMonotonicity

private lemma hasFPowerSeriesOnBall_apply_eq_taylor {h : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R : ℝ≥0∞} (hfp : HasFPowerSeriesOnBall h p 0 R) (n : ℕ) (z : ℂ) :
    p n (fun _ : Fin n ↦ z) = iteratedDeriv n h 0 / (n ! : ℂ) * z ^ n := by
  have h1 := hfp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ : Fin n ↦ z)
  have h2 : (∑ _σ : Equiv.Perm (Fin n), p n (fun _ : Fin n ↦ z)) =
      (n ! : ℂ) * p n (fun _ : Fin n ↦ z) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h3 : iteratedFDeriv ℂ n h 0 (fun _ : Fin n ↦ z) = z ^ n * iteratedDeriv n h 0 := by
    simpa only [iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul, mul_one, Finset.prod_const,
      Finset.card_fin] using
      ((iteratedFDeriv ℂ n h 0).map_smul_univ (fun _ : Fin n ↦ z) (fun _ ↦ 1))
  rw [h2, h3] at h1
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  linear_combination h1.symm

private lemma summable_norm_taylorCoeff_mul_pow {g : ℂ → ℂ} {R : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable fun n : ℕ ↦ ‖iteratedDeriv n g 0 / (n ! : ℂ)‖ * r ^ n := by
  obtain ⟨r', hrr', hr'R⟩ := exists_between hrR
  have hr'pos : 0 < r' := hr0.trans_lt hrr'
  lift r' to ℝ≥0 using hr'pos.le
  have hfp := (hg.mono (closedBall_subset_ball hr'R)).hasFPowerSeriesOnBall hr'pos
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ) (cauchyPowerSeries g 0 r').radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hfp.r_le
    rw [eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal hr0,
      ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr'pos).mpr hrr'
  refine ((cauchyPowerSeries g 0 r').summable_norm_apply hmem).congr fun n ↦ ?_
  rw [hasFPowerSeriesOnBall_apply_eq_taylor hfp n (r : ℂ), norm_mul, norm_pow,
    Complex.norm_of_nonneg hr0]

private lemma summable_pow_mul_norm_sq_taylorCoeff {g : ℂ → ℂ} {R : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (p : ℕ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ p * ‖iteratedDeriv n g 0 / (n ! : ℂ)‖ ^ 2 * r ^ (2 * n) := by
  obtain ⟨r', hrr', hr'R⟩ := exists_between hrR
  have hr'pos : 0 < r' := hr0.trans_lt hrr'
  have hs := summable_norm_taylorCoeff_mul_pow hg hr'pos.le hr'R
  obtain ⟨C, hC⟩ := hs.tendsto_atTop_zero.bddAbove_range
  have hq0 : 0 ≤ (r / r') ^ 2 := sq_nonneg _
  have hq1 : (r / r') ^ 2 < 1 := by
    rw [sq_lt_one_iff₀ (div_nonneg hr0 hr'pos.le)]
    exact (div_lt_one hr'pos).mpr hrr'
  have hgeom := summable_pow_mul_geometric_of_norm_lt_one p (r := (r / r') ^ 2)
    (by rw [Real.norm_of_nonneg hq0]; exact hq1)
  refine (hgeom.mul_left (C ^ 2)).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have hCn : ‖iteratedDeriv n g 0 / (n ! : ℂ)‖ * r' ^ n ≤ C := hC ⟨n, rfl⟩
  have hC0 : 0 ≤ C := le_trans (by positivity) hCn
  have hsq : ‖iteratedDeriv n g 0 / (n ! : ℂ)‖ ^ 2 * r' ^ (2 * n) ≤ C ^ 2 := by
    calc ‖iteratedDeriv n g 0 / (n ! : ℂ)‖ ^ 2 * r' ^ (2 * n)
        = (‖iteratedDeriv n g 0 / (n ! : ℂ)‖ * r' ^ n) ^ 2 := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) hCn 2
  calc (n : ℝ) ^ p * ‖iteratedDeriv n g 0 / (n ! : ℂ)‖ ^ 2 * r ^ (2 * n)
      = (n : ℝ) ^ p * (‖iteratedDeriv n g 0 / (n ! : ℂ)‖ ^ 2 * r' ^ (2 * n)) *
          ((r / r') ^ 2) ^ n := by
        rw [← pow_mul, mul_comm 2 n, div_pow]
        field_simp [pow_ne_zero (n * 2) hr'pos.ne']
    _ ≤ (n : ℝ) ^ p * C ^ 2 * ((r / r') ^ 2) ^ n := by gcongr
    _ = C ^ 2 * ((n : ℝ) ^ p * ((r / r') ^ 2) ^ n) := by ring

private lemma intervalIntegral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp ((m : ℂ) * (θ : ℂ) * I) =
      if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hm0 : (m : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t : ℝ ↦ ((m : ℂ) * I)⁻¹ * Complex.exp ((m : ℂ) * (t : ℂ) * I))
          (Complex.exp ((m : ℂ) * (θ : ℂ) * I)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * (t : ℂ) * I) ((m : ℂ) * I) θ := by
        have hof := Complex.ofRealCLM.hasDerivAt (x := θ)
        convert (hof.const_mul (m : ℂ)).mul_const I using 1
        · funext t; simp [mul_assoc]
        · simp
      convert (h1.cexp).const_mul ((m : ℂ) * I)⁻¹ using 1
      field_simp [hm0]
    have hcont : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp ((m : ℂ) * (θ : ℂ) * I))
        volume 0 (2 * π) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp ((m : ℂ) * (θ : ℂ) * I)).intervalIntegrable
        0 (2 * π)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    have hexp2pi : Complex.exp ((m : ℂ) * ((2 * π : ℝ) : ℂ) * I) = 1 := by
      rw [show (m : ℂ) * ((2 * π : ℝ) : ℂ) * I = (m : ℂ) * (2 * π * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hexp2pi]
    simp

private lemma intervalIntegral_circleMap_norm_sq_partialSum (c : ℕ → ℂ) (r : ℝ) (N : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, ‖∑ n ∈ Finset.range N, c n * circleMap 0 r θ ^ n‖ ^ 2 =
      2 * π * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) := by
  have hpt : ∀ θ : ℝ, ‖∑ n ∈ Finset.range N, c n * circleMap 0 r θ ^ n‖ ^ 2 =
      Complex.re (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        c j * star (c k) * ((r : ℂ) ^ (j + k)) *
          Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * I)) := fun θ ↦ by
    have hmul : ∀ n : ℕ, c n * circleMap 0 r θ ^ n =
        (c n * (r : ℂ) ^ n) * Complex.exp ((n : ℂ) * (θ : ℂ) * I) := fun n ↦ by
      simp only [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
      ring_nf
    have hconj : ∀ n : ℕ, star (c n * circleMap 0 r θ ^ n) =
        (star (c n) * (r : ℂ) ^ n) * Complex.exp ((-(n : ℂ)) * (θ : ℂ) * I) := fun n ↦ by
      rw [hmul n]
      simp only [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_natCast, Complex.conj_I]
      ring_nf
    let S := ∑ n ∈ Finset.range N, c n * circleMap 0 r θ ^ n
    have hnorm : (‖S‖ ^ 2 : ℝ) = (S * star S).re := by
      have hmc : S * star S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [hmc, Complex.ofReal_re]
    rw [hnorm]
    congr 1
    simp only [S, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmul j, hconj k]
    have hexp : Complex.exp ((j : ℂ) * (θ : ℂ) * I) *
        Complex.exp (-(k : ℂ) * (θ : ℂ) * I) =
        Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [show (c j * (r : ℂ) ^ j * Complex.exp ((j : ℂ) * (θ : ℂ) * I)) *
        (star (c k) * (r : ℂ) ^ k * Complex.exp (-(k : ℂ) * (θ : ℂ) * I)) =
        c j * star (c k) * (r : ℂ) ^ (j + k) *
          (Complex.exp ((j : ℂ) * (θ : ℂ) * I) * Complex.exp (-(k : ℂ) * (θ : ℂ) * I)) by
      rw [pow_add]; ring, hexp]
  simp_rw [hpt]
  have hint_jk : ∀ j k : ℕ, IntervalIntegrable (fun θ : ℝ ↦
      c j * star (c k) * (r : ℂ) ^ (j + k) *
        Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * I)) volume 0 (2 * π) := fun j k ↦
    (by fun_prop : Continuous fun θ : ℝ ↦
      c j * star (c k) * (r : ℂ) ^ (j + k) *
        Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * I)).intervalIntegrable 0 (2 * π)
  have hint_sum : IntervalIntegrable (fun θ : ℝ ↦
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        c j * star (c k) * (r : ℂ) ^ (j + k) *
          Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * I)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        c j * star (c k) * (r : ℂ) ^ (j + k) *
          Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * I)).intervalIntegrable 0 (2 * π)
  simp_rw [← Complex.reCLM_apply]
  rw [Complex.reCLM.intervalIntegral_comp_comm hint_sum, Complex.reCLM_apply]
  have hint_row : ∀ j : ℕ, IntervalIntegrable (fun θ : ℝ ↦
      ∑ k ∈ Finset.range N, c j * star (c k) * (r : ℂ) ^ (j + k) *
        Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * I)) volume 0 (2 * π) := fun j ↦
    (by fun_prop : Continuous fun θ : ℝ ↦
      ∑ k ∈ Finset.range N, c j * star (c k) * (r : ℂ) ^ (j + k) *
        Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * I)).intervalIntegrable 0 (2 * π)
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint_row j]
  simp_rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint_jk _ k,
    intervalIntegral.integral_const_mul, ← Int.cast_sub, intervalIntegral_exp_int_mul_I]
  have hdiag : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      c j * star (c k) * (r : ℂ) ^ (j + k) *
        if (j : ℤ) - (k : ℤ) = 0 then (2 * π : ℂ) else 0) =
      ∑ j ∈ Finset.range N,
        (2 * π : ℂ) * (c j * star (c j) * (r : ℂ) ^ (2 * j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [sub_self, ↓reduceIte]; rw [two_mul]; ring
    · intro k _ hkj
      have hne : (j : ℤ) - (k : ℤ) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hkj.symm)
      simp [hne]
    · intro hjn; exact absurd hj hjn
  rw [hdiag, ← Finset.mul_sum, Complex.mul_re]
  have hpi_re : (2 * (π : ℂ)).re = 2 * π := by norm_cast
  have hpi_im : (2 * (π : ℂ)).im = 0 := by norm_cast
  rw [hpi_re, hpi_im, zero_mul, sub_zero, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]
  norm_cast

private lemma intervalIntegral_circleMap_norm_sq_eq_tsum {g : ℂ → ℂ} {R r : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) (hr0 : 0 ≤ r) (hrR : r < R) :
    ∫ θ in (0 : ℝ)..2 * π, ‖g (circleMap 0 r θ)‖ ^ 2 =
      2 * π * ∑' n : ℕ, ‖iteratedDeriv n g 0 / (n ! : ℂ)‖ ^ 2 * r ^ (2 * n) := by
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n g 0 / (n ! : ℂ)
  have hsum1 : Summable fun n : ℕ ↦ ‖a n‖ * r ^ n :=
    summable_norm_taylorCoeff_mul_pow hg hr0 hrR
  have hsum2 : Summable fun n : ℕ ↦ ‖a n‖ ^ 2 * r ^ (2 * n) :=
    (summable_pow_mul_norm_sq_taylorCoeff hg hr0 hrR 0).congr fun n ↦ by
      simp [a]
  let s : ℕ → ℝ → ℝ := fun N θ ↦ ‖∑ n ∈ Finset.range N, a n * circleMap 0 r θ ^ n‖ ^ 2
  let M : ℝ := ∑' n : ℕ, ‖a n‖ * r ^ n
  have hM0 : 0 ≤ M := tsum_nonneg fun n ↦ by positivity
  have hbound : ∀ N : ℕ, ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (2 * π) → ‖s N θ‖ ≤ M ^ 2 := fun N ↦
    Eventually.of_forall fun θ _ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖∑ n ∈ Finset.range N, a n * circleMap 0 r θ ^ n‖
          ≤ ∑ n ∈ Finset.range N, ‖a n * circleMap 0 r θ ^ n‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, ‖a n‖ * r ^ n := Finset.sum_congr rfl fun n _ ↦ by
            rw [norm_mul, norm_pow, norm_circleMap_zero, abs_of_nonneg hr0]
        _ ≤ M := hsum1.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  have hlim_pt : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (2 * π) →
      Tendsto (fun N ↦ s N θ) atTop (𝓝 (‖g (circleMap 0 r θ)‖ ^ 2)) :=
    Eventually.of_forall fun θ _ ↦ by
      have hz : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hrR
      have hts := hasSum_taylorSeries_on_ball hg hz
      have hts' : HasSum (fun n : ℕ ↦ a n * circleMap 0 r θ ^ n) (g (circleMap 0 r θ)) := by
        refine hts.congr_fun fun n ↦ ?_
        simp only [a, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
      exact (hts'.tendsto_sum_nat.norm.pow 2)
  have hmeas : ∀ᶠ N in atTop, AEStronglyMeasurable (s N) (volume.restrict (uIoc 0 (2 * π))) :=
    Eventually.of_forall fun N ↦ (by fun_prop : Continuous (s N)).aestronglyMeasurable
  have hint_tendsto := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ M ^ 2) hmeas (Eventually.of_forall hbound) intervalIntegrable_const hlim_pt
  have hrhs_tendsto : Tendsto (fun N ↦ ∫ θ in (0 : ℝ)..2 * π, s N θ) atTop
      (𝓝 (2 * π * ∑' n : ℕ, ‖a n‖ ^ 2 * r ^ (2 * n))) := by
    simp_rw [s, intervalIntegral_circleMap_norm_sq_partialSum]
    exact hsum2.hasSum.tendsto_sum_nat.const_mul (2 * π)
  exact tendsto_nhds_unique hint_tendsto hrhs_tendsto

private lemma setIntegral_ball_eq_polar_intervalIntegral (g : ℂ → ℝ) {r : ℝ}
    (hg : IntegrableOn g (ball (0 : ℂ) r) volume) :
    ∫ z in ball (0 : ℂ) r, g z =
      ∫ ρ in Ioo (0 : ℝ) r, ρ * ∫ θ in (0 : ℝ)..2 * π, g (circleMap 0 ρ θ) := by
  have hsub : Ioo (0 : ℝ) r ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target :=
    Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  have polarCoord_symm_eq : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 :=
    fun p ↦ by simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  have mem_ball_polar_iff : ∀ {p : ℝ × ℝ}, p ∈ Complex.polarCoord.target →
      (Complex.polarCoord.symm p ∈ ball (0 : ℂ) r ↔ p ∈ Ioo (0 : ℝ) r ×ˢ Ioo (-π) π) := by
    intro p hp
    simp only [Complex.polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp
    rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    exact ⟨fun h ↦ ⟨⟨hp.1, h⟩, hp.2⟩, fun h ↦ h.1.2⟩
  have hcomp := (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
    (hg.integrable_indicator measurableSet_ball)
  have hsrc : IntegrableOn ((ball (0 : ℂ) r).indicator g ∘ Complex.measurableEquivRealProd.symm)
      (polarCoord.symm '' polarCoord.target) volume := by
    rw [polarCoord.symm_image_target_eq_source]; exact hcomp.integrableOn
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn] at hsrc
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (circleMap 0 p.1 p.2))
      (Ioo (0 : ℝ) r ×ˢ Ioo (-π) π) volume := by
    refine (hsrc.mono_set hsub).congr_fun (fun p hp ↦ ?_)
      (measurableSet_Ioo.prod measurableSet_Ioo)
    dsimp only [Function.comp_apply]
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1,
      Complex.measurableEquivRealProd_symm_polarCoord_symm_apply,
      indicator_of_mem ((mem_ball_polar_iff (hsub hp)).mpr hp), polarCoord_symm_eq]
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  have hset : ∀ p ∈ polarCoord.target,
      p.1 • (ball (0 : ℂ) r).indicator g (Complex.polarCoord.symm p) =
        (Ioo (0 : ℝ) r ×ˢ Ioo (-π) π).indicator
          (fun p : ℝ × ℝ ↦ p.1 • g (circleMap 0 p.1 p.2)) p := fun p hp ↦ by
    by_cases hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem hmem, indicator_of_mem ((mem_ball_polar_iff hp).mp hmem),
        polarCoord_symm_eq]
    · rw [indicator_of_notMem hmem,
        indicator_of_notMem (mt (mem_ball_polar_iff hp).mpr hmem), smul_zero]
  change (∫ p in polarCoord.target,
      p.1 • (ball (0 : ℂ) r).indicator g (Complex.polarCoord.symm p)) = _
  have hsub' : Ioo (0 : ℝ) r ×ˢ Ioo (-π) π ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-π) π :=
    Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hset,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    show polarCoord.target ∩ Ioo (0 : ℝ) r ×ˢ Ioo (-π) π = Ioo (0 : ℝ) r ×ˢ Ioo (-π) π from
      inter_eq_right.mpr hsub', Measure.volume_eq_prod,
    setIntegral_prod _ hprod_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
  rw [integral_smul, smul_eq_mul]
  congr 1
  have hIoo : ∫ θ in Ioo (-π) π, g (circleMap 0 ρ θ) =
      ∫ θ in (-π)..π, g (circleMap 0 ρ θ) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap 0 ρ θ)) (2 * π) :=
    fun θ ↦ congrArg g (periodic_circleMap 0 ρ θ)
  have hshift := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at hshift
  rw [hIoo, hshift]

/-- **Parseval expansion of boundary oscillation**: for `f` analytic on `Metric.ball (0 : ℂ) R`
and `0 < r < R`, `complexBoundaryOsc f r` equals
`2 * π * r * ∑' k, ‖iteratedDeriv (k + 1) f 0 / (k + 1)!‖ ^ 2 * r ^ (2 * (k + 1))`. -/
theorem complexBoundaryOsc_eq_tsum {f : ℂ → ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) (hr0 : 0 < r) (hrR : r < R) :
    complexBoundaryOsc f r =
      2 * π * r *
        ∑' k : ℕ, ‖iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ)‖ ^ 2 * r ^ (2 * (k + 1)) := by
  let g : ℂ → ℂ := fun z ↦ f z - f 0
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) R) :=
    hf.differentiableOn.sub (differentiableOn_const (f 0))
  have hparse := intervalIntegral_circleMap_norm_sq_eq_tsum hg hr0.le hrR
  have hcoeff_succ : ∀ k : ℕ,
      iteratedDeriv (k + 1) g 0 / ((k + 1)! : ℂ) = iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ) :=
    fun k ↦ by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', show deriv g = deriv f from
        funext fun _ ↦ deriv_sub_const (f 0)]
  have hsum : Summable fun n : ℕ ↦ ‖iteratedDeriv n g 0 / (n ! : ℂ)‖ ^ 2 * r ^ (2 * n) := by
    simpa using summable_pow_mul_norm_sq_taylorCoeff hg hr0.le hrR 0
  rw [complexBoundaryOsc_def]
  change r * ∫ θ in (0 : ℝ)..2 * π, ‖g (circleMap 0 r θ)‖ ^ 2 = _
  have hcoeff0 : iteratedDeriv 0 g 0 / ((0)! : ℂ) = 0 := by simp [g]
  rw [hparse, hsum.tsum_eq_zero_add, hcoeff0, norm_zero, zero_pow two_ne_zero, zero_mul, zero_add]
  simp_rw [hcoeff_succ]; ring

/-- **Parseval expansion of complex Dirichlet energy**: for `f` analytic on `Metric.ball (0 : ℂ) R`
and `0 < r < R`, `complexDirichletEnergy f r` equals
`π * ∑' k, (k + 1 : ℝ) * ‖iteratedDeriv (k + 1) f 0 / (k + 1)!‖ ^ 2 * r ^ (2 * (k + 1))`. -/
theorem complexDirichletEnergy_eq_tsum {f : ℂ → ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) (hr0 : 0 < r) (hrR : r < R) :
    complexDirichletEnergy f r =
      π * ∑' k : ℕ,
        (k + 1 : ℝ) * ‖iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ)‖ ^ 2 * r ^ (2 * (k + 1)) := by
  have hfd := hf.differentiableOn; have hdf := hfd.deriv isOpen_ball
  have hint_ball : IntegrableOn (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) (ball (0 : ℂ) r) volume :=
    (((hdf.continuousOn.mono (closedBall_subset_ball hrR)).norm).pow 2 |>.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (n ! : ℂ)
  have hdf_coeff : ∀ k : ℕ, iteratedDeriv k (deriv f) 0 / (k ! : ℂ) = (k + 1 : ℂ) * a (k + 1) :=
    fun k ↦ by
      rw [← iteratedDeriv_succ']
      have hfac : ((k + 1)! : ℂ) = (k + 1 : ℂ) * (k ! : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      simp only [a, hfac]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  have hsum_target : Summable fun k : ℕ ↦ π * (k + 1 : ℝ) * ‖a (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) :=
    ((summable_pow_mul_norm_sq_taylorCoeff hfd hr0.le hrR 1).comp_injective
      Nat.succ_injective).mul_left π |>.congr fun k ↦ by
        simp only [Function.comp_apply, pow_one, Nat.cast_succ, Nat.succ_eq_add_one, a]; ring
  let term : ℕ → ℝ → ℝ := fun k ρ ↦ 2 * π * ((k + 1 : ℝ) ^ 2 * ‖a (k + 1)‖ ^ 2) * ρ ^ (2 * k + 1)
  have hterm_int_on : ∀ k : ℕ, Integrable (term k) (volume.restrict (Ioo 0 r)) := fun k ↦
    (by fun_prop : Continuous (term k)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hterm_int : ∀ k : ℕ, ∫ ρ in Ioo (0 : ℝ) r, ‖term k ρ‖ =
      π * (k + 1 : ℝ) * ‖a (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) := fun k ↦ by
    have hnn : ∀ ρ ∈ Ioo (0 : ℝ) r, ‖term k ρ‖ = term k ρ := fun ρ hρ ↦
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (pow_nonneg hρ.1.le _))
    rw [setIntegral_congr_fun measurableSet_Ioo hnn]
    simp only [term, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr0.le, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    push_cast; field_simp [(by positivity : (2 * ((k : ℝ) + 1)) ≠ 0)]; ring
  have hpolar := setIntegral_ball_eq_polar_intervalIntegral (fun z ↦ ‖deriv f z‖ ^ 2) hint_ball
  have hcongr : ∀ ρ ∈ Ioo (0 : ℝ) r,
      ρ * ∫ θ in (0 : ℝ)..2 * π, ‖deriv f (circleMap 0 ρ θ)‖ ^ 2 = ∑' k : ℕ, term k ρ :=
    fun ρ hρ ↦ by
      rw [intervalIntegral_circleMap_norm_sq_eq_tsum hdf hρ.1.le (hρ.2.trans hrR)]
      simp_rw [hdf_coeff]
      rw [← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by
        rw [norm_mul, show ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) by
          rw [show (k + 1 : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
          push_cast; rfl, mul_pow]
        dsimp [term]; rw [pow_succ]; ring
  rw [complexDirichletEnergy_def, hpolar, setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_tsum_of_summable_integral_norm hterm_int_on
      (by simpa only [hterm_int] using hsum_target)]
  have heq : ∀ k : ℕ, ∫ ρ in Ioo (0 : ℝ) r, term k ρ =
      π * ((k + 1 : ℝ) * ‖a (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) := fun k ↦ by
    have hnn : ∀ ρ ∈ Ioo (0 : ℝ) r, term k ρ = ‖term k ρ‖ := fun ρ hρ ↦
      (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (pow_nonneg hρ.1.le _))).symm
    rw [setIntegral_congr_fun measurableSet_Ioo hnn, hterm_int k]; ring
  simp_rw [heq]; rw [tsum_mul_left]

/-- For a nonconstant analytic function on `Metric.ball (0 : ℂ) R`, `complexBoundaryOsc f r`
is strictly positive for every `0 < r < R`. -/
theorem complexBoundaryOsc_pos {f : ℂ → ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R))
    (hnc : ∃ z ∈ ball (0 : ℂ) R, f z ≠ f 0) (hr0 : 0 < r) (hrR : r < R) :
    0 < complexBoundaryOsc f r := by
  rw [complexBoundaryOsc_eq_tsum hf hr0 hrR]
  have hsum : Summable fun k : ℕ ↦
      ‖iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ)‖ ^ 2 * r ^ (2 * (k + 1)) :=
    ((summable_pow_mul_norm_sq_taylorCoeff hf.differentiableOn hr0.le hrR 0).comp_injective
      Nat.succ_injective).congr fun k ↦ by simp
  have hex : ∃ k : ℕ, iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ) ≠ 0 := by
    by_contra hnone; push Not at hnone; obtain ⟨z, hz, hfz⟩ := hnc; apply hfz
    have hzero : ∀ n : ℕ, (if n = 0 then f 0 else (0 : ℂ)) =
        (n ! : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0 := fun n ↦ by
      cases n with
      | zero => simp
      | succ k =>
        have hk := hnone k; rw [div_eq_zero_iff] at hk
        simp [hk.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    exact ((hasSum_taylorSeries_on_ball hf.differentiableOn hz).congr_fun hzero).unique
      (hasSum_ite_eq 0 (f 0))
  obtain ⟨k₀, hk₀⟩ := hex
  exact mul_pos (by positivity) (lt_of_lt_of_le (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hk₀))
    (pow_pos hr0 _)) (hsum.le_tsum k₀ fun _ _ ↦ by positivity))

/-- **Exact Taylor-Parseval weighted degree formula**: whenever `f` is analytic
on `Metric.ball (0 : ℂ) R` and nonconstant (`∃ z ∈ ball 0 R, f z ≠ f 0`), for all `0 < r < R`,
`almgrenFreq f r` equals the weighted average of degrees `k + 1` with weights
`‖iteratedDeriv (k + 1) f 0 / (k + 1)!‖ ^ 2 * r ^ (2 * (k + 1))`. -/
theorem almgrenFreq_eq_tsum {f : ℂ → ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R))
    (hnc : ∃ z ∈ ball (0 : ℂ) R, f z ≠ f 0) (hr0 : 0 < r) (hrR : r < R) :
    almgrenFreq f r =
      (∑' k : ℕ, (k + 1 : ℝ) * ‖iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ)‖ ^ 2 *
          r ^ (2 * (k + 1))) /
        (∑' k : ℕ, ‖iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ)‖ ^ 2 * r ^ (2 * (k + 1))) := by
  have hosc_pos : 0 < complexBoundaryOsc f r := complexBoundaryOsc_pos hf hnc hr0 hrR
  rw [complexBoundaryOsc_eq_tsum hf hr0 hrR] at hosc_pos
  have hden_pos : 0 < ∑' k : ℕ,
      ‖iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ)‖ ^ 2 * r ^ (2 * (k + 1)) :=
    pos_of_mul_pos_right hosc_pos (by positivity)
  rw [almgrenFreq_def, complexDirichletEnergy_eq_tsum hf hr0 hrR,
    complexBoundaryOsc_eq_tsum hf hr0 hrR]
  field_simp [hden_pos.ne', Real.pi_ne_zero, hr0.ne']

/-- **Monotonicity of Almgren frequency**: if `f` is analytic on `Metric.ball (0 : ℂ) R`, then
`almgrenFreq f r₁ ≤ almgrenFreq f r₂` whenever `0 < r₁ ≤ r₂ < R`. -/
theorem almgrenFreq_mono {f : ℂ → ℂ} {R r₁ r₂ : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) (hr₁ : 0 < r₁) (h₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < R) :
    almgrenFreq f r₁ ≤ almgrenFreq f r₂ := by
  by_cases hnc : ∃ z ∈ ball (0 : ℂ) R, f z ≠ f 0
  · have hr₂0 : 0 < r₂ := hr₁.trans_le h₁₂
    have hr₁R : r₁ < R := h₁₂.trans_lt hr₂
    rw [almgrenFreq_eq_tsum hf hnc hr₁ hr₁R, almgrenFreq_eq_tsum hf hnc hr₂0 hr₂]
    let c : ℕ → ℝ := fun k ↦ ‖iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ)‖ ^ 2
    let w₁ : ℕ → ℝ := fun k ↦ c k * r₁ ^ (2 * (k + 1))
    let w₂ : ℕ → ℝ := fun k ↦ c k * r₂ ^ (2 * (k + 1))
    have hden₁ : 0 < ∑' k : ℕ, w₁ k := by
      have hpos := complexBoundaryOsc_pos hf hnc hr₁ hr₁R
      rw [complexBoundaryOsc_eq_tsum hf hr₁ hr₁R] at hpos
      exact pos_of_mul_pos_right hpos (by positivity)
    have hden₂ : 0 < ∑' k : ℕ, w₂ k := by
      have hpos := complexBoundaryOsc_pos hf hnc hr₂0 hr₂
      rw [complexBoundaryOsc_eq_tsum hf hr₂0 hr₂] at hpos
      exact pos_of_mul_pos_right hpos (by positivity)
    rw [div_le_div_iff₀ hden₁ hden₂]
    have hsum_w₁ : Summable w₁ :=
      ((summable_pow_mul_norm_sq_taylorCoeff hf.differentiableOn hr₁.le hr₁R 0).comp_injective
        Nat.succ_injective).congr fun n ↦ by
          dsimp only [Function.comp_apply, w₁, c]
          rw [pow_zero, one_mul]
    have hsum_w₂ : Summable w₂ :=
      ((summable_pow_mul_norm_sq_taylorCoeff hf.differentiableOn hr₂0.le hr₂ 0).comp_injective
        Nat.succ_injective).congr fun n ↦ by
          dsimp only [Function.comp_apply, w₂, c]
          rw [pow_zero, one_mul]
    have hsum_nw₁ : Summable fun j : ℕ ↦ ((j : ℝ) + 1) * w₁ j :=
      ((summable_pow_mul_norm_sq_taylorCoeff hf.differentiableOn hr₁.le hr₁R 1).comp_injective
        Nat.succ_injective).congr fun j ↦ by
          dsimp only [Function.comp_apply, w₁, c]
          rw [pow_one, Nat.cast_succ, mul_assoc]
    have hsum_nw₂ : Summable fun k : ℕ ↦ ((k : ℝ) + 1) * w₂ k :=
      ((summable_pow_mul_norm_sq_taylorCoeff hf.differentiableOn hr₂0.le hr₂ 1).comp_injective
        Nat.succ_injective).congr fun k ↦ by
          dsimp only [Function.comp_apply, w₂, c]
          rw [pow_one, Nat.cast_succ, mul_assoc]
    have hpart : ∀ N : ℕ,
        (∑ j ∈ Finset.range N, (j + 1 : ℝ) * w₁ j) * (∑ k ∈ Finset.range N, w₂ k) ≤
          (∑ k ∈ Finset.range N, (k + 1 : ℝ) * w₂ k) * (∑ j ∈ Finset.range N, w₁ j) := fun N ↦ by
      have h1 : (∑ k ∈ Finset.range N, (k + 1 : ℝ) * w₂ k) * (∑ j ∈ Finset.range N, w₁ j) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (k + 1 : ℝ) * (w₁ j * w₂ k) := by
        rw [Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : (∑ j ∈ Finset.range N, (j + 1 : ℝ) * w₁ j) * (∑ k ∈ Finset.range N, w₂ k) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (j + 1 : ℝ) * (w₁ j * w₂ k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hdiff : (∑ k ∈ Finset.range N, (k + 1 : ℝ) * w₂ k) * (∑ j ∈ Finset.range N, w₁ j) -
            (∑ j ∈ Finset.range N, (j + 1 : ℝ) * w₁ j) * (∑ k ∈ Finset.range N, w₂ k) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ((k : ℝ) - (j : ℝ)) * (w₁ j * w₂ k) := by
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hswap : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ((k : ℝ) - (j : ℝ)) * (w₁ j * w₂ k) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ((j : ℝ) - (k : ℝ)) * (w₁ k * w₂ j) := by
        conv_lhs => rw [Finset.sum_comm]
      have hcheb : 2 * ((∑ k ∈ Finset.range N, (k + 1 : ℝ) * w₂ k) * (∑ j ∈ Finset.range N, w₁ j) -
            (∑ j ∈ Finset.range N, (j + 1 : ℝ) * w₁ j) * (∑ k ∈ Finset.range N, w₂ k)) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            ((k : ℝ) - (j : ℝ)) * (w₁ j * w₂ k - w₁ k * w₂ j) := by
        calc _ = (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
                ((k : ℝ) - (j : ℝ)) * (w₁ j * w₂ k)) +
              (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
                ((j : ℝ) - (k : ℝ)) * (w₁ k * w₂ j)) := by rw [hdiff, ← hswap, two_mul]
          _ = _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hpow_le : ∀ {a b : ℕ}, a ≤ b →
          r₁ ^ (2 * (b + 1)) * r₂ ^ (2 * (a + 1)) ≤ r₁ ^ (2 * (a + 1)) * r₂ ^ (2 * (b + 1)) :=
        fun {a b} hab ↦ by
          have hrpow : r₁ ^ (2 * (b - a)) ≤ r₂ ^ (2 * (b - a)) := pow_le_pow_left₀ hr₁.le h₁₂ _
          have hmul := mul_le_mul_of_nonneg_left hrpow
            (mul_nonneg (pow_nonneg hr₁.le (2 * (a + 1))) (pow_nonneg hr₂0.le (2 * (a + 1))))
          rwa [show r₁ ^ (2 * (a + 1)) * r₂ ^ (2 * (a + 1)) * r₁ ^ (2 * (b - a)) =
              r₁ ^ (2 * (b + 1)) * r₂ ^ (2 * (a + 1)) by
              rw [mul_right_comm, ← pow_add, show 2 * (a + 1) + 2 * (b - a) = 2 * (b + 1) by omega],
            show r₁ ^ (2 * (a + 1)) * r₂ ^ (2 * (a + 1)) * r₂ ^ (2 * (b - a)) =
              r₁ ^ (2 * (a + 1)) * r₂ ^ (2 * (b + 1)) by
              rw [mul_assoc, ← pow_add]
              rw [show 2 * (a + 1) + 2 * (b - a) = 2 * (b + 1) by omega]] at hmul
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((k : ℝ) - (j : ℝ)) * (w₁ j * w₂ k - w₁ k * w₂ j) := by
        refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
        rw [show w₁ j * w₂ k - w₁ k * w₂ j = c j * c k *
          (r₁ ^ (2 * (j + 1)) * r₂ ^ (2 * (k + 1)) - r₁ ^ (2 * (k + 1)) * r₂ ^ (2 * (j + 1))) by
            dsimp [w₁, w₂]; ring]
        rcases le_total j k with hjk | hkj
        · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjk))
            (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr (hpow_le hjk)))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hkj))
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (sub_nonpos.mpr (hpow_le hkj)))
      linarith
    have hle := le_of_tendsto_of_tendsto'
      (hsum_nw₁.hasSum.tendsto_sum_nat.mul hsum_w₂.hasSum.tendsto_sum_nat)
      (hsum_nw₂.hasSum.tendsto_sum_nat.mul hsum_w₁.hasSum.tendsto_sum_nat) hpart
    simpa only [w₁, w₂, c, ← mul_assoc] using hle
  · push Not at hnc
    have hconst : ∀ r : ℝ, 0 < r → r < R → almgrenFreq f r = 0 := fun r hr0 hrR ↦ by
      have hD : complexDirichletEnergy f r = 0 := by
        rw [complexDirichletEnergy_def]
        refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
        have hfeq : f =ᶠ[𝓝 z] fun _ ↦ f 0 := by
          filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball hrR.le hz)] with w hw
          exact hnc w hw
        rw [hfeq.deriv_eq, deriv_const, norm_zero, zero_pow two_ne_zero]
      simp [almgrenFreq_def, hD]
    rw [hconst r₁ hr₁ (h₁₂.trans_lt hr₂), hconst r₂ (hr₁.trans_le h₁₂) hr₂]

/-- **Monotonicity of Almgren frequency on `(0, R)`**: for `f` analytic on `Metric.ball (0 : ℂ) R`,
`almgrenFreq f` is monotone on `Set.Ioo 0 R`. -/
theorem monotoneOn_almgrenFreq {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) :
    MonotoneOn (almgrenFreq f) (Ioo 0 R) :=
  fun _ hr₁ _ hr₂ h₁₂ ↦ almgrenFreq_mono hf hr₁.1 h₁₂ hr₂.2

/-- **Frequency lower bound $\mathcal{N}_f(r) \ge 1$**: for a nonconstant function `f` analytic on
`Metric.ball (0 : ℂ) R`, `1 ≤ almgrenFreq f r` for all `0 < r < R`. -/
theorem one_le_almgrenFreq {f : ℂ → ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R))
    (hnc : ∃ z ∈ ball (0 : ℂ) R, f z ≠ f 0) (hr0 : 0 < r) (hrR : r < R) :
    1 ≤ almgrenFreq f r := by
  rw [almgrenFreq_eq_tsum hf hnc hr0 hrR]
  have hden : 0 < ∑' k : ℕ,
      ‖iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ)‖ ^ 2 * r ^ (2 * (k + 1)) := by
    have hpos := complexBoundaryOsc_pos hf hnc hr0 hrR
    rw [complexBoundaryOsc_eq_tsum hf hr0 hrR] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  rw [one_le_div hden]
  have hsum_den : Summable fun k : ℕ ↦
      ‖iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ)‖ ^ 2 * r ^ (2 * (k + 1)) :=
    ((summable_pow_mul_norm_sq_taylorCoeff hf.differentiableOn hr0.le hrR 0).comp_injective
      Nat.succ_injective).congr fun k ↦ by
        simp only [Function.comp_apply, pow_zero, one_mul]
  have hsum_num : Summable fun k : ℕ ↦
      (k + 1 : ℝ) * ‖iteratedDeriv (k + 1) f 0 / ((k + 1)! : ℂ)‖ ^ 2 * r ^ (2 * (k + 1)) :=
    ((summable_pow_mul_norm_sq_taylorCoeff hf.differentiableOn hr0.le hrR 1).comp_injective
      Nat.succ_injective).congr fun k ↦ by
        simp only [Function.comp_apply, pow_one, Nat.cast_succ, mul_assoc]
  refine hsum_den.tsum_le_tsum (fun k ↦ ?_) hsum_num
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hk1

end ParsevalAndMonotonicity

/-! ### 3. Imaginary-Part Boundary Identity, Gradient Norm, and Monomial Witnesses -/

section HarmonicImaginaryAndWitnesses

/-- **Imaginary-part boundary oscillation halving**: for `f` analytic on `Metric.ball (0 : ℂ) R`
and `0 < r < R`, the boundary $L^2$-integral of `(Im (f - f 0)) ^ 2` equals half that of
`‖f - f 0‖ ^ 2`. -/
theorem integral_im_sub_sq_eq_half_integral_norm_sq {f : ℂ → ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) (hr0 : 0 < r) (hrR : r < R) :
    ∫ θ in (0 : ℝ)..2 * π, (Complex.im (f (circleMap 0 r θ) - f 0)) ^ 2 =
      (1 / 2) * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ) - f 0‖ ^ 2 := by
  let g : ℂ → ℂ := fun z ↦ (f z - f 0) ^ 2
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R) :=
    (hf.differentiableOn.sub (differentiableOn_const (f 0))).pow 2
  have hg_cl : DiffContOnCl ℂ g (ball (0 : ℂ) |r|) := by
    rw [abs_of_pos hr0]
    refine ⟨hg_diff.mono (ball_subset_ball hrR.le), ?_⟩
    rw [closure_ball 0 hr0.ne']
    exact hg_diff.continuousOn.mono (closedBall_subset_ball hrR)
  have havg : Real.circleAverage g 0 r = 0 := by
    simpa [g] using hg_cl.circleAverage
  have hcont_g : ContinuousOn (fun θ : ℝ ↦ g (circleMap 0 r θ)) (uIcc 0 (2 * π)) :=
    (hg_diff.continuousOn.mono (closedBall_subset_ball hrR)).comp
      (continuous_circleMap 0 r).continuousOn fun θ _ ↦ by
        rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0.le]
  have hint_g : IntervalIntegrable (fun θ : ℝ ↦ g (circleMap 0 r θ)) volume 0 (2 * π) :=
    hcont_g.intervalIntegrable
  have hint_re : IntervalIntegrable (fun θ : ℝ ↦ (g (circleMap 0 r θ)).re) volume 0 (2 * π) :=
    (Complex.continuous_re.comp_continuousOn hcont_g).intervalIntegrable
  have hint_norm : IntervalIntegrable (fun θ : ℝ ↦ ‖f (circleMap 0 r θ) - f 0‖ ^ 2)
      volume 0 (2 * π) :=
    (((hf.differentiableOn.continuousOn.mono (closedBall_subset_ball hrR)).sub
      continuousOn_const).comp (continuous_circleMap 0 r).continuousOn fun θ _ ↦ by
        rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0.le]
      ).norm.pow 2 |>.intervalIntegrable
  have hre_zero : ∫ θ in (0 : ℝ)..2 * π, (g (circleMap 0 r θ)).re = 0 := by
    have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hint_g
    have havg' : ∫ θ in (0 : ℝ)..2 * π, g (circleMap 0 r θ) = 0 := by
      rw [Real.circleAverage_def, real_smul, mul_eq_zero] at havg
      exact havg.resolve_left (Complex.ofReal_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne'))
    simpa [Complex.reCLM_apply, havg'] using hre_comm
  have hpt : ∀ θ : ℝ, (Complex.im (f (circleMap 0 r θ) - f 0)) ^ 2 =
      (1 / 2) * (‖f (circleMap 0 r θ) - f 0‖ ^ 2 - (g (circleMap 0 r θ)).re) := fun θ ↦ by
    dsimp [g]
    rw [Complex.sq_norm, Complex.normSq_apply, sq (f (circleMap 0 r θ) - f 0), Complex.mul_re]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_norm hint_re,
    hre_zero, sub_zero]

/-- At any point where `f : ℂ → ℂ` is complex differentiable, the real gradient of `Im ∘ f` on `ℂ`
equals `I * star (deriv f z)`. -/
theorem gradient_im_eq_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    gradient (fun w ↦ (f w).im) z = I * star (deriv f z) := by
  have hfd : HasFDerivAt (fun w ↦ (f w).im)
      (Complex.imCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv f z)).restrictScalars ℝ)) z :=
    Complex.imCLM.hasFDerivAt.comp z (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hclm : toDual ℝ ℂ (I * star (deriv f z)) =
      Complex.imCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv f z)).restrictScalars ℝ) := by
    ext v
    rw [toDual_apply_apply, ContinuousLinearMap.comp_apply,
      show ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) v =
        v * deriv f z by simp,
      Complex.imCLM_apply, real_inner_eq_re_inner, RCLike.inner_apply]
    change (v * (starRingEnd ℂ) (I * star (deriv f z))).re = (v * deriv f z).im
    simp only [Complex.star_def, map_mul, Complex.conj_I, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    ring
  have hgrad : HasGradientAt (fun w ↦ (f w).im) (I * star (deriv f z)) z := by
    rwa [hasGradientAt_iff_hasFDerivAt, hclm]
  exact hgrad.gradient

/-- Norm equality `‖gradient (fun w ↦ (f w).im) z‖ = ‖deriv f z‖` at any point of complex
differentiability. -/
theorem norm_gradient_im_eq_norm_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    ‖gradient (fun w ↦ (f w).im) z‖ = ‖deriv f z‖ := by
  rw [gradient_im_eq_of_differentiableAt hf, norm_mul, norm_I, one_mul, norm_star]

/-- Norm equality `‖fderiv ℝ (fun w ↦ (f w).im) z‖ = ‖deriv f z‖` at any point of complex
differentiability. -/
theorem norm_fderiv_im_eq_norm_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    ‖fderiv ℝ (fun w ↦ (f w).im) z‖ = ‖deriv f z‖ := by
  rw [← toDual_gradient (𝕜 := ℝ) (F := ℂ), (toDual ℝ ℂ).norm_map,
    norm_gradient_im_eq_norm_deriv hf]

/-- Euclidean gradient norm identity on `EuclideanSpace ℝ (Fin 2)` via
`Complex.orthonormalBasisOneI.repr`: at any point of complex differentiability,
`‖∇ ((Im ∘ f) ∘ repr.symm) (repr z)‖ = ‖deriv f z‖`. -/
theorem norm_gradient_im_comp_orthonormalBasisOneI_symm {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    ‖gradient ((fun w ↦ (f w).im) ∘ Complex.orthonormalBasisOneI.repr.symm)
        (Complex.orthonormalBasisOneI.repr z)‖ = ‖deriv f z‖ := by
  let e := Complex.orthonormalBasisOneI.repr
  have hdiff : DifferentiableAt ℝ (fun w ↦ (f w).im) z :=
    Complex.imCLM.differentiableAt.comp z (hf.restrictScalars ℝ)
  have hcomp : HasFDerivAt ((fun w ↦ (f w).im) ∘ e.symm)
      ((fderiv ℝ (fun w ↦ (f w).im) z).comp e.symm.toContinuousLinearMap) (e z) := by
    have hfd_z : HasFDerivAt (fun w ↦ (f w).im) (fderiv ℝ (fun w ↦ (f w).im) z) (e.symm (e z)) := by
      simpa only [LinearIsometryEquiv.symm_apply_apply] using hdiff.hasFDerivAt
    exact hfd_z.comp (e z) e.symm.toContinuousLinearMap.hasFDerivAt
  have hclm : toDual ℝ (EuclideanSpace ℝ (Fin 2)) (e (gradient (fun w ↦ (f w).im) z)) =
      (fderiv ℝ (fun w ↦ (f w).im) z).comp e.symm.toContinuousLinearMap := by
    ext y
    rw [toDual_apply_apply, ContinuousLinearMap.comp_apply, ← toDual_gradient (𝕜 := ℝ) (F := ℂ),
      toDual_apply_apply, ← e.symm.inner_map_map (e (gradient (fun w ↦ (f w).im) z)) y,
      LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hgrad : HasGradientAt ((fun w ↦ (f w).im) ∘ e.symm)
      (e (gradient (fun w ↦ (f w).im) z)) (e z) := by
    rwa [hasGradientAt_iff_hasFDerivAt, hclm]
  rw [hgrad.gradient, e.norm_map, norm_gradient_im_eq_norm_deriv hf]

/-- Identification of the Euclidean $L^2$-gradient energy of `(Im ∘ f) ∘ repr.symm` on
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r` with `complexDirichletEnergy f r`. -/
theorem integral_ball_norm_gradient_im_sq {f : ℂ → ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) (hrR : r ≤ R) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        ‖gradient ((fun w ↦ (f w).im) ∘ Complex.orthonormalBasisOneI.repr.symm) x‖ ^ 2 =
      complexDirichletEnergy f r := by
  let e := Complex.orthonormalBasisOneI.repr
  have hpre : e.symm ⁻¹' ball (0 : ℂ) r = ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    ext x
    simp only [mem_preimage, mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  have hmp := e.symm.measurePreserving
  have hmp_int := hmp.setIntegral_preimage_emb e.symm.toHomeomorph.measurableEmbedding
    (fun z ↦ ‖gradient ((fun w ↦ (f w).im) ∘ e.symm) (e z)‖ ^ 2) (ball (0 : ℂ) r)
  simp only [LinearIsometryEquiv.apply_symm_apply] at hmp_int
  have heq : ∫ z in ball (0 : ℂ) r, ‖gradient ((fun w ↦ (f w).im) ∘ e.symm) (e z)‖ ^ 2 =
      ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball hrR hz
    rw [norm_gradient_im_comp_orthonormalBasisOneI_symm (hf z hzR).differentiableAt]
  have hlhs : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        ‖gradient ((fun w ↦ (f w).im) ∘ e.symm) x‖ ^ 2 =
      ∫ z in ball (0 : ℂ) r, ‖gradient ((fun w ↦ (f w).im) ∘ e.symm) (e z)‖ ^ 2 := by
    rw [← hpre, hmp_int]
  exact hlhs.trans (heq.trans (complexDirichletEnergy_def f r).symm)

/-- Exact boundary oscillation of the monomial `z ↦ z ^ m` (`1 ≤ m`, `0 < r`). -/
theorem complexBoundaryOsc_pow {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    complexBoundaryOsc (fun z : ℂ ↦ z ^ m) r = 2 * π * r ^ (2 * m + 1) := by
  rw [complexBoundaryOsc_def]
  have hz0 : (0 : ℂ) ^ m = 0 := zero_pow (by omega)
  have hpt : ∀ θ : ℝ, ‖circleMap 0 r θ ^ m - (0 : ℂ) ^ m‖ ^ 2 = r ^ (2 * m) := fun θ ↦ by
    rw [hz0, sub_zero, norm_pow, norm_circleMap_zero, abs_of_pos hr, ← pow_mul, mul_comm m 2]
  simp_rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Exact complex Dirichlet energy of the monomial `z ↦ z ^ m` (`1 ≤ m`, `0 < r`). -/
theorem complexDirichletEnergy_pow {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    complexDirichletEnergy (fun z : ℂ ↦ z ^ m) r = π * (m : ℝ) * r ^ (2 * m) := by
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ m) (ball (0 : ℂ) (r + 1)) := fun _ _ ↦
    analyticAt_id.pow m
  rw [complexDirichletEnergy_eq_tsum han hr (lt_add_one r)]
  have hterm : ∀ k : ℕ,
      (k + 1 : ℝ) * ‖iteratedDeriv (k + 1) (fun z : ℂ ↦ z ^ m) 0 / ((k + 1)! : ℂ)‖ ^ 2 *
          r ^ (2 * (k + 1)) =
        if k = m - 1 then (m : ℝ) * r ^ (2 * m) else 0 := fun k ↦ by
    rw [iteratedDeriv_fun_pow_zero]
    split_ifs with hk1 hk hk
    · have hfac : ((m ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hk1R : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hk1
      rw [hk1, div_self hfac, norm_one, one_pow, mul_one, hk1R]
    · omega
    · omega
    · simp only [Nat.cast_zero, zero_div, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul]
  simp_rw [hterm, tsum_ite_eq]
  ring

/-- Exact monomial witness: `almgrenFreq (fun z ↦ z ^ m) r = m` for all `1 ≤ m` and `0 < r`. -/
theorem almgrenFreq_pow {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    almgrenFreq (fun z : ℂ ↦ z ^ m) r = (m : ℝ) := by
  rw [almgrenFreq_def, complexDirichletEnergy_pow hm hr, complexBoundaryOsc_pow hm hr]
  have hden : 2 * π * r ^ (2 * m + 1) ≠ 0 := by positivity
  rw [pow_succ']
  field_simp [Real.pi_ne_zero, hr.ne']

end HarmonicImaginaryAndWitnesses

end Complex
