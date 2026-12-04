/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GoeKernelIntegrals

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# GOE vs. GUE Bulk Sine-Kernel Refutation

Under standard Lean axioms, asymptotic refutation of `β = 2` Dyson sine-kernel bulk universality
for the Gaussian
Orthogonal Ensemble (`GOE`, `β = 1`) at bulk energy `u = 0`.

Combining the uniform GOE Schwinger--Dyson second-moment bound (`goe_im_resolvent_sq_integral_le`
in `GoeSeparationBound`), the finite-`N` spectral Cramér--Rao variance lower bound
(`goe_im_resolvent_variance_lower_bound` in `GoeCramerRao`), the exact kernel integrals and
`H^{1/2}` Plancherel bound (`GoeKernelIntegrals`), we prove that assuming `1`-point and `2`-point
vague convergence of GOE to the `β = 2` Dyson sine kernel at `u = 0` yields contradictory
asymptotic bounds on the variance of the Cauchy--Poisson linear statistic at scale `η = 100`:
Cramér--Rao forces `liminf Var ≥ 1 / (6 * η²)` whereas the `β = 2` sine-kernel `H^{1/2}`
Plancherel identity forces `limsup Var ≤ 1 / (8 * η²)`.

## Main declarations

* `ProbabilityTheory.not_forall_goe_bulk_sine_kernel_universality`
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators FourierTransform Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Cutoff functions and uniform GOE tail domination -/

section TailDomination

private def tentCutoff (R x : ℝ) : ℝ := max 0 (min 1 (2 - |x| / R))

private lemma continuous_tentCutoff (R : ℝ) : Continuous (tentCutoff R) := by
  unfold tentCutoff; fun_prop

private lemma tentCutoff_nonneg (R x : ℝ) : 0 ≤ tentCutoff R x := le_max_left _ _

private lemma tentCutoff_le_one (R x : ℝ) : tentCutoff R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma tentCutoff_mul_le_one (R x w : ℝ) :
    tentCutoff R x * tentCutoff R w ≤ 1 :=
  (mul_le_of_le_one_right (tentCutoff_nonneg R x) (tentCutoff_le_one R w)).trans
    (tentCutoff_le_one R x)

private lemma one_sub_tentCutoff_mul_nonneg (R x w : ℝ) :
    0 ≤ 1 - tentCutoff R x * tentCutoff R w :=
  sub_nonneg.mpr (tentCutoff_mul_le_one R x w)

private lemma one_sub_tentCutoff_mul_le_one (R x w : ℝ) :
    1 - tentCutoff R x * tentCutoff R w ≤ 1 :=
  sub_le_self 1 (mul_nonneg (tentCutoff_nonneg R x) (tentCutoff_nonneg R w))

private lemma tentCutoff_eq_one {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    tentCutoff R x = 1 := by
  unfold tentCutoff
  have h1 : 1 ≤ 2 - |x| / R := by linarith [(div_le_one hR).mpr hx]
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma tentCutoff_eq_zero {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ |x|) :
    tentCutoff R x = 0 := by
  unfold tentCutoff
  have h0 : 2 - |x| / R ≤ 0 := by linarith [(le_div_iff₀ hR).mpr hx]
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private lemma hasCompactSupport_tentCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (tentCutoff R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun x hx ↦ abs_le.mp ?_
  by_contra hlt; push Not at hlt
  exact hx (tentCutoff_eq_zero hR hlt.le)

private lemma hasCompactSupport_tentCutoff_hessian {R : ℝ} (hR : 0 < R) (η : ℝ) :
    HasCompactSupport (fun x : Fin 2 → ℝ ↦
      tentCutoff R (x 0) * tentCutoff R (x 1) * goeHessKernel η (x 0) (x 1) ^ 2) := by
  have hprod : HasCompactSupport (fun p : ℝ × ℝ ↦
      tentCutoff R p.1 * tentCutoff R p.2 * goeHessKernel η p.1 p.2 ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact
      ((hasCompactSupport_tentCutoff hR).isCompact.prod
        (hasCompactSupport_tentCutoff hR).isCompact) fun p hp ↦
      ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hp)),
        subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp))⟩
  exact hprod.comp_homeomorph (Homeomorph.finTwoArrow : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ)

private lemma continuous_goeHessKernel_sq_comp {α : Type*} [TopologicalSpace α] {η : ℝ}
    (hη : 0 < η) {u v : α → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ goeHessKernel η (u x) (v x) ^ 2) := by
  have h : Continuous (fun x ↦ goeHessKernel η (u x) (v x)) :=
    (continuous_goeHessKernel hη).comp (hu.prodMk hv)
  exact h.pow 2

private lemma goeHessKernel_diag_sq_le_cauchy {η : ℝ} (hη : 0 < η) (x : ℝ) :
    goeHessKernel η x x ^ 2 ≤ (4 / η ^ 5) * (η / (x ^ 2 + η ^ 2)) := by
  have h := goeHessKernel_diag_sq_le hη x
  have hden : 0 < x ^ 2 + η ^ 2 := by positivity
  have hrhs : (4 / η ^ 5) * (η / (x ^ 2 + η ^ 2)) = 4 / (η ^ 4 * (x ^ 2 + η ^ 2)) := by
    field_simp [hη.ne', hden.ne']
  refine h.trans ?_
  rw [mul_one_div, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hle : (η ^ 2) ^ 2 ≤ (x ^ 2 + η ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg η) (by nlinarith [sq_nonneg x]) 2
  nlinarith [mul_le_mul_of_nonneg_right hle hden.le]

private irreducible_def goeUnfoldedEv (N : ℕ) (ρ : ℝ)
    (g : Fin N × Fin N → ℝ) (j : Fin N) : ℝ :=
  (N : ℝ) * ρ * (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
    (j.cast (Fintype.card_fin N).symm)

private lemma continuous_goe_eigenvalue {N : ℕ} (j : Fin N) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦
      (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
        (j.cast (Fintype.card_fin N).symm)) := by
  have hcont_ev : Continuous (fun g : Fin N × Fin N → ℝ ↦
      (⟨gaussianEnsemble 1 N g, isHermitian_gaussianEnsemble 1 N g⟩ :
        {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
    Continuous.subtype_mk (by
      rw [show (gaussianEnsemble 1 N :
          (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ) =
        fun g ↦ ∑ p : Fin N × Fin N, (g p : ℂ) • goeBasis p from
          funext goe_eq_sum_goeBasis]
      exact continuous_finsetSum _ fun p _ ↦
        (Complex.continuous_ofReal.comp (continuous_apply p)).smul continuous_const) _
  exact (continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp hcont_ev)

private lemma continuous_goeUnfoldedEv {N : ℕ} (ρ : ℝ) (j : Fin N) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ goeUnfoldedEv N ρ g j) := by
  simp_rw [goeUnfoldedEv_def]
  exact continuous_const.mul (continuous_goe_eigenvalue j)

private lemma memLp_goe_sum {N : ℕ} {ρ : ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    {B : ℝ} (hf_bdd : ∀ x, |f x| ≤ B) :
    MemLp (fun g ↦ ∑ j : Fin N, f (goeUnfoldedEv N ρ g j)) 2 (gaussianMatrixMeasure N) := by
  have hcont : Continuous (fun g ↦ ∑ j : Fin N, f (goeUnfoldedEv N ρ g j)) :=
    continuous_finsetSum _ fun j _ ↦ hf_cont.comp (continuous_goeUnfoldedEv ρ j)
  refine MemLp.of_bound hcont.aestronglyMeasurable ((N : ℝ) * B) (.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |∑ j : Fin N, f (goeUnfoldedEv N ρ g j)|
      ≤ ∑ j : Fin N, |f (goeUnfoldedEv N ρ g j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, B := Finset.sum_le_sum fun _ _ ↦ hf_bdd _
    _ = (N : ℝ) * B := by simp

private lemma integrable_goe_sum {N : ℕ} {ρ : ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    {B : ℝ} (hf_bdd : ∀ x, |f x| ≤ B) :
    Integrable (fun g ↦ ∑ j : Fin N, f (goeUnfoldedEv N ρ g j)) (gaussianMatrixMeasure N) :=
  (memLp_goe_sum hf_cont hf_bdd).integrable one_le_two

private lemma integrable_goe_sum_sq {N : ℕ} {ρ : ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    {B : ℝ} (hf_bdd : ∀ x, |f x| ≤ B) :
    Integrable (fun g ↦ (∑ j : Fin N, f (goeUnfoldedEv N ρ g j)) ^ 2)
      (gaussianMatrixMeasure N) :=
  (memLp_goe_sum hf_cont hf_bdd).integrable_sq

private lemma goe_im_resolvent_eq_cauchy_sum {N : ℕ} [NeZero N] {ρ η : ℝ} (hρ : 0 < ρ)
    (hη : 0 < η) (g : Fin N × Fin N → ℝ) :
    (N : ℝ)⁻¹ *
      ((gaussianEnsemble 1 N g -
        (Complex.I * ((η / ((N : ℝ) * ρ) : ℝ) : ℂ)) • 1)⁻¹.trace).im =
      ρ * ∑ j : Fin N, η / (goeUnfoldedEv N ρ g j ^ 2 + η ^ 2) := by
  set y : ℝ := η / ((N : ℝ) * ρ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hz : (Complex.I * (y : ℂ)).im ≠ 0 := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    exact div_ne_zero hη.ne' (mul_ne_zero hNpos.ne' hρ.ne')
  have hspec := trace_resolvent_pow_mul_conj_eq_sum (isHermitian_gaussianEnsemble 1 N g) hz 1 0
  simp only [pow_one, pow_zero, mul_one] at hspec
  rw [hspec, Complex.im_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set t : ℝ :=
    (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ (j.cast (Fintype.card_fin N).symm)
  have him : (((t : ℂ) - Complex.I * y)⁻¹).im = y / (t ^ 2 + y ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hev_t : goeUnfoldedEv N ρ g j = (N : ℝ) * ρ * t := goeUnfoldedEv_def N ρ g j
  rw [him, hev_t]; dsimp only [y]
  have hden1 : t ^ 2 + (η / ((N : ℝ) * ρ)) ^ 2 ≠ 0 := by positivity
  have hden2 : ((N : ℝ) * ρ * t) ^ 2 + η ^ 2 ≠ 0 := by positivity
  field_simp [hNpos.ne', hρ.ne', hden1, hden2]

private lemma goe_cauchy_sum_sq_integral_le {N : ℕ} [NeZero N] {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : 3 * ρ ≤ L) :
    ∫ g, (∑ j : Fin N, L / (goeUnfoldedEv N ρ g j ^ 2 + L ^ 2)) ^ 2
      ∂gaussianMatrixMeasure N ≤ 12 / ρ ^ 2 := by
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hy : 3 / (N : ℝ) ≤ L / ((N : ℝ) * ρ) := by
    rw [div_le_div_iff₀ hNpos (mul_pos hNpos hρ)]; nlinarith
  have hsd := goe_im_resolvent_sq_integral_le (N := N) hy
  have hpt : ∀ g, ((N : ℝ)⁻¹ *
      ((gaussianEnsemble 1 N g -
        (Complex.I * ((L / ((N : ℝ) * ρ) : ℝ) : ℂ)) • 1)⁻¹.trace).im) ^ 2 =
      ρ ^ 2 * (∑ j : Fin N, L / (goeUnfoldedEv N ρ g j ^ 2 + L ^ 2)) ^ 2 := fun g ↦ by
    rw [goe_im_resolvent_eq_cauchy_sum hρ hLpos g]; ring
  rw [integral_congr_ae (.of_forall hpt), integral_const_mul] at hsd
  rw [le_div_iff₀ (sq_pos_of_pos hρ)]; linarith

private lemma cauchy_lorentz_le_inv {η : ℝ} (hη : 0 < η) (x : ℝ) :
    η / (x ^ 2 + η ^ 2) ≤ η⁻¹ := by
  rw [div_le_iff₀ (by positivity)]; nlinarith [inv_mul_cancel₀ hη.ne', sq_nonneg x]

private lemma goe_cauchy_sum_integral_le {N : ℕ} [NeZero N] {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : 3 * ρ ≤ L) :
    ∫ g, ∑ j : Fin N, L / (goeUnfoldedEv N ρ g j ^ 2 + L ^ 2)
      ∂gaussianMatrixMeasure N ≤ 4 / ρ := by
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set S : (Fin N × Fin N → ℝ) → ℝ :=
    fun g ↦ ∑ j : Fin N, L / (goeUnfoldedEv N ρ g j ^ 2 + L ^ 2)
  have hmem : MemLp S 2 (gaussianMatrixMeasure N) :=
    memLp_goe_sum (continuous_cauchy_lorentz hLpos) (B := L⁻¹) fun x ↦ by
      rw [abs_of_nonneg (by positivity)]; exact cauchy_lorentz_le_inv hLpos x
  have hnn : 0 ≤ variance S (gaussianMatrixMeasure N) := variance_nonneg _ _
  rw [variance_eq_sub hmem] at hnn
  have hsq : ∫ g, (S ^ 2) g ∂gaussianMatrixMeasure N =
      ∫ g, S g ^ 2 ∂gaussianMatrixMeasure N := rfl
  have h2 := goe_cauchy_sum_sq_integral_le (N := N) hρ hL
  have hle_sq : (∫ g, S g ∂gaussianMatrixMeasure N) ^ 2 ≤ (4 / ρ) ^ 2 := by
    have h16 : 12 / ρ ^ 2 ≤ (4 / ρ) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ρ)
    dsimp only [S] at hnn hsq ⊢; linarith
  exact (abs_le_of_sq_le_sq' hle_sq (by positivity)).2

private lemma tail_cauchy_le {η R : ℝ} (hη : 0 < η) (hR : η ≤ R) (x : ℝ) :
    (1 - tentCutoff R x) * (η / (x ^ 2 + η ^ 2)) ≤
      (2 * η / R) * (R / (x ^ 2 + R ^ 2)) := by
  have hR_pos : 0 < R := lt_of_lt_of_le hη hR
  by_cases hx : |x| ≤ R
  · rw [tentCutoff_eq_one hR_pos hx, sub_self, zero_mul]; positivity
  · push Not at hx
    have hx2 : R ^ 2 ≤ x ^ 2 := by nlinarith [sq_abs x]
    calc (1 - tentCutoff R x) * (η / (x ^ 2 + η ^ 2))
        ≤ 1 * (η / (x ^ 2 + η ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith [tentCutoff_nonneg R x]) (by positivity)
      _ = η / (x ^ 2 + η ^ 2) := one_mul _
      _ ≤ 2 * η / (x ^ 2 + R ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg x, sq_nonneg η, hη]
      _ = (2 * η / R) * (R / (x ^ 2 + R ^ 2)) := by field_simp [hR_pos.ne']

private lemma goe_cauchy_tail_sq_integral_le {N : ℕ} [NeZero N] {ρ η R : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (hR : max (3 * ρ) η ≤ R) :
    ∫ g, (∑ j : Fin N, (1 - tentCutoff R (goeUnfoldedEv N ρ g j)) *
        (η / (goeUnfoldedEv N ρ g j ^ 2 + η ^ 2))) ^ 2 ∂gaussianMatrixMeasure N ≤
      48 * η ^ 2 / (ρ ^ 2 * R ^ 2) := by
  have hR_3ρ : 3 * ρ ≤ R := (le_max_left _ _).trans hR
  have hR_η : η ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := lt_of_lt_of_le hη hR_η
  let tail : ℝ → ℝ := fun x ↦ (1 - tentCutoff R x) * (η / (x ^ 2 + η ^ 2))
  have htail_nn : ∀ x : ℝ, 0 ≤ tail x := fun x ↦
    mul_nonneg (sub_nonneg.mpr (tentCutoff_le_one R x)) (by positivity)
  have hint_tail : Integrable (fun g ↦ (∑ j : Fin N, tail (goeUnfoldedEv N ρ g j)) ^ 2)
      (gaussianMatrixMeasure N) :=
    integrable_goe_sum_sq
      ((continuous_const.sub (continuous_tentCutoff R)).mul (continuous_cauchy_lorentz hη))
      (B := η⁻¹) fun x ↦ by
        rw [abs_of_nonneg (htail_nn x)]
        exact (mul_le_of_le_one_left (by positivity)
          (by linarith [tentCutoff_nonneg R x])).trans (cauchy_lorentz_le_inv hη x)
  have hint_R : Integrable
      (fun g ↦ (∑ j : Fin N, R / (goeUnfoldedEv N ρ g j ^ 2 + R ^ 2)) ^ 2)
      (gaussianMatrixMeasure N) :=
    integrable_goe_sum_sq (continuous_cauchy_lorentz hR_pos) (B := R⁻¹) fun x ↦ by
      rw [abs_of_nonneg (by positivity)]; exact cauchy_lorentz_le_inv hR_pos x
  have hmono : ∫ g, (∑ j : Fin N, tail (goeUnfoldedEv N ρ g j)) ^ 2
      ∂gaussianMatrixMeasure N ≤
      (2 * η / R) ^ 2 *
        ∫ g, (∑ j : Fin N, R / (goeUnfoldedEv N ρ g j ^ 2 + R ^ 2)) ^ 2
          ∂gaussianMatrixMeasure N := by
    rw [← integral_const_mul]
    refine integral_mono hint_tail (hint_R.const_mul _) fun g ↦ ?_
    have hsum : ∑ j : Fin N, tail (goeUnfoldedEv N ρ g j) ≤
        (2 * η / R) * ∑ j : Fin N, R / (goeUnfoldedEv N ρ g j ^ 2 + R ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦ tail_cauchy_le hη hR_η _
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ htail_nn _) hsum 2
    linarith [mul_pow (2 * η / R)
      (∑ j : Fin N, R / (goeUnfoldedEv N ρ g j ^ 2 + R ^ 2)) 2]
  calc ∫ g, (∑ j : Fin N, tail (goeUnfoldedEv N ρ g j)) ^ 2 ∂gaussianMatrixMeasure N
      ≤ (2 * η / R) ^ 2 * (12 / ρ ^ 2) :=
        hmono.trans (mul_le_mul_of_nonneg_left
          (goe_cauchy_sum_sq_integral_le (N := N) hρ hR_3ρ) (sq_nonneg _))
    _ = 48 * η ^ 2 / (ρ ^ 2 * R ^ 2) := by field_simp [hρ.ne', hR_pos.ne']; ring

private lemma hessian_tail_pointwise_le {η R : ℝ} (hη : 0 < η) (hR : η ≤ R) (x w : ℝ) :
    (1 - tentCutoff R x * tentCutoff R w) * goeHessKernel η x w ^ 2 ≤
      (8 / (η ^ 3 * R)) * ((R / (x ^ 2 + R ^ 2)) * (η / (w ^ 2 + η ^ 2)) +
        (η / (x ^ 2 + η ^ 2)) * (R / (w ^ 2 + R ^ 2))) := by
  have hR_pos : 0 < R := lt_of_lt_of_le hη hR
  have h1 : 1 - tentCutoff R x * tentCutoff R w ≤
      (1 - tentCutoff R x) + (1 - tentCutoff R w) := by
    nlinarith [tentCutoff_nonneg R x, tentCutoff_le_one R x,
      tentCutoff_nonneg R w, tentCutoff_le_one R w]
  have hK := goeHessKernel_sq_le η x w
  have hbound1 : ∀ t : ℝ,
      1 / (t ^ 2 + η ^ 2) ^ 2 ≤ (1 / η ^ 3) * (η / (t ^ 2 + η ^ 2)) := fun t ↦ by
    rw [show (1 / η ^ 3) * (η / (t ^ 2 + η ^ 2)) = 1 / (η ^ 2 * (t ^ 2 + η ^ 2)) by
      field_simp [hη.ne']]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg t])
  have hbound0 : ∀ t : ℝ, 1 / (t ^ 2 + η ^ 2) = (1 / η) * (η / (t ^ 2 + η ^ 2)) :=
    fun _ ↦ by field_simp [hη.ne']
  have hK_simple : goeHessKernel η x w ^ 2 ≤
      (4 / η ^ 4) * ((η / (x ^ 2 + η ^ 2)) * (η / (w ^ 2 + η ^ 2))) := by
    have ha : 1 / (x ^ 2 + η ^ 2) * (1 / (w ^ 2 + η ^ 2) ^ 2) ≤
        (1 / η ^ 4) * ((η / (x ^ 2 + η ^ 2)) * (η / (w ^ 2 + η ^ 2))) := by
      calc 1 / (x ^ 2 + η ^ 2) * (1 / (w ^ 2 + η ^ 2) ^ 2)
          ≤ ((1 / η) * (η / (x ^ 2 + η ^ 2))) *
              ((1 / η ^ 3) * (η / (w ^ 2 + η ^ 2))) := by
            rw [← hbound0 x]; exact mul_le_mul_of_nonneg_left (hbound1 w) (by positivity)
        _ = (1 / η ^ 4) * ((η / (x ^ 2 + η ^ 2)) * (η / (w ^ 2 + η ^ 2))) := by ring
    have hb : 1 / (x ^ 2 + η ^ 2) ^ 2 * (1 / (w ^ 2 + η ^ 2)) ≤
        (1 / η ^ 4) * ((η / (x ^ 2 + η ^ 2)) * (η / (w ^ 2 + η ^ 2))) := by
      calc 1 / (x ^ 2 + η ^ 2) ^ 2 * (1 / (w ^ 2 + η ^ 2))
          ≤ ((1 / η ^ 3) * (η / (x ^ 2 + η ^ 2))) *
              ((1 / η) * (η / (w ^ 2 + η ^ 2))) := by
            rw [← hbound0 w]; exact mul_le_mul_of_nonneg_right (hbound1 x) (by positivity)
        _ = (1 / η ^ 4) * ((η / (x ^ 2 + η ^ 2)) * (η / (w ^ 2 + η ^ 2))) := by ring
    calc goeHessKernel η x w ^ 2
        ≤ 2 * (1 / (x ^ 2 + η ^ 2) * (1 / (w ^ 2 + η ^ 2) ^ 2)) +
            2 * (1 / (x ^ 2 + η ^ 2) ^ 2 * (1 / (w ^ 2 + η ^ 2))) := by linarith
      _ ≤ 2 * ((1 / η ^ 4) * ((η / (x ^ 2 + η ^ 2)) * (η / (w ^ 2 + η ^ 2)))) +
            2 * ((1 / η ^ 4) * ((η / (x ^ 2 + η ^ 2)) * (η / (w ^ 2 + η ^ 2)))) :=
          add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
            (mul_le_mul_of_nonneg_left hb (by norm_num))
      _ = (4 / η ^ 4) * ((η / (x ^ 2 + η ^ 2)) * (η / (w ^ 2 + η ^ 2))) := by ring
  have hstep1 : (1 - tentCutoff R x * tentCutoff R w) * goeHessKernel η x w ^ 2 ≤
      ((1 - tentCutoff R x) + (1 - tentCutoff R w)) *
        ((4 / η ^ 4) * ((η / (x ^ 2 + η ^ 2)) * (η / (w ^ 2 + η ^ 2)))) :=
    (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hK_simple
        (add_nonneg (sub_nonneg.mpr (tentCutoff_le_one R x))
          (sub_nonneg.mpr (tentCutoff_le_one R w))))
  refine hstep1.trans ?_
  have hfac1 : ((1 - tentCutoff R x) + (1 - tentCutoff R w)) *
      ((4 / η ^ 4) * ((η / (x ^ 2 + η ^ 2)) * (η / (w ^ 2 + η ^ 2)))) =
      (4 / η ^ 4) * (((1 - tentCutoff R x) * (η / (x ^ 2 + η ^ 2))) *
        (η / (w ^ 2 + η ^ 2)) +
        (η / (x ^ 2 + η ^ 2)) * ((1 - tentCutoff R w) * (η / (w ^ 2 + η ^ 2)))) := by ring
  rw [← show (4 / η ^ 4) * (2 * η / R) = 8 / (η ^ 3 * R) by
      field_simp [hη.ne', hR_pos.ne']; ring, hfac1,
    show (4 / η ^ 4) * (2 * η / R) *
        ((R / (x ^ 2 + R ^ 2)) * (η / (w ^ 2 + η ^ 2)) +
          (η / (x ^ 2 + η ^ 2)) * (R / (w ^ 2 + R ^ 2))) =
      (4 / η ^ 4) * (((2 * η / R) * (R / (x ^ 2 + R ^ 2))) * (η / (w ^ 2 + η ^ 2)) +
        (η / (x ^ 2 + η ^ 2)) * ((2 * η / R) * (R / (w ^ 2 + R ^ 2)))) by ring]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (tail_cauchy_le hη hR x) (by positivity))
      (mul_le_mul_of_nonneg_left (tail_cauchy_le hη hR w) (by positivity))) (by positivity)

private lemma sum_prod_symm_eq {ι : Type*} (s : Finset ι) (c : ℝ) (u v : ι → ℝ) :
    ∑ j ∈ s, ∑ k ∈ s, c * (u j * v k + v j * u k) =
      c * (2 * ((∑ j ∈ s, u j) * (∑ k ∈ s, v k))) := by
  have h (a b : ι → ℝ) : ∑ j ∈ s, ∑ k ∈ s, c * (a j * b k) =
      c * ((∑ j ∈ s, a j) * (∑ k ∈ s, b k)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h u v, h v u]; ring

private lemma hessian_tail_sum_le {N : ℕ} {η R : ℝ} (hη : 0 < η) (hR : η ≤ R)
    (v : Fin N → ℝ) :
    ∑ j : Fin N, ∑ k : Fin N,
        (1 - tentCutoff R (v j) * tentCutoff R (v k)) * goeHessKernel η (v j) (v k) ^ 2 ≤
      (8 / (η ^ 3 * R)) *
        ((∑ j : Fin N, R / (v j ^ 2 + R ^ 2)) ^ 2 +
          (∑ j : Fin N, η / (v j ^ 2 + η ^ 2)) ^ 2) := by
  have hR_pos : 0 < R := lt_of_lt_of_le hη hR
  have hstep : ∑ j : Fin N, ∑ k : Fin N,
        (1 - tentCutoff R (v j) * tentCutoff R (v k)) * goeHessKernel η (v j) (v k) ^ 2 ≤
      ∑ j : Fin N, ∑ k : Fin N, (8 / (η ^ 3 * R)) *
        ((R / (v j ^ 2 + R ^ 2)) * (η / (v k ^ 2 + η ^ 2)) +
          (η / (v j ^ 2 + η ^ 2)) * (R / (v k ^ 2 + R ^ 2))) :=
    Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
      hessian_tail_pointwise_le hη hR _ _
  have hfact := sum_prod_symm_eq Finset.univ (8 / (η ^ 3 * R))
    (fun j : Fin N ↦ R / (v j ^ 2 + R ^ 2)) (fun k : Fin N ↦ η / (v k ^ 2 + η ^ 2))
  refine (hstep.trans_eq hfact).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith [sq_nonneg ((∑ j : Fin N, R / (v j ^ 2 + R ^ 2)) -
    ∑ j : Fin N, η / (v j ^ 2 + η ^ 2))]

private lemma goe_hessian_tail_integral_le {N : ℕ} [NeZero N] {ρ η R : ℝ}
    (hρ : 0 < ρ) (hη : 3 * ρ ≤ η) (hR : η ≤ R) :
    ∫ g, ∑ j : Fin N, ∑ k : Fin N,
        (1 - tentCutoff R (goeUnfoldedEv N ρ g j) * tentCutoff R (goeUnfoldedEv N ρ g k)) *
          goeHessKernel η (goeUnfoldedEv N ρ g j) (goeUnfoldedEv N ρ g k) ^ 2
        ∂gaussianMatrixMeasure N ≤
      192 / (ρ ^ 2 * η ^ 3 * R) := by
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hR_pos : 0 < R := lt_of_lt_of_le hη_pos hR
  have hint_SR : Integrable
      (fun g ↦ (∑ j : Fin N, R / (goeUnfoldedEv N ρ g j ^ 2 + R ^ 2)) ^ 2)
      (gaussianMatrixMeasure N) :=
    integrable_goe_sum_sq (continuous_cauchy_lorentz hR_pos) (B := R⁻¹) fun x ↦ by
      rw [abs_of_nonneg (by positivity)]; exact cauchy_lorentz_le_inv hR_pos x
  have hint_Sη : Integrable
      (fun g ↦ (∑ j : Fin N, η / (goeUnfoldedEv N ρ g j ^ 2 + η ^ 2)) ^ 2)
      (gaussianMatrixMeasure N) :=
    integrable_goe_sum_sq (continuous_cauchy_lorentz hη_pos) (B := η⁻¹) fun x ↦ by
      rw [abs_of_nonneg (by positivity)]; exact cauchy_lorentz_le_inv hη_pos x
  have hcont_F : Continuous (fun g ↦ ∑ j : Fin N, ∑ k : Fin N,
      (1 - tentCutoff R (goeUnfoldedEv N ρ g j) * tentCutoff R (goeUnfoldedEv N ρ g k)) *
        goeHessKernel η (goeUnfoldedEv N ρ g j) (goeUnfoldedEv N ρ g k) ^ 2) :=
    continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
      (continuous_const.sub (((continuous_tentCutoff R).comp (continuous_goeUnfoldedEv ρ j)).mul
        ((continuous_tentCutoff R).comp (continuous_goeUnfoldedEv ρ k)))).mul
        (continuous_goeHessKernel_sq_comp hη_pos (continuous_goeUnfoldedEv ρ j)
          (continuous_goeUnfoldedEv ρ k))
  have hdom_int := (hint_SR.add hint_Sη).const_mul (8 / (η ^ 3 * R))
  have hint_F := hdom_int.mono' hcont_F.aestronglyMeasurable (.of_forall fun g ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (one_sub_tentCutoff_mul_nonneg R _ _) (sq_nonneg _))]
    exact hessian_tail_sum_le hη_pos hR (goeUnfoldedEv N ρ g))
  have hmono : ∫ g, ∑ j : Fin N, ∑ k : Fin N,
        (1 - tentCutoff R (goeUnfoldedEv N ρ g j) * tentCutoff R (goeUnfoldedEv N ρ g k)) *
          goeHessKernel η (goeUnfoldedEv N ρ g j) (goeUnfoldedEv N ρ g k) ^ 2
        ∂gaussianMatrixMeasure N ≤
      (8 / (η ^ 3 * R)) *
        ((∫ g, (∑ j : Fin N, R / (goeUnfoldedEv N ρ g j ^ 2 + R ^ 2)) ^ 2
            ∂gaussianMatrixMeasure N) +
          (∫ g, (∑ j : Fin N, η / (goeUnfoldedEv N ρ g j ^ 2 + η ^ 2)) ^ 2
            ∂gaussianMatrixMeasure N)) := by
    rw [← integral_add hint_SR hint_Sη, ← integral_const_mul]
    exact integral_mono hint_F hdom_int fun g ↦
      hessian_tail_sum_le hη_pos hR (goeUnfoldedEv N ρ g)
  calc _ ≤ (8 / (η ^ 3 * R)) * (12 / ρ ^ 2 + 12 / ρ ^ 2) :=
        hmono.trans (mul_le_mul_of_nonneg_left
          (add_le_add (goe_cauchy_sum_sq_integral_le (N := N) hρ (hη.trans hR))
            (goe_cauchy_sum_sq_integral_le (N := N) hρ hη)) (by positivity))
    _ = 192 / (ρ ^ 2 * η ^ 3 * R) := by field_simp [hρ.ne', hη_pos.ne', hR_pos.ne']; ring

private lemma goeSlopeKernel_sq_le_cauchy {η : ℝ} (hη : 0 < η) (x : ℝ) :
    goeSlopeKernel η x ^ 2 ≤ (1 / η ^ 2) * (η / (x ^ 2 + η ^ 2)) ^ 2 := by
  rw [goeSlopeKernel_def]
  have hden : 0 < x ^ 2 + η ^ 2 := by positivity
  rw [show (2 * η * x / (x ^ 2 + η ^ 2) ^ 2) ^ 2 =
      4 * η ^ 2 * x ^ 2 / (x ^ 2 + η ^ 2) ^ 4 by rw [div_pow, ← pow_mul]; ring,
    show (1 / η ^ 2) * (η / (x ^ 2 + η ^ 2)) ^ 2 =
      1 / (x ^ 2 + η ^ 2) ^ 2 by rw [div_pow]; field_simp [hη.ne', hden.ne'],
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : 4 * η ^ 2 * x ^ 2 ≤ (x ^ 2 + η ^ 2) ^ 2 := by nlinarith [sq_nonneg (x ^ 2 - η ^ 2)]
  have h4 : (x ^ 2 + η ^ 2) ^ 4 = (x ^ 2 + η ^ 2) ^ 2 * (x ^ 2 + η ^ 2) ^ 2 := by ring
  nlinarith [sq_pos_of_pos hden,
    mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (x ^ 2 + η ^ 2) ^ 2)]

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) : ∑ j ∈ s, a j ^ 2 ≤ (∑ j ∈ s, a j) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs, add_sq]
    nlinarith [ha x (Finset.mem_insert_self x s),
      Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj),
      ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)]

private lemma goe_slope_sum_integral_le {N : ℕ} [NeZero N] {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 3 * ρ ≤ η) :
    ∫ g, ∑ j : Fin N, goeSlopeKernel η (goeUnfoldedEv N ρ g j) ^ 2
      ∂gaussianMatrixMeasure N ≤ 12 / (ρ ^ 2 * η ^ 2) := by
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hint_Sη : Integrable
      (fun g ↦ (∑ j : Fin N, η / (goeUnfoldedEv N ρ g j ^ 2 + η ^ 2)) ^ 2)
      (gaussianMatrixMeasure N) :=
    integrable_goe_sum_sq (continuous_cauchy_lorentz hη_pos) (B := η⁻¹) fun x ↦ by
      rw [abs_of_nonneg (by positivity)]; exact cauchy_lorentz_le_inv hη_pos x
  have hcont_lhs : Continuous
      (fun g ↦ ∑ j : Fin N, goeSlopeKernel η (goeUnfoldedEv N ρ g j) ^ 2) :=
    continuous_finsetSum _ fun j _ ↦
      ((continuous_goeSlopeKernel hη_pos).comp (continuous_goeUnfoldedEv ρ j)).pow 2
  have hsum_le : ∀ g, ∑ j : Fin N, goeSlopeKernel η (goeUnfoldedEv N ρ g j) ^ 2 ≤
      (1 / η ^ 2) * (∑ j : Fin N, η / (goeUnfoldedEv N ρ g j ^ 2 + η ^ 2)) ^ 2 :=
    fun g ↦ (Finset.sum_le_sum fun _ _ ↦ goeSlopeKernel_sq_le_cauchy hη_pos _).trans
      ((Finset.mul_sum _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum _ _ fun _ _ ↦ by positivity)
          (by positivity)))
  have hint_lhs := (hint_Sη.const_mul (1 / η ^ 2)).mono' hcont_lhs.aestronglyMeasurable
    (.of_forall fun g ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsum_le g)
  calc ∫ g, ∑ j : Fin N, goeSlopeKernel η (goeUnfoldedEv N ρ g j) ^ 2
        ∂gaussianMatrixMeasure N
      ≤ (1 / η ^ 2) * ∫ g, (∑ j : Fin N, η / (goeUnfoldedEv N ρ g j ^ 2 + η ^ 2)) ^ 2
          ∂gaussianMatrixMeasure N := by
        rw [← integral_const_mul]; exact integral_mono hint_lhs (hint_Sη.const_mul _) hsum_le
    _ ≤ (1 / η ^ 2) * (12 / ρ ^ 2) :=
        mul_le_mul_of_nonneg_left (goe_cauchy_sum_sq_integral_le (N := N) hρ hη) (by positivity)
    _ = 12 / (ρ ^ 2 * η ^ 2) := by field_simp [hρ.ne', hη_pos.ne']

private lemma goe_hess_diag_sum_integral_le {N : ℕ} [NeZero N] {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 3 * ρ ≤ η) :
    ∫ g, ∑ j : Fin N,
        goeHessKernel η (goeUnfoldedEv N ρ g j) (goeUnfoldedEv N ρ g j) ^ 2
      ∂gaussianMatrixMeasure N ≤ 16 / (ρ * η ^ 5) := by
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hint_Sη : Integrable
      (fun g ↦ ∑ j : Fin N, η / (goeUnfoldedEv N ρ g j ^ 2 + η ^ 2))
      (gaussianMatrixMeasure N) :=
    integrable_goe_sum (continuous_cauchy_lorentz hη_pos) (B := η⁻¹) fun x ↦ by
      rw [abs_of_nonneg (by positivity)]; exact cauchy_lorentz_le_inv hη_pos x
  have hcont_lhs : Continuous (fun g ↦ ∑ j : Fin N,
      goeHessKernel η (goeUnfoldedEv N ρ g j) (goeUnfoldedEv N ρ g j) ^ 2) :=
    continuous_finsetSum _ fun j _ ↦
      continuous_goeHessKernel_sq_comp hη_pos (continuous_goeUnfoldedEv ρ j)
        (continuous_goeUnfoldedEv ρ j)
  have hsum_le : ∀ g,
      ∑ j : Fin N, goeHessKernel η (goeUnfoldedEv N ρ g j) (goeUnfoldedEv N ρ g j) ^ 2 ≤
        (4 / η ^ 5) * ∑ j : Fin N, η / (goeUnfoldedEv N ρ g j ^ 2 + η ^ 2) := fun g ↦
    (Finset.sum_le_sum fun _ _ ↦ goeHessKernel_diag_sq_le_cauchy hη_pos _).trans_eq
      (Finset.mul_sum _ _ _).symm
  have hint_lhs := (hint_Sη.const_mul (4 / η ^ 5)).mono' hcont_lhs.aestronglyMeasurable
    (.of_forall fun g ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsum_le g)
  calc ∫ g, ∑ j : Fin N,
        goeHessKernel η (goeUnfoldedEv N ρ g j) (goeUnfoldedEv N ρ g j) ^ 2
        ∂gaussianMatrixMeasure N
      ≤ (4 / η ^ 5) * ∫ g, ∑ j : Fin N, η / (goeUnfoldedEv N ρ g j ^ 2 + η ^ 2)
          ∂gaussianMatrixMeasure N := by
        rw [← integral_const_mul]; exact integral_mono hint_lhs (hint_Sη.const_mul _) hsum_le
    _ ≤ (4 / η ^ 5) * (4 / ρ) :=
        mul_le_mul_of_nonneg_left (goe_cauchy_sum_integral_le (N := N) hρ hη) (by positivity)
    _ = 16 / (ρ * η ^ 5) := by field_simp [hρ.ne', hη_pos.ne']; ring

end TailDomination

/-! ### Section 2: Asymptotic GOE vs. GUE bulk sine-kernel refutation -/

section Refutation

private lemma variance_add_le_two_mul_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    variance (X + Y) μ ≤ (1 + ε) * variance X μ + (1 + ε⁻¹) * ∫ ω, Y ω ^ 2 ∂μ := by
  have hXY : MemLp (X + Y) 2 μ := hX.add hY
  set mX := ∫ ω, X ω ∂μ
  set mY := ∫ ω, Y ω ∂μ
  have hvarX : variance X μ = ∫ ω, (X ω - mX) ^ 2 ∂μ := variance_eq_integral hX.aemeasurable
  have hvarY : variance Y μ = ∫ ω, (Y ω - mY) ^ 2 ∂μ := variance_eq_integral hY.aemeasurable
  have hvarXY : variance (X + Y) μ = ∫ ω, ((X ω - mX) + (Y ω - mY)) ^ 2 ∂μ := by
    rw [variance_eq_integral hXY.aemeasurable]
    have hm : ∫ ω, (X + Y) ω ∂μ = mX + mY :=
      integral_add (hX.integrable one_le_two) (hY.integrable one_le_two)
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    change (X ω + Y ω - ∫ x, (X + Y) x ∂μ) ^ 2 = ((X ω - mX) + (Y ω - mY)) ^ 2
    rw [hm]; ring
  have hYvar_le : variance Y μ ≤ ∫ ω, Y ω ^ 2 ∂μ := by
    rw [variance_eq_sub hY]
    have hsq : ∫ ω, (Y ^ 2) ω ∂μ = ∫ ω, Y ω ^ 2 ∂μ := rfl
    rw [hsq]; linarith [sq_nonneg mY]
  have hXc : MemLp (fun ω ↦ X ω - mX) 2 μ := hX.sub (memLp_const mX)
  have hYc : MemLp (fun ω ↦ Y ω - mY) 2 μ := hY.sub (memLp_const mY)
  have hpt : ∀ ω, ((X ω - mX) + (Y ω - mY)) ^ 2 ≤
      (1 + ε) * (X ω - mX) ^ 2 + (1 + ε⁻¹) * (Y ω - mY) ^ 2 := fun ω ↦ by
    have h0 : 0 ≤ (Real.sqrt ε * (X ω - mX) - (Real.sqrt ε)⁻¹ * (Y ω - mY)) ^ 2 :=
      sq_nonneg _
    have hs : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hsi : (Real.sqrt ε)⁻¹ ^ 2 = ε⁻¹ := by rw [inv_pow, hs]
    have hprod : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne'
    have heq : (Real.sqrt ε * (X ω - mX) - (Real.sqrt ε)⁻¹ * (Y ω - mY)) ^ 2 =
        ε * (X ω - mX) ^ 2 - 2 * (X ω - mX) * (Y ω - mY) + ε⁻¹ * (Y ω - mY) ^ 2 := by
      calc (Real.sqrt ε * (X ω - mX) - (Real.sqrt ε)⁻¹ * (Y ω - mY)) ^ 2
          = Real.sqrt ε ^ 2 * (X ω - mX) ^ 2 -
              2 * (Real.sqrt ε * (Real.sqrt ε)⁻¹) * (X ω - mX) * (Y ω - mY) +
              (Real.sqrt ε)⁻¹ ^ 2 * (Y ω - mY) ^ 2 := by ring
        _ = ε * (X ω - mX) ^ 2 - 2 * (X ω - mX) * (Y ω - mY) +
              ε⁻¹ * (Y ω - mY) ^ 2 := by rw [hs, hsi, hprod]; ring
    linarith
  calc variance (X + Y) μ
      = ∫ ω, ((X ω - mX) + (Y ω - mY)) ^ 2 ∂μ := hvarXY
    _ ≤ ∫ ω, ((1 + ε) * (X ω - mX) ^ 2 + (1 + ε⁻¹) * (Y ω - mY) ^ 2) ∂μ :=
        integral_mono (hXc.add hYc).integrable_sq
          ((hXc.integrable_sq.const_mul _).add (hYc.integrable_sq.const_mul _)) hpt
    _ = (1 + ε) * variance X μ + (1 + ε⁻¹) * variance Y μ := by
        rw [integral_add (hXc.integrable_sq.const_mul _) (hYc.integrable_sq.const_mul _),
          integral_const_mul, integral_const_mul, ← hvarX, ← hvarY]
    _ ≤ (1 + ε) * variance X μ + (1 + ε⁻¹) * ∫ ω, Y ω ^ 2 ∂μ := by gcongr

private lemma integral_fin1_eq (f : ℝ → ℝ) :
    ∫ x : Fin 1 → ℝ, f (x 0) = ∫ x : ℝ, f x :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp' (g := f)

private lemma integral_fin2_eq (f : ℝ × ℝ → ℝ) :
    ∫ x : Fin 2 → ℝ, f (x 0, x 1) = ∫ p : ℝ × ℝ, f p ∂(volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).integral_comp' (g := f)

private lemma measurable_goe_entry {N : ℕ} (i j : Fin N) :
    Measurable (fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 1 N g i j) := by
  have hc : Continuous (fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 1 N g) := by
    rw [show (gaussianEnsemble 1 N : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ) =
      fun g ↦ ∑ p : Fin N × Fin N, (g p : ℂ) • goeBasis p from funext goe_eq_sum_goeBasis]
    exact continuous_finsetSum _ fun p _ ↦
      (Complex.continuous_ofReal.comp (continuous_apply p)).smul continuous_const
  exact ((continuous_apply j).comp ((continuous_apply i).comp hc)).measurable

private lemma variance_cutoff_tendsto {ρ : ℝ}
    (h1 : ∀ O : (Fin 1 → ℝ) → ℝ, Continuous O → HasCompactSupport O →
      Tendsto (fun N : ℕ ↦ ∫ g,
          empiricalCorrelationSum (gaussianEnsemble 1 (N + 1) g)
            (isHermitian_gaussianEnsemble 1 (N + 1) g) 1 0 ρ O
          ∂gaussianMatrixMeasure (N + 1))
        atTop (𝓝 (∫ x : Fin 1 → ℝ, O x * sineKernelCorrelation 1 x)))
    (h2 : ∀ O : (Fin 2 → ℝ) → ℝ, Continuous O → HasCompactSupport O →
      Tendsto (fun N : ℕ ↦ ∫ g,
          empiricalCorrelationSum (gaussianEnsemble 1 (N + 1) g)
            (isHermitian_gaussianEnsemble 1 (N + 1) g) 2 0 ρ O
          ∂gaussianMatrixMeasure (N + 1))
        atTop (𝓝 (∫ x : Fin 2 → ℝ, O x * sineKernelCorrelation 2 x)))
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun N : ℕ ↦
        variance (fun g ↦ dysonBulkLinearStatistic (gaussianEnsemble 1 (N + 1) g)
          (isHermitian_gaussianEnsemble 1 (N + 1) g) 0 ρ φ)
          (gaussianMatrixMeasure (N + 1)))
      atTop (𝓝 ((1 / 2 : ℝ) *
        ∫ x : ℝ, ∫ y : ℝ, (φ x - φ y) ^ 2 * sineKernel x y ^ 2)) := by
  have hvar_eq (N : ℕ) :
      variance (fun g ↦ dysonBulkLinearStatistic (gaussianEnsemble 1 (N + 1) g)
          (isHermitian_gaussianEnsemble 1 (N + 1) g) 0 ρ φ) (gaussianMatrixMeasure (N + 1)) =
        (∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (N + 1) g)
            (isHermitian_gaussianEnsemble 1 (N + 1) g) 1 0 ρ (fun x ↦ φ (x 0) ^ 2)
            ∂gaussianMatrixMeasure (N + 1)) +
        (∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (N + 1) g)
            (isHermitian_gaussianEnsemble 1 (N + 1) g) 2 0 ρ (fun x ↦ φ (x 0) * φ (x 1))
            ∂gaussianMatrixMeasure (N + 1)) -
        (∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (N + 1) g)
            (isHermitian_gaussianEnsemble 1 (N + 1) g) 1 0 ρ (fun x ↦ φ (x 0))
            ∂gaussianMatrixMeasure (N + 1)) ^ 2 :=
    variance_dysonBulkLinearStatistic_eq (isHermitian_gaussianEnsemble 1 (N + 1))
      measurable_goe_entry 0 ρ hφ_cont hφ_supp
  simp_rw [hvar_eq]
  have hO0_supp : HasCompactSupport (fun x : Fin 1 → ℝ ↦ φ (x 0)) :=
    hφ_supp.comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ)
  have hO1_supp : HasCompactSupport (fun x : Fin 1 → ℝ ↦ φ (x 0) ^ 2) :=
    (hφ_supp.comp_left (zero_pow two_ne_zero)).comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ)
  have hO2_supp : HasCompactSupport (fun x : Fin 2 → ℝ ↦ φ (x 0) * φ (x 1)) :=
    (HasCompactSupport.of_support_subset_isCompact (hφ_supp.isCompact.prod hφ_supp.isCompact)
      fun _ hp ↦ ⟨subset_tsupport φ (left_ne_zero_of_mul hp),
        subset_tsupport φ (right_ne_zero_of_mul hp)⟩).comp_homeomorph
      (Homeomorph.finTwoArrow : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ)
  have hlim := ((h1 _ (by fun_prop) hO1_supp).add (h2 _ (by fun_prop) hO2_supp)).sub
    ((h1 _ (by fun_prop) hO0_supp).pow 2)
  have hval :
      ((∫ x : Fin 1 → ℝ, φ (x 0) ^ 2 * sineKernelCorrelation 1 x) +
        (∫ x : Fin 2 → ℝ, φ (x 0) * φ (x 1) * sineKernelCorrelation 2 x)) -
      (∫ x : Fin 1 → ℝ, φ (x 0) * sineKernelCorrelation 1 x) ^ 2 =
      (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (φ x - φ y) ^ 2 * sineKernel x y ^ 2 := by
    have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
    have hφ_lp : MemLp φ 2 volume := hφ_cont.memLp_of_hasCompactSupport hφ_supp
    have hi0 : ∫ x : Fin 1 → ℝ, φ (x 0) * sineKernelCorrelation 1 x = ∫ x : ℝ, φ x := by
      simp_rw [sineKernelCorrelation_one, mul_one]; exact integral_fin1_eq φ
    have hi1 : ∫ x : Fin 1 → ℝ, φ (x 0) ^ 2 * sineKernelCorrelation 1 x =
        ∫ x : ℝ, φ x ^ 2 := by
      simp_rw [sineKernelCorrelation_one, mul_one]; exact integral_fin1_eq (fun x ↦ φ x ^ 2)
    have hi2 : ∫ x : Fin 2 → ℝ, φ (x 0) * φ (x 1) * sineKernelCorrelation 2 x =
        (∫ x : ℝ, φ x) ^ 2 - ∫ x : ℝ, ∫ y : ℝ, φ x * φ y * sineKernel x y ^ 2 := by
      simp_rw [sineKernelCorrelation_two]
      rw [integral_fin2_eq (fun p : ℝ × ℝ ↦ φ p.1 * φ p.2 * (1 - sineKernel p.1 p.2 ^ 2))]
      have hprod := hφ_int.mul_prod hφ_int
      have hbilin : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * φ p.2 * sineKernel p.1 p.2 ^ 2)
          (volume.prod volume) := by
        refine hprod.norm.mono'
          (hprod.aestronglyMeasurable.fun_mul (continuous_sineKernel.pow 2).aestronglyMeasurable)
          (.of_forall fun p ↦ ?_)
        have hk : sineKernel p.1 p.2 ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one p.1 p.2)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg (sineKernel p.1 p.2))]
        exact mul_le_of_le_one_right (abs_nonneg _) hk
      rw [show (fun p : ℝ × ℝ ↦ φ p.1 * φ p.2 * (1 - sineKernel p.1 p.2 ^ 2)) =
          fun p ↦ φ p.1 * φ p.2 - φ p.1 * φ p.2 * sineKernel p.1 p.2 ^ 2 from
        funext fun _ ↦ by ring, integral_sub hprod hbilin, integral_prod_mul, ← sq,
        integral_prod _ hbilin]
    rw [hi0, hi1, hi2, pairRepulsion_eq_diff_sq_sub hφ_int hφ_lp]; ring
  rwa [hval] at hlim

private lemma pairRepulsion_cutoff_le {η R : ℝ} (hη : 0 < η) (hR : η ≤ R) :
    (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ,
        (tentCutoff R x * (η / (x ^ 2 + η ^ 2)) -
          tentCutoff R y * (η / (y ^ 2 + η ^ 2))) ^ 2 * sineKernel x y ^ 2 ≤
      1 / (8 * η ^ 2) + 20 / R := by
  have hR_pos : 0 < R := lt_of_lt_of_le hη hR
  let φ : ℝ → ℝ := fun x ↦ tentCutoff R x * (η / (x ^ 2 + η ^ 2))
  let P : ℝ → ℝ := fun x ↦ η / (x ^ 2 + η ^ 2)
  let T : ℝ → ℝ := fun x ↦ (1 - tentCutoff R x) * P x
  have hφ_cont : Continuous φ := (continuous_tentCutoff R).mul (continuous_cauchy_lorentz hη)
  have hφ_supp : HasCompactSupport φ := (hasCompactSupport_tentCutoff hR_pos).mul_right
  have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have hφ_lp : MemLp φ 2 volume := hφ_cont.memLp_of_hasCompactSupport hφ_supp
  have hP_int : Integrable P volume := integrable_cauchy_lorentz hη
  have hP_lp : MemLp P 2 volume := memLp_cauchy_lorentz hη
  have hT_eq : T = fun x ↦ P x - φ x := funext fun x ↦ by dsimp only [T, P, φ]; ring
  have hT_int : Integrable T volume := hT_eq ▸ hP_int.sub hφ_int
  have hT_lp : MemLp T 2 volume := hT_eq ▸ hP_lp.sub hφ_lp
  have hT_sq_le : ∫ x : ℝ, T x ^ 2 ≤ 2 * Real.pi * η ^ 2 / R ^ 3 := by
    have hpt : ∀ x : ℝ, T x ^ 2 ≤ (4 * η ^ 2) * (1 / (x ^ 2 + R ^ 2) ^ 2) := fun x ↦ by
      have h1 : 0 ≤ T x := mul_nonneg (sub_nonneg.mpr (tentCutoff_le_one R x)) (by positivity)
      have h2 := (tail_cauchy_le hη hR x).trans_eq
        (show (2 * η / R) * (R / (x ^ 2 + R ^ 2)) = 2 * η / (x ^ 2 + R ^ 2) by
          field_simp [hR_pos.ne'])
      have h4 := pow_le_pow_left₀ h1 h2 2
      have h5 : (2 * η / (x ^ 2 + R ^ 2)) ^ 2 = 4 * η ^ 2 * (1 / (x ^ 2 + R ^ 2) ^ 2) := by
        rw [div_pow]; ring
      linarith
    calc ∫ x : ℝ, T x ^ 2
        ≤ ∫ x : ℝ, (4 * η ^ 2) * (1 / (x ^ 2 + R ^ 2) ^ 2) :=
          integral_mono hT_lp.integrable_sq
            ((integrable_inv_sq_add_sq_pow hR_pos 2 (by omega)).const_mul _) hpt
      _ = (4 * η ^ 2) * (Real.pi / (2 * R ^ 3)) := by
          rw [integral_const_mul, integral_inv_sq_add_sq_pow_two hR_pos]
      _ = 2 * Real.pi * η ^ 2 / R ^ 3 := by field_simp [hR_pos.ne']; ring
  have hp_φ := pairRepulsion_eq_plancherel hφ_int hφ_lp
  have hP_le : ∫ ξ : ℝ, min |ξ| 1 * ‖𝓕 (fun x : ℝ ↦ (P x : ℂ)) ξ‖ ^ 2 ≤
      1 / (8 * η ^ 2) := by
    have hp := pairRepulsion_cauchy_lorentz_le hη
    rwa [pairRepulsion_eq_plancherel hP_int hP_lp] at hp
  dsimp only [φ] at hp_φ
  rw [hp_φ]
  set fP : ℝ → ℂ := fun ξ ↦ 𝓕 (fun x : ℝ ↦ (P x : ℂ)) ξ
  set fT : ℝ → ℂ := fun ξ ↦ 𝓕 (fun x : ℝ ↦ (T x : ℂ)) ξ
  set fφ : ℝ → ℂ := fun ξ ↦ 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ
  have hf_sub : ∀ ξ : ℝ, fφ ξ = fP ξ - fT ξ := fun ξ ↦ by
    have hfun : (fun x : ℝ ↦ (φ x : ℂ)) = (fun x : ℝ ↦ (P x : ℂ) - (T x : ℂ)) := by
      ext x; rw [← Complex.ofReal_sub]; congr 1
      have hx := congrFun hT_eq x; linarith
    change 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ =
      𝓕 (fun x : ℝ ↦ (P x : ℂ)) ξ - 𝓕 (fun x : ℝ ↦ (T x : ℂ)) ξ
    rw [hfun, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul]
    have hiP : Integrable (fun x : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • (P x : ℂ)) volume :=
      hP_int.norm.mono' ((by fun_prop : Continuous _).mul
          (Complex.continuous_ofReal.comp (continuous_cauchy_lorentz hη))).aestronglyMeasurable
        (.of_forall fun _ ↦ by
          rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
    have hiT : Integrable (fun x : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • (T x : ℂ)) volume :=
      hT_int.norm.mono' ((by fun_prop : Continuous _).mul
          (Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_tentCutoff R)).mul
            (continuous_cauchy_lorentz hη)))).aestronglyMeasurable
        (.of_forall fun _ ↦ by
          rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
    rw [show (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) •
          ((P x : ℂ) - (T x : ℂ))) =
        fun x ↦ Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • (P x : ℂ) -
          Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • (T x : ℂ) from
      funext fun _ ↦ smul_sub _ _ _]
    exact integral_sub hiP hiT
  have hF_C2 : ∀ (g : ℝ → ℝ), Integrable g volume → MemLp g 2 volume →
      Integrable (fun ξ : ℝ ↦ ‖𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ‖ ^ 2) volume :=
    fun _ hg1 hg2 ↦
      (hg1.ofReal.memLp_fourier_two
        (Complex.ofRealCLM.comp_memLp' hg2)).integrable_norm_pow two_ne_zero
  have hF_P2 := hF_C2 P hP_int hP_lp
  have hF_T2 := hF_C2 T hT_int hT_lp
  have hF_φ2 := hF_C2 φ hφ_int hφ_lp
  have hbdd_min : ∀ g : ℝ → ℝ, Integrable g volume →
      Integrable (fun ξ : ℝ ↦ min |ξ| 1 * g ξ) volume := fun g hg ↦
    hg.bdd_mul (c := 1) (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg ξ) zero_le_one)]; exact min_le_right _ _)
  have hplanch : ∀ (g : ℝ → ℝ), Integrable g volume → MemLp g 2 volume →
      ∫ ξ : ℝ, ‖𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ‖ ^ 2 = ∫ x : ℝ, g x ^ 2 :=
    fun g hg1 hg2 ↦ by
      set gC : ℝ → ℂ := fun x ↦ (g x : ℂ)
      have hgC1 : Integrable gC volume := hg1.ofReal
      have hgC2 : MemLp gC 2 volume := Complex.ofRealCLM.comp_memLp' hg2
      have h1 : ∫ ξ : ℝ, ‖𝓕 gC ξ‖ ^ 2 =
          ‖(𝓕 (hgC2.toLp gC) : Lp ℂ 2 volume)‖ ^ 2 :=
        (integral_congr_ae ((hgC1.coeFn_fourier_toLp hgC2).mono
          fun _ h ↦ by rw [h])).symm.trans (Lp.integral_norm_sq_eq_norm_sq _)
      have h2 : ∫ x : ℝ, g x ^ 2 = ‖hgC2.toLp gC‖ ^ 2 := by
        rw [show (fun x : ℝ ↦ g x ^ 2) = fun x ↦ ‖gC x‖ ^ 2 from
          funext fun x ↦ by dsimp only [gC]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]]
        exact (integral_congr_ae (hgC2.coeFn_toLp.mono
          fun _ h ↦ by rw [h])).symm.trans (Lp.integral_norm_sq_eq_norm_sq _)
      rw [h1, h2, Lp.norm_fourier_eq]
  have hP_sq_val : ∫ x : ℝ, P x ^ 2 = Real.pi / (2 * η) := by
    rw [show (fun x : ℝ ↦ P x ^ 2) = fun x ↦ η ^ 2 * (1 / (x ^ 2 + η ^ 2) ^ 2) from
      funext fun x ↦ by simp only [P, div_pow]; ring,
      integral_const_mul, integral_inv_sq_add_sq_pow_two hη]
    field_simp [hη.ne']
  set δ : ℝ := η / R
  have hδ : 0 < δ := by positivity
  have hpt_f : ∀ ξ : ℝ, min |ξ| 1 * ‖fφ ξ‖ ^ 2 ≤
      (min |ξ| 1 * ‖fP ξ‖ ^ 2 + δ * ‖fP ξ‖ ^ 2) +
        (1 + δ⁻¹) * ‖fT ξ‖ ^ 2 := fun ξ ↦ by
    have hsq : ‖fφ ξ‖ ^ 2 ≤ (‖fP ξ‖ + ‖fT ξ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by rw [hf_sub ξ]; exact norm_sub_le _ _) 2
    have h0 : 0 ≤ (Real.sqrt δ * ‖fP ξ‖ - (Real.sqrt δ)⁻¹ * ‖fT ξ‖) ^ 2 :=
      sq_nonneg _
    have hs : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
    have hsi : (Real.sqrt δ)⁻¹ ^ 2 = δ⁻¹ := by rw [inv_pow, hs]
    have hpr : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ).ne'
    have heq : (Real.sqrt δ * ‖fP ξ‖ - (Real.sqrt δ)⁻¹ * ‖fT ξ‖) ^ 2 =
        δ * ‖fP ξ‖ ^ 2 - 2 * ‖fP ξ‖ * ‖fT ξ‖ + δ⁻¹ * ‖fT ξ‖ ^ 2 := by
      calc (Real.sqrt δ * ‖fP ξ‖ - (Real.sqrt δ)⁻¹ * ‖fT ξ‖) ^ 2
          = Real.sqrt δ ^ 2 * ‖fP ξ‖ ^ 2 -
              2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * ‖fP ξ‖ * ‖fT ξ‖ +
              (Real.sqrt δ)⁻¹ ^ 2 * ‖fT ξ‖ ^ 2 := by ring
        _ = δ * ‖fP ξ‖ ^ 2 - 2 * ‖fP ξ‖ * ‖fT ξ‖ + δ⁻¹ * ‖fT ξ‖ ^ 2 := by
            rw [hs, hsi, hpr]; ring
    have hnorm_le : ‖fφ ξ‖ ^ 2 ≤
        ‖fP ξ‖ ^ 2 + (δ * ‖fP ξ‖ ^ 2 + (1 + δ⁻¹) * ‖fT ξ‖ ^ 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hnorm_le (le_min (abs_nonneg ξ) zero_le_one)
    have hmul2 : min |ξ| 1 * (δ * ‖fP ξ‖ ^ 2 + (1 + δ⁻¹) * ‖fT ξ‖ ^ 2) ≤
        1 * (δ * ‖fP ξ‖ ^ 2 + (1 + δ⁻¹) * ‖fT ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith
  have hi12 : Integrable
      (fun ξ : ℝ ↦ min |ξ| 1 * ‖fP ξ‖ ^ 2 + δ * ‖fP ξ‖ ^ 2) volume :=
    (hbdd_min _ hF_P2).add (hF_P2.const_mul δ)
  have hi3 : Integrable (fun ξ : ℝ ↦ (1 + δ⁻¹) * ‖fT ξ‖ ^ 2) volume :=
    hF_T2.const_mul (1 + δ⁻¹)
  have hint_mono := (integral_mono (hbdd_min _ hF_φ2) (hi12.add hi3) hpt_f).trans_eq
    (integral_add hi12 hi3)
  rw [integral_add (hbdd_min _ hF_P2) (hF_P2.const_mul δ), integral_const_mul, integral_const_mul,
    hplanch P hP_int hP_lp, hplanch T hT_int hT_lp, hP_sq_val] at hint_mono
  have ht1 : δ * (Real.pi / (2 * η)) ≤ 2 / R := by
    rw [show δ * (Real.pi / (2 * η)) = Real.pi / (2 * R) by
      dsimp only [δ]; field_simp [hη.ne', hR_pos.ne'],
      div_le_div_iff₀ (by positivity) hR_pos]
    nlinarith [Real.pi_lt_four]
  have ht2 : (1 + δ⁻¹) * ∫ x : ℝ, T x ^ 2 ≤ 16 / R := by
    have h1 : 1 + δ⁻¹ ≤ 2 * (R / η) := by
      have hinv : δ⁻¹ = R / η := by dsimp only [δ]; rw [inv_div]
      linarith [(one_le_div hη).mpr hR]
    refine (mul_le_mul h1 hT_sq_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans ?_
    rw [show (2 * (R / η)) * (2 * Real.pi * η ^ 2 / R ^ 3) = 4 * Real.pi * η / R ^ 2 by
      field_simp [hη.ne', hR_pos.ne']; ring,
      div_le_div_iff₀ (sq_pos_of_pos hR_pos) hR_pos]
    have hpiR : 4 * Real.pi * η ≤ 16 * R := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_right hpiR hR_pos.le]
  have hsum2 : 2 / R + 16 / R ≤ 20 / R := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hR_pos.le
  dsimp only [fφ, fP, φ] at hint_mono
  linarith

private lemma integral_goeSlopeKernel_cutoff_ge {η R : ℝ} (hη : 0 < η) (hR : η ≤ R) :
    ∫ x : ℝ, tentCutoff R x * goeSlopeKernel η x ^ 2 ≥
      Real.pi / (4 * η ^ 3) - 8 / R ^ 3 := by
  have hR_pos : 0 < R := lt_of_lt_of_le hη hR
  have hS := continuous_goeSlopeKernel hη
  have hS_ub : ∀ x : ℝ, goeSlopeKernel η x ^ 2 ≤ 1 / (x ^ 2 + η ^ 2) ^ 2 := fun x ↦ by
    refine (goeSlopeKernel_sq_le_cauchy hη x).trans_eq ?_
    rw [div_pow]; field_simp [hη.ne']
  have hint_full : Integrable (fun x : ℝ ↦ goeSlopeKernel η x ^ 2) volume :=
    (integrable_inv_sq_add_sq_pow hη 2 (by omega)).mono' (hS.pow 2).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hS_ub x)
  have hint_cut : Integrable (fun x : ℝ ↦ tentCutoff R x * goeSlopeKernel η x ^ 2) volume :=
    hint_full.mono' ((continuous_tentCutoff R).mul (hS.pow 2)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (tentCutoff_nonneg R x) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (tentCutoff_le_one R x))
  have hint_diff : Integrable
      (fun x : ℝ ↦ (1 - tentCutoff R x) * goeSlopeKernel η x ^ 2) volume :=
    (hint_full.sub hint_cut).congr (.of_forall fun x ↦ by
      change goeSlopeKernel η x ^ 2 - tentCutoff R x * goeSlopeKernel η x ^ 2 = _; ring)
  have htail_le : ∫ x : ℝ, (1 - tentCutoff R x) * goeSlopeKernel η x ^ 2 ≤ 8 / R ^ 3 := by
    have hpt2 : ∀ x : ℝ, (1 - tentCutoff R x) * goeSlopeKernel η x ^ 2 ≤
        4 * (1 / (x ^ 2 + R ^ 2) ^ 2) := fun x ↦ by
      by_cases hx : |x| ≤ R
      · rw [tentCutoff_eq_one hR_pos hx, sub_self, zero_mul]; positivity
      · push Not at hx
        have hx2 : R ^ 2 ≤ x ^ 2 := by nlinarith [sq_abs x]
        refine (mul_le_of_le_one_left (sq_nonneg _)
          (by linarith [tentCutoff_nonneg R x])).trans ((hS_ub x).trans ?_)
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg x, sq_nonneg η]
    calc ∫ x : ℝ, (1 - tentCutoff R x) * goeSlopeKernel η x ^ 2
        ≤ ∫ x : ℝ, 4 * (1 / (x ^ 2 + R ^ 2) ^ 2) :=
          integral_mono hint_diff
            ((integrable_inv_sq_add_sq_pow hR_pos 2 (by omega)).const_mul 4) hpt2
      _ = 2 * Real.pi / R ^ 3 := by
          rw [integral_const_mul, integral_inv_sq_add_sq_pow_two hR_pos]
          field_simp [hR_pos.ne']; ring
      _ ≤ 8 / R ^ 3 := div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
  have hsplit : ∫ x : ℝ, goeSlopeKernel η x ^ 2 =
      (∫ x : ℝ, tentCutoff R x * goeSlopeKernel η x ^ 2) +
        (∫ x : ℝ, (1 - tentCutoff R x) * goeSlopeKernel η x ^ 2) := by
    rw [← integral_add hint_cut hint_diff]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [integral_goeSlopeKernel_sq hη] at hsplit; linarith

private lemma goe_cramer_rao_finite_step {M : ℕ} [NeZero M] {ρ η R V0 S0 O0 : ℝ}
    (hρ : 0 < ρ) (h3ρ : 3 * ρ ≤ η) (hR : η ≤ R) (hS0_nn : 0 ≤ S0)
    (hNV : variance (fun g ↦ dysonBulkLinearStatistic (gaussianEnsemble 1 M g)
        (isHermitian_gaussianEnsemble 1 M g) 0 ρ
        (fun x ↦ tentCutoff R x * (η / (x ^ 2 + η ^ 2)))) (gaussianMatrixMeasure M) ≤ V0)
    (hNS : S0 ≤ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 M g)
        (isHermitian_gaussianEnsemble 1 M g) 1 0 ρ
        (fun x ↦ tentCutoff R (x 0) * goeSlopeKernel η (x 0) ^ 2) ∂gaussianMatrixMeasure M)
    (hNO : ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 M g)
        (isHermitian_gaussianEnsemble 1 M g) 2 0 ρ
        (fun x ↦ tentCutoff R (x 0) * tentCutoff R (x 1) * goeHessKernel η (x 0) (x 1) ^ 2)
        ∂gaussianMatrixMeasure M ≤ O0) :
    S0 ^ 2 ≤
      ((1 + (1 / 100 : ℝ)) * V0 +
        (1 + (1 / 100 : ℝ)⁻¹) * (48 * η ^ 2 / (ρ ^ 2 * R ^ 2))) *
      ((2 * (M : ℝ) * ρ ^ 2)⁻¹ * (12 / (ρ ^ 2 * η ^ 2)) + 16 / (ρ * η ^ 5) +
        (1 / 2 : ℝ) * (O0 + 192 / (ρ ^ 2 * η ^ 3 * R))) := by
  have hη : 0 < η := lt_of_lt_of_le (by positivity) h3ρ
  have hR_pos : 0 < R := lt_of_lt_of_le hη hR
  let μ := gaussianMatrixMeasure M
  let φ : ℝ → ℝ := fun x ↦ tentCutoff R x * (η / (x ^ 2 + η ^ 2))
  let OS : (Fin 1 → ℝ) → ℝ := fun x ↦ tentCutoff R (x 0) * goeSlopeKernel η (x 0) ^ 2
  let OO : (Fin 2 → ℝ) → ℝ := fun x ↦
    tentCutoff R (x 0) * tentCutoff R (x 1) * goeHessKernel η (x 0) (x 1) ^ 2
  have hS_cont := continuous_goeSlopeKernel hη
  have hφ_cont : Continuous φ := (continuous_tentCutoff R).mul (continuous_cauchy_lorentz hη)
  have hOS_cont : Continuous OS :=
    ((continuous_tentCutoff R).comp (continuous_apply 0)).mul
      ((hS_cont.comp (continuous_apply 0)).pow 2)
  have hOS_supp : HasCompactSupport OS :=
    ((hasCompactSupport_tentCutoff hR_pos).mul_right
      (f' := fun t ↦ goeSlopeKernel η t ^ 2)).comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ)
  have hOO_cont : Continuous OO :=
    (((continuous_tentCutoff R).comp (continuous_apply 0)).mul
      ((continuous_tentCutoff R).comp (continuous_apply 1))).mul
      (continuous_goeHessKernel_sq_comp hη (continuous_apply (0 : Fin 2))
        (continuous_apply (1 : Fin 2)))
  have hOO_supp : HasCompactSupport OO := hasCompactSupport_tentCutoff_hessian hR_pos η
  let X : (Fin M × Fin M → ℝ) → ℝ := fun g ↦
    dysonBulkLinearStatistic (gaussianEnsemble 1 M g) (isHermitian_gaussianEnsemble 1 M g) 0 ρ φ
  let Y : (Fin M × Fin M → ℝ) → ℝ := fun g ↦
    ∑ j : Fin M, (1 - tentCutoff R (goeUnfoldedEv M ρ g j)) *
      (η / (goeUnfoldedEv M ρ g j ^ 2 + η ^ 2))
  have hX_eq : X = fun g ↦ ∑ j : Fin M, φ (goeUnfoldedEv M ρ g j) := funext fun g ↦ by
    simp only [X, dysonBulkLinearStatistic_def, sub_zero, goeUnfoldedEv_def]
  have hX_lp : MemLp X 2 μ := hX_eq ▸ memLp_goe_sum hφ_cont (B := η⁻¹) fun x ↦ by
    dsimp only [φ]; rw [abs_of_nonneg (mul_nonneg (tentCutoff_nonneg R x) (by positivity))]
    exact (mul_le_of_le_one_left (by positivity) (tentCutoff_le_one R x)).trans
      (cauchy_lorentz_le_inv hη x)
  have hY_cont : Continuous (fun x : ℝ ↦ (1 - tentCutoff R x) * (η / (x ^ 2 + η ^ 2))) :=
    (continuous_const.sub (continuous_tentCutoff R)).mul (continuous_cauchy_lorentz hη)
  have hY_lp : MemLp Y 2 μ := memLp_goe_sum hY_cont (B := η⁻¹) fun x ↦ by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (tentCutoff_le_one R x)) (by positivity))]
    exact (mul_le_of_le_one_left (by positivity)
      (by linarith [tentCutoff_nonneg R x])).trans (cauchy_lorentz_le_inv hη x)
  have hf_eq : (fun g ↦ (M : ℝ)⁻¹ * ((gaussianEnsemble 1 M g -
        (Complex.I * ((η / ((M : ℝ) * ρ) : ℝ) : ℂ)) • 1)⁻¹.trace).im) =
      fun g ↦ ρ * (X + Y) g := funext fun g ↦ by
    rw [goe_im_resolvent_eq_cauchy_sum hρ hη g, Pi.add_apply, hX_eq]
    dsimp only [Y, φ]; congr 1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcr := goe_im_resolvent_variance_lower_bound (N := M) hρ hη
  dsimp only at hcr
  set IS : ℝ := ∫ g, ∑ j : Fin M, goeSlopeKernel η (goeUnfoldedEv M ρ g j) ^ 2 ∂μ
  set ID : ℝ := ∫ g, ∑ j : Fin M,
    goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g j) ^ 2 ∂μ
  set IO : ℝ := ∫ g, ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
    goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2 ∂μ
  have hIS_eq : (∫ g, ∑ j : Fin M, goeSlopeKernel η
      ((M : ℝ) * ρ * (isHermitian_gaussianEnsemble 1 M g).eigenvalues₀
        (j.cast (Fintype.card_fin M).symm)) ^ 2 ∂gaussianMatrixMeasure M) = IS :=
    integral_congr_ae (.of_forall fun g ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [← goeUnfoldedEv_def M ρ g j])
  have hID_eq : (∫ g, ∑ j : Fin M, goeHessKernel η
      ((M : ℝ) * ρ * (isHermitian_gaussianEnsemble 1 M g).eigenvalues₀
        (j.cast (Fintype.card_fin M).symm))
      ((M : ℝ) * ρ * (isHermitian_gaussianEnsemble 1 M g).eigenvalues₀
        (j.cast (Fintype.card_fin M).symm)) ^ 2 ∂gaussianMatrixMeasure M) = ID :=
    integral_congr_ae (.of_forall fun g ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [← goeUnfoldedEv_def M ρ g j])
  have hIO_eq : (∫ g, ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j, goeHessKernel η
      ((M : ℝ) * ρ * (isHermitian_gaussianEnsemble 1 M g).eigenvalues₀
        (j.cast (Fintype.card_fin M).symm))
      ((M : ℝ) * ρ * (isHermitian_gaussianEnsemble 1 M g).eigenvalues₀
        (k.cast (Fintype.card_fin M).symm)) ^ 2 ∂gaussianMatrixMeasure M) = IO :=
    integral_congr_ae (.of_forall fun g ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← goeUnfoldedEv_def M ρ g j, ← goeUnfoldedEv_def M ρ g k])
  rw [hIS_eq, hID_eq, hIO_eq, hf_eq,
    variance_const_mul ρ (X + Y) (gaussianMatrixMeasure M)] at hcr
  have hcr_div : IS ^ 2 ≤ variance (X + Y) μ *
      ((2 * (M : ℝ) * ρ ^ 2)⁻¹ * IS + ID + (1 / 2 : ℝ) * IO) :=
    le_of_mul_le_mul_left (by rwa [mul_assoc] at hcr) (sq_pos_of_pos hρ)
  have hIS_ge : S0 ≤ IS := by
    have hpt : ∀ g, empiricalCorrelationSum (gaussianEnsemble 1 M g)
        (isHermitian_gaussianEnsemble 1 M g) 1 0 ρ OS ≤
        ∑ j : Fin M, goeSlopeKernel η (goeUnfoldedEv M ρ g j) ^ 2 := fun g ↦ by
      rw [empiricalCorrelationSum_one]
      refine Finset.sum_le_sum fun _ _ ↦ ?_
      simp only [OS, sub_zero, ← goeUnfoldedEv_def M ρ]
      exact mul_le_of_le_one_left (sq_nonneg _) (tentCutoff_le_one R _)
    have hint_OS := integrable_empiricalCorrelationSum (P := μ)
      (isHermitian_gaussianEnsemble 1 M) measurable_goe_entry 1 0 ρ hOS_cont hOS_supp
    have hint_IS : Integrable
        (fun g ↦ ∑ j : Fin M, goeSlopeKernel η (goeUnfoldedEv M ρ g j) ^ 2) μ :=
      integrable_goe_sum (hS_cont.pow 2) (B := 1 / η ^ 2 * (η⁻¹) ^ 2) fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact (goeSlopeKernel_sq_le_cauchy hη x).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (cauchy_lorentz_le_inv hη x) 2) (by positivity))
    exact hNS.trans (integral_mono hint_OS hint_IS hpt)
  have hK_bdd : ∀ x w : ℝ, goeHessKernel η x w ^ 2 ≤ 4 / η ^ 6 := fun x w ↦ by
    have h1 := goeHessKernel_sq_le η x w
    have hb : ∀ t : ℝ, 1 / (t ^ 2 + η ^ 2) ≤ 1 / η ^ 2 := fun t ↦
      one_div_le_one_div_of_le (sq_pos_of_pos hη) (by nlinarith [sq_nonneg t])
    have hb2 : ∀ t : ℝ, 1 / (t ^ 2 + η ^ 2) ^ 2 ≤ 1 / η ^ 4 := fun t ↦
      one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg t, sq_nonneg η])
    have ha := (mul_le_mul (hb x) (hb2 w) (by positivity) (by positivity)).trans_eq
      (show (1 / η ^ 2) * (1 / η ^ 4) = 1 / η ^ 6 by field_simp [hη.ne'])
    have hc := (mul_le_mul (hb2 x) (hb w) (by positivity) (by positivity)).trans_eq
      (show (1 / η ^ 4) * (1 / η ^ 2) = 1 / η ^ 6 by field_simp [hη.ne'])
    rw [mul_assoc 2, mul_assoc 2] at h1
    exact (h1.trans (add_le_add (mul_le_mul_of_nonneg_left ha zero_le_two)
      (mul_le_mul_of_nonneg_left hc zero_le_two))).trans_eq (by ring)
  have hcont_Kjk : ∀ j k : Fin M, Continuous (fun g ↦
      goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2) := fun j k ↦
    continuous_goeHessKernel_sq_comp hη (continuous_goeUnfoldedEv ρ j)
      (continuous_goeUnfoldedEv ρ k)
  have hint_IO : Integrable (fun g ↦ ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
      goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2) μ :=
    Integrable.of_bound
      (continuous_finsetSum _ fun j _ ↦
        continuous_finsetSum _ fun k _ ↦ hcont_Kjk j k).aestronglyMeasurable
      ((M : ℝ) * ((M : ℝ) * (4 / η ^ 6))) (.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc _ ≤ ∑ _j : Fin M, ∑ _k : Fin M, (4 / η ^ 6) := Finset.sum_le_sum fun j _ ↦
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
                fun _ _ _ ↦ sq_nonneg _).trans (Finset.sum_le_sum fun _ _ ↦ hK_bdd _ _)
          _ = (M : ℝ) * ((M : ℝ) * (4 / η ^ 6)) := by simp)
  have hint_OO := integrable_empiricalCorrelationSum (P := μ) (isHermitian_gaussianEnsemble 1 M)
    measurable_goe_entry 2 0 ρ hOO_cont hOO_supp
  have hint_tail : Integrable (fun g ↦ ∑ j : Fin M, ∑ k : Fin M,
      (1 - tentCutoff R (goeUnfoldedEv M ρ g j) * tentCutoff R (goeUnfoldedEv M ρ g k)) *
        goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2) μ :=
    Integrable.of_bound
      (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
        (continuous_const.sub (((continuous_tentCutoff R).comp
            (continuous_goeUnfoldedEv ρ j)).mul
          ((continuous_tentCutoff R).comp (continuous_goeUnfoldedEv ρ k)))).mul
          (hcont_Kjk j k)).aestronglyMeasurable
      ((M : ℝ) * ((M : ℝ) * (4 / η ^ 6))) (.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (one_sub_tentCutoff_mul_nonneg R _ _) (sq_nonneg _))]
        calc _ ≤ ∑ _j : Fin M, ∑ _k : Fin M, (4 / η ^ 6) :=
              Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
                (mul_le_of_le_one_left (sq_nonneg _)
                  (one_sub_tentCutoff_mul_le_one R _ _)).trans (hK_bdd _ _)
          _ = (M : ℝ) * ((M : ℝ) * (4 / η ^ 6)) := by simp)
  have hIO_le : IO ≤ O0 + 192 / (ρ ^ 2 * η ^ 3 * R) := by
    have hpt_le : ∀ g,
        ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
          goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2 ≤
        empiricalCorrelationSum (gaussianEnsemble 1 M g) (isHermitian_gaussianEnsemble 1 M g)
          2 0 ρ OO +
        ∑ j : Fin M, ∑ k : Fin M,
          (1 - tentCutoff R (goeUnfoldedEv M ρ g j) * tentCutoff R (goeUnfoldedEv M ρ g k)) *
            goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2 := fun g ↦ by
      rw [empiricalCorrelationSum_two, show (∑ p : Fin M, ∑ q ∈ Finset.univ.erase p,
            OO ![(M : ℝ) * ρ * ((isHermitian_gaussianEnsemble 1 M g).eigenvalues₀
                  (p.cast (Fintype.card_fin M).symm) - 0),
                 (M : ℝ) * ρ * ((isHermitian_gaussianEnsemble 1 M g).eigenvalues₀
                  (q.cast (Fintype.card_fin M).symm) - 0)]) =
          ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
            tentCutoff R (goeUnfoldedEv M ρ g j) * tentCutoff R (goeUnfoldedEv M ρ g k) *
              goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2 from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp only [OO, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            sub_zero, ← goeUnfoldedEv_def M ρ]]
      have hoff_eq : ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
            goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2 =
          (∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
            tentCutoff R (goeUnfoldedEv M ρ g j) * tentCutoff R (goeUnfoldedEv M ρ g k) *
              goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2) +
          ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
            (1 - tentCutoff R (goeUnfoldedEv M ρ g j) * tentCutoff R (goeUnfoldedEv M ρ g k)) *
              goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have htail_ge : ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
            (1 - tentCutoff R (goeUnfoldedEv M ρ g j) * tentCutoff R (goeUnfoldedEv M ρ g k)) *
              goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2 ≤
          ∑ j : Fin M, ∑ k : Fin M,
            (1 - tentCutoff R (goeUnfoldedEv M ρ g j) * tentCutoff R (goeUnfoldedEv M ρ g k)) *
              goeHessKernel η (goeUnfoldedEv M ρ g j) (goeUnfoldedEv M ρ g k) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ) fun _ _ _ ↦
            mul_nonneg (one_sub_tentCutoff_mul_nonneg R _ _) (sq_nonneg _)
      linarith
    have hint_mono := (integral_mono hint_IO (hint_OO.add hint_tail) hpt_le).trans_eq
      (integral_add hint_OO hint_tail)
    linarith [goe_hessian_tail_integral_le (N := M) hρ h3ρ hR]
  have hvar_le : variance (X + Y) μ ≤
      (1 + (1 / 100 : ℝ)) * V0 +
        (1 + (1 / 100 : ℝ)⁻¹) * (48 * η ^ 2 / (ρ ^ 2 * R ^ 2)) := by
    have h1 := variance_add_le_two_mul_add hX_lp hY_lp (ε := 1 / 100) (by norm_num)
    have h2 := goe_cauchy_tail_sq_integral_le (N := M) hρ hη (max_le (h3ρ.trans hR) hR)
    have hNV' : variance X μ ≤ V0 := hNV
    have h2' : ∫ g, Y g ^ 2 ∂μ ≤ 48 * η ^ 2 / (ρ ^ 2 * R ^ 2) := h2
    nlinarith
  have hden_le : (2 * (M : ℝ) * ρ ^ 2)⁻¹ * IS + ID + (1 / 2 : ℝ) * IO ≤
      (2 * (M : ℝ) * ρ ^ 2)⁻¹ * (12 / (ρ ^ 2 * η ^ 2)) + 16 / (ρ * η ^ 5) +
        (1 / 2 : ℝ) * (O0 + 192 / (ρ ^ 2 * η ^ 3 * R)) := by
    have hIS_le := goe_slope_sum_integral_le (N := M) hρ h3ρ
    have hID_le := goe_hess_diag_sum_integral_le (N := M) hρ h3ρ
    have h1 := mul_le_mul_of_nonneg_left hIS_le
      (by positivity : 0 ≤ (2 * (M : ℝ) * ρ ^ 2)⁻¹)
    linarith
  have hden_nn : 0 ≤ (2 * (M : ℝ) * ρ ^ 2)⁻¹ * IS + ID + (1 / 2 : ℝ) * IO := by
    have hIS_nn : 0 ≤ IS := integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hID_nn : 0 ≤ ID := integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hIO_nn : 0 ≤ IO := integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have hV0_nn : 0 ≤ (1 + (1 / 100 : ℝ)) * V0 +
      (1 + (1 / 100 : ℝ)⁻¹) * (48 * η ^ 2 / (ρ ^ 2 * R ^ 2)) :=
    (variance_nonneg (X + Y) μ).trans hvar_le
  exact (pow_le_pow_left₀ hS0_nn hIS_ge 2).trans
    (hcr_div.trans (mul_le_mul hvar_le hden_le hden_nn hV0_nn))

/-- **Under standard Lean axioms, asymptotic GOE vs. GUE bulk correlation separation.**
The Gaussian Orthogonal Ensemble (`gaussianEnsemble 1 N`, `β = 1`) does **not** satisfy
`β = 2` Dyson sine-kernel bulk correlation universality at `u = 0` simultaneously for all
`k ≥ 1` (indeed, `k = 1` and `k = 2` already contradict each other). -/
theorem not_forall_goe_bulk_sine_kernel_universality :
    ¬ (∀ k : ℕ, 1 ≤ k → ∀ O : (Fin k → ℝ) → ℝ,
        Continuous O → HasCompactSupport O →
        Tendsto (fun N : ℕ ↦ ∫ g,
            empiricalCorrelationSum (gaussianEnsemble 1 (N + 1) g)
              (isHermitian_gaussianEnsemble 1 (N + 1) g) k 0 (stdSemicircleDensity 0) O
            ∂gaussianMatrixMeasure (N + 1))
          atTop (𝓝 (∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x))) := by
  intro huniv
  have hρ_eq : stdSemicircleDensity 0 = Real.pi⁻¹ := by
    simp only [stdSemicircleDensity_def, sq, mul_zero, sub_zero]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    field_simp [Real.pi_ne_zero]
  set ρ : ℝ := stdSemicircleDensity 0
  have hρ : 0 < ρ := by rw [hρ_eq]; positivity
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hρ_inv : 1 / ρ ≤ 4 := by rw [hρ_eq, one_div, inv_inv]; linarith
  have hρ_inv_sq : 1 / ρ ^ 2 ≤ 10 := by
    rw [show 1 / ρ ^ 2 = (1 / ρ) ^ 2 by rw [one_div_pow], hρ_eq, one_div, inv_inv]
    nlinarith
  have h3ρ_le_η : 3 * ρ ≤ (100 : ℝ) := by
    have h1 : ρ ≤ 1 := by rw [hρ_eq, inv_le_one₀ Real.pi_pos]; linarith
    linarith
  obtain ⟨η0, hη0_eq⟩ : ∃ x : ℝ, x = 100 := ⟨100, rfl⟩
  obtain ⟨R0, hR0_eq⟩ : ∃ x : ℝ, x = 1e10 := ⟨1e10, rfl⟩
  have hη : 0 < η0 := by rw [hη0_eq]; norm_num
  have hR_pos : 0 < R0 := by rw [hR0_eq]; norm_num
  have hη_le_R : η0 ≤ R0 := by rw [hη0_eq, hR0_eq]; norm_num
  have h3ρ_η0 : 3 * ρ ≤ η0 := by rwa [hη0_eq]
  have h1 := huniv 1 le_rfl
  have h2 := huniv 2 (by omega)
  let φ : ℝ → ℝ := fun x ↦ tentCutoff R0 x * (η0 / (x ^ 2 + η0 ^ 2))
  let OS : (Fin 1 → ℝ) → ℝ := fun x ↦ tentCutoff R0 (x 0) * goeSlopeKernel η0 (x 0) ^ 2
  let OO : (Fin 2 → ℝ) → ℝ := fun x ↦
    tentCutoff R0 (x 0) * tentCutoff R0 (x 1) * goeHessKernel η0 (x 0) (x 1) ^ 2
  have hφ_cont : Continuous φ := (continuous_tentCutoff R0).mul (continuous_cauchy_lorentz hη)
  have hφ_supp : HasCompactSupport φ := (hasCompactSupport_tentCutoff hR_pos).mul_right
  have hOS_cont : Continuous OS :=
    ((continuous_tentCutoff R0).comp (continuous_apply 0)).mul
      (((continuous_goeSlopeKernel hη).comp (continuous_apply 0)).pow 2)
  have hOS_supp : HasCompactSupport OS :=
    ((hasCompactSupport_tentCutoff hR_pos).mul_right
      (f' := fun t ↦ goeSlopeKernel η0 t ^ 2)).comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ)
  have hOO_cont : Continuous OO :=
    (((continuous_tentCutoff R0).comp (continuous_apply 0)).mul
      ((continuous_tentCutoff R0).comp (continuous_apply 1))).mul
      (continuous_goeHessKernel_sq_comp hη (continuous_apply (0 : Fin 2))
        (continuous_apply (1 : Fin 2)))
  have hOO_supp : HasCompactSupport OO := hasCompactSupport_tentCutoff_hessian hR_pos η0
  have hV_lim_le :
      (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (φ x - φ y) ^ 2 * sineKernel x y ^ 2 ≤
        1 / (8 * η0 ^ 2) + 20 / R0 :=
    pairRepulsion_cutoff_le hη hη_le_R
  have hS_lim_ge : Real.pi / (4 * η0 ^ 3) - 8 / R0 ^ 3 ≤
      ∫ x : Fin 1 → ℝ, OS x * sineKernelCorrelation 1 x := by
    simp_rw [sineKernelCorrelation_one, mul_one]
    rw [integral_fin1_eq (fun t ↦ tentCutoff R0 t * goeSlopeKernel η0 t ^ 2)]
    exact integral_goeSlopeKernel_cutoff_ge hη hη_le_R
  have hO_lim_le : ∫ x : Fin 2 → ℝ, OO x * sineKernelCorrelation 2 x ≤
      3 * Real.pi ^ 2 / (4 * η0 ^ 4) := by
    have hOO_rw : (fun x : Fin 2 → ℝ ↦ OO x * sineKernelCorrelation 2 x) =
        fun x : Fin 2 → ℝ ↦
          tentCutoff R0 (x 0) * tentCutoff R0 (x 1) *
            goeHessKernel η0 (x 0) (x 1) ^ 2 * sineKernelCorrelation 2 ![x 0, x 1] := by
      ext x; dsimp only [OO]; congr 2; ext i; fin_cases i <;> rfl
    rw [hOO_rw, integral_fin2_eq (fun p : ℝ × ℝ ↦
      tentCutoff R0 p.1 * tentCutoff R0 p.2 * goeHessKernel η0 p.1 p.2 ^ 2 *
        sineKernelCorrelation 2 ![p.1, p.2])]
    have hpt : ∀ p : ℝ × ℝ,
        tentCutoff R0 p.1 * tentCutoff R0 p.2 * goeHessKernel η0 p.1 p.2 ^ 2 *
          sineKernelCorrelation 2 ![p.1, p.2] ≤ goeHessKernel η0 p.1 p.2 ^ 2 := fun p ↦ by
      have hc1 := tentCutoff_nonneg R0 p.1; have hd1 := tentCutoff_nonneg R0 p.2
      exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hc1 hd1) (sq_nonneg _))
        (sineKernelCorrelation_le_one 2 ![p.1, p.2])).trans
        (mul_le_of_le_one_left (sq_nonneg _) (tentCutoff_mul_le_one R0 p.1 p.2))
    have h2c : Continuous (fun p : ℝ × ℝ ↦ sineKernelCorrelation 2 ![p.1, p.2]) := by
      simp_rw [sineKernelCorrelation_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact continuous_const.sub (continuous_sineKernel.pow 2)
    have hcont_prod : Continuous (fun p : ℝ × ℝ ↦
        tentCutoff R0 p.1 * tentCutoff R0 p.2 * goeHessKernel η0 p.1 p.2 ^ 2 *
          sineKernelCorrelation 2 ![p.1, p.2]) :=
      ((((continuous_tentCutoff R0).comp continuous_fst).mul
        ((continuous_tentCutoff R0).comp continuous_snd)).mul
        (continuous_goeHessKernel_sq_comp hη continuous_fst continuous_snd)).mul h2c
    have hint := (integrable_goeHessKernel_sq_prod hη).mono' hcont_prod.aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (tentCutoff_nonneg R0 p.1) (tentCutoff_nonneg R0 p.2)) (sq_nonneg _))
          (sineKernelCorrelation_nonneg 2 ![p.1, p.2]))]
        exact hpt p)
    exact (integral_mono hint (integrable_goeHessKernel_sq_prod hη) hpt).trans
      (integral_goeHessKernel_sq_prod hη).le
  obtain ⟨V0, hV0_eq⟩ : ∃ x : ℝ, x = 1 / (8 * η0 ^ 2) + 20 / R0 + 1e-10 := ⟨_, rfl⟩
  obtain ⟨S0, hS0_eq⟩ : ∃ x : ℝ,
      x = Real.pi / (4 * η0 ^ 3) - 8 / R0 ^ 3 - 1e-10 := ⟨_, rfl⟩
  obtain ⟨O0, hO0_eq⟩ : ∃ x : ℝ, x = 3 * Real.pi ^ 2 / (4 * η0 ^ 4) + 1e-12 := ⟨_, rfl⟩
  have hev_V : ∀ᶠ N : ℕ in atTop,
      variance (fun g ↦ dysonBulkLinearStatistic (gaussianEnsemble 1 (N + 1) g)
        (isHermitian_gaussianEnsemble 1 (N + 1) g) 0 ρ φ)
        (gaussianMatrixMeasure (N + 1)) ≤ V0 :=
    ((variance_cutoff_tendsto h1 h2 hφ_cont hφ_supp).eventually
      (Iio_mem_nhds (by rw [hV0_eq]; linarith))).mono fun _ h ↦ h.le
  have hev_S : ∀ᶠ N : ℕ in atTop,
      S0 ≤ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (N + 1) g)
        (isHermitian_gaussianEnsemble 1 (N + 1) g) 1 0 ρ OS ∂gaussianMatrixMeasure (N + 1) :=
    ((h1 OS hOS_cont hOS_supp).eventually
      (Ioi_mem_nhds (by rw [hS0_eq]; linarith))).mono fun _ h ↦ h.le
  have hev_O : ∀ᶠ N : ℕ in atTop,
      ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (N + 1) g)
        (isHermitian_gaussianEnsemble 1 (N + 1) g) 2 0 ρ OO
        ∂gaussianMatrixMeasure (N + 1) ≤ O0 :=
    ((h2 OO hOO_cont hOO_supp).eventually
      (Iio_mem_nhds (by rw [hO0_eq]; linarith))).mono fun _ h ↦ h.le
  have hev_N : ∀ᶠ N : ℕ in atTop, (1e12 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    refine eventually_atTop.mpr ⟨10 ^ 12, fun n hn ↦ ?_⟩
    have hn1 : (10 ^ 12 : ℕ) ≤ n + 1 := by omega
    have hcast : ((10 ^ 12 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hn1
    have heq : (1e12 : ℝ) = ((10 ^ 12 : ℕ) : ℝ) := by norm_num
    exact heq.le.trans hcast
  obtain ⟨N, ⟨hNV, hNS⟩, hNO, hM_real⟩ :=
    ((hev_V.and hev_S).and (hev_O.and hev_N)).exists
  have hS0_lo : (7.8e-7 : ℝ) ≤ S0 := by rw [hS0_eq, hη0_eq, hR0_eq]; linarith
  have hstep := goe_cramer_rao_finite_step (M := N + 1) hρ h3ρ_η0 hη_le_R
    (by linarith) hNV hNS hNO
  have hO0_nn : 0 ≤ O0 := by rw [hO0_eq]; positivity
  have hO0_hi : O0 ≤ (7.5e-8 : ℝ) := by
    have hpi2 : Real.pi ^ 2 < (9.93 : ℝ) := by nlinarith
    rw [hO0_eq, hη0_eq]; linarith
  have hFac1 : (1 + (1 / 100 : ℝ)) * V0 +
      (1 + (1 / 100 : ℝ)⁻¹) * (48 * η0 ^ 2 / (ρ ^ 2 * R0 ^ 2)) ≤ (1.27e-5 : ℝ) := by
    have htail : 48 * η0 ^ 2 / (ρ ^ 2 * R0 ^ 2) ≤ (5e-14 : ℝ) := by
      rw [show 48 * η0 ^ 2 / (ρ ^ 2 * R0 ^ 2) = (48 * η0 ^ 2 / R0 ^ 2) * (1 / ρ ^ 2) by ring,
        hη0_eq, hR0_eq]
      linarith [mul_le_mul_of_nonneg_left hρ_inv_sq
        (by norm_num : (0 : ℝ) ≤ 48 * (100 : ℝ) ^ 2 / (1e10 : ℝ) ^ 2)]
    have hV0_hi : V0 ≤ (1.25021e-5 : ℝ) := by rw [hV0_eq, hη0_eq, hR0_eq]; norm_num
    linarith
  have hFac2 : (2 * ((N + 1 : ℕ) : ℝ) * ρ ^ 2)⁻¹ * (12 / (ρ ^ 2 * η0 ^ 2)) +
      16 / (ρ * η0 ^ 5) + (1 / 2 : ℝ) * (O0 + 192 / (ρ ^ 2 * η0 ^ 3 * R0)) ≤
      (4.5e-8 : ℝ) := by
    have ht1 : (2 * ((N + 1 : ℕ) : ℝ) * ρ ^ 2)⁻¹ * (12 / (ρ ^ 2 * η0 ^ 2)) ≤
        (1e-13 : ℝ) := by
      have ha : (2 * ((N + 1 : ℕ) : ℝ) * ρ ^ 2)⁻¹ ≤ (5e-12 : ℝ) := by
        rw [show (2 * ((N + 1 : ℕ) : ℝ) * ρ ^ 2)⁻¹ =
          (1 / (2 * ((N + 1 : ℕ) : ℝ))) * (1 / ρ ^ 2) by
          field_simp [hρ.ne', show ((N + 1 : ℕ) : ℝ) ≠ 0 by positivity]]
        have hm : 1 / (2 * ((N + 1 : ℕ) : ℝ)) ≤ (5e-13 : ℝ) := by
          rw [show (5e-13 : ℝ) = 1 / (2 * 1e12) by norm_num]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith [mul_le_mul hm hρ_inv_sq (by positivity) (by norm_num)]
      have hb : 12 / (ρ ^ 2 * η0 ^ 2) ≤ (0.012 : ℝ) := by
        rw [show 12 / (ρ ^ 2 * η0 ^ 2) = (12 / η0 ^ 2) * (1 / ρ ^ 2) by ring, hη0_eq]
        linarith [mul_le_mul_of_nonneg_left hρ_inv_sq
          (by norm_num : (0 : ℝ) ≤ 12 / (100 : ℝ) ^ 2)]
      linarith [mul_le_mul ha hb (by positivity) (by norm_num)]
    have ht2 : 16 / (ρ * η0 ^ 5) ≤ (6.4e-9 : ℝ) := by
      rw [show 16 / (ρ * η0 ^ 5) = (16 / η0 ^ 5) * (1 / ρ) by ring, hη0_eq]
      linarith [mul_le_mul_of_nonneg_left hρ_inv
        (by norm_num : (0 : ℝ) ≤ 16 / (100 : ℝ) ^ 5)]
    have ht3 : 192 / (ρ ^ 2 * η0 ^ 3 * R0) ≤ (2e-13 : ℝ) := by
      rw [show 192 / (ρ ^ 2 * η0 ^ 3 * R0) = (192 / (η0 ^ 3 * R0)) * (1 / ρ ^ 2) by ring,
        hη0_eq, hR0_eq]
      linarith [mul_le_mul_of_nonneg_left hρ_inv_sq
        (by norm_num : (0 : ℝ) ≤ 192 / ((100 : ℝ) ^ 3 * (1e10 : ℝ)))]
    linarith
  have hDen_nn : 0 ≤ (2 * ((N + 1 : ℕ) : ℝ) * ρ ^ 2)⁻¹ * (12 / (ρ ^ 2 * η0 ^ 2)) +
      16 / (ρ * η0 ^ 5) + (1 / 2 : ℝ) * (O0 + 192 / (ρ ^ 2 * η0 ^ 3 * R0)) := by positivity
  have hLHS : (6.08e-13 : ℝ) ≤ S0 ^ 2 := by nlinarith
  have hRHS := hstep.trans (mul_le_mul hFac1 hFac2 hDen_nn (by norm_num))
  linarith

end Refutation

end ProbabilityTheory

end
end
