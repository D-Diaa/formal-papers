module

public import PaperLib.Analysis.Fourier.HolderApprox.Basic

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.Analysis.Fourier.UnitCircleSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dirichlet Kernel Bounds, Laurent Fourier Approximation, and Bernstein Inequalities

This module builds on `PaperLib.Analysis.Fourier.HolderApprox.Basic` to establish pointwise
and logarithmic $L^1$ Lebesgue-constant bounds for the symmetric Dirichlet kernel and the
one-sided Dirichlet-type kernel, prove the quantitative uniform $O(\log N / N^{\kappa + \alpha})$
approximation error and uniform $C^{\kappa,\alpha} \to C^{\kappa,\beta}$ boundedness for
symmetric Laurent Fourier truncations, prove the classical and Hölder Bernstein inequalities for
Laurent polynomials, and record non-vacuity and non-tautology witnesses for `IsCircleCkHolder`.

## Main declarations

* `Fourier.norm_circleDirichletKernel_le_two_mul_add_one`,
  `Fourier.norm_circleDirichletKernel_le_two_div`,
  `Fourier.norm_one_sub_exp_mul_norm_circleDirichletKernel_le`,
  `Fourier.exists_integral_norm_circleDirichletKernel_le_log`,
  `Fourier.oneSidedDirichletKernel`, `Fourier.oneSidedDirichletKernel_def`,
  `Fourier.oneSidedDirichletKernel_apply`, `Fourier.continuous_oneSidedDirichletKernel`,
  `Fourier.exists_integral_norm_oneSidedDirichletKernel_le_log`: pointwise bounds and logarithmic
  $L^1$ Lebesgue-constant bounds for the symmetric and one-sided Dirichlet kernels.
* `Fourier.exists_circleSupNorm_sub_laurentFourierTrunc_le`,
  `Fourier.exists_circleCkHolderNorm_laurentFourierTrunc_le`: uniform
  $O(\log N / N^{\kappa + \alpha})$ approximation and uniform
  $C^{\kappa,\alpha} \to C^{\kappa,\beta}$ boundedness of Laurent Fourier truncations.
* `Fourier.circleSupNorm_angularDeriv_le_of_isLaurentPolyOfDegLe`,
  `Fourier.exists_circleSupNorm_angularDeriv_le_holderSeminorm`: classical and Hölder Bernstein
  inequalities for Laurent polynomials.
* `Fourier.isCircleCkHolder_zpow`, `Fourier.not_isCircleCkHolder_indicator_one`: non-vacuity and
  non-tautology witnesses for `IsCircleCkHolder`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Finset Pointwise Real

namespace Fourier

local instance factTwoPiPosEst : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma exp_I_mem_sphere (θ : ℝ) : Complex.exp (Complex.I * θ) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exists_exp_I_eq_of_mem_sphere {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ θ : ℝ, Complex.exp (Complex.I * θ) = ζ := by
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  refine ⟨Complex.arg ζ, ?_⟩
  rw [mul_comm]
  have h := Complex.norm_mul_exp_arg_mul_I ζ
  rwa [hζ, Complex.ofReal_one, one_mul] at h

private lemma exp_I_add_int_two_pi (θ : ℝ) (m : ℤ) :
    Complex.exp (Complex.I * ((θ + m * (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have hper : Complex.exp (Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hper, mul_one]

private lemma norm_exp_I_sub_exp_I_eq (θ φ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ =
      ‖(1 : ℂ) - Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ := by
  have hfac : Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ) =
      Complex.exp (Complex.I * θ) * (1 - Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_exp_I_sub_le (θ φ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ≤ |θ - φ| := by
  have hdiff (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s))
      (Complex.I * Complex.exp (Complex.I * t)) t := by
    simpa [mul_comm] using (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).cexp
  have hlip : LipschitzWith 1 (fun s : ℝ ↦ Complex.exp (Complex.I * s)) :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hdiff t).differentiableAt) fun t ↦ by
      rw [(hdiff t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_mul,
        Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa [dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul θ φ

private lemma norm_exp_I_sub_le_dist_addCircle (θ φ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ≤
      dist (θ : AddCircle (2 * Real.pi)) (φ : AddCircle (2 * Real.pi)) := by
  obtain ⟨t, ht_coe, ht_abs, _⟩ :=
    AddCircle.exists_coe_eq_and_abs_eq_norm
      ((θ : AddCircle (2 * Real.pi)) - (φ : AddCircle (2 * Real.pi)))
  have h0 : ((θ - φ - t : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, ht_coe, sub_self]
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
  obtain ⟨m, hm⟩ := h0; rw [zsmul_eq_mul] at hm
  have hexp : Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) := by
    rw [show φ - θ = (-t) + (-m : ℤ) * (2 * Real.pi) by push_cast; linarith]
    exact exp_I_add_int_two_pi (-t) (-m)
  rw [norm_exp_I_sub_exp_I_eq, hexp]
  have h1 : ‖(1 : ℂ) - Complex.exp (Complex.I * ((-t : ℝ) : ℂ))‖ =
      ‖Complex.exp (Complex.I * (0 : ℝ)) - Complex.exp (Complex.I * ((-t : ℝ) : ℂ))‖ := by simp
  rw [h1, dist_eq_norm, ← ht_abs]; simpa using norm_exp_I_sub_le 0 (-t)

private lemma fourier_two_pi_coe_eq_exp_I (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * θ) := by
  rw [fourier_coe_apply]; congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast; field_simp [hpi]

private lemma fourier_two_pi_neg_coe_eq_exp_neg_I (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) (-k) (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (-Complex.I * (k : ℂ) * θ) := by
  rw [fourier_two_pi_coe_eq_exp_I]; congr 1; push_cast; ring

/-! ### 1. Dirichlet Kernel Pointwise and $L^1$ Lebesgue-Constant Bounds -/

/-- Trivial pointwise bound `‖D_N(x)‖ ≤ 2 * N + 1` on `AddCircle T`. -/
theorem norm_circleDirichletKernel_le_two_mul_add_one {T : ℝ} (N : ℕ) (x : AddCircle T) :
    ‖AddCircle.circleDirichletKernel N x‖ ≤ 2 * (N : ℝ) + 1 := by
  rw [AddCircle.circleDirichletKernel_def]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖fourier (T := T) k x‖ =
      ∑ _k ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [fourier_apply, Circle.norm_coe]
  rw [h1, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  exact_mod_cast (show ((N : ℤ) + 1 - -(N : ℤ)).toNat ≤ 2 * N + 1 by omega)

/-- Chord-denominator pointwise bound `‖D_N(θ)‖ ≤ 2 / ‖1 - exp (I * θ)‖` whenever
`Complex.exp (I * θ) ≠ 1`. -/
theorem norm_circleDirichletKernel_le_two_div (N : ℕ) {θ : ℝ}
    (hθ : Complex.exp (Complex.I * θ) ≠ 1) :
    ‖AddCircle.circleDirichletKernel N (θ : AddCircle (2 * Real.pi))‖ ≤
      2 / ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ := by
  set ζ : ℂ := Complex.exp (Complex.I * θ)
  have hζ_norm : ‖ζ‖ = 1 := by dsimp only [ζ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hmul : (1 - ζ) * AddCircle.circleDirichletKernel N (θ : AddCircle (2 * Real.pi)) =
      ζ ^ (-(N : ℤ)) - ζ ^ ((N : ℤ) + 1) := by
    rw [AddCircle.circleDirichletKernel_def]; dsimp only
    have hsum : ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
        ζ ^ (-(N : ℤ)) * ∑ j ∈ Finset.range (2 * N + 1), ζ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k ↦ (k + N).toNat)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun a ha b hb hab ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega)
        (fun j hj ↦ by
          rw [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨(j : ℤ) - N, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          rw [fourier_two_pi_coe_eq_exp_I, ← zpow_natCast, ← zpow_add₀ (Complex.exp_ne_zero _),
            show -(N : ℤ) + ((k + N).toNat : ℤ) = k by omega, ← Complex.exp_int_mul]
          congr 1; ring)
    rw [hsum, ← mul_assoc, mul_comm (1 - ζ) (ζ ^ (-(N : ℤ))), mul_assoc, mul_comm (1 - ζ),
      geom_sum_mul_neg, mul_sub, mul_one, ← zpow_natCast, ← zpow_add₀ (Complex.exp_ne_zero _)]
    congr 2; omega
  have hnorm : ‖(1 - ζ) * AddCircle.circleDirichletKernel N (θ : AddCircle (2 * Real.pi))‖ ≤ 2 := by
    rw [hmul]
    exact (norm_sub_le _ _).trans_eq (by
      rw [norm_zpow, norm_zpow, hζ_norm, one_zpow, one_zpow]; norm_num)
  rw [norm_mul] at hnorm
  exact (le_div_iff₀' (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hθ)))).mpr hnorm

/-- Cleared-denominator chord bound `‖1 - exp (I * θ)‖ * ‖D_N(θ)‖ ≤ 2` for all `θ : ℝ`. -/
theorem norm_one_sub_exp_mul_norm_circleDirichletKernel_le (N : ℕ) (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ *
      ‖AddCircle.circleDirichletKernel N (θ : AddCircle (2 * Real.pi))‖ ≤ 2 := by
  by_cases hθ : Complex.exp (Complex.I * θ) = 1
  · rw [hθ, sub_self, norm_zero, zero_mul]; exact zero_le_two
  · exact (le_div_iff₀' (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hθ)))).mp
      (norm_circleDirichletKernel_le_two_div N hθ)

private lemma chord_lower_on_Icc {θ : ℝ} (h0 : 0 < θ) (hpi : θ ≤ Real.pi) :
    2 / Real.pi * θ ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ ∧
      2 / Real.pi * θ ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))‖ := by
  have hb := FourierSeries.two_div_pi_mul_min_le_norm_one_sub_exp_I ⟨h0.le, by linarith⟩
  rw [min_eq_left (by linarith)] at hb
  have hconj : ‖(1 : ℂ) - Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))‖ =
      ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    rw [← Complex.norm_conj]
    congr 1; rw [map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_neg]; congr 2; ring
  exact ⟨by simpa only [mul_comm (θ : ℂ) Complex.I] using hb, hconj ▸ hb⟩

private lemma integral_norm_kernel_le_of_bounds {K : AddCircle (2 * Real.pi) → ℂ}
    (hK_cont : Continuous K) {M : ℝ} (hM : 1 ≤ M)
    (hpt_sup : ∀ θ : ℝ, ‖K (θ : AddCircle (2 * Real.pi))‖ ≤ 4 * M)
    (hpt_chord : ∀ θ : ℝ, Complex.exp (Complex.I * θ) ≠ 1 →
      ‖K (θ : AddCircle (2 * Real.pi))‖ ≤ 4 / ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖) :
    ∫ x : AddCircle (2 * Real.pi), ‖K x‖ ∂AddCircle.haarAddCircle ≤
      (4 / Real.pi) * (1 + Real.pi * Real.log (Real.pi * M)) := by
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM
  set δ : ℝ := 1 / M
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_pi : δ ≤ Real.pi := by linarith [(div_le_one hM_pos).mpr hM, Real.two_le_pi]
  set g : ℝ → ℝ := fun θ ↦ ‖K (θ : AddCircle (2 * Real.pi))‖
  have hg_cont : Continuous g := hK_cont.norm.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hlift : ∫ x : AddCircle (2 * Real.pi), ‖K x‖ ∂AddCircle.haarAddCircle =
      (2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(-δ), g θ) +
        (∫ θ in (-δ)..δ, g θ) + (∫ θ in δ..Real.pi, g θ)) := by
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) (fun x ↦ ‖K x‖),
      show -Real.pi + 2 * Real.pi = Real.pi by ring,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-Real.pi) δ) (hg_cont.intervalIntegrable δ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-Real.pi) (-δ)) (hg_cont.intervalIntegrable (-δ) δ)]
  have hmid : ∫ θ in (-δ)..δ, g θ ≤ 8 :=
    (intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ ↦ hpt_sup θ).trans_eq (by
        rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [δ]
        field_simp [hM_pos.ne']; ring)
  have hinv_cont : ContinuousOn (fun θ : ℝ ↦ (2 * Real.pi) * θ⁻¹) (Set.uIcc δ Real.pi) := by
    rw [Set.uIcc_of_le hδ_le_pi]
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun θ hθ ↦
      (lt_of_lt_of_le hδ_pos hθ.1).ne')
  have hint_inv :
      ∫ θ in δ..Real.pi, (2 * Real.pi) * θ⁻¹ = 2 * Real.pi * Real.log (Real.pi * M) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ_pos Real.pi_pos,
      show Real.pi / δ = Real.pi * M by dsimp only [δ]; field_simp [hM_pos.ne']]
  have htail (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∫ θ in δ..Real.pi, g (s * θ) ≤ 2 * Real.pi * Real.log (Real.pi * M) := by
    refine (intervalIntegral.integral_mono_on hδ_le_pi
      ((hg_cont.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      hinv_cont.intervalIntegrable fun θ hθ ↦ ?_).trans_eq hint_inv
    have hθ_pos : 0 < θ := lt_of_lt_of_le hδ_pos hθ.1
    have hchord : 2 / Real.pi * θ ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ))‖ := by
      rcases hs with rfl | rfl
      · simpa using (chord_lower_on_Icc hθ_pos hθ.2).1
      · simpa using (chord_lower_on_Icc hθ_pos hθ.2).2
    have hne1 : Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)) ≠ 1 := fun heq ↦ by
      have h0 : ‖(1 : ℂ) - Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ))‖ = 0 := by
        rw [heq, sub_self, norm_zero]
      linarith [show (0 : ℝ) < 2 / Real.pi * θ by positivity]
    exact ((hpt_chord (s * θ) hne1).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hchord)).trans_eq
      (by field_simp [Real.pi_ne_zero, hθ_pos.ne']; ring)
  have hright : ∫ θ in δ..Real.pi, g θ ≤ 2 * Real.pi * Real.log (Real.pi * M) := by
    simpa using htail 1 (Or.inl rfl)
  have hleft : ∫ θ in (-Real.pi)..(-δ), g θ ≤ 2 * Real.pi * Real.log (Real.pi * M) := by
    rw [← intervalIntegral.integral_comp_neg (a := δ) (b := Real.pi) g]
    simpa using htail (-1) (Or.inr rfl)
  rw [hlift]
  have hlog_nn : 0 ≤ Real.log (Real.pi * M) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
  have hpi : 0 < Real.pi := Real.pi_pos
  exact (mul_le_mul_of_nonneg_left (by nlinarith : (∫ θ in (-Real.pi)..(-δ), g θ) +
      (∫ θ in (-δ)..δ, g θ) + (∫ θ in δ..Real.pi, g θ) ≤
      8 + 8 * Real.pi * Real.log (Real.pi * M)) (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero]; ring)

private lemma four_div_pi_log_bound {M : ℝ} (hM : 2 ≤ M) :
    (4 / Real.pi) * (1 + Real.pi * Real.log (Real.pi * M)) ≤
      ((4 / Real.pi) * ((1 + Real.pi * Real.log Real.pi) / Real.log 2 + Real.pi)) * Real.log M := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogpi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  rw [Real.log_mul Real.pi_pos.ne' (by linarith : M ≠ 0), mul_assoc]
  have h1 : 1 + Real.pi * Real.log Real.pi ≤
      ((1 + Real.pi * Real.log Real.pi) / Real.log 2) * Real.log M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos hM) (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Upper Lebesgue-constant bound**: there exists `C > 0` such that for all `N ≥ 2`,
`∫ x, ‖D_N(x)‖ ∂haarAddCircle ≤ C * Real.log N`. -/
theorem exists_integral_norm_circleDirichletKernel_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∫ x : AddCircle (2 * Real.pi),
        ‖AddCircle.circleDirichletKernel N x‖ ∂AddCircle.haarAddCircle ≤ C * Real.log N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogpi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  refine ⟨(4 / Real.pi) * ((1 + Real.pi * Real.log Real.pi) / Real.log 2 + Real.pi), by positivity,
    fun N hN ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact (integral_norm_kernel_le_of_bounds (AddCircle.continuous_circleDirichletKernel N)
    (by linarith : (1 : ℝ) ≤ N)
    (fun θ ↦ (norm_circleDirichletKernel_le_two_mul_add_one N _).trans (by linarith))
    (fun θ hθ ↦ (norm_circleDirichletKernel_le_two_div N hθ).trans
      (div_le_div_of_nonneg_right (by norm_num) (norm_nonneg _)))).trans
    (four_div_pi_log_bound hN2)

/-- The **one-sided Dirichlet-type kernel** `K_M^-(x) = 1 + 2 ∑_{k = 1}^{M} e_{-k}(x)` on
`AddCircle (2 * π)`. -/
def oneSidedDirichletKernel (M : ℕ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 M, fourier (T := 2 * Real.pi) (-(k : ℤ)) x

/-- Function-level definitional equation for `Fourier.oneSidedDirichletKernel`. -/
theorem oneSidedDirichletKernel_def (M : ℕ) :
    oneSidedDirichletKernel M =
      fun x ↦ 1 + 2 * ∑ k ∈ Finset.Icc 1 M, fourier (T := 2 * Real.pi) (-(k : ℤ)) x := by rfl

@[simp, grind =] theorem oneSidedDirichletKernel_apply (M : ℕ) (x : AddCircle (2 * Real.pi)) :
    oneSidedDirichletKernel M x =
      1 + 2 * ∑ k ∈ Finset.Icc 1 M, fourier (T := 2 * Real.pi) (-(k : ℤ)) x := by rfl

@[fun_prop] theorem continuous_oneSidedDirichletKernel (M : ℕ) :
    Continuous (oneSidedDirichletKernel M) := by rw [oneSidedDirichletKernel_def]; fun_prop

/-- **Logarithmic $L^1$ bound for the one-sided Dirichlet-type kernel**: there exists `C > 0`
such that for all `M : ℕ`,
`∫ x, ‖oneSidedDirichletKernel M x‖ ∂haarAddCircle ≤ C * Real.log (M + 2)`. -/
theorem exists_integral_norm_oneSidedDirichletKernel_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
      ∫ x : AddCircle (2 * Real.pi),
        ‖oneSidedDirichletKernel M x‖ ∂AddCircle.haarAddCircle ≤
        C * Real.log ((M : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogpi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  refine ⟨(4 / Real.pi) * ((1 + Real.pi * Real.log Real.pi) / Real.log 2 + Real.pi), by positivity,
    fun M ↦ ?_⟩
  have hM2 : (2 : ℝ) ≤ (M : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hsup (θ : ℝ) : ‖oneSidedDirichletKernel M (θ : AddCircle (2 * Real.pi))‖ ≤
      4 * ((M : ℝ) + 2) := by
    rw [oneSidedDirichletKernel_apply]
    have hsum : ‖∑ k ∈ Finset.Icc 1 M,
        fourier (T := 2 * Real.pi) (-(k : ℤ)) (θ : AddCircle (2 * Real.pi))‖ ≤ (M : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_congr rfl fun _ _ ↦ by rw [fourier_apply, Circle.norm_coe],
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      exact_mod_cast (show M + 1 - 1 ≤ M by omega)
    exact ((norm_add_le _ _).trans_eq (by rw [norm_one, norm_mul, Complex.norm_ofNat])).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hchord (θ : ℝ) (hθ : Complex.exp (Complex.I * θ) ≠ 1) :
      ‖oneSidedDirichletKernel M (θ : AddCircle (2 * Real.pi))‖ ≤
        4 / ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ := by
    set w : ℂ := Complex.exp (-Complex.I * θ)
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hnorm_den : ‖(1 : ℂ) - w‖ = ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ := by
      rw [← Complex.norm_conj]; congr 1; dsimp only [w]
      rw [map_sub, map_one, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        neg_neg, Complex.conj_ofReal]
    have hsum_w : ∑ k ∈ Finset.Icc 1 M,
        fourier (T := 2 * Real.pi) (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        w * ∑ j ∈ Finset.range M, w ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun a ha b hb hab ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          (by have := Finset.mem_range.mp hj; omega)), by simp⟩)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          rw [fourier_two_pi_neg_coe_eq_exp_neg_I, ← pow_succ', show k - 1 + 1 = k by omega]
          dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring)
    have hmul : (1 - w) * oneSidedDirichletKernel M (θ : AddCircle (2 * Real.pi)) =
        1 + w - 2 * w ^ (M + 1) := by
      rw [oneSidedDirichletKernel_apply, hsum_w, mul_add, mul_one,
        show (1 - w) * (2 * (w * ∑ j ∈ Finset.range M, w ^ j)) =
          2 * w * ((∑ j ∈ Finset.range M, w ^ j) * (1 - w)) by ring,
        geom_sum_mul_neg, pow_succ']; ring
    have hbd : ‖(1 - w) * oneSidedDirichletKernel M (θ : AddCircle (2 * Real.pi))‖ ≤ 4 := by
      rw [hmul]
      exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _)
        (by rw [norm_mul]))).trans_eq
        (by rw [norm_one, hw_norm, Complex.norm_ofNat, norm_pow, hw_norm, one_pow]; norm_num)
    rw [norm_mul, hnorm_den] at hbd
    exact (le_div_iff₀' (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hθ)))).mpr hbd
  exact (integral_norm_kernel_le_of_bounds (continuous_oneSidedDirichletKernel M) (by linarith)
    hsup hchord).trans (four_div_pi_log_bound hM2)

/-! ### 2. Quantitative Approximation and Hölder Boundedness of Laurent Fourier Truncations -/

/-- **Uniform $C^{\kappa,\alpha}(\mathbb{T})$ approximation error** for symmetric Laurent Fourier
truncations: for `κ : ℕ` and `α ∈ (0, 1)`, there exists `C > 0` such that for all `f` with
`IsCircleCkHolder κ α f` and all `N ≥ 2`,
`‖f - ℱ_N[f]‖_∞ ≤ C * ‖f‖_{C^{κ,α}} * (log N / N^{κ + α})`. -/
theorem exists_circleSupNorm_sub_laurentFourierTrunc_le (κ : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ), IsCircleCkHolder κ α f → ∀ N : ℕ, 2 ≤ N →
      circleSupNorm (fun ζ ↦ f ζ - laurentFourierTrunc N f ζ) ≤
        C * circleCkHolderNorm κ α f * (Real.log N / (N : ℝ) ^ ((κ : ℝ) + α)) := by
  obtain ⟨CD, hCD_pos, hCD⟩ := exists_integral_norm_circleDirichletKernel_le_log
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := (2 * (2 + Real.sqrt 2) * (2 * Real.pi)) ^ κ *
    ((1 + 1 / Real.sqrt 2) * (4 * Real.pi) ^ α)
  set C : ℝ := (1 / Real.log 2 + CD) * A
  refine ⟨C, by positivity, fun f hf N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hF_cd : ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) := hf.1
  have hF_cont : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) := hF_cd.continuous
  set fc : C(AddCircle (2 * Real.pi), ℂ) := circleToAddCircle f hF_cont
  have hjack1 := AddCircle.bestTrigError_liftPeriodic_le_iteratedDeriv (T := 2 * Real.pi) κ N
    (periodic_exp_I f) hF_cd
  set fκ : C(AddCircle (2 * Real.pi), ℂ) := AddCircle.liftPeriodic (T := 2 * Real.pi)
    (iteratedDeriv κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))))
    ((periodic_exp_I f).iteratedDeriv κ) (hF_cd.continuous_iteratedDeriv κ le_rfl)
  have hfκ_hol : ∀ x y : AddCircle (2 * Real.pi),
      ‖fκ x - fκ y‖ ≤ circleCkHolderNorm κ α f * dist x y ^ α := fun x y ↦ by
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    change ‖fκ (θ : AddCircle (2 * Real.pi)) - fκ (φ : AddCircle (2 * Real.pi))‖ ≤ _
    rw [AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe,
      ← circleAngularDeriv_iterate_exp_I, ← circleAngularDeriv_iterate_exp_I]
    exact (norm_sub_le_circleHolderSeminorm hf.2 (exp_I_mem_sphere θ) (exp_I_mem_sphere φ)).trans
      (mul_le_mul (circleHolderSeminorm_iterate_le_circleCkHolderNorm κ α f)
        (Real.rpow_le_rpow (norm_nonneg _) (norm_exp_I_sub_le_dist_addCircle θ φ) hα0.le)
        (Real.rpow_nonneg (norm_nonneg _) _) (circleCkHolderNorm_nonneg κ α f))
  have hmod : AddCircle.supModulus fκ (2 * (2 * Real.pi) / ((N : ℝ) + 1)) ≤
      circleCkHolderNorm κ α f * (4 * Real.pi / ((N : ℝ) + 1)) ^ α := by
    have hm := AddCircle.supModulus_le_of_norm_sub_le_mul_dist_rpow hα0.le
      (circleCkHolderNorm_nonneg κ α f) hfκ_hol (δ := 2 * (2 * Real.pi) / ((N : ℝ) + 1))
      (by positivity)
    exact hm.trans_eq (by
      rw [show 2 * (2 * Real.pi) / ((N : ℝ) + 1) = 4 * Real.pi / ((N : ℝ) + 1) by ring])
  have hbest_fκ : AddCircle.bestTrigError N fκ ≤
      (1 + 1 / Real.sqrt 2) * (4 * Real.pi) ^ α * circleCkHolderNorm κ α f /
        ((N : ℝ) + 1) ^ α := by
    refine (AddCircle.bestTrigError_le_supModulus N fκ).trans
      ((mul_le_mul_of_nonneg_left hmod (by positivity)).trans_eq ?_)
    rw [Real.div_rpow (by positivity) hN1_pos.le]; ring
  have hbest_fc : AddCircle.bestTrigError N fc ≤
      A * circleCkHolderNorm κ α f / (N : ℝ) ^ ((κ : ℝ) + α) := by
    have h1 : AddCircle.bestTrigError N fc ≤
        (2 * (2 + Real.sqrt 2) * (2 * Real.pi) / ((N : ℝ) + 1)) ^ κ *
          ((1 + 1 / Real.sqrt 2) * (4 * Real.pi) ^ α * circleCkHolderNorm κ α f /
            ((N : ℝ) + 1) ^ α) :=
      hjack1.trans (mul_le_mul_of_nonneg_left hbest_fκ (by positivity))
    have hpow_le : ((N : ℝ) + 1) ^ ((κ : ℝ) + α) ≥ (N : ℝ) ^ ((κ : ℝ) + α) :=
      Real.rpow_le_rpow hN_pos.le (by linarith) (by positivity)
    have hrew : (2 * (2 + Real.sqrt 2) * (2 * Real.pi) / ((N : ℝ) + 1)) ^ κ *
        ((1 + 1 / Real.sqrt 2) * (4 * Real.pi) ^ α * circleCkHolderNorm κ α f /
          ((N : ℝ) + 1) ^ α) =
        A * circleCkHolderNorm κ α f / ((N : ℝ) + 1) ^ ((κ : ℝ) + α) := by
      rw [div_pow, Real.rpow_add hN1_pos, Real.rpow_natCast]; dsimp only [A]; ring
    rw [hrew] at h1
    exact h1.trans (div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (circleCkHolderNorm_nonneg κ α f)) (by positivity) hpow_le)
  obtain ⟨P, hP_mem, hP_eq⟩ := AddCircle.exists_mem_trigPolySubspace_norm_sub_eq N fc
  have herr_pt (θ : ℝ) : ‖f (Complex.exp (Complex.I * θ)) -
      laurentFourierTrunc N f (Complex.exp (Complex.I * θ))‖ ≤
      (1 + CD * Real.log N) * ‖fc - P‖ := by
    set x : AddCircle (2 * Real.pi) := (θ : AddCircle (2 * Real.pi))
    have hdiff : f (Complex.exp (Complex.I * θ)) -
        laurentFourierTrunc N f (Complex.exp (Complex.I * θ)) =
        (fc - P) x - AddCircle.circlePartialSum (T := 2 * Real.pi) N (fc - P) x := by
      rw [laurentFourierTrunc_eq_circlePartialSum N f hF_cont θ]
      have hfc_int : Integrable (⇑fc) AddCircle.haarAddCircle :=
        fc.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hP_int : Integrable (⇑P) AddCircle.haarAddCircle :=
        P.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hsub_int : Integrable (⇑(fc - P)) AddCircle.haarAddCircle :=
        (fc - P).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hconv_sub : AddCircle.circlePartialSum (T := 2 * Real.pi) N (fc - P) x =
          AddCircle.circlePartialSum (T := 2 * Real.pi) N fc x - P x := by
        rw [AddCircle.circlePartialSum_eq_circleConv N hsub_int,
          show (⇑(fc - P) : AddCircle (2 * Real.pi) → ℂ) = ⇑fc - ⇑P from rfl,
          AddCircle.circleConv_sub_right_of_continuous_left
            (AddCircle.continuous_circleDirichletKernel N) hfc_int hP_int,
          Pi.sub_apply, ← AddCircle.circlePartialSum_eq_circleConv N hfc_int,
          ← AddCircle.circlePartialSum_eq_circleConv N hP_int,
          circlePartialSum_eq_self_of_mem_trigPolySubspace hP_mem x]
      rw [hconv_sub, ← circleToAddCircle_coe f hF_cont θ]
      change fc x - AddCircle.circlePartialSum (T := 2 * Real.pi) N fc x =
        (fc x - P x) - (AddCircle.circlePartialSum (T := 2 * Real.pi) N fc x - P x)
      ring
    rw [hdiff]
    have hconv_bd : ‖AddCircle.circlePartialSum (T := 2 * Real.pi) N (fc - P) x‖ ≤
        CD * Real.log N * ‖fc - P‖ := by
      rw [AddCircle.circlePartialSum_eq_circleConv N
        ((fc - P).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
      exact (AddCircle.norm_circleConv_le_of_norm_le
        ((AddCircle.continuous_circleDirichletKernel N).integrable_of_hasCompactSupport
          (.of_compactSpace _)) (fc - P).norm_coe_le_norm x).trans
        (mul_le_mul_of_nonneg_right (hCD N hN) (norm_nonneg _))
    exact ((norm_sub_le _ _).trans
      (add_le_add ((fc - P).norm_coe_le_norm x) hconv_bd)).trans_eq (by ring)
  refine circleSupNorm_le fun ζ hζ ↦ ?_
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
  have h1_le : 1 ≤ (1 / Real.log 2) * Real.log N := by
    rw [one_div_mul_eq_div, one_le_div hlog2]
    exact Real.log_le_log two_pos (by exact_mod_cast hN)
  have hlog_bd : 1 + CD * Real.log N ≤ (1 / Real.log 2 + CD) * Real.log N := by linarith
  have hnn : 0 ≤ A * circleCkHolderNorm κ α f / (N : ℝ) ^ ((κ : ℝ) + α) :=
    div_nonneg (mul_nonneg (by positivity) (circleCkHolderNorm_nonneg κ α f)) (by positivity)
  have hCDlog_nn : 0 ≤ 1 + CD * Real.log N :=
    add_nonneg zero_le_one
      (mul_nonneg hCD_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))
  exact ((herr_pt θ).trans (mul_le_mul hlog_bd (hP_eq ▸ hbest_fc) (norm_nonneg _)
    (by linarith [hlog_bd, hCDlog_nn]))).trans_eq (by dsimp only [C]; ring)

private lemma min_le_rpow_mul_rpow {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : min a b ≤ a ^ (1 - γ) * b ^ γ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [min_eq_left hb]; exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hb _)
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [min_eq_right ha_pos.le]
    exact mul_nonneg (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg le_rfl _)
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    calc a = a ^ (1 - γ) * a ^ γ := by rw [← Real.rpow_add ha_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ a ^ (1 - γ) * b ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_pos.le hab hγ0)
            (Real.rpow_nonneg ha_pos.le _)
  · rw [min_eq_right hba]
    calc b = b ^ (1 - γ) * b ^ γ := by rw [← Real.rpow_add hb_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ a ^ (1 - γ) * b ^ γ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb_pos.le hba (sub_nonneg.mpr hγ1))
            (Real.rpow_nonneg hb_pos.le _)

private lemma integral_chord_rpow_sub_one_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {g : AddCircle (2 * Real.pi) → ℂ} (hg : Continuous g) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ θ : ℝ, θ ∈ Set.Icc (-Real.pi) Real.pi → θ ≠ 0 →
      ‖g (θ : AddCircle (2 * Real.pi))‖ ≤
        M * ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ ^ (δ - 1)) :
    ‖∫ y : AddCircle (2 * Real.pi), g y ∂AddCircle.haarAddCircle‖ ≤
      M * (Real.pi / 2) ^ (1 - δ) * (Real.pi ^ δ / (Real.pi * δ)) := by
  have hg_norm : Continuous (fun θ : ℝ ↦ ‖g (θ : AddCircle (2 * Real.pi))‖) :=
    hg.norm.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hstep1 : ‖∫ y : AddCircle (2 * Real.pi), g y ∂AddCircle.haarAddCircle‖ ≤
      (2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(0 : ℝ), ‖g (θ : AddCircle (2 * Real.pi))‖) +
        (∫ θ in (0 : ℝ)..Real.pi, ‖g (θ : AddCircle (2 * Real.pi))‖)) := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) (fun y ↦ ‖g y‖),
      show -Real.pi + 2 * Real.pi = Real.pi by ring,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_norm.intervalIntegrable (-Real.pi) 0) (hg_norm.intervalIntegrable 0 Real.pi)]
  have hcoeff_nn : 0 ≤ M * (Real.pi / 2) ^ (1 - δ) :=
    mul_nonneg hM (Real.rpow_nonneg (by positivity) _)
  have hdom_int : IntervalIntegrable (fun θ : ℝ ↦ M * (Real.pi / 2) ^ (1 - δ) * θ ^ (δ - 1))
      MeasureTheory.volume 0 Real.pi :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < δ - 1)).const_mul _
  have hdom_val : ∫ θ in (0 : ℝ)..Real.pi, M * (Real.pi / 2) ^ (1 - δ) * θ ^ (δ - 1) =
      M * (Real.pi / 2) ^ (1 - δ) * (Real.pi ^ δ / δ) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < δ - 1)), sub_add_cancel,
      Real.zero_rpow hδ.ne', sub_zero]
  have hside (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∫ θ in (0 : ℝ)..Real.pi, ‖g ((s * θ : ℝ) : AddCircle (2 * Real.pi))‖ ≤
        M * (Real.pi / 2) ^ (1 - δ) * (Real.pi ^ δ / δ) := by
    refine (intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le
      ((hg_norm.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi)
      hdom_int ?_).trans_eq hdom_val
    have hne0 : ∀ᵐ θ ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) Real.pi), θ ≠ 0 := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (0 : ℝ))] with θ hθ _
      exact hθ
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, hne0] with θ hθ hθne
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 hθne.symm
    have hst_mem : s * θ ∈ Set.Icc (-Real.pi) Real.pi := by
      rcases hs with rfl | rfl <;> constructor <;> linarith [hθ.1, hθ.2]
    have hst_ne : s * θ ≠ 0 := by rcases hs with rfl | rfl <;> linarith
    have hchord : 2 / Real.pi * θ ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ))‖ := by
      rcases hs with rfl | rfl
      · simpa using (chord_lower_on_Icc hθ_pos hθ.2).1
      · simpa using (chord_lower_on_Icc hθ_pos hθ.2).2
    have hrpow : ‖(1 : ℂ) - Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ))‖ ^ (δ - 1) ≤
        (Real.pi / 2) ^ (1 - δ) * θ ^ (δ - 1) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 2 / Real.pi * θ) hchord
        (by linarith : δ - 1 ≤ 0)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by positivity) hθ_pos.le,
        show (2 / Real.pi) ^ (δ - 1) = (Real.pi / 2) ^ (1 - δ) by
          rw [show (2 / Real.pi) = (Real.pi / 2)⁻¹ by rw [inv_div],
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub]]
    exact (hbd (s * θ) hst_mem hst_ne).trans
      ((mul_le_mul_of_nonneg_left hrpow hM).trans_eq (by ring))
  have hr : ∫ θ in (0 : ℝ)..Real.pi, ‖g (θ : AddCircle (2 * Real.pi))‖ ≤
      M * (Real.pi / 2) ^ (1 - δ) * (Real.pi ^ δ / δ) := by simpa using hside 1 (Or.inl rfl)
  have hl : ∫ θ in (-Real.pi)..(0 : ℝ), ‖g (θ : AddCircle (2 * Real.pi))‖ ≤
      M * (Real.pi / 2) ^ (1 - δ) * (Real.pi ^ δ / δ) := by
    have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi)
      (fun θ ↦ ‖g (θ : AddCircle (2 * Real.pi))‖)
    rw [neg_zero] at hneg
    rw [← hneg]
    simpa using hside (-1) (Or.inr rfl)
  exact (hstep1.trans (mul_le_mul_of_nonneg_left (add_le_add hl hr) (by positivity))).trans_eq
    (by field_simp [Real.pi_ne_zero]; ring)

private lemma exp_I_ne_one_of_mem_Icc_ne_zero {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi)
    (ht0 : t ≠ 0) : Complex.exp (Complex.I * t) ≠ 1 := fun heq ↦ by
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · have hmt : 0 < -t := neg_pos.mpr hlt
    have hb := (chord_lower_on_Icc hmt (by linarith [ht.1])).2
    rw [neg_neg, heq, sub_self, norm_zero] at hb
    linarith [show 0 < 2 / Real.pi * (-t) by positivity]
  · have hb := (chord_lower_on_Icc hgt ht.2).1
    rw [heq, sub_self, norm_zero] at hb
    linarith [show 0 < 2 / Real.pi * t by positivity]

private lemma laurentFourierTrunc_holder_zero {α β : ℝ} (hβ0 : 0 < β) (hβα : β < α) (hα1 : α < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (f : ℂ → ℂ), IsCircleCkHolder 0 α f → ∀ N : ℕ,
      circleSupNorm (laurentFourierTrunc N f) ≤
        circleSupNorm f + C₁ * circleHolderSeminorm α f ∧
      circleHolderSeminorm β (laurentFourierTrunc N f) ≤ C₂ * circleHolderSeminorm α f := by
  set C₁ : ℝ := 2 * (Real.pi / 2) ^ (1 - α) * (Real.pi ^ α / (Real.pi * α))
  set C₂ : ℝ := (2 : ℝ) ^ (α - β) +
    4 * (Real.pi / 2) ^ (1 - (α - β)) * (Real.pi ^ (α - β) / (Real.pi * (α - β)))
  have hα0 : 0 < α := lt_trans hβ0 hβα
  have hαβ0 : 0 < α - β := sub_pos.mpr hβα
  have hαβ1 : α - β < 1 := by linarith
  refine ⟨C₁, C₂, by positivity, by positivity, fun f hf N ↦ ?_⟩
  have hcont : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) := hf.1.continuous
  set fc : C(AddCircle (2 * Real.pi), ℂ) := circleToAddCircle f hcont
  have hfc_int : Integrable (⇑fc) AddCircle.haarAddCircle :=
    fc.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdiff_rep (θ : ℝ) : laurentFourierTrunc N f (Complex.exp (Complex.I * θ)) -
      f (Complex.exp (Complex.I * θ)) =
      ∫ y : AddCircle (2 * Real.pi), AddCircle.circleDirichletKernel N y •
        (fc ((θ : AddCircle (2 * Real.pi)) - y) - fc (θ : AddCircle (2 * Real.pi)))
          ∂AddCircle.haarAddCircle := by
    rw [laurentFourierTrunc_eq_circlePartialSum N f hcont θ,
      AddCircle.circlePartialSum_eq_circleConv N hfc_int]
    have hconst : AddCircle.circleConv (AddCircle.circleDirichletKernel (T := 2 * Real.pi) N)
        (fun _ ↦ fc (θ : AddCircle (2 * Real.pi))) (θ : AddCircle (2 * Real.pi)) =
        fc (θ : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.circleConv_const, AddCircle.integral_circleDirichletKernel, one_smul]
    have hsub := congr_fun (AddCircle.circleConv_sub_right_of_continuous_left
      (AddCircle.continuous_circleDirichletKernel N) hfc_int
      (integrable_const (fc (θ : AddCircle (2 * Real.pi))))) (θ : AddCircle (2 * Real.pi))
    rw [Pi.sub_apply, hconst] at hsub
    have hfc_θ : fc (θ : AddCircle (2 * Real.pi)) = f (Complex.exp (Complex.I * θ)) :=
      circleToAddCircle_coe f hcont θ
    rw [← hfc_θ]
    simpa only [AddCircle.circleConv_apply, Pi.sub_apply] using hsub.symm
  have hhol_f : ∀ θ φ : ℝ, ‖f (Complex.exp (Complex.I * θ)) - f (Complex.exp (Complex.I * φ))‖ ≤
      circleHolderSeminorm α f * ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ α :=
    fun θ φ ↦ norm_sub_le_circleHolderSeminorm hf.2 (exp_I_mem_sphere θ) (exp_I_mem_sphere φ)
  have hsup : circleSupNorm (laurentFourierTrunc N f) ≤
      circleSupNorm f + C₁ * circleHolderSeminorm α f := by
    refine circleSupNorm_le fun ζ hζ ↦ ?_
    obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
    have htri : ‖laurentFourierTrunc N f (Complex.exp (Complex.I * θ))‖ ≤
        ‖f (Complex.exp (Complex.I * θ))‖ +
          ‖laurentFourierTrunc N f (Complex.exp (Complex.I * θ)) -
            f (Complex.exp (Complex.I * θ))‖ := by
      have h := norm_add_le (f (Complex.exp (Complex.I * θ)))
        (laurentFourierTrunc N f (Complex.exp (Complex.I * θ)) - f (Complex.exp (Complex.I * θ)))
      simpa only [add_sub_cancel] using h
    have hint_bd : ‖laurentFourierTrunc N f (Complex.exp (Complex.I * θ)) -
        f (Complex.exp (Complex.I * θ))‖ ≤ C₁ * circleHolderSeminorm α f := by
      rw [hdiff_rep θ]
      have hgc : Continuous (fun y : AddCircle (2 * Real.pi) ↦
          AddCircle.circleDirichletKernel N y •
            (fc ((θ : AddCircle (2 * Real.pi)) - y) - fc (θ : AddCircle (2 * Real.pi)))) :=
        (AddCircle.continuous_circleDirichletKernel N).smul
          ((fc.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const)
      refine (integral_chord_rpow_sub_one_le hα0 hα1 hgc
        (mul_nonneg zero_le_two (circleHolderSeminorm_nonneg α f)) fun t ht ht0 ↦ ?_).trans_eq
        (by dsimp only [C₁]; ring)
      have hne1 : Complex.exp (Complex.I * t) ≠ 1 := exp_I_ne_one_of_mem_Icc_ne_zero ht ht0
      have hch_pos : 0 < ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne1))
      rw [norm_smul, ← AddCircle.coe_sub, circleToAddCircle_coe, circleToAddCircle_coe]
      have hch_eq : ‖Complex.exp (Complex.I * ((θ - t : ℝ) : ℂ)) - Complex.exp (Complex.I * θ)‖ =
          ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ := by
        rw [norm_exp_I_sub_exp_I_eq]; congr 3; push_cast; ring
      have hd1 := norm_circleDirichletKernel_le_two_div N hne1
      have hd2 : ‖f (Complex.exp (Complex.I * ((θ - t : ℝ) : ℂ))) -
          f (Complex.exp (Complex.I * θ))‖ ≤
          circleHolderSeminorm α f * ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ ^ α := by
        simpa only [hch_eq] using hhol_f (θ - t) θ
      refine (mul_le_mul hd1 hd2 (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [Real.rpow_sub hch_pos, Real.rpow_one]; field_simp [hch_pos.ne']
    exact htri.trans (add_le_add (norm_le_circleSupNorm_of_continuous hcont (exp_I_mem_sphere θ))
      hint_bd)
  refine ⟨hsup, circleHolderSeminorm_le fun ζ hζ η hη ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hη
  rcases eq_or_ne (Complex.exp (Complex.I * θ)) (Complex.exp (Complex.I * φ)) with heq | hne
  · rw [heq, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (circleHolderSeminorm_nonneg α f))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hd_pos : 0 < ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ :=
    norm_sub_pos_iff.mpr hne
  have hd_le2 : ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ≤ 2 := by
    rw [Metric.mem_sphere, dist_zero_right] at hζ hη; exact (norm_sub_le _ _).trans (by linarith)
  have h1st : ‖f (Complex.exp (Complex.I * θ)) - f (Complex.exp (Complex.I * φ))‖ ≤
      (2 : ℝ) ^ (α - β) * circleHolderSeminorm α f *
        ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ β := by
    have hpow : ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ α ≤
        (2 : ℝ) ^ (α - β) * ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ β := by
      rw [show ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ α =
        ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ (α - β) *
          ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ β by
        rw [← Real.rpow_add hd_pos, sub_add_cancel]]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hd_le2 hαβ0.le)
        (Real.rpow_nonneg hd_pos.le β)
    exact ((hhol_f θ φ).trans (mul_le_mul_of_nonneg_left hpow
      (circleHolderSeminorm_nonneg α f))).trans_eq (by ring)
  set g_diff : AddCircle (2 * Real.pi) → ℂ := fun y ↦
    AddCircle.circleDirichletKernel N y •
      ((fc ((θ : AddCircle (2 * Real.pi)) - y) - fc (θ : AddCircle (2 * Real.pi))) -
        (fc ((φ : AddCircle (2 * Real.pi)) - y) - fc (φ : AddCircle (2 * Real.pi))))
  have hg_cont : Continuous g_diff :=
    (AddCircle.continuous_circleDirichletKernel N).smul
      (((fc.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).sub
        ((fc.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const))
  have hsplit : laurentFourierTrunc N f (Complex.exp (Complex.I * θ)) -
      laurentFourierTrunc N f (Complex.exp (Complex.I * φ)) =
      (f (Complex.exp (Complex.I * θ)) - f (Complex.exp (Complex.I * φ))) +
        ∫ y : AddCircle (2 * Real.pi), g_diff y ∂AddCircle.haarAddCircle := by
    have hint_t (ψ : ℝ) : Integrable (fun y : AddCircle (2 * Real.pi) ↦
        AddCircle.circleDirichletKernel N y •
          (fc ((ψ : AddCircle (2 * Real.pi)) - y) - fc (ψ : AddCircle (2 * Real.pi))))
        AddCircle.haarAddCircle := by
      have hcont_t : Continuous (fun y : AddCircle (2 * Real.pi) ↦
          AddCircle.circleDirichletKernel N y •
            (fc ((ψ : AddCircle (2 * Real.pi)) - y) - fc (ψ : AddCircle (2 * Real.pi)))) :=
        (AddCircle.continuous_circleDirichletKernel N).smul
          ((fc.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const)
      exact hcont_t.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsub_int : (∫ y : AddCircle (2 * Real.pi), g_diff y ∂AddCircle.haarAddCircle) =
        (laurentFourierTrunc N f (Complex.exp (Complex.I * θ)) -
          f (Complex.exp (Complex.I * θ))) -
          (laurentFourierTrunc N f (Complex.exp (Complex.I * φ)) -
            f (Complex.exp (Complex.I * φ))) := by
      rw [hdiff_rep θ, hdiff_rep φ, ← integral_sub (hint_t θ) (hint_t φ)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [g_diff]; rw [smul_sub])
    rw [hsub_int]; ring
  have h2nd : ‖∫ y : AddCircle (2 * Real.pi), g_diff y ∂AddCircle.haarAddCircle‖ ≤
      4 * (Real.pi / 2) ^ (1 - (α - β)) * (Real.pi ^ (α - β) / (Real.pi * (α - β))) *
        circleHolderSeminorm α f *
          ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ β := by
    set M_d : ℝ := 4 * circleHolderSeminorm α f *
      ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ β
    have hMd_nn : 0 ≤ M_d :=
      mul_nonneg (mul_nonneg (by norm_num) (circleHolderSeminorm_nonneg α f))
        (Real.rpow_nonneg hd_pos.le β)
    refine (integral_chord_rpow_sub_one_le hαβ0 hαβ1 hg_cont hMd_nn fun t ht ht0 ↦ ?_).trans_eq
      (by dsimp only [M_d]; ring)
    have hne1 : Complex.exp (Complex.I * t) ≠ 1 := exp_I_ne_one_of_mem_Icc_ne_zero ht ht0
    have hch_pos : 0 < ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne1))
    dsimp only [g_diff]
    rw [norm_smul, ← AddCircle.coe_sub, ← AddCircle.coe_sub, circleToAddCircle_coe,
      circleToAddCircle_coe, circleToAddCircle_coe, circleToAddCircle_coe]
    have hba1 : ‖(f (Complex.exp (Complex.I * ((θ - t : ℝ) : ℂ))) -
        f (Complex.exp (Complex.I * θ))) -
        (f (Complex.exp (Complex.I * ((φ - t : ℝ) : ℂ))) - f (Complex.exp (Complex.I * φ)))‖ ≤
        2 * circleHolderSeminorm α f * ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ ^ α := by
      have h1 := hhol_f (θ - t) θ; have h2 := hhol_f (φ - t) φ
      have hc1 : ‖Complex.exp (Complex.I * ((θ - t : ℝ) : ℂ)) - Complex.exp (Complex.I * θ)‖ =
          ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ := by
        rw [norm_exp_I_sub_exp_I_eq]; congr 3; push_cast; ring
      have hc2 : ‖Complex.exp (Complex.I * ((φ - t : ℝ) : ℂ)) - Complex.exp (Complex.I * φ)‖ =
          ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ := by
        rw [norm_exp_I_sub_exp_I_eq]; congr 3; push_cast; ring
      rw [hc1] at h1; rw [hc2] at h2
      exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    have hba2 : ‖(f (Complex.exp (Complex.I * ((θ - t : ℝ) : ℂ))) -
        f (Complex.exp (Complex.I * θ))) -
        (f (Complex.exp (Complex.I * ((φ - t : ℝ) : ℂ))) - f (Complex.exp (Complex.I * φ)))‖ ≤
        2 * circleHolderSeminorm α f *
          ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ α := by
      have hrew : (f (Complex.exp (Complex.I * ((θ - t : ℝ) : ℂ))) -
          f (Complex.exp (Complex.I * θ))) -
          (f (Complex.exp (Complex.I * ((φ - t : ℝ) : ℂ))) - f (Complex.exp (Complex.I * φ))) =
          (f (Complex.exp (Complex.I * ((θ - t : ℝ) : ℂ))) -
            f (Complex.exp (Complex.I * ((φ - t : ℝ) : ℂ)))) -
          (f (Complex.exp (Complex.I * θ)) - f (Complex.exp (Complex.I * φ))) := by ring
      rw [hrew]
      have h1 := hhol_f (θ - t) (φ - t); have h2 := hhol_f θ φ
      have hc1 : ‖Complex.exp (Complex.I * ((θ - t : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((φ - t : ℝ) : ℂ))‖ =
          ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ := by
        rw [norm_exp_I_sub_exp_I_eq, norm_exp_I_sub_exp_I_eq]; congr 3; push_cast; ring
      rw [hc1] at h1
      exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    have hmin : ‖(f (Complex.exp (Complex.I * ((θ - t : ℝ) : ℂ))) -
        f (Complex.exp (Complex.I * θ))) -
        (f (Complex.exp (Complex.I * ((φ - t : ℝ) : ℂ))) - f (Complex.exp (Complex.I * φ)))‖ ≤
        2 * circleHolderSeminorm α f *
          (‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ ^ (α - β) *
            ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ β) := by
      have hm := le_min hba1 hba2
      rw [← mul_min_of_nonneg _ _ (mul_nonneg zero_le_two (circleHolderSeminorm_nonneg α f))] at hm
      refine hm.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two
        (circleHolderSeminorm_nonneg α f)))
      have hinterp := min_le_rpow_mul_rpow
        (Real.rpow_nonneg hch_pos.le α) (Real.rpow_nonneg hd_pos.le α)
        (div_nonneg hβ0.le hα0.le) ((div_le_one hα0).mpr hβα.le)
      refine hinterp.trans_eq ?_
      rw [← Real.rpow_mul hch_pos.le, ← Real.rpow_mul hd_pos.le,
        mul_div_cancel₀ β hα0.ne',
        show α * (1 - β / α) = α - β by field_simp [hα0.ne']]
    refine (mul_le_mul (norm_circleDirichletKernel_le_two_div N hne1) hmin
      (norm_nonneg _) (by positivity)).trans_eq ?_
    have hrpow_div : ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ ^ (α - β - 1) =
        ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ ^ (α - β) /
          ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ := by
      rw [Real.rpow_sub hch_pos, Real.rpow_one]
    rw [hrpow_div]; dsimp only [M_d]; field_simp [hch_pos.ne']; ring
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add h1st h2nd)).trans_eq (by dsimp only [C₂]; ring)

/-- **Uniform $C^{\kappa,\alpha} \to C^{\kappa,\beta}$ boundedness** of symmetric Laurent Fourier
truncations: for `κ : ℕ` and `0 < β < α < 1`, there exists `C > 0` such that for all `f` with
`IsCircleCkHolder κ α f` and all `N : ℕ`,
`circleCkHolderNorm κ β (laurentFourierTrunc N f) ≤ C * circleCkHolderNorm κ α f`. -/
theorem exists_circleCkHolderNorm_laurentFourierTrunc_le (κ : ℕ) {α β : ℝ}
    (hβ0 : 0 < β) (hβα : β < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ), IsCircleCkHolder κ α f → ∀ N : ℕ,
      circleCkHolderNorm κ β (laurentFourierTrunc N f) ≤ C * circleCkHolderNorm κ α f := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h0⟩ := laurentFourierTrunc_holder_zero hβ0 hβα hα1
  set K : ℝ := max 1 ((Real.pi / 2) * (2 : ℝ) ^ (1 - α))
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨((κ : ℝ) + 1) * (1 + C₁ * K) + C₂, by positivity, fun f hf N ↦ ?_⟩
  have hiter_comm (s : ℕ) (hs : s ≤ κ) : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      (circleAngularDeriv^[s] (laurentFourierTrunc N f)) ζ =
        laurentFourierTrunc N (circleAngularDeriv^[s] f) ζ := fun ζ hζ ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    exact circleAngularDeriv_iterate_laurentFourierTrunc N hf.1 hs (by rintro rfl; simp at hζ)
  have hiter_hol (s : ℕ) (hs : s ≤ κ) : IsCircleCkHolder 0 α (circleAngularDeriv^[s] f) := by
    refine ⟨contDiff_zero.mpr (IsCircleCkHolder.continuous_iterate hf hs),
      K * circleCkHolderNorm κ α f,
      mul_nonneg hK_pos.le (circleCkHolderNorm_nonneg κ α f), fun ζ hζ η hη ↦ ?_⟩
    simpa only [Function.iterate_zero, id_eq] using
      IsCircleCkHolder.norm_sub_iterate_le hα1.le hf hs hζ hη
  have hsup_s (s : ℕ) (hs : s ≤ κ) :
      circleSupNorm (circleAngularDeriv^[s] (laurentFourierTrunc N f)) ≤
        (1 + C₁ * K) * circleCkHolderNorm κ α f := by
    rw [circleSupNorm_congr (hiter_comm s hs)]
    have hb := (h0 (circleAngularDeriv^[s] f) (hiter_hol s hs) N).1
    have hsemi : circleHolderSeminorm α (circleAngularDeriv^[s] f) ≤
        K * circleCkHolderNorm κ α f :=
      circleHolderSeminorm_le fun ζ hζ η hη ↦
        IsCircleCkHolder.norm_sub_iterate_le hα1.le hf hs hζ hη
    exact (hb.trans (add_le_add (circleSupNorm_iterate_le_circleCkHolderNorm hs α f)
      (mul_le_mul_of_nonneg_left hsemi hC₁.le))).trans_eq (by ring)
  have hhol_top : circleHolderSeminorm β (circleAngularDeriv^[κ] (laurentFourierTrunc N f)) ≤
      C₂ * circleCkHolderNorm κ α f := by
    rw [circleHolderSeminorm_congr (hiter_comm κ le_rfl)]
    exact (h0 (circleAngularDeriv^[κ] f) (hiter_hol κ le_rfl) N).2.trans
      (mul_le_mul_of_nonneg_left (circleHolderSeminorm_iterate_le_circleCkHolderNorm κ α f) hC₂.le)
  rw [circleCkHolderNorm_def]
  have hsum : ∑ s ∈ Finset.range (κ + 1),
      circleSupNorm (circleAngularDeriv^[s] (laurentFourierTrunc N f)) ≤
      ((κ : ℝ) + 1) * ((1 + C₁ * K) * circleCkHolderNorm κ α f) :=
    (Finset.sum_le_sum fun s hs ↦ hsup_s s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl)
  exact (add_le_add hsum hhol_top).trans_eq (by ring)

/-! ### 3. Classical and Hölder Bernstein Inequalities for Laurent Polynomials -/

/-- **Classical Bernstein inequality** for Laurent polynomials of degree `≤ M`:
`circleSupNorm (circleAngularDeriv f) ≤ M * circleSupNorm f`. -/
theorem circleSupNorm_angularDeriv_le_of_isLaurentPolyOfDegLe {M : ℕ} {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) :
    circleSupNorm (circleAngularDeriv f) ≤ (M : ℝ) * circleSupNorm f := by
  have hcont := IsLaurentPolyOfDegLe.continuous_exp_I hf
  set P : AddCircle.trigPolySubspace (2 * Real.pi) M :=
    ⟨circleToAddCircle f hcont,
      IsLaurentPolyOfDegLe.circleToAddCircle_mem_trigPolySubspace hf hcont⟩
  have hbern := AddCircle.norm_trigPolyDeriv_le (T := 2 * Real.pi) M P
  have hcoeff : 2 * Real.pi * (M : ℝ) / (2 * Real.pi) = (M : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hcoeff, norm_circleToAddCircle] at hbern
  refine circleSupNorm_le fun ζ hζ ↦ ?_
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
  have hderiv_eq : circleAngularDeriv f (Complex.exp (Complex.I * θ)) =
      (AddCircle.trigPolyDeriv (T := 2 * Real.pi) M P : C(AddCircle (2 * Real.pi), ℂ))
        (θ : AddCircle (2 * Real.pi)) := by
    rw [circleAngularDeriv_exp_I, ← AddCircle.deriv_coe_trigPoly P θ]
    congr 1; ext t; exact (circleToAddCircle_coe f hcont t).symm
  rw [hderiv_eq]
  exact ((AddCircle.trigPolyDeriv (T := 2 * Real.pi) M P :
    C(AddCircle (2 * Real.pi), ℂ)).norm_coe_le_norm _).trans hbern

/-- **Hölder Bernstein inequality** for Laurent polynomials of degree `≤ M`: for `γ ∈ (0, 1)`,
there exists `C > 0` such that for all `M : ℕ` and every `f` with `IsLaurentPolyOfDegLe M f`,
`circleSupNorm (circleAngularDeriv f) ≤ C * M ^ (1 - γ) * circleHolderSeminorm γ f`. -/
theorem exists_circleSupNorm_angularDeriv_le_holderSeminorm {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (f : ℂ → ℂ), IsLaurentPolyOfDegLe M f →
      circleSupNorm (circleAngularDeriv f) ≤
        C * (M : ℝ) ^ (1 - γ) * circleHolderSeminorm γ f := by
  have hs_summ : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(2 - γ)) := by
    have h := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 - γ)).comp_injective
      Nat.succ_injective
    refine h.congr fun m ↦ ?_
    simp only [Function.comp_apply, Nat.cast_succ,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  set S : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 - γ))
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < ((0 : ℕ) + 1 : ℝ) ^ (-(2 - γ)))
      (hs_summ.le_tsum 0 fun k _ ↦ Real.rpow_nonneg (by positivity) _)
  refine ⟨2 * S, by positivity, fun M f hf ↦ ?_⟩
  rcases eq_or_ne M 0 with rfl | hM0
  · obtain ⟨a, ha⟩ := hf
    have hzero : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, circleAngularDeriv f ζ = 0 := fun ζ hζ ↦ by
      obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
      rw [circleAngularDeriv_exp_I,
        show (fun t : ℝ ↦ f (Complex.exp (Complex.I * t))) = fun _ ↦ a 0 by
          ext t; rw [ha _ (Complex.exp_ne_zero _)]; simp,
        deriv_const]
    have h0 : circleSupNorm (circleAngularDeriv f) = 0 :=
      le_antisymm (circleSupNorm_le fun ζ hζ ↦ by rw [hzero ζ hζ, norm_zero])
        (circleSupNorm_nonneg _)
    rw [h0]; exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (circleHolderSeminorm_nonneg γ f)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hcont := IsLaurentPolyOfDegLe.continuous_exp_I hf
  have hmem := IsLaurentPolyOfDegLe.circleToAddCircle_mem_trigPolySubspace hf hcont
  have hsum_w0 : ∑ m ∈ Finset.range (2 * M), (AddCircle.rieszWeight M m : ℂ) = 0 := by
    have h1 := AddCircle.deriv_coe_eq_sum_rieszWeight (T := 2 * Real.pi) hM1
      (AddCircle.one_mem_trigPolySubspace (2 * Real.pi) M) 0
    simp only [ContinuousMap.one_apply, mul_one, deriv_const] at h1
    have hfac : (2 * (Real.pi : ℂ) / (2 * Real.pi : ℝ)) = 1 := by
      push_cast
      exact div_self (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [hfac, one_mul] at h1; exact h1.symm
  have hf_hol : ∃ K : ℝ, 0 ≤ K ∧ ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ∀ η ∈ Metric.sphere (0 : ℂ) 1,
      ‖f ζ - f η‖ ≤ K * ‖ζ - η‖ ^ γ := by
    obtain ⟨a, ha⟩ := hf
    have hcd : ContDiff ℝ 1 (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) := by
      rw [show (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) =
          fun θ : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
            a k * Complex.exp ((k : ℂ) * (Complex.I * θ)) by
        ext θ; rw [ha _ (Complex.exp_ne_zero _)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.exp_int_mul]]
      exact ContDiff.sum fun k _ ↦ contDiff_const.mul
        ((contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff)).cexp)
    exact ⟨_, mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg zero_le_two _))
      (circleSupNorm_nonneg _),
      fun ζ hζ η hη ↦ norm_sub_le_rpow_of_contDiff_one hγ1.le hcd hζ hη⟩
  have hangle_sym (m : ℕ) (hm : m < 2 * M) :
      Real.sin ((2 * ((2 * M - 1 - m : ℕ) : ℝ) + 1) * Real.pi / (4 * M)) =
        Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * M)) := by
    have hcast : ((2 * M - 1 - m : ℕ) : ℝ) = 2 * (M : ℝ) - 1 - (m : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, ← Real.sin_pi_sub]; congr 1; field_simp [hM_pos.ne']; ring
  refine circleSupNorm_le fun ζ hζ ↦ ?_
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
  have hriesz : circleAngularDeriv f (Complex.exp (Complex.I * θ)) =
      ∑ m ∈ Finset.range (2 * M), (AddCircle.rieszWeight M m : ℂ) *
        (f (Complex.exp (Complex.I * ((θ + AddCircle.rieszNode (2 * Real.pi) M m : ℝ) : ℂ))) -
          f (Complex.exp (Complex.I * θ))) := by
    have hr := AddCircle.deriv_coe_eq_sum_rieszWeight (T := 2 * Real.pi) hM1 hmem θ
    have hfac : (2 * (Real.pi : ℂ) / (2 * Real.pi : ℝ)) = 1 := by
      push_cast
      exact div_self (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [hfac, one_mul] at hr
    have hlhs : deriv (fun t : ℝ ↦ circleToAddCircle f hcont (t : AddCircle (2 * Real.pi))) θ =
        circleAngularDeriv f (Complex.exp (Complex.I * θ)) := by
      rw [circleAngularDeriv_exp_I]; congr 1; ext t; exact circleToAddCircle_coe f hcont t
    rw [← hlhs, hr]
    simp_rw [circleToAddCircle_coe, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hsum_w0, zero_mul, sub_zero]
  have hterm (m : ℕ) (hm : m < 2 * M) :
      ‖(AddCircle.rieszWeight M m : ℂ) *
        (f (Complex.exp (Complex.I * ((θ + AddCircle.rieszNode (2 * Real.pi) M m : ℝ) : ℂ))) -
          f (Complex.exp (Complex.I * θ)))‖ ≤
      circleHolderSeminorm γ f * ((2 : ℝ) ^ γ / (4 * M)) *
        (Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * M))) ^ (γ - 2) := by
    set α_m : ℝ := (2 * (m : ℝ) + 1) * Real.pi / (4 * M)
    have hαm_pos : 0 < α_m := by positivity
    have hαm_lt : α_m < Real.pi := by
      have : 2 * (m : ℝ) + 1 < 4 * (M : ℝ) := by exact_mod_cast (show 2 * m + 1 < 4 * M by omega)
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
    have hsin_pos : 0 < Real.sin α_m := Real.sin_pos_of_pos_of_lt_pi hαm_pos hαm_lt
    have hw_abs : ‖(AddCircle.rieszWeight M m : ℂ)‖ = 1 / (4 * (M : ℝ) * Real.sin α_m ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, AddCircle.rieszWeight_def, abs_div,
        abs_neg_one_pow, abs_of_pos (by positivity)]
    have hnode : AddCircle.rieszNode (2 * Real.pi) M m = 2 * α_m := by
      rw [AddCircle.rieszNode_def]; dsimp only [α_m]; field_simp [hM_pos.ne']
    have hch : ‖Complex.exp (Complex.I * ((θ + AddCircle.rieszNode (2 * Real.pi) M m : ℝ) : ℂ)) -
        Complex.exp (Complex.I * θ)‖ = 2 * Real.sin α_m := by
      rw [norm_exp_I_sub_exp_I_eq, show θ - (θ + AddCircle.rieszNode (2 * Real.pi) M m) =
          -(2 * α_m) by linarith [hnode],
        show ‖(1 : ℂ) - Complex.exp (Complex.I * ((-(2 * α_m) : ℝ) : ℂ))‖ =
          ‖(1 : ℂ) - Complex.exp (((2 * α_m : ℝ) : ℂ) * Complex.I)‖ by
            rw [← Complex.norm_conj]; congr 1
            rw [map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I,
              Complex.conj_ofReal, Complex.ofReal_neg]; congr 2; ring,
        FourierSeries.norm_one_sub_exp_I_eq (by constructor <;> linarith),
        mul_div_cancel_left₀ _ two_ne_zero]
    have hdiff := norm_sub_le_circleHolderSeminorm hf_hol
      (exp_I_mem_sphere (θ + AddCircle.rieszNode (2 * Real.pi) M m)) (exp_I_mem_sphere θ)
    rw [hch, Real.mul_rpow zero_le_two hsin_pos.le] at hdiff
    rw [norm_mul, hw_abs]
    refine (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq ?_
    rw [Real.rpow_sub hsin_pos, Real.rpow_two]; field_simp [hM_pos.ne', hsin_pos.ne']
  have hsum_bd : ‖circleAngularDeriv f (Complex.exp (Complex.I * θ))‖ ≤
      circleHolderSeminorm γ f * ((2 : ℝ) ^ γ / (4 * M)) *
        ∑ m ∈ Finset.range (2 * M),
          (Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * M))) ^ (γ - 2) := by
    rw [hriesz, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ hterm m (Finset.mem_range.mp hm))
  have hsym_sum : ∑ m ∈ Finset.range (2 * M),
      (Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * M))) ^ (γ - 2) =
      2 * ∑ m ∈ Finset.range M, (Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * M))) ^ (γ - 2) := by
    have hright : ∑ k ∈ Finset.range M,
        (Real.sin ((2 * ((M + k : ℕ) : ℝ) + 1) * Real.pi / (4 * M))) ^ (γ - 2) =
        ∑ m ∈ Finset.range M, (Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * M))) ^ (γ - 2) := by
      rw [← Finset.sum_range_reflect
        (fun m ↦ (Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * M))) ^ (γ - 2)) M]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < M := Finset.mem_range.mp hk
      have heq := hangle_sym (M - 1 - k) (by omega)
      have hidx : 2 * M - 1 - (M - 1 - k) = M + k := by omega
      rw [hidx] at heq
      exact congrArg (· ^ (γ - 2)) heq
    rw [two_mul, Finset.sum_range_add, hright, two_mul]
  have hhalf_sum : ∑ m ∈ Finset.range M,
      (Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * M))) ^ (γ - 2) ≤
      (2 * (M : ℝ)) ^ (2 - γ) * S := by
    have hle_sum : ∑ m ∈ Finset.range M,
        (Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * M))) ^ (γ - 2) ≤
        ∑ m ∈ Finset.range M, (2 * (M : ℝ)) ^ (2 - γ) * ((m : ℝ) + 1) ^ (-(2 - γ)) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      set α_m : ℝ := (2 * (m : ℝ) + 1) * Real.pi / (4 * M)
      have hαm_le : α_m ≤ Real.pi / 2 := by
        have : 2 * (m : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (show 2 * m + 1 ≤ 2 * M by omega)
        exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
      have hjordan : (2 * (m : ℝ) + 1) / (2 * M) ≤ Real.sin α_m := by
        have hj := Real.mul_le_sin (by positivity : 0 ≤ α_m) hαm_le
        refine hj.trans_eq' ?_; dsimp only [α_m]; field_simp [Real.pi_ne_zero, hM_pos.ne']; ring
      have hstep1 : (Real.sin α_m) ^ (γ - 2) ≤ ((2 * (m : ℝ) + 1) / (2 * M)) ^ (γ - 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hjordan (by linarith)
      have hstep2 : ((2 * (m : ℝ) + 1) / (2 * M)) ^ (γ - 2) ≤
          (((m : ℝ) + 1) / (2 * M)) ^ (γ - 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))
          (by linarith)
      refine (hstep1.trans hstep2).trans_eq ?_
      rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), neg_sub, show γ - 2 = -(2 - γ) by ring, mul_comm]
    refine hle_sum.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hs_summ.sum_le_tsum (Finset.range M) fun k _ ↦ Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _)
  rw [hsym_sum] at hsum_bd
  refine (hsum_bd.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hhalf_sum zero_le_two)
    (mul_nonneg (circleHolderSeminorm_nonneg γ f) (by positivity)))).trans_eq ?_
  rw [Real.mul_rpow zero_le_two hM_pos.le]
  have h2pow : (2 : ℝ) ^ γ * (2 : ℝ) ^ (2 - γ) = 4 := by
    rw [← Real.rpow_add two_pos, show γ + (2 - γ) = 2 by ring, Real.rpow_two]; norm_num
  have hMpow : (M : ℝ) ^ (2 - γ) / (M : ℝ) = (M : ℝ) ^ (1 - γ) := by
    have hsub := Real.rpow_sub hM_pos (2 - γ) 1
    rw [Real.rpow_one, show (2 - γ) - 1 = 1 - γ by ring] at hsub
    exact hsub.symm
  calc circleHolderSeminorm γ f * ((2 : ℝ) ^ γ / (4 * (M : ℝ))) *
        (2 * ((2 : ℝ) ^ (2 - γ) * (M : ℝ) ^ (2 - γ) * S))
      = circleHolderSeminorm γ f * (((2 : ℝ) ^ γ * (2 : ℝ) ^ (2 - γ)) / 2) *
          ((M : ℝ) ^ (2 - γ) / (M : ℝ)) * S := by ring
    _ = 2 * S * (M : ℝ) ^ (1 - γ) * circleHolderSeminorm γ f := by
        rw [h2pow, hMpow]; ring

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

/-- Non-vacuity witness: every Laurent monomial `z ↦ z ^ k` (`k : ℤ`) lies in `C^{κ,α}(𝕋)` for
all `κ : ℕ` and `α ≤ 1`. -/
theorem isCircleCkHolder_zpow (κ : ℕ) {α : ℝ} (hα1 : α ≤ 1) (k : ℤ) :
    IsCircleCkHolder κ α (fun z : ℂ ↦ z ^ k) := by
  have hexp : (fun θ : ℝ ↦ (Complex.exp (Complex.I * θ)) ^ k) =
      fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (Complex.I * θ)) := by
    ext θ; rw [← Complex.exp_int_mul]
  have hsmooth : ContDiff ℝ (↑(κ + 1)) (fun θ : ℝ ↦ (fun z : ℂ ↦ z ^ k)
      (Complex.exp (Complex.I * θ))) := by
    change ContDiff ℝ (↑(κ + 1)) (fun θ : ℝ ↦ (Complex.exp (Complex.I * θ)) ^ k)
    rw [hexp]
    exact (contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff)).cexp
  refine ⟨hsmooth.of_le (by exact_mod_cast Nat.le_succ κ), ?_⟩
  have h1 := contDiff_one_circleAngularDeriv_iterate (f := fun z : ℂ ↦ z ^ k) hsmooth
    (Nat.lt_succ_self κ)
  exact ⟨_, mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg zero_le_two _))
    (circleSupNorm_nonneg _), fun ζ hζ η hη ↦ norm_sub_le_rpow_of_contDiff_one hα1 h1 hζ hη⟩

/-- Non-tautology witness: the point indicator `z ↦ if z = 1 then 1 else 0` does not lie in
`C^{κ,α}(𝕋)` for any `κ : ℕ` and `α > 0`. -/
theorem not_isCircleCkHolder_indicator_one (κ : ℕ) {α : ℝ} (hα : 0 < α) :
    ¬ IsCircleCkHolder κ α (fun z : ℂ ↦ if z = 1 then 1 else 0) := by
  intro hf
  have hcont : Continuous (fun θ : ℝ ↦ if Complex.exp (Complex.I * θ) = 1 then (1 : ℂ) else 0) := by
    rcases eq_or_ne κ 0 with rfl | hκ
    · obtain ⟨C, hC0, hC⟩ := hf.2
      rw [continuous_iff_continuousAt]
      intro θ
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hpos : 0 < (ε / (C + 1)) ^ (1 / α) := Real.rpow_pos_of_pos (by positivity) _
      refine ⟨(ε / (C + 1)) ^ (1 / α), hpos, fun φ hφ ↦ ?_⟩
      rw [dist_eq_norm]
      have hb := hC _ (exp_I_mem_sphere φ) _ (exp_I_mem_sphere θ)
      simp only [Function.iterate_zero, id_eq] at hb
      have hdist : ‖Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * θ)‖ ≤ |φ - θ| :=
        norm_exp_I_sub_le φ θ
      have hlt : ‖Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * θ)‖ <
          (ε / (C + 1)) ^ (1 / α) := lt_of_le_of_lt hdist (by simpa [Real.dist_eq] using hφ)
      have hrp : ‖Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * θ)‖ ^ α < ε / (C + 1) := by
        calc ‖Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * θ)‖ ^ α
            < ((ε / (C + 1)) ^ (1 / α)) ^ α := Real.rpow_lt_rpow (norm_nonneg _) hlt hα
          _ = ε / (C + 1) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
      have hC1 : C * (ε / (C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      exact lt_of_le_of_lt hb (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left hrp.le hC0) hC1)
    · exact hf.1.continuous
  have htend : Tendsto (fun n : ℕ ↦ (if Complex.exp (Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) = 1
      then (1 : ℂ) else 0)) atTop (𝓝 (1 : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp := (hcont.tendsto 0).comp h0
    simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ↓reduceIte]
      using hcomp
  have hev : ∀ n : ℕ, (if Complex.exp (Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) = 1
      then (1 : ℂ) else 0) = 0 := fun n ↦ by
    have ht_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have ht_le : 1 / ((n : ℝ) + 1) ≤ Real.pi := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [Real.two_le_pi]
    have hne : Complex.exp (Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) ≠ 1 := fun heq ↦ by
      have hb := (chord_lower_on_Icc ht_pos ht_le).1
      rw [heq, sub_self, norm_zero] at hb
      linarith [show (0 : ℝ) < 2 / Real.pi * (1 / ((n : ℝ) + 1)) by positivity]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  have h01 : (0 : ℂ) = 1 := tendsto_nhds_unique (by simpa only [hev] using tendsto_const_nhds) htend
  exact zero_ne_one h01

end Fourier
