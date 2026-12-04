/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
public import PaperLib.Analysis.Fourier.Summability.Kernels
public import PaperLib.NumericalAnalysis.SphericalDesign.ValleePoussin

import PaperLib.Analysis.Fourier.Modulus
import PaperLib.Analysis.Fourier.Summability.Convergence

/-!
# Classical Dirichlet and Fejér Approximation Kernels on `ℝ` and `AddCircle`

This module develops the real-variable `2π`-periodic Dirichlet and Fejér kernels together with
their exact bridges to the period-`T` additive-circle kernels `AddCircle.circleDirichletKernel`
and `AddCircle.circleFejerKernel`, the trigonometric Fejér kernel
`PaperLib.Quadrature.trigFejerKernel`, and the circle Lebesgue constants
`Circle.lebesgueConst`. It proves Fejér's uniform approximation theorem in real Banach spaces,
trigonometric polynomial density for continuous `2π`-periodic functions, continuous Fourier
uniqueness on `ℝ`, and `L^p` (`1 ≤ p < ∞`) convergence of Fejér–Cesàro means.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FourierKernels.dirichletKernel`: the `N`-th `2π`-periodic real Dirichlet kernel
  `D_N(θ) = Re (∑_{k = -N}^N exp(i k θ))`.
* `PaperLib.FourierKernels.dirichletL1Norm`: the `L¹` norm (Lebesgue constant) of `D_N`.
* `PaperLib.FourierKernels.fejerKernel`: the `N`-th `2π`-periodic real Fejér kernel `K_N(θ)`.
* `PaperLib.FourierKernels.fejerCesaroSum`: real-variable Fejér–Cesàro convolution sum `σ_N f`.

## Main results

* `PaperLib.FourierKernels.ofReal_dirichletKernel`,
  `PaperLib.FourierKernels.ofReal_dirichletKernel_eq_circleDirichletKernel`,
  `PaperLib.FourierKernels.ofReal_dirichletKernel_addCircle_bridge`,
  `PaperLib.FourierKernels.dirichletKernel_eq_one_add_two_sum_cos`,
  `PaperLib.FourierKernels.sin_half_mul_dirichletKernel`,
  `PaperLib.FourierKernels.dirichletKernel_eq_sin_div_sin`,
  `PaperLib.FourierKernels.intervalIntegral_dirichletKernel`: cosine, closed-form sine-ratio,
  normalization, and additive-circle bridge identities for `dirichletKernel`.
* `PaperLib.FourierKernels.dirichletL1Norm_eq_lebesgueConst`,
  `PaperLib.FourierKernels.dirichletL1Norm_le_three_add_four_div_pi_sq_mul_log`,
  `PaperLib.FourierKernels.four_div_pi_sq_mul_log_lt_dirichletL1Norm`,
  `PaperLib.FourierKernels.exists_dirichletL1Norm_log_bounds`,
  `PaperLib.FourierKernels.tendsto_dirichletL1Norm_div_log`: identification with
  `Circle.lebesgueConst`, explicit logarithmic bounds, and `L_N / log(N + 1) → 4 / π²`.
* `PaperLib.FourierKernels.ofReal_fejerKernel_eq_circleFejerKernel`,
  `PaperLib.FourierKernels.ofReal_fejerKernel_addCircle_bridge`,
  `PaperLib.FourierKernels.fejerKernel_eq_trigFejerKernel`,
  `PaperLib.FourierKernels.fejerKernel_nonneg`,
  `PaperLib.FourierKernels.fejerKernel_eq_sin_div_sin_sq`,
  `PaperLib.FourierKernels.fejerKernel_eq_sum_cos`,
  `PaperLib.FourierKernels.intervalIntegral_fejerKernel`,
  `PaperLib.FourierKernels.fejerKernel_le_of_delta`,
  `PaperLib.FourierKernels.tendsto_sSup_fejerKernel_offPeak`: positivity, closed-form squared-sine
  identity, off-peak decay, and approximate-identity tail convergence for `fejerKernel`.
* `PaperLib.FourierKernels.fejerCesaroSum_const`,
  `PaperLib.FourierKernels.fejerCesaroSum_periodic`,
  `PaperLib.FourierKernels.continuous_fejerCesaroSum`,
  `PaperLib.FourierKernels.fejerCesaroSum_eq_circleCesaroMean`,
  `PaperLib.FourierKernels.fejer_uniform_convergence`,
  `PaperLib.FourierKernels.exists_trigPoly_uniform_approx`,
  `PaperLib.FourierKernels.fourier_uniqueness_continuous`,
  `PaperLib.FourierKernels.circleCesaroMean_tendsto_eLpNorm`,
  `PaperLib.FourierKernels.fejerCesaroSum_tendsto_eLpNorm`: Fejér's uniform and `L^p` convergence
  theorems, trigonometric polynomial density, and continuous Fourier uniqueness.
* `PaperLib.FourierKernels.dirichletKernel_one_apply`,
  `PaperLib.FourierKernels.dirichletKernel_one_pi`,
  `PaperLib.FourierKernels.fejerKernel_one_apply`,
  `PaperLib.FourierKernels.fejerKernel_one_pi`: explicit `N = 1` evaluations illustrating the sign
  change of `D_1` versus the nonnegativity of `K_1`.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapter 4 and
  Chapter 5, ISBN 0-07-100276-6.
* [R. Beals, *Analysis: An Introduction*][beals2004] (2004), Cambridge University Press, Chapter 13,
  ISBN 0521600472.
* [T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces, Vol.
  I*][Hytonen_VanNeerven_Veraar_Wies_2016] (2016), Springer Cham, Chapter 1 and Chapter 2,
  doi:10.1007/978-3-319-48520-1, ISBN 978-3-319-48520-1.

## Tags

Dirichlet kernel, Fejér kernel, Lebesgue constant, Cesàro mean, Fourier uniqueness,
trigonometric approximation
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace PaperLib.FourierKernels

/-! ### Private Helpers -/

private lemma fourier_coe_eq_exp {T : ℝ} (k : ℤ) (t : ℝ) :
    fourier (T := T) k (t : AddCircle T) =
      Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi * t / T : ℝ) : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma fourier_two_pi_coe_eq_exp (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_eq_exp]
  congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [mul_div_cancel_left₀ θ hpi]

private lemma integral_haarAddCircle_two_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : AddCircle (2 * Real.pi) → E) :
    ∫ x : AddCircle (2 * Real.pi), g x ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) =
      (2 * Real.pi)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, g (θ : AddCircle (2 * Real.pi)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) g]
  have h : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h]

private lemma liftIoc_coe_of_periodic {T : ℝ} [Fact (0 < T)] {E : Type*} {f : ℝ → E}
    (hf : Function.Periodic f T) (a θ : ℝ) :
    AddCircle.liftIoc T a f (θ : AddCircle T) = f θ := by
  let u := AddCircle.equivIoc T a (θ : AddCircle T)
  have hu_mem : (u : ℝ) ∈ Set.Ioc a (a + T) := u.2
  have hu_coe : ((u : ℝ) : AddCircle T) = (θ : AddCircle T) := by
    simp [u]
  rw [← hu_coe, AddCircle.liftIoc_coe_apply hu_mem]
  rw [QuotientAddGroup.eq] at hu_coe
  rcases AddSubgroup.mem_zmultiples_iff.mp hu_coe with ⟨k, hk⟩
  have hθ : θ = (u : ℝ) + k * T := by
    have : -(u : ℝ) + θ = (k : ℝ) * T := by simpa [zsmul_eq_mul] using hk.symm
    linarith
  rw [hθ, hf.int_mul k]

private lemma continuous_liftIoc_of_periodic {T : ℝ} [Fact (0 < T)] {E : Type*}
    [TopologicalSpace E] {f : ℝ → E} (hf_cont : Continuous f) (hf_per : Function.Periodic f T)
    (a : ℝ) : Continuous (AddCircle.liftIoc T a f) :=
  AddCircle.liftIoc_continuous (by simpa using (hf_per a).symm) hf_cont.continuousOn

private lemma integrable_liftIoc_of_continuous_periodic {T : ℝ} [Fact (0 < T)] {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} (hf_cont : Continuous f) (hf_per : Function.Periodic f T)
    (a : ℝ) : Integrable (AddCircle.liftIoc T a f) AddCircle.haarAddCircle :=
  (continuous_liftIoc_of_periodic hf_cont hf_per a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma intervalIntegral_periodic_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Function.Periodic g (2 * Real.pi)) (θ : ℝ) :
    ∫ t in (-Real.pi)..Real.pi, g (θ - t) = ∫ u in (-Real.pi)..Real.pi, g u := by
  rw [intervalIntegral.integral_comp_sub_left g θ]
  have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hsub : θ - -Real.pi = θ - Real.pi + 2 * Real.pi := by ring
  rw [hsub, hg.intervalIntegral_add_eq (θ - Real.pi) (-Real.pi), h2]

/-! ### 1. Dirichlet Kernel -/

/-- The `N`-th `2π`-periodic real Dirichlet kernel
`D_N(θ) = Re (∑_{k = -N}^N exp(i k θ))`. -/
noncomputable def dirichletKernel (N : ℕ) (θ : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))).re

/-- Function-level definitional formula for `PaperLib.FourierKernels.dirichletKernel`. -/
theorem dirichletKernel_def (N : ℕ) :
    dirichletKernel N = fun θ : ℝ ↦
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))).re := by
  rfl

/-- Bridge from `PaperLib.FourierKernels.dirichletKernel` to the period-`T` additive-circle kernel
`AddCircle.circleDirichletKernel` for any `T > 0`. -/
theorem ofReal_dirichletKernel_addCircle_bridge {T : ℝ} (hT : 0 < T) (N : ℕ) (t : ℝ) :
    (dirichletKernel N (2 * Real.pi * t / T) : ℂ) =
      AddCircle.circleDirichletKernel (T := T) N (t : AddCircle T) := by
  have hsum : ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi * t / T : ℝ) : ℂ)) =
      AddCircle.circleDirichletKernel (T := T) N (t : AddCircle T) := by
    rw [AddCircle.circleDirichletKernel_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourier_coe_apply]
    congr 1
    push_cast
    have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    field_simp [hTC]
  rw [dirichletKernel, hsum, AddCircle.ofReal_re_circleDirichletKernel]

/-- Bridge from `PaperLib.FourierKernels.dirichletKernel` to `AddCircle.circleDirichletKernel` of
period `2π`. -/
theorem ofReal_dirichletKernel_eq_circleDirichletKernel (N : ℕ) (θ : ℝ) :
    (dirichletKernel N θ : ℂ) =
      AddCircle.circleDirichletKernel (T := 2 * Real.pi) N (θ : AddCircle (2 * Real.pi)) := by
  have h := ofReal_dirichletKernel_addCircle_bridge Real.two_pi_pos N θ
  rwa [mul_div_cancel_left₀ θ Real.two_pi_pos.ne'] at h

/-- The exponential sum defining the Dirichlet kernel is purely real and equals
`(dirichletKernel N θ : ℂ)`. -/
theorem ofReal_dirichletKernel (N : ℕ) (θ : ℝ) :
    (dirichletKernel N θ : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [ofReal_dirichletKernel_eq_circleDirichletKernel, AddCircle.circleDirichletKernel_def]
  refine Finset.sum_congr rfl fun k _ ↦ fourier_two_pi_coe_eq_exp k θ

/-- The `0`-th Dirichlet kernel is identically `1`. -/
@[simp, grind =]
theorem dirichletKernel_zero_left (θ : ℝ) : dirichletKernel 0 θ = 1 := by
  have h : (dirichletKernel 0 θ : ℂ) = (1 : ℂ) := by
    rw [ofReal_dirichletKernel_eq_circleDirichletKernel, AddCircle.circleDirichletKernel_zero_left]
  exact_mod_cast h

/-- At `θ = 0`, the `N`-th Dirichlet kernel evaluates to `2 N + 1`. -/
@[simp, grind =]
theorem dirichletKernel_zero_right (N : ℕ) : dirichletKernel N 0 = 2 * (N : ℝ) + 1 := by
  have h : (dirichletKernel N 0 : ℂ) = ((2 * (N : ℝ) + 1 : ℝ) : ℂ) := by
    rw [ofReal_dirichletKernel_eq_circleDirichletKernel]
    simp [AddCircle.circleDirichletKernel_zero_right]
  exact_mod_cast h

/-- The Dirichlet kernel is an even function of `θ`. -/
@[simp, grind =]
theorem dirichletKernel_neg (N : ℕ) (θ : ℝ) : dirichletKernel N (-θ) = dirichletKernel N θ := by
  have h : (dirichletKernel N (-θ) : ℂ) = (dirichletKernel N θ : ℂ) := by
    rw [ofReal_dirichletKernel_eq_circleDirichletKernel,
      ofReal_dirichletKernel_eq_circleDirichletKernel, QuotientAddGroup.mk_neg,
      AddCircle.circleDirichletKernel_neg]
  exact_mod_cast h

/-- The Dirichlet kernel is `2π`-periodic. -/
theorem dirichletKernel_periodic (N : ℕ) :
    Function.Periodic (dirichletKernel N) (2 * Real.pi) := by
  intro θ
  have h : (dirichletKernel N (θ + 2 * Real.pi) : ℂ) = (dirichletKernel N θ : ℂ) := by
    rw [ofReal_dirichletKernel_eq_circleDirichletKernel,
      ofReal_dirichletKernel_eq_circleDirichletKernel, AddCircle.coe_add_period]
  exact_mod_cast h

/-- The Dirichlet kernel `θ ↦ dirichletKernel N θ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_dirichletKernel (N : ℕ) : Continuous (dirichletKernel N) := by
  have h : dirichletKernel N = fun θ : ℝ ↦
      (AddCircle.circleDirichletKernel (T := 2 * Real.pi) N (θ : AddCircle (2 * Real.pi))).re := by
    ext θ
    rw [← ofReal_dirichletKernel_eq_circleDirichletKernel, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp
    ((AddCircle.continuous_circleDirichletKernel (T := 2 * Real.pi) N).comp continuous_quot_mk)

/-- Cosine expansion `D_N(θ) = 1 + 2 ∑_{k = 1}^N cos(k θ)`. -/
theorem dirichletKernel_eq_one_add_two_sum_cos (N : ℕ) (θ : ℝ) :
    dirichletKernel N θ = 1 + 2 * ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * θ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hnat : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnat_mem : N + 1 ∉ Finset.Icc 1 N := by simp
    have hre (k : ℤ) :
        (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))).re = Real.cos ((k : ℝ) * θ) := by
      have harg : Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [dirichletKernel, hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
      Complex.add_re, Complex.add_re, hre, hre]
    have htail :
        (∑ x ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (Complex.I * (x : ℂ) * (θ : ℂ))).re =
          dirichletKernel N θ := rfl
    rw [htail, ih, hnat, Finset.sum_insert hnat_mem]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
    ring

/-- Trigonometric product identity `sin(θ / 2) * D_N(θ) = sin((N + 1/2) * θ)`. -/
theorem sin_half_mul_dirichletKernel (N : ℕ) (θ : ℝ) :
    Real.sin (θ / 2) * dirichletKernel N θ = Real.sin (((N : ℝ) + 1 / 2) * θ) := by
  have h := AddCircle.sin_mul_circleDirichletKernel_coe (T := 2 * Real.pi) N θ
  rw [← ofReal_dirichletKernel_eq_circleDirichletKernel] at h
  have h1 : Real.pi * θ / (2 * Real.pi) = θ / 2 := by
    field_simp [Real.pi_ne_zero]
  have h2 : (2 * (N : ℝ) + 1) * Real.pi * θ / (2 * Real.pi) = ((N : ℝ) + 1 / 2) * θ := by
    field_simp [Real.pi_ne_zero]
  rw [h1, h2] at h
  exact_mod_cast h

/-- Closed-form sine-ratio formula for the Dirichlet kernel away from `2πℤ`. -/
theorem dirichletKernel_eq_sin_div_sin (N : ℕ) {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) :
    dirichletKernel N θ = Real.sin (((N : ℝ) + 1 / 2) * θ) / Real.sin (θ / 2) := by
  rw [eq_div_iff hθ, mul_comm, sin_half_mul_dirichletKernel]

/-- Unit-mass normalization `(2π)⁻¹ ∫_{-π}^{π} D_N(θ) dθ = 1`. -/
theorem intervalIntegral_dirichletKernel (N : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, dirichletKernel N θ = 1 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hC : ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, dirichletKernel N θ : ℂ) = 1 := by
    have h1 := AddCircle.integral_circleDirichletKernel (T := 2 * Real.pi) N
    rw [integral_haarAddCircle_two_pi] at h1
    rw [← h1]
    have hint : ∫ θ in (-Real.pi)..Real.pi,
        AddCircle.circleDirichletKernel (T := 2 * Real.pi) N (θ : AddCircle (2 * Real.pi)) =
        ((∫ θ in (-Real.pi)..Real.pi, dirichletKernel N θ : ℝ) : ℂ) := by
      simp_rw [← ofReal_dirichletKernel_eq_circleDirichletKernel]
      exact intervalIntegral.integral_ofReal
    rw [hint, Complex.real_smul]
  exact_mod_cast hC

/-- The `L¹` norm (Lebesgue constant) of the `N`-th Dirichlet kernel:
`L_N = (2π)⁻¹ ∫_{-π}^{π} |D_N(θ)| dθ`. -/
noncomputable def dirichletL1Norm (N : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, |dirichletKernel N θ|

/-- Definitional formula for `PaperLib.FourierKernels.dirichletL1Norm`. -/
theorem dirichletL1Norm_def (N : ℕ) :
    dirichletL1Norm N = (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, |dirichletKernel N θ| := by
  rfl

/-- `dirichletL1Norm N` coincides with the circle Lebesgue constant `Circle.lebesgueConst N`. -/
theorem dirichletL1Norm_eq_lebesgueConst (N : ℕ) :
    dirichletL1Norm N = Circle.lebesgueConst N := by
  rw [dirichletL1Norm_def, Circle.lebesgueConst_def, Circle.integral_haarProb_eq_neg_pi_pi,
    smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hsym : Circle.symDirichletKernel N (Circle.exp θ) = (dirichletKernel N θ : ℂ) := by
    rw [Circle.symDirichletKernel_def, ofReal_dirichletKernel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1
    ring
  rw [hsym, Complex.norm_real, Real.norm_eq_abs]

/-- At `N = 0`, the Dirichlet `L¹` norm equals `1`. -/
@[simp, grind =]
theorem dirichletL1Norm_zero : dirichletL1Norm 0 = 1 := by
  rw [dirichletL1Norm_eq_lebesgueConst, Circle.lebesgueConst_zero]

/-- The Dirichlet `L¹` norm is nonnegative. -/
theorem dirichletL1Norm_nonneg (N : ℕ) : 0 ≤ dirichletL1Norm N := by
  rw [dirichletL1Norm_eq_lebesgueConst]
  exact Circle.lebesgueConst_nonneg N

/-- Explicit upper bound `L_N ≤ 3 + (4 / π²) log(N + 1)`. -/
theorem dirichletL1Norm_le_three_add_four_div_pi_sq_mul_log (N : ℕ) :
    dirichletL1Norm N ≤ 3 + 4 / Real.pi ^ 2 * Real.log ((N : ℝ) + 1) := by
  rw [dirichletL1Norm_eq_lebesgueConst]
  exact Circle.lebesgueConst_le_three_add_four_div_pi_sq_mul_log N

/-- Strict lower bound `(4 / π²) log(N + 1) < L_N`. -/
theorem four_div_pi_sq_mul_log_lt_dirichletL1Norm (N : ℕ) :
    4 / Real.pi ^ 2 * Real.log ((N : ℝ) + 1) < dirichletL1Norm N := by
  rw [dirichletL1Norm_eq_lebesgueConst]
  exact Circle.lebesgueConst_gt_four_div_pi_sq_mul_log N

/-- Two-sided logarithmic growth `c log N ≤ L_N ≤ C log N` for all `N ≥ 2`. -/
theorem exists_dirichletL1Norm_log_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ N : ℕ, 2 ≤ N →
        c * Real.log (N : ℝ) ≤ dirichletL1Norm N ∧
          dirichletL1Norm N ≤ C * Real.log (N : ℝ) := by
  refine ⟨4 / Real.pi ^ 2, 3 / Real.log 2 + 8 / Real.pi ^ 2, by positivity, ?_, ?_⟩
  · have h1 : 0 ≤ 3 / Real.log 2 := by positivity
    have h2 : 4 / Real.pi ^ 2 ≤ 8 / Real.pi ^ 2 := by
      gcongr; norm_num
    linarith
  · intro N hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2
    constructor
    · have hlt : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
        Real.log_le_log hN0 (by linarith)
      calc
        4 / Real.pi ^ 2 * Real.log (N : ℝ)
            ≤ 4 / Real.pi ^ 2 * Real.log ((N : ℝ) + 1) := by gcongr
        _ ≤ dirichletL1Norm N := (four_div_pi_sq_mul_log_lt_dirichletL1Norm N).le
    · have hlog_add : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log (N : ℝ) := by
        calc
          Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (N : ℝ)) :=
            Real.log_le_log (by linarith) (by linarith)
          _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN0.ne'
          _ ≤ 2 * Real.log (N : ℝ) := by linarith
      have h3 : (3 : ℝ) ≤ 3 / Real.log 2 * Real.log (N : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        linarith
      calc
        dirichletL1Norm N ≤ 3 + 4 / Real.pi ^ 2 * Real.log ((N : ℝ) + 1) :=
          dirichletL1Norm_le_three_add_four_div_pi_sq_mul_log N
        _ ≤ 3 / Real.log 2 * Real.log (N : ℝ) + 4 / Real.pi ^ 2 * (2 * Real.log (N : ℝ)) := by
          gcongr
        _ = (3 / Real.log 2 + 8 / Real.pi ^ 2) * Real.log (N : ℝ) := by ring

/-- Exact logarithmic asymptotic `L_N / log(N + 1) → 4 / π²` as `N → ∞`. -/
theorem tendsto_dirichletL1Norm_div_log :
    Tendsto (fun N : ℕ ↦ dirichletL1Norm N / Real.log ((N : ℝ) + 1)) atTop
      (𝓝 (4 / Real.pi ^ 2)) := by
  simp_rw [dirichletL1Norm_eq_lebesgueConst]
  exact Circle.tendsto_lebesgueConst_div_log

/-! ### 2. Fejér Kernel -/

/-- The `N`-th `2π`-periodic real Fejér kernel
`K_N(θ) = (N + 1)⁻¹ ∑_{n = 0}^N D_n(θ)`. -/
noncomputable def fejerKernel (N : ℕ) (θ : ℝ) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), dirichletKernel n θ

/-- Function-level definitional formula for `PaperLib.FourierKernels.fejerKernel`. -/
theorem fejerKernel_def (N : ℕ) :
    fejerKernel N = fun θ ↦
      ((N : ℝ) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), dirichletKernel n θ := by
  rfl

/-- Bridge from `PaperLib.FourierKernels.fejerKernel` to `AddCircle.circleFejerKernel (N + 1)` of
arbitrary period `T > 0`. -/
theorem ofReal_fejerKernel_addCircle_bridge {T : ℝ} (hT : 0 < T) (N : ℕ) (t : ℝ) :
    (fejerKernel N (2 * Real.pi * t / T) : ℂ) =
      AddCircle.circleFejerKernel (T := T) (N + 1) (t : AddCircle T) := by
  rw [AddCircle.circleFejerKernel_eq_cesaro_dirichlet, fejerKernel]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ofReal_dirichletKernel_addCircle_bridge hT n t

/-- Bridge from `PaperLib.FourierKernels.fejerKernel` to `AddCircle.circleFejerKernel (N + 1)` of
period `2π`. -/
theorem ofReal_fejerKernel_eq_circleFejerKernel (N : ℕ) (θ : ℝ) :
    (fejerKernel N θ : ℂ) =
      AddCircle.circleFejerKernel (T := 2 * Real.pi) (N + 1) (θ : AddCircle (2 * Real.pi)) := by
  have h := ofReal_fejerKernel_addCircle_bridge Real.two_pi_pos N θ
  rwa [mul_div_cancel_left₀ θ Real.two_pi_pos.ne'] at h

/-- Identification of `PaperLib.FourierKernels.fejerKernel` with
`PaperLib.Quadrature.trigFejerKernel (N + 1)`. -/
theorem fejerKernel_eq_trigFejerKernel (N : ℕ) (θ : ℝ) :
    fejerKernel N θ = PaperLib.Quadrature.trigFejerKernel (N + 1) θ := by
  have hC : (fejerKernel N θ : ℂ) = (PaperLib.Quadrature.trigFejerKernel (N + 1) θ : ℂ) := by
    rw [ofReal_fejerKernel_eq_circleFejerKernel, AddCircle.circleFejerKernel_def,
      PaperLib.Quadrature.trigFejerKernel_eq_sum_fourier_exp (N + 1) θ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourier_two_pi_coe_eq_exp]
  exact_mod_cast hC

/-- The `0`-th Fejér kernel is identically `1`. -/
@[simp, grind =]
theorem fejerKernel_zero_left (θ : ℝ) : fejerKernel 0 θ = 1 := by
  rw [fejerKernel_eq_trigFejerKernel, PaperLib.Quadrature.trigFejerKernel_one_left]

/-- At `θ = 0`, the `N`-th Fejér kernel evaluates to `N + 1`. -/
@[simp, grind =]
theorem fejerKernel_zero_right (N : ℕ) : fejerKernel N 0 = (N : ℝ) + 1 := by
  rw [fejerKernel_eq_trigFejerKernel, PaperLib.Quadrature.trigFejerKernel_zero_right]
  push_cast
  rfl

/-- The Fejér kernel is an even function of `θ`. -/
@[simp, grind =]
theorem fejerKernel_neg (N : ℕ) (θ : ℝ) : fejerKernel N (-θ) = fejerKernel N θ := by
  rw [fejerKernel_eq_trigFejerKernel, fejerKernel_eq_trigFejerKernel,
    PaperLib.Quadrature.trigFejerKernel_neg]

/-- The Fejér kernel is `2π`-periodic. -/
theorem fejerKernel_periodic (N : ℕ) : Function.Periodic (fejerKernel N) (2 * Real.pi) := by
  intro θ
  rw [fejerKernel_eq_trigFejerKernel, fejerKernel_eq_trigFejerKernel]
  exact PaperLib.Quadrature.trigFejerKernel_periodic (N + 1) θ

/-- The Fejér kernel `θ ↦ fejerKernel N θ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel N) := by
  have h : fejerKernel N = PaperLib.Quadrature.trigFejerKernel (N + 1) :=
    funext (fejerKernel_eq_trigFejerKernel N)
  rw [h]
  exact PaperLib.Quadrature.continuous_trigFejerKernel (N + 1)

/-- The Fejér kernel is everywhere nonnegative. -/
theorem fejerKernel_nonneg (N : ℕ) (θ : ℝ) : 0 ≤ fejerKernel N θ := by
  rw [fejerKernel_eq_trigFejerKernel]
  exact PaperLib.Quadrature.trigFejerKernel_nonneg (N + 1) θ

/-- Closed-form squared-sine formula for the Fejér kernel away from `2πℤ`. -/
theorem fejerKernel_eq_sin_div_sin_sq (N : ℕ) {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) :
    fejerKernel N θ =
      ((N : ℝ) + 1)⁻¹ * (Real.sin (((N : ℝ) + 1) * θ / 2) / Real.sin (θ / 2)) ^ 2 := by
  rw [fejerKernel_eq_trigFejerKernel,
    PaperLib.Quadrature.trigFejerKernel_eq_sin_div_sin (Nat.succ_pos N) hθ]
  push_cast
  rfl

/-- Cosine expansion `K_N(θ) = 1 + 2 ∑_{k = 1}^N (1 - k / (N + 1)) cos(k θ)`. -/
theorem fejerKernel_eq_sum_cos (N : ℕ) (θ : ℝ) :
    fejerKernel N θ =
      1 + 2 * ∑ k ∈ Finset.Icc 1 N, (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * θ) := by
  rw [fejerKernel_eq_trigFejerKernel, PaperLib.Quadrature.trigFejerKernel_eq_sum_cos_succ]

/-- Unit-mass normalization `(2π)⁻¹ ∫_{-π}^{π} K_N(θ) dθ = 1`. -/
theorem intervalIntegral_fejerKernel (N : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, fejerKernel N θ = 1 := by
  have h : (fun θ ↦ fejerKernel N θ) = fun θ ↦ PaperLib.Quadrature.trigFejerKernel (N + 1) θ :=
    funext (fejerKernel_eq_trigFejerKernel N)
  rw [h]
  exact PaperLib.Quadrature.intervalIntegral_trigFejerKernel (Nat.succ_pos N)

/-- Off-peak upper bound `K_N(θ) ≤ (N + 1)⁻¹ (sin(δ / 2))⁻²` for `0 < δ ≤ |θ| ≤ π`. -/
theorem fejerKernel_le_of_delta (N : ℕ) {θ δ : ℝ} (hδ0 : 0 < δ) (hδθ : δ ≤ |θ|)
    (hθpi : |θ| ≤ Real.pi) :
    fejerKernel N θ ≤ ((N : ℝ) + 1)⁻¹ * (Real.sin (δ / 2))⁻¹ ^ 2 := by
  rw [fejerKernel_eq_trigFejerKernel]
  refine (PaperLib.Quadrature.trigFejerKernel_le_of_abs_le_pi (Nat.succ_pos N)
    hδ0 hδθ hθpi).trans_eq ?_
  push_cast
  rw [one_div, mul_inv, inv_pow]

/-- Uniform off-peak decay: for every `0 < δ ≤ π`, the supremum of `K_N` over
`{θ | δ ≤ |θ| ≤ π}` tends to `0` as `N → ∞`. -/
theorem tendsto_sSup_fejerKernel_offPeak {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) :
    Tendsto (fun N : ℕ ↦ sSup (fejerKernel N '' {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi}))
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ * (Real.sin (δ / 2))⁻¹ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_mul] using h0.mul_const ((Real.sin (δ / 2))⁻¹ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound ?_ ?_
  · intro N
    have hmem : δ ∈ {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi} := by
      simp [abs_of_pos hδ0, hδpi]
    have hbdd : BddAbove (fejerKernel N '' {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi}) := by
      refine ⟨((N : ℝ) + 1)⁻¹ * (Real.sin (δ / 2))⁻¹ ^ 2, ?_⟩
      rintro _ ⟨θ, ⟨h1, h2⟩, rfl⟩
      exact fejerKernel_le_of_delta N hδ0 h1 h2
    exact (fejerKernel_nonneg N δ).trans (le_csSup hbdd ⟨δ, hmem, rfl⟩)
  · intro N
    have hne : (fejerKernel N '' {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi}).Nonempty :=
      ⟨fejerKernel N δ, δ, by simp [abs_of_pos hδ0, hδpi], rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨θ, ⟨h1, h2⟩, rfl⟩
    exact fejerKernel_le_of_delta N hδ0 h1 h2

/-! ### 3. Fejér–Cesàro Sums, Uniform Approximation, Uniqueness, and `L^p` Convergence -/

/-- The `N`-th real-variable Fejér–Cesàro convolution sum
`(σ_N f)(θ) = (2π)⁻¹ ∫_{-π}^{π} K_N(θ - t) • f(t) dt`. -/
noncomputable def fejerCesaroSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (f : ℝ → E) (θ : ℝ) : E :=
  (2 * Real.pi)⁻¹ • ∫ t in (-Real.pi)..Real.pi, fejerKernel N (θ - t) • f t

/-- Function-level definitional formula for `PaperLib.FourierKernels.fejerCesaroSum`. -/
theorem fejerCesaroSum_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (f : ℝ → E) :
    fejerCesaroSum N f =
      fun θ ↦ (2 * Real.pi)⁻¹ • ∫ t in (-Real.pi)..Real.pi, fejerKernel N (θ - t) • f t := by
  rfl

/-- The Fejér–Cesàro sum preserves constant functions. -/
@[simp]
theorem fejerCesaroSum_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (c : E) (θ : ℝ) : fejerCesaroSum N (fun _ ↦ c) θ = c := by
  rw [fejerCesaroSum, intervalIntegral.integral_smul_const,
    intervalIntegral_periodic_sub (fejerKernel_periodic N) θ, smul_smul,
    intervalIntegral_fejerKernel, one_smul]

/-- The Fejér–Cesàro sum `fejerCesaroSum N f` is `2π`-periodic. -/
theorem fejerCesaroSum_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (f : ℝ → E) : Function.Periodic (fejerCesaroSum N f) (2 * Real.pi) := by
  intro θ
  simp only [fejerCesaroSum]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h : θ + 2 * Real.pi - t = (θ - t) + 2 * Real.pi := by ring
  rw [h, fejerKernel_periodic N (θ - t)]

private lemma fejerCesaroSum_eq_trig_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {f : ℝ → E} (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) (θ : ℝ) :
    fejerCesaroSum N f θ =
      (2 * Real.pi)⁻¹ •
        ((∫ t in (-Real.pi)..Real.pi, f t) +
          ∑ k ∈ Finset.Icc 1 N,
            ((2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * θ)) •
                (∫ t in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * t) • f t) +
              (2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.sin ((k : ℝ) * θ)) •
                (∫ t in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * t) • f t))) := by
  have hpt (t : ℝ) :
      fejerKernel N (θ - t) • f t =
        f t + ∑ k ∈ Finset.Icc 1 N,
          ((2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * θ)) •
              (Real.cos ((k : ℝ) * t) • f t) +
            (2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.sin ((k : ℝ) * θ)) •
              (Real.sin ((k : ℝ) * t) • f t)) := by
    rw [fejerKernel_eq_sum_cos, add_smul, one_smul, Finset.mul_sum, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_sub, Real.cos_sub, smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  have hcos_int (k : ℕ) :
      IntervalIntegrable (fun t ↦ Real.cos ((k : ℝ) * t) • f t) volume (-Real.pi) Real.pi :=
    hf.continuousOn_smul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hsin_int (k : ℕ) :
      IntervalIntegrable (fun t ↦ Real.sin ((k : ℝ) * t) • f t) volume (-Real.pi) Real.pi :=
    hf.continuousOn_smul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hterm_int (k : ℕ) (_ : k ∈ Finset.Icc 1 N) :
      IntervalIntegrable (fun t ↦
        (2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * θ)) •
            (Real.cos ((k : ℝ) * t) • f t) +
          (2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.sin ((k : ℝ) * θ)) •
            (Real.sin ((k : ℝ) * t) • f t)) volume (-Real.pi) Real.pi :=
    ((hcos_int k).smul _).add ((hsin_int k).smul _)
  have hsum_fn :
      (fun t ↦ ∑ k ∈ Finset.Icc 1 N,
        ((2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * θ)) •
            (Real.cos ((k : ℝ) * t) • f t) +
          (2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.sin ((k : ℝ) * θ)) •
            (Real.sin ((k : ℝ) * t) • f t))) =
      ∑ k ∈ Finset.Icc 1 N, fun t ↦
        (2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * θ)) •
            (Real.cos ((k : ℝ) * t) • f t) +
          (2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.sin ((k : ℝ) * θ)) •
            (Real.sin ((k : ℝ) * t) • f t) := by
    ext t
    simp only [Finset.sum_apply]
  have hsum_int : IntervalIntegrable
      (fun t ↦ ∑ k ∈ Finset.Icc 1 N,
        ((2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * θ)) •
            (Real.cos ((k : ℝ) * t) • f t) +
          (2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.sin ((k : ℝ) * θ)) •
            (Real.sin ((k : ℝ) * t) • f t))) volume (-Real.pi) Real.pi := by
    rw [hsum_fn]
    exact IntervalIntegrable.sum (Finset.Icc 1 N) hterm_int
  rw [fejerCesaroSum]
  congr 1
  simp_rw [hpt]
  rw [intervalIntegral.integral_add hf hsum_int, intervalIntegral.integral_finsetSum hterm_int]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : IntervalIntegrable
      (fun t ↦ (2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * θ)) •
        (Real.cos ((k : ℝ) * t) • f t)) volume (-Real.pi) Real.pi :=
    (hcos_int k).smul _
  have hs : IntervalIntegrable
      (fun t ↦ (2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.sin ((k : ℝ) * θ)) •
        (Real.sin ((k : ℝ) * t) • f t)) volume (-Real.pi) Real.pi :=
    (hsin_int k).smul _
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_smul,
    intervalIntegral.integral_smul]

/-- Every Fejér–Cesàro sum of an interval-integrable function on `[-π, π]` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_fejerCesaroSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {f : ℝ → E} (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    Continuous (fejerCesaroSum N f) := by
  have hform : fejerCesaroSum N f = fun θ ↦
      (2 * Real.pi)⁻¹ •
        ((∫ t in (-Real.pi)..Real.pi, f t) +
          ∑ k ∈ Finset.Icc 1 N,
            ((2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * θ)) •
                (∫ t in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * t) • f t) +
              (2 * (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.sin ((k : ℝ) * θ)) •
                (∫ t in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * t) • f t))) :=
    funext (fejerCesaroSum_eq_trig_expansion N hf)
  rw [hform]
  fun_prop

/-- Exact identification of `fejerCesaroSum N` on `ℝ` with `AddCircle.circleCesaroMean (N + 1)`
on `AddCircle (2 * π)`. -/
theorem fejerCesaroSum_eq_circleCesaroMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : AddCircle (2 * Real.pi) → E}
    (hg : Integrable g (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩))
    (N : ℕ) (θ : ℝ) :
    fejerCesaroSum N (fun t ↦ g (t : AddCircle (2 * Real.pi))) θ =
      @AddCircle.circleCesaroMean (2 * Real.pi) ⟨Real.two_pi_pos⟩ E _ _ (N + 1) g
        (θ : AddCircle (2 * Real.pi)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [AddCircle.circleCesaroMean_eq_circleConv (N + 1) hg, AddCircle.circleConv_eq_swap,
    integral_haarAddCircle_two_pi, fejerCesaroSum]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hsub : (θ : AddCircle (2 * Real.pi)) - (t : AddCircle (2 * Real.pi)) =
      ((θ - t : ℝ) : AddCircle (2 * Real.pi)) := (QuotientAddGroup.mk_sub _ θ t).symm
  rw [hsub, ← ofReal_fejerKernel_eq_circleFejerKernel, Complex.coe_smul]

private lemma continuous_periodic_norm_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi)) :
    ∃ M : ℝ, 0 < M ∧ ∀ θ : ℝ, ‖f θ‖ ≤ M := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let g : AddCircle (2 * Real.pi) → E := AddCircle.liftIoc (2 * Real.pi) (-Real.pi) f
  have hg_cont : Continuous g := continuous_liftIoc_of_periodic hf_cont hf_per (-Real.pi)
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ.image hg_cont).isBounded.subset_closedBall (0 : E)
  refine ⟨max M₀ 1, by positivity, fun θ ↦ ?_⟩
  have hmem : f θ ∈ Metric.closedBall (0 : E) M₀ := by
    rw [← liftIoc_coe_of_periodic hf_per (-Real.pi) θ]
    exact hM₀ ⟨(θ : AddCircle (2 * Real.pi)), Set.mem_univ _, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left M₀ 1)

private lemma continuous_periodic_uniformContinuous {E : Type*} [MetricSpace E]
    {f : ℝ → E} (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi)) :
    UniformContinuous f := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have huc_on : UniformContinuousOn f (Set.Icc (-2 * Real.pi) (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_on ε hε
  refine ⟨min δ₁ Real.pi, lt_min hδ₁ Real.pi_pos, fun a b hab ↦ ?_⟩
  let u := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (a : AddCircle (2 * Real.pi))
  have hu_coe : ((u : ℝ) : AddCircle (2 * Real.pi)) = (a : AddCircle (2 * Real.pi)) := by
    simp [u]
  rw [QuotientAddGroup.eq] at hu_coe
  rcases AddSubgroup.mem_zmultiples_iff.mp hu_coe with ⟨k, hk⟩
  have ha_eq : a = (u : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    have : -(u : ℝ) + a = (k : ℝ) * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hk.symm
    linarith
  let b' : ℝ := b - (k : ℝ) * (2 * Real.pi)
  have hb_eq : b = b' + (k : ℝ) * (2 * Real.pi) := by ring
  have hu_mem : (u : ℝ) ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) := by
    constructor <;> linarith [u.2.1, u.2.2, Real.pi_pos]
  have hdist_eq : dist (u : ℝ) b' = dist a b := by
    rw [Real.dist_eq, Real.dist_eq, ha_eq, hb_eq]
    congr 1
    ring
  have hb'_mem : b' ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) := by
    have hlt : |(u : ℝ) - b'| < Real.pi := by
      rw [← Real.dist_eq, hdist_eq]
      exact hab.trans_le (min_le_right _ _)
    have habs := abs_lt.mp hlt
    constructor <;> linarith [u.2.1, u.2.2, habs.1, habs.2]
  have hdist_lt : dist (u : ℝ) b' < δ₁ := hdist_eq.trans_lt (hab.trans_le (min_le_left _ _))
  rw [ha_eq, hb_eq, hf_per.int_mul k, hf_per.int_mul k]
  exact hδ₁_uc (u : ℝ) hu_mem b' hb'_mem hdist_lt

/-- **Fejér's uniform convergence theorem** in any real Banach space: for every continuous
`2π`-periodic function `f : ℝ → E`, the Fejér–Cesàro sums `fejerCesaroSum N f` converge
uniformly to `f` on `ℝ`. -/
theorem fejer_uniform_convergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    TendstoUniformly (fun N : ℕ ↦ fejerCesaroSum N f) f atTop := by
  -- Step 1: Extract uniform continuity and uniform norm bound for `f`, and choose peak radius `δ`.
  obtain ⟨M, hM0, hM⟩ := continuous_periodic_norm_bound hf_cont hf_per
  have hf_uc : UniformContinuous f := continuous_periodic_uniformContinuous hf_cont hf_per
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp hf_uc (ε / 2) (by linarith)
  let δ : ℝ := min (δ₀ / 2) Real.pi
  have hδ_pos : 0 < δ := lt_min (by linarith) Real.pi_pos
  have hδ_le_pi : δ ≤ Real.pi := min_le_right _ _
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have htend : Tendsto
      (fun N : ℕ ↦ 2 * M * (((N : ℝ) + 1)⁻¹ * (Real.sin (δ / 2))⁻¹ ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_mul, mul_zero] using
      (h0.mul_const ((Real.sin (δ / 2))⁻¹ ^ 2)).const_mul (2 * M)
  filter_upwards [htend.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))] with N hN θ
  -- Step 2: Center `σ_N f θ - f θ` as the convolution of `K_N(u)` with `f(θ - u) - f(θ)`.
  rw [dist_comm, dist_eq_norm]
  have hdiff : fejerCesaroSum N f θ - f θ =
      (2 * Real.pi)⁻¹ • ∫ u in (-Real.pi)..Real.pi, fejerKernel N u • (f (θ - u) - f θ) := by
    have hper_u : Function.Periodic (fun u ↦ fejerKernel N u • f (θ - u)) (2 * Real.pi) := by
      intro u
      dsimp only
      have h1 : θ - (u + 2 * Real.pi) = (θ - u) + (-1 : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [fejerKernel_periodic N u, h1, hf_per.int_mul (-1 : ℤ)]
    have hcov : ∫ t in (-Real.pi)..Real.pi, fejerKernel N (θ - t) • f t =
        ∫ u in (-Real.pi)..Real.pi, fejerKernel N u • f (θ - u) := by
      have h := intervalIntegral_periodic_sub hper_u θ
      simpa [sub_sub_cancel] using h
    have hconst : f θ =
        (2 * Real.pi)⁻¹ • ∫ u in (-Real.pi)..Real.pi, fejerKernel N u • f θ := by
      rw [intervalIntegral.integral_smul_const, smul_smul, intervalIntegral_fejerKernel, one_smul]
    have hint1 : IntervalIntegrable (fun u ↦ fejerKernel N u • f (θ - u)) volume
        (-Real.pi) Real.pi :=
      ((continuous_fejerKernel N).smul
        (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u ↦ fejerKernel N u • f θ) volume (-Real.pi) Real.pi :=
      ((continuous_fejerKernel N).smul continuous_const).intervalIntegrable _ _
    conv_lhs => rw [fejerCesaroSum, hcov, hconst]
    rw [← smul_sub, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ (smul_sub _ _ _).symm
  -- Step 3: Split the integral into the inner peak `[-δ, δ]` and outer tails `[-π, -δ]`, `[δ, π]`.
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hnorm_int : ‖∫ u in (-Real.pi)..Real.pi, fejerKernel N u • (f (θ - u) - f θ)‖ ≤
      ∫ u in (-Real.pi)..Real.pi, fejerKernel N u * ‖f (θ - u) - f θ‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hpi_le).trans_eq ?_
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (fejerKernel_nonneg N u)]
  let φ : ℝ → ℝ := fun u ↦ fejerKernel N u * ‖f (θ - u) - f θ‖
  have hφ_cont : Continuous φ :=
    (continuous_fejerKernel N).mul
      ((hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).norm
  have hsplit : ∫ u in (-Real.pi)..Real.pi, φ u =
      (∫ u in (-Real.pi)..(-δ), φ u) + (∫ u in (-δ)..δ, φ u) + (∫ u in δ..Real.pi, φ u) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) (-Real.pi) (-δ))
      (hφ_cont.intervalIntegrable (μ := volume) (-δ) δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) (-Real.pi) δ)
      (hφ_cont.intervalIntegrable (μ := volume) δ Real.pi)
    rw [← h2, ← h1]
  have hmid : ∫ u in (-δ)..δ, φ u ≤ (ε / 2) * ∫ u in (-Real.pi)..Real.pi, fejerKernel N u := by
    have h1 : ∫ u in (-δ)..δ, φ u ≤ ∫ u in (-δ)..δ, (ε / 2) * fejerKernel N u := by
      refine intervalIntegral.integral_mono_on (by linarith) (hφ_cont.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_fejerKernel N)).intervalIntegrable _ _) fun u hu ↦ ?_
      have habs : dist (θ - u) θ < δ₀ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
        exact (abs_le.mpr hu).trans_lt hδ_lt
      have hfu : ‖f (θ - u) - f θ‖ ≤ ε / 2 := by
        rw [← dist_eq_norm]
        exact (huc habs).le
      calc
        fejerKernel N u * ‖f (θ - u) - f θ‖ ≤ fejerKernel N u * (ε / 2) :=
          mul_le_mul_of_nonneg_left hfu (fejerKernel_nonneg N u)
        _ = (ε / 2) * fejerKernel N u := mul_comm _ _
    have h2 : ∫ u in (-δ)..δ, fejerKernel N u ≤ ∫ u in (-Real.pi)..Real.pi, fejerKernel N u := by
      have hk := (continuous_fejerKernel N).intervalIntegrable (μ := volume)
      have hs1 := intervalIntegral.integral_add_adjacent_intervals (hk (-Real.pi) (-δ)) (hk (-δ) δ)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals (hk (-Real.pi) δ) (hk δ Real.pi)
      have hnn1 : 0 ≤ ∫ u in (-Real.pi)..(-δ), fejerKernel N u :=
        intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ fejerKernel_nonneg N u
      have hnn2 : 0 ≤ ∫ u in δ..Real.pi, fejerKernel N u :=
        intervalIntegral.integral_nonneg hδ_le_pi fun u _ ↦ fejerKernel_nonneg N u
      linarith [hs1, hs2, hnn1, hnn2]
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  let B : ℝ := 2 * M * (((N : ℝ) + 1)⁻¹ * (Real.sin (δ / 2))⁻¹ ^ 2)
  have houter_pt (u : ℝ) (hu1 : δ ≤ |u|) (hu2 : |u| ≤ Real.pi) : φ u ≤ B := by
    have hfu : ‖f (θ - u) - f θ‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hM (θ - u), hM θ])
    calc
      fejerKernel N u * ‖f (θ - u) - f θ‖
          ≤ (((N : ℝ) + 1)⁻¹ * (Real.sin (δ / 2))⁻¹ ^ 2) * (2 * M) :=
        mul_le_mul (fejerKernel_le_of_delta N hδ_pos hu1 hu2) hfu (norm_nonneg _) (by positivity)
      _ = B := mul_comm _ _
  have hleft : ∫ u in (-Real.pi)..(-δ), φ u ≤ (Real.pi - δ) * B := by
    have hle : -Real.pi ≤ -δ := by linarith
    have h := intervalIntegral.integral_mono_on hle
      (hφ_cont.intervalIntegrable (μ := volume) (-Real.pi) (-δ))
      (intervalIntegrable_const (μ := volume) (c := B)) fun u hu ↦ by
        have habs : |u| = -u := abs_of_nonpos (by linarith [hu.2])
        exact houter_pt u (by linarith [habs, hu.2]) (by linarith [habs, hu.1])
    simpa [intervalIntegral.integral_const, sub_eq_add_neg, add_comm] using h
  have hright : ∫ u in δ..Real.pi, φ u ≤ (Real.pi - δ) * B := by
    have h := intervalIntegral.integral_mono_on hδ_le_pi
      (hφ_cont.intervalIntegrable (μ := volume) δ Real.pi)
      (intervalIntegrable_const (μ := volume) (c := B)) fun u hu ↦ by
        have habs : |u| = u := abs_of_nonneg (by linarith [hu.1])
        exact houter_pt u (by linarith [habs, hu.1]) (by linarith [habs, hu.2])
    simpa [intervalIntegral.integral_const] using h
  have hB_nonneg : 0 ≤ B := by positivity
  have htotal : (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, φ u ≤ ε / 2 + B := by
    have h1 : ∫ u in (-Real.pi)..Real.pi, φ u ≤
        (ε / 2) * (∫ u in (-Real.pi)..Real.pi, fejerKernel N u) + (2 * Real.pi) * B := by
      have h2pi : (Real.pi - δ) * B + (Real.pi - δ) * B ≤ (2 * Real.pi) * B := by
        nlinarith [hδ_pos, hB_nonneg]
      linarith [hsplit, hmid, hleft, hright, h2pi]
    calc
      (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, φ u
          ≤ (2 * Real.pi)⁻¹ * ((ε / 2) * (∫ u in (-Real.pi)..Real.pi, fejerKernel N u) +
              (2 * Real.pi) * B) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = (ε / 2) * ((2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, fejerKernel N u) +
            ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * B := by ring
      _ = ε / 2 + B := by
        rw [intervalIntegral_fejerKernel, inv_mul_cancel₀ Real.two_pi_pos.ne']
        ring
  calc
    (2 * Real.pi)⁻¹ * ‖∫ u in (-Real.pi)..Real.pi, fejerKernel N u • (f (θ - u) - f θ)‖
        ≤ (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, φ u :=
      mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr Real.two_pi_pos.le)
    _ ≤ ε / 2 + B := htotal
    _ < ε := by linarith [hN]

/-- **Density of trigonometric polynomials** in `C(ℝ / 2πℤ, ℂ)`: every continuous `2π`-periodic
function can be uniformly approximated within any `ε > 0` by a finite exponential sum. -/
theorem exists_trigPoly_uniform_approx {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℤ → ℂ), ∀ θ : ℝ,
      ‖f θ - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ < ε := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let g : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIoc (2 * Real.pi) (-Real.pi) f
  have hf_eq : ∀ θ : ℝ, g (θ : AddCircle (2 * Real.pi)) = f θ :=
    liftIoc_coe_of_periodic hf_per (-Real.pi)
  have hg_int : Integrable g AddCircle.haarAddCircle :=
    integrable_liftIoc_of_continuous_periodic hf_cont hf_per (-Real.pi)
  have hconv := Metric.tendstoUniformly_iff.mp (fejer_uniform_convergence hf_cont hf_per) ε hε
  obtain ⟨N, hN⟩ := hconv.exists
  refine ⟨N, fun k ↦ ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) * fourierCoeff g k, fun θ ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) * fourierCoeff g k) *
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      fejerCesaroSum N f θ := by
    have hfun : f = fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi)) := funext fun t ↦ (hf_eq t).symm
    rw [hfun, fejerCesaroSum_eq_circleCesaroMean hg_int N θ, AddCircle.circleCesaroMean_eq_sum]
    have hset : Finset.Ioo (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
    rw [hset]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourier_two_pi_coe_eq_exp]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hsum, ← dist_eq_norm]
  exact hN θ

/-- **Fourier uniqueness for continuous `2π`-periodic functions**: if two continuous `2π`-periodic
functions `f, g : ℝ → ℂ` have identical Fourier coefficients on `[-π, π]`, then `f = g`. -/
theorem fourier_uniqueness_continuous {f g : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi))
    (h : ∀ k : ℤ,
      ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * f θ =
      ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * g θ) :
    f = g := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let hfun : ℝ → ℂ := fun θ ↦ f θ - g θ
  have hh_cont : Continuous hfun := hf_cont.sub hg_cont
  have hh_per : Function.Periodic hfun (2 * Real.pi) := fun θ ↦ by
    simp [hfun, hf_per θ, hg_per θ]
  let φ : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIoc (2 * Real.pi) (-Real.pi) hfun
  have hφ_eq : ∀ θ : ℝ, φ (θ : AddCircle (2 * Real.pi)) = hfun θ :=
    liftIoc_coe_of_periodic hh_per (-Real.pi)
  have hφ_int : Integrable φ AddCircle.haarAddCircle :=
    integrable_liftIoc_of_continuous_periodic hh_cont hh_per (-Real.pi)
  have hfc (k : ℤ) : fourierCoeff φ k = 0 := by
    rw [fourierCoeff_eq_intervalIntegral φ k (-Real.pi)]
    have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hpi]
    have hpt (θ : ℝ) :
        fourier (-k) (θ : AddCircle (2 * Real.pi)) • φ (θ : AddCircle (2 * Real.pi)) =
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * f θ -
            Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * g θ := by
      rw [hφ_eq, fourier_two_pi_coe_eq_exp]
      simp only [hfun, smul_eq_mul, Int.cast_neg]
      have hexp : Complex.I * -(k : ℂ) * (θ : ℂ) = -Complex.I * (k : ℂ) * (θ : ℂ) := by ring
      rw [hexp, mul_sub]
    simp_rw [hpt]
    have hintf : IntervalIntegrable
        (fun θ ↦ Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * f θ) volume (-Real.pi) Real.pi :=
      ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul hf_cont).intervalIntegrable _ _
    have hintg : IntervalIntegrable
        (fun θ ↦ Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * g θ) volume (-Real.pi) Real.pi :=
      ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul hg_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hintf hintg, h k, sub_self, smul_zero]
  have hcesaro (N : ℕ) (θ : ℝ) : fejerCesaroSum N hfun θ = 0 := by
    have heq : hfun = fun t : ℝ ↦ φ (t : AddCircle (2 * Real.pi)) := funext fun t ↦ (hφ_eq t).symm
    rw [heq, fejerCesaroSum_eq_circleCesaroMean hφ_int N θ, AddCircle.circleCesaroMean_eq_sum]
    simp [hfc]
  ext θ
  have htend : Tendsto (fun N : ℕ ↦ fejerCesaroSum N hfun θ) atTop (𝓝 (hfun θ)) :=
    (fejer_uniform_convergence hh_cont hh_per).tendsto_at θ
  simp_rw [hcesaro] at htend
  have hzero : hfun θ = 0 := tendsto_nhds_unique htend tendsto_const_nhds
  exact sub_eq_zero.mp hzero

/-- **`L^p` convergence of Fejér–Cesàro means on `AddCircle T`** for any period `T > 0`
and `1 ≤ p < ∞`. -/
theorem circleCesaroMean_tendsto_eLpNorm {T : ℝ} [Fact (0 < T)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) {g : AddCircle T → E} (hg : MemLp g p AddCircle.haarAddCircle) :
    Tendsto
      (fun N : ℕ ↦
        eLpNorm (fun x : AddCircle T ↦ AddCircle.circleCesaroMean (N + 1) g x - g x)
          p AddCircle.haarAddCircle)
      atTop (𝓝 0) :=
  (AddCircle.tendsto_eLpNorm_circleCesaroMean_sub hp hp_top hg).comp (tendsto_add_atTop_nat 1)

/-- **`L^p` convergence of real-variable Fejér–Cesàro sums** on `(-π, π]` for `1 ≤ p < ∞` and
any `2π`-periodic `f ∈ L^p((-π, π], E)`. -/
theorem fejerCesaroSum_tendsto_eLpNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → E}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf : MemLp f p (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    Tendsto
      (fun N : ℕ ↦
        eLpNorm (fun θ : ℝ ↦ fejerCesaroSum N f θ - f θ) p
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
      atTop (𝓝 0) := by
  -- Step 1: Lift `f` to `AddCircle (2 * π)` via the measure-preserving `equivIoc` chart.
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let g : AddCircle (2 * Real.pi) → E := AddCircle.liftIoc (2 * Real.pi) (-Real.pi) f
  have hf_eq : ∀ θ : ℝ, g (θ : AddCircle (2 * Real.pi)) = f θ :=
    liftIoc_coe_of_periodic hf_per (-Real.pi)
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  let e := AddCircle.equivIoc (2 * Real.pi) (-Real.pi)
  have hmp : MeasurePreserving e (volume : Measure (AddCircle (2 * Real.pi)))
      (Measure.comap Subtype.val volume) :=
    AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := -Real.pi)
  have hmp_sub : MeasurePreserving (Subtype.val : Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rw [hpi]
    exact measurePreserving_subtype_coe measurableSet_Ioc
  have hmp_full : MeasurePreserving (fun x : AddCircle (2 * Real.pi) ↦ (e x : ℝ))
      (volume : Measure (AddCircle (2 * Real.pi)))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    hmp_sub.comp hmp
  -- Step 2: Establish `MemLp g p haarAddCircle` and integrability on the circle.
  have hlp_vol : MemLp g p (volume : Measure (AddCircle (2 * Real.pi))) := by
    have hcomp : g = f ∘ (fun x : AddCircle (2 * Real.pi) ↦ (e x : ℝ)) := by
      ext x
      rw [Function.comp_apply, ← hf_eq, AddCircle.coe_equivIoc]
    rw [hcomp]
    exact hf.comp_measurePreserving hmp_full
  have hg_lp : MemLp g p AddCircle.haarAddCircle := by
    have hvol := AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi)
    rw [hvol] at hlp_vol
    exact hlp_vol.of_measure_le_smul (c := (ENNReal.ofReal (2 * Real.pi))⁻¹)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')
      (by
        rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
          ENNReal.ofReal_ne_top, one_smul])
  have hg_int : Integrable g AddCircle.haarAddCircle :=
    hg_lp.integrable hp
  -- Step 3: Scale the `L^p` error to `AddCircle (2 * π)` and conclude from circle convergence.
  have hnorm_eq (N : ℕ) :
      eLpNorm (fun θ : ℝ ↦ fejerCesaroSum N f θ - f θ) p
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) =
        ENNReal.ofReal (2 * Real.pi) ^ (1 / p.toReal) *
          eLpNorm (fun x : AddCircle (2 * Real.pi) ↦ AddCircle.circleCesaroMean (N + 1) g x - g x)
            p AddCircle.haarAddCircle := by
    have hfun : ∀ θ : ℝ, fejerCesaroSum N f θ - f θ =
        AddCircle.circleCesaroMean (N + 1) g (θ : AddCircle (2 * Real.pi)) -
          g (θ : AddCircle (2 * Real.pi)) := fun θ ↦ by
      have hf' : f = fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi)) := funext fun t ↦ (hf_eq t).symm
      rw [hf_eq θ]
      conv_lhs => rw [hf']
      rw [fejerCesaroSum_eq_circleCesaroMean hg_int N θ]
      simp only [hf_eq θ]
    have haesm : AEStronglyMeasurable
        (fun θ : ℝ ↦ fejerCesaroSum N f θ - f θ)
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
      have hcont : Continuous (fejerCesaroSum N f) := by
        refine continuous_fejerCesaroSum N ?_
        have hint : IntegrableOn f (Set.Ioc (-Real.pi) Real.pi) volume := hf.integrable hp
        exact intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos]) |>.mpr hint
      exact hcont.aestronglyMeasurable.sub hf.aestronglyMeasurable
    rw [← eLpNorm_comp_measurePreserving haesm hmp_full]
    have hcomp_diff :
        (fun θ : ℝ ↦ fejerCesaroSum N f θ - f θ) ∘ (fun x : AddCircle (2 * Real.pi) ↦ (e x : ℝ)) =
          fun x ↦ AddCircle.circleCesaroMean (N + 1) g x - g x := by
      ext x
      rw [Function.comp_apply, hfun, AddCircle.coe_equivIoc]
    rw [hcomp_diff, AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi),
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne']
    simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one]
  have htend := circleCesaroMean_tendsto_eLpNorm hp hp_top hg_lp
  simp_rw [hnorm_eq]
  simpa only [mul_zero] using
    (ENNReal.Tendsto.const_mul htend (a := ENNReal.ofReal (2 * Real.pi) ^ (1 / p.toReal))
      (Or.inr (ENNReal.rpow_lt_top_of_nonneg
        (div_nonneg zero_le_one ENNReal.toReal_nonneg) ENNReal.ofReal_ne_top).ne))

/-! ### 4. Explicit Degree-One Evaluations -/

/-- Explicit evaluation `D_1(θ) = 1 + 2 cos θ`. -/
theorem dirichletKernel_one_apply (θ : ℝ) : dirichletKernel 1 θ = 1 + 2 * Real.cos θ := by
  rw [dirichletKernel_eq_one_add_two_sum_cos]
  simp

/-- At `θ = π`, `D_1(π) = -1 < 0`, witnessing that Dirichlet kernels change sign. -/
theorem dirichletKernel_one_pi : dirichletKernel 1 Real.pi = -1 := by
  rw [dirichletKernel_one_apply, Real.cos_pi]
  ring

/-- Explicit evaluation `K_1(θ) = 1 + cos θ`. -/
theorem fejerKernel_one_apply (θ : ℝ) : fejerKernel 1 θ = 1 + Real.cos θ := by
  rw [fejerKernel_eq_sum_cos]
  simp
  ring

/-- At `θ = π`, `K_1(π) = 0`, matching the nonnegativity of the Fejér kernel. -/
theorem fejerKernel_one_pi : fejerKernel 1 Real.pi = 0 := by
  rw [fejerKernel_one_apply, Real.cos_pi]
  ring

end PaperLib.FourierKernels
