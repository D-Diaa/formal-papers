/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.HomogeneousOperator.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Laplacian Identities and Divergence Pairing Estimates for `Λ^k`

Low-order `C¹`/`C²` identifications (`‖Λ¹ u‖² = ∑ i ‖∂_{b i} u‖²`, `Λ² u = -Δ u`),
Laplacian integration-by-parts pairing against `Λ^{2k} v`, and divergence pairing and `L²` bounds
`‖Λ^{k-1} div F‖_{L²}² ≤ ∑ i ‖Λ^k F_i‖_{L²}²`.

## Main declarations

* `MeasureTheory.Lp.memHomSobolev_one_of_contDiff`,
  `MeasureTheory.Lp.norm_homDerivOpReal_one_sq`.
* `MeasureTheory.Lp.memHomSobolev_two_of_contDiff`,
  `MeasureTheory.Lp.homDerivOpReal_two_eq_neg_laplacian`,
  `MeasureTheory.Lp.norm_homDerivOpReal_two_sq`,
  `MeasureTheory.Lp.inner_laplacian_homDerivOpReal_two_mul`.
* `MeasureTheory.Lp.abs_integral_div_mul_homDerivOpReal_two_mul_le`,
  `MeasureTheory.Lp.abs_integral_div_mul_homDerivOpReal_two_mul_le_of_pos`,
  `MeasureTheory.Lp.memHomSobolev_div_of_ge_one`,
  `MeasureTheory.Lp.norm_homDerivOpReal_div_sq_le`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian LineDeriv NNReal Real
  RealInnerProductSpace

namespace MeasureTheory.Lp

section LaplacianDiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every `C¹` function `u` with `u ∈ L²` and `fderiv ℝ u ∈ L²` satisfies
`Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u) ∈ \dot{H}^1(E, ℂ)`. -/
theorem memHomSobolev_one_of_contDiff {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hu2 : MemLp u 2 volume) (hdu2 : MemLp (fderiv ℝ u) 2 volume) :
    MemHomSobolev ((1 : ℕ) : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (hu2.toLp u)) := by
  let b := stdOrthonormalBasis ℝ E
  have hint_b : ∀ i, Integrable (fun ξ : E ↦
      ‖(2 * Real.pi * Complex.I * (inner ℝ ξ (b i) : ℂ)) *
        (𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (hu2.toLp u))) ξ‖ ^ 2) volume :=
    fun i ↦ by
      have hmem := (Lp.memLp (𝓕 (Complex.ofRealCLM.compLpL 2 volume
        (((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' hdu2).toLp
          (fun x ↦ fderiv ℝ u x (b i)))))).norm.integrable_sq
      refine hmem.congr ((fourier_ofReal_dirDeriv_contDiff_ae hu hu2 hdu2 (b i)).mono
        fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ]
  rw [memHomSobolev_iff]
  refine (integrable_finsetSum Finset.univ fun i _ ↦ hint_b i).congr (.of_forall fun ξ ↦ ?_)
  have hterm : ∀ i, ‖(2 * Real.pi * Complex.I * (inner ℝ ξ (b i) : ℂ)) *
      (𝓕 (Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u))) ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ‖inner ℝ ξ (b i)‖ ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u))) ξ‖ ^ 2 := fun i ↦ by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one, mul_pow,
      mul_pow]
  have hsum_sq : ∑ i, ‖inner ℝ ξ (b i)‖ ^ 2 = ‖ξ‖ ^ 2 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (b.sum_sq_norm_inner_right ξ)
    rw [real_inner_comm]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hsum_sq]
  rw [Nat.cast_one, mul_one, Real.rpow_two]
  ring

/-- First-order homogeneous energy identity: `‖Λ¹ u‖_{L²}² = ∑ i, ‖∂_{b i} u‖_{L²}²`. -/
theorem norm_homDerivOpReal_one_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hu2 : MemLp u 2 volume)
    (hdu2 : MemLp (fderiv ℝ u) 2 volume) :
    ‖homDerivOpReal 1 (memHomSobolev_one_of_contDiff hu hu2 hdu2)‖ ^ 2 =
      ∑ i : ι, ‖((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' hdu2).toLp
        (fun x ↦ fderiv ℝ u x (b i))‖ ^ 2 := by
  rw [norm_homDerivOpReal_eq,
    homSobolevNorm_sq_eq_integral (memHomSobolev_one_of_contDiff hu hu2 hdu2)]
  have hterm (i : ι) : ‖((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' hdu2).toLp
      (fun x ↦ fderiv ℝ u x (b i))‖ ^ 2 =
      ∫ ξ : E, (2 * Real.pi) ^ 2 * ‖inner ℝ ξ (b i)‖ ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u))) ξ‖ ^ 2 := by
    have hnorm : ‖((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' hdu2).toLp
        (fun x ↦ fderiv ℝ u x (b i))‖ =
        ‖Complex.ofRealCLM.compLpL 2 volume
          (((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' hdu2).toLp
            (fun x ↦ fderiv ℝ u x (b i)))‖ := by
      rw [Lp.norm_def, Lp.norm_def]; congr 1
      refine (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _) ?_).symm
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL
        (((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' hdu2).toLp
          (fun x ↦ fderiv ℝ u x (b i)))] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
    rw [hnorm, ← Lp.norm_fourier_eq,
      ← Lp.integral_norm_sq_eq_norm_sq (𝓕 (Complex.ofRealCLM.compLpL 2 volume
        (((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' hdu2).toLp
          (fun x ↦ fderiv ℝ u x (b i)))))]
    refine integral_congr_ae ?_
    filter_upwards [fourier_ofReal_dirDeriv_contDiff_ae hu hu2 hdu2 (b i)] with ξ hξ
    change ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume
      (((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' hdu2).toLp
        (fun x ↦ fderiv ℝ u x (b i)))) : Lp ℂ 2 volume) ξ‖ ^ 2 = _
    rw [hξ, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one, mul_pow,
      mul_pow]
  have hint (i : ι) : Integrable (fun ξ : E ↦
      (2 * Real.pi) ^ 2 * ‖inner ℝ ξ (b i)‖ ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u))) ξ‖ ^ 2) := by
    have hmem := (Lp.memLp (𝓕 (Complex.ofRealCLM.compLpL 2 volume
      (((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' hdu2).toLp
        (fun x ↦ fderiv ℝ u x (b i)))))).norm.integrable_sq
    refine hmem.congr ((fourier_ofReal_dirDeriv_contDiff_ae hu hu2 hdu2 (b i)).mono
      fun ξ hξ ↦ ?_)
    dsimp only
    change ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume
      (((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' hdu2).toLp
        (fun x ↦ fderiv ℝ u x (b i)))) : Lp ℂ 2 volume) ξ‖ ^ 2 = _
    rw [hξ, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one, mul_pow,
      mul_pow]
  simp_rw [hterm, ← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have hsum_sq : ∑ i : ι, ‖inner ℝ ξ (b i)‖ ^ 2 = ‖ξ‖ ^ 2 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (b.sum_sq_norm_inner_right ξ)
    rw [real_inner_comm]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_sq]
  rw [Nat.cast_one, mul_one, Real.rpow_two]
  ring

private lemma memLp_two_of_le_mul_enorm {F G : Type*} [TopologicalSpace F] [ENorm F]
    [TopologicalSpace G] [ENorm G] {f : E → F} {g : E → G} {c : ℝ≥0}
    (hg : MemLp g 2 volume) (hf : AEStronglyMeasurable f volume)
    (hfg : ∀ x : E, ‖f x‖ₑ ≤ c * ‖g x‖ₑ) : MemLp f 2 volume := by
  have hlt : eLpNorm' g 2 volume < (∞ : ℝ≥0∞) := by
    have h := hg.eLpNorm_lt_top
    rwa [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at h
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hf, ENNReal.toReal_ofNat]
  calc eLpNorm' f 2 volume
      = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := eLpNorm'_eq_lintegral_eNorm _ _ _
    _ ≤ (∫⁻ x, ((c : ℝ≥0∞) * ‖g x‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hfg x)
          (by norm_num)) (by norm_num)
    _ = (∫⁻ x, (c : ℝ≥0∞) ^ (2 : ℝ) * ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        congr 1; refine lintegral_congr fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ((c : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)]
    _ = (c : ℝ≥0∞) * (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num
    _ = (c : ℝ≥0∞) * eLpNorm' g 2 volume := by rw [eLpNorm'_eq_lintegral_eNorm]
    _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.coe_lt_top hlt

private lemma memLp_fderiv_apply_apply_of_memLp_d2 {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hd2u2 : MemLp (fderiv ℝ (fderiv ℝ u)) 2 volume) (v w : E) :
    MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v) 2 volume := by
  have hfun : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y w) x v) =
      fun x ↦ fderiv ℝ (fderiv ℝ u) x v w := by
    ext x
    have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hclm := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
    rw [hclm]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add]
  rw [hfun]
  have hcont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ u) x v w) :=
    (((hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const
  refine memLp_two_of_le_mul_enorm (c := ‖v‖₊ * ‖w‖₊) hd2u2 hcont.aestronglyMeasurable fun x ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  calc ‖fderiv ℝ (fderiv ℝ u) x v w‖
      ≤ ‖fderiv ℝ (fderiv ℝ u) x v‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖ * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖v‖ * ‖w‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ := by ring

private lemma ae_eq_fourier_laplacian {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu2 : MemLp u 2 volume) (hdu2 : MemLp (fderiv ℝ u) 2 volume)
    (hd2u2 : MemLp (fderiv ℝ (fderiv ℝ u)) 2 volume) (hΔ2 : MemLp (Δ u) 2 volume) :
    (⇑(𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (hΔ2.toLp (Δ u))) : Lp ℂ 2 volume) :
        E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) •
        (𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (hu2.toLp u)) : Lp ℂ 2 volume) ξ := by
  let b := stdOrthonormalBasis ℝ E
  have hΔ_eq : ∀ x : E, Δ u x =
      ∑ k : Fin (Module.finrank ℝ E), fderiv ℝ (fun y ↦ fderiv ℝ u y (b k)) x (b k) := fun x ↦
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
  have hd1_cd : ∀ k, ContDiff ℝ 1 (fun y ↦ fderiv ℝ u y (b k)) := fun k ↦
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hd1_2 : ∀ k, MemLp (fun y ↦ fderiv ℝ u y (b k)) 2 volume := fun k ↦
    (ContinuousLinearMap.apply ℝ ℝ (b k)).comp_memLp' hdu2
  have hd1_fd2 : ∀ k, MemLp (fderiv ℝ (fun y ↦ fderiv ℝ u y (b k))) 2 volume := fun k ↦ by
    have hbd : ∀ x : E, ‖fderiv ℝ (fun y ↦ fderiv ℝ u y (b k)) x‖ ≤
        ‖b k‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ := fun x ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
        (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
      have hclm := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (b k) x)).fderiv
      have h1 : fderiv ℝ (fun y ↦ fderiv ℝ u y (b k)) x v = fderiv ℝ (fderiv ℝ u) x v (b k) := by
        rw [hclm]
        simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          zero_apply, map_zero, zero_add]
      rw [h1]
      calc ‖fderiv ℝ (fderiv ℝ u) x v (b k)‖
          ≤ ‖fderiv ℝ (fderiv ℝ u) x v‖ * ‖b k‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖ * ‖v‖) * ‖b k‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = (‖b k‖ * ‖fderiv ℝ (fderiv ℝ u) x‖) * ‖v‖ := by ring
    refine memLp_two_of_le_mul_enorm (c := ‖b k‖₊) hd2u2
      (((hd1_cd k).continuous_fderiv one_ne_zero).aestronglyMeasurable) fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hbd x)
  have hk2 : ∀ k, MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (b k)) x (b k)) 2 volume :=
    fun k ↦ memLp_fderiv_apply_apply_of_memLp_d2 hu hd2u2 (b k) (b k)
  have hsum_Lp : Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u)) =
      ∑ k : Fin (Module.finrank ℝ E),
        Complex.ofRealCLM.compLpL 2 volume ((hk2 k).toLp _) := by
    apply Lp.ext
    have hfin := eventually_all.mpr fun k : Fin (Module.finrank ℝ E) ↦
      (Complex.ofRealCLM.coeFn_compLpL ((hk2 k).toLp _)).trans
        (by filter_upwards [(hk2 k).coeFn_toLp] with x hx; rw [hx])
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (hΔ2.toLp (Δ u)), hΔ2.coeFn_toLp,
      Lp.coeFn_finsetSum Finset.univ
        (fun k ↦ Complex.ofRealCLM.compLpL 2 volume ((hk2 k).toLp _)), hfin] with x h1 h2 h3 h4
    rw [h1, h2, h3, Finset.sum_apply]
    simp_rw [h4, Complex.ofRealCLM_apply]
    rw [← Complex.ofReal_sum, hΔ_eq x]
  have hF_sum : (𝓕 (Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u))) : Lp ℂ 2 volume) =
      ∑ k : Fin (Module.finrank ℝ E),
        (𝓕 (Complex.ofRealCLM.compLpL 2 volume ((hk2 k).toLp _)) : Lp ℂ 2 volume) := by
    rw [hsum_Lp]
    exact map_sum (Lp.fourierTransformₗᵢ E ℂ) _ _
  have hfk : ∀ k, (⇑(𝓕 (Complex.ofRealCLM.compLpL 2 volume ((hk2 k).toLp _)) : Lp ℂ 2 volume) :
        E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (2 * Real.pi * Complex.I * (inner ℝ ξ (b k) : ℂ)) *
        ((2 * Real.pi * Complex.I * (inner ℝ ξ (b k) : ℂ)) *
          (𝓕 (Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u))) ξ) := fun k ↦ by
    have h1 := fourier_ofReal_dirDeriv_contDiff_ae (hd1_cd k) (hd1_2 k) (hd1_fd2 k) (b k)
    have h2 := fourier_ofReal_dirDeriv_contDiff_ae (hu.of_le one_le_two) hu2 hdu2 (b k)
    have hLp_eq : ((ContinuousLinearMap.apply ℝ ℝ (b k)).comp_memLp' (hd1_fd2 k)).toLp
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (b k)) x (b k)) = (hk2 k).toLp _ := by
      apply Lp.ext
      filter_upwards [((ContinuousLinearMap.apply ℝ ℝ (b k)).comp_memLp' (hd1_fd2 k)).coeFn_toLp,
        (hk2 k).coeFn_toLp] with x a b
      exact a.trans b.symm
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    rw [hLp_eq] at hξ1
    exact hξ1.trans (congrArg (_ * ·) hξ2)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun k ↦ (𝓕 (Complex.ofRealCLM.compLpL 2 volume ((hk2 k).toLp _)) : Lp ℂ 2 volume)),
    eventually_all.mpr hfk] with ξ hξ hfk'
  rw [hF_sum, hξ, Finset.sum_apply]
  simp_rw [hfk']
  have hsum_sq : ∑ k : Fin (Module.finrank ℝ E), (inner ℝ ξ (b k) : ℂ) ^ 2 = (‖ξ‖ ^ 2 : ℝ) := by
    simp_rw [← Complex.ofReal_pow]
    rw [← Complex.ofReal_sum]
    congr 1
    simpa only [real_inner_comm] using b.sum_sq_inner_right ξ
  calc ∑ k : Fin (Module.finrank ℝ E), (2 * ↑Real.pi * Complex.I * (inner ℝ ξ (b k) : ℂ)) *
          ((2 * ↑Real.pi * Complex.I * (inner ℝ ξ (b k) : ℂ)) *
            (𝓕 (Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u))) ξ)
      = (4 * (Real.pi : ℂ) ^ 2 * (Complex.I ^ 2) *
          ∑ k : Fin (Module.finrank ℝ E), (inner ℝ ξ (b k) : ℂ) ^ 2) *
          (𝓕 (Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u))) ξ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) •
          (𝓕 (Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u))) ξ := by
        rw [Complex.I_sq, hsum_sq, smul_eq_mul]
        push_cast; ring

/-- Second-order homogeneous Sobolev membership for `u ∈ C²(E, ℝ)` with `u, D u, D² u ∈ L²(E)`. -/
theorem memHomSobolev_two_of_contDiff {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu2 : MemLp u 2 volume) (hdu2 : MemLp (fderiv ℝ u) 2 volume)
    (hd2u2 : MemLp (fderiv ℝ (fderiv ℝ u)) 2 volume) :
    MemHomSobolev ((2 : ℕ) : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (hu2.toLp u)) := by
  let b := stdOrthonormalBasis ℝ E
  have hΔ2 : MemLp (Δ u) 2 volume := by
    have hsum : Δ u = ∑ k : Fin (Module.finrank ℝ E),
        fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (b k)) x (b k) := by
      ext x
      simpa only [Finset.sum_apply] using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    rw [hsum]
    exact memLp_finsetSum' _ fun k _ ↦ memLp_fderiv_apply_apply_of_memLp_d2 hu hd2u2 (b k) (b k)
  rw [memHomSobolev_iff]
  have hint : Integrable (fun ξ : E ↦
      ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u))) : Lp ℂ 2 volume) ξ‖ ^ 2) :=
    (Lp.memLp _).norm.integrable_sq
  refine hint.congr ((ae_eq_fourier_laplacian hu hu2 hdu2 hd2u2 hΔ2).mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, norm_smul, _root_.norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow,
    ← pow_mul]
  norm_num

/-- In `L²(E, ℝ)`, `homDerivOpReal 2 u = -(Δ u)` for `u ∈ C²(E, ℝ)` with `u, Du, D²u ∈ L²`. -/
theorem homDerivOpReal_two_eq_neg_laplacian {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu2 : MemLp u 2 volume) (hdu2 : MemLp (fderiv ℝ u) 2 volume)
    (hd2u2 : MemLp (fderiv ℝ (fderiv ℝ u)) 2 volume) (hΔ2 : MemLp (Δ u) 2 volume) :
    homDerivOpReal 2 (memHomSobolev_two_of_contDiff hu hu2 hdu2 hd2u2) = -(hΔ2.toLp (Δ u)) := by
  have hC_eq : Complex.ofRealCLM.compLpL 2 volume
      (homDerivOpReal 2 (memHomSobolev_two_of_contDiff hu hu2 hdu2 hd2u2)) =
      -(Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u))) := by
    apply (Lp.fourierTransformₗᵢ E ℂ).injective
    change (𝓕 (Complex.ofRealCLM.compLpL 2 volume
      (homDerivOpReal 2 (memHomSobolev_two_of_contDiff hu hu2 hdu2 hd2u2))) : Lp ℂ 2 volume) =
      𝓕 (-(Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u))))
    apply Lp.ext
    have hFneg : (𝓕 (-(Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u)))) : Lp ℂ 2 volume) =
        -𝓕 (Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u))) :=
      map_neg (Lp.fourierTransformₗᵢ E ℂ) _
    rw [ofReal_homDerivOpReal, hFneg]
    filter_upwards [fourier_homDerivOp_ae 2 (memHomSobolev_two_of_contDiff hu hu2 hdu2 hd2u2),
      Lp.coeFn_neg (𝓕 (Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u)))),
      ae_eq_fourier_laplacian hu hu2 hdu2 hd2u2 hΔ2] with ξ hL hneg hΔ
    rw [hL, hneg, Pi.neg_apply, hΔ, ← neg_smul, neg_neg]
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL
      (homDerivOpReal 2 (memHomSobolev_two_of_contDiff hu hu2 hdu2 hd2u2)),
    Complex.ofRealCLM.coeFn_compLpL (hΔ2.toLp (Δ u)),
    Lp.coeFn_neg (hΔ2.toLp (Δ u)),
    show (Complex.ofRealCLM.compLpL 2 volume
        (homDerivOpReal 2 (memHomSobolev_two_of_contDiff hu hu2 hdu2 hd2u2)) : E → ℂ) =ᵐ[volume]
      fun x ↦ -((Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u)) : E → ℂ) x) from by
      rw [hC_eq]
      filter_upwards [Lp.coeFn_neg (Complex.ofRealCLM.compLpL 2 volume (hΔ2.toLp (Δ u)))]
        with x hx
      exact hx] with x h1 h2 h3 h4
  have heq : ((homDerivOpReal 2 (memHomSobolev_two_of_contDiff hu hu2 hdu2 hd2u2) : E → ℝ) x : ℂ) =
      (((-hΔ2.toLp (Δ u) : Lp ℝ 2 volume) : E → ℝ) x : ℂ) := by
    have := h1.symm.trans h4
    rw [h2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, ← Complex.ofReal_neg] at this
    rw [h3]
    exact this
  exact Complex.ofReal_injective heq

/-- Second-order homogeneous energy identity: `‖Λ² u‖_{L²}² = ‖Δ u‖_{L²}²`. -/
theorem norm_homDerivOpReal_two_sq {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu2 : MemLp u 2 volume) (hdu2 : MemLp (fderiv ℝ u) 2 volume)
    (hd2u2 : MemLp (fderiv ℝ (fderiv ℝ u)) 2 volume) (hΔ2 : MemLp (Δ u) 2 volume) :
    ‖homDerivOpReal 2 (memHomSobolev_two_of_contDiff hu hu2 hdu2 hd2u2)‖ ^ 2 =
      ‖hΔ2.toLp (Δ u)‖ ^ 2 := by
  rw [homDerivOpReal_two_eq_neg_laplacian hu hu2 hdu2 hd2u2 hΔ2, norm_neg]

/-- Laplacian inner product identity:
`⟪Δ u, Λ^{2k} v⟫_{L²} = -⟪Λ^{k+1} u, Λ^{k+1} v⟫_{L²}`. -/
theorem inner_laplacian_homDerivOpReal_two_mul {k : ℕ} {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu2 : MemLp u 2 volume) (hdu2 : MemLp (fderiv ℝ u) 2 volume)
    (hd2u2 : MemLp (fderiv ℝ (fderiv ℝ u)) 2 volume) (hΔ2 : MemLp (Δ u) 2 volume)
    (hu_k1 : MemHomSobolev ((k + 1 : ℕ) : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (hu2.toLp u)))
    {v : Lp ℝ 2 (volume : Measure E)}
    (hv2k : MemHomSobolev ((2 * k : ℕ) : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) v))
    (hv_k1 : MemHomSobolev ((k + 1 : ℕ) : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) v)) :
    ⟪hΔ2.toLp (Δ u), homDerivOpReal (2 * k) hv2k⟫_ℝ =
      -⟪homDerivOpReal (k + 1) hu_k1, homDerivOpReal (k + 1) hv_k1⟫_ℝ := by
  have hu2_eq : hΔ2.toLp (Δ u) =
      -homDerivOpReal 2 (memHomSobolev_two_of_contDiff hu hu2 hdu2 hd2u2) := by
    rw [homDerivOpReal_two_eq_neg_laplacian hu hu2 hdu2 hd2u2 hΔ2, neg_neg]
  rw [hu2_eq, inner_neg_left]
  congr 1
  apply Complex.ofReal_injective
  rw [← inner_ofReal_compLpL, ← inner_ofReal_compLpL,
    ofReal_homDerivOpReal, ofReal_homDerivOpReal, ofReal_homDerivOpReal, ofReal_homDerivOpReal,
    ← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq (homDerivOp (k + 1) hu_k1),
    L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_homDerivOp_ae 2 (memHomSobolev_two_of_contDiff hu hu2 hdu2 hd2u2),
    fourier_homDerivOp_ae (2 * k) hv2k, fourier_homDerivOp_ae (k + 1) hu_k1,
    fourier_homDerivOp_ae (k + 1) hv_k1] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal, ← mul_assoc]
  congr 1
  norm_cast
  rw [← pow_add, ← pow_add, show 2 + 2 * k = (k + 1) + (k + 1) by ring]

/-- Divergence pairing estimate against `Λ^{2k} v` (for `k : ℕ`):
`|∫ (∑ i, ∂_{b i} F_i) · Λ^{2k} v| ≤ (∑ i, ‖Λ^k F_i‖²)^{1/2} · ‖Λ^{k+1} v‖`. -/
theorem abs_integral_div_mul_homDerivOpReal_two_mul_le {k : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {F : ι → E → ℝ} (hF_cd : ∀ i, ContDiff ℝ 1 (F i))
    (hF2 : ∀ i, MemLp (F i) 2 volume) (hdF2 : ∀ i, MemLp (fderiv ℝ (F i)) 2 volume)
    (hF_k : ∀ i, MemHomSobolev (k : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) ((hF2 i).toLp (F i))))
    {v : Lp ℝ 2 (volume : Measure E)}
    (hv2k : MemHomSobolev ((2 * k : ℕ) : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) v))
    (hv_k1 : MemHomSobolev ((k + 1 : ℕ) : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) v)) :
    |∫ x : E, (∑ i : ι, fderiv ℝ (F i) x (b i)) * (homDerivOpReal (2 * k) hv2k : E → ℝ) x| ≤
      (∑ i : ι, ‖homDerivOpReal k (hF_k i)‖ ^ 2) ^ (1 / 2 : ℝ) *
        ‖homDerivOpReal (k + 1) hv_k1‖ := by
  have hdiv_mem : MemLp (fun x : E ↦ ∑ i : ι, fderiv ℝ (F i) x (b i)) 2 volume :=
    memLp_finsetSum Finset.univ fun i _ ↦
      (ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' (hdF2 i)
  have hint_eq : ∫ x : E, (∑ i : ι, fderiv ℝ (F i) x (b i)) *
        (homDerivOpReal (2 * k) hv2k : E → ℝ) x =
      ⟪hdiv_mem.toLp _, homDerivOpReal (2 * k) hv2k⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hdiv_mem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hdFi : ∀ i : ι, MemLp (fun x : E ↦ fderiv ℝ (F i) x (b i)) 2 volume := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' (hdF2 i)
  have hdiv_sum : hdiv_mem.toLp _ = ∑ i : ι, (hdFi i).toLp _ := by
    apply Lp.ext
    have hfin := eventually_all.mpr fun i : ι ↦ (hdFi i).coeFn_toLp
    filter_upwards [hdiv_mem.coeFn_toLp,
      Lp.coeFn_finsetSum Finset.univ (fun i : ι ↦ (hdFi i).toLp _), hfin] with x h1 h2 h3
    rw [h1, h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (h3 i).symm
  have hv_k : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) v) :=
    hv_k1.of_le_nat (Nat.le_succ k)
  let G : ι → E → ℂ := fun i ξ ↦
    (-(2 * Real.pi * Complex.I * (inner ℝ ξ (b i) : ℂ))) *
      (𝓕 (Complex.ofRealCLM.compLpL 2 volume (homDerivOpReal k hv_k))) ξ
  have hG_mem : ∀ i : ι, MemLp (G i) 2 volume := fun i ↦ by
    have hG_meas : AEStronglyMeasurable (G i) volume := by
      have hc : Continuous (fun ξ : E ↦ -(2 * Real.pi * Complex.I * (inner ℝ ξ (b i) : ℂ))) := by
        fun_prop
      exact hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    have hG_sq : Integrable (fun ξ : E ↦ ‖G i ξ‖ ^ 2) volume := by
      have hdom : ∀ ξ : E, ‖G i ξ‖ ^ 2 ≤
          (2 * Real.pi * ‖ξ‖) ^ 2 *
            ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume (homDerivOpReal k hv_k)) : Lp ℂ 2 volume) ξ‖ ^
              2 := fun ξ ↦ by
        dsimp only [G]
        simp only [norm_mul, _root_.norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
          Real.norm_of_nonneg Real.pi_pos.le, mul_one, mul_pow]
        have hbi_sq : ‖inner ℝ ξ (b i)‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
          have hcs_i : |inner ℝ ξ (b i)| ≤ ‖ξ‖ := by
            simpa [b.orthonormal.1 i] using abs_real_inner_le_norm ξ (b i)
          simpa only [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs_i 2
        gcongr
      have hint_dom : Integrable (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ 2 *
          ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume (homDerivOpReal k hv_k)) : Lp ℂ 2 volume) ξ‖ ^
            2) volume := by
        have hv_sq := (memHomSobolev_iff.1 hv_k1)
        refine hv_sq.congr ?_
        filter_upwards [fourier_ofReal_homDerivOpReal_ae k hv_k] with ξ hξ
        rw [hξ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) k)]
        rw [show (2 : ℝ) * ((k + 1 : ℕ) : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        ring
      exact hint_dom.mono' (hG_meas.norm.pow 2) (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom ξ)
    exact (memLp_two_iff_integrable_sq_norm hG_meas).2 hG_sq
  have hterm : ∀ i : ι, |⟪(hdFi i).toLp _, homDerivOpReal (2 * k) hv2k⟫_ℝ| ≤
      ‖homDerivOpReal k (hF_k i)‖ * ‖(hG_mem i).toLp (G i)‖ := fun i ↦ by
    have hC : (⟪(hdFi i).toLp _, homDerivOpReal (2 * k) hv2k⟫_ℝ : ℂ) =
        ⟪𝓕 (Complex.ofRealCLM.compLpL 2 volume (homDerivOpReal k (hF_k i))),
          (hG_mem i).toLp (G i)⟫_ℂ := by
      rw [← inner_ofReal_compLpL, ← Lp.inner_fourier_eq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      have hLp_eq : ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' (hdF2 i)).toLp
          (fun x ↦ fderiv ℝ (F i) x (b i)) = (hdFi i).toLp _ := by
        apply Lp.ext
        filter_upwards [((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' (hdF2 i)).coeFn_toLp,
          (hdFi i).coeFn_toLp] with x a b
        exact a.trans b.symm
      filter_upwards [fourier_ofReal_dirDeriv_contDiff_ae (hF_cd i) (hF2 i) (hdF2 i) (b i),
        fourier_ofReal_homDerivOpReal_ae (2 * k) hv2k,
        fourier_ofReal_homDerivOpReal_ae k (hF_k i),
        fourier_ofReal_homDerivOpReal_ae k hv_k,
        (hG_mem i).coeFn_toLp] with ξ h1 h2 h3 h4 h5
      rw [hLp_eq] at h1
      rw [h1, h2, h5, RCLike.inner_apply, RCLike.inner_apply, h3]
      dsimp only [G]
      rw [h4]
      simp only [smul_eq_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      have hpow : (2 * Real.pi * ‖ξ‖) ^ (2 * k) =
          (2 * Real.pi * ‖ξ‖) ^ k * (2 * Real.pi * ‖ξ‖) ^ k := by
        rw [two_mul k, pow_add]
      rw [hpow]
      push_cast
      ring
    have habs : |⟪(hdFi i).toLp _, homDerivOpReal (2 * k) hv2k⟫_ℝ| =
        ‖(⟪(hdFi i).toLp _, homDerivOpReal (2 * k) hv2k⟫_ℝ : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [habs, hC]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    congr 1
    rw [Lp.norm_fourier_eq, Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (homDerivOpReal k (hF_k i))] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  have hG_sum_sq : ∑ i : ι, ‖(hG_mem i).toLp (G i)‖ ^ 2 = ‖homDerivOpReal (k + 1) hv_k1‖ ^ 2 := by
    have hnorm_G : ∀ i : ι, ‖(hG_mem i).toLp (G i)‖ ^ 2 =
        ∫ ξ : E, (2 * Real.pi) ^ 2 * ‖inner ℝ ξ (b i)‖ ^ 2 *
          ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume (homDerivOpReal k hv_k))) ξ‖ ^ 2 := fun i ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq ((hG_mem i).toLp (G i))]
      refine integral_congr_ae ?_
      filter_upwards [(hG_mem i).coeFn_toLp] with ξ hξ
      rw [hξ]
      dsimp only [G]
      simp only [norm_mul, _root_.norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_of_nonneg Real.pi_pos.le, mul_one, mul_pow]
    have hint_G : ∀ i : ι, Integrable (fun ξ : E ↦ (2 * Real.pi) ^ 2 * ‖inner ℝ ξ (b i)‖ ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume (homDerivOpReal k hv_k))) ξ‖ ^ 2) := fun i ↦ by
      have hsq := (Lp.memLp ((hG_mem i).toLp (G i))).norm.integrable_sq
      refine hsq.congr ((hG_mem i).coeFn_toLp.mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ]
      dsimp only [G]
      simp only [norm_mul, _root_.norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_of_nonneg Real.pi_pos.le, mul_one, mul_pow]
    simp_rw [hnorm_G, ← integral_finsetSum Finset.univ fun i _ ↦ hint_G i]
    have hv_norm : ‖homDerivOpReal (k + 1) hv_k1‖ ^ 2 =
        ‖homDerivOp (k + 1) hv_k1‖ ^ 2 := by
      rw [norm_homDerivOpReal_eq, norm_homDerivOp_eq]
    rw [hv_norm, norm_homDerivOp_succ_sq_eq_integral k hv_k1 hv_k]
    have hF_eq : (𝓕 (homDerivOp k hv_k) : Lp ℂ 2 volume) =
        𝓕 (Complex.ofRealCLM.compLpL 2 volume (homDerivOpReal k hv_k)) := by
      rw [ofReal_homDerivOpReal]
    rw [hF_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hsum_sq : ∑ i : ι, ‖inner ℝ ξ (b i)‖ ^ 2 = ‖ξ‖ ^ 2 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (b.sum_sq_norm_inner_right ξ)
      rw [real_inner_comm]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_sq]
    ring
  calc |∫ x : E, (∑ i : ι, fderiv ℝ (F i) x (b i)) * (homDerivOpReal (2 * k) hv2k : E → ℝ) x|
      = |∑ i : ι, ⟪(hdFi i).toLp _, homDerivOpReal (2 * k) hv2k⟫_ℝ| := by
        rw [hint_eq, hdiv_sum, sum_inner]
    _ ≤ ∑ i : ι, |⟪(hdFi i).toLp _, homDerivOpReal (2 * k) hv2k⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ‖homDerivOpReal k (hF_k i)‖ * ‖(hG_mem i).toLp (G i)‖ :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ (∑ i : ι, ‖homDerivOpReal k (hF_k i)‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∑ i : ι, ‖(hG_mem i).toLp (G i)‖ ^ 2) ^ (1 / 2 : ℝ) := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i ↦ ‖homDerivOpReal k (hF_k i)‖) (fun i ↦ ‖(hG_mem i).toLp (G i)‖)
        simpa only [Real.sqrt_eq_rpow] using hcs
    _ = (∑ i : ι, ‖homDerivOpReal k (hF_k i)‖ ^ 2) ^ (1 / 2 : ℝ) *
          ‖homDerivOpReal (k + 1) hv_k1‖ := by
        rw [hG_sum_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
        norm_num

/-- Positive-order divergence pairing estimate (`k ≥ 1`):
`|∫ div F · Λ^{2k} v| ≤ ‖Λ^{k-1} (div F)‖_{L²} · ‖Λ^{k+1} v‖_{L²}`. -/
theorem abs_integral_div_mul_homDerivOpReal_two_mul_le_of_pos {k : ℕ} (hk : 1 ≤ k)
    {divF : E → ℝ} (hdiv2 : MemLp divF 2 volume)
    (hdiv_k1 : MemHomSobolev ((k - 1 : ℕ) : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (hdiv2.toLp divF)))
    {v : Lp ℝ 2 (volume : Measure E)}
    (hv2k : MemHomSobolev ((2 * k : ℕ) : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) v))
    (hv_k1 : MemHomSobolev ((k + 1 : ℕ) : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) v)) :
    |∫ x : E, divF x * (homDerivOpReal (2 * k) hv2k : E → ℝ) x| ≤
      ‖homDerivOpReal (k - 1) hdiv_k1‖ * ‖homDerivOpReal (k + 1) hv_k1‖ := by
  have hint_eq : ∫ x : E, divF x * (homDerivOpReal (2 * k) hv2k : E → ℝ) x =
      ⟪hdiv2.toLp divF, homDerivOpReal (2 * k) hv2k⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hdiv2.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hzero : MemHomSobolev ((0 : ℕ) : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (hdiv2.toLp divF)) := by
    simpa only [Nat.cast_zero] using
      memHomSobolev_zero_order (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (hdiv2.toLp divF))
  have hinner_eq : ⟪hdiv2.toLp divF, homDerivOpReal (2 * k) hv2k⟫_ℝ =
      ⟪homDerivOpReal (k - 1) hdiv_k1, homDerivOpReal (k + 1) hv_k1⟫_ℝ := by
    apply Complex.ofReal_injective
    rw [← inner_ofReal_compLpL, ← inner_ofReal_compLpL, ofReal_homDerivOpReal,
      ofReal_homDerivOpReal, ofReal_homDerivOpReal]
    have h0_eq : homDerivOp 0 hzero = Complex.ofRealCLM.compLpL 2 volume (hdiv2.toLp divF) :=
      homDerivOp_zero hzero
    conv_lhs => rw [← h0_eq]
    rw [← Lp.inner_fourier_eq (homDerivOp 0 hzero),
      ← Lp.inner_fourier_eq (homDerivOp (k - 1) hdiv_k1), L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [fourier_homDerivOp_ae 0 hzero, fourier_homDerivOp_ae (2 * k) hv2k,
      fourier_homDerivOp_ae (k - 1) hdiv_k1, fourier_homDerivOp_ae (k + 1) hv_k1]
      with ξ h1 h2 h3 h4
    rw [h1, h2, h3, h4, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, ← mul_assoc]
    congr 1
    norm_cast
    rw [← pow_add, ← pow_add, show 0 + 2 * k = (k - 1) + (k + 1) by omega]
  rw [hint_eq, hinner_eq]
  exact abs_real_inner_le_norm _ _

private lemma ae_eq_fourier_div {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {F : ι → E → ℝ} (hF_cd : ∀ i, ContDiff ℝ 1 (F i)) (hF2 : ∀ i, MemLp (F i) 2 volume)
    (hdF2 : ∀ i, MemLp (fderiv ℝ (F i)) 2 volume)
    (hdiv2 : MemLp (fun x : E ↦ ∑ i : ι, fderiv ℝ (F i) x (b i)) 2 volume) :
    (⇑(𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E)
        (hdiv2.toLp (fun x : E ↦ ∑ i : ι, fderiv ℝ (F i) x (b i)))) : Lp ℂ 2 volume) :
        E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ∑ i : ι, (2 * Real.pi * Complex.I * (inner ℝ ξ (b i) : ℂ)) *
        (𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E) ((hF2 i).toLp (F i))) :
          Lp ℂ 2 (volume : Measure E)) ξ := by
  have hdFi : ∀ i : ι, MemLp (fun x : E ↦ fderiv ℝ (F i) x (b i)) 2 volume := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' (hdF2 i)
  have hsum_Lp : Complex.ofRealCLM.compLpL 2 volume
        (hdiv2.toLp (fun x : E ↦ ∑ i : ι, fderiv ℝ (F i) x (b i))) =
      ∑ i : ι, Complex.ofRealCLM.compLpL 2 volume ((hdFi i).toLp _) := by
    apply Lp.ext
    have hfin := eventually_all.mpr fun i : ι ↦
      (Complex.ofRealCLM.coeFn_compLpL ((hdFi i).toLp _)).trans
        (by filter_upwards [(hdFi i).coeFn_toLp] with x hx; rw [hx])
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL
        (hdiv2.toLp (fun x : E ↦ ∑ i : ι, fderiv ℝ (F i) x (b i))), hdiv2.coeFn_toLp,
      Lp.coeFn_finsetSum Finset.univ
        (fun i ↦ Complex.ofRealCLM.compLpL 2 volume ((hdFi i).toLp _)), hfin] with x h1 h2 h3 h4
    rw [h1, h2, h3, Finset.sum_apply]
    simp_rw [h4, Complex.ofRealCLM_apply]
    rw [← Complex.ofReal_sum]
  have hF_sum : (𝓕 (Complex.ofRealCLM.compLpL 2 volume
        (hdiv2.toLp (fun x : E ↦ ∑ i : ι, fderiv ℝ (F i) x (b i)))) : Lp ℂ 2 volume) =
      ∑ i : ι, (𝓕 (Complex.ofRealCLM.compLpL 2 volume ((hdFi i).toLp _)) : Lp ℂ 2 volume) := by
    rw [hsum_Lp]
    exact map_sum (Lp.fourierTransformₗᵢ E ℂ) _ _
  have hfi : ∀ i : ι,
      (⇑(𝓕 (Complex.ofRealCLM.compLpL 2 volume ((hdFi i).toLp _)) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[
          volume]
        fun ξ : E ↦ (2 * Real.pi * Complex.I * (inner ℝ ξ (b i) : ℂ)) *
          (𝓕 (Complex.ofRealCLM.compLpL 2 volume ((hF2 i).toLp (F i)))) ξ := fun i ↦ by
    have h1 := fourier_ofReal_dirDeriv_contDiff_ae (hF_cd i) (hF2 i) (hdF2 i) (b i)
    have hLp_eq : ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' (hdF2 i)).toLp
        (fun x ↦ fderiv ℝ (F i) x (b i)) = (hdFi i).toLp _ := by
      apply Lp.ext
      filter_upwards [((ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' (hdF2 i)).coeFn_toLp,
        (hdFi i).coeFn_toLp] with x a b
      exact a.trans b.symm
    filter_upwards [h1] with ξ hξ1
    rw [hLp_eq] at hξ1
    exact hξ1
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i ↦ (𝓕 (Complex.ofRealCLM.compLpL 2 volume ((hdFi i).toLp _)) : Lp ℂ 2 volume)),
    eventually_all.mpr hfi] with ξ hξ hfi'
  rw [hF_sum, hξ, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hfi' i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_sum_fourier_div_sq_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (z : ι → ℂ) (ξ : E) :
    ‖∑ i : ι, (2 * Real.pi * Complex.I * (inner ℝ ξ (b i) : ℂ)) * z i‖ ^ 2 ≤
      (2 * Real.pi * ‖ξ‖) ^ 2 * ∑ i : ι, ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i : ι, (2 * Real.pi * Complex.I * (inner ℝ ξ (b i) : ℂ)) * z i‖ ≤
      ∑ i : ι, (2 * Real.pi * |inner ℝ ξ (b i)|) * ‖z i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
      mul_one]
  have hsum_nn : 0 ≤ ∑ i : ι, (2 * Real.pi * |inner ℝ ξ (b i)|) * ‖z i‖ :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (norm_nonneg _)
  have hsq : ‖∑ i : ι, (2 * Real.pi * Complex.I * (inner ℝ ξ (b i) : ℂ)) * z i‖ ^ 2 ≤
      (∑ i : ι, (2 * Real.pi * |inner ℝ ξ (b i)|) * ‖z i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2 : (∑ i : ι, (2 * Real.pi * |inner ℝ ξ (b i)|) * ‖z i‖) ^ 2 ≤
      (∑ i : ι, (2 * Real.pi * |inner ℝ ξ (b i)|) ^ 2) * ∑ i : ι, ‖z i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsum_sq : ∑ i : ι, (2 * Real.pi * |inner ℝ ξ (b i)|) ^ 2 = (2 * Real.pi * ‖ξ‖) ^ 2 := by
    have hsq_b : ∑ i : ι, |inner ℝ ξ (b i)| ^ 2 = ‖ξ‖ ^ 2 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (b.sum_sq_norm_inner_right ξ)
      rw [sq_abs, Real.norm_eq_abs, sq_abs, real_inner_comm]
    calc ∑ i : ι, (2 * Real.pi * |inner ℝ ξ (b i)|) ^ 2
        = (2 * Real.pi) ^ 2 * ∑ i : ι, |inner ℝ ξ (b i)| ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (2 * Real.pi * ‖ξ‖) ^ 2 := by rw [hsq_b]; ring
  exact hsq.trans (h2.trans_eq (by rw [hsum_sq]))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma weighted_norm_sum_fourier_div_sq_le {k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (z : ι → ℂ) (ξ : E) :
    (2 * Real.pi * ‖ξ‖) ^ (2 * ((k - 1 : ℕ) : ℝ)) *
        ‖∑ i : ι, (2 * Real.pi * Complex.I * (inner ℝ ξ (b i) : ℂ)) * z i‖ ^ 2 ≤
      ∑ i : ι, (2 * Real.pi * ‖ξ‖) ^ (2 * (k : ℝ)) * ‖z i‖ ^ 2 := by
  have hcs := norm_sum_fourier_div_sq_le b z ξ
  have hpow1 : (2 * Real.pi * ‖ξ‖) ^ (2 * ((k - 1 : ℕ) : ℝ)) =
      (2 * Real.pi * ‖ξ‖) ^ (2 * (k - 1)) := by
    rw [show (2 : ℝ) * ((k - 1 : ℕ) : ℝ) = ((2 * (k - 1) : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
  have hpow2 : (2 * Real.pi * ‖ξ‖) ^ (2 * (k : ℝ)) = (2 * Real.pi * ‖ξ‖) ^ (2 * k) := by
    rw [show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [hpow1]
  simp_rw [hpow2]
  calc (2 * Real.pi * ‖ξ‖) ^ (2 * (k - 1)) *
        ‖∑ i : ι, (2 * Real.pi * Complex.I * (inner ℝ ξ (b i) : ℂ)) * z i‖ ^ 2
      ≤ (2 * Real.pi * ‖ξ‖) ^ (2 * (k - 1)) *
          ((2 * Real.pi * ‖ξ‖) ^ 2 * ∑ i : ι, ‖z i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (pow_nonneg (by positivity) _)
    _ = ((2 * Real.pi * ‖ξ‖) ^ (2 * (k - 1)) * (2 * Real.pi * ‖ξ‖) ^ 2) * ∑ i : ι, ‖z i‖ ^ 2 :=
        (mul_assoc _ _ _).symm
    _ = (2 * Real.pi * ‖ξ‖) ^ (2 * k) * ∑ i : ι, ‖z i‖ ^ 2 := by
        rw [← pow_add, show 2 * (k - 1) + 2 = 2 * k by omega]
    _ = ∑ i : ι, (2 * Real.pi * ‖ξ‖) ^ (2 * k) * ‖z i‖ ^ 2 := Finset.mul_sum _ _ _

/-- For `k ≥ 1`, the divergence `∑ i, ∂_{b i} F_i` belongs to `\dot{H}^{k-1}(E)` whenever each
`F_i ∈ C¹(E, ℝ) ∩ \dot{H}^k(E)` with `fderiv ℝ (F i) ∈ L²`. -/
theorem memHomSobolev_div_of_ge_one {k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {F : ι → E → ℝ} (hF_cd : ∀ i, ContDiff ℝ 1 (F i))
    (hF2 : ∀ i, MemLp (F i) 2 volume) (hdF2 : ∀ i, MemLp (fderiv ℝ (F i)) 2 volume)
    (hF_k : ∀ i, MemHomSobolev (k : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) ((hF2 i).toLp (F i))))
    (hdiv2 : MemLp (fun x : E ↦ ∑ i : ι, fderiv ℝ (F i) x (b i)) 2 volume) :
    MemHomSobolev ((k - 1 : ℕ) : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E)
        (hdiv2.toLp (fun x : E ↦ ∑ i : ι, fderiv ℝ (F i) x (b i)))) := by
  rw [memHomSobolev_iff]
  have hint : Integrable (fun ξ : E ↦ ∑ i : ι, (2 * Real.pi * ‖ξ‖) ^ (2 * (k : ℝ)) *
      ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume ((hF2 i).toLp (F i))) : Lp ℂ 2 volume) ξ‖ ^ 2)
      volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ memHomSobolev_iff.1 (hF_k i)
  refine hint.mono' (AEStronglyMeasurable.mul
    ((continuous_const.mul continuous_norm).measurable.pow_const _).aestronglyMeasurable
    ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
  filter_upwards [ae_eq_fourier_div b hF_cd hF2 hdF2 hdiv2] with ξ hξ
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)), hξ]
  exact weighted_norm_sum_fourier_div_sq_le hk b
    (fun i ↦ (𝓕 (Complex.ofRealCLM.compLpL 2 volume ((hF2 i).toLp (F i)))) ξ) ξ

/-- Divergence energy bound for `k ≥ 1`:
`‖Λ^{k-1} (∑ i, ∂_{b i} F_i)‖_{L²}² ≤ ∑ i, ‖Λ^k F_i‖_{L²}²`. -/
theorem norm_homDerivOpReal_div_sq_le {k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {F : ι → E → ℝ} (hF_cd : ∀ i, ContDiff ℝ 1 (F i))
    (hF2 : ∀ i, MemLp (F i) 2 volume) (hdF2 : ∀ i, MemLp (fderiv ℝ (F i)) 2 volume)
    (hF_k : ∀ i, MemHomSobolev (k : ℝ)
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) ((hF2 i).toLp (F i))))
    (hdiv2 : MemLp (fun x : E ↦ ∑ i : ι, fderiv ℝ (F i) x (b i)) 2 volume) :
    ‖homDerivOpReal (k - 1)
        (memHomSobolev_div_of_ge_one hk b hF_cd hF2 hdF2 hF_k hdiv2)‖ ^ 2 ≤
      ∑ i : ι, ‖homDerivOpReal k (hF_k i)‖ ^ 2 := by
  rw [norm_homDerivOpReal_eq,
    homSobolevNorm_sq_eq_integral (memHomSobolev_div_of_ge_one hk b hF_cd hF2 hdF2 hF_k hdiv2)]
  simp_rw [norm_homDerivOpReal_eq, homSobolevNorm_sq_eq_integral (hF_k _)]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ memHomSobolev_iff.1 (hF_k i)]
  refine integral_mono_ae (memHomSobolev_iff.1 (memHomSobolev_div_of_ge_one hk b hF_cd hF2 hdF2
      hF_k hdiv2)) (integrable_finsetSum Finset.univ fun i _ ↦ memHomSobolev_iff.1 (hF_k i)) ?_
  filter_upwards [ae_eq_fourier_div b hF_cd hF2 hdF2 hdiv2] with ξ hξ
  rw [hξ]
  exact weighted_norm_sum_fourier_div_sq_le hk b
    (fun i ↦ (𝓕 (Complex.ofRealCLM.compLpL 2 volume ((hF2 i).toLp (F i)))) ξ) ξ

end LaplacianDiv

end MeasureTheory.Lp
