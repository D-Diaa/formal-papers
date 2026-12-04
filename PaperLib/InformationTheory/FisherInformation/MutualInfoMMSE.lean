/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.FisherInformation.StamInequality
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Scalar Additive Gaussian Mutual Information and the I–MMSE Identity

This module establishes the scalar real-valued additive white Gaussian noise (AWGN) mutual
information–minimum mean-square error (I–MMSE) identity of Guo, Shamai, and Verdú (2005) on top
of `InformationTheory.diffEntropy`, `InformationTheory.gaussianMMSE`, and
`InformationTheory.channelMutualInfo`.

Given a Borel probability measure `P₀` on `ℝ` with finite second moment (`MemLp id 2 P₀`) and
signal-to-noise ratio `snr > 0`, the AWGN channel $Y = \sqrt{\mathrm{snr}}\, X + N$ with
$X \sim P_0$ independent of $N \sim \mathcal{N}(0, 1)$ has mutual information
\[
  I_{P_0}(\mathrm{snr}) = h\!\left(P_0 * \mathcal{N}(0, \mathrm{snr}^{-1})\right)
    - \frac{1}{2} \log\!\left(2\pi e\,\mathrm{snr}^{-1}\right),
\]
is continuously differentiable on $(0, \infty)$ with derivative
\[
  \frac{\mathrm{d}}{\mathrm{d}\,\mathrm{snr}} I_{P_0}(\mathrm{snr})
    = \frac{1}{2}\,\mathrm{MMSE}(P_0, \mathrm{snr}^{-1}),
\]
and vanishes at $\mathrm{snr} = 0$ (both pointwise and in the limit $\mathrm{snr} \to 0^+$),
yielding the integral representation
$I_{P_0}(\mathrm{snr}) = \frac{1}{2} \int_0^{\mathrm{snr}} \mathrm{MMSE}(P_0, u^{-1})\,\mathrm{d}u$.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `InformationTheory.awgnScalarKernel`: scalar AWGN Markov kernel
  $x \mapsto \mathcal{N}(\sqrt{\mathrm{snr}}\, x, 1)$.
* `InformationTheory.awgnMutualInfo`: real-valued AWGN channel mutual information in nats.

## Main results

* `InformationTheory.awgnMutualInfo_eq_mutualInfoRV`: bridge between `awgnMutualInfo` and
  `InformationTheory.mutualInfoRV`.
* `InformationTheory.awgnMutualInfo_eq_sub_diffEntropy`: differential-entropy representation
  $I_{P_0}(\mathrm{snr}) = h(P_0 * \mathcal{N}(0, \mathrm{snr}^{-1})) -
  \frac{1}{2}\log(2\pi e\,\mathrm{snr}^{-1})$ for $\mathrm{snr} > 0$.
* `InformationTheory.hasDerivAt_awgnMutualInfo`: Guo–Shamai–Verdú I–MMSE derivative identity
  $\frac{\mathrm{d}}{\mathrm{d}\,\mathrm{snr}} I_{P_0}(\mathrm{snr}) =
  \frac{1}{2}\,\mathrm{gaussianMMSE}(P_0, \mathrm{snr}^{-1})$.
* `InformationTheory.tendsto_awgnMutualInfo_nhdsWithin_zero`: zero-SNR right continuity.
* `InformationTheory.awgnMutualInfo_eq_intervalIntegral_gaussianMMSE`: integral I–MMSE formula on
  $[0, \mathrm{snr}]$.
* `InformationTheory.awgnMutualInfo_dirac`, `InformationTheory.awgnMutualInfo_gaussianReal`: exact
  closed-form evaluations for deterministic and Gaussian inputs.

## References

* [D. Guo, S. Shamai, and S. Verdú, *Mutual information and minimum mean-square error in Gaussian
  channels*][guo_shamai_verdu_2005], IEEE Trans. Inf. Theory **51** (2005), no. 4, 1261–1282,
  doi:10.1109/TIT.2005.844072.
* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][cover_thomas_2006] (2006),
  2nd ed., Wiley-Interscience, ISBN 978-0-471-24195-9, doi:10.1002/047174882x.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

section ScalarAWGNChannel

private noncomputable def gaussianRealKernel (μ : ℝ → ℝ) (hμ : Measurable μ) (v : ℝ≥0) :
    Kernel ℝ ℝ where
  toFun x := gaussianReal (μ x) v
  measurable' := by
    by_cases hv : v = 0
    · simp_rw [hv, gaussianReal_zero_var]
      exact Measure.measurable_dirac.comp hμ
    · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have happly (x : ℝ) :
          gaussianReal (μ x) v s =
            ∫⁻ y in s, ENNReal.ofReal (gaussianPDFReal (μ x) v y) ∂volume := by
        rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ hs]
        rfl
      simp_rw [happly]
      have hmeas : Measurable fun p : ℝ × ℝ ↦ gaussianPDFReal (μ p.1) v p.2 := by
        have heq : (fun p : ℝ × ℝ ↦ gaussianPDFReal (μ p.1) v p.2) =
            fun p ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
              Real.exp (-(p.2 - μ p.1) ^ 2 / (2 * (v : ℝ))) := by
          ext p
          simp [gaussianPDFReal_def]
        rw [heq]
        fun_prop
      exact Measurable.lintegral_prod_right' hmeas.ennreal_ofReal

/-- Scalar real-valued AWGN Markov kernel $x \mapsto \mathcal{N}(\sqrt{\mathrm{snr}}\, x, 1)$
modeling the channel $Y = \sqrt{\mathrm{snr}}\, X + N$ with $N \sim \mathcal{N}(0, 1)$. -/
noncomputable def awgnScalarKernel (snr : ℝ) : Kernel ℝ ℝ :=
  gaussianRealKernel (fun x ↦ Real.sqrt snr * x) (by fun_prop) 1

/-- Definitional unfolding of `InformationTheory.awgnScalarKernel`. -/
theorem awgnScalarKernel_def (snr : ℝ) (x : ℝ) :
    awgnScalarKernel snr x = gaussianReal (Real.sqrt snr * x) 1 := by
  rfl

/-- `awgnScalarKernel snr` is a Markov kernel for every `snr : ℝ`. -/
instance instIsMarkovKernel_awgnScalarKernel (snr : ℝ) :
    IsMarkovKernel (awgnScalarKernel snr) :=
  ⟨fun x ↦ by rw [awgnScalarKernel_def]; infer_instance⟩

/-- Real-valued mutual information $I(X; \sqrt{\mathrm{snr}}\, X + N)$ in nats of a scalar
real-valued AWGN channel with input law `P₀` and signal-to-noise ratio `snr`. -/
noncomputable def awgnMutualInfo (P₀ : Measure ℝ) (snr : ℝ) : ℝ :=
  (channelMutualInfo P₀ (awgnScalarKernel snr)).toReal

/-- Definitional unfolding of `InformationTheory.awgnMutualInfo`. -/
theorem awgnMutualInfo_def (P₀ : Measure ℝ) (snr : ℝ) :
    awgnMutualInfo P₀ snr = (channelMutualInfo P₀ (awgnScalarKernel snr)).toReal := by
  rfl

/-- `awgnMutualInfo P₀ snr` is nonnegative. -/
theorem awgnMutualInfo_nonneg (P₀ : Measure ℝ) (snr : ℝ) :
    0 ≤ awgnMutualInfo P₀ snr :=
  ENNReal.toReal_nonneg

end ScalarAWGNChannel

end InformationTheory

namespace PaperLib.InformationTheory

section ScalarAWGNChannel

open _root_.InformationTheory

/-- For `snr ≤ 0`, `Real.sqrt snr = 0`, so `awgnScalarKernel snr` is constant
$\mathcal{N}(0, 1)$. -/
theorem awgnScalarKernel_of_nonpos {snr : ℝ} (hsnr : snr ≤ 0) :
    awgnScalarKernel snr = Kernel.const ℝ (gaussianReal 0 1) := by
  ext x s _
  simp [awgnScalarKernel_def, Real.sqrt_eq_zero_of_nonpos hsnr]

/-- At `snr = 0`, `awgnScalarKernel 0` is the constant kernel $\mathcal{N}(0, 1)$. -/
@[simp]
theorem awgnScalarKernel_zero :
    awgnScalarKernel 0 = Kernel.const ℝ (gaussianReal 0 1) :=
  awgnScalarKernel_of_nonpos le_rfl

/-- For `snr ≤ 0`, `awgnScalarKernel snr` is constant and `awgnMutualInfo P₀ snr = 0`. -/
theorem awgnMutualInfo_of_nonpos (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {snr : ℝ} (hsnr : snr ≤ 0) :
    awgnMutualInfo P₀ snr = 0 := by
  rw [awgnMutualInfo_def, awgnScalarKernel_of_nonpos hsnr, channelMutualInfo_const,
    ENNReal.toReal_zero]

end ScalarAWGNChannel

end PaperLib.InformationTheory

namespace InformationTheory

section ScalarAWGNChannel

/-- At `snr = 0`, the AWGN kernel is constant $\mathcal{N}(0, 1)$ and `awgnMutualInfo P₀ 0 = 0`. -/
@[simp]
theorem awgnMutualInfo_zero (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    awgnMutualInfo P₀ 0 = 0 :=
  PaperLib.InformationTheory.awgnMutualInfo_of_nonpos P₀ le_rfl

private lemma compProd_awgnScalarKernel_eq_map (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (snr : ℝ) :
    P₀ ⊗ₘ awgnScalarKernel snr =
      (P₀.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ (p.1, Real.sqrt snr * p.1 + p.2)) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, Real.sqrt snr * p.1 + p.2)
  have hφ : Measurable φ :=
    measurable_fst.prodMk ((measurable_const_mul (Real.sqrt snr)).comp measurable_fst |>.add
      measurable_snd)
  ext s hs
  rw [Measure.compProd_apply hs]
  change ∫⁻ a, (awgnScalarKernel snr a) (Prod.mk a ⁻¹' s) ∂P₀ =
    ((P₀.prod (gaussianReal 0 1)).map φ) s
  rw [Measure.map_apply hφ hs, Measure.prod_apply (hφ hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [awgnScalarKernel_def,
    show gaussianReal (Real.sqrt snr * x) 1 =
      (gaussianReal 0 1).map (fun n ↦ Real.sqrt snr * x + n) by
      rw [gaussianReal_map_const_add, zero_add],
    Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs)]
  rfl

/-- Random-variable mutual-information bridge: if $X \sim P_0$ and $N \sim \mathcal{N}(0, 1)$ are
independent on a probability space $(\Omega, P)$, then
`awgnMutualInfo P₀ snr = (mutualInfoRV X (fun ω ↦ √snr * X ω + N ω) P).toReal`. -/
theorem awgnMutualInfo_eq_mutualInfoRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {X N : Ω → ℝ} (hX : HasLaw X P₀ P) (hN : HasLaw N (gaussianReal 0 1) P)
    (hXN : IndepFun X N P) (snr : ℝ) :
    awgnMutualInfo P₀ snr =
      (mutualInfoRV X (fun ω ↦ Real.sqrt snr * X ω + N ω) P).toReal := by
  rw [awgnMutualInfo_def, channelMutualInfo_def, compProd_awgnScalarKernel_eq_map P₀ snr,
    mutualInfoRV_def]
  congr 2
  have hprod : P.map (fun ω ↦ (X ω, N ω)) = P₀.prod (gaussianReal 0 1) :=
    (hXN.hasLaw_prod hX hN).map_eq
  have hm : Measurable (fun p : ℝ × ℝ ↦ (p.1, Real.sqrt snr * p.1 + p.2)) :=
    measurable_fst.prodMk
      (((measurable_const_mul (Real.sqrt snr)).comp measurable_fst).add measurable_snd)
  rw [← hprod, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable
    (hX.aemeasurable.prodMk hN.aemeasurable)]
  rfl

end ScalarAWGNChannel

section DifferentialEntropyBridge

private lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private noncomputable def invSqrtKernel (snr : ℝ) : Kernel ℝ ℝ :=
  gaussianRealKernel id measurable_id snr⁻¹.toNNReal

private instance instIsMarkovKernel_invSqrtKernel (snr : ℝ) :
    IsMarkovKernel (invSqrtKernel snr) :=
  ⟨fun x ↦ by dsimp [invSqrtKernel, gaussianRealKernel]; infer_instance⟩

private lemma awgnScalarKernel_map_div_sqrt {snr : ℝ} (hsnr : 0 < snr) (x : ℝ) :
    (awgnScalarKernel snr x).map (fun y ↦ (Real.sqrt snr)⁻¹ * y) = invSqrtKernel snr x := by
  rw [awgnScalarKernel_def, gaussianReal_map_const_mul,
    show (Real.sqrt snr)⁻¹ * (Real.sqrt snr * x) = x by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hsnr).ne', one_mul]]
  dsimp [invSqrtKernel, gaussianRealKernel]
  congr 1
  ext
  simp [inv_pow, Real.sq_sqrt hsnr.le, Real.coe_toNNReal _ (inv_pos.mpr hsnr).le]

private lemma comp_invSqrtKernel_eq_conv (P₀ : Measure ℝ) (snr : ℝ) :
    invSqrtKernel snr ∘ₘ P₀ = P₀ ∗ gaussianReal 0 snr⁻¹.toNNReal := by
  ext s hs
  rw [Measure.bind_apply hs (invSqrtKernel snr).aemeasurable, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
  refine lintegral_congr fun x ↦ ?_
  dsimp [invSqrtKernel, gaussianRealKernel]
  rw [show gaussianReal x snr⁻¹.toNNReal = (gaussianReal 0 snr⁻¹.toNNReal).map (x + ·) by
      rw [gaussianReal_map_const_add, zero_add],
    Measure.map_apply (measurable_const_add x) hs]
  rfl

private lemma channelMutualInfo_awgnScalarKernel_eq_invSqrt (P₀ : Measure ℝ)
    [IsProbabilityMeasure P₀] {snr : ℝ} (hsnr : 0 < snr) :
    channelMutualInfo P₀ (awgnScalarKernel snr) = channelMutualInfo P₀ (invSqrtKernel snr) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ (Real.sqrt snr)⁻¹
    (inv_ne_zero (Real.sqrt_pos.mpr hsnr).ne')
  have he : (e : ℝ → ℝ) = fun y ↦ (Real.sqrt snr)⁻¹ * y := rfl
  have hconv := comp_invSqrtKernel_eq_conv P₀ snr
  have hcomp : (awgnScalarKernel snr ∘ₘ P₀).map e = P₀ ∗ gaussianReal 0 snr⁻¹.toNNReal := by
    rw [Measure.map_comp _ _ e.measurable, ← hconv]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs (invSqrtKernel snr).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.map_apply _ e.measurable, he, awgnScalarKernel_map_div_sqrt hsnr x]
  rw [channelMutualInfo_eq_lintegral_klDiv, channelMutualInfo_eq_lintegral_klDiv]
  refine lintegral_congr fun x ↦ ?_
  rw [← klDiv_map_equiv (awgnScalarKernel snr x) (awgnScalarKernel snr ∘ₘ P₀) e, hcomp, ← hconv,
    he, awgnScalarKernel_map_div_sqrt hsnr x]

private lemma log_two_pi_exp_add_inv_sub {v s : ℝ} (hv : 0 ≤ v) (hs : 0 < s) :
    Real.log (2 * Real.pi * Real.exp 1 * (v + s⁻¹)) -
        Real.log (2 * Real.pi * Real.exp 1 * s⁻¹) =
      Real.log (1 + v * s) := by
  have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs
  have hsum_pos : 0 < v + s⁻¹ := add_pos_of_nonneg_of_pos hv hs_inv
  rw [Real.log_mul (by positivity) hsum_pos.ne', Real.log_mul (by positivity) hs_inv.ne',
    show v + s⁻¹ = (1 + v * s) * s⁻¹ by field_simp [hs.ne']; ring,
    Real.log_mul (by linarith [mul_nonneg hv hs.le]) hs_inv.ne']
  ring

/-- **Differential-entropy representation of scalar AWGN mutual information**: for any probability
measure `P₀` on `ℝ` with finite second moment and any `snr > 0`,
\[
  I_{P_0}(\mathrm{snr}) = h\!\left(P_0 * \mathcal{N}(0, \mathrm{snr}^{-1})\right) -
    \frac{1}{2} \log\!\left(2\pi e\,\mathrm{snr}^{-1}\right).
\] -/
theorem awgnMutualInfo_eq_sub_diffEntropy {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {snr : ℝ} (hsnr : 0 < snr) :
    awgnMutualInfo P₀ snr =
      (diffEntropy (P₀ ∗ gaussianReal 0 snr⁻¹.toNNReal)).toReal -
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * snr⁻¹) := by
  let t : ℝ := snr⁻¹
  have ht : 0 < t := inv_pos.mpr hsnr
  have ht_ne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  let m : ℝ := ∫ x, x ∂P₀
  let σ2 : ℝ := Var[id; P₀]
  have hvar_nn : 0 ≤ σ2 := variance_nonneg id P₀
  have hσt_pos : 0 < σ2 + t := by linarith
  have hσt_ne : (σ2 + t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσt_pos).ne'
  let ν : Measure ℝ := gaussianReal m (σ2 + t).toNNReal
  -- Step 1: apply Kemperman–Golden to `invSqrtKernel snr` with reference Gaussian `ν`.
  have hgolden := channelMutualInfo_add_klDiv_comp P₀ (invSqrtKernel snr) ν
  rw [comp_invSqrtKernel_eq_conv P₀ snr] at hgolden
  have hpt (x : ℝ) :
      klDiv (invSqrtKernel snr x) ν =
        ENNReal.ofReal (2⁻¹ * (Real.log ((σ2 + t) / t) +
          (t + (x - m) ^ 2) / (σ2 + t) - 1)) := by
    dsimp [invSqrtKernel, gaussianRealKernel, ν]
    have hkl := toReal_klDiv_gaussianReal x m ht_ne hσt_ne
    have hne : klDiv (gaussianReal x t.toNNReal) (gaussianReal m (σ2 + t).toNNReal) ≠ ∞ :=
      klDiv_gaussianReal_ne_top ht_ne hσt_ne
    rw [← ENNReal.ofReal_toReal hne, hkl, Real.coe_toNNReal _ ht.le,
      Real.coe_toNNReal _ hσt_pos.le]
  let g : ℝ → ℝ := fun x ↦
    2⁻¹ * (Real.log ((σ2 + t) / t) + (t + (x - m) ^ 2) / (σ2 + t) - 1)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    have hkl := toReal_klDiv_gaussianReal x m ht_ne hσt_ne
    rw [Real.coe_toNNReal _ ht.le, Real.coe_toNNReal _ hσt_pos.le] at hkl
    dsimp only [g]
    rw [← hkl]
    exact ENNReal.toReal_nonneg
  have hxm_int : Integrable (fun x ↦ (x - m) ^ 2) P₀ := integrable_sub_sq_of_memLp_two h2 m
  have hg_int : Integrable g P₀ :=
    (((integrable_const _).add ((integrable_const t |>.add hxm_int).div_const (σ2 + t))).sub
      (integrable_const 1)).const_mul 2⁻¹
  -- Step 2: integrate the Gaussian KL divergence over `P₀`.
  have hint_kl : ∫⁻ x, klDiv (invSqrtKernel snr x) ν ∂P₀ =
      ENNReal.ofReal (2⁻¹ * Real.log ((σ2 + t) / t)) := by
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    congr 1
    have hx2_val : ∫ x, (x - m) ^ 2 ∂P₀ = σ2 := (variance_eq_integral h2.aemeasurable).symm
    have hsub1 : ∫ x, (t + (x - m) ^ 2) / (σ2 + t) ∂P₀ = 1 := by
      rw [integral_div, integral_add (integrable_const t) hxm_int, integral_const,
        probReal_univ, one_smul, hx2_val, add_comm t σ2, div_self hσt_pos.ne']
    have hadd_eq :
        (fun x : ℝ ↦ Real.log ((σ2 + t) / t) + (t + (x - m) ^ 2) / (σ2 + t) - 1) =
          fun x ↦ (Real.log ((σ2 + t) / t) + (t + (x - m) ^ 2) / (σ2 + t)) - 1 := rfl
    have hadd_int : Integrable (fun x : ℝ ↦
        Real.log ((σ2 + t) / t) + (t + (x - m) ^ 2) / (σ2 + t)) P₀ :=
      (integrable_const _).add ((integrable_const t |>.add hxm_int).div_const _)
    dsimp only [g]
    rw [integral_const_mul, hadd_eq,
      integral_sub (f := fun x ↦ Real.log ((σ2 + t) / t) + (t + (x - m) ^ 2) / (σ2 + t))
        (g := fun _ ↦ (1 : ℝ)) hadd_int (integrable_const 1),
      integral_add (f := fun _ ↦ Real.log ((σ2 + t) / t))
        (g := fun x ↦ (t + (x - m) ^ 2) / (σ2 + t))
        (integrable_const _) ((integrable_const t |>.add hxm_int).div_const _),
      integral_const, probReal_univ, one_smul, hsub1, integral_const, probReal_univ, one_smul]
    ring
  -- Step 3: convert to `ℝ` and cancel `D(P_t ‖ ν)` against the differential-entropy identity.
  rw [hint_kl] at hgolden
  have hI_ne : channelMutualInfo P₀ (invSqrtKernel snr) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans_eq hgolden)
  have hD_ne : klDiv (P₀ ∗ gaussianReal 0 t.toNNReal) ν ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans_eq hgolden)
  have hsum_real :
      (channelMutualInfo P₀ (invSqrtKernel snr)).toReal +
        (klDiv (P₀ ∗ gaussianReal 0 t.toNNReal) ν).toReal =
      2⁻¹ * Real.log ((σ2 + t) / t) := by
    have hc := congrArg ENNReal.toReal hgolden
    rw [ENNReal.toReal_add hI_ne hD_ne,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.log_nonneg (by
        rw [le_div_iff₀ ht]; linarith)))] at hc
    exact hc
  have hdiff := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2 ht
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * (σ2 + t)) - Real.log ((σ2 + t) / t) =
      Real.log (2 * Real.pi * Real.exp 1 * t) := by
    rw [Real.log_mul (by positivity) hσt_pos.ne', Real.log_div hσt_pos.ne' ht.ne',
      Real.log_mul (by positivity) ht.ne']
    ring
  rw [awgnMutualInfo_def, channelMutualInfo_awgnScalarKernel_eq_invSqrt P₀ hsnr]
  change (channelMutualInfo P₀ (invSqrtKernel snr)).toReal = _
  dsimp only [t, m, σ2] at hsum_real hlog ⊢
  linarith

end DifferentialEntropyBridge

section I_MMSE

/-- **Guo–Shamai–Verdú (2005) scalar I–MMSE identity**: for any Borel probability measure `P₀` on
`ℝ` with finite second moment (`MemLp id 2 P₀`) and any `snr > 0`, `awgnMutualInfo P₀` is
differentiable at `snr` with derivative
\[
  \frac{\mathrm{d}}{\mathrm{d}\,\mathrm{snr}} I_{P_0}(\mathrm{snr})
    = \frac{1}{2}\,\mathrm{gaussianMMSE}(P_0, \mathrm{snr}^{-1}).
\] -/
theorem hasDerivAt_awgnMutualInfo {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {snr : ℝ} (hsnr : 0 < snr) :
    HasDerivAt (awgnMutualInfo P₀)
      (2⁻¹ * gaussianMMSE P₀ h2 (Real.toNNReal_pos.mpr (inv_pos.mpr hsnr)).ne') snr := by
  let t : ℝ := snr⁻¹
  have ht : 0 < t := inv_pos.mpr hsnr
  have ht_ne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  let f : ℝ → ℝ := fun s ↦
    (diffEntropy (P₀ ∗ gaussianReal 0 s.toNNReal)).toReal -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * s)
  have hf_deriv : HasDerivAt f
      (2⁻¹ * (locationFisherInfo (P₀ ∗ gaussianReal 0 t.toNNReal)).toReal - 2⁻¹ * t⁻¹) t := by
    have h1 := hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2 ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Real.exp 1 * s)
        (2 * Real.pi * Real.exp 1) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * Real.exp 1)
    have h2' : HasDerivAt (fun s : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * s))
        (2⁻¹ * t⁻¹) t := by
      refine ((hlin.log (by positivity)).const_mul (2⁻¹ : ℝ)).congr_deriv ?_
      have hc : (2 * Real.pi * Real.exp 1 : ℝ) ≠ 0 := by positivity
      field_simp [hc, ht.ne']
    exact h1.sub h2'
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(snr ^ 2)⁻¹) snr := hasDerivAt_inv hsnr.ne'
  have hcomp : HasDerivAt (f ∘ fun x : ℝ ↦ x⁻¹) (2⁻¹ * gaussianMMSE P₀ h2 ht_ne) snr := by
    refine (hf_deriv.comp snr hinv).congr_deriv ?_
    have hbrown := gaussianMMSE_eq_sub_sq_mul_locationFisherInfo P₀ h2 ht_ne
    rw [Real.coe_toNNReal _ ht.le] at hbrown
    dsimp only [t] at hbrown ⊢
    rw [hbrown]
    field_simp [hsnr.ne']
    ring
  have hev : (f ∘ fun x : ℝ ↦ x⁻¹) =ᶠ[𝓝 snr] awgnMutualInfo P₀ := by
    filter_upwards [Ioi_mem_nhds hsnr] with x hx
    exact (awgnMutualInfo_eq_sub_diffEntropy h2 hx).symm
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Zero-SNR right continuity: `awgnMutualInfo P₀ snr → 0` as `snr → 0⁺` for any probability
measure `P₀` with finite second moment (`MemLp id 2 P₀`). -/
theorem tendsto_awgnMutualInfo_nhdsWithin_zero {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) :
    Tendsto (awgnMutualInfo P₀) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 ≤ awgnMutualInfo P₀ s ∧
        awgnMutualInfo P₀ s ≤ 2⁻¹ * Real.log (1 + Var[id; P₀] * s) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    refine ⟨awgnMutualInfo_nonneg P₀ s, ?_⟩
    have hkl : 0 ≤ (klDiv (P₀ ∗ gaussianReal 0 s⁻¹.toNNReal)
        (gaussianReal (∫ x, x ∂P₀) (Var[id; P₀] + s⁻¹).toNNReal)).toReal :=
      ENNReal.toReal_nonneg
    have hdiff := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2 (inv_pos.mpr hs)
    rw [awgnMutualInfo_eq_sub_diffEntropy h2 hs, hdiff]
    have hlog := log_two_pi_exp_add_inv_sub (variance_nonneg id P₀) hs
    linarith
  have hlog0 : Tendsto (fun s : ℝ ↦ 2⁻¹ * Real.log (1 + Var[id; P₀] * s)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ 2⁻¹ * Real.log (1 + Var[id; P₀] * s)) 0 := by
      have harg : (1 + Var[id; P₀] * (0 : ℝ)) ≠ 0 := by norm_num
      exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.log
        harg).const_mul _
    simpa using (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog0
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma gaussianMMSE_le_integral_sq (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {t : ℝ≥0} (ht : t ≠ 0) :
    gaussianMMSE P₀ h2 ht ≤ ∫ x, x ^ 2 ∂P₀ := by
  have hle := gaussianMMSE_le_integral_sub_sq P₀ h2 ht (0 : Lp ℝ 2 (P₀ ∗ gaussianReal 0 t))
  have hae0 : (fun p : ℝ × ℝ ↦ (p.1 - (0 : Lp ℝ 2 (P₀ ∗ gaussianReal 0 t))
      (p.1 + p.2)) ^ 2) =ᵐ[P₀.prod (gaussianReal 0 t)] fun p ↦ p.1 ^ 2 := by
    have hzero := Lp.coeFn_zero ℝ 2 (P₀ ∗ gaussianReal 0 t)
    have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + p.2)
        (P₀.prod (gaussianReal 0 t)) (P₀ ∗ gaussianReal 0 t) :=
      ⟨measurable_add, rfl⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hzero] with p hp
    dsimp only [Pi.zero_apply] at hp
    rw [hp, sub_zero]
  have hint0 :
      ∫ p : ℝ × ℝ, (p.1 - (0 : Lp ℝ 2 (P₀ ∗ gaussianReal 0 t))
        (p.1 + p.2)) ^ 2 ∂(P₀.prod (gaussianReal 0 t)) = ∫ x, x ^ 2 ∂P₀ := by
    rw [integral_congr_ae hae0]
    have hfst := (measurePreserving_fst (μ := P₀) (ν := gaussianReal 0 t)).map_eq
    have hint_fst :
        ∫ x, x ^ 2 ∂((P₀.prod (gaussianReal 0 t)).map Prod.fst) =
          ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(P₀.prod (gaussianReal 0 t)) :=
      integral_map (μ := P₀.prod (gaussianReal 0 t)) (φ := Prod.fst)
        (f := fun x : ℝ ↦ x ^ 2) measurable_fst.aemeasurable (by fun_prop)
    rw [← hint_fst, hfst]
  rwa [hint0] at hle

/-- **Integral I–MMSE formula**: for any probability measure `P₀` on `ℝ` with finite second moment
(`MemLp id 2 P₀`) and any `snr ≥ 0`,
\[
  I_{P_0}(\mathrm{snr}) = \frac{1}{2} \int_0^{\mathrm{snr}}
    \mathbf{1}_{(0,\infty)}(u)\,\mathrm{MMSE}(P_0, u^{-1})\,\mathrm{d}u.
\] -/
theorem awgnMutualInfo_eq_intervalIntegral_gaussianMMSE {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {snr : ℝ} (hsnr : 0 ≤ snr) :
    awgnMutualInfo P₀ snr =
      ∫ u in (0 : ℝ)..snr,
        if hu : 0 < u then
          2⁻¹ * gaussianMMSE P₀ h2 (Real.toNNReal_pos.mpr (inv_pos.mpr hu)).ne'
        else 0 := by
  rcases hsnr.eq_or_lt with rfl | _
  · simp
  let mmseFun : ℝ → ℝ := fun u ↦
    if hu : 0 < u then 2⁻¹ * gaussianMMSE P₀ h2 (Real.toNNReal_pos.mpr (inv_pos.mpr hu)).ne'
    else 0
  -- Step 1: continuity on `[0, snr]` and derivative on `(0, snr)`.
  have hcont : ContinuousOn (awgnMutualInfo P₀) (Set.Icc 0 snr) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · have hsub : Set.Icc (0 : ℝ) snr ⊆ insert 0 (Set.Ioi 0) :=
        fun x hx ↦ hx.1.eq_or_lt.imp Eq.symm id
      refine (continuousWithinAt_insert_self.mpr ?_).mono hsub
      rw [ContinuousWithinAt, awgnMutualInfo_zero]
      exact tendsto_awgnMutualInfo_nhdsWithin_zero h2
    · exact (hasDerivAt_awgnMutualInfo h2 hu_pos).continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo 0 snr, HasDerivAt (awgnMutualInfo P₀) (mmseFun u) u := by
    intro u hu
    simpa [mmseFun, hu.1] using hasDerivAt_awgnMutualInfo h2 hu.1
  -- Step 2: uniform bound and measurability on `(0, snr]` for interval integrability.
  have hbound : ∀ u, ‖mmseFun u‖ ≤ 2⁻¹ * ∫ x, x ^ 2 ∂P₀ := by
    intro u
    dsimp only [mmseFun]
    split_ifs with hu
    · have ht_ne : u⁻¹.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (inv_pos.mpr hu)).ne'
      have hle := gaussianMMSE_le_integral_sq P₀ h2 ht_ne
      have hnn := gaussianMMSE_nonneg P₀ h2 ht_ne
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hmeas : AEStronglyMeasurable mmseFun (volume.restrict (Set.Ioc 0 snr)) := by
    have hae : mmseFun =ᵐ[volume.restrict (Set.Ioc 0 snr)] deriv (awgnMutualInfo P₀) := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_)
      have hu_pos : 0 < u := hu.1
      rw [(hasDerivAt_awgnMutualInfo h2 hu_pos).deriv]
      simp [mmseFun, hu_pos]
    exact (measurable_deriv (awgnMutualInfo P₀)).aestronglyMeasurable.congr hae.symm
  have hint_mmse : IntervalIntegrable mmseFun volume 0 snr :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsnr).mpr
      (IntegrableOn.of_bound measure_Ioc_lt_top hmeas _ (ae_of_all _ hbound))
  -- Step 3: apply the fundamental theorem of calculus.
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsnr hcont hderiv hint_mmse
  simpa [mmseFun, awgnMutualInfo_zero] using hftc.symm

end I_MMSE

section Examples

/-- Deterministic (Dirac) input distributions carry zero AWGN mutual information at every SNR. -/
theorem awgnMutualInfo_dirac (c snr : ℝ) : awgnMutualInfo (Measure.dirac c) snr = 0 := by
  rw [awgnMutualInfo_def, channelMutualInfo_dirac, ENNReal.toReal_zero]

/-- Closed-form Shannon formula for a Gaussian input $X \sim \mathcal{N}(m, v)$ over a real AWGN
channel at $\mathrm{snr} > 0$:
`awgnMutualInfo (gaussianReal m v) snr = 2⁻¹ * Real.log (1 + v * snr)`. -/
theorem awgnMutualInfo_gaussianReal (m : ℝ) (v : ℝ≥0) {snr : ℝ} (hsnr : 0 < snr) :
    awgnMutualInfo (gaussianReal m v) snr = 2⁻¹ * Real.log (1 + (v : ℝ) * snr) := by
  have h2 : MemLp id 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  have ht : 0 < snr⁻¹ := inv_pos.mpr hsnr
  have hsum : 0 < (v : ℝ) + snr⁻¹ := add_pos_of_nonneg_of_pos v.coe_nonneg ht
  have hsum_ne : (v + snr⁻¹.toNNReal) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_add, Real.coe_toNNReal _ ht.le]
    exact hsum.ne'
  rw [awgnMutualInfo_eq_sub_diffEntropy h2 hsnr, gaussianReal_conv_gaussianReal, add_zero,
    diffEntropy_gaussianReal m hsum_ne, EReal.toReal_coe, NNReal.coe_add,
    Real.coe_toNNReal _ ht.le]
  have hlog := log_two_pi_exp_add_inv_sub v.coe_nonneg hsnr
  linarith

end Examples

end InformationTheory
