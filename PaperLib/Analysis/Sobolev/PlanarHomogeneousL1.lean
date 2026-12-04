/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.BallAverage

/-!
# Planar Homogeneous `W^{1,1}` Sobolev Embedding into `L^2(ℝ^2)` Modulo Constants

This module proves the two-dimensional homogeneous Sobolev embedding
`\dot W^{1,1}(ℝ^2) ↪ L^2(ℝ^2)` modulo additive constants on `EuclideanSpace ℝ (Fin 2)` (Malý and
Ziemer, *Fine Regularity of Solutions of Elliptic Partial Differential Equations*, AMS, 1997,
Theorem 1.78 in the critical planar case `n = 2, p = 1`), together with the vanishing at infinity
of Lipschitz `L^2(ℝ^2)` functions and a concrete nonconstant Gaussian witness.

For a `C^1` function `h : EuclideanSpace ℝ (Fin 2) → ℝ` with integrable gradient, integrating along
coordinate lines via the fundamental theorem of calculus and Fubini's theorem produces a unique
constant `c : ℝ` such that `h - c ∈ L^2(ℝ^2)` and
`‖h - c‖_{L^2(ℝ^2)} ≤ ∫ ‖∇h‖`.
For a general locally integrable function `h` admitting an integrable weak Fréchet derivative `Dh`
on `ℝ^2`, smoothing by a shrinking family of normalized smooth bump functions transfers the `C^1`
estimate to mollifications `h_n`, forces the normalizing constants `c_n` to form a Cauchy sequence
in `ℝ`, and passes the `L^2` bound to the almost-everywhere limit via Fatou's lemma.

## Main declarations

* `Sobolev.existsUnique_const_sub_memLp_two_of_contDiff_integrable_grad`: the planar homogeneous
  `W^{1,1}` embedding into `L^2(ℝ^2)` modulo constants for `C^1` functions.
* `Sobolev.existsUnique_const_sub_memLp_two_of_integrable_weakFDeriv`: the full `W^{1,1}_{loc}(ℝ^2)`
  homogeneous Sobolev embedding modulo constants for locally integrable functions with integrable
  weak Fréchet derivative.
* `Sobolev.tendsto_cocompact_zero_of_lipschitz_memLp_two`: any globally Lipschitz function in
  `L^2(ℝ^2)` vanishes along `Filter.cocompact`.
* `Sobolev.tendsto_cocompact_zero_of_contDiff_bdd_grad_memLp_two`: any `C^1` function in `L^2(ℝ^2)`
  with uniformly bounded gradient vanishes along `Filter.cocompact`.
* `Sobolev.exists_nonconstant_planar_homogeneous_l1_witness`: non-vacuity witness via
  `h(x) = exp(-‖x‖^2) + 1` with unique constant `c = 1 ≠ 0`.

## References

* J. Malý and W. P. Ziemer, *Fine Regularity of Solutions of Elliptic Partial Differential
  Equations*, Mathematical Surveys and Monographs, vol. 51, AMS, 1997, Theorem 1.78.
-/

@[expose] public section

noncomputable section

namespace Sobolev

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

/-! ### Auxiliary planar measure and uniqueness lemmas -/

/-- Canonical measurable equivalence `EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ`. -/
private def planarMeasEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_planarMeasEquiv :
    MeasurePreserving planarMeasEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma measurePreserving_planarMeasEquiv_symm :
    MeasurePreserving planarMeasEquiv.symm volume volume :=
  measurePreserving_planarMeasEquiv.symm

private lemma planarMeasEquiv_symm_eq_add_smul (a b : ℝ) :
    planarMeasEquiv.symm (a, b) =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;>
    simp [planarMeasEquiv, MeasurableEquiv.finTwoArrow]

private lemma norm_single_one (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).1 i

private lemma norm_sq_planarMeasEquiv_symm (a b : ℝ) :
    ‖planarMeasEquiv.symm (a, b)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, planarMeasEquiv, MeasurableEquiv.finTwoArrow]

private lemma const_eq_of_memLp_sub {h : EuclideanSpace ℝ (Fin 2) → ℝ} {c₁ c₂ : ℝ}
    (h₁ : MemLp (fun x ↦ h x - c₁) 2 volume)
    (h₂ : MemLp (fun x ↦ h x - c₂) 2 volume) : c₁ = c₂ := by
  have hdiff : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₁ - c₂) 2 volume := by
    convert h₂.sub h₁ using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  rcases (memLp_const_iff (by norm_num) (by simp)).1 hdiff with hzero | hfin
  · linarith
  · exfalso
    have huniv : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) = (∞ : ℝ≥0∞) :=
      measure_univ_of_isAddLeftInvariant volume
    exact hfin.ne huniv

private lemma toReal_eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  have hsq_int : Integrable (fun x ↦ f x ^ 2) μ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hl : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun x ↦ sq_nonneg (f x))]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have he : eLpNorm f 2 μ = (ENNReal.ofReal (∫ x, f x ^ 2 ∂μ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
      htwo, hl]
  rw [he, ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  have hexp : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  exact ENNReal.toReal_ofReal (integral_nonneg fun x ↦ sq_nonneg (f x))

private lemma exists_ge_and_lt_of_integrable {f : ℝ → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ x, 0 ≤ f x) {p : ℝ → Prop} (hp : ∀ᵐ x ∂volume, p x)
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ x : ℝ, M ≤ x ∧ p x ∧ f x < ε := by
  by_contra hcontra
  push Not at hcontra
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ici M)), ENNReal.ofReal ε ≤ ‖f x‖ₑ := by
    filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem measurableSet_Ici] with x hpx hxM
    have hle : ε ≤ f x := hcontra x hxM hpx
    rw [Real.eNorm_eq_ofReal (hf0 x)]
    exact ENNReal.ofReal_le_ofReal hle
  have htop : (∞ : ℝ≥0∞) ≤ ∫⁻ x, ‖f x‖ₑ ∂volume := by
    calc (∞ : ℝ≥0∞)
        = ENNReal.ofReal ε * volume (Set.Ici M) := by
          rw [Real.volume_Ici, ENNReal.mul_top (ENNReal.ofReal_pos.2 hε).ne']
      _ = ∫⁻ _ in Set.Ici M, ENNReal.ofReal ε ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Set.Ici M, ‖f x‖ₑ ∂volume := lintegral_mono_ae hae
      _ ≤ ∫⁻ x, ‖f x‖ₑ ∂volume := setLIntegral_le_lintegral _ _
  exact not_lt_of_ge htop hf.2

/-! ### Part 1: Planar homogeneous `W^{1,1}` embedding for `C^1` functions -/

private lemma hasDerivAt_planar_fst {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContDiff ℝ 1 h) (a b : ℝ) :
    HasDerivAt (fun t ↦ h (planarMeasEquiv.symm (t, b)))
      (fderiv ℝ h (planarMeasEquiv.symm (a, b)) (EuclideanSpace.single 0 1)) a := by
  have hline : HasDerivAt (fun t : ℝ ↦ planarMeasEquiv.symm (t, b))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) a := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) a :=
      ((hasDerivAt_id a).smul_const _).add_const _
    rw [one_smul] at h1
    exact h1.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ planarMeasEquiv_symm_eq_add_smul t b)
  exact (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt a hline

private lemma hasDerivAt_planar_snd {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContDiff ℝ 1 h) (a b : ℝ) :
    HasDerivAt (fun s ↦ h (planarMeasEquiv.symm (a, s)))
      (fderiv ℝ h (planarMeasEquiv.symm (a, b)) (EuclideanSpace.single 1 1)) b := by
  have hline : HasDerivAt (fun s : ℝ ↦ planarMeasEquiv.symm (a, s))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) b := by
    have h1 : HasDerivAt (fun s : ℝ ↦ a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) b :=
      ((hasDerivAt_id b).smul_const _).const_add _
    rw [one_smul] at h1
    exact h1.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ planarMeasEquiv_symm_eq_add_smul a s)
  exact (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt b hline

private lemma abs_fderiv_single_le_norm_gradient (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    |fderiv ℝ h p (EuclideanSpace.single i 1)| ≤ ‖gradient h p‖ := by
  calc |fderiv ℝ h p (EuclideanSpace.single i 1)|
      = ‖fderiv ℝ h p (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ h p‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := le_opNorm _ _
    _ = ‖fderiv ℝ h p‖ := by rw [norm_single_one, mul_one]
    _ = ‖gradient h p‖ := (TauCeti.norm_gradient_eq_norm_fderiv h p).symm

private lemma continuous_planarMeasEquiv_symm :
    Continuous (planarMeasEquiv.symm : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) := by
  have hfun : (planarMeasEquiv.symm : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun p : ℝ × ℝ ↦ p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext ⟨a, b⟩ i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
      (planarMeasEquiv_symm_eq_add_smul a b)
  rw [hfun]
  fun_prop

private lemma abs_sub_le_integral_fst {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContDiff ℝ 1 h) {b : ℝ}
    (hb : Integrable (fun a ↦ ‖gradient h (planarMeasEquiv.symm (a, b))‖) volume)
    (a₁ a₂ : ℝ) :
    |h (planarMeasEquiv.symm (a₂, b)) - h (planarMeasEquiv.symm (a₁, b))| ≤
      ∫ t, ‖gradient h (planarMeasEquiv.symm (t, b))‖ := by
  wlog hle : a₁ ≤ a₂ generalizing a₁ a₂
  · rw [abs_sub_comm]
    exact this a₂ a₁ (le_of_not_ge hle)
  have hcont : Continuous
      (fun t ↦ fderiv ℝ h (planarMeasEquiv.symm (t, b)) (EuclideanSpace.single 0 1)) :=
    ((hh.continuous_fderiv one_ne_zero).comp
      (continuous_planarMeasEquiv_symm.comp (continuous_id.prodMk continuous_const))).clm_apply
      continuous_const
  have hftc : ∫ t in a₁..a₂, fderiv ℝ h (planarMeasEquiv.symm (t, b)) (EuclideanSpace.single 0 1) =
      h (planarMeasEquiv.symm (a₂, b)) - h (planarMeasEquiv.symm (a₁, b)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_planar_fst hh t b) (hcont.intervalIntegrable _ _)
  rw [← hftc, intervalIntegral.integral_of_le hle]
  calc |∫ t in Set.Ioc a₁ a₂,
        fderiv ℝ h (planarMeasEquiv.symm (t, b)) (EuclideanSpace.single 0 1)|
      ≤ ∫ t in Set.Ioc a₁ a₂,
        |fderiv ℝ h (planarMeasEquiv.symm (t, b)) (EuclideanSpace.single 0 1)| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun t ↦ fderiv ℝ h (planarMeasEquiv.symm (t, b)) (EuclideanSpace.single 0 1))
    _ ≤ ∫ t in Set.Ioc a₁ a₂, ‖gradient h (planarMeasEquiv.symm (t, b))‖ :=
        setIntegral_mono_on hcont.abs.integrableOn_Ioc hb.integrableOn measurableSet_Ioc
          fun t _ ↦ abs_fderiv_single_le_norm_gradient h 0 (planarMeasEquiv.symm (t, b))
    _ ≤ ∫ t, ‖gradient h (planarMeasEquiv.symm (t, b))‖ :=
        setIntegral_le_integral hb (ae_of_all _ fun _ ↦ norm_nonneg _)

private lemma abs_sub_le_integral_snd {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContDiff ℝ 1 h) {a : ℝ}
    (ha : Integrable (fun b ↦ ‖gradient h (planarMeasEquiv.symm (a, b))‖) volume)
    (b₁ b₂ : ℝ) :
    |h (planarMeasEquiv.symm (a, b₂)) - h (planarMeasEquiv.symm (a, b₁))| ≤
      ∫ s, ‖gradient h (planarMeasEquiv.symm (a, s))‖ := by
  wlog hle : b₁ ≤ b₂ generalizing b₁ b₂
  · rw [abs_sub_comm]
    exact this b₂ b₁ (le_of_not_ge hle)
  have hcont : Continuous
      (fun s ↦ fderiv ℝ h (planarMeasEquiv.symm (a, s)) (EuclideanSpace.single 1 1)) :=
    ((hh.continuous_fderiv one_ne_zero).comp
      (continuous_planarMeasEquiv_symm.comp (continuous_const.prodMk continuous_id))).clm_apply
      continuous_const
  have hftc : ∫ s in b₁..b₂, fderiv ℝ h (planarMeasEquiv.symm (a, s)) (EuclideanSpace.single 1 1) =
      h (planarMeasEquiv.symm (a, b₂)) - h (planarMeasEquiv.symm (a, b₁)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_planar_snd hh a s) (hcont.intervalIntegrable _ _)
  rw [← hftc, intervalIntegral.integral_of_le hle]
  calc |∫ s in Set.Ioc b₁ b₂,
        fderiv ℝ h (planarMeasEquiv.symm (a, s)) (EuclideanSpace.single 1 1)|
      ≤ ∫ s in Set.Ioc b₁ b₂,
        |fderiv ℝ h (planarMeasEquiv.symm (a, s)) (EuclideanSpace.single 1 1)| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun s ↦ fderiv ℝ h (planarMeasEquiv.symm (a, s)) (EuclideanSpace.single 1 1))
    _ ≤ ∫ s in Set.Ioc b₁ b₂, ‖gradient h (planarMeasEquiv.symm (a, s))‖ :=
        setIntegral_mono_on hcont.abs.integrableOn_Ioc ha.integrableOn measurableSet_Ioc
          fun s _ ↦ abs_fderiv_single_le_norm_gradient h 1 (planarMeasEquiv.symm (a, s))
    _ ≤ ∫ s, ‖gradient h (planarMeasEquiv.symm (a, s))‖ :=
        setIntegral_le_integral ha (ae_of_all _ fun _ ↦ norm_nonneg _)

private lemma exists_const_abs_sub_le_slice_integrals {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContDiff ℝ 1 h) (hgrad : Integrable (gradient h) volume) :
    let G : ℝ × ℝ → ℝ := fun p ↦ ‖gradient h (planarMeasEquiv.symm p)‖
    ∃ c : ℝ,
      (∀ b, Integrable (fun a ↦ G (a, b)) volume →
        ∀ a, |h (planarMeasEquiv.symm (a, b)) - c| ≤ ∫ t, G (t, b)) ∧
      (∀ a, Integrable (fun b ↦ G (a, b)) volume →
        ∀ b, |h (planarMeasEquiv.symm (a, b)) - c| ≤ ∫ s, G (a, s)) := by
  let pt : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := planarMeasEquiv.symm
  let G : ℝ × ℝ → ℝ := fun p ↦ ‖gradient h (pt p)‖
  have hG_int : Integrable G (volume.prod volume) :=
    (measurePreserving_planarMeasEquiv_symm.integrable_comp_emb
      planarMeasEquiv.symm.measurableEmbedding).2 hgrad.norm
  let F₁ : ℝ → ℝ := fun b ↦ ∫ a, G (a, b)
  let F₂ : ℝ → ℝ := fun a ↦ ∫ b, G (a, b)
  have hF₁_int : Integrable F₁ volume := hG_int.integral_prod_right
  have hF₂_int : Integrable F₂ volume := hG_int.integral_prod_left
  have hF₁_nonneg : ∀ b, 0 ≤ F₁ b := fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hF₂_nonneg : ∀ a, 0 ≤ F₂ a := fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hG_slice_x : ∀ᵐ b ∂volume, Integrable (fun a ↦ G (a, b)) volume := hG_int.prod_left_ae
  have hG_slice_y : ∀ᵐ a ∂volume, Integrable (fun b ↦ G (a, b)) volume := hG_int.prod_right_ae
  let hInf : ℝ → ℝ := fun b ↦
    h (pt (0, b)) + ∫ t in Set.Ioi (0 : ℝ), fderiv ℝ h (pt (t, b)) (EuclideanSpace.single 0 1)
  have htend_inf : ∀ b, Integrable (fun a ↦ G (a, b)) volume →
      Tendsto (fun a ↦ h (pt (a, b))) atTop (𝓝 (hInf b)) := by
    intro b hb
    have hcont : Continuous (fun t ↦ fderiv ℝ h (pt (t, b)) (EuclideanSpace.single 0 1)) :=
      ((hh.continuous_fderiv one_ne_zero).comp
        (continuous_planarMeasEquiv_symm.comp (continuous_id.prodMk continuous_const))).clm_apply
        continuous_const
    have hg1_int : Integrable (fun t ↦ fderiv ℝ h (pt (t, b)) (EuclideanSpace.single 0 1)) volume :=
      hb.mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun t ↦ abs_fderiv_single_le_norm_gradient h 0 (pt (t, b)))
    have hlim := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hg1_int.integrableOn
      tendsto_id).const_add (h (pt (0, b)))
    refine hlim.congr fun a ↦ ?_
    have hftc : ∫ t in (0 : ℝ)..a, fderiv ℝ h (pt (t, b)) (EuclideanSpace.single 0 1) =
        h (pt (a, b)) - h (pt (0, b)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_planar_fst hh t b) (hcont.intervalIntegrable _ _)
    simp only [id_eq]
    linarith
  have hInf_eq : ∀ b₁ b₂, Integrable (fun a ↦ G (a, b₁)) volume →
      Integrable (fun a ↦ G (a, b₂)) volume → hInf b₁ = hInf b₂ := by
    intro b₁ b₂ hb₁ hb₂
    refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.1 (htend_inf b₁ hb₁) (ε / 3) (by positivity)
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.1 (htend_inf b₂ hb₂) (ε / 3) (by positivity)
    obtain ⟨a, haM, ha_int, hF₂a⟩ := exists_ge_and_lt_of_integrable hF₂_int hF₂_nonneg
      hG_slice_y (by positivity : (0 : ℝ) < ε / 3) (max M₁ M₂)
    have hd1 : |h (pt (a, b₁)) - hInf b₁| < ε / 3 := by
      simpa [Real.dist_eq] using hM₁ a ((le_max_left M₁ M₂).trans haM)
    have hd2 : |h (pt (a, b₂)) - hInf b₂| < ε / 3 := by
      simpa [Real.dist_eq] using hM₂ a ((le_max_right M₁ M₂).trans haM)
    have hd12 : |h (pt (a, b₁)) - h (pt (a, b₂))| < ε / 3 :=
      (abs_sub_le_integral_snd hh ha_int b₂ b₁).trans_lt hF₂a
    have ht1 := abs_sub_le (hInf b₁) (h (pt (a, b₁))) (hInf b₂)
    have ht2 := abs_sub_le (h (pt (a, b₁))) (h (pt (a, b₂))) (hInf b₂)
    rw [abs_sub_comm (hInf b₁) (h (pt (a, b₁)))] at ht1
    linarith
  obtain ⟨b₀, hb₀⟩ := hG_slice_x.exists
  let c : ℝ := hInf b₀
  have hbound_x : ∀ b, Integrable (fun a ↦ G (a, b)) volume →
      ∀ a, |h (pt (a, b)) - c| ≤ F₁ b := by
    intro b hb a
    have hlim : Tendsto (fun t ↦ |h (pt (a, b)) - h (pt (t, b))|) atTop
        (𝓝 |h (pt (a, b)) - c|) := by
      rw [show c = hInf b from (hInf_eq b b₀ hb hb₀).symm]
      exact (tendsto_const_nhds.sub (htend_inf b hb)).abs
    exact le_of_tendsto hlim (Eventually.of_forall fun t ↦ by
      rw [abs_sub_comm]
      exact abs_sub_le_integral_fst hh hb a t)
  have hbound_y : ∀ a, Integrable (fun b ↦ G (a, b)) volume →
      ∀ b, |h (pt (a, b)) - c| ≤ F₂ a := by
    intro a ha b
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨b', _, hb'_int, hF₁b'⟩ := exists_ge_and_lt_of_integrable hF₁_int hF₁_nonneg
      hG_slice_x hε 0
    have h1 : |h (pt (a, b)) - h (pt (a, b'))| ≤ F₂ a := abs_sub_le_integral_snd hh ha b' b
    have h2 : |h (pt (a, b')) - c| ≤ F₁ b' := hbound_x b' hb'_int a
    have htri := abs_sub_le (h (pt (a, b))) (h (pt (a, b'))) c
    linarith
  exact ⟨c, hbound_x, hbound_y⟩

/-- **Planar homogeneous `W^{1,1}` Sobolev embedding for `C^1` functions.** Every `C^1` function
`h : EuclideanSpace ℝ (Fin 2) → ℝ` with integrable gradient admits a unique real constant `c` such
that `h - c ∈ L^2(ℝ^2)` and `‖h - c‖_{L^2} ≤ ∫ ‖∇h‖`. -/
theorem existsUnique_const_sub_memLp_two_of_contDiff_integrable_grad
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 1 h)
    (hgrad : Integrable (gradient h) volume) :
    ∃! c : ℝ, MemLp (fun x ↦ h x - c) 2 volume ∧
      (eLpNorm (fun x ↦ h x - c) 2 volume).toReal ≤ ∫ x, ‖gradient h x‖ := by
  let pt : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := planarMeasEquiv.symm
  let G : ℝ × ℝ → ℝ := fun p ↦ ‖gradient h (pt p)‖
  have hG_int : Integrable G (volume.prod volume) :=
    (measurePreserving_planarMeasEquiv_symm.integrable_comp_emb
      planarMeasEquiv.symm.measurableEmbedding).2 hgrad.norm
  let F₁ : ℝ → ℝ := fun b ↦ ∫ a, G (a, b)
  let F₂ : ℝ → ℝ := fun a ↦ ∫ b, G (a, b)
  have hF₁_int : Integrable F₁ volume := hG_int.integral_prod_right
  have hF₂_int : Integrable F₂ volume := hG_int.integral_prod_left
  have hF₂_nonneg : ∀ a, 0 ≤ F₂ a := fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨c, hbound_x, hbound_y⟩ := exists_const_abs_sub_le_slice_integrals hh hgrad
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ F₂ p.1 * F₁ p.2) (volume.prod volume) :=
    hF₂_int.mul_prod hF₁_int
  have hae_sq : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      (h (pt p) - c) ^ 2 ≤ F₂ p.1 * F₁ p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hG_int.prod_right_ae,
      Measure.quasiMeasurePreserving_snd.ae hG_int.prod_left_ae] with ⟨a, b⟩ ha hb
    calc (h (pt (a, b)) - c) ^ 2
        = |h (pt (a, b)) - c| * |h (pt (a, b)) - c| := by rw [← sq, sq_abs]
      _ ≤ F₂ a * F₁ b :=
          mul_le_mul (hbound_y a ha b) (hbound_x b hb a) (abs_nonneg _) (hF₂_nonneg a)
  have hsq_prod_int : Integrable (fun p : ℝ × ℝ ↦ (h (pt p) - c) ^ 2) (volume.prod volume) := by
    refine hprod_int.mono' ?_ ?_
    · exact ((hh.continuous.comp continuous_planarMeasEquiv_symm).sub continuous_const).pow 2
        |>.aestronglyMeasurable
    · filter_upwards [hae_sq] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hp
  have hsq_int : Integrable (fun x ↦ (h x - c) ^ 2) volume := by
    have hcomp := (measurePreserving_planarMeasEquiv.integrable_comp_emb
      planarMeasEquiv.measurableEmbedding).2 hsq_prod_int
    refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
    simp [Function.comp_apply, pt]
  have hmem : MemLp (fun x ↦ h x - c) 2 volume :=
    (memLp_two_iff_integrable_sq (hh.continuous.sub continuous_const).aestronglyMeasurable).2
      hsq_int
  have hgrad_eq : ∫ p : ℝ × ℝ, G p ∂(volume.prod volume) = ∫ x, ‖gradient h x‖ :=
    measurePreserving_planarMeasEquiv_symm.integral_comp' (g := fun x ↦ ‖gradient h x‖)
  have hsq_le : ∫ x, (h x - c) ^ 2 ≤ (∫ x, ‖gradient h x‖) ^ 2 := by
    calc ∫ x, (h x - c) ^ 2
        = ∫ p : ℝ × ℝ, (h (pt p) - c) ^ 2 ∂(volume.prod volume) :=
          (measurePreserving_planarMeasEquiv_symm.integral_comp'
            (g := fun x ↦ (h x - c) ^ 2)).symm
      _ ≤ ∫ p : ℝ × ℝ, F₂ p.1 * F₁ p.2 ∂(volume.prod volume) :=
          integral_mono_ae hsq_prod_int hprod_int hae_sq
      _ = (∫ a, F₂ a) * (∫ b, F₁ b) := integral_prod_mul F₂ F₁
      _ = (∫ x, ‖gradient h x‖) ^ 2 := by
          rw [show ∫ a, F₂ a = ∫ x, ‖gradient h x‖ by rw [← hgrad_eq, integral_prod G hG_int],
            show ∫ b, F₁ b = ∫ x, ‖gradient h x‖ by rw [← hgrad_eq, integral_prod_symm G hG_int],
            sq]
  have hnorm_le : (eLpNorm (fun x ↦ h x - c) 2 volume).toReal ≤ ∫ x, ‖gradient h x‖ := by
    have hsq' : (eLpNorm (fun x ↦ h x - c) 2 volume).toReal ^ 2 ≤ (∫ x, ‖gradient h x‖) ^ 2 := by
      rwa [toReal_eLpNorm_two_sq hmem]
    have hle := sq_le_sq.1 hsq'
    rwa [abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hle
  exact ⟨c, ⟨hmem, hnorm_le⟩, fun c' hc' ↦ const_eq_of_memLp_sub hc'.1 hmem⟩

/-! ### Part 2: Full `W^{1,1}_{loc}(ℝ^2)` homogeneous Sobolev embedding via mollification -/

private lemma eLpNorm_diff_le_lintegral_fderiv_sub
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} {cu cv : ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hgu : Integrable (gradient u) volume) (hgv : Integrable (gradient v) volume)
    (hmu : MemLp (fun x ↦ u x - cu) 2 volume) (hmv : MemLp (fun x ↦ v x - cv) 2 volume) :
    eLpNorm (fun x ↦ (u x - cu) - (v x - cv)) 2 volume ≤
      ∫⁻ x, ‖fderiv ℝ u x - fderiv ℝ v x‖ₑ := by
  have hsm : ContDiff ℝ 1 (fun x ↦ u x - v x) := hu.sub hv
  have hgrad_sub : ∀ x, gradient (fun y ↦ u y - v y) x = gradient u x - gradient v x := fun x ↦ by
    have hd12 : HasFDerivAt (fun y ↦ u y - v y) (fderiv ℝ u x - fderiv ℝ v x) x :=
      (hu.differentiable one_ne_zero x).hasFDerivAt.sub
        (hv.differentiable one_ne_zero x).hasFDerivAt
    simp [gradient, hd12.fderiv]
  have hgrad_sub_int : Integrable (gradient (fun y ↦ u y - v y)) volume := by
    have : gradient (fun y ↦ u y - v y) = fun x ↦ gradient u x - gradient v x := funext hgrad_sub
    rw [this]
    exact hgu.sub hgv
  obtain ⟨d, ⟨hd_mem, hd_le⟩, _⟩ :=
    existsUnique_const_sub_memLp_two_of_contDiff_integrable_grad hsm hgrad_sub_int
  have hsub_mem : MemLp (fun x ↦ (u x - v x) - (cu - cv)) 2 volume := by
    convert hmu.sub hmv using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  have hd_eq : cu - cv = d := const_eq_of_memLp_sub hsub_mem hd_mem
  have hfun_eq : (fun x ↦ (u x - cu) - (v x - cv)) = (fun x ↦ (u x - v x) - d) := by
    ext x
    linarith
  rw [hfun_eq]
  have hnorm_sub : ∀ x, ‖gradient (fun y ↦ u y - v y) x‖ = ‖fderiv ℝ u x - fderiv ℝ v x‖ :=
    fun x ↦ by rw [hgrad_sub x, TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub]
  have hreal_le : (eLpNorm (fun x ↦ (u x - v x) - d) 2 volume).toReal ≤
      ∫ x, ‖fderiv ℝ u x - fderiv ℝ v x‖ := by
    simpa only [hnorm_sub] using hd_le
  have hlint_eq : ∫⁻ x, ‖fderiv ℝ u x - fderiv ℝ v x‖ₑ =
      ENNReal.ofReal (∫ x, ‖fderiv ℝ u x - fderiv ℝ v x‖) := by
    have hint_sub : Integrable (fun x ↦ ‖fderiv ℝ u x - fderiv ℝ v x‖) volume := by
      have : (fun x ↦ ‖fderiv ℝ u x - fderiv ℝ v x‖) =
          (fun x ↦ ‖gradient (fun y ↦ u y - v y) x‖) := funext fun x ↦ (hnorm_sub x).symm
      rw [this]
      exact hgrad_sub_int.norm
    rw [ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun x ↦ (ofReal_norm _).symm
  rw [hlint_eq, ← ENNReal.ofReal_toReal hd_mem.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal hreal_le

private lemma cauchySeq_of_mollify_const
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Dh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {hn : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {Dn : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {c : ℕ → ℝ}
    (hloc : LocallyIntegrable h volume) (hD : Integrable Dh volume)
    (h_cont : ∀ n, Continuous (hn n)) (hDn_int : ∀ n, Integrable (Dn n) volume)
    (hdiff_L2 : ∀ n m, eLpNorm (fun x ↦ (hn n x - c n) - (hn m x - c m)) 2 volume ≤
      ∫⁻ x, ‖Dn n x - Dn m x‖ₑ)
    (hDn_conv : Tendsto (fun n ↦ ∫⁻ x, ‖Dn n x - Dh x‖ₑ) atTop (𝓝 0))
    (hhn_conv_K : Tendsto
      (fun n ↦ ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖hn n x - h x‖ₑ)
      atTop (𝓝 0)) :
    CauchySeq c := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  have hK_pos : 0 < volume K :=
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).trans_le
      (measure_mono ball_subset_closedBall)
  have hK_fin : volume K ≠ (∞ : ℝ≥0∞) := measure_closedBall_lt_top.ne
  let B : ℕ → ℝ≥0∞ := fun n ↦
    (∫⁻ x in K, ‖hn n x - h x‖ₑ) + (∫⁻ x, ‖Dn n x - Dh x‖ₑ) * volume K ^ (1 / 2 : ℝ)
  have hconst_bound : ∀ n m, ‖c n - c m‖ₑ * volume K ≤ B n + B m := by
    intro n m
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (hn n x - c n) - (hn m x - c m)
    have hu_meas : AEStronglyMeasurable u (volume.restrict K) :=
      (((h_cont n).sub continuous_const).sub ((h_cont m).sub continuous_const)).aestronglyMeasurable
    have hu_L1 : ∫⁻ x in K, ‖u x‖ₑ ≤ eLpNorm u 2 volume * volume K ^ (1 / 2 : ℝ) := by
      have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K)
        (f := u) (p := 1) (q := 2) (by norm_num) hu_meas
      rw [eLpNorm_one_eq_lintegral_eNorm hu_meas, Measure.restrict_apply_univ] at hcmp
      have hexp : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
      rw [hexp] at hcmp
      exact hcmp.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl)
    have hD_tri : ∫⁻ x, ‖Dn n x - Dn m x‖ₑ ≤
        (∫⁻ x, ‖Dn n x - Dh x‖ₑ) + (∫⁻ x, ‖Dn m x - Dh x‖ₑ) := by
      have hm : AEMeasurable (fun x ↦ ‖Dn n x - Dh x‖ₑ) volume :=
        ((hDn_int n).aestronglyMeasurable.sub hD.aestronglyMeasurable).eNorm
      rw [← lintegral_add_left' hm]
      refine lintegral_mono fun x ↦ ?_
      rw [show Dn n x - Dn m x = (Dn n x - Dh x) + (Dh x - Dn m x) by abel]
      calc ‖(Dn n x - Dh x) + (Dh x - Dn m x)‖ₑ
          ≤ ‖Dn n x - Dh x‖ₑ + ‖Dh x - Dn m x‖ₑ := eNorm_add_le _ _
        _ = ‖Dn n x - Dh x‖ₑ + ‖Dn m x - Dh x‖ₑ := by rw [eNorm_sub_rev (Dh x)]
    have hh_tri : ∫⁻ x in K, ‖hn n x - hn m x‖ₑ ≤
        (∫⁻ x in K, ‖hn n x - h x‖ₑ) + (∫⁻ x in K, ‖hn m x - h x‖ₑ) := by
      have hm : AEMeasurable (fun x ↦ ‖hn n x - h x‖ₑ) (volume.restrict K) :=
        (((h_cont n).aestronglyMeasurable.sub hloc.aestronglyMeasurable).restrict).eNorm
      rw [← lintegral_add_left' hm]
      refine lintegral_mono fun x ↦ ?_
      rw [show hn n x - hn m x = (hn n x - h x) + (h x - hn m x) by ring]
      calc ‖(hn n x - h x) + (h x - hn m x)‖ₑ
          ≤ ‖hn n x - h x‖ₑ + ‖h x - hn m x‖ₑ := eNorm_add_le _ _
        _ = ‖hn n x - h x‖ₑ + ‖hn m x - h x‖ₑ := by rw [eNorm_sub_rev (h x)]
    calc ‖c n - c m‖ₑ * volume K
        = ∫⁻ _ in K, ‖c n - c m‖ₑ := (setLIntegral_const K _).symm
      _ ≤ ∫⁻ x in K, (‖hn n x - hn m x‖ₑ + ‖u x‖ₑ) := by
          refine lintegral_mono fun x ↦ ?_
          rw [show c n - c m = (hn n x - hn m x) + (-u x) by simp [u]; ring]
          calc ‖(hn n x - hn m x) + (-u x)‖ₑ
              ≤ ‖hn n x - hn m x‖ₑ + ‖-u x‖ₑ := eNorm_add_le _ _
            _ = ‖hn n x - hn m x‖ₑ + ‖u x‖ₑ := by rw [eNorm_neg]
      _ = (∫⁻ x in K, ‖hn n x - hn m x‖ₑ) + ∫⁻ x in K, ‖u x‖ₑ :=
          lintegral_add_left'
            ((((h_cont n).sub (h_cont m)).aestronglyMeasurable.restrict).eNorm) _
      _ ≤ ((∫⁻ x in K, ‖hn n x - h x‖ₑ) + (∫⁻ x in K, ‖hn m x - h x‖ₑ)) +
            ((∫⁻ x, ‖Dn n x - Dh x‖ₑ) + (∫⁻ x, ‖Dn m x - Dh x‖ₑ)) * volume K ^ (1 / 2 : ℝ) := by
          gcongr
          exact hu_L1.trans (mul_le_mul' ((hdiff_L2 n m).trans hD_tri) le_rfl)
      _ = B n + B m := by simp only [B, add_mul]; ac_rfl
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ (∫⁻ x, ‖Dn n x - Dh x‖ₑ) * volume K ^ (1 / 2 : ℝ))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hDn_conv
        (Or.inr (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK_fin).ne)
    simpa [B] using hhn_conv_K.add hmul
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) * volume K :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 (half_pos hε)).ne' hK_pos.ne'
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 hB_tend)
    (ENNReal.ofReal (ε / 2) * volume K / 2) (ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top)
  refine ⟨N, fun n hnN m hmN ↦ ?_⟩
  have hle : ‖c n - c m‖ₑ * volume K ≤ ENNReal.ofReal (ε / 2) * volume K :=
    (hconst_bound n m).trans ((add_le_add (hN n hnN) (hN m hmN)).trans_eq (ENNReal.add_halves _))
  have hle' : ‖c n - c m‖ₑ ≤ ENNReal.ofReal (ε / 2) := by
    calc ‖c n - c m‖ₑ
        = ‖c n - c m‖ₑ * volume K * (volume K)⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hK_pos.ne' hK_fin, mul_one]
      _ ≤ ENNReal.ofReal (ε / 2) * volume K * (volume K)⁻¹ := mul_le_mul' hle le_rfl
      _ = ENNReal.ofReal (ε / 2) := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hK_pos.ne' hK_fin, mul_one]
  have hdist : dist (c n) (c m) ≤ ε / 2 := by
    rw [Real.dist_eq, ← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le, ← Real.eNorm_eq_ofReal_abs]
    exact hle'
  linarith

/-- **Planar homogeneous `W^{1,1}` Sobolev embedding for weakly differentiable functions.**
Every locally integrable function `h : EuclideanSpace ℝ (Fin 2) → ℝ` with an integrable weak
Fréchet derivative `Dh` on `ℝ^2` admits a unique real constant `c` such that `h - c ∈ L^2(ℝ^2)`
and `‖h - c‖_{L^2} ≤ ∫ ‖Dh‖`. -/
theorem existsUnique_const_sub_memLp_two_of_integrable_weakFDeriv
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Dh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hloc : LocallyIntegrable h volume)
    (hweak : TauCeti.HasWeakFDerivOn volume ⊤ h Dh)
    (hD : Integrable Dh volume) :
    ∃! c : ℝ, MemLp (fun x ↦ h x - c) 2 volume ∧
      (eLpNorm (fun x ↦ h x - c) 2 volume).toReal ≤ ∫ x, ‖Dh x‖ := by
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := fun n ↦
    ⟨((n : ℝ) + 1)⁻¹ / 2, ((n : ℝ) + 1)⁻¹, half_pos (by positivity), half_lt_self (by positivity)⟩
  have hφ_rOut : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hφ_ratio : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n ↦ by dsimp only [φ]; linarith
  let hn : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n ↦
    (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] h
  let Dn : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun n ↦
    (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] Dh
  have h_smooth : ∀ n, ContDiff ℝ 1 (hn n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ((φ n).contDiff_normed (n := 1)) hloc
  have hfderiv : ∀ n x, fderiv ℝ (hn n) x = Dn n x := by
    intro n x
    have hflip_h : hn n = h ⋆[(lsmul ℝ ℝ).flip, volume] (φ n).normed volume :=
      (convolution_flip (L := lsmul ℝ ℝ) (μ := volume)).symm
    have hflip_D : Dn n = Dh ⋆[(lsmul ℝ ℝ).flip, volume] (φ n).normed volume :=
      (convolution_flip (L := lsmul ℝ ℝ) (μ := volume)).symm
    rw [hflip_h, hflip_D]
    exact hweak.fderiv_convolution_right hloc hD.locallyIntegrable ((φ n).normed volume)
      (φ n).contDiff_normed (φ n).hasCompactSupport_normed x fun _ _ ↦ trivial
  have hDn_int : ∀ n, Integrable (Dn n) volume := fun n ↦
    (φ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hD
  have hgrad_int : ∀ n, Integrable (gradient (hn n)) volume := fun n ↦ by
    have heq : gradient (hn n) = fun x ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (Dn n x) := by
      ext x i
      simp [gradient, hfderiv n x]
    rw [heq]
    let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
    exact L.integrable_comp (hDn_int n)
  have hDn_le : ∀ n, ∫ x, ‖Dn n x‖ ≤ ∫ x, ‖Dh x‖ := fun n ↦ by
    have h1 := TauCeti.eLpNorm_normed_convolution_le (F := EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      ENNReal.one_ne_top (φ n) (memLp_one_iff_integrable.2 hD)
    rw [eLpNorm_one_eq_lintegral_eNorm (hDn_int n).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hD.aestronglyMeasurable] at h1
    have hDn_eq : ∫⁻ x, ‖Dn n x‖ₑ = ENNReal.ofReal (∫ x, ‖Dn n x‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hDn_int n).norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun x ↦ (ofReal_norm _).symm
    have hD_eq : ∫⁻ x, ‖Dh x‖ₑ = ENNReal.ofReal (∫ x, ‖Dh x‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hD.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun x ↦ (ofReal_norm _).symm
    rw [hDn_eq, hD_eq] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).1 h1
  have hex : ∀ n, ∃ c : ℝ, MemLp (fun x ↦ hn n x - c) 2 volume ∧
      (eLpNorm (fun x ↦ hn n x - c) 2 volume).toReal ≤ ∫ x, ‖Dn n x‖ := fun n ↦ by
    obtain ⟨c, ⟨hc_mem, hc_le⟩, _⟩ :=
      existsUnique_const_sub_memLp_two_of_contDiff_integrable_grad (h_smooth n) (hgrad_int n)
    refine ⟨c, hc_mem, ?_⟩
    simpa only [TauCeti.norm_gradient_eq_norm_fderiv, hfderiv n] using hc_le
  choose c hc_mem hc_le using hex
  have hdiff_L2 : ∀ n m, eLpNorm (fun x ↦ (hn n x - c n) - (hn m x - c m)) 2 volume ≤
      ∫⁻ x, ‖Dn n x - Dn m x‖ₑ := fun n m ↦ by
    simpa only [hfderiv n, hfderiv m] using
      eLpNorm_diff_le_lintegral_fderiv_sub (h_smooth n) (h_smooth m) (hgrad_int n) (hgrad_int m)
        (hc_mem n) (hc_mem m)
  have hc_cauchy : CauchySeq c :=
    cauchySeq_of_mollify_const hloc hD (fun n ↦ (h_smooth n).continuous) hDn_int hdiff_L2
      (TauCeti.tendsto_lintegral_enorm_normed_convolution_sub hφ_rOut hD)
      (TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ_rOut hloc
        (isCompact_closedBall 0 1))
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hc_cauchy
  have hae_sub : ∀ᵐ x ∂volume, Tendsto (fun n ↦ hn n x - c n) atTop (𝓝 (h x - c₀)) := by
    filter_upwards
      [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ_rOut hφ_ratio hloc]
      with x hx
    exact hx.sub hc₀
  have hfatou : eLpNorm (fun x ↦ h x - c₀) 2 volume ≤
      atTop.liminf (fun n ↦ eLpNorm (fun x ↦ hn n x - c n) 2 volume) :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n ↦ ((h_smooth n).continuous.sub continuous_const).aestronglyMeasurable)
      (fun x ↦ h x - c₀) (hloc.aestronglyMeasurable.sub aestronglyMeasurable_const) hae_sub
  have hbound_n : ∀ n, eLpNorm (fun x ↦ hn n x - c n) 2 volume ≤
      ENNReal.ofReal (∫ x, ‖Dh x‖) := fun n ↦ by
    rw [← ENNReal.ofReal_toReal (hc_mem n).eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal ((hc_le n).trans (hDn_le n))
  have heLp_le : eLpNorm (fun x ↦ h x - c₀) 2 volume ≤ ENNReal.ofReal (∫ x, ‖Dh x‖) :=
    hfatou.trans <| liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ zero_le⟩ fun _ hb ↦
      (hb.and (Eventually.of_forall hbound_n)).exists.elim fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  have hmem₀ : MemLp (fun x ↦ h x - c₀) 2 volume := heLp_le.trans_lt ENNReal.ofReal_lt_top
  have hreal₀ : (eLpNorm (fun x ↦ h x - c₀) 2 volume).toReal ≤ ∫ x, ‖Dh x‖ := by
    calc (eLpNorm (fun x ↦ h x - c₀) 2 volume).toReal
        ≤ (ENNReal.ofReal (∫ x, ‖Dh x‖)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
      _ = ∫ x, ‖Dh x‖ := ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)
  exact ⟨c₀, ⟨hmem₀, hreal₀⟩, fun c' hc' ↦ const_eq_of_memLp_sub hc'.1 hmem₀⟩

/-! ### Part 3: Vanishing at infinity of Lipschitz `L^2(ℝ^2)` functions -/

/-- **Vanishing at infinity of Lipschitz `L^2(ℝ^2)` functions.** Every globally Lipschitz function
`h : EuclideanSpace ℝ (Fin 2) → ℝ` belonging to `L^2(ℝ^2)` tends to `0` along `Filter.cocompact`. -/
theorem tendsto_cocompact_zero_of_lipschitz_memLp_two
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K h) (hL2 : MemLp h 2 volume) :
    Filter.Tendsto h (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r : ℝ := ε / (2 * ((K : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  have hKr : (K : ℝ) * r < ε / 2 := by
    have hK1 : (K : ℝ) < (K : ℝ) + 1 := lt_add_one _
    have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    calc (K : ℝ) * r
        = (K : ℝ) / ((K : ℝ) + 1) * (ε / 2) := by
          simp only [r]
          field_simp
      _ < 1 * (ε / 2) := by
          gcongr
          exact (div_lt_one hpos).2 hK1
      _ = ε / 2 := one_mul _
  have havg_tend :
      Tendsto (TauCeti.ballAverage volume r h) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) :=
    TauCeti.tendsto_ballAverage_cocompact hL2 (by norm_num) (by simp) r
  have havg_ev :
      ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)),
        |TauCeti.ballAverage volume r h x| < ε / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 havg_tend (ε / 2) (half_pos hε)
  filter_upwards [havg_ev] with x hx
  have hdiff_le : |TauCeti.ballAverage volume r h x - h x| ≤ (K : ℝ) * r := by
    rw [TauCeti.ballAverage_sub_self (by norm_num) hL2 hr_pos x, ← Real.norm_eq_abs]
    have hpos_m : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) r) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume 0 hr_pos).ne' measure_ball_lt_top.ne
    have hint_diff : IntegrableOn (fun e ↦ h (x + e) - h x)
        (ball (0 : EuclideanSpace ℝ (Fin 2)) r) volume := by
      have hcont : Continuous (fun e ↦ h (x + e) - h x) :=
        (hLip.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall
    rw [setAverage_eq, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos_m, ← div_eq_inv_mul, div_le_iff₀ hpos_m]
    calc ‖∫ e in ball (0 : EuclideanSpace ℝ (Fin 2)) r, (h (x + e) - h x)‖
        ≤ ∫ e in ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖h (x + e) - h x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in ball (0 : EuclideanSpace ℝ (Fin 2)) r, (K : ℝ) * r := by
          refine setIntegral_mono_on hint_diff.norm
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun e he ↦ ?_
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          have h1 := hLip.dist_le_mul (x + e) x
          have hdx : dist (x + e) x = ‖e‖ := by simp [dist_eq_norm]
          rw [hdx] at h1
          have h2 : ‖e‖ ≤ r := by
            rw [mem_ball_zero_iff] at he
            exact he.le
          exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
      _ = (K : ℝ) * r * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) r) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [Real.dist_eq, sub_zero]
  have htri : |h x| ≤
      |TauCeti.ballAverage volume r h x| + |TauCeti.ballAverage volume r h x - h x| := by
    have := abs_sub_le (h x) (TauCeti.ballAverage volume r h x) 0
    rw [sub_zero, sub_zero, abs_sub_comm (h x)] at this
    linarith
  linarith

/-- **Vanishing at infinity of `C^1` functions in `L^2(ℝ^2)` with bounded gradient.** -/
theorem tendsto_cocompact_zero_of_contDiff_bdd_grad_memLp_two
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContDiff ℝ 1 h) (hbdd : ∃ M : ℝ, ∀ x, ‖gradient h x‖ ≤ M)
    (hL2 : MemLp h 2 volume) :
    Filter.Tendsto h (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hLip : LipschitzWith K h := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hh.differentiable one_ne_zero) fun x ↦ ?_
    change ‖fderiv ℝ h x‖ ≤ max M 0
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]
    exact (hM x).trans (le_max_left M 0)
  exact tendsto_cocompact_zero_of_lipschitz_memLp_two hLip hL2

/-! ### Part 4: Concrete nonconstant Gaussian witness -/

/-- **Non-vacuity witness for the planar homogeneous `W^{1,1}` Sobolev embedding.**
The smooth function `h(x) = exp(-‖x‖^2) + 1` on `EuclideanSpace ℝ (Fin 2)` is nonconstant, has
uniformly bounded and integrable gradient, admits `fderiv ℝ h` as its weak derivative on `ℝ^2`,
and satisfies `h - 1 ∈ L^2(ℝ^2)`, `‖h - 1‖_{L^2} ≤ ∫ ‖∇h‖`, and `h(x) - 1 → 0` at infinity with
unique nonzero constant `c = 1`. -/
theorem exists_nonconstant_planar_homogeneous_l1_witness :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ),
      ContDiff ℝ 1 h ∧
      Integrable (gradient h) volume ∧
      TauCeti.HasWeakFDerivOn volume ⊤ h (fderiv ℝ h) ∧
      (∃ M : ℝ, ∀ x, ‖gradient h x‖ ≤ M) ∧
      (∃ x y, h x ≠ h y) ∧
      c ≠ 0 ∧
      MemLp (fun x ↦ h x - c) 2 volume ∧
      (eLpNorm (fun x ↦ h x - c) 2 volume).toReal ≤ ∫ x, ‖gradient h x‖ ∧
      Filter.Tendsto (fun x ↦ h x - c) (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2) + 1
  have hsmooth : ContDiff ℝ 1 h := by
    have hsq : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    exact (hsq.neg.exp).add contDiff_const
  have hfderiv_eq : ∀ x, fderiv ℝ h x = (-2 * Real.exp (-‖x‖ ^ 2)) • innerSL ℝ x := by
    intro x
    have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x := by
      have hi := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      have hfun : (fun t : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ (id t) (id t)) =
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) :=
        funext fun y ↦ real_inner_self_eq_norm_sq y
      rw [hfun] at hi
      refine hi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [real_inner_comm, two_mul]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -‖y‖ ^ 2)
        (-((2 : ℝ) • innerSL ℝ x)) x := hnsq.neg
    have h2 : HasFDerivAt h (Real.exp (-‖x‖ ^ 2) • (-((2 : ℝ) • innerSL ℝ x))) x :=
      (h1.exp).add_const 1
    rw [h2.fderiv, smul_neg, smul_smul]
    ext v
    simp [mul_comm]
  have hgrad_norm : ∀ x, ‖gradient h x‖ = 2 * Real.exp (-‖x‖ ^ 2) * ‖x‖ := fun x ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hfderiv_eq x, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _), innerSL_apply_norm]
  have hgrad_bound : ∀ x, ‖gradient h x‖ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := fun x ↦ by
    rw [hgrad_norm x]
    have ht : ‖x‖ ≤ Real.exp (‖x‖ ^ 2 / 2) := by
      have h1 : ‖x‖ ≤ ‖x‖ ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (‖x‖ - 1)]
      exact h1.trans (Real.add_one_le_exp _)
    calc 2 * Real.exp (-‖x‖ ^ 2) * ‖x‖
        ≤ 2 * Real.exp (-‖x‖ ^ 2) * Real.exp (‖x‖ ^ 2 / 2) := by
          gcongr
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hgauss_int : ∀ a : ℝ, 0 < a →
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-a * ‖x‖ ^ 2)) volume := by
    intro a ha
    have hprod : Integrable
        (fun p : ℝ × ℝ ↦ Real.exp (-a * p.1 ^ 2) * Real.exp (-a * p.2 ^ 2))
        (volume.prod volume) :=
      (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)
    have hcomp := (measurePreserving_planarMeasEquiv.integrable_comp_emb
      planarMeasEquiv.measurableEmbedding).2 hprod
    refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
    have hnx : ‖x‖ ^ 2 = (planarMeasEquiv x).1 ^ 2 + (planarMeasEquiv x).2 ^ 2 := by
      simpa using norm_sq_planarMeasEquiv_symm (planarMeasEquiv x).1 (planarMeasEquiv x).2
    simp only [Function.comp_apply, ← Real.exp_add, hnx]
    congr 1
    ring
  have hgrad_int : Integrable (gradient h) volume := by
    refine ((hgauss_int (1 / 2) (by norm_num)).const_mul 2).mono' ?_ (ae_of_all _ hgrad_bound)
    have hcont_grad : Continuous (gradient h) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
        (hsmooth.continuous_fderiv one_ne_zero)
    exact hcont_grad.aestronglyMeasurable
  have hweak : TauCeti.HasWeakFDerivOn volume ⊤ h (fderiv ℝ h) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hsmooth.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ hsmooth.differentiable one_ne_zero x
  have hbdd : ∃ M : ℝ, ∀ x, ‖gradient h x‖ ≤ M := ⟨2, fun x ↦ by
    refine (hgrad_bound x).trans ?_
    have hexp : Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x‖])
    linarith⟩
  have hnonconst : ∃ x y, h x ≠ h y := by
    refine ⟨0, EuclideanSpace.single 0 1, ?_⟩
    simp only [h, norm_zero, norm_single_one]
    have hlt : Real.exp (-(1 : ℝ) ^ 2) < Real.exp (-(0 : ℝ) ^ 2) :=
      Real.exp_lt_exp.2 (by norm_num)
    linarith
  have hsub_sq_int : Integrable (fun x ↦ (h x - 1) ^ 2) volume := by
    refine (hgauss_int 2 (by norm_num)).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [h, add_sub_cancel_right, ← Real.exp_nat_mul]
    congr 1
    ring
  have hmem_one : MemLp (fun x ↦ h x - 1) 2 volume :=
    (memLp_two_iff_integrable_sq (hsmooth.continuous.sub continuous_const).aestronglyMeasurable).2
      hsub_sq_int
  obtain ⟨c', ⟨hc'_mem, hc'_le⟩, _⟩ :=
    existsUnique_const_sub_memLp_two_of_contDiff_integrable_grad hsmooth hgrad_int
  have hc'_eq : c' = 1 := const_eq_of_memLp_sub hc'_mem hmem_one
  subst hc'_eq
  have hvanish : Filter.Tendsto (fun x ↦ h x - 1)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    refine tendsto_cocompact_zero_of_contDiff_bdd_grad_memLp_two (hsmooth.sub contDiff_const) ?_
      hmem_one
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, fun x ↦ ?_⟩
    have hgsub : gradient (fun y ↦ h y - 1) x = gradient h x := by
      have hd := (hsmooth.differentiable one_ne_zero x).hasFDerivAt.sub_const 1
      simp [gradient, hd.fderiv]
    rw [hgsub]
    exact hM x
  exact ⟨h, 1, hsmooth, hgrad_int, hweak, hbdd, hnonconst, one_ne_zero, hmem_one, hc'_le, hvanish⟩

end Sobolev
