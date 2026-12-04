/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.MeasureTheory.Measure.Count.Topology
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Bochner.LocallyCompactGroup
import TauCeti.Analysis.Fourier.Pontryagin.DualEval
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular

/-!
# Measure Convolutions and Bochner Spectral Representation on LCA Groups

This module develops convolution with finite and probability Radon measures on locally compact
abelian (LCA) groups, together with the Bochner spectral representation on $L^2$ that replaces
dual Haar Plancherel without requiring a dual Haar measure or second countability.

For a measure $\nu$ on an additive group $G$ and a function $f : G \to \mathbb{C}$, the pointwise
convolution is $(f * \nu)(x) = \int_G f(x - y) \, d\nu(y)$. For $1 \le p < \infty$ and a finite
inner regular measure $\nu$ on a topological additive group $G$ carrying a right-invariant regular
locally finite measure $m$, integrating the strongly continuous translation action on
$L^p(G, m; \mathbb{C})$ yields a bounded linear operator `MeasureTheory.measureConvLp`. Its
Fourier–Stieltjes multiplier `MeasureTheory.measureFourier` is
$\widehat{\nu}(\chi) = \int_G \overline{\chi(y)} \, d\nu(y)$.

On an LCA group, Bochner's theorem applied to the continuous positive-definite correlation
$h \mapsto \langle \tau_h g, g \rangle_{L^2(m)}$ produces a finite inner regular spectral measure
$\sigma_g$ on $\widehat{G}$ of total mass $\|g\|_{L^2(m)}^2$. Fubini's theorem for finite inner
regular measures then yields the spectral inner-product formula, the averaged translation $L^2$
identity, and the Loewner-order comparison criteria for measure convolution operators.

## Main declarations

* `MeasureTheory.measureConv`: pointwise convolution `(f * ν)(x) = ∫ y, f (x - y) ∂ν`.
* `MeasureTheory.eLpNorm_measureConv_le`: $L^p$ contractivity of probability measure convolution
  for all $1 \le p \le \infty$.
* `MeasureTheory.norm_measureConv_sq_le`: pointwise Jensen inequality for probability convolutions.
* `MeasureTheory.ae_nonneg_measureConv`, `MeasureTheory.ae_le_one_measureConv`: positivity
  preservation and sub-Markov upper bound.
* `MeasureTheory.lintegral_measureConv_eq`: $L^1$ norm preservation for nonnegative integrable
  functions.
* `MeasureTheory.integral_measureConv_mul`: transpose identity with the reflected measure
  `ν.map Neg.neg`.
* `MeasureTheory.measureConvLp`: the bounded linear convolution operator on $L^p(G, m; \mathbb{C})$
  for $1 \le p < \infty$, with `MeasureTheory.measureConvLp_ae_eq_measureConv` and
  `MeasureTheory.adjoint_measureConvLp`.
* `MeasureTheory.measureFourier`: Fourier–Stieltjes transform $\widehat{\nu}(\chi)$ of a measure
  on an additive topological group, with `MeasureTheory.norm_measureFourier_le_one` and
  `MeasureTheory.measureFourier_map_neg`.
* `MeasureTheory.exists_spectralMeasure_l2_translate`: Bochner spectral measure of an $L^2$
  function on an LCA group.
* `MeasureTheory.inner_measureConvLp_eq_integral_measureFourier`: spectral inner-product
  representation for measure convolutions.
* `MeasureTheory.integral_norm_sub_translate_measureConvLp_sq`: Bochner averaged translation $L^2$
  identity.
* `MeasureTheory.isSelfAdjoint_measureConvLp_of_im_measureFourier_eq_zero`,
  `MeasureTheory.measureConvLp_nonneg_of_measureFourier_nonneg`,
  `MeasureTheory.measureConvLp_le_of_measureFourier_le`,
  `MeasureTheory.measureConvLp_le_one`: self-adjointness and Loewner order criteria.
-/

open Filter Set Topology ComplexConjugate
open scoped ENNReal ComplexOrder InnerProductSpace

namespace MeasureTheory

@[expose] public section

/-! ### Pointwise Measure Convolution -/

section MeasureConvBasic

variable {G : Type*} [Sub G] [MeasurableSpace G]

/-- Pointwise convolution `(f * ν)(x) = ∫ y, f (x - y) ∂ν` of a complex-valued function `f`
with a measure `ν`. -/
noncomputable def measureConv (f : G → ℂ) (ν : Measure G) (x : G) : ℂ :=
  ∫ y, f (x - y) ∂ν

/-- Definitional expansion of `measureConv` as a function. -/
theorem measureConv_def (f : G → ℂ) (ν : Measure G) :
    measureConv f ν = fun x ↦ ∫ y, f (x - y) ∂ν :=
  rfl

@[simp, grind =]
theorem measureConv_apply (f : G → ℂ) (ν : Measure G) (x : G) :
    measureConv f ν x = ∫ y, f (x - y) ∂ν :=
  rfl

theorem measureConv_zero (ν : Measure G) (x : G) : measureConv (0 : G → ℂ) ν x = 0 := by
  simp [measureConv_apply]

/-- Convolution of a constant function with a probability measure preserves the constant. -/
theorem measureConv_const (c : ℂ) (ν : Measure G) [IsProbabilityMeasure ν] (x : G) :
    measureConv (fun _ ↦ c) ν x = c := by
  simp [measureConv_apply]

/-- Pointwise measure convolution is homogeneous with respect to complex scalar multiplication. -/
theorem measureConv_smul (c : ℂ) (f : G → ℂ) (ν : Measure G) (x : G) :
    measureConv (c • f) ν x = c * measureConv f ν x := by
  simpa [measureConv_apply, smul_eq_mul] using integral_const_mul c (fun y ↦ f (x - y))

/-- Pointwise measure convolution is additive on integrable translates. -/
theorem measureConv_add {f g : G → ℂ} {ν : Measure G} {x : G}
    (hf : Integrable (fun y ↦ f (x - y)) ν) (hg : Integrable (fun y ↦ g (x - y)) ν) :
    measureConv (f + g) ν x = measureConv f ν x + measureConv g ν x := by
  simpa [measureConv_apply] using integral_add hf hg

/-- Convolution with a Dirac point mass evaluates at the shifted point. -/
theorem measureConv_dirac [MeasurableSingletonClass G] (f : G → ℂ) (a x : G) :
    measureConv f (Measure.dirac a) x = f (x - a) := by
  simp [measureConv_apply]

/-- **Pointwise Jensen inequality** for convolution with a probability measure:
`‖(f * ν)(x)‖ ^ 2 ≤ ∫ y, ‖f (x - y)‖ ^ 2 ∂ν`. -/
theorem norm_measureConv_sq_le {f : G → ℂ} {ν : Measure G} [IsProbabilityMeasure ν] {x : G}
    (hf : Integrable (fun y ↦ ‖f (x - y)‖ ^ 2) ν) :
    ‖measureConv f ν x‖ ^ 2 ≤ ∫ y, ‖f (x - y)‖ ^ 2 ∂ν := by
  have h1 : ‖measureConv f ν x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ y, ‖f (x - y)‖ₑ ^ (2 : ℝ) ∂ν :=
    calc ‖measureConv f ν x‖ₑ ^ (2 : ℝ)
        ≤ (∫⁻ y, ‖f (x - y)‖ₑ ∂ν) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num)
      _ ≤ ν Set.univ ^ ((2 : ℝ) - 1) * ∫⁻ y, ‖f (x - y)‖ₑ ^ (2 : ℝ) ∂ν :=
          TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (by norm_num)
      _ = ∫⁻ y, ‖f (x - y)‖ₑ ^ (2 : ℝ) ∂ν := by simp
  have h2 : ∫⁻ y, ‖f (x - y)‖ₑ ^ (2 : ℝ) ∂ν = ENNReal.ofReal (∫ y, ‖f (x - y)‖ ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h2, ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp h1

end MeasureConvBasic

section MeasureConvLpProperties

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableSub₂ G] [MeasurableAdd G]

private lemma complex_integral_nonneg_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    0 ≤ ∫ x, f x ∂μ := by
  by_cases hint : Integrable f μ
  · rw [Complex.nonneg_iff, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    exact ⟨integral_nonneg_of_ae (hf.mono fun _ hx ↦ (Complex.nonneg_iff.mp hx).1), by
      simpa using (integral_congr_ae (hf.mono fun _ hx ↦ (Complex.nonneg_iff.mp hx).2.symm)).symm⟩
  · rw [integral_undef hint]

private lemma complex_integral_le_one_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℂ} (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hf1 : ∀ᵐ x ∂μ, f x ≤ 1) :
    ∫ x, f x ∂μ ≤ 1 := by
  by_cases hint : Integrable f μ
  · rw [Complex.le_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint,
      Complex.one_re, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint,
      Complex.one_im]
    refine ⟨?_, by
      simpa using integral_congr_ae (hf0.mono fun _ hx ↦ (Complex.nonneg_iff.mp hx).2.symm)⟩
    simpa using integral_mono_ae (Complex.reCLM.integrable_comp hint) (integrable_const 1)
      (hf1.mono fun _ hx ↦ by simpa using (Complex.le_def.mp hx).1)
  · rw [integral_undef hint]; exact zero_le_one

private lemma quasiMeasurePreserving_sub_right {ν m : Measure G} [SFinite ν] [SFinite m]
    [m.IsAddRightInvariant] :
    QuasiMeasurePreserving (fun p : G × G ↦ p.1 - p.2) (m.prod ν) m :=
  QuasiMeasurePreserving.prod_of_left measurable_sub.aemeasurable
    (ae_of_all _ fun y ↦ (measurePreserving_sub_right m y).quasiMeasurePreserving)

/-- Pointwise convolution of an `m`-a.e. strongly measurable function with an `s`-finite measure is
`m`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_measureConv {ν m : Measure G} [SFinite ν] [SFinite m]
    [m.IsAddRightInvariant] {f : G → ℂ} (hf : AEStronglyMeasurable f m) :
    AEStronglyMeasurable (measureConv f ν) m :=
  (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_right (ν := ν))).integral_prod_right'

/-- **`Lᵖ` bound for convolution with a finite measure** for all `1 ≤ p ≤ ∞`:
`eLpNorm (f * ν) p m ≤ ν Set.univ * eLpNorm f p m`. -/
theorem eLpNorm_measureConv_le_mul {ν m : Measure G} [IsFiniteMeasure ν] [SFinite m]
    [m.IsAddRightInvariant] {f : G → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (measureConv f ν) p m ≤ ν Set.univ * eLpNorm f p m := by
  by_cases hν0 : ν = 0
  · subst hν0; have hz : measureConv f (0 : Measure G) = 0 := by ext x; simp
    simp [hz]
  by_cases hf : AEStronglyMeasurable f m
  · have hconv_meas := aestronglyMeasurable_measureConv (ν := ν) hf
    have hprod_meas := hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_right (ν := ν))
    by_cases hp_top : p = ∞
    · subst hp_top
      rw [eLpNorm_exponent_top hconv_meas, eLpNorm_exponent_top hf]
      have hae := Measure.ae_ae_of_ae_prod
        ((quasiMeasurePreserving_sub_right (ν := ν)).tendsto_ae.eventually
          (ae_le_eLpNormEssSup (f := f) (μ := m)))
      refine eLpNormEssSup_le_of_ae_eNorm_bound (hae.mono fun _ hx ↦ ?_)
      calc ‖measureConv f ν _‖ₑ
          ≤ ∫⁻ y, ‖f (_ - y)‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ _ : G, eLpNormEssSup f m ∂ν := lintegral_mono_ae hx
        _ = ν Set.univ * eLpNormEssSup f m := by rw [lintegral_const, mul_comm]
    · have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
      have hν_fin : ν Set.univ ≠ ∞ := measure_ne_top ν Set.univ
      have hν_real : ENNReal.ofReal (ν Set.univ).toReal = ν Set.univ := ENNReal.ofReal_toReal hν_fin
      rw [← hν_real]
      refine TauCeti.eLpNorm_le_eLpNorm_of_lintegral_rpow_le ENNReal.toReal_nonneg hp_top
        hconv_meas ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0.le, hν_real]
      calc ∫⁻ x, ‖measureConv f ν x‖ₑ ^ p.toReal ∂m
          ≤ ∫⁻ x, (∫⁻ y, ‖f (x - y)‖ₑ ∂ν) ^ p.toReal ∂m :=
            lintegral_mono fun _ ↦
              ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hr0.le
        _ ≤ ∫⁻ x, ν Set.univ ^ (p.toReal - 1) * ∫⁻ y, ‖f (x - y)‖ₑ ^ p.toReal ∂ν ∂m :=
            lintegral_mono fun _ ↦ TauCeti.rpow_lintegral_le_measure_univ_rpow_mul hr
        _ = ν Set.univ ^ (p.toReal - 1) * ∫⁻ x, ∫⁻ y, ‖f (x - y)‖ₑ ^ p.toReal ∂ν ∂m :=
            lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hr) hν_fin).ne
        _ = ν Set.univ ^ (p.toReal - 1) * ∫⁻ y, ∫⁻ x, ‖f (x - y)‖ₑ ^ p.toReal ∂m ∂ν := by
            rw [lintegral_lintegral_swap (hprod_meas.eNorm.pow_const p.toReal)]
        _ = ν Set.univ ^ (p.toReal - 1) * ∫⁻ _ : G, (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂m) ∂ν := by
            congr 1; exact lintegral_congr fun y ↦
              lintegral_sub_right_eq_self (μ := m) (fun x ↦ ‖f x‖ₑ ^ p.toReal) y
        _ = ν Set.univ ^ p.toReal * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂m := by
            rw [lintegral_const, mul_comm (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂m), ← mul_assoc]
            congr 1; nth_rw 2 [← ENNReal.rpow_one (ν Set.univ)]
            rw [← ENNReal.rpow_add_of_nonneg (p.toReal - 1) 1 (sub_nonneg.mpr hr) zero_le_one,
              sub_add_cancel]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (Measure.measure_univ_ne_zero.mpr hν0)]
    exact le_top

/-- **`Lᵖ` contractivity of convolution with a probability measure** for all `1 ≤ p ≤ ∞`:
`eLpNorm (f * ν) p m ≤ eLpNorm f p m`. -/
theorem eLpNorm_measureConv_le {ν m : Measure G} [IsProbabilityMeasure ν] [SFinite m]
    [m.IsAddRightInvariant] {f : G → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (measureConv f ν) p m ≤ eLpNorm f p m := by
  simpa using eLpNorm_measureConv_le_mul (ν := ν) (m := m) (f := f) hp

/-- Convolution with a finite measure preserves almost-everywhere nonnegativity
(in `ComplexOrder`). -/
theorem ae_nonneg_measureConv {ν m : Measure G} [IsFiniteMeasure ν] [SFinite m]
    [m.IsAddRightInvariant] {f : G → ℂ} (hf : ∀ᵐ x ∂m, 0 ≤ f x) :
    ∀ᵐ x ∂m, 0 ≤ measureConv f ν x :=
  (Measure.ae_ae_of_ae_prod
    ((quasiMeasurePreserving_sub_right (ν := ν)).tendsto_ae.eventually hf)).mono
      fun _ hx ↦ complex_integral_nonneg_of_ae hx

/-- Convolution with a probability measure preserves the sub-Markov bound `f ≤ 1` a.e. for
nonnegative functions. -/
theorem ae_le_one_measureConv {ν m : Measure G} [IsProbabilityMeasure ν] [SFinite m]
    [m.IsAddRightInvariant] {f : G → ℂ} (hf0 : ∀ᵐ x ∂m, 0 ≤ f x) (hf1 : ∀ᵐ x ∂m, f x ≤ 1) :
    ∀ᵐ x ∂m, measureConv f ν x ≤ 1 := by
  filter_upwards [Measure.ae_ae_of_ae_prod
      ((quasiMeasurePreserving_sub_right (ν := ν)).tendsto_ae.eventually hf0),
    Measure.ae_ae_of_ae_prod
      ((quasiMeasurePreserving_sub_right (ν := ν)).tendsto_ae.eventually hf1)] with _ hx0 hx1
  exact complex_integral_le_one_of_ae hx0 hx1

private lemma integrable_sub_prod_of_integrable {ν m : Measure G} [IsFiniteMeasure ν] [SFinite m]
    [m.IsAddRightInvariant] {f : G → ℂ} (hf : Integrable f m) :
    Integrable (fun p : G × G ↦ f (p.1 - p.2)) (m.prod ν) := by
  have hmeas := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_right (ν := ν))
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  change ∫⁻ p : G × G, ‖(f ∘ fun q : G × G ↦ q.1 - q.2) p‖ₑ ∂m.prod ν < ∞
  rw [lintegral_prod_symm _ hmeas.eNorm]
  simp_rw [Function.comp_apply, lintegral_sub_right_eq_self (fun x ↦ ‖f x‖ₑ), lintegral_const]
  exact ENNReal.mul_lt_top hf.2 (measure_lt_top ν Set.univ)

/-- Convolution with a probability measure preserves the Bochner integral of any integrable
function. -/
theorem integral_measureConv_eq {ν m : Measure G} [IsProbabilityMeasure ν] [SFinite m]
    [m.IsAddRightInvariant] {f : G → ℂ} (hf : Integrable f m) :
    ∫ x, measureConv f ν x ∂m = ∫ x, f x ∂m := by
  rw [measureConv_def, integral_integral_swap (integrable_sub_prod_of_integrable hf)]
  simp [integral_sub_right_eq_self]

/-- **$L^1$ norm preservation** for convolution of a nonnegative integrable function with a
probability measure: `∫⁻ x, ‖(f * ν)(x)‖ₑ ∂m = ∫⁻ x, ‖f x‖ₑ ∂m`. -/
theorem lintegral_measureConv_eq {ν m : Measure G} [IsProbabilityMeasure ν] [SFinite m]
    [m.IsAddRightInvariant] {f : G → ℂ} (hf : Integrable f m) (hf0 : ∀ᵐ x ∂m, 0 ≤ f x) :
    ∫⁻ x, ‖measureConv f ν x‖ₑ ∂m = ∫⁻ x, ‖f x‖ₑ ∂m := by
  have hconv_int : Integrable (measureConv f ν) m :=
    (integrable_sub_prod_of_integrable (ν := ν) hf).integral_prod_left
  have hnorm_eq : ∀ {z : ℂ}, 0 ≤ z → ‖z‖ = z.re := fun hz ↦ by
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hz
    rw [Complex.norm_def, Complex.normSq_apply, ← him, mul_zero, add_zero, Real.sqrt_mul_self hre]
  have hofReal : ∀ {h : G → ℂ}, Integrable h m →
      ∫⁻ x, ‖h x‖ₑ ∂m = ENNReal.ofReal (∫ x, ‖h x‖ ∂m) := fun hh ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal hh.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun _ ↦ (ofReal_norm _).symm
  rw [hofReal hconv_int, hofReal hf]
  congr 1
  calc ∫ x, ‖measureConv f ν x‖ ∂m
      = ∫ x, (measureConv f ν x).re ∂m :=
        integral_congr_ae ((ae_nonneg_measureConv hf0).mono fun _ hx ↦ hnorm_eq hx)
    _ = (∫ x, measureConv f ν x ∂m).re := Complex.reCLM.integral_comp_comm hconv_int
    _ = (∫ x, f x ∂m).re := by rw [integral_measureConv_eq hf]
    _ = ∫ x, (f x).re ∂m := (Complex.reCLM.integral_comp_comm hf).symm
    _ = ∫ x, ‖f x‖ ∂m := integral_congr_ae (hf0.mono fun _ hx ↦ (hnorm_eq hx).symm)

omit [MeasurableSub₂ G] [MeasurableAdd G] in
/-- **Transpose identity** for measure convolution: pairing `f * ν` with `g` equals pairing `f`
with `g * (ν.map Neg.neg)`. -/
theorem integral_measureConv_mul [MeasurableAdd₂ G] [MeasurableNeg G] {ν m : Measure G}
    [IsFiniteMeasure ν] [SFinite m] [m.IsAddRightInvariant] {f g : G → ℂ}
    (hf : AEStronglyMeasurable f m) (hg : AEStronglyMeasurable g m)
    (hfg : Integrable (fun p : G × G ↦ f (p.1 - p.2) * g p.1) (m.prod ν)) :
    ∫ x, measureConv f ν x * g x ∂m =
      ∫ x, f x * measureConv g (ν.map Neg.neg) x ∂m := by
  have hfg' : Integrable (fun p : G × G ↦ f p.1 * g (p.1 + p.2)) (m.prod ν) := by
    have hqmp := QuasiMeasurePreserving.prod_of_left (μ := m) (ν := ν)
      (f := fun p : G × G ↦ p.1 + p.2) measurable_add.aemeasurable
      (ae_of_all _ fun y ↦ (measurePreserving_add_right m y).quasiMeasurePreserving)
    have hm : AEStronglyMeasurable (fun p : G × G ↦ f p.1 * g (p.1 + p.2)) (m.prod ν) :=
      hf.comp_fst.mul (hg.comp_quasiMeasurePreserving hqmp)
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]
    have hfin := hfg.2
    rw [HasFiniteIntegral, lintegral_prod_symm _ hfg.aestronglyMeasurable.eNorm] at hfin
    refine lt_of_eq_of_lt (lintegral_congr fun y ↦ ?_) hfin
    exact (by simpa only [add_sub_cancel_right] using
      (lintegral_add_right_eq_self (μ := m) (fun x ↦ ‖f (x - y) * g x‖ₑ) y).symm :
        ∫⁻ x, ‖f (x - y) * g x‖ₑ ∂m = ∫⁻ x, ‖f x * g (x + y)‖ₑ ∂m).symm
  calc ∫ x, measureConv f ν x * g x ∂m
      = ∫ x, ∫ y, f (x - y) * g x ∂ν ∂m := integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [measureConv_apply, ← integral_mul_const])
    _ = ∫ y, ∫ x, f (x - y) * g x ∂m ∂ν := integral_integral_swap hfg
    _ = ∫ y, ∫ x, f x * g (x + y) ∂m ∂ν := integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; simpa only [add_sub_cancel_right] using
            (integral_add_right_eq_self (fun x ↦ f (x - y) * g x) y).symm)
    _ = ∫ x, ∫ y, f x * g (x + y) ∂ν ∂m := (integral_integral_swap hfg').symm
    _ = ∫ x, f x * measureConv g (ν.map Neg.neg) x ∂m := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [integral_const_mul, measureConv_apply]; congr 1
        by_cases hx : Integrable (fun y ↦ g (x + y)) ν
        · have hint_neg : Integrable (fun z ↦ g (x - z)) (ν.map Neg.neg) := by
            have h1 : Integrable (fun z ↦ g (x + -z)) (ν.map Neg.neg) :=
              (MeasurableEquiv.neg G).measurableEmbedding.integrable_map_iff.mpr <| by
                simpa [Function.comp_def] using hx
            exact h1.congr (ae_of_all _ fun _ ↦ by simp [sub_eq_add_neg])
          rw [integral_map measurable_neg.aemeasurable hint_neg.aestronglyMeasurable]
          simp [sub_eq_add_neg]
        · have hint_neg : ¬ Integrable (fun z ↦ g (x - z)) (ν.map Neg.neg) := fun h ↦
            hx (((MeasurableEquiv.neg G).measurableEmbedding.integrable_map_iff.mp
              ((Measure.map_congr (ae_of_all _ fun _ ↦ rfl)).symm ▸ h)).congr
              (ae_of_all _ fun _ ↦ by simp [sub_eq_add_neg]))
          rw [integral_undef hx, integral_undef hint_neg]

end MeasureConvLpProperties

/-! ### Bounded Convolution Operator on `Lᵖ` -/

section MeasureConvLp

/-- Pushing forward an inner regular Borel measure on a topological additive group along negation
preserves inner regularity. -/
instance instInnerRegularMapNeg {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.InnerRegular] : (ν.map Neg.neg).InnerRegular :=
  Measure.InnerRegular.map_of_continuous continuous_neg

variable {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma translateLp_smul {m : Measure G} [m.IsAddRightInvariant]
    (h : G) (c : ℂ) (g : Lp ℂ p m) :
    m.translateLp p h (c • g) = c • m.translateLp p h g := by
  apply Lp.ext
  filter_upwards [m.coeFn_translateLp h (c • g), Lp.coeFn_smul c (m.translateLp p h g),
    (measurePreserving_add_right m h).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g),
    m.coeFn_translateLp h g] with _ h1 h2 h3 h5
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h5
  rw [h1, h3, h2, h5]

private lemma integrable_translateLp_neg {ν m : Measure G} [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] (hp : p ≠ ∞) (g : Lp ℂ p m) :
    Integrable (fun y : G ↦ m.translateLp p (-y) g) ν :=
  Integrable.of_bound
    ((m.continuous_translateLp hp g).comp continuous_neg).aestronglyMeasurable_of_sigmaFinite
    ‖g‖ (ae_of_all _ fun y ↦ by rw [(m.translateLp p (-y)).norm_map])

/-- Convolution with a finite inner regular Borel measure `ν` as a continuous `ℂ`-linear operator
on `Lp ℂ p m` for `1 ≤ p < ∞`, defined by integrating the strongly continuous translation action:
`measureConvLp hp ν m g = ∫ y, m.translateLp p (-y) g ∂ν`. -/
noncomputable def measureConvLp (hp : p ≠ ∞) (ν m : Measure G) [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] :
    Lp ℂ p m →L[ℂ] Lp ℂ p m :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ y, m.translateLp p (-y) g ∂ν
      map_add' := fun f g ↦ by
        simp_rw [map_add]
        exact integral_add (integrable_translateLp_neg hp f) (integrable_translateLp_neg hp g)
      map_smul' := fun c g ↦ by
        simp_rw [RingHom.id_apply, translateLp_smul]; exact integral_smul c _ }
    (ν.real Set.univ)
    (fun g ↦ by
      calc ‖∫ y, m.translateLp p (-y) g ∂ν‖
          ≤ ∫ y, ‖m.translateLp p (-y) g‖ ∂ν := norm_integral_le_integral_norm _
        _ = ∫ _ : G, ‖g‖ ∂ν :=
            integral_congr_ae (ae_of_all _ fun y ↦ (m.translateLp p (-y)).norm_map g)
        _ = ν.real Set.univ * ‖g‖ := by rw [integral_const, smul_eq_mul])

/-- Definitional expansion of `measureConvLp` as a function on `Lp ℂ p m`. -/
theorem measureConvLp_def (hp : p ≠ ∞) (ν m : Measure G) [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] :
    (measureConvLp (p := p) hp ν m : Lp ℂ p m → Lp ℂ p m) =
      fun g ↦ ∫ y, m.translateLp p (-y) g ∂ν :=
  rfl

@[simp, grind =]
theorem measureConvLp_apply (hp : p ≠ ∞) (ν m : Measure G) [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] (g : Lp ℂ p m) :
    measureConvLp hp ν m g = ∫ y, m.translateLp p (-y) g ∂ν :=
  rfl

/-- The operator norm of `measureConvLp hp ν m` is bounded by the total mass `ν.real Set.univ`. -/
theorem norm_measureConvLp_le (hp : p ≠ ∞) (ν m : Measure G) [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] :
    ‖measureConvLp (p := p) hp ν m‖ ≤ ν.real Set.univ :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- Convolution with a probability measure is a contraction on `Lp ℂ p m` (`1 ≤ p < ∞`). -/
theorem norm_measureConvLp_le_one (hp : p ≠ ∞) (ν m : Measure G) [IsProbabilityMeasure ν]
    [ν.InnerRegularCompactLTTop] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] :
    ‖measureConvLp (p := p) hp ν m‖ ≤ 1 := by
  simpa using norm_measureConvLp_le (p := p) hp ν m

omit [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G] [Fact (1 ≤ p)] in
private lemma setIntegral_lp_norm_le {m : Measure G} {s : Set G} (hms : m s ≠ ∞)
    (hp1 : (1 : ℝ≥0∞) ≤ p) (hp : p ≠ ∞) (u : Lp ℂ p m) :
    ‖∫ x in s, u x ∂m‖ ≤ (m.real s) ^ (1 - 1 / p.toReal) * ‖u‖ := by
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hexp : 0 ≤ 1 - 1 / p.toReal := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hr)).mpr hr)
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := ⇑u) (μ := m.restrict s) hp1
    (Lp.aestronglyMeasurable u).restrict
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u).restrict,
    Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at hle
  have h1 : ‖∫ x in s, u x ∂m‖ₑ ≤ eLpNorm (⇑u) p m * m s ^ (1 - 1 / p.toReal) :=
    (eNorm_integral_le_lintegral_eNorm _).trans <| hle.trans <|
      mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u)
    (ENNReal.rpow_lt_top_of_nonneg hexp hms).ne) h1
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow, toReal_eNorm, mul_comm] at htoReal
  simpa [Measure.real_def] using htoReal

private lemma integrable_sub_prod_restrict [MeasurableSub₂ G] (hp : p ≠ ∞) {ν m : Measure G}
    [IsFiniteMeasure ν] [SFinite m] [m.IsAddRightInvariant] {s : Set G} (hms : m s < ∞)
    (g : Lp ℂ p m) :
    Integrable (fun q : G × G ↦ g (q.1 - q.2)) ((m.restrict s).prod ν) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hexp : 0 ≤ 1 - 1 / p.toReal := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hr)).mpr hr)
  have hmeas : AEStronglyMeasurable (fun q : G × G ↦ g (q.1 - q.2)) ((m.restrict s).prod ν) :=
    ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_right (ν := ν))).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  change ∫⁻ q : G × G, ‖(fun p : G × G ↦ g (p.1 - p.2)) q‖ₑ ∂(m.restrict s).prod ν < ∞
  rw [lintegral_prod_symm _ hmeas.eNorm]
  have hslice : ∀ y : G,
      ∫⁻ x in s, ‖g (x - y)‖ₑ ∂m ≤ eLpNorm (⇑g) p m * m s ^ (1 - 1 / p.toReal) := fun y ↦ by
    have htr_ae : (⇑(m.translateLp p (-y) g) : G → ℂ) =ᵐ[m] fun x ↦ g (x - y) :=
      (m.coeFn_translateLp (-y) g).mono fun _ hx ↦ by simpa [sub_eq_add_neg] using hx
    rw [lintegral_congr_ae (htr_ae.symm.restrict.mono fun _ hx ↦ congrArg (‖·‖ₑ) hx)]
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (f := ⇑(m.translateLp p (-y) g)) (μ := m.restrict s) hp1
      (Lp.aestronglyMeasurable _).restrict
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _).restrict,
      Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at hle
    calc ∫⁻ x in s, ‖(m.translateLp p (-y) g) x‖ₑ ∂m
        ≤ eLpNorm (⇑(m.translateLp p (-y) g)) p m * m s ^ (1 - 1 / p.toReal) :=
          hle.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
      _ = eLpNorm (⇑g) p m * m s ^ (1 - 1 / p.toReal) := by
          congr 1; rw [← MeasureTheory.Lp.eNorm_def, ← MeasureTheory.Lp.eNorm_def,
            (m.translateLp p (-y)).eNorm_map]
  calc ∫⁻ y, ∫⁻ x in s, ‖g (x - y)‖ₑ ∂m ∂ν
      ≤ ∫⁻ _ : G, eLpNorm (⇑g) p m * m s ^ (1 - 1 / p.toReal) ∂ν := lintegral_mono hslice
    _ = (eLpNorm (⇑g) p m * m s ^ (1 - 1 / p.toReal)) * ν Set.univ := lintegral_const _
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top g)
        (ENNReal.rpow_lt_top_of_nonneg hexp hms.ne)) (measure_lt_top ν Set.univ)

/-- The Bochner-integral `Lᵖ` convolution operator agrees almost everywhere with pointwise
measure convolution `measureConv`. -/
theorem measureConvLp_ae_eq_measureConv [MeasurableSub₂ G] (hp : p ≠ ∞) {ν m : Measure G}
    [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop] [SFinite m] [m.IsAddRightInvariant]
    [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m] (g : Lp ℂ p m) :
    ⇑(measureConvLp hp ν m g) =ᵐ[m] measureConv (⇑g) ν := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hconv_mem : MemLp (measureConv (⇑g) ν) p m :=
    (memLp_iff).mpr ((eLpNorm_measureConv_le_mul hp1).trans_lt
      (ENNReal.mul_lt_top (measure_lt_top ν Set.univ) (Lp.eLpNorm_lt_top g)))
  set h₂ : Lp ℂ p m := hconv_mem.toLp (measureConv (⇑g) ν)
  suffices h : (⇑(measureConvLp hp ν m g) : G → ℂ) =ᵐ[m] ⇑h₂ from h.trans hconv_mem.coeFn_toLp
  refine Lp.ae_eq_of_forall_setIntegral_eq (measureConvLp hp ν m g) h₂
    (zero_lt_one.trans_le hp1).ne' hp
    (fun s _ hms ↦ have : IsFiniteMeasure (m.restrict s) :=
        ⟨by simpa [Measure.restrict_apply_univ] using hms⟩
      ((Lp.memLp _).restrict s).integrable hp1)
    (fun s _ hms ↦ have : IsFiniteMeasure (m.restrict s) :=
        ⟨by simpa [Measure.restrict_apply_univ] using hms⟩
      ((Lp.memLp _).restrict s).integrable hp1)
    fun s _ hms ↦ ?_
  have : IsFiniteMeasure (m.restrict s) := ⟨by simpa [Measure.restrict_apply_univ] using hms⟩
  let Φ : Lp ℂ p m →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x in s, u x ∂m
      map_add' := fun u v ↦ by
        rw [integral_congr_ae (Lp.coeFn_add u v).restrict]
        exact integral_add (((Lp.memLp u).restrict s).integrable hp1)
          (((Lp.memLp v).restrict s).integrable hp1)
      map_smul' := fun c u ↦ by
        rw [integral_congr_ae (Lp.coeFn_smul c u).restrict]
        simpa using integral_const_mul c (fun x ↦ u x) (μ := m.restrict s) }
    ((m.real s) ^ (1 - 1 / p.toReal)) (setIntegral_lp_norm_le hms.ne hp1 hp)
  calc ∫ x in s, (measureConvLp hp ν m g) x ∂m
      = ∫ y, ∫ x in s, (m.translateLp p (-y) g) x ∂m ∂ν :=
        (Φ.integral_comp_comm (integrable_translateLp_neg hp g (ν := ν))).symm
    _ = ∫ y, ∫ x in s, g (x - y) ∂m ∂ν :=
        integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae <|
          (m.coeFn_translateLp (-y) g).restrict.mono fun _ hx ↦ by simpa [sub_eq_add_neg] using hx)
    _ = ∫ x in s, ∫ y, g (x - y) ∂ν ∂m :=
        (integral_integral_swap (integrable_sub_prod_restrict hp hms g)).symm
    _ = ∫ x in s, h₂ x ∂m := integral_congr_ae hconv_mem.coeFn_toLp.symm.restrict

/-- `measureConvLp` preserves almost-everywhere nonnegativity. -/
theorem measureConvLp_ae_nonneg [MeasurableSub₂ G] (hp : p ≠ ∞) {ν m : Measure G}
    [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop] [SFinite m] [m.IsAddRightInvariant]
    [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m] {g : Lp ℂ p m}
    (hg : ∀ᵐ x ∂m, 0 ≤ g x) :
    ∀ᵐ x ∂m, 0 ≤ (measureConvLp hp ν m g) x := by
  filter_upwards [measureConvLp_ae_eq_measureConv (ν := ν) hp g,
    ae_nonneg_measureConv (ν := ν) hg] with _ hx hpos; rwa [hx]

/-- `measureConvLp` with a probability measure preserves the sub-Markov bound `0 ≤ g ≤ 1` a.e. -/
theorem measureConvLp_ae_le_one [MeasurableSub₂ G] (hp : p ≠ ∞) {ν m : Measure G}
    [IsProbabilityMeasure ν] [ν.InnerRegularCompactLTTop] [SFinite m] [m.IsAddRightInvariant]
    [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m] {g : Lp ℂ p m}
    (hg0 : ∀ᵐ x ∂m, 0 ≤ g x) (hg1 : ∀ᵐ x ∂m, g x ≤ 1) :
    ∀ᵐ x ∂m, (measureConvLp hp ν m g) x ≤ 1 := by
  filter_upwards [measureConvLp_ae_eq_measureConv (ν := ν) hp g,
    ae_le_one_measureConv (ν := ν) hg0 hg1] with _ hx hle; rwa [hx]

/-- `measureConvLp` is monotone with respect to almost-everywhere inequality in `ℂ`. -/
theorem measureConvLp_ae_mono [MeasurableSub₂ G] (hp : p ≠ ∞) {ν m : Measure G}
    [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop] [SFinite m] [m.IsAddRightInvariant]
    [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m] {f g : Lp ℂ p m}
    (hfg : ∀ᵐ x ∂m, f x ≤ g x) :
    ∀ᵐ x ∂m, (measureConvLp hp ν m f) x ≤ (measureConvLp hp ν m g) x := by
  have hdiff : ∀ᵐ x ∂m, 0 ≤ (g - f) x := by
    filter_upwards [Lp.coeFn_sub g f, hfg] with _ hsub hle
    rw [hsub, Pi.sub_apply]; exact sub_nonneg.mpr hle
  filter_upwards [measureConvLp_ae_nonneg (ν := ν) hp hdiff,
    Lp.coeFn_sub (measureConvLp hp ν m g) (measureConvLp hp ν m f)] with _ hx hsub
  rw [map_sub] at hx; rw [hsub, Pi.sub_apply] at hx; exact sub_nonneg.mp hx

/-- On `L¹`, convolution with a probability measure preserves the norm of nonnegative functions. -/
theorem norm_measureConvLp_one_eq [MeasurableSub₂ G] {ν m : Measure G}
    [IsProbabilityMeasure ν] [ν.InnerRegularCompactLTTop] [SFinite m] [m.IsAddRightInvariant]
    [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m] {g : Lp ℂ 1 m}
    (hg : ∀ᵐ x ∂m, 0 ≤ g x) :
    ‖measureConvLp ENNReal.one_ne_top ν m g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  congr 1
  exact (lintegral_congr_ae ((measureConvLp_ae_eq_measureConv (ν := ν) ENNReal.one_ne_top g).mono
    fun _ hx ↦ congrArg (‖·‖ₑ) hx)).trans (lintegral_measureConv_eq (L1.integrable_coeFn g) hg)

private lemma inner_translateLp_eq {m : Measure G} [m.IsAddRightInvariant]
    (h : G) (u v : Lp ℂ 2 m) :
    ⟪m.translateLp 2 h u, m.translateLp 2 h v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  trans ∫ x, ⟪u (x + h), v (x + h)⟫_ℂ ∂m
  · refine integral_congr_ae ?_
    filter_upwards [m.coeFn_translateLp h u, m.coeFn_translateLp h v] with _ hu hv
    rw [hu, hv]; rfl
  · exact integral_add_right_eq_self (fun x ↦ ⟪u x, v x⟫_ℂ) h

private lemma inner_translateLp_left {m : Measure G} [m.IsAddRightInvariant]
    (h : G) (u v : Lp ℂ 2 m) :
    ⟪m.translateLp 2 h u, v⟫_ℂ = ⟪u, m.translateLp 2 (-h) v⟫_ℂ := by
  calc ⟪m.translateLp 2 h u, v⟫_ℂ
      = ⟪m.translateLp 2 (-h) (m.translateLp 2 h u), m.translateLp 2 (-h) v⟫_ℂ :=
        (inner_translateLp_eq (-h) _ _).symm
    _ = ⟪u, m.translateLp 2 (-h) v⟫_ℂ := by
        rw [← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add,
          neg_add_cancel, Measure.translateLp_zero]

omit [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G] in
private lemma inner_left_integral_comm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : Measure G} {f : α → Lp ℂ 2 m} (hf : Integrable f μ) (w : Lp ℂ 2 m) :
    ⟪∫ a, f a ∂μ, w⟫_ℂ = ∫ a, ⟪f a, w⟫_ℂ ∂μ := by
  let φ : Lp ℂ 2 m →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun u ↦ ⟪u, w⟫_ℂ
          map_add' := fun u v ↦ inner_add_left u v w
          map_smul' := fun r u ↦ by
            simp only [RingHom.id_apply]
            change ⟪(r : ℂ) • u, w⟫_ℂ = (r : ℂ) • ⟪u, w⟫_ℂ
            rw [inner_smul_left, Complex.conj_ofReal]; rfl }
      cont := continuous_id.inner continuous_const }
  simpa [φ] using (φ.integral_comp_comm hf).symm

/-- **Adjoint of `measureConvLp` on `L²`**: the Hilbert-space adjoint of convolution with `ν` is
convolution with the reflected measure `ν.map Neg.neg`. -/
theorem adjoint_measureConvLp {ν m : Measure G} [IsFiniteMeasure ν] [ν.InnerRegular]
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m] :
    ContinuousLinearMap.adjoint (measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m) =
      measureConvLp (p := 2) ENNReal.ofNat_ne_top (ν.map Neg.neg) m := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro f g
  rw [measureConvLp_apply, measureConvLp_apply]
  change ⟪∫ z, m.translateLp 2 (-z) f ∂(ν.map Neg.neg), g⟫_ℂ =
    ⟪f, ∫ y, m.translateLp 2 (-y) g ∂ν⟫_ℂ
  have hright :
      ⟪f, ∫ y, m.translateLp 2 (-y) g ∂ν⟫_ℂ = ∫ y, ⟪f, m.translateLp 2 (-y) g⟫_ℂ ∂ν := by
    simpa using ((innerSL ℂ f).integral_comp_comm
      (integrable_translateLp_neg (p := 2) ENNReal.ofNat_ne_top g (ν := ν))).symm
  rw [inner_left_integral_comm
      (integrable_translateLp_neg (p := 2) ENNReal.ofNat_ne_top f (ν := ν.map Neg.neg)), hright]
  have hcont_z : Continuous fun z : G ↦ ⟪m.translateLp 2 (-z) f, g⟫_ℂ :=
    ((m.continuous_translateLp ENNReal.ofNat_ne_top f).comp continuous_neg).inner continuous_const
  rw [integral_map continuous_neg.measurable.aemeasurable hcont_z.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [neg_neg, inner_translateLp_left])

end MeasureConvLp

/-! ### Fourier–Stieltjes Transform of a Measure -/

section MeasureFourier

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- Fourier–Stieltjes transform of a measure `ν` on an additive topological group `G`, evaluated
at a Pontryagin character `χ`: `measureFourier ν χ = ∫ y, star (χ (.ofAdd y) : ℂ) ∂ν`. -/
noncomputable def measureFourier (ν : Measure G) (χ : PontryaginDual (Multiplicative G)) : ℂ :=
  ∫ y, star (χ (.ofAdd y) : ℂ) ∂ν

/-- Definitional expansion of `measureFourier` as a function on the Pontryagin dual. -/
theorem measureFourier_def (ν : Measure G) :
    measureFourier ν = fun χ ↦ ∫ y, star (χ (.ofAdd y) : ℂ) ∂ν :=
  rfl

@[simp, grind =]
theorem measureFourier_apply (ν : Measure G) (χ : PontryaginDual (Multiplicative G)) :
    measureFourier ν χ = ∫ y, star (χ (.ofAdd y) : ℂ) ∂ν :=
  rfl

theorem measureFourier_one (ν : Measure G) : measureFourier ν 1 = (ν.real Set.univ : ℂ) := by
  simp [measureFourier_apply]

theorem measureFourier_dirac [MeasurableSingletonClass G] (y : G)
    (χ : PontryaginDual (Multiplicative G)) :
    measureFourier (Measure.dirac y) χ = star (χ (.ofAdd y) : ℂ) := by
  simp [measureFourier_apply]

/-- The Fourier–Stieltjes transform of a finite measure is bounded by its total mass. -/
theorem norm_measureFourier_le (ν : Measure G) [IsFiniteMeasure ν]
    (χ : PontryaginDual (Multiplicative G)) :
    ‖measureFourier ν χ‖ ≤ ν.real Set.univ := by
  rw [measureFourier_apply]
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (C := 1) (ae_of_all _ fun _ ↦ by simp)

/-- The Fourier–Stieltjes transform of a probability measure has modulus at most `1`. -/
theorem norm_measureFourier_le_one (ν : Measure G) [IsProbabilityMeasure ν]
    (χ : PontryaginDual (Multiplicative G)) :
    ‖measureFourier ν χ‖ ≤ 1 := by
  simpa using norm_measureFourier_le ν χ

/-- The Fourier–Stieltjes transform of the reflected measure `ν.map Neg.neg` is the complex
conjugate of `measureFourier ν`. -/
theorem measureFourier_map_neg [IsTopologicalAddGroup G] [BorelSpace G] (ν : Measure G)
    (χ : PontryaginDual (Multiplicative G)) :
    measureFourier (ν.map Neg.neg) χ = star (measureFourier ν χ) := by
  have hcont : Continuous fun y : G ↦ star (χ (.ofAdd y) : ℂ) :=
    continuous_star.comp (continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd))
  rw [measureFourier_apply, measureFourier_apply,
    integral_map continuous_neg.measurable.aemeasurable hcont.aestronglyMeasurable]
  change ∫ x, (starRingEnd ℂ) (χ (Multiplicative.ofAdd (-x)) : ℂ) ∂ν =
    (starRingEnd ℂ) (∫ y, (starRingEnd ℂ) (χ (Multiplicative.ofAdd y) : ℂ) ∂ν)
  rw [← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [ofAdd_neg, map_inv, Circle.coe_inv_eq_conj, Complex.conj_conj])

end MeasureFourier

/-! ### Bochner Spectral Representation & Averaged Translation `L²` Identity -/

section BochnerSpectral

private lemma aestronglyMeasurable_prod_of_continuous {X Y : Type*}
    [TopologicalSpace X] [RegularSpace X] [LocallyCompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [RegularSpace Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    [μ.InnerRegular] [IsFiniteMeasure ν] [ν.InnerRegular] {F : X × Y → ℂ} (hF : Continuous F) :
    AEStronglyMeasurable F (μ.prod ν) := by
  choose K₀ _ hK₀_comp _ hK₀_lt using fun n : ℕ ↦
    MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt (μ := μ)
      (measure_ne_top μ Set.univ) (ε := (n + 1 : ℝ≥0∞)⁻¹) (by simp)
  choose L₀ _ hL₀_comp _ hL₀_lt using fun n : ℕ ↦
    MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt (μ := ν)
      (measure_ne_top ν Set.univ) (ε := (n + 1 : ℝ≥0∞)⁻¹) (by simp)
  let K : ℕ → Set X := fun n ↦ ⋃ i ≤ n, K₀ i
  let L : ℕ → Set Y := fun n ↦ ⋃ i ≤ n, L₀ i
  choose χ hχ1 _ hχs _ using fun n : ℕ ↦
    exists_continuous_one_zero_of_isCompact
      (((Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hK₀_comp i).prod
        ((Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hL₀_comp i))
      isClosed_empty (disjoint_empty _)
  have hsm : ∀ n, AEStronglyMeasurable (fun p : X × Y ↦ (χ n p : ℂ) * F p) (μ.prod ν) := fun n ↦
    (((hχs n).comp_left Complex.ofReal_zero).mul_right.stronglyMeasurable_of_prod
      ((Complex.continuous_ofReal.comp (χ n).continuous).mul hF)).aestronglyMeasurable
  have htend : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ν Set.univ + μ Set.univ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa using (ENNReal.Tendsto.mul_const h0 (Or.inr (measure_ne_top ν Set.univ))).add
      (ENNReal.Tendsto.const_mul h0 (Or.inr (measure_ne_top μ Set.univ)))
  have hSc : (μ.prod ν) (⋃ n, K n ×ˢ L n)ᶜ = 0 := by
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' htend fun n ↦ ?_)
    have hsub : (⋃ n, K n ×ˢ L n)ᶜ ⊆
        (Set.univ \ K₀ n) ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.univ \ L₀ n) := by
      intro p hp
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_prod, not_and_or] at hp
      rcases hp n with hx | hy
      · exact Or.inl ⟨⟨trivial, fun h ↦ hx (Set.mem_iUnion₂.mpr ⟨n, le_rfl, h⟩)⟩, trivial⟩
      · exact Or.inr ⟨trivial, ⟨trivial, fun h ↦ hy (Set.mem_iUnion₂.mpr ⟨n, le_rfl, h⟩)⟩⟩
    calc (μ.prod ν) (⋃ n, K n ×ˢ L n)ᶜ
        ≤ (μ.prod ν) ((Set.univ \ K₀ n) ×ˢ Set.univ) +
            (μ.prod ν) (Set.univ ×ˢ (Set.univ \ L₀ n)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ (Set.univ \ K₀ n) * ν Set.univ + μ Set.univ * ν (Set.univ \ L₀ n) := by
          rw [Measure.prod_prod, Measure.prod_prod]
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ν Set.univ + μ Set.univ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
          · simpa [Nat.cast_add, Nat.cast_one] using (hK₀_lt n).le
          · simpa [Nat.cast_add, Nat.cast_one] using (hL₀_lt n).le
  refine aestronglyMeasurable_of_tendsto_ae atTop hsm ?_
  have hmemS : ∀ᵐ p ∂(μ.prod ν), p ∈ ⋃ n, K n ×ˢ L n := by
    rw [ae_iff]; simpa [Set.compl_def] using hSc
  refine hmemS.mono fun p hp ↦ ?_
  rcases Set.mem_iUnion.mp hp with ⟨N, hNx, hNy⟩
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  have hmem : p ∈ K k ×ˢ L k :=
    ⟨let ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hNx; Set.mem_iUnion₂.mpr ⟨i, hi.trans hk, hxi⟩,
     let ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hNy; Set.mem_iUnion₂.mpr ⟨i, hi.trans hk, hyi⟩⟩
  dsimp only
  have h1 : χ k p = 1 := hχ1 k (by simpa [K, L] using hmem)
  rw [h1, Complex.ofReal_one, one_mul]

private lemma continuous_dualEval_add {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] :
    Continuous (fun p : G × PontryaginDual (Multiplicative G) ↦ (p.2 (.ofAdd p.1) : ℂ)) :=
  (continuous_subtype_val.comp
    ((continuous_eval (F := Multiplicative G →ₜ* Circle)).comp continuous_swap)).comp
      (continuous_ofAdd.prodMap continuous_id)

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]

private lemma aestronglyMeasurable_dualEval_prod (ν : Measure G) [IsFiniteMeasure ν]
    [ν.InnerRegular] (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    [σ.toMeasure.InnerRegular] :
    AEStronglyMeasurable
      (fun p : G × PontryaginDual (Multiplicative G) ↦ (p.2 (.ofAdd p.1) : ℂ))
      (ν.prod σ.toMeasure) :=
  aestronglyMeasurable_prod_of_continuous continuous_dualEval_add

private lemma integrable_star_dualEval_prod (ν : Measure G) [IsFiniteMeasure ν]
    [ν.InnerRegular] (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    [σ.toMeasure.InnerRegular] :
    Integrable
      (fun p : G × PontryaginDual (Multiplicative G) ↦ star (p.2 (.ofAdd p.1) : ℂ))
      (ν.prod σ.toMeasure) :=
  Integrable.of_bound (aestronglyMeasurable_dualEval_prod ν σ).star 1
    (ae_of_all _ fun _ ↦ by simp)

private lemma integrable_measureFourier (ν : Measure G) [IsFiniteMeasure ν] [ν.InnerRegular]
    (σ : FiniteMeasure (PontryaginDual (Multiplicative G))) [σ.toMeasure.InnerRegular] :
    Integrable (measureFourier ν) σ.toMeasure := by
  simpa [measureFourier_def] using (integrable_star_dualEval_prod ν σ).integral_prod_right

private lemma integrable_star_measureFourier (ν : Measure G) [IsFiniteMeasure ν] [ν.InnerRegular]
    (σ : FiniteMeasure (PontryaginDual (Multiplicative G))) [σ.toMeasure.InnerRegular] :
    Integrable (fun χ ↦ star (measureFourier ν χ)) σ.toMeasure :=
  Integrable.of_bound (integrable_measureFourier ν σ).aestronglyMeasurable.star
    (ν.real Set.univ) (ae_of_all _ fun χ ↦ by simpa using norm_measureFourier_le ν χ)

/-- **Bochner spectral measure for `L²` translation** on an LCA group: for any `g : Lp ℂ 2 m`,
there exists a finite inner regular Borel measure `σ` on the Pontryagin dual with total mass
`‖g‖ ^ 2` representing the translation correlation `h ↦ ⟪m.translateLp 2 (-h) g, g⟫_ℂ`. -/
theorem exists_spectralMeasure_l2_translate (m : Measure G)
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    (g : Lp ℂ 2 m) :
    ∃ σ : FiniteMeasure (PontryaginDual (Multiplicative G)),
      σ.toMeasure.InnerRegular ∧
      σ.toMeasure.real Set.univ = ‖g‖ ^ 2 ∧
      ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ.toMeasure = ⟪m.translateLp 2 (-h) g, g⟫_ℂ := by
  let φ : G → ℂ := fun h ↦ ⟪m.translateLp 2 (-h) g, g⟫_ℂ
  have hcont : Continuous φ :=
    ((m.continuous_translateLp ENNReal.ofNat_ne_top g).comp continuous_neg).inner continuous_const
  have hpd : TauCeti.IsPositiveDefiniteSub φ := by
    rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
    intro n c v
    let w : Lp ℂ 2 m := ∑ i : Fin n, conj (c i) • m.translateLp 2 (-v i) g
    have hw : ⟪w, w⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * φ (v i - v j) := by
      simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum,
        Complex.conj_conj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have htr : ⟪m.translateLp 2 (-v i) g, m.translateLp 2 (-v j) g⟫_ℂ = φ (v i - v j) := by
        calc ⟪m.translateLp 2 (-v i) g, m.translateLp 2 (-v j) g⟫_ℂ
            = ⟪m.translateLp 2 (v j) (m.translateLp 2 (-v i) g),
                m.translateLp 2 (v j) (m.translateLp 2 (-v j) g)⟫_ℂ :=
              (inner_translateLp_eq (v j) _ _).symm
          _ = ⟪m.translateLp 2 (-(v i - v j)) g, g⟫_ℂ := by
              rw [← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add,
                ← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add,
                add_neg_cancel, Measure.translateLp_zero]
              congr 2; abel_nf
      rw [htr]; ring
    rw [← hw, Complex.nonneg_iff]
    have hself : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.coe_algebraMap]
    exact ⟨by simpa using (inner_self_nonneg (𝕜 := ℂ) (x := w)),
      by rw [hself, Complex.ofReal_im]⟩
  obtain ⟨σ, hσreg, hσeq⟩ := hpd.exists_pontryaginMeasureTransform_eq_of_continuousAt
    hcont.continuousAt
  refine ⟨σ, hσreg, ?_, fun h ↦ by
    have hh := congrFun hσeq h; rwa [FiniteMeasure.pontryaginMeasureTransform_apply] at hh⟩
  have h0 := congrFun hσeq 0
  rw [FiniteMeasure.pontryaginMeasureTransform_zero] at h0
  simp only [φ, neg_zero, Measure.translateLp_zero, inner_self_eq_norm_sq_to_K,
    Complex.coe_algebraMap] at h0
  exact_mod_cast h0

/-- **Spectral inner-product identity** (right slot): for any finite inner regular measure `ν` and
Bochner spectral measure `σ` of `g : Lp ℂ 2 m`,
`⟪g, measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m g⟫_ℂ = ∫ χ, measureFourier ν χ ∂σ`. -/
theorem inner_measureConvLp_eq_integral_measureFourier {ν m : Measure G}
    [IsFiniteMeasure ν] [ν.InnerRegular]
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    {g : Lp ℂ 2 m} (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    [σ.toMeasure.InnerRegular]
    (hσ : ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ.toMeasure = ⟪m.translateLp 2 (-h) g, g⟫_ℂ) :
    ⟪g, measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m g⟫_ℂ =
      ∫ χ, measureFourier ν χ ∂σ.toMeasure := by
  have h1 : ⟪g, measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m g⟫_ℂ =
      ∫ y, ⟪g, m.translateLp 2 (-y) g⟫_ℂ ∂ν := by
    simpa [measureConvLp_apply] using ((innerSL ℂ g).integral_comp_comm
      (integrable_translateLp_neg (p := 2) ENNReal.ofNat_ne_top g (ν := ν))).symm
  rw [h1]
  have h2 : ∀ y : G, ⟪g, m.translateLp 2 (-y) g⟫_ℂ =
      ∫ χ, star (χ (.ofAdd y) : ℂ) ∂σ.toMeasure := fun y ↦ by
    calc ⟪g, m.translateLp 2 (-y) g⟫_ℂ
        = ⟪m.translateLp 2 (-(-y)) g, g⟫_ℂ := by rw [inner_translateLp_left, neg_neg]
      _ = ∫ χ, (χ (.ofAdd (-y)) : ℂ) ∂σ.toMeasure := (hσ (-y)).symm
      _ = ∫ χ, star (χ (.ofAdd y) : ℂ) ∂σ.toMeasure :=
          integral_congr_ae (ae_of_all _ fun _ ↦ by
            dsimp only; rw [ofAdd_neg, map_inv, Circle.coe_inv_eq_conj, RCLike.star_def])
  simp_rw [h2, measureFourier_def]
  exact integral_integral_swap (integrable_star_dualEval_prod ν σ)

/-- **Spectral inner-product identity** (left slot): for any finite inner regular measure `ν` and
Bochner spectral measure `σ` of `g : Lp ℂ 2 m`,
`⟪measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m g, g⟫_ℂ = ∫ χ, star (measureFourier ν χ) ∂σ`. -/
theorem inner_measureConvLp_left_eq_integral_star_measureFourier {ν m : Measure G}
    [IsFiniteMeasure ν] [ν.InnerRegular]
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    {g : Lp ℂ 2 m} (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    [σ.toMeasure.InnerRegular]
    (hσ : ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ.toMeasure = ⟪m.translateLp 2 (-h) g, g⟫_ℂ) :
    ⟪measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m g, g⟫_ℂ =
      ∫ χ, star (measureFourier ν χ) ∂σ.toMeasure := by
  rw [← inner_conj_symm, inner_measureConvLp_eq_integral_measureFourier σ hσ]
  change (starRingEnd ℂ) (∫ χ, measureFourier ν χ ∂σ.toMeasure) =
    ∫ χ, (starRingEnd ℂ) (measureFourier ν χ) ∂σ.toMeasure
  exact (integral_conj (f := measureFourier ν)).symm

private lemma inner_measureConvLp_translateLp_measureConvLp {ν₁ ν₂ m : Measure G}
    [IsFiniteMeasure ν₁] [ν₁.InnerRegular] [IsFiniteMeasure ν₂] [ν₂.InnerRegular]
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    {g : Lp ℂ 2 m} (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    [σ.toMeasure.InnerRegular]
    (hσ : ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ.toMeasure = ⟪m.translateLp 2 (-h) g, g⟫_ℂ)
    (y : G) :
    ⟪measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₁ m g,
        m.translateLp 2 (-y) (measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂ m g)⟫_ℂ =
      ∫ χ, star (measureFourier ν₁ χ) * measureFourier ν₂ χ *
        star (χ (.ofAdd y) : ℂ) ∂σ.toMeasure := by
  have hint₁ := integrable_translateLp_neg (p := 2) ENNReal.ofNat_ne_top g (ν := ν₁)
  have hint₂ := integrable_translateLp_neg (p := 2) ENNReal.ofNat_ne_top g (ν := ν₂)
  set h₂ := m.translateLp 2 (-y) (measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂ m g)
  have htr_h₂ : h₂ = ∫ v, m.translateLp 2 (-(y + v)) g ∂ν₂ := by
    have hcomm := (m.translateLp (F := ℂ) 2 (-y)).toLinearIsometry.toContinuousLinearMap
      |>.integral_comp_comm hint₂
    change (m.translateLp (F := ℂ) 2 (-y)).toLinearIsometry.toContinuousLinearMap
      (∫ v, m.translateLp 2 (-v) g ∂ν₂) = _
    rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    change m.translateLp 2 (-y) (m.translateLp 2 (-v) g) = m.translateLp 2 (-(y + v)) g
    rw [← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add]; congr 1; abel_nf
  have hint₂' : Integrable (fun v : G ↦ m.translateLp 2 (-(y + v)) g) ν₂ := by
    have hcont : Continuous fun v : G ↦ m.translateLp 2 (-(y + v)) g :=
      (m.continuous_translateLp ENNReal.ofNat_ne_top g).comp
        (continuous_neg.comp (continuous_const.add continuous_id))
    exact Integrable.of_bound hcont.aestronglyMeasurable_of_sigmaFinite ‖g‖
      (ae_of_all _ fun v ↦ by rw [(m.translateLp 2 (-(y + v))).norm_map])
  have hinner_u : ∀ u : G, ⟪m.translateLp 2 (-u) g, h₂⟫_ℂ =
      ∫ χ, (χ (.ofAdd u) : ℂ) * measureFourier ν₂ χ * star (χ (.ofAdd y) : ℂ) ∂σ.toMeasure := by
    intro u
    have hcomm_u := ((innerSL ℂ (m.translateLp 2 (-u) g)).integral_comp_comm hint₂').symm
    rw [htr_h₂]
    change (innerSL ℂ (m.translateLp 2 (-u) g)) (∫ v, m.translateLp 2 (-(y + v)) g ∂ν₂) = _
    rw [hcomm_u]; simp only [innerSL_apply_apply]
    have hker : ∀ v : G, ⟪m.translateLp 2 (-u) g, m.translateLp 2 (-(y + v)) g⟫_ℂ =
        ∫ χ, (χ (.ofAdd u) : ℂ) * star (χ (.ofAdd v) : ℂ) *
          star (χ (.ofAdd y) : ℂ) ∂σ.toMeasure := fun v ↦ by
      have htr : ⟪m.translateLp 2 (-u) g, m.translateLp 2 (-(y + v)) g⟫_ℂ =
          ⟪m.translateLp 2 (-(u - v - y)) g, g⟫_ℂ := by
        calc ⟪m.translateLp 2 (-u) g, m.translateLp 2 (-(y + v)) g⟫_ℂ
            = ⟪m.translateLp 2 (y + v) (m.translateLp 2 (-u) g),
                m.translateLp 2 (y + v) (m.translateLp 2 (-(y + v)) g)⟫_ℂ :=
              (inner_translateLp_eq (y + v) _ _).symm
          _ = ⟪m.translateLp 2 (-(u - v - y)) g, g⟫_ℂ := by
              rw [← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add,
                ← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add,
                add_neg_cancel, Measure.translateLp_zero]
              congr 2; abel_nf
      rw [htr, ← hσ (u - v - y)]
      refine integral_congr_ae (ae_of_all _ fun χ ↦ ?_)
      dsimp only
      have hadd : Multiplicative.ofAdd (u - v - y) =
          Multiplicative.ofAdd u * (Multiplicative.ofAdd v)⁻¹ * (Multiplicative.ofAdd y)⁻¹ := by
        rw [← ofAdd_neg, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add, sub_eq_add_neg, sub_eq_add_neg]
      rw [hadd, map_mul, map_mul, map_inv, map_inv, Circle.coe_mul, Circle.coe_mul,
        Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj]; rfl
    simp_rw [hker]
    have hprod_int : Integrable (fun q : G × PontryaginDual (Multiplicative G) ↦
        (q.2 (.ofAdd u) : ℂ) * star (q.2 (.ofAdd q.1) : ℂ) *
          star (q.2 (.ofAdd y) : ℂ)) (ν₂.prod σ.toMeasure) := by
      have hm1 := aestronglyMeasurable_prod_of_continuous (μ := ν₂) (ν := σ.toMeasure)
        ((TauCeti.PontryaginDual.continuous_coe_eval_const (Multiplicative.ofAdd u)).comp
          continuous_snd)
      have hm3 := aestronglyMeasurable_prod_of_continuous (μ := ν₂) (ν := σ.toMeasure)
        (continuous_star.comp ((TauCeti.PontryaginDual.continuous_coe_eval_const
          (Multiplicative.ofAdd y)).comp continuous_snd))
      exact Integrable.of_bound ((hm1.mul (aestronglyMeasurable_dualEval_prod ν₂ σ).star).mul hm3)
        1 (ae_of_all _ fun _ ↦ by simp)
    rw [integral_integral_swap hprod_int]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [integral_mul_const, integral_const_mul, measureFourier_apply])
  rw [measureConvLp_apply, inner_left_integral_comm hint₁]
  simp_rw [hinner_u]
  have hprod_int₁ : Integrable (fun q : G × PontryaginDual (Multiplicative G) ↦
      (q.2 (.ofAdd q.1) : ℂ) * measureFourier ν₂ q.2 *
        star (q.2 (.ofAdd y) : ℂ)) (ν₁.prod σ.toMeasure) := by
    have hm3 := aestronglyMeasurable_prod_of_continuous (μ := ν₁) (ν := σ.toMeasure)
      (continuous_star.comp ((TauCeti.PontryaginDual.continuous_coe_eval_const
        (Multiplicative.ofAdd y)).comp continuous_snd))
    refine Integrable.of_bound
      (((aestronglyMeasurable_dualEval_prod ν₁ σ).mul
        (integrable_measureFourier ν₂ σ).aestronglyMeasurable.comp_snd).mul hm3)
      (ν₂.real Set.univ) (ae_of_all _ fun q ↦ by
        simp only [norm_mul, Circle.norm_coe, norm_star, one_mul, mul_one]
        exact norm_measureFourier_le ν₂ q.2)
  rw [integral_integral_swap hprod_int₁]
  refine integral_congr_ae (ae_of_all _ fun χ ↦ ?_)
  dsimp only; rw [integral_mul_const, integral_mul_const]; congr 2
  rw [measureFourier_apply]
  change ∫ u, (χ (Multiplicative.ofAdd u) : ℂ) ∂ν₁ =
    (starRingEnd ℂ) (∫ u, (starRingEnd ℂ) (χ (Multiplicative.ofAdd u) : ℂ) ∂ν₁)
  rw [← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [Complex.conj_conj])

/-- **Spectral sesquilinear identity** for two measure convolutions:
`⟪T_{ν₁} g, T_{ν₂} g⟫_ℂ = ∫ χ, star (measureFourier ν₁ χ) * measureFourier ν₂ χ ∂σ`. -/
theorem inner_measureConvLp_measureConvLp_eq {ν₁ ν₂ m : Measure G}
    [IsFiniteMeasure ν₁] [ν₁.InnerRegular] [IsFiniteMeasure ν₂] [ν₂.InnerRegular]
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    {g : Lp ℂ 2 m} (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    [σ.toMeasure.InnerRegular]
    (hσ : ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ.toMeasure = ⟪m.translateLp 2 (-h) g, g⟫_ℂ) :
    ⟪measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₁ m g,
        measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂ m g⟫_ℂ =
      ∫ χ, star (measureFourier ν₁ χ) * measureFourier ν₂ χ ∂σ.toMeasure := by
  simpa using inner_measureConvLp_translateLp_measureConvLp (ν₁ := ν₁) (ν₂ := ν₂) σ hσ 0

/-- **Spectral `L²` norm identity** for measure convolution:
`‖measureConvLp ν m g‖ ^ 2 = ∫ χ, ‖measureFourier ν χ‖ ^ 2 ∂σ.toMeasure`. -/
theorem norm_measureConvLp_sq_eq {ν m : Measure G} [IsFiniteMeasure ν] [ν.InnerRegular]
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    {g : Lp ℂ 2 m} (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    [σ.toMeasure.InnerRegular]
    (hσ : ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ.toMeasure = ⟪m.translateLp 2 (-h) g, g⟫_ℂ) :
    ‖measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m g‖ ^ 2 =
      ∫ χ, ‖measureFourier ν χ‖ ^ 2 ∂σ.toMeasure := by
  have h := congrArg Complex.re
    (inner_measureConvLp_measureConvLp_eq (ν₁ := ν) (ν₂ := ν) σ hσ)
  have hself : ⟪measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m g,
      measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m g⟫_ℂ =
      ((‖measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m g‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.coe_algebraMap]
  rw [hself, Complex.ofReal_re] at h
  have hm := (integrable_measureFourier ν σ).aestronglyMeasurable
  have hint : Integrable (fun χ ↦ star (measureFourier ν χ) * measureFourier ν χ) σ.toMeasure :=
    Integrable.of_bound (hm.star.mul hm) (ν.real Set.univ ^ 2) (ae_of_all _ fun χ ↦ by
      rw [norm_mul, norm_star, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_measureFourier_le ν χ) 2)
  rw [h, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [Complex.reCLM_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq])

/-- **Bochner averaged translation `L²` identity**: for a probability Radon measure `νₖ`, a finite
Radon measure `νₙ` on an LCA group, and any Bochner spectral measure `σ` of `g : Lp ℂ 2 m`,
the `νₖ`-averaged squared `L²` translation discrepancy of `T_{νₙ} g` equals
`2 * ∫ χ, (1 - measureFourier νₖ χ).re * ‖measureFourier νₙ χ‖ ^ 2 ∂σ`. -/
theorem integral_norm_sub_translate_measureConvLp_sq {νₖ νₙ m : Measure G}
    [IsProbabilityMeasure νₖ] [νₖ.InnerRegular] [IsFiniteMeasure νₙ] [νₙ.InnerRegular]
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    {g : Lp ℂ 2 m} (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    [σ.toMeasure.InnerRegular]
    (hσ : ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ.toMeasure = ⟪m.translateLp 2 (-h) g, g⟫_ℂ) :
    ∫ y, ‖measureConvLp (p := 2) ENNReal.ofNat_ne_top νₙ m g -
        m.translateLp 2 (-y) (measureConvLp (p := 2) ENNReal.ofNat_ne_top νₙ m g)‖ ^ 2 ∂νₖ =
      2 * ∫ χ, (1 - measureFourier νₖ χ).re * ‖measureFourier νₙ χ‖ ^ 2 ∂σ.toMeasure := by
  set h := measureConvLp (p := 2) ENNReal.ofNat_ne_top νₙ m g
  have hm_n := (integrable_measureFourier νₙ σ).aestronglyMeasurable
  have hint_n2 : Integrable (fun χ ↦ ‖measureFourier νₙ χ‖ ^ 2) σ.toMeasure :=
    Integrable.of_bound (hm_n.norm.pow 2) (νₙ.real Set.univ ^ 2) (ae_of_all _ fun χ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_measureFourier_le νₙ χ) 2)
  have hpt : ∀ y : G, ‖h - m.translateLp 2 (-y) h‖ ^ 2 =
      2 * ∫ χ, (1 - star (χ (.ofAdd y) : ℂ)).re * ‖measureFourier νₙ χ‖ ^ 2 ∂σ.toMeasure := by
    intro y
    rw [norm_sub_sq (𝕜 := ℂ), (m.translateLp 2 (-y)).norm_map]
    have hinner := congrArg Complex.re
      (inner_measureConvLp_translateLp_measureConvLp (ν₁ := νₙ) (ν₂ := νₙ) σ hσ y)
    have hcont_y := continuous_star.comp
      (TauCeti.PontryaginDual.continuous_coe_eval_const (Multiplicative.ofAdd y))
    have hint_y : Integrable (fun χ ↦ star (measureFourier νₙ χ) * measureFourier νₙ χ *
        star (χ (.ofAdd y) : ℂ)) σ.toMeasure :=
      Integrable.of_bound ((hm_n.star.mul hm_n).mul hcont_y.aestronglyMeasurable)
        (νₙ.real Set.univ ^ 2) (ae_of_all _ fun χ ↦ by
          simp only [norm_mul, norm_star, Circle.norm_coe, mul_one, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_measureFourier_le νₙ χ) 2)
    change (⟪h, m.translateLp 2 (-y) h⟫_ℂ).re = _ at hinner
    have hre_y : (⟪h, m.translateLp 2 (-y) h⟫_ℂ).re =
        ∫ χ, (star (χ (.ofAdd y) : ℂ)).re * ‖measureFourier νₙ χ‖ ^ 2 ∂σ.toMeasure := by
      rw [hinner, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_y]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only; rw [Complex.reCLM_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, mul_comm])
    have hint_re_y : Integrable (fun χ ↦ (star (χ (.ofAdd y) : ℂ)).re *
        ‖measureFourier νₙ χ‖ ^ 2) σ.toMeasure :=
      Integrable.of_bound ((Complex.continuous_re.comp hcont_y).aestronglyMeasurable.mul
        (hm_n.norm.pow 2)) (νₙ.real Set.univ ^ 2) (ae_of_all _ fun χ ↦ by
          rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), ← one_mul (νₙ.real Set.univ ^ 2)]
          exact mul_le_mul ((Complex.abs_re_le_norm _).trans (by simp))
            (pow_le_pow_left₀ (norm_nonneg _) (norm_measureFourier_le νₙ χ) 2)
            (sq_nonneg _) zero_le_one)
    have hlin : ‖h‖ ^ 2 - 2 * RCLike.re ⟪h, m.translateLp 2 (-y) h⟫_ℂ + ‖h‖ ^ 2 =
        2 * (‖h‖ ^ 2 - (⟪h, m.translateLp 2 (-y) h⟫_ℂ).re) := by
      change ‖h‖ ^ 2 - 2 * (⟪h, m.translateLp 2 (-y) h⟫_ℂ).re + ‖h‖ ^ 2 = _; ring
    rw [hlin, norm_measureConvLp_sq_eq σ hσ, hre_y, ← integral_sub hint_n2 hint_re_y]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [Complex.sub_re, Complex.one_re, sub_mul]; ring)
  simp_rw [hpt, integral_const_mul]; congr 1
  have hprod_int : Integrable (fun q : G × PontryaginDual (Multiplicative G) ↦
      (1 - star (q.2 (.ofAdd q.1) : ℂ)).re * ‖measureFourier νₙ q.2‖ ^ 2)
      (νₖ.prod σ.toMeasure) := by
    have hm1 := Complex.continuous_re.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const (b := (1 : ℂ))).sub
        (aestronglyMeasurable_dualEval_prod νₖ σ).star)
    refine Integrable.of_bound (hm1.mul (hm_n.norm.pow 2).comp_snd)
      (2 * νₙ.real Set.univ ^ 2) (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (by norm_num)))
      (pow_le_pow_left₀ (norm_nonneg _) (norm_measureFourier_le νₙ q.2) 2)
      (sq_nonneg _) (by norm_num)
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (ae_of_all _ fun χ ↦ ?_)
  dsimp only; rw [integral_mul_const]; congr 1
  have hint_star : Integrable (fun y : G ↦ star (χ (.ofAdd y) : ℂ)) νₖ :=
    Integrable.of_bound (continuous_star.comp
      (continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd))).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ by simp)
  calc ∫ y, (1 - star (χ (.ofAdd y) : ℂ)).re ∂νₖ
      = (∫ y, ((1 : ℂ) - star (χ (.ofAdd y) : ℂ)) ∂νₖ).re :=
        Complex.reCLM.integral_comp_comm ((integrable_const (1 : ℂ)).sub hint_star)
    _ = (1 - measureFourier νₖ χ).re := by
        rw [integral_sub (integrable_const (1 : ℂ)) hint_star, integral_const,
          probReal_univ, one_smul, measureFourier_apply]

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [BorelSpace G]
  [BorelSpace (PontryaginDual (Multiplicative G))] in
private lemma isPositive_of_spectral_nonneg {m : Measure G}
    (T : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m)
    (hT : ∀ g : Lp ℂ 2 m, ∃ (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
      (F : PontryaginDual (Multiplicative G) → ℂ),
      Integrable F σ.toMeasure ∧ (∀ χ, 0 ≤ F χ) ∧ ⟪T g, g⟫_ℂ = ∫ χ, F χ ∂σ.toMeasure) :
    T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro g
  obtain ⟨σ, F, _, hFnonneg, hinner⟩ := hT g
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp
    (hinner ▸ complex_integral_nonneg_of_ae (ae_of_all _ hFnonneg))
  exact ⟨Complex.ext rfl (by simpa using him), hre⟩

/-- A finite Radon measure whose Fourier–Stieltjes transform is real-valued induces a self-adjoint
convolution operator on `L²`. -/
theorem isSelfAdjoint_measureConvLp_of_im_measureFourier_eq_zero {ν m : Measure G}
    [IsFiniteMeasure ν] [ν.InnerRegular]
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    (hν : ∀ χ : PontryaginDual (Multiplicative G), (measureFourier ν χ).im = 0) :
    IsSelfAdjoint (measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    LinearMap.isSymmetric_iff_inner_map_self_real]
  intro g
  obtain ⟨σ, hσreg, -, hσ⟩ := exists_spectralMeasure_l2_translate m g
  have him : (⟪measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m g, g⟫_ℂ).im = 0 := by
    rw [inner_measureConvLp_left_eq_integral_star_measureFourier (ν := ν) σ hσ,
      ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm (integrable_star_measureFourier ν σ)]
    have hzero : ∀ χ, Complex.imCLM (star (measureFourier ν χ)) = 0 := fun χ ↦ by
      change (star (measureFourier ν χ)).im = 0
      rw [RCLike.star_def, Complex.conj_im, hν χ, neg_zero]
    simp_rw [hzero, integral_zero]
  exact Complex.conj_eq_iff_re.mpr (Complex.ext rfl (by simpa using him.symm))

/-- A finite Radon measure with nonnegative Fourier–Stieltjes transform (`0 ≤ measureFourier ν χ`
in the complex partial order) induces a positive (`0 ≤ T`) convolution operator on `L²`. -/
theorem measureConvLp_nonneg_of_measureFourier_nonneg {ν m : Measure G}
    [IsFiniteMeasure ν] [ν.InnerRegular]
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    (hν : ∀ χ : PontryaginDual (Multiplicative G), 0 ≤ measureFourier ν χ) :
    0 ≤ measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine isPositive_of_spectral_nonneg _ fun g ↦ ?_
  obtain ⟨σ, hσreg, -, hσ⟩ := exists_spectralMeasure_l2_translate m g
  refine ⟨σ, fun χ ↦ star (measureFourier ν χ), integrable_star_measureFourier ν σ,
    fun χ ↦ Complex.nonneg_iff.mpr
      ⟨by simpa [RCLike.star_def] using (Complex.nonneg_iff.mp (hν χ)).1,
      by have him := (Complex.nonneg_iff.mp (hν χ)).2.symm
         change 0 = (star (measureFourier ν χ)).im
         rw [RCLike.star_def, Complex.conj_im, him, neg_zero]⟩,
    inner_measureConvLp_left_eq_integral_star_measureFourier (ν := ν) σ hσ⟩

/-- **Loewner order comparison** for measure convolution operators: if
`measureFourier ν₂ χ ≤ measureFourier ν₁ χ` pointwise (in `ComplexOrder`), then
`measureConvLp ν₂ ≤ measureConvLp ν₁` on `L²`. -/
theorem measureConvLp_le_of_measureFourier_le {ν₁ ν₂ m : Measure G}
    [IsFiniteMeasure ν₁] [ν₁.InnerRegular] [IsFiniteMeasure ν₂] [ν₂.InnerRegular]
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    (hν : ∀ χ : PontryaginDual (Multiplicative G), measureFourier ν₂ χ ≤ measureFourier ν₁ χ) :
    measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂ m ≤
      measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₁ m := by
  rw [ContinuousLinearMap.le_def]
  refine isPositive_of_spectral_nonneg _ fun g ↦ ?_
  obtain ⟨σ, hσreg, -, hσ⟩ := exists_spectralMeasure_l2_translate m g
  refine ⟨σ, fun χ ↦ star (measureFourier ν₁ χ) - star (measureFourier ν₂ χ),
    (integrable_star_measureFourier ν₁ σ).sub (integrable_star_measureFourier ν₂ σ),
    fun χ ↦ Complex.nonneg_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · have hre := (Complex.le_def.mp (hν χ)).1
    simp only [Complex.sub_re, RCLike.star_def, Complex.conj_re]; linarith
  · have him := (Complex.le_def.mp (hν χ)).2
    change 0 = ((starRingEnd ℂ) (measureFourier ν₁ χ) - (starRingEnd ℂ) (measureFourier ν₂ χ)).im
    rw [Complex.sub_im, Complex.conj_im, Complex.conj_im, him, sub_self]
  · rw [sub_apply, inner_sub_left,
      inner_measureConvLp_left_eq_integral_star_measureFourier (ν := ν₁) σ hσ,
      inner_measureConvLp_left_eq_integral_star_measureFourier (ν := ν₂) σ hσ,
      integral_sub (integrable_star_measureFourier ν₁ σ) (integrable_star_measureFourier ν₂ σ)]

/-- Every probability Radon measure with real Fourier–Stieltjes transform induces a convolution
operator `T ≤ 1` in the Loewner order on `L²`. -/
theorem measureConvLp_le_one {ν m : Measure G}
    [IsProbabilityMeasure ν] [ν.InnerRegular]
    [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    (hν : ∀ χ : PontryaginDual (Multiplicative G), (measureFourier ν χ).im = 0) :
    measureConvLp (p := 2) ENNReal.ofNat_ne_top ν m ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  refine isPositive_of_spectral_nonneg _ fun g ↦ ?_
  obtain ⟨σ, hσreg, hσmass, hσ⟩ := exists_spectralMeasure_l2_translate m g
  refine ⟨σ, fun χ ↦ (1 : ℂ) - star (measureFourier ν χ),
    (integrable_const (1 : ℂ)).sub (integrable_star_measureFourier ν σ),
    fun χ ↦ Complex.nonneg_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · have hle := (Complex.re_le_norm _).trans (norm_measureFourier_le_one ν χ)
    simp only [Complex.sub_re, Complex.one_re, RCLike.star_def, Complex.conj_re]; linarith
  · change 0 = ((1 : ℂ) - star (measureFourier ν χ)).im
    rw [Complex.sub_im, Complex.one_im, RCLike.star_def, Complex.conj_im, hν χ, neg_zero, sub_self]
  · have hself : ⟪g, g⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.coe_algebraMap]
    rw [sub_apply, one_apply_eq_self, inner_sub_left, hself, ← hσmass,
      inner_measureConvLp_left_eq_integral_star_measureFourier (ν := ν) σ hσ,
      integral_sub (integrable_const (1 : ℂ)) (integrable_star_measureFourier ν σ)]
    simp [integral_const]

end BochnerSpectral

/-! ### Nontrivial Witnesses on `ℤ` -/

section Witnesses

private lemma memLp_single_indicator_count_int (k : ℤ) :
    MemLp (fun x : ℤ ↦ if x = k then (1 : ℂ) else 0) 2 (Measure.count : Measure ℤ) := by
  have heq : (fun x : ℤ ↦ if x = k then (1 : ℂ) else 0) =
      ({k} : Set ℤ).indicator (fun _ ↦ (1 : ℂ)) := by ext x; simp [Set.indicator_apply]
  rw [heq]
  exact memLp_indicator_const 2 (measurableSet_singleton k).nullMeasurableSet 1 (Or.inr (by simp))

/-- Nontrivial witness for `measureConv` on `ℤ`: convolution of the indicator of `0` with
`Measure.dirac 1` evaluates to `1` at `1` and `0` at `0`. -/
theorem exists_measureConv_int_witness :
    ∃ (f : ℤ → ℂ) (ν : Measure ℤ),
      IsProbabilityMeasure ν ∧
      measureConv f ν (1 : ℤ) = 1 ∧
      measureConv f ν (0 : ℤ) = 0 :=
  ⟨fun x ↦ if x = 0 then 1 else 0, Measure.dirac (1 : ℤ), inferInstance, by simp, by simp⟩

/-- Positive witness for `measureFourier` and `measureConvLp` Loewner order on `ℤ`:
the symmetric lazy random walk measure `ν = (1/2) • dirac 0 + (1/4) • dirac 1 + (1/4) • dirac (-1)`
has `0 ≤ measureFourier ν χ ≤ 1` for every character `χ`, hence satisfies `0 ≤ T_ν ≤ 1` on
`L²(ℤ, Measure.count)`. -/
theorem exists_measureConvLp_nonneg_le_one_int_witness :
    ∃ (ν : Measure ℤ) (_ : IsFiniteMeasure ν) (_ : ν.InnerRegularCompactLTTop),
      IsProbabilityMeasure ν ∧
      (∀ χ : PontryaginDual (Multiplicative ℤ), 0 ≤ measureFourier ν χ) ∧
      (0 : Lp ℂ 2 (Measure.count : Measure ℤ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure ℤ)) ≤
        measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure ℤ) ∧
      measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure ℤ) ≤ 1 := by
  borelize (PontryaginDual (Multiplicative ℤ))
  let ν : Measure ℤ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (4⁻¹ : ℝ≥0∞) • Measure.dirac (-1))
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    have h4 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
        (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_mul]
    rw [h4, ENNReal.inv_two_add_inv_two]
  have hfourier : ∀ χ : PontryaginDual (Multiplicative ℤ), 0 ≤ measureFourier ν χ := by
    intro χ
    have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℤ)) := ⟨by simp [ENNReal.inv_lt_top]⟩
    have : IsFiniteMeasure ((4⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℤ)) := ⟨by simp [ENNReal.inv_lt_top]⟩
    have : IsFiniteMeasure ((4⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℤ)) := ⟨by simp [ENNReal.inv_lt_top]⟩
    have hint : ∀ (μ : Measure ℤ) [IsFiniteMeasure μ],
        Integrable (fun y : ℤ ↦ star (χ (.ofAdd y) : ℂ)) μ := fun μ _ ↦
      Integrable.of_bound continuous_of_discreteTopology.aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by simp)
    have hval : measureFourier ν χ = ((1 / 2 + (χ (.ofAdd (1 : ℤ)) : ℂ).re / 2 : ℝ) : ℂ) := by
      rw [measureFourier_apply, integral_add_measure (hint _) (hint _),
        integral_add_measure (hint _) (hint _), integral_smul_measure, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
      simp only [ofAdd_zero, map_one, Circle.coe_one, star_one, ofAdd_neg, map_inv,
        Circle.coe_inv_eq_conj, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.real_smul,
        RCLike.star_def, Complex.conj_conj]
      apply Complex.ext
      · simp; ring
      · simp
    rw [hval, Complex.nonneg_iff]
    have hre : -1 ≤ (χ (.ofAdd (1 : ℤ)) : ℂ).re :=
      neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (by simp))
    exact ⟨by simp only [Complex.ofReal_re]; linarith, rfl⟩
  exact ⟨ν, inferInstance, inferInstance, hprob, hfourier,
    measureConvLp_nonneg_of_measureFourier_nonneg hfourier,
    measureConvLp_le_one fun χ ↦ (Complex.nonneg_iff.mp (hfourier χ)).2.symm⟩

/-- Negative witness on `ℤ`: `Measure.dirac 1` has a character where `measureFourier = -1`, and
its convolution operator on `L²(ℤ, Measure.count)` is neither self-adjoint nor positive. -/
theorem exists_measureConvLp_not_selfAdjoint_int_witness :
    ∃ (ν : Measure ℤ) (_ : IsFiniteMeasure ν) (_ : ν.InnerRegularCompactLTTop)
      (χ : PontryaginDual (Multiplicative ℤ)),
      IsProbabilityMeasure ν ∧
      measureFourier ν χ = -1 ∧
      ¬ IsSelfAdjoint (measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure ℤ)) ∧
      ¬ (0 : Lp ℂ 2 (Measure.count : Measure ℤ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure ℤ)) ≤
        measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure ℤ) := by
  let χ : PontryaginDual (Multiplicative ℤ) :=
    { toFun := fun x ↦ if Even (Multiplicative.toAdd x) then (1 : Circle) else (-1 : Circle)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, Int.even_add]
        by_cases hx : Even (Multiplicative.toAdd x) <;>
          by_cases hy : Even (Multiplicative.toAdd y) <;> simp [hx, hy]
      continuous_toFun := continuous_of_discreteTopology }
  have hnot_sa : ¬ IsSelfAdjoint
      (measureConvLp (p := 2) ENNReal.ofNat_ne_top (Measure.dirac (1 : ℤ))
        (Measure.count : Measure ℤ)) := by
    intro hsa
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    let f₀ : ℤ → ℂ := fun x ↦ if x = 0 then 1 else 0
    let f₁ : ℤ → ℂ := fun x ↦ if x = 1 then 1 else 0
    have hf₀ := memLp_single_indicator_count_int 0
    have hf₁ := memLp_single_indicator_count_int 1
    let g₀ : Lp ℂ 2 (Measure.count : Measure ℤ) := hf₀.toLp f₀
    let g₁ : Lp ℂ 2 (Measure.count : Measure ℤ) := hf₁.toLp f₁
    have hT₀ : measureConvLp (p := 2) ENNReal.ofNat_ne_top (Measure.dirac (1 : ℤ))
        (Measure.count : Measure ℤ) g₀ = g₁ := by
      rw [measureConvLp_apply, integral_dirac]
      apply Lp.ext
      filter_upwards [(Measure.count : Measure ℤ).coeFn_translateLp (-1) g₀,
        (measurePreserving_add_right (Measure.count : Measure ℤ)
          (-1)).quasiMeasurePreserving.ae_eq_comp hf₀.coeFn_toLp,
        hf₁.coeFn_toLp] with x h1 h2 h3
      simp only [Function.comp_apply] at h1 h2 h3
      rw [h1, h2, h3]
      by_cases hx : x = 1
      · subst hx; simp
      · have hx' : x + -1 ≠ 0 := by omega
        simp [hx, hx']
    have hT₁ : ⟪g₀, measureConvLp (p := 2) ENNReal.ofNat_ne_top (Measure.dirac (1 : ℤ))
        (Measure.count : Measure ℤ) g₁⟫_ℂ = 0 := by
      rw [measureConvLp_apply, integral_dirac, L2.inner_def]
      have hzero : ∀ x : ℤ,
          (Measure.count.translateLp 2 (-1) g₁) x * (starRingEnd ℂ) (g₀ x) = 0 := fun x ↦ by
        have hx0 : g₀ x = f₀ x := Measure.ae_count_iff.mp hf₀.coeFn_toLp x
        have hx1 : (Measure.count.translateLp 2 (-1) g₁) x = f₁ (x + -1) := by
          have h1 := Measure.ae_count_iff.mp
            ((Measure.count : Measure ℤ).coeFn_translateLp (-1) g₁) x
          have h2 := Measure.ae_count_iff.mp hf₁.coeFn_toLp (x + -1)
          simpa [Function.comp_apply] using h1.trans h2
        rw [hx0, hx1]
        by_cases hx : x = 0
        · subst hx; simp [f₀, f₁]
        · simp [f₀, hx]
      simp [RCLike.inner_apply, hzero]
    have hinner₁ : ⟪g₁, g₁⟫_ℂ = 1 := by
      rw [L2.inner_def, integral_countable (L2.integrable_inner g₁ g₁), tsum_eq_single (1 : ℤ)]
      · have h1 : g₁ 1 = 1 := by simpa [f₁] using Measure.ae_count_iff.mp hf₁.coeFn_toLp 1
        simp [h1]
      · intro x hx
        have hx' : g₁ x = 0 := by simpa [f₁, hx] using Measure.ae_count_iff.mp hf₁.coeFn_toLp x
        simp [hx']
    have heq := hsym g₀ g₁
    change ⟪measureConvLp (p := 2) ENNReal.ofNat_ne_top (Measure.dirac (1 : ℤ))
        (Measure.count : Measure ℤ) g₀, g₁⟫_ℂ =
      ⟪g₀, measureConvLp (p := 2) ENNReal.ofNat_ne_top (Measure.dirac (1 : ℤ))
        (Measure.count : Measure ℤ) g₁⟫_ℂ at heq
    rw [hT₀, hT₁, hinner₁] at heq; exact one_ne_zero heq
  refine ⟨Measure.dirac (1 : ℤ), inferInstance, inferInstance, χ, inferInstance, ?_,
    hnot_sa, fun hle ↦ hnot_sa (ContinuousLinearMap.nonneg_iff_isPositive.mp hle).isSelfAdjoint⟩
  rw [measureFourier_dirac]
  have hval : (χ (.ofAdd (1 : ℤ)) : ℂ) = (-1 : ℂ) := by
    have hnot : ¬ Even (1 : ℤ) := by decide
    change (↑(if Even (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)))
      then (1 : Circle) else (-1 : Circle)) : ℂ) = -1
    rw [toAdd_ofAdd, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]; rfl
  rw [hval]; norm_num

end Witnesses

end

end MeasureTheory
