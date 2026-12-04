/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.GaussianMixture.Approximation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Domain-Restricted Gaussian Mixture Approximation and Measure-Preserving Transport

This module defines domain-restricted normalized multivariate Gaussian densities and finite
mixtures on measurable positive-measure subsets $D \subseteq \mathbb{R}^d$, proves universal
$L^q(D)$ ($1 \le q < \infty$) density approximation on arbitrary positive-measure Borel domains
(including infinite-measure subsets), establishes measure-preserving transport of both
unconstrained and domain-restricted Gaussian-mixture approximation to general measure spaces
$(M, \mu)$, and provides a concrete bounded-ball non-vacuity witness on
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2` under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.restrictedGaussianPDFReal`,
  `ProbabilityTheory.restrictedGaussianMixturePDFReal`,
  `ProbabilityTheory.restrictedGaussianMixtureWeights`,
  `ProbabilityTheory.setIntegral_multivariateGaussianPDFReal_pos`,
  `ProbabilityTheory.restrictedGaussianPDFReal_integral_eq_one`,
  `ProbabilityTheory.restrictedGaussianMixturePDFReal_integral_eq_one`,
  `ProbabilityTheory.restrictedGaussianMixturePDFReal_eq_div_integral`:
  domain-restricted normalized Gaussian densities and finite mixtures on measurable
  positive-measure domains $D$, together with normalization and exact simplex reweighting.
- `ProbabilityTheory.exists_eLpNorm_sub_restrictedGaussianMixturePDFReal_lt`:
  universal $L^q(D)$ ($1 \le q < \infty$) approximation of nonnegative probability densities on
  any measurable subset $D \subseteq \mathbb{R}^d$ with $0 < \mathrm{vol}(D)$.
- `ProbabilityTheory.exists_eLpNorm_sub_multivariateGaussianMixturePDFReal_comp_lt_of_mp`,
  `ProbabilityTheory.exists_eLpNorm_sub_multivariateGaussianMixturePDFReal_comp_lt_of_equiv`,
  `ProbabilityTheory.measurePreserving_inv_of_map_restrict_eq`,
  `ProbabilityTheory.exists_eLpNorm_sub_restrictedGaussianMixturePDFReal_comp_lt_of_mp`:
  measure-preserving transport of universal Gaussian-mixture approximation from
  `EuclideanSpace ℝ (Fin d)` (or a positive-measure domain $D$) to general measure spaces
  $(M, \mu)$.
- `ProbabilityTheory.ballTwoUniformDensity`,
  `ProbabilityTheory.ballTwoUniformDensity_approx_witness`:
  concrete non-vacuity witness on the planar disc `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2`.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Domain-restricted Gaussian densities and finite mixtures -/

section RestrictedMixtures

private lemma integrable_multivariateGaussianPDFReal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal m S) volume := by
  have huniv : (volume.withDensity (multivariateGaussianPDF m S)) univ = 1 := by
    rw [← multivariateGaussian_eq_withDensity hS m]; exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  refine ⟨(measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcongr : (∫⁻ a, ‖multivariateGaussianPDFReal m S a‖ₑ ∂volume) =
      ∫⁻ a, multivariateGaussianPDF m S a ∂volume := lintegral_congr fun a ↦ by
    rw [Real.eNorm_eq_ofReal (multivariateGaussianPDFReal_nonneg m S a),
      multivariateGaussianPDF_def]
  rw [hcongr, huniv]; exact ENNReal.one_lt_top

private lemma integrable_finset_sum_fun {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) {g : κ → α → ℝ} (hg : ∀ k ∈ s, Integrable (g k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, g k x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hg a (Finset.mem_cons_self a s)).add
      (ih fun k hk ↦ hg k (Finset.mem_cons_of_mem hk))

private lemma integral_finset_sum_fun {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) {g : κ → α → ℝ} (hg : ∀ k ∈ s, Integrable (g k) μ) :
    ∫ x, (∑ k ∈ s, g k x) ∂μ = ∑ k ∈ s, ∫ x, g k x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hga := hg a (Finset.mem_cons_self a s)
    have hgs : ∀ k ∈ s, Integrable (g k) μ := fun k hk ↦ hg k (Finset.mem_cons_of_mem hk)
    simp_rw [Finset.sum_cons]
    rw [integral_add hga (integrable_finset_sum_fun s hgs), ih hgs]

private lemma memLp_finset_sum_fun {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} (s : Finset κ) {g : κ → α → ℝ} (hg : ∀ k ∈ s, MemLp (g k) q μ) :
    MemLp (fun x ↦ ∑ k ∈ s, g k x) q μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hg a (Finset.mem_cons_self a s)).add
      (ih fun k hk ↦ hg k (Finset.mem_cons_of_mem hk))

private lemma memLp_of_integrable_of_bound' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg_int : Integrable g μ) {C : ℝ} (_hC : 0 ≤ C) (hbound : ∀ x, |g x| ≤ C)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) : MemLp g q μ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq1
  have hr0 : 0 < q.toReal := zero_lt_one.trans_le hr
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hg_int.aestronglyMeasurable]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hle : ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ ≤
      (ENNReal.ofReal C) ^ (q.toReal - 1) * ∫⁻ x, ‖g x‖ₑ ∂μ := by
    rw [← lintegral_const_mul'' _ hg_int.aestronglyMeasurable.eNorm]
    refine lintegral_mono fun x ↦ ?_
    rcases eq_or_ne (g x) 0 with hx0 | hx0
    · simp [hx0, hr0]
    · have h1 : ‖g x‖ₑ ≤ ENNReal.ofReal C := by
        simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hbound x)
      calc ‖g x‖ₑ ^ q.toReal
          = ‖g x‖ₑ ^ (q.toReal - 1) * ‖g x‖ₑ := by
              conv_lhs => rw [← sub_add_cancel q.toReal 1]
              rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hr) zero_le_one, ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal C) ^ (q.toReal - 1) * ‖g x‖ₑ := by gcongr
  exact (hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hr) ENNReal.ofReal_ne_top)
    hg_int.hasFiniteIntegral)).ne

/-- Normalized restriction of a multivariate Gaussian density `N(m, S)` to a subset `D`, defined
pointwise as `1_D(x) * p_{m, S}(x) / ∫_{z ∈ D} p_{m, S}(z) dz`. -/
def restrictedGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Set (EuclideanSpace ℝ ι)) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  D.indicator (fun y ↦ multivariateGaussianPDFReal m S y /
    ∫ z in D, multivariateGaussianPDFReal m S z) x

lemma restrictedGaussianPDFReal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Set (EuclideanSpace ℝ ι)) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    restrictedGaussianPDFReal D m S x =
      D.indicator (fun y ↦ multivariateGaussianPDFReal m S y /
        ∫ z in D, multivariateGaussianPDFReal m S z) x := by rfl

@[simp, grind =]
lemma restrictedGaussianPDFReal_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ ι)} (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    {x : EuclideanSpace ℝ ι} (hx : x ∉ D) :
    restrictedGaussianPDFReal D m S x = 0 := by
  rw [restrictedGaussianPDFReal_def, Set.indicator_of_notMem hx]

@[simp, grind =]
lemma restrictedGaussianPDFReal_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ ι)} (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ D) :
    restrictedGaussianPDFReal D m S x =
      multivariateGaussianPDFReal m S x / ∫ z in D, multivariateGaussianPDFReal m S z := by
  rw [restrictedGaussianPDFReal_def, Set.indicator_of_mem hx]

lemma restrictedGaussianPDFReal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Set (EuclideanSpace ℝ ι)) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    0 ≤ restrictedGaussianPDFReal D m S x := by
  rw [restrictedGaussianPDFReal_def]
  refine Set.indicator_nonneg (fun y _ ↦ ?_) x
  exact div_nonneg (multivariateGaussianPDFReal_nonneg m S y)
    (integral_nonneg fun z ↦ multivariateGaussianPDFReal_nonneg m S z)

lemma measurable_restrictedGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : MeasurableSet D) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    Measurable (restrictedGaussianPDFReal D m S) := by
  rw [show restrictedGaussianPDFReal D m S = D.indicator (fun y ↦
      multivariateGaussianPDFReal m S y / ∫ z in D, multivariateGaussianPDFReal m S z) from
    funext (restrictedGaussianPDFReal_def D m S)]
  exact ((measurable_multivariateGaussianPDFReal m S).div_const _).indicator hD

/-- A positive-definite multivariate Gaussian density has strictly positive integral over any
measurable subset of strictly positive Lebesgue measure. -/
theorem setIntegral_multivariateGaussianPDFReal_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : MeasurableSet D) (hD_pos : 0 < volume D)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    0 < ∫ z in D, multivariateGaussianPDFReal m S z := by
  have hint := (integrable_multivariateGaussianPDFReal' m hS).integrableOn (s := D)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hD fun z _ ↦ multivariateGaussianPDFReal_nonneg m S z) hint]
  have hsupp : Function.support (multivariateGaussianPDFReal m S) ∩ D = D := by
    ext z
    simp only [Set.mem_inter_iff, Function.mem_support]
    exact ⟨fun ⟨_, hz⟩ ↦ hz,
      fun hz ↦ ⟨(multivariateGaussianPDFReal_pos hS.det_pos m z).ne', hz⟩⟩
  rwa [hsupp]

lemma integrableOn_restrictedGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : MeasurableSet D) (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IntegrableOn (restrictedGaussianPDFReal D m S) D volume := by
  have hi : IntegrableOn (fun y ↦ multivariateGaussianPDFReal m S y /
      ∫ z in D, multivariateGaussianPDFReal m S z) D volume :=
    ((integrable_multivariateGaussianPDFReal' m hS).integrableOn).div_const _
  exact hi.congr_fun (fun y hy ↦ (restrictedGaussianPDFReal_of_mem m S hy).symm) hD

/-- On any measurable subset `D` of strictly positive Lebesgue measure, `restrictedGaussianPDFReal`
integrates to `1` over `D`. -/
theorem restrictedGaussianPDFReal_integral_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : MeasurableSet D) (hD_pos : 0 < volume D)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x in D, restrictedGaussianPDFReal D m S x = 1 := by
  have hpos : 0 < ∫ z in D, multivariateGaussianPDFReal m S z :=
    setIntegral_multivariateGaussianPDFReal_pos hD hD_pos m hS
  rw [setIntegral_congr_fun hD fun x hx ↦ restrictedGaussianPDFReal_of_mem m S hx, integral_div,
    div_self hpos.ne']

/-- A finite mixture of domain-restricted normalized Gaussian densities on `D`. -/
def restrictedGaussianMixturePDFReal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (D : Set (EuclideanSpace ℝ ι)) (p : Convexity.StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ k : κ, (p.weights k : ℝ) * restrictedGaussianPDFReal D (m k) (S k) x

lemma restrictedGaussianMixturePDFReal_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (D : Set (EuclideanSpace ℝ ι)) (p : Convexity.StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    restrictedGaussianMixturePDFReal D p m S x =
      ∑ k : κ, (p.weights k : ℝ) * restrictedGaussianPDFReal D (m k) (S k) x := by rfl

@[simp, grind =]
lemma restrictedGaussianMixturePDFReal_of_notMem {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {D : Set (EuclideanSpace ℝ ι)} (p : Convexity.StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    {x : EuclideanSpace ℝ ι} (hx : x ∉ D) :
    restrictedGaussianMixturePDFReal D p m S x = 0 := by
  rw [restrictedGaussianMixturePDFReal_def]
  simp [hx]

@[simp, grind =]
lemma restrictedGaussianMixturePDFReal_of_mem {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {D : Set (EuclideanSpace ℝ ι)} (p : Convexity.StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ D) :
    restrictedGaussianMixturePDFReal D p m S x =
      ∑ k : κ, (p.weights k : ℝ) *
        (multivariateGaussianPDFReal (m k) (S k) x /
          ∫ z in D, multivariateGaussianPDFReal (m k) (S k) z) := by
  rw [restrictedGaussianMixturePDFReal_def]
  simp [hx]

lemma restrictedGaussianMixturePDFReal_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (D : Set (EuclideanSpace ℝ ι)) (p : Convexity.StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ restrictedGaussianMixturePDFReal D p m S x := by
  rw [restrictedGaussianMixturePDFReal_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (p.weights k).coe_nonneg
    (restrictedGaussianPDFReal_nonneg D (m k) (S k) x)

lemma measurable_restrictedGaussianMixturePDFReal {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {D : Set (EuclideanSpace ℝ ι)} (hD : MeasurableSet D)
    (p : Convexity.StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    Measurable (restrictedGaussianMixturePDFReal D p m S) := by
  rw [show restrictedGaussianMixturePDFReal D p m S = fun x ↦
      ∑ k : κ, (p.weights k : ℝ) * restrictedGaussianPDFReal D (m k) (S k) x from
    funext (restrictedGaussianMixturePDFReal_def D p m S)]
  exact Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_restrictedGaussianPDFReal hD (m k) (S k))

lemma integrableOn_restrictedGaussianMixturePDFReal {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {D : Set (EuclideanSpace ℝ ι)} (hD : MeasurableSet D)
    (p : Convexity.StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) :
    IntegrableOn (restrictedGaussianMixturePDFReal D p m S) D volume := by
  change Integrable _ (volume.restrict D)
  rw [show restrictedGaussianMixturePDFReal D p m S = fun x ↦
      ∑ k : κ, (p.weights k : ℝ) * restrictedGaussianPDFReal D (m k) (S k) x from
    funext (restrictedGaussianMixturePDFReal_def D p m S)]
  exact integrable_finset_sum_fun Finset.univ fun k _ ↦
    (integrableOn_restrictedGaussianPDFReal hD (m k) (hS k)).const_mul _

/-- Every finite mixture of positive-definite domain-restricted Gaussian densities on `D`
integrates to `1` over `D`. -/
theorem restrictedGaussianMixturePDFReal_integral_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {D : Set (EuclideanSpace ℝ ι)} (hD : MeasurableSet D) (hD_pos : 0 < volume D)
    (p : Convexity.StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) :
    ∫ x in D, restrictedGaussianMixturePDFReal D p m S x = 1 := by
  simp_rw [restrictedGaussianMixturePDFReal_def]
  rw [integral_finset_sum_fun Finset.univ fun k _ ↦
    (integrableOn_restrictedGaussianPDFReal hD (m k) (hS k)).const_mul _]
  have hterm : ∀ k : κ, ∫ x in D, (p.weights k : ℝ) * restrictedGaussianPDFReal D (m k) (S k) x =
      (p.weights k : ℝ) := fun k ↦ by
    rw [integral_const_mul, restrictedGaussianPDFReal_integral_eq_one hD hD_pos (m k) (hS k),
      mul_one]
  simp_rw [hterm]
  exact Convexity.StdSimplex.sum_coe_weights p

/-- Reweighted simplex weights `p_k ∝ w_k ∫_D p_{m_k, S_k}` making a normalized unconstrained
Gaussian mixture on `D` equal to a restricted Gaussian mixture on `D`. -/
def restrictedGaussianMixtureWeights {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (D : Set (EuclideanSpace ℝ ι)) (w : Convexity.StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    (hZ : 0 < ∑ k : κ, (w.weights k : ℝ) * ∫ x in D, multivariateGaussianPDFReal (m k) (S k) x) :
    Convexity.StdSimplex ℝ≥0 κ :=
  let c : κ → ℝ := fun k ↦
    (w.weights k : ℝ) * ∫ x in D, multivariateGaussianPDFReal (m k) (S k) x
  let Z : ℝ := ∑ k : κ, c k
  let pFun : κ → ℝ≥0 := fun k ↦
    ⟨c k / Z, div_nonneg (mul_nonneg (w.weights k).coe_nonneg
      (integral_nonneg fun x ↦ multivariateGaussianPDFReal_nonneg (m k) (S k) x)) hZ.le⟩
  have hp_sum : ∑ k : κ, pFun k = 1 := by
    apply NNReal.coe_injective; push_cast
    change ∑ k : κ, c k / Z = 1
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  { weights := Finsupp.equivFunOnFinite.symm pFun
    nonneg := zero_le
    total := by simpa [Finsupp.sum_fintype] using hp_sum }

@[simp, grind =]
lemma coe_restrictedGaussianMixtureWeights_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (D : Set (EuclideanSpace ℝ ι)) (w : Convexity.StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    (hZ : 0 < ∑ k : κ, (w.weights k : ℝ) * ∫ x in D, multivariateGaussianPDFReal (m k) (S k) x)
    (k : κ) :
    ((restrictedGaussianMixtureWeights D w m S hZ).weights k : ℝ) =
      ((w.weights k : ℝ) * ∫ x in D, multivariateGaussianPDFReal (m k) (S k) x) /
        ∑ j : κ, (w.weights j : ℝ) * ∫ x in D, multivariateGaussianPDFReal (m j) (S j) x := by
  rfl

/-- Exact reweighting identity: normalizing an unconstrained Gaussian mixture over `D` coincides
pointwise on `D` with a domain-restricted Gaussian mixture with reweighted simplex weights
`restrictedGaussianMixtureWeights`. -/
theorem restrictedGaussianMixturePDFReal_eq_div_integral {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {D : Set (EuclideanSpace ℝ ι)} (hD : MeasurableSet D) (hD_pos : 0 < volume D)
    (w : Convexity.StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef)
    (hZ : 0 < ∑ k : κ, (w.weights k : ℝ) * ∫ x in D, multivariateGaussianPDFReal (m k) (S k) x) :
    ∀ x ∈ D,
      restrictedGaussianMixturePDFReal D
        (restrictedGaussianMixtureWeights D w m S hZ) m S x =
      multivariateGaussianMixturePDFReal w m S x /
        (∫ y in D, multivariateGaussianMixturePDFReal w m S y) := by
  intro x hx
  have hmk_pos (k : κ) : 0 < ∫ z in D, multivariateGaussianPDFReal (m k) (S k) z :=
    setIntegral_multivariateGaussianPDFReal_pos hD hD_pos (m k) (hS k)
  have hint_mix : ∫ y in D, multivariateGaussianMixturePDFReal w m S y =
      ∑ k : κ, (w.weights k : ℝ) * ∫ y in D, multivariateGaussianPDFReal (m k) (S k) y := by
    rw [setIntegral_congr_fun hD fun y _ ↦
        multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hS k) y,
      integral_finset_sum_fun Finset.univ fun k _ ↦
        ((integrable_multivariateGaussianPDFReal' (m k) (hS k)).const_mul _).integrableOn]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  rw [hint_mix, restrictedGaussianMixturePDFReal_of_mem _ _ _ hx,
    multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hS k), Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_restrictedGaussianMixtureWeights_apply]
  have hne : (∫ z in D, multivariateGaussianPDFReal (m k) (S k) z) ≠ 0 := (hmk_pos k).ne'
  field_simp [hZ.ne', hne]

end RestrictedMixtures

/-! ### 2. Universal $L^q(D)$ approximation on measurable domains -/

section RestrictedApproximation

/-- **Universal $L^q(D)$ approximation by domain-restricted finite Gaussian mixtures.**
On any measurable subset `D ⊆ EuclideanSpace ℝ (Fin d)` of strictly positive Lebesgue measure
(including infinite-measure domains), any nonnegative probability density `f` in `L^q(D)`
(`1 ≤ q < ∞`) is within `ε` in `L^q(D)` of a domain-restricted Gaussian mixture density with
strictly positive weights and positive-definite covariances. -/
theorem exists_eLpNorm_sub_restrictedGaussianMixturePDFReal_lt
    (d : ℕ) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D) (hD_pos : 0 < volume D)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : IntegrableOn f D volume) (hf_memLp : MemLp f q (volume.restrict D))
    (hf_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ f x) (hf_integral : ∫ x in D, f x = 1) :
    ∃ (N : ℕ) (_ : 0 < N) (p : Convexity.StdSimplex ℝ≥0 (Fin N))
      (m : Fin N → EuclideanSpace ℝ (Fin d)) (S : Fin N → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, 0 < p.weights i) ∧ (∀ i, (S i).PosDef) ∧
      eLpNorm (fun x ↦ f x - restrictedGaussianMixturePDFReal D p m S x) q (volume.restrict D) <
        ENNReal.ofReal ε := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := D.indicator f
  have hF_int : Integrable F volume := (integrable_indicator_iff hD).mpr hf_int
  have hF_memLp : MemLp F q volume :=
    (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr hf_memLp
  have hF_nn : 0 ≤ᵐ[volume] F := by
    filter_upwards [(ae_restrict_iff' hD).mp hf_nonneg] with x hx
    by_cases hxD : x ∈ D
    · simp [F, hxD, hx hxD]
    · simp [F, hxD]
  have hF_integral : ∫ x, F x = 1 := (integral_indicator hD).trans hf_integral
  let Lq : ℝ := (eLpNorm F q volume).toReal + 1
  have hLq_pos : 0 < Lq := by positivity
  have hF_le_Lq : eLpNorm F q volume ≤ ENNReal.ofReal Lq := by
    rw [← ENNReal.ofReal_toReal hF_memLp.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let δ₁ : ℝ := min (1 / 2) (ε / (4 * Lq + ε + 2))
  have hδ₁ : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  let δq : ℝ := ε / 4
  have hδq : 0 < δq := by positivity
  obtain ⟨N, hN, w, m, S, hw, hS, herr1, herrq⟩ :=
    exists_eLpNorm_one_and_q_sub_multivariateGaussianMixturePDFReal_lt d hq1 hqtop hδ₁ hδq
      hF_int hF_memLp hF_nn hF_integral
  let h : EuclideanSpace ℝ (Fin d) → ℝ := multivariateGaussianMixturePDFReal w m S
  have hh_sum : h = fun x ↦
      ∑ k : Fin N, (w.weights k : ℝ) * multivariateGaussianPDFReal (m k) (S k) x :=
    funext (multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hS k))
  have hh_int : Integrable h volume := by
    rw [hh_sum]
    exact integrable_finset_sum_fun Finset.univ fun k _ ↦
      (integrable_multivariateGaussianPDFReal' (m k) (hS k)).const_mul _
  have hh_memLp : MemLp h q volume := by
    rw [hh_sum]
    refine memLp_finset_sum_fun Finset.univ fun k _ ↦ ?_
    have hSk := hS k
    let Ck : ℝ := (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (S k).det ^ (-(1 : ℝ) / 2)
    have hCk_nn : 0 ≤ Ck := by have := hSk.det_pos; positivity
    refine (memLp_of_integrable_of_bound' (integrable_multivariateGaussianPDFReal' (m k) hSk)
      hCk_nn (fun x ↦ ?_) hq1 hqtop).const_smul (w.weights k : ℝ)
    rw [abs_of_nonneg (multivariateGaussianPDFReal_nonneg (m k) (S k) x),
      multivariateGaussianPDFReal_def]
    dsimp only
    have hinner : 0 ≤ ⟪x - m k, (S k)⁻¹.toEuclideanLin (x - m k)⟫ := by
      have hdot := hSk.inv.posSemidef.dotProduct_mulVec_nonneg (x - m k).ofLp
      rw [star_trivial] at hdot
      simpa [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, dotProduct, mul_comm]
        using hdot
    have hexp : Real.exp (-⟪x - m k, (S k)⁻¹.toEuclideanLin (x - m k)⟫ / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hCk_nn
  let Z : ℝ := ∫ y in D, h y
  have hZ_eq : Z =
      ∑ k : Fin N, (w.weights k : ℝ) * ∫ y in D, multivariateGaussianPDFReal (m k) (S k) y := by
    have hcongr : Z =
        ∫ y in D, ∑ k : Fin N, (w.weights k : ℝ) * multivariateGaussianPDFReal (m k) (S k) y :=
      setIntegral_congr_fun hD fun y _ ↦ congrFun hh_sum y
    rw [hcongr, integral_finset_sum_fun Finset.univ fun k _ ↦
      ((integrable_multivariateGaussianPDFReal' (m k) (hS k)).const_mul _).integrableOn]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have h1_diff : |1 - Z| < δ₁ := by
    have h1 : 1 - Z = ∫ y in D, (F y - h y) := by
      rw [integral_sub hF_int.integrableOn hh_int.integrableOn,
        setIntegral_congr_fun hD fun y hy ↦ Set.indicator_of_mem hy _, hf_integral]
    have h2 : |∫ y in D, (F y - h y)| ≤ ∫ y, |F y - h y| :=
      abs_integral_le_integral_abs.trans
        (setIntegral_le_integral (hF_int.sub hh_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _))
    have h3 : ENNReal.ofReal (∫ y, |F y - h y|) = eLpNorm (fun x ↦ F x - h x) 1 volume := by
      have habs_int : Integrable (fun y ↦ |F y - h y|) volume := (hF_int.sub hh_int).abs
      have hsub_asm : AEStronglyMeasurable (fun x ↦ F x - h x) volume :=
        (hF_int.sub hh_int).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hsub_asm,
        ofReal_integral_eq_lintegral_ofReal habs_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal_abs (F x - h x)).symm
    rw [h1]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ₁).mp
      ((ENNReal.ofReal_le_ofReal h2).trans_lt (h3 ▸ herr1))
  have hZ_gt_half : 1 / 2 < Z := by
    have h1 : 1 - Z ≤ |1 - Z| := le_abs_self _
    have h2 : δ₁ ≤ 1 / 2 := min_le_left _ _
    linarith
  have hZ_pos : 0 < Z := by linarith
  have hZ_sum_pos : 0 < ∑ k : Fin N, (w.weights k : ℝ) *
      ∫ y in D, multivariateGaussianPDFReal (m k) (S k) y := hZ_eq ▸ hZ_pos
  let p := restrictedGaussianMixtureWeights D w m S hZ_sum_pos
  have hp_pos : ∀ i : Fin N, 0 < p.weights i := fun i ↦ by
    rw [← NNReal.coe_pos]
    dsimp only [p]
    rw [coe_restrictedGaussianMixtureWeights_apply]
    exact div_pos (mul_pos (NNReal.coe_pos.mpr (hw i))
      (setIntegral_multivariateGaussianPDFReal_pos hD hD_pos (m i) (hS i))) hZ_sum_pos
  refine ⟨N, hN, p, m, S, hp_pos, hS, ?_⟩
  have hae_eq : (fun x ↦ f x - restrictedGaussianMixturePDFReal D p m S x) =ᵐ[volume.restrict D]
      (fun x ↦ F x - h x) + (1 - Z⁻¹) • h := by
    refine ae_restrict_of_forall_mem hD fun x hx ↦ ?_
    dsimp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [restrictedGaussianMixturePDFReal_eq_div_integral hD hD_pos w m hS hZ_sum_pos x hx]
    simp only [F, Set.indicator_of_mem hx, h, Z]
    ring
  rw [eLpNorm_congr_ae hae_eq]
  have hterm1 : eLpNorm (fun x ↦ F x - h x) q (volume.restrict D) < ENNReal.ofReal (ε / 4) :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt herrq
  have hh_q : eLpNorm h q volume ≤ ENNReal.ofReal (Lq + ε / 4) := by
    have hsplit_h : h = F + (h - F) := by ext x; simp
    have hsub : eLpNorm (h - F) q volume = eLpNorm (fun x ↦ F x - h x) q volume := by
      rw [show h - F = -(fun x ↦ F x - h x) by ext x; simp, eLpNorm_neg]
    calc eLpNorm h q volume
        ≤ eLpNorm F q volume + eLpNorm (h - F) q volume := by
          conv_lhs => rw [hsplit_h]
          exact eLpNorm_add_le hq1
      _ ≤ ENNReal.ofReal Lq + ENNReal.ofReal (ε / 4) := by
          rw [hsub]; exact add_le_add hF_le_Lq herrq.le
      _ = ENNReal.ofReal (Lq + ε / 4) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hcoeff_lt : |1 - Z⁻¹| < 2 * δ₁ := by
    have h1 : |1 - Z⁻¹| * Z = |1 - Z| := by
      have hmul : (1 - Z⁻¹) * Z = Z - 1 := by field_simp [hZ_pos.ne']
      calc |1 - Z⁻¹| * Z = |(1 - Z⁻¹) * Z| := by rw [abs_mul, abs_of_pos hZ_pos]
        _ = |1 - Z| := by rw [hmul, abs_sub_comm]
    nlinarith [abs_nonneg (1 - Z⁻¹)]
  have hprod_le : (2 * δ₁) * (Lq + ε / 4) ≤ ε / 2 := by
    have hδ_le : δ₁ ≤ ε / (4 * Lq + ε + 2) := min_le_right _ _
    have hden : 0 < 4 * Lq + ε + 2 := by positivity
    calc (2 * δ₁) * (Lq + ε / 4)
        ≤ (2 * (ε / (4 * Lq + ε + 2))) * (Lq + ε / 4) := by gcongr
      _ = ε * (2 * Lq + ε / 2) / (4 * Lq + ε + 2) := by ring
      _ ≤ ε * ((4 * Lq + ε + 2) / 2) / (4 * Lq + ε + 2) := by gcongr; linarith
      _ = ε / 2 := by field_simp [hden.ne']
  have hterm2 : eLpNorm ((1 - Z⁻¹) • h) q (volume.restrict D) ≤ ENNReal.ofReal (ε / 2) := by
    calc eLpNorm ((1 - Z⁻¹) • h) q (volume.restrict D)
        = ‖1 - Z⁻¹‖ₑ * eLpNorm h q (volume.restrict D) := eLpNorm_const_smul _ _ _ _
      _ ≤ ENNReal.ofReal (2 * δ₁) * ENNReal.ofReal (Lq + ε / 4) := by
          refine mul_le_mul' ?_ ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hh_q)
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal hcoeff_lt.le
      _ = ENNReal.ofReal ((2 * δ₁) * (Lq + ε / 4)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hprod_le
  have hterm2_lt : eLpNorm ((1 - Z⁻¹) • h) q (volume.restrict D) <
      ENNReal.ofReal (3 * ε / 4) :=
    hterm2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  calc eLpNorm ((fun x ↦ F x - h x) + (1 - Z⁻¹) • h) q (volume.restrict D)
      ≤ eLpNorm (fun x ↦ F x - h x) q (volume.restrict D) +
          eLpNorm ((1 - Z⁻¹) • h) q (volume.restrict D) := eLpNorm_add_le hq1
    _ < ENNReal.ofReal (ε / 4) + ENNReal.ofReal (3 * ε / 4) := ENNReal.add_lt_add hterm1 hterm2_lt
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end RestrictedApproximation

/-! ### 3. Measure-preserving transport to general measure spaces -/

section Transport

/-- **Unconstrained Gaussian-mixture $L^q$ approximation via measure-preserving transport.**
If `h : EuclideanSpace ℝ (Fin d) → M` is measure-preserving from Lebesgue measure to `(M, μ)`
with measurable left inverse `h_inv : M → EuclideanSpace ℝ (Fin d)` satisfying
`h (h_inv y) = y` `μ`-almost everywhere, then any nonnegative `μ`-probability density `f ∈ L^q(μ)`
(`1 ≤ q < ∞`) is within `ε` in `L^q(μ)` of `y ↦ multivariateGaussianMixturePDFReal w m S (h_inv y)`.
Applies directly to global equal-area projections such as `SpaceForm.hyperbolicLambert`. -/
theorem exists_eLpNorm_sub_multivariateGaussianMixturePDFReal_comp_lt_of_mp
    {M : Type*} [MeasurableSpace M] {μ : Measure M} (d : ℕ)
    {h : EuclideanSpace ℝ (Fin d) → M} {h_inv : M → EuclideanSpace ℝ (Fin d)}
    (hh_mp : MeasurePreserving h volume μ) (hh_inv_meas : Measurable h_inv)
    (hleft : ∀ u, h_inv (h u) = u) (hright : ∀ᵐ y ∂μ, h (h_inv y) = y)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) {ε : ℝ} (hε : 0 < ε)
    {f : M → ℝ} (hf_int : Integrable f μ) (hf_memLp : MemLp f q μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_integral : ∫ y, f y ∂μ = 1) :
    ∃ (N : ℕ) (_ : 0 < N) (w : Convexity.StdSimplex ℝ≥0 (Fin N))
      (m : Fin N → EuclideanSpace ℝ (Fin d)) (S : Fin N → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, 0 < w.weights i) ∧ (∀ i, (S i).PosDef) ∧
      eLpNorm (fun y ↦ f y - multivariateGaussianMixturePDFReal w m S (h_inv y)) q μ <
        ENNReal.ofReal ε := by
  have hh_inv_mp : MeasurePreserving h_inv μ volume := by
    refine ⟨hh_inv_meas, ?_⟩
    rw [← hh_mp.map_eq, Measure.map_map hh_inv_meas hh_mp.measurable,
      show h_inv ∘ h = id from funext hleft, Measure.map_id]
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := f ∘ h
  have hf₀_int : Integrable f₀ volume := hh_mp.integrable_comp_of_integrable hf_int
  have hf₀_asm : AEStronglyMeasurable f₀ volume :=
    hf_memLp.aestronglyMeasurable.comp_quasiMeasurePreserving hh_mp.quasiMeasurePreserving
  have hf₀_memLp : MemLp f₀ q volume := by
    rw [memLp_iff, eLpNorm_comp_measurePreserving hf_memLp.aestronglyMeasurable hh_mp]
    exact hf_memLp.eLpNorm_lt_top
  have hf₀_nn : 0 ≤ᵐ[volume] f₀ := hh_mp.quasiMeasurePreserving.ae hf_nonneg
  have hf₀_integral : ∫ u, f₀ u = 1 := by
    change ∫ u, f (h u) = 1
    have hf_asm_map : AEStronglyMeasurable f (Measure.map h volume) := by
      rw [hh_mp.map_eq]; exact hf_int.aestronglyMeasurable
    rw [← integral_map hh_mp.measurable.aemeasurable hf_asm_map, hh_mp.map_eq]
    exact hf_integral
  obtain ⟨N, hN, w, m, S, hw, hS, herr⟩ :=
    exists_eLpNorm_sub_multivariateGaussianMixturePDFReal_lt d hq1 hqtop hε
      hf₀_int hf₀_memLp hf₀_nn hf₀_integral
  refine ⟨N, hN, w, m, S, hw, hS, ?_⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ f₀ u - multivariateGaussianMixturePDFReal w m S u
  have hg_asm : AEStronglyMeasurable g volume :=
    hf₀_asm.sub (measurable_multivariateGaussianMixturePDFReal w m S).aestronglyMeasurable
  have hae : (fun y ↦ f y - multivariateGaussianMixturePDFReal w m S (h_inv y)) =ᵐ[μ]
      g ∘ h_inv := by
    filter_upwards [hright] with y hy
    simp [g, f₀, hy]
  rw [eLpNorm_congr_ae hae, eLpNorm_comp_measurePreserving hg_asm hh_inv_mp]
  exact herr

/-- Bundled `MeasurableEquiv` specialization of
`exists_eLpNorm_sub_multivariateGaussianMixturePDFReal_comp_lt_of_mp`. -/
theorem exists_eLpNorm_sub_multivariateGaussianMixturePDFReal_comp_lt_of_equiv
    {M : Type*} [MeasurableSpace M] {μ : Measure M} (d : ℕ)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵐ M) (he : MeasurePreserving e volume μ)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) {ε : ℝ} (hε : 0 < ε)
    {f : M → ℝ} (hf_int : Integrable f μ) (hf_memLp : MemLp f q μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_integral : ∫ y, f y ∂μ = 1) :
    ∃ (N : ℕ) (_ : 0 < N) (w : Convexity.StdSimplex ℝ≥0 (Fin N))
      (m : Fin N → EuclideanSpace ℝ (Fin d)) (S : Fin N → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, 0 < w.weights i) ∧ (∀ i, (S i).PosDef) ∧
      eLpNorm (fun y ↦ f y - multivariateGaussianMixturePDFReal w m S (e.symm y)) q μ <
        ENNReal.ofReal ε :=
  exists_eLpNorm_sub_multivariateGaussianMixturePDFReal_comp_lt_of_mp d he e.symm.measurable
    e.symm_apply_apply (ae_of_all _ e.apply_symm_apply) hq1 hqtop hε hf_int hf_memLp hf_nonneg
    hf_integral

/-- If `Measure.map h (volume.restrict D) = μ` and `h_inv (h u) = u` on `D`, then `h_inv` is
measure-preserving from `(M, μ)` to `volume.restrict D` and maps `μ`-almost every point into `D`. -/
theorem measurePreserving_inv_of_map_restrict_eq {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D)
    {h : EuclideanSpace ℝ (Fin d) → M} {h_inv : M → EuclideanSpace ℝ (Fin d)}
    (hh_meas : Measurable h) (hh_inv_meas : Measurable h_inv)
    (hmap : Measure.map h (volume.restrict D) = μ)
    (hleft : ∀ u ∈ D, h_inv (h u) = u) :
    MeasurePreserving h_inv μ (volume.restrict D) ∧ ∀ᵐ y ∂μ, h_inv y ∈ D := by
  have hmp : MeasurePreserving h_inv μ (volume.restrict D) := by
    refine ⟨hh_inv_meas, ?_⟩
    have hcongr : (h_inv ∘ h) =ᵐ[volume.restrict D] id := ae_restrict_of_forall_mem hD hleft
    rw [← hmap, Measure.map_map hh_inv_meas hh_meas, Measure.map_congr hcongr, Measure.map_id]
  refine ⟨hmp, ?_⟩
  rw [ae_iff, show {y : M | h_inv y ∉ D} = h_inv ⁻¹' Dᶜ from rfl,
    ← Measure.map_apply hh_inv_meas hD.compl, hmp.map_eq, Measure.restrict_apply hD.compl,
    compl_inter_self, measure_empty]

/-- **Domain-restricted Gaussian-mixture $L^q$ approximation via measure-preserving transport.**
Given a measurable subset `D ⊆ EuclideanSpace ℝ (Fin d)` with `0 < volume D` and measurable maps
`h : EuclideanSpace ℝ (Fin d) → M`, `h_inv : M → EuclideanSpace ℝ (Fin d)` satisfying
`Measure.map h (volume.restrict D) = μ`, `∀ u ∈ D, h_inv (h u) = u`, and `∀ᵐ y ∂μ, h (h_inv y) = y`,
any nonnegative `μ`-probability density `f ∈ L^q(μ)` (`1 ≤ q < ∞`) is within `ε` in `L^q(μ)` of
`y ↦ restrictedGaussianMixturePDFReal D p m S (h_inv y)`.
Applies directly to equal-area charts with null boundary singularities such as
`SpaceForm.sphereLambert`. -/
theorem exists_eLpNorm_sub_restrictedGaussianMixturePDFReal_comp_lt_of_mp
    {M : Type*} [MeasurableSpace M] {μ : Measure M} (d : ℕ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D) (hD_pos : 0 < volume D)
    {h : EuclideanSpace ℝ (Fin d) → M} {h_inv : M → EuclideanSpace ℝ (Fin d)}
    (hh_meas : Measurable h) (hh_inv_meas : Measurable h_inv)
    (hmap : Measure.map h (volume.restrict D) = μ)
    (hleft : ∀ u ∈ D, h_inv (h u) = u) (hright : ∀ᵐ y ∂μ, h (h_inv y) = y)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) {ε : ℝ} (hε : 0 < ε)
    {f : M → ℝ} (hf_int : Integrable f μ) (hf_memLp : MemLp f q μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_integral : ∫ y, f y ∂μ = 1) :
    ∃ (N : ℕ) (_ : 0 < N) (p : Convexity.StdSimplex ℝ≥0 (Fin N))
      (m : Fin N → EuclideanSpace ℝ (Fin d)) (S : Fin N → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, 0 < p.weights i) ∧ (∀ i, (S i).PosDef) ∧
      eLpNorm (fun y ↦ f y - restrictedGaussianMixturePDFReal D p m S (h_inv y)) q μ <
        ENNReal.ofReal ε := by
  have hh_mp : MeasurePreserving h (volume.restrict D) μ := ⟨hh_meas, hmap⟩
  have hh_inv_mp : MeasurePreserving h_inv μ (volume.restrict D) :=
    (measurePreserving_inv_of_map_restrict_eq hD hh_meas hh_inv_meas hmap hleft).1
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := f ∘ h
  have hf₀_int : IntegrableOn f₀ D volume := hh_mp.integrable_comp_of_integrable hf_int
  have hf₀_asm : AEStronglyMeasurable f₀ (volume.restrict D) :=
    hf_memLp.aestronglyMeasurable.comp_quasiMeasurePreserving hh_mp.quasiMeasurePreserving
  have hf₀_memLp : MemLp f₀ q (volume.restrict D) := by
    rw [memLp_iff, eLpNorm_comp_measurePreserving hf_memLp.aestronglyMeasurable hh_mp]
    exact hf_memLp.eLpNorm_lt_top
  have hf₀_nn : ∀ᵐ u ∂(volume.restrict D), 0 ≤ f₀ u :=
    hh_mp.quasiMeasurePreserving.ae hf_nonneg
  have hf₀_integral : ∫ u in D, f₀ u = 1 := by
    change ∫ u, f (h u) ∂(volume.restrict D) = 1
    have hf_asm_map : AEStronglyMeasurable f (Measure.map h (volume.restrict D)) := by
      rw [hmap]; exact hf_int.aestronglyMeasurable
    rw [← integral_map hh_meas.aemeasurable hf_asm_map, hmap]
    exact hf_integral
  obtain ⟨N, hN, p, m, S, hp, hS, herr⟩ :=
    exists_eLpNorm_sub_restrictedGaussianMixturePDFReal_lt d hD hD_pos hq1 hqtop hε
      hf₀_int hf₀_memLp hf₀_nn hf₀_integral
  refine ⟨N, hN, p, m, S, hp, hS, ?_⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ f₀ u - restrictedGaussianMixturePDFReal D p m S u
  have hg_asm : AEStronglyMeasurable g (volume.restrict D) :=
    hf₀_asm.sub (measurable_restrictedGaussianMixturePDFReal hD p m S).aestronglyMeasurable
  have hae : (fun y ↦ f y - restrictedGaussianMixturePDFReal D p m S (h_inv y)) =ᵐ[μ]
      g ∘ h_inv := by
    filter_upwards [hright] with y hy
    simp [g, f₀, hy]
  rw [eLpNorm_congr_ae hae, eLpNorm_comp_measurePreserving hg_asm hh_inv_mp]
  exact herr

end Transport

/-! ### 4. Concrete bounded-ball non-vacuity witness -/

section BoundedBallWitness

/-- Normalized uniform probability density on the planar open disc
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2`. -/
def ballTwoUniformDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2).indicator
    (fun _ ↦ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2))⁻¹) x

lemma ballTwoUniformDensity_def (x : EuclideanSpace ℝ (Fin 2)) :
    ballTwoUniformDensity x =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2).indicator
        (fun _ ↦ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2))⁻¹) x := by rfl

@[simp, grind =]
lemma ballTwoUniformDensity_of_notMem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    ballTwoUniformDensity x = 0 := by
  rw [ballTwoUniformDensity_def, Set.indicator_of_notMem hx]

@[simp, grind =]
lemma ballTwoUniformDensity_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    ballTwoUniformDensity x =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2))⁻¹ := by
  rw [ballTwoUniformDensity_def, Set.indicator_of_mem hx]

/-- Concrete $L^2(D)$ domain-restricted Gaussian-mixture approximation witness for
`ballTwoUniformDensity` on `D = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2` at tolerance
`ε = 1 / 10`. -/
theorem ballTwoUniformDensity_approx_witness :
    let D := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2
    0 < volume D ∧
    (∫ x in D, ballTwoUniformDensity x = 1) ∧
    ∃ (N : ℕ) (_ : 0 < N) (p : Convexity.StdSimplex ℝ≥0 (Fin N))
      (m : Fin N → EuclideanSpace ℝ (Fin 2)) (S : Fin N → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, 0 < p.weights i) ∧ (∀ i, (S i).PosDef) ∧
      eLpNorm (fun x ↦ ballTwoUniformDensity x - restrictedGaussianMixturePDFReal D p m S x)
        2 (volume.restrict D) < ENNReal.ofReal (1 / 10) := by
  intro D
  have hD_meas : MeasurableSet D := measurableSet_ball
  have hD_pos : 0 < volume D :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self two_pos⟩
  have hD_fin : volume D < ∞ := measure_ball_lt_top
  have hD_real_pos : 0 < volume.real D :=
    ENNReal.toReal_pos hD_pos.ne' hD_fin.ne
  have hcongr_D : EqOn ballTwoUniformDensity (fun _ ↦ (volume.real D)⁻¹) D :=
    fun _ hx ↦ ballTwoUniformDensity_of_mem hx
  have hint : IntegrableOn ballTwoUniformDensity D volume :=
    (integrableOn_const (hs := hD_fin.ne)).congr_fun hcongr_D.symm hD_meas
  have _ : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_fin]⟩
  have hae_D : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (volume.real D)⁻¹) =ᵐ[volume.restrict D]
      ballTwoUniformDensity :=
    ae_restrict_of_forall_mem hD_meas fun x hx ↦ (ballTwoUniformDensity_of_mem hx).symm
  have hmem2 : MemLp ballTwoUniformDensity 2 (volume.restrict D) :=
    (memLp_const (volume.real D)⁻¹).ae_eq hae_D
  have hnn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ ballTwoUniformDensity x :=
    ae_restrict_of_forall_mem hD_meas fun x hx ↦ by
      rw [ballTwoUniformDensity_of_mem hx]; positivity
  have hint_one : ∫ x in D, ballTwoUniformDensity x = 1 := by
    rw [setIntegral_congr_fun hD_meas hcongr_D, setIntegral_const, smul_eq_mul,
      mul_inv_cancel₀ hD_real_pos.ne']
  exact ⟨hD_pos, hint_one,
    exists_eLpNorm_sub_restrictedGaussianMixturePDFReal_lt 2 hD_meas hD_pos (by norm_num)
      (by simp) (by norm_num) hint hmem2 hnn hint_one⟩

end BoundedBallWitness

end ProbabilityTheory
