module

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Bivariate Mecke Identity, Second Moments, Covariance, and Witnesses

This module derives the iterated and product bivariate Mecke identities for Poisson random measures
with sigma-finite intensity, establishes second-moment, `L²(P)`-membership, bilinear covariance,
and variance formulas for Poisson linear functionals, and provides positive and negative witnesses
on `ℝ`.

## Main declarations

- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_lintegral_mecke`,
  `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_mecke_prod`: iterated and product bivariate
  Mecke identities separating off-diagonal and diagonal contributions.
- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_sq_lintegral`: second moment of a
  nonnegative Poisson linear functional.
- `TauCeti.Probability.IsPoissonRandomMeasure.integrable_sub_mul_sub`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_sub_mul_sub`,
  `TauCeti.Probability.IsPoissonRandomMeasure.memLp_two_integral`,
  `TauCeti.Probability.IsPoissonRandomMeasure.covariance_integral`,
  `TauCeti.Probability.IsPoissonRandomMeasure.variance_integral`: `L²(P)` membership and bilinear
  covariance and variance identities for real-valued Poisson linear functionals.
- `TauCeti.Probability.exists_poisson_voidProb_pos_lt_one_real`,
  `TauCeti.Probability.not_isPoissonRandomMeasure_dirac_dirac_real`: domain-authentic positive and
  negative witnesses on `ℝ`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Bivariate Mecke identity, second moments, and Poisson covariance -/

namespace TauCeti.Probability

section BivariateAndCovariance

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private def lintegralTruncParam {α : Type*} (Λ : Measure X) [SigmaFinite Λ]
    (h : α × X × Measure X → ℝ≥0∞) (p : α × Measure X) : ℝ≥0∞ :=
  ∑' n, {q : α × Measure X | q.2 (disjointed (spanningSets Λ) n) < ∞}.indicator
    (fun q ↦ ∫⁻ y in disjointed (spanningSets Λ) n, h (q.1, y, q.2) ∂q.2) p

private lemma measurable_lintegralTruncParam {α : Type*} [MeasurableSpace α] (Λ : Measure X)
    [SigmaFinite Λ] {h : α × X × Measure X → ℝ≥0∞} (hh : Measurable h) :
    Measurable (lintegralTruncParam Λ h) :=
  Measurable.tsum fun n ↦ Measure.measurable_indicator_lt_top_setLIntegral_param
    (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n) hh

private lemma lintegralTruncParam_eq_of_lt_top {α : Type*} (Λ : Measure X)
    [SigmaFinite Λ] (h : α × X × Measure X → ℝ≥0∞) (a : α) (μ : Measure X)
    (hfin : ∀ n, μ (disjointed (spanningSets Λ) n) < ∞) :
    lintegralTruncParam Λ h (a, μ) = ∫⁻ y, h (a, y, μ) ∂μ := by
  have hterm (n : ℕ) :
      {q : α × Measure X | q.2 (disjointed (spanningSets Λ) n) < ∞}.indicator
        (fun q ↦ ∫⁻ y in disjointed (spanningSets Λ) n, h (q.1, y, q.2) ∂q.2) (a, μ) =
        ∫⁻ y in disjointed (spanningSets Λ) n, h (a, y, μ) ∂μ := by simp [hfin n]
  dsimp [lintegralTruncParam]
  simp_rw [hterm]
  rw [← lintegral_sum_measure,
    ← Measure.restrict_iUnion (disjoint_disjointed _)
      (MeasurableSet.disjointed (measurableSet_spanningSets Λ)),
    iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]

private lemma ae_disjointed_spanningSets_lt_top [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, ∀ n, N ω (disjointed (spanningSets Λ) n) < ∞ :=
  ae_all_iff.mpr fun n ↦ h.ae_lt_top (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n)
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top Λ n))

/-- **Iterated bivariate Mecke identity.** Applying Mecke's theorem twice decomposes the double
integral against `N ω` into an off-diagonal double insertion against `Λ` plus a diagonal single
insertion against `Λ`. -/
theorem IsPoissonRandomMeasure.lintegral_lintegral_mecke [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {h : X × X × Measure X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ∫⁻ x, ∫⁻ y, h (x, y, N ω) ∂N ω ∂N ω ∂P =
      (∫⁻ x, ∫⁻ y, ∫⁻ ω, h (x, y, N ω + Measure.dirac x + Measure.dirac y) ∂P ∂Λ ∂Λ) +
        ∫⁻ x, ∫⁻ ω, h (x, x, N ω + Measure.dirac x) ∂P ∂Λ := by
  let g : X × Measure X → ℝ≥0∞ := lintegralTruncParam Λ h
  have hg : Measurable g := measurable_lintegralTruncParam Λ hh
  have hae_fin := ae_disjointed_spanningSets_lt_top hp
  have hlhs : (∫⁻ ω, ∫⁻ x, ∫⁻ y, h (x, y, N ω) ∂N ω ∂N ω ∂P) =
      ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P :=
    lintegral_congr_ae (hae_fin.mono fun ω hω ↦
      lintegral_congr fun x ↦ (lintegralTruncParam_eq_of_lt_top Λ h x (N ω) hω).symm)
  rw [hlhs, hp.lintegral_mecke hg]
  have hrhs (x : X) : (∫⁻ ω, g (x, N ω + Measure.dirac x) ∂P) =
      (∫⁻ y, ∫⁻ ω, h (x, y, N ω + Measure.dirac x + Measure.dirac y) ∂P ∂Λ) +
        ∫⁻ ω, h (x, x, N ω + Measure.dirac x) ∂P := by
    have hae_add : (fun ω ↦ g (x, N ω + Measure.dirac x)) =ᵐ[P] fun ω ↦
        (∫⁻ y, h (x, y, N ω + Measure.dirac x) ∂N ω) + h (x, x, N ω + Measure.dirac x) := by
      filter_upwards [hae_fin] with ω hω
      have hfin_add (n : ℕ) : (N ω + Measure.dirac x) (disjointed (spanningSets Λ) n) < ∞ := by
        rw [add_apply]
        exact ENNReal.add_lt_top.mpr ⟨hω n, (measure_mono (subset_univ _)).trans_lt (by simp)⟩
      have hm_y : Measurable fun y : X ↦ h (x, y, N ω + Measure.dirac x) :=
        hh.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      dsimp only [g]
      rw [lintegralTruncParam_eq_of_lt_top Λ h x _ hfin_add, lintegral_add_measure,
        lintegral_dirac' x hm_y]
    have hm_diag : Measurable fun ω ↦ h (x, x, N ω + Measure.dirac x) :=
      hh.comp (measurable_const.prodMk (measurable_const.prodMk
        (hp.measurable.add measurable_const)))
    rw [lintegral_congr_ae hae_add, lintegral_add_right _ hm_diag]
    congr 1
    rw [hp.lintegral_mecke (g := fun q : X × Measure X ↦ h (x, q.1, q.2 + Measure.dirac x))
      (hh.comp (measurable_const.prodMk (measurable_fst.prodMk
        (measurable_snd.add measurable_const))))]
    exact lintegral_congr fun y ↦ lintegral_congr fun ω ↦ by rw [add_right_comm]
  simp_rw [hrhs]
  let := hp.isProbabilityMeasure
  have hm_diag_x : Measurable fun x : X ↦ ∫⁻ ω, h (x, x, N ω + Measure.dirac x) ∂P :=
    (hh.comp (measurable_fst.prodMk (measurable_fst.prodMk
      ((hp.measurable.comp measurable_snd).add
        (Measure.measurable_dirac.comp measurable_fst))))).lintegral_prod_right'
  exact lintegral_add_right _ hm_diag_x

/-- **Product bivariate Mecke identity.** Under sigma-finite intensity `Λ`, the integral against
the product measure `(N ω).prod (N ω)` splits into an off-diagonal `Λ.prod Λ` integral and a
diagonal `Λ` integral. -/
theorem IsPoissonRandomMeasure.lintegral_mecke_prod [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {h : X × X × Measure X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ∫⁻ p, h (p.1, p.2, N ω) ∂((N ω).prod (N ω)) ∂P =
      (∫⁻ p, ∫⁻ ω, h (p.1, p.2, N ω + Measure.dirac p.1 + Measure.dirac p.2) ∂P ∂(Λ.prod Λ)) +
        ∫⁻ x, ∫⁻ ω, h (x, x, N ω + Measure.dirac x) ∂P ∂Λ := by
  let := hp.isProbabilityMeasure
  have hae : (fun ω ↦ ∫⁻ p, h (p.1, p.2, N ω) ∂((N ω).prod (N ω))) =ᵐ[P]
      fun ω ↦ ∫⁻ x, ∫⁻ y, h (x, y, N ω) ∂N ω ∂N ω :=
    hp.ae_sigmaFinite.mono fun ω _ ↦ lintegral_prod _
      (hh.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).aemeasurable
  rw [lintegral_congr_ae hae, hp.lintegral_lintegral_mecke hh]
  congr 1
  have hm_inner : Measurable fun p : X × X ↦
      ∫⁻ ω, h (p.1, p.2, N ω + Measure.dirac p.1 + Measure.dirac p.2) ∂P :=
    (hh.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        (((hp.measurable.comp measurable_snd).add
          (Measure.measurable_dirac.comp (measurable_fst.comp measurable_fst))).add
          (Measure.measurable_dirac.comp
            (measurable_snd.comp measurable_fst)))))).lintegral_prod_right'
  exact (lintegral_prod _ hm_inner.aemeasurable).symm

/-- **Second moment of a nonnegative Poisson linear functional.** -/
theorem IsPoissonRandomMeasure.lintegral_sq_lintegral [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂N ω) ^ 2 ∂P =
      (∫⁻ x, f x ^ 2 ∂Λ) + (∫⁻ x, f x ∂Λ) ^ 2 := by
  let := hp.isProbabilityMeasure
  have hprod := hp.lintegral_lintegral_mecke (h := fun q ↦ f q.1 * f q.2.1)
    ((hf.comp measurable_fst).mul (hf.comp (measurable_fst.comp measurable_snd)))
  have hsq (μ : Measure X) : (∫⁻ x, ∫⁻ y, f x * f y ∂μ ∂μ) = (∫⁻ x, f x ∂μ) ^ 2 := by
    simp_rw [lintegral_const_mul _ hf]; rw [lintegral_mul_const _ hf, sq]
  simp_rw [hsq] at hprod
  rw [hprod]
  simp only [lintegral_const, measure_univ, mul_one, hsq Λ, ← sq, add_comm]

private lemma integrable_mul_of_sq_integrable {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun x ↦ f x ^ 2) Λ) (hg2 : Integrable (fun x ↦ g x ^ 2) Λ) :
    Integrable (fun x ↦ f x * g x) Λ := by
  refine (hf2.add hg2).mono' (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  have habs : 2 * (|f x| * |g x|) ≤ f x ^ 2 + g x ^ 2 := by
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  linarith [mul_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))]

private lemma integrable_max_zero_sq {f : X → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x ↦ f x ^ 2) Λ) :
    Integrable (fun x ↦ max (f x) 0 ^ 2) Λ := by
  refine hf2.mono' ((hf.max measurable_const).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [] with x
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : 0 ≤ f x
  · simp [max_eq_left hx]
  · push Not at hx; simp [max_eq_right hx.le, sq_nonneg]

private lemma cov_nonneg [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ)
    {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x)
    (hui : Integrable u Λ) (hvi : Integrable v Λ)
    (hu2 : Integrable (fun x ↦ u x ^ 2) Λ) (hv2 : Integrable (fun x ↦ v x ^ 2) Λ) :
    Integrable (fun ω ↦ (∫ x, u x ∂N ω - ∫ x, u x ∂Λ) * (∫ x, v x ∂N ω - ∫ x, v x ∂Λ)) P ∧
      ∫ ω, (∫ x, u x ∂N ω - ∫ x, u x ∂Λ) * (∫ x, v x ∂N ω - ∫ x, v x ∂Λ) ∂P =
        ∫ x, u x * v x ∂Λ := by
  let := hp.isProbabilityMeasure
  let Fu : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (u x) ∂N ω
  let Fv : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (v x) ∂N ω
  have hFu_m : Measurable Fu := (Measure.measurable_lintegral hu.ennreal_ofReal).comp hp.measurable
  have hFv_m : Measurable Fv := (Measure.measurable_lintegral hv.ennreal_ofReal).comp hp.measurable
  have hm_prod := hp.lintegral_lintegral_mecke
    (h := fun q ↦ ENNReal.ofReal (u q.1) * ENNReal.ofReal (v q.2.1))
    ((hu.ennreal_ofReal.comp measurable_fst).mul
      (hv.ennreal_ofReal.comp (measurable_fst.comp measurable_snd)))
  have hlhs (ω : Ω) :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (u x) * ENNReal.ofReal (v y) ∂N ω ∂N ω) = Fu ω * Fv ω := by
    simp_rw [lintegral_const_mul _ hv.ennreal_ofReal]
    exact lintegral_mul_const _ hu.ennreal_ofReal
  simp_rw [hlhs] at hm_prod
  have huv_int : Integrable (fun x ↦ u x * v x) Λ :=
    integrable_mul_of_sq_integrable hu hv hu2 hv2
  have hrhs1 : (∫⁻ x, ∫⁻ y, ∫⁻ _ : Ω, ENNReal.ofReal (u x) * ENNReal.ofReal (v y) ∂P ∂Λ ∂Λ) =
      (∫⁻ x, ENNReal.ofReal (u x) ∂Λ) * ∫⁻ y, ENNReal.ofReal (v y) ∂Λ := by
    simp only [lintegral_const, measure_univ, mul_one]
    simp_rw [lintegral_const_mul _ hv.ennreal_ofReal]
    exact lintegral_mul_const _ hu.ennreal_ofReal
  have hrhs2 : (∫⁻ x, ∫⁻ _ : Ω, ENNReal.ofReal (u x) * ENNReal.ofReal (v x) ∂P ∂Λ) =
      ∫⁻ x, ENNReal.ofReal (u x * v x) ∂Λ := by
    simp only [lintegral_const, measure_univ, mul_one]
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (hu0 x)).symm
  rw [hrhs1, hrhs2] at hm_prod
  have ofReal_lt {w : X → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hwi : Integrable w Λ) :
      ∫⁻ x, ENNReal.ofReal (w x) ∂Λ < ∞ := by
    have heq : ∀ x, ENNReal.ofReal (w x) = ‖w x‖ₑ := fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (hw0 x)]
    simpa only [heq] using (show ∫⁻ x, ‖w x‖ₑ ∂Λ < ∞ from hwi.2)
  have hu_lt := ofReal_lt hu0 hui
  have hv_lt := ofReal_lt hv0 hvi
  have huv_lt := ofReal_lt (fun x ↦ mul_nonneg (hu0 x) (hv0 x)) huv_int
  have hprod_lt : ∫⁻ ω, Fu ω * Fv ω ∂P < ∞ :=
    hm_prod ▸ ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hu_lt hv_lt, huv_lt⟩
  have hFu_lt : ∫⁻ ω, Fu ω ∂P < ∞ := by
    simpa only [Fu, hp.lintegral_lintegral_eq hu.ennreal_ofReal] using hu_lt
  have hFv_lt : ∫⁻ ω, Fv ω ∂P < ∞ := by
    simpa only [Fv, hp.lintegral_lintegral_eq hv.ennreal_ofReal] using hv_lt
  let U : Ω → ℝ := fun ω ↦ ∫ x, u x ∂N ω
  let V : Ω → ℝ := fun ω ↦ ∫ x, v x ∂N ω
  have hUV_eq : (fun ω ↦ U ω * V ω) =ᵐ[P] fun ω ↦ (Fu ω * Fv ω).toReal := by
    filter_upwards [MeasureTheory.ae_lt_top hFu_m hFu_lt.ne,
      MeasureTheory.ae_lt_top hFv_m hFv_lt.ne] with ω _ _
    dsimp only [U, V]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hv0) hv.aestronglyMeasurable,
      ENNReal.toReal_mul]
  have hUV_int : Integrable (fun ω ↦ U ω * V ω) P :=
    (integrable_toReal_of_lintegral_ne_top (hFu_m.mul hFv_m).aemeasurable hprod_lt.ne).congr
      hUV_eq.symm
  have hU_int : Integrable U P := hp.integrable_integral hu hui
  have hV_int : Integrable V P := hp.integrable_integral hv hvi
  let mu := ∫ x, u x ∂Λ
  let mv := ∫ x, v x ∂Λ
  have hcov_expand (ω : Ω) : (U ω - mu) * (V ω - mv) =
      ((U ω * V ω - mu * V ω) - mv * U ω) + mu * mv := by ring
  have h1 : Integrable (fun ω ↦ U ω * V ω - mu * V ω) P := hUV_int.sub (hV_int.const_mul mu)
  have h2 : Integrable (fun ω ↦ (U ω * V ω - mu * V ω) - mv * U ω) P :=
    h1.sub (hU_int.const_mul mv)
  have hcov_int : Integrable (fun ω ↦ (U ω - mu) * (V ω - mv)) P :=
    (h2.add (integrable_const (mu * mv))).congr (ae_of_all _ fun ω ↦ (hcov_expand ω).symm)
  refine ⟨hcov_int, ?_⟩
  have hUV_mean : ∫ ω, U ω * V ω ∂P = mu * mv + ∫ x, u x * v x ∂Λ := by
    rw [integral_congr_ae hUV_eq,
      integral_toReal (f := fun a ↦ Fu a * Fv a) (hFu_m.mul hFv_m).aemeasurable
        (MeasureTheory.ae_lt_top (hFu_m.mul hFv_m) hprod_lt.ne),
      hm_prod, ENNReal.toReal_add (ENNReal.mul_lt_top hu_lt hv_lt).ne huv_lt.ne,
      ENNReal.toReal_mul,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hv0) hv.aestronglyMeasurable,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ mul_nonneg (hu0 x) (hv0 x))
        (hu.mul hv).aestronglyMeasurable]
  rw [integral_congr_ae (ae_of_all _ hcov_expand),
    integral_add h2 (integrable_const (mu * mv)),
    integral_sub h1 (hU_int.const_mul mv),
    integral_sub hUV_int (hV_int.const_mul mu),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    hp.integral_integral_eq hu hui, hp.integral_integral_eq hv hvi, hUV_mean]
  dsimp [mu, mv]
  ring

private lemma cov_signed [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f Λ) (hgi : Integrable g Λ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) Λ) (hg2 : Integrable (fun x ↦ g x ^ 2) Λ) :
    Integrable (fun ω ↦ (∫ x, f x ∂N ω - ∫ x, f x ∂Λ) * (∫ x, g x ∂N ω - ∫ x, g x ∂Λ)) P ∧
      ∫ ω, (∫ x, f x ∂N ω - ∫ x, f x ∂Λ) * (∫ x, g x ∂N ω - ∫ x, g x ∂Λ) ∂P =
        ∫ x, f x * g x ∂Λ := by
  let fPos : X → ℝ := fun x ↦ max (f x) 0
  let fNeg : X → ℝ := fun x ↦ max (-f x) 0
  let gPos : X → ℝ := fun x ↦ max (g x) 0
  let gNeg : X → ℝ := fun x ↦ max (-g x) 0
  have hfP : Measurable fPos := hf.max measurable_const
  have hfN : Measurable fNeg := hf.neg.max measurable_const
  have hgP : Measurable gPos := hg.max measurable_const
  have hgN : Measurable gNeg := hg.neg.max measurable_const
  have hfP2 := integrable_max_zero_sq hf hf2
  have hfN2 := integrable_max_zero_sq hf.neg (by simpa using hf2)
  have hgP2 := integrable_max_zero_sq hg hg2
  have hgN2 := integrable_max_zero_sq hg.neg (by simpa using hg2)
  let qPP : Ω → ℝ := fun ω ↦
    (∫ x, fPos x ∂N ω - ∫ x, fPos x ∂Λ) * (∫ x, gPos x ∂N ω - ∫ x, gPos x ∂Λ)
  let qPN : Ω → ℝ := fun ω ↦
    (∫ x, fPos x ∂N ω - ∫ x, fPos x ∂Λ) * (∫ x, gNeg x ∂N ω - ∫ x, gNeg x ∂Λ)
  let qNP : Ω → ℝ := fun ω ↦
    (∫ x, fNeg x ∂N ω - ∫ x, fNeg x ∂Λ) * (∫ x, gPos x ∂N ω - ∫ x, gPos x ∂Λ)
  let qNN : Ω → ℝ := fun ω ↦
    (∫ x, fNeg x ∂N ω - ∫ x, fNeg x ∂Λ) * (∫ x, gNeg x ∂N ω - ∫ x, gNeg x ∂Λ)
  have cPP : Integrable qPP P ∧ ∫ ω, qPP ω ∂P = ∫ x, fPos x * gPos x ∂Λ :=
    cov_nonneg hp hfP hgP (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
      hfi.pos_part hgi.pos_part hfP2 hgP2
  have cPN : Integrable qPN P ∧ ∫ ω, qPN ω ∂P = ∫ x, fPos x * gNeg x ∂Λ :=
    cov_nonneg hp hfP hgN (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
      hfi.pos_part hgi.neg_part hfP2 hgN2
  have cNP : Integrable qNP P ∧ ∫ ω, qNP ω ∂P = ∫ x, fNeg x * gPos x ∂Λ :=
    cov_nonneg hp hfN hgP (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
      hfi.neg_part hgi.pos_part hfN2 hgP2
  have cNN : Integrable qNN P ∧ ∫ ω, qNN ω ∂P = ∫ x, fNeg x * gNeg x ∂Λ :=
    cov_nonneg hp hfN hgN (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
      hfi.neg_part hgi.neg_part hfN2 hgN2
  have hf_split : ∫ x, f x ∂Λ = (∫ x, fPos x ∂Λ) - ∫ x, fNeg x ∂Λ := by
    rw [← integral_sub hfi.pos_part hfi.neg_part]
    congr 1 with x; exact (max_zero_sub_max_neg_zero_eq_self (f x)).symm
  have hg_split : ∫ x, g x ∂Λ = (∫ x, gPos x ∂Λ) - ∫ x, gNeg x ∂Λ := by
    rw [← integral_sub hgi.pos_part hgi.neg_part]
    congr 1 with x; exact (max_zero_sub_max_neg_zero_eq_self (g x)).symm
  have hae : (fun ω ↦ (∫ x, f x ∂N ω - ∫ x, f x ∂Λ) * (∫ x, g x ∂N ω - ∫ x, g x ∂Λ)) =ᵐ[P]
      fun ω ↦ ((qPP ω - qPN ω) - qNP ω) + qNN ω := by
    filter_upwards [hp.ae_integrable hfP hfi.pos_part, hp.ae_integrable hfN hfi.neg_part,
      hp.ae_integrable hgP hgi.pos_part, hp.ae_integrable hgN hgi.neg_part] with ω h1 h2 h3 h4
    have hf_ω : ∫ x, f x ∂N ω = (∫ x, fPos x ∂N ω) - ∫ x, fNeg x ∂N ω := by
      rw [← integral_sub h1 h2]
      congr 1 with x; exact (max_zero_sub_max_neg_zero_eq_self (f x)).symm
    have hg_ω : ∫ x, g x ∂N ω = (∫ x, gPos x ∂N ω) - ∫ x, gNeg x ∂N ω := by
      rw [← integral_sub h3 h4]
      congr 1 with x; exact (max_zero_sub_max_neg_zero_eq_self (g x)).symm
    dsimp only [qPP, qPN, qNP, qNN]
    rw [hf_ω, hg_ω, hf_split, hg_split]; ring
  have iq1 : Integrable (fun ω ↦ qPP ω - qPN ω) P := cPP.1.sub cPN.1
  have iq2 : Integrable (fun ω ↦ (qPP ω - qPN ω) - qNP ω) P := iq1.sub cNP.1
  refine ⟨(iq2.add cNN.1).congr hae.symm, ?_⟩
  have iPP := integrable_mul_of_sq_integrable hfP hgP hfP2 hgP2
  have iPN := integrable_mul_of_sq_integrable hfP hgN hfP2 hgN2
  have iNP := integrable_mul_of_sq_integrable hfN hgP hfN2 hgP2
  have iNN := integrable_mul_of_sq_integrable hfN hgN hfN2 hgN2
  have ip1 : Integrable (fun x ↦ fPos x * gPos x - fPos x * gNeg x) Λ := iPP.sub iPN
  have ip2 : Integrable (fun x ↦ (fPos x * gPos x - fPos x * gNeg x) - fNeg x * gPos x) Λ :=
    ip1.sub iNP
  rw [integral_congr_ae hae, integral_add iq2 cNN.1, integral_sub iq1 cNP.1,
    integral_sub cPP.1 cPN.1, cPP.2, cPN.2, cNP.2, cNN.2,
    ← integral_sub iPP iPN, ← integral_sub ip1 iNP, ← integral_add ip2 iNN]
  congr 1 with x
  have hfx := (max_zero_sub_max_neg_zero_eq_self (f x)).symm
  have hgx := (max_zero_sub_max_neg_zero_eq_self (g x)).symm
  calc fPos x * gPos x - fPos x * gNeg x - fNeg x * gPos x + fNeg x * gNeg x
      = (fPos x - fNeg x) * (gPos x - gNeg x) := by ring
    _ = f x * g x := by rw [← hfx, ← hgx]

/-- The centered product `(∫ f ∂N ω - ∫ f ∂Λ) * (∫ g ∂N ω - ∫ g ∂Λ)` is `P`-integrable whenever
`f, g` and `f ^ 2, g ^ 2` are `Λ`-integrable. -/
theorem IsPoissonRandomMeasure.integrable_sub_mul_sub [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f Λ) (hgi : Integrable g Λ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) Λ) (hg2 : Integrable (fun x ↦ g x ^ 2) Λ) :
    Integrable (fun ω ↦ (∫ x, f x ∂N ω - ∫ x, f x ∂Λ) * (∫ x, g x ∂N ω - ∫ x, g x ∂Λ)) P :=
  (cov_signed hp hf hg hfi hgi hf2 hg2).1

/-- **Real covariance identity for Poisson linear functionals** (centered-integral form). -/
theorem IsPoissonRandomMeasure.integral_sub_mul_sub [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f Λ) (hgi : Integrable g Λ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) Λ) (hg2 : Integrable (fun x ↦ g x ^ 2) Λ) :
    ∫ ω, (∫ x, f x ∂N ω - ∫ x, f x ∂Λ) * (∫ x, g x ∂N ω - ∫ x, g x ∂Λ) ∂P =
      ∫ x, f x * g x ∂Λ :=
  (cov_signed hp hf hg hfi hgi hf2 hg2).2

/-- **`L²(P)` membership of Poisson linear functionals** under sigma-finite intensity `Λ` and
`f ∈ L¹(Λ) ∩ L²(Λ)`. -/
theorem IsPoissonRandomMeasure.memLp_two_integral [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Measurable f)
    (hfi : Integrable f Λ) (hf2 : Integrable (fun x ↦ f x ^ 2) Λ) :
    MemLp (fun ω ↦ ∫ x, f x ∂N ω) 2 P := by
  let := hp.isProbabilityMeasure
  let m : ℝ := ∫ x, f x ∂Λ
  have hI : Integrable (fun ω ↦ ∫ x, f x ∂N ω) P := hp.integrable_integral hf hfi
  have hsq : Integrable (fun ω ↦ (∫ x, f x ∂N ω - m) ^ 2) P := by
    simpa only [m, sq] using hp.integrable_sub_mul_sub hf hf hfi hfi hf2 hf2
  have hcent : MemLp (fun ω ↦ ∫ x, f x ∂N ω - m) 2 P :=
    (memLp_two_iff_integrable_sq (hI.aestronglyMeasurable.sub aestronglyMeasurable_const)).mpr hsq
  convert hcent.add (memLp_const m) using 1
  ext ω; exact (sub_add_cancel _ _).symm

/-- **Bilinear `ProbabilityTheory.covariance` identity for Poisson linear functionals.** -/
theorem IsPoissonRandomMeasure.covariance_integral [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f Λ) (hgi : Integrable g Λ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) Λ) (hg2 : Integrable (fun x ↦ g x ^ 2) Λ) :
    cov[fun ω ↦ ∫ x, f x ∂N ω, fun ω ↦ ∫ x, g x ∂N ω; P] = ∫ x, f x * g x ∂Λ := by
  rw [ProbabilityTheory.covariance, hp.integral_integral_eq hf hfi, hp.integral_integral_eq hg hgi]
  exact hp.integral_sub_mul_sub hf hg hfi hgi hf2 hg2

/-- **Variance identity for Poisson linear functionals.** -/
theorem IsPoissonRandomMeasure.variance_integral [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Measurable f)
    (hfi : Integrable f Λ) (hf2 : Integrable (fun x ↦ f x ^ 2) Λ) :
    Var[fun ω ↦ ∫ x, f x ∂N ω; P] = ∫ x, f x ^ 2 ∂Λ := by
  rw [← covariance_self (hp.memLp_two_integral hf hfi hf2).aemeasurable,
    hp.covariance_integral hf hf hfi hfi hf2 hf2]
  simp_rw [sq]

end BivariateAndCovariance

/-! ### Non-vacuity and non-tautology witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: the standard unit-rate homogeneous Poisson random measure on `ℝ` has
void probability on `[0, 1]` strictly between `0` and `1`. -/
theorem exists_poisson_voidProb_pos_lt_one_real :
    ∃ P : Measure (Measure ℝ), IsPoissonRandomMeasure P id (volume : Measure ℝ) ∧
      0 < P.voidProb id (Icc (0 : ℝ) 1) ∧ P.voidProb id (Icc (0 : ℝ) 1) < 1 := by
  refine ⟨(volume : Measure ℝ).poissonLaw, isPoissonRandomMeasure_poissonLaw _, ?_, ?_⟩
  · rw [(isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)).voidProb_eq measurableSet_Icc,
      Real.volume_Icc]
    simp [pos_iff_ne_zero]
  · rw [(isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)).voidProb_eq measurableSet_Icc,
      Real.volume_Icc]
    simpa using ENNReal.expNeg_lt_one (x := (1 : ℝ≥0∞)) one_ne_zero

/-- Negative witness on `ℝ`: the deterministic single-atom random measure `δ_{δ_0}` on `ℝ` is a
probability law with mean measure `δ_0`, yet is **not** a Poisson random measure with intensity
`δ_0`. -/
theorem not_isPoissonRandomMeasure_dirac_dirac_real :
    (Measure.dirac (Measure.dirac (0 : ℝ))).bind id = Measure.dirac (0 : ℝ) ∧
      ¬ IsPoissonRandomMeasure (Measure.dirac (Measure.dirac (0 : ℝ))) id
          (Measure.dirac (0 : ℝ)) := by
  refine ⟨Measure.dirac_bind measurable_id _, fun h ↦ ?_⟩
  have hvoid := h.voidProb_eq (measurableSet_singleton (0 : ℝ))
  have hs : MeasurableSet {ω : Measure ℝ | (id ω) {(0 : ℝ)} = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe (measurableSet_singleton (0 : ℝ)))
      measurable_const
  have hlhs : (Measure.dirac (Measure.dirac (0 : ℝ))).voidProb id {(0 : ℝ)} = 0 := by
    rw [Measure.voidProb_def, Measure.dirac_apply' _ hs]
    simp [Measure.dirac_apply_of_mem (mem_singleton (0 : ℝ))]
  rw [hlhs, Measure.dirac_apply_of_mem (mem_singleton (0 : ℝ))] at hvoid
  exact ENNReal.one_ne_top (ENNReal.expNeg_eq_zero_iff.mp (ENNReal.coe_eq_zero.mp hvoid.symm))

end Witnesses

end TauCeti.Probability
