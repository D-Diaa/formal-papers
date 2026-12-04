module

public import PaperLib.Analysis.PDE.DispersiveDivergence.Basic
public import PaperLib.Analysis.PDE.DispersiveDivergence.FractalMaximalKernel
public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Order.Filter.ENNReal

/-!
# Fractal $N$-Maximal Estimate and Windowed Nikishin Contradiction Engine

This module establishes the global $N$-maximal estimate on finite $\alpha$-Frostman measures above
the Sobolev threshold $\alpha > n - 2s$ ($s > 0$) via FTC and dyadic shell decomposition of the
Gaussian regularization parameter, together with the windowed Baire–Nikishin–Bernoulli–Rademacher
contradiction engine linking fractal divergence-set dimension bounds to finite families of
frequency-integrable dispersive waves under standard Lean axioms.

## Main declarations

* `PaperLib.DispersiveDivergence.nMaximalEstimate_of_isFrostmanMeasure`.
* `PaperLib.DispersiveDivergence.exists_fractal_window_bernoulli_contradiction`.

## References

* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, DOI `10.1017/cbo9780511623813`.
* K. Falconer, *Fractal Geometry*, John Wiley & Sons, 2003, DOI `10.1002/0470013850`.
* E. M. Nikishin, *Resonance theorems and superlinear operators*, Russian Math. Surveys
  **25** (1970), no. 6, 125–187, DOI `10.1070/rm1970v025n06abeh001270`.
* J. A. Barceló, J. Bennett, A. Carbery, and K. M. Rogers, *On the dimension of divergence sets
  of dispersive equations*, Math. Ann. **349** (2010), no. 3, 599–622,
  DOI `10.1007/s00208-010-0529-z`.
* R. Lucà and K. M. Rogers, *Coherence on Fractals Versus Pointwise Convergence for the
  Schrödinger Equation*, Comm. Math. Phys. **351** (2016), no. 1, 341–359,
  DOI `10.1007/s00220-016-2722-8`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Pointwise convergence over fractals for dispersive
  equations with homogeneous symbol*, J. Math. Anal. Appl. **515** (2022), no. 1, 126385,
  DOI `10.1016/j.jmaa.2022.126385`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace BigOperators

namespace PaperLib.DispersiveDivergence

private lemma measurable_oscPhase {n : ℕ} {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) :=
  Complex.continuous_exp.measurable.comp <| measurable_const.mul <|
    Complex.continuous_ofReal.measurable.comp <|
      (continuous_const.inner continuous_id).measurable.add
        (measurable_const.mul (hψ.comp continuous_norm.measurable))

private lemma norm_exp_I_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-! ### Section 1: FTC Decomposition, Dyadic Shells, and Global $N$-Maximal Estimate -/

private def heatDerivOp {n : ℕ} {s : ℝ} (g : DispersiveSobolevSpace n s)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi) ^ n : ℝ)⁻¹ •
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      ((‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ

private lemma heatDeriv_mult_bound {n : ℕ} {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2)) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤
      (2 / r ^ 2) * Real.exp (-r * ‖ξ‖ ^ 2) := by
  have h1 : (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (neg_nonpos.mpr hs.le)
  have hfac := Real.pow_div_factorial_le_exp (x := r * ‖ξ‖ ^ 2) (by positivity) 2
  have hmul : r ^ 2 * (‖ξ‖ ^ 2) ^ 2 ≤ 2 * Real.exp (r * ‖ξ‖ ^ 2) := by
    have : (2 : ℕ).factorial = 2 := rfl
    rw [this, mul_pow] at hfac; norm_num at hfac; linarith
  have hexp_bd : (‖ξ‖ ^ 2) ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) ≤ 2 / r ^ 2 := by
    have hexp_pos : 0 < Real.exp (r * ‖ξ‖ ^ 2) := Real.exp_pos _
    rw [neg_mul, Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hr)]
    calc (‖ξ‖ ^ 2) ^ 2 * (Real.exp (r * ‖ξ‖ ^ 2))⁻¹ * r ^ 2
        = (r ^ 2 * (‖ξ‖ ^ 2) ^ 2) * (Real.exp (r * ‖ξ‖ ^ 2))⁻¹ := by ring
      _ ≤ (2 * Real.exp (r * ‖ξ‖ ^ 2)) * (Real.exp (r * ‖ξ‖ ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hexp_pos.le)
      _ = 2 := by field_simp [hexp_pos.ne']
  exact ((mul_le_of_le_one_right (sq_nonneg _) h1).trans_eq
    (by rw [mul_pow, sq (Real.exp _)]; ring)).trans
    (mul_le_mul_of_nonneg_right hexp_bd (Real.exp_pos _).le)

private lemma continuousOn_heatDerivOp {n : ℕ} {s : ℝ} (hs : 0 < s)
    (g : DispersiveSobolevSpace n s) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ heatDerivOp g p.1 p.2)
      (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  have hpos : ∀ r₀ : ℝ, 0 < r₀ →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ heatDerivOp g p.1 p.2)
        (Ioi r₀ ×ˢ univ) := fun r₀ hr₀ ↦ by
    have hdom := gaussian_mult_integrable hr₀
      ((continuous_norm.pow 2).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).measurable
      (heatDeriv_mult_bound hs hr₀) g
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.const_smul (M := ℝ) (continuous_of_dominated
      (bound := fun ξ ↦ |‖ξ‖ ^ 2 * Real.exp (-r₀ * ‖ξ‖ ^ 2)| * ‖g ξ‖)
      (fun p ↦ ((Complex.continuous_ofReal.comp <| (continuous_norm.pow 2).mul <|
        Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
        (Complex.continuous_exp.comp <| continuous_const.mul <| Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))).aestronglyMeasurable.mul
        (sobolev_aestronglyMeasurable g))
      (fun p ↦ ae_of_all _ fun ξ ↦ by
        have hp1 : r₀ < p.1.1 := p.2.1
        dsimp only [Pi.mul_apply, Function.comp_apply, Pi.pow_apply, Pi.neg_apply]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_real, mul_one,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖ξ‖])) (sq_nonneg _)) (norm_nonneg _))
      hdom (ae_of_all _ fun ξ ↦
        ((Complex.continuous_ofReal.comp <| continuous_const.mul <| Real.continuous_exp.comp <|
          ((continuous_fst.comp continuous_subtype_val).neg).mul continuous_const).mul
          (Complex.continuous_exp.comp <| continuous_const.mul <| Complex.continuous_ofReal.comp <|
            (continuous_snd.comp continuous_subtype_val).inner continuous_const)).mul
          continuous_const)) _
  intro p hp
  have hp1 : 0 < p.1 := hp.1.1
  exact ((hpos (p.1 / 2) (half_pos hp1)).continuousAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      ⟨show p.1 / 2 < p.1 by linarith, trivial⟩)).continuousWithinAt

private lemma integrable_cutoff_osc {n : ℕ} {s : ℝ} (hs : 0 < s) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (N : ℕ) (t : ℝ) (f : DispersiveSobolevSpace n s) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ) volume := by
  set c : ℝ := (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hbd : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (dispersiveGaussianCutoff (N + 1) ξ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤
        1 * Real.exp (-(2 * c) * ‖ξ‖ ^ 2) := fun ξ ↦ by
    rw [dispersiveGaussianCutoff_apply, one_mul, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * -(‖ξ‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2)) = -(2 * c) * ‖ξ‖ ^ 2 by
        dsimp [c]; push_cast; rw [div_eq_mul_inv]; ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (neg_nonpos.mpr hs.le))
  have hcut : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
      dispersiveGaussianCutoff (N + 1) ξ := by
    simp_rw [dispersiveGaussianCutoff_apply]
    exact Real.continuous_exp.measurable.comp (((continuous_norm.pow 2).div_const _).neg.measurable)
  exact (gaussian_mult_integrable (by positivity : 0 < 2 * c) hcut hbd f).mono'
    (((Complex.continuous_ofReal.measurable.comp hcut).mul
      (measurable_oscPhase hψ t x)).aestronglyMeasurable.mul (sobolev_aestronglyMeasurable f))
    (ae_of_all _ fun ξ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_real, mul_one])

private lemma smoothOp_zero_phase_eq_add_intervalIntegral {n : ℕ} {s : ℝ} (hs : 0 < s)
    (g : DispersiveSobolevSpace n s) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ((2 * Real.pi) ^ n : ℝ)⁻¹ •
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
          Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ =
    (((2 * Real.pi) ^ n : ℝ)⁻¹ •
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        (dispersiveGaussianCutoff 1 ξ : ℂ) *
          Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ) +
    ∫ r in ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹)..(1 : ℝ), heatDerivOp g r x := by
  set c : ℝ := (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 1 := inv_le_one_of_one_le₀ (by
    have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    nlinarith)
  have hdom := gaussian_mult_integrable hc_pos
    ((continuous_norm.pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).measurable
    (heatDeriv_mult_bound hs hc_pos) g
  let Q : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun r ξ ↦
    ((‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ
  have hQ_int : Integrable (Function.uncurry Q) ((volume.restrict (Ioc c 1)).prod volume) := by
    have h1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ((‖p.2‖ ^ 2 * Real.exp (-p.1 * ‖p.2‖ ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪x, p.2⟫_ℝ : ℂ)) :=
      (Complex.continuous_ofReal.comp <| (continuous_snd.norm.pow 2).mul <|
        Real.continuous_exp.comp <| continuous_fst.neg.mul (continuous_snd.norm.pow 2)).mul
        (Complex.continuous_exp.comp <| continuous_const.mul <| Complex.continuous_ofReal.comp <|
          continuous_const.inner continuous_snd)
    refine ((integrable_const (1 : ℝ)).mul_prod hdom).mono'
      (h1.aestronglyMeasurable.mul (sobolev_aestronglyMeasurable g).comp_snd) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    have hp1 : c < p.1 := hp.1
    dsimp [Function.uncurry, Q]
    rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_real,
      mul_one, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖p.2‖])) (sq_nonneg _)) (norm_nonneg _)
  have hftc_pt : ∀ ξ : EuclideanSpace ℝ (Fin n), (∫ r in Ioc c 1, Q r ξ) =
      ((dispersiveGaussianCutoff (N + 1) ξ : ℂ) -
        (dispersiveGaussianCutoff 1 ξ : ℂ)) *
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ := fun ξ ↦ by
    have hcont_r : Continuous fun r : ℝ ↦ ‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
    have hreal : (∫ r in c..1, ‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2)) =
        Real.exp (-c * ‖ξ‖ ^ 2) - Real.exp (-‖ξ‖ ^ 2) := by
      have hderiv : ∀ r ∈ uIcc c 1, HasDerivAt (fun t ↦ -Real.exp (-t * ‖ξ‖ ^ 2))
          (‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2)) r := fun r _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ -t * ‖ξ‖ ^ 2) (-(‖ξ‖ ^ 2)) r := by
          simpa using (hasDerivAt_id r).neg.mul_const (‖ξ‖ ^ 2)
        convert (hlin.exp).neg using 1; ring
      simpa [sub_neg_eq_add, neg_add_eq_sub, neg_one_mul] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_r.intervalIntegrable c 1)
    rw [show (fun r ↦ Q r ξ) = fun r ↦ ((‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ) by funext r; dsimp [Q]; ring,
      integral_mul_const,
      show (∫ r in Ioc c 1, ((‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) : ℝ) : ℂ)) =
          ((∫ r in Ioc c 1, ‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) : ℝ) : ℂ) from
        ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hcont_r.integrableOn_Ioc,
      ← intervalIntegral.integral_of_le hc_le, hreal, Complex.ofReal_sub, mul_assoc]
    congr 2
    · rw [dispersiveGaussianCutoff_apply]; congr 2; simp only [c, div_eq_mul_inv]; ring
    · rw [dispersiveGaussianCutoff_apply]; congr 2
      simp only [Nat.cast_one, one_pow, div_one]
  have hN_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ) volume := by
    simpa only [zero_mul, add_zero] using
      integrable_cutoff_osc hs (ψ := fun _ ↦ 0) measurable_const N 0 g x
  have h1_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (dispersiveGaussianCutoff 1 ξ : ℂ) *
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ) volume := by
    simpa only [zero_mul, add_zero] using
      integrable_cutoff_osc hs (ψ := fun _ ↦ 0) measurable_const 0 0 g x
  rw [intervalIntegral.integral_of_le hc_le,
    show (∫ r in Ioc c 1, heatDerivOp g r x) =
      ((2 * Real.pi) ^ n : ℝ)⁻¹ • ∫ r in Ioc c 1, ∫ ξ, Q r ξ by
        simp_rw [heatDerivOp, Q, integral_smul],
    integral_integral_swap hQ_int]
  simp_rw [hftc_pt]
  rw [show (∫ ξ, ((dispersiveGaussianCutoff (N + 1) ξ : ℂ) -
        (dispersiveGaussianCutoff 1 ξ : ℂ)) *
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ) =
      (∫ ξ, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ) -
      (∫ ξ, (dispersiveGaussianCutoff 1 ξ : ℂ) *
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ) by
    rw [← integral_sub hN_int h1_int]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
    smul_sub, add_sub_cancel]

private lemma ennreal_add_sq_le (a b : ℝ≥0∞) :
    (a + b) ^ (2 : ℝ) ≤ 2 * a ^ (2 : ℝ) + 2 * b ^ (2 : ℝ) := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, ENNReal.rpow_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast]
  have h2ab : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    rcases le_total a b with hab | hba
    · rcases eq_or_ne b ⊤ with rfl | hb; · simp [pow_two]
      have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
      lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb; norm_cast
      exact_mod_cast (show (2 : ℝ) * (a * b) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 by
        nlinarith [sq_nonneg ((a : ℝ) - b)])
    · rcases eq_or_ne a ⊤ with rfl | ha; · simp [pow_two]
      have hb : b ≠ ⊤ := ne_top_of_le_ne_top ha hba
      lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb; norm_cast
      exact_mod_cast (show (2 : ℝ) * (a * b) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 by
        nlinarith [sq_nonneg ((a : ℝ) - b)])
  calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    _ ≤ a ^ 2 + b ^ 2 + (a ^ 2 + b ^ 2) := by gcongr
    _ = 2 * a ^ 2 + 2 * b ^ 2 := by ring

private lemma lintegral_sq_le_mul_lintegral_inv_mul_sq {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {w f : X → ℝ≥0∞} (hw : AEMeasurable w ν) (hf : AEMeasurable f ν)
    (hw_pos : ∀ᵐ x ∂ν, w x ≠ 0 ∧ w x ≠ ⊤) :
    (∫⁻ x, f x ∂ν) ^ (2 : ℝ) ≤ (∫⁻ x, w x ∂ν) * (∫⁻ x, (w x)⁻¹ * (f x) ^ (2 : ℝ) ∂ν) := by
  have h1 : (∫⁻ x, f x ∂ν) =
      ∫⁻ x, (w x ^ (1 / 2 : ℝ)) * ((w x)⁻¹ ^ (1 / 2 : ℝ) * f x) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hw_pos] with x ⟨hx0, hxtop⟩
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_inv_cancel hx0 hxtop, ENNReal.one_rpow, one_mul]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (hw.pow_const (1 / 2 : ℝ)) ((hw.inv.pow_const (1 / 2 : ℝ)).mul hf)
  have hlhs : (∫⁻ x, (w x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂ν) = ∫⁻ x, w x ∂ν :=
    lintegral_congr fun _ ↦ by
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hrhs : (∫⁻ x, ((w x)⁻¹ ^ (1 / 2 : ℝ) * f x) ^ (2 : ℝ) ∂ν) =
      ∫⁻ x, (w x)⁻¹ * (f x) ^ (2 : ℝ) ∂ν :=
    lintegral_congr fun _ ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  rw [h1]
  calc (∫⁻ x, (w x ^ (1 / 2 : ℝ)) * ((w x)⁻¹ ^ (1 / 2 : ℝ) * f x) ∂ν) ^ (2 : ℝ)
      ≤ ((∫⁻ x, (w x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ((w x)⁻¹ ^ (1 / 2 : ℝ) * f x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        gcongr; simpa [Pi.mul_apply] using hhold
    _ = _ := by
        rw [hlhs, hrhs, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]

private lemma continuousOn_shellOp {n : ℕ} {s : ℝ} (hs : 0 < s)
    (g : DispersiveSobolevSpace n s)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) {R : ℝ} (_hR : 0 ≤ R)
    (hE_bd : ∀ ξ ∈ E, ‖ξ‖ ≤ R) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ((2 * Real.pi) ^ n : ℝ)⁻¹ •
        ∫ ξ, Complex.ofReal (E.indicator (fun ξ ↦ ‖ξ‖ ^ 2 * Real.exp (-p.1 * ‖ξ‖ ^ 2)) ξ) *
          Complex.exp (Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ)) * g ξ)
      (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      |E.indicator (fun _ ↦ R ^ 2) ξ| * ‖g ξ‖) volume := by
    refine gaussian_mult_integrable (a := 1) (A := (R ^ 2) ^ 2 * Real.exp (R ^ 2))
      zero_lt_one (measurable_const.indicator hE) (fun ξ ↦ ?_) g
    by_cases hξ : ξ ∈ E
    · rw [Set.indicator_of_mem hξ]
      have hsq : ‖ξ‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hE_bd ξ hξ) 2
      have hsob : (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (neg_nonpos.mpr hs.le)
      have hone : (1 : ℝ) ≤ Real.exp (R ^ 2) * Real.exp (-1 * ‖ξ‖ ^ 2) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc (R ^ 2) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s)
          ≤ (R ^ 2) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsob (sq_nonneg _)
        _ ≤ (R ^ 2) ^ 2 * (Real.exp (R ^ 2) * Real.exp (-1 * ‖ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hone (sq_nonneg _)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hξ, zero_pow two_ne_zero, zero_mul]; positivity
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.const_smul (M := ℝ) (continuous_of_dominated
    (bound := fun ξ ↦ |E.indicator (fun _ ↦ R ^ 2) ξ| * ‖g ξ‖) (fun p ↦ ?_)
    (fun p ↦ ae_of_all _ fun ξ ↦ ?_) hdom (ae_of_all _ fun ξ ↦ ?_)) _
  · have hm : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
        E.indicator (fun ξ ↦ ‖ξ‖ ^ 2 * Real.exp (-p.1.1 * ‖ξ‖ ^ 2)) ξ :=
      ((continuous_norm.pow 2).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).measurable.indicator hE
    exact ((Complex.continuous_ofReal.measurable.comp hm).mul
      (Complex.continuous_exp.measurable.comp <| measurable_const.mul <|
        Complex.continuous_ofReal.measurable.comp
          (continuous_const.inner continuous_id).measurable)).aestronglyMeasurable.mul
      (sobolev_aestronglyMeasurable g)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_real, mul_one]
    by_cases hξ : ξ ∈ E
    · have hp1 : 0 < p.1.1 := p.2.1.1
      rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (sq_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖]))).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hE_bd ξ hξ) 2)) (norm_nonneg _)
    · simp [Set.indicator_of_notMem hξ]
  · by_cases hξ : ξ ∈ E
    · simp only [Set.indicator_of_mem hξ]
      exact ((Complex.continuous_ofReal.comp <| continuous_const.mul <| Real.continuous_exp.comp <|
        ((continuous_fst.comp continuous_subtype_val).neg).mul continuous_const).mul
        (Complex.continuous_exp.comp <| continuous_const.mul <| Complex.continuous_ofReal.comp <|
          (continuous_snd.comp continuous_subtype_val).inner continuous_const)).mul continuous_const
    · simp only [Set.indicator_of_notMem hξ, Complex.ofReal_zero, zero_mul]; exact continuous_const

private lemma lintegral_exp_weight_le_one (c : ℝ) (hc : 0 < c) :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (c * Real.exp (-r * c))) ≤ 1 := by
  have hcont : Continuous fun r : ℝ ↦ c * Real.exp (-r * c) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
  have hval : (∫ r in Ioo (0 : ℝ) 1, c * Real.exp (-r * c)) = 1 - Real.exp (-c) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ -Real.exp (-t * c))
        (c * Real.exp (-r * c)) r := fun r _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -t * c) (-c) r := by
        simpa using (hasDerivAt_id r).neg.mul_const c
      convert (hlin.exp).neg using 1; ring
    simpa [sub_neg_eq_add, neg_add_eq_sub] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
    (ae_of_all _ fun r ↦ mul_nonneg hc.le (Real.exp_pos _).le), hval, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-c)])

private lemma heatDeriv_lintegral_sq_le {n : ℕ} {s α : ℝ} (hs : 0 < s) (hα0 : 0 ≤ α)
    (hα : (n : ℝ) - 2 * s < α) {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {C_F : ℝ≥0∞} (hμ : MeasureTheory.IsFrostmanMeasure μ α C_F ⊤) :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ g : DispersiveSobolevSpace n s,
      AEMeasurable (fun x ↦ (∫⁻ r in Ioo (0 : ℝ) 1, ‖heatDerivOp g r x‖ₑ) ^ (2 : ℝ)) μ ∧
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ r in Ioo (0 : ℝ) 1, ‖heatDerivOp g r x‖ₑ) ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal C_H * ENNReal.ofReal (‖g‖ ^ 2) := by
  set C_base : ℝ := ((2 * Real.pi) ^ n)⁻¹ * Real.pi ^ ((n : ℝ) / 2) * (4 : ℝ) ^ (α / 2) *
    frostmanLogConst α * C_F.toReal
  have hCbase_nn : 0 ≤ C_base := by
    have := frostmanLogConst_pos α; have := ENNReal.toReal_nonneg (a := C_F); positivity
  set q : ℝ := (4 : ℝ) ^ (-(α - ((n : ℝ) - 2 * s)) / 4)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have _h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  set K_shell : ℝ := (4 * Real.exp 1) ^ 2 * Real.exp 1 * (4 : ℝ) ^ s
  set C_H : ℝ := C_base * K_shell * (1 - q)⁻¹ ^ 2 + 1
  refine ⟨C_H, by positivity, fun g ↦ ⟨?_, ?_⟩⟩
  · have hprod_eq : (volume.restrict (Ioo (0 : ℝ) 1)).prod μ =
        (volume.prod μ).restrict (Ioo (0 : ℝ) 1 ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hm : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖heatDerivOp g p.1 p.2‖ₑ)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod μ) := by
      rw [hprod_eq]
      exact ((continuousOn_heatDerivOp hs g).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)).aemeasurable.eNorm
    exact (hm.comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving).lintegral_prod_right'.pow_const _
  · let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ match i with
      | 0 => {ξ | ‖ξ‖ < 1}
      | k + 1 => {ξ | (2 : ℝ) ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1)}
    let mS : ℕ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun k r ↦ (S k).indicator (fun ξ ↦ ‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2))
    let HS : ℕ → ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun k r x ↦
      ((2 * Real.pi) ^ n : ℝ)⁻¹ •
        ∫ ξ, Complex.ofReal (mS k r ξ) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ
    let wS : ℕ → ℝ → ℝ := fun k r ↦ match k with
      | 0 => 1 * Real.exp (-r * 1)
      | j + 1 => (4 : ℝ) ^ j * Real.exp (-r * (4 : ℝ) ^ j)
    have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ by
      cases k with
      | zero => exact (isOpen_lt continuous_norm continuous_const).measurableSet
      | succ j =>
        exact (isClosed_le continuous_const continuous_norm).measurableSet.inter
          (isOpen_lt continuous_norm continuous_const).measurableSet
    have hS_bd : ∀ k, ∀ ξ ∈ S k, ‖ξ‖ ≤ (2 : ℝ) ^ k := fun k ξ hξ ↦ by
      cases k with | zero => simpa using hξ.le | succ j => exact hξ.2.le
    have hmS_meas : ∀ k r, Measurable (mS k r) := fun k r ↦
      ((continuous_norm.pow 2).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).measurable.indicator (hS_meas k)
    have hmS_bound : ∀ k, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ξ : EuclideanSpace ℝ (Fin n),
        (mS k r ξ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤
          (K_shell * (wS k r) ^ 2 * (4 : ℝ) ^ (-((k : ℝ) * s))) *
            Real.exp (-((4 : ℝ) ^ (-(k : ℝ))) * ‖ξ‖ ^ 2) := fun k r ⟨hr0, hr1⟩ ξ ↦ by
      by_cases hξ : ξ ∈ S k
      · rw [show mS k r ξ = ‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) from Set.indicator_of_mem hξ _]
        have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hhi : ‖ξ‖ ^ 2 ≤ (4 : ℝ) ^ k := by
          rw [← h4k]; exact pow_le_pow_left₀ (norm_nonneg _) (hS_bd k ξ hξ) 2
        have hone : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-((4 : ℝ) ^ (-(k : ℝ))) * ‖ξ‖ ^ 2) := by
          rw [← Real.exp_add]; refine Real.one_le_exp ?_
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
          have : ((4 : ℝ) ^ k)⁻¹ * ‖ξ‖ ^ 2 ≤ 1 := by
            rw [← div_eq_inv_mul, div_le_one (by positivity)]; exact hhi
          linarith
        have hsob : (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ (4 : ℝ) ^ s * (4 : ℝ) ^ (-((k : ℝ) * s)) := by
          cases k with
          | zero =>
            simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one]
            exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖])
              (neg_nonpos.mpr hs.le)).trans (Real.one_le_rpow (by norm_num) hs.le)
          | succ j =>
            have h4j : (4 : ℝ) ^ j ≤ 1 + ‖ξ‖ ^ 2 := by
              have hlo : (4 : ℝ) ^ j ≤ ‖ξ‖ ^ 2 := by
                rw [show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num]
                exact pow_le_pow_left₀ (by positivity) hξ.1 2
              linarith
            refine (Real.rpow_le_rpow_of_nonpos (by positivity) h4j
              (neg_nonpos.mpr hs.le)).trans_eq ?_
            rw [← Real.rpow_natCast (4 : ℝ) j, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; congr 1; push_cast; ring
        have hpt_w : ‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) ≤ (4 * Real.exp 1) * wS k r := by
          cases k with
          | zero =>
            dsimp [wS]
            have h1 : ‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) ≤ 1 :=
              (mul_le_of_le_one_right (sq_nonneg _)
                (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖]))).trans (by simpa using hhi)
            have h2 : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-r * 1) := by
              rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
            nlinarith [Real.exp_pos 1, Real.exp_pos (-r * 1)]
          | succ j =>
            dsimp [wS]
            have hlo : (4 : ℝ) ^ j ≤ ‖ξ‖ ^ 2 := by
              rw [show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num]
              exact pow_le_pow_left₀ (by positivity) hξ.1 2
            have hhi' : ‖ξ‖ ^ 2 ≤ 4 * (4 : ℝ) ^ j := by rw [← pow_succ']; exact hhi
            have hexp : Real.exp (-r * ‖ξ‖ ^ 2) ≤ Real.exp (-r * (4 : ℝ) ^ j) :=
              Real.exp_le_exp.mpr (by nlinarith)
            have h1 : ‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) ≤
                4 * ((4 : ℝ) ^ j * Real.exp (-r * (4 : ℝ) ^ j)) :=
              (mul_le_mul hhi' hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
            have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ j)
              (Real.exp_pos (-r * (4 : ℝ) ^ j)).le]
        have hsq_m : (‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2)) ^ 2 ≤
            (4 * Real.exp 1) ^ 2 * (wS k r) ^ 2 :=
          (pow_le_pow_left₀ (by positivity) hpt_w 2).trans_eq (by ring)
        have hbase : (‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2)) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤
            ((4 * Real.exp 1) ^ 2 * (wS k r) ^ 2) * ((4 : ℝ) ^ s * (4 : ℝ) ^ (-((k : ℝ) * s))) :=
          mul_le_mul hsq_m hsob (by positivity) (by positivity)
        have hmul1 := mul_le_mul_of_nonneg_left hone
          (by positivity : 0 ≤ (4 * Real.exp 1) ^ 2 * (wS k r) ^ 2 *
            ((4 : ℝ) ^ s * (4 : ℝ) ^ (-((k : ℝ) * s))))
        calc _ ≤ _ := hbase
          _ ≤ _ := by simpa only [mul_one] using hmul1
          _ = _ := by dsimp [K_shell]; ring
      · rw [show mS k r ξ = 0 from Set.indicator_of_notMem hξ _]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]; positivity
    have hpart_le : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖heatDerivOp g r x‖ₑ ≤ ∑' k : ℕ, ‖HS k r x‖ₑ := fun r hr x ↦ by
      have hS_disj : Pairwise (Function.onFun Disjoint S) := by
        intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro ξ hξi hξj
        cases i with
        | zero => cases j with
          | zero => exact hij rfl
          | succ k =>
            exact not_lt_of_ge ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hξj.1) hξi
        | succ k => cases j with
          | zero =>
            exact not_lt_of_ge ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hξi.1) hξj
          | succ l =>
            rcases lt_or_gt_of_ne (fun h ↦ hij (congrArg Nat.succ h)) with hkl | hlk
            · exact not_lt_of_ge ((pow_le_pow_right₀ (by norm_num) hkl).trans hξj.1) hξi.2
            · exact not_lt_of_ge ((pow_le_pow_right₀ (by norm_num) hlk).trans hξi.1) hξj.2
      have hS_cover : (⋃ i : ℕ, S i) = univ := by
        ext ξ; simp only [mem_iUnion, mem_univ, iff_true]
        by_cases h1 : ‖ξ‖ < 1; · exact ⟨0, h1⟩
        · push Not at h1
          have hex : ∃ m : ℕ, ‖ξ‖ < (2 : ℝ) ^ m := by
            obtain ⟨m, hm⟩ := exists_nat_gt ‖ξ‖
            exact ⟨m, hm.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
          classical
          have hm_lt : ‖ξ‖ < (2 : ℝ) ^ (Nat.find hex) := Nat.find_spec hex
          have hm_ne : Nat.find hex ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm_lt; linarith
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
          have hlo : (2 : ℝ) ^ k ≤ ‖ξ‖ := not_lt.mp (Nat.find_min hex (by omega))
          rw [hk] at hm_lt; exact ⟨k + 1, hlo, hm_lt⟩
      let F_ξ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
        ((‖ξ‖ ^ 2 * Real.exp (-r * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ
      have hF_int : Integrable F_ξ volume :=
        (gaussian_mult_integrable hr.1 ((continuous_norm.pow 2).mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_norm.pow 2)))).measurable
          (heatDeriv_mult_bound hs hr.1) g).mono'
          (((Complex.continuous_ofReal.comp <| (continuous_norm.pow 2).mul <|
            Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
            (Complex.continuous_exp.comp <| continuous_const.mul <| Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_id))).aestronglyMeasurable.mul
            (sobolev_aestronglyMeasurable g))
          (ae_of_all _ fun ξ ↦ by
            dsimp [F_ξ]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_exp_I_real, mul_one])
      have hsum := MeasureTheory.hasSum_integral_iUnion hS_meas hS_disj
        (show IntegrableOn F_ξ (⋃ i, S i) volume by rw [hS_cover]; exact hF_int.integrableOn)
      rw [hS_cover, setIntegral_univ] at hsum
      have hle : ‖heatDerivOp g r x‖ₑ ≤
          ∑' i : ℕ, ‖((2 * Real.pi) ^ n : ℝ)⁻¹ • ∫ ξ in S i, F_ξ ξ‖ₑ :=
        le_of_tendsto ((continuous_eNorm.tendsto _).comp
          (hsum.const_smul (((2 * Real.pi) ^ n : ℝ)⁻¹)))
          (Eventually.of_forall fun F ↦ (eNorm_sum_le F _).trans (sum_le_tsum F))
      refine hle.trans_eq (tsum_congr fun i ↦ congrArg (‖·‖ₑ) ?_)
      dsimp [HS, mS, F_ξ]; congr 1; rw [← integral_indicator (hS_meas i)]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
        by_cases hξ : ξ ∈ S i <;> simp [Set.indicator, hξ])
    have hprod_eq : (volume.restrict (Ioo (0 : ℝ) 1)).prod μ =
        (volume.prod μ).restrict (Ioo (0 : ℝ) 1 ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hHS_cont : ∀ k, ContinuousOn (Function.uncurry (HS k)) (Ioo (0 : ℝ) 1 ×ˢ univ) := fun k ↦
      continuousOn_shellOp hs g (hS_meas k) (by positivity) (hS_bd k)
    have hHS_meas : ∀ k, AEMeasurable (Function.uncurry (HS k))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod μ) := fun k ↦ by
      rw [hprod_eq]
      exact ((hHS_cont k).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)).aemeasurable
    have hHS_r_meas : ∀ k x,
        AEMeasurable (fun r ↦ ‖HS k r x‖ₑ) (volume.restrict (Ioo (0 : ℝ) 1)) := fun k x ↦
      (((hHS_cont k).comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr ↦ ⟨hr, trivial⟩).aestronglyMeasurable measurableSet_Ioo).aemeasurable.eNorm
    have hHS_x_meas : ∀ k, ∀ r ∈ Ioo (0 : ℝ) 1,
        AEMeasurable (fun x ↦ ‖HS k r x‖ₑ ^ (2 : ℝ)) μ := fun k r hr ↦
      (continuousOn_univ.mp ((hHS_cont k).comp (continuousOn_const.prodMk continuousOn_id)
        fun _ _ ↦ ⟨hr, trivial⟩)).eNorm.aemeasurable.pow_const _
    have hShell_bound : ∀ k : ℕ,
        (∫⁻ x, (∫⁻ r in Ioo (0 : ℝ) 1, ‖HS k r x‖ₑ) ^ (2 : ℝ) ∂μ) ≤
          ENNReal.ofReal (C_base * K_shell * (q ^ 2) ^ k) * ENNReal.ofReal (‖g‖ ^ 2) := fun k ↦ by
      have hw_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (wS k r)) := by
        cases k <;> exact ENNReal.measurable_ofReal.comp (measurable_const.mul
          (Real.continuous_exp.measurable.comp (measurable_id.neg.mul measurable_const)))
      have hw_pos : ∀ r, 0 < wS k r := fun r ↦ by cases k <;> dsimp [wS] <;> positivity
      have hw_int : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (wS k r)) ≤ 1 := by
        cases k with
        | zero => exact lintegral_exp_weight_le_one 1 zero_lt_one
        | succ j => exact lintegral_exp_weight_le_one ((4 : ℝ) ^ j) (by positivity)
      have hpt : ∀ x, (∫⁻ r in Ioo (0 : ℝ) 1, ‖HS k r x‖ₑ) ^ (2 : ℝ) ≤
          ∫⁻ r in Ioo (0 : ℝ) 1, (ENNReal.ofReal (wS k r))⁻¹ * ‖HS k r x‖ₑ ^ (2 : ℝ) := fun x ↦
        (lintegral_sq_le_mul_lintegral_inv_mul_sq (ν := volume.restrict (Ioo (0 : ℝ) 1))
          hw_meas.aemeasurable (hHS_r_meas k x)
          (ae_of_all _ fun r ↦ ⟨(ENNReal.ofReal_pos.mpr (hw_pos r)).ne',
            ENNReal.ofReal_ne_top⟩)).trans (mul_le_of_le_one_left' hw_int)
      have hq_exp : (4 : ℝ) ^ (-((k : ℝ) * s)) * ((4 : ℝ) ^ (-(k : ℝ))) ^ ((α - (n : ℝ)) / 2) =
          (q ^ 2) ^ k := by
        dsimp [q]; rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_two, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; congr 1; ring
      calc (∫⁻ x, (∫⁻ r in Ioo (0 : ℝ) 1, ‖HS k r x‖ₑ) ^ (2 : ℝ) ∂μ)
          ≤ ∫⁻ x, (∫⁻ r in Ioo (0 : ℝ) 1,
              (ENNReal.ofReal (wS k r))⁻¹ * ‖HS k r x‖ₑ ^ (2 : ℝ)) ∂μ := lintegral_mono hpt
        _ = ∫⁻ r in Ioo (0 : ℝ) 1,
              (∫⁻ x, (ENNReal.ofReal (wS k r))⁻¹ * ‖HS k r x‖ₑ ^ (2 : ℝ) ∂μ) :=
            (lintegral_lintegral_swap ((hw_meas.inv.comp measurable_fst).aemeasurable.mul
              ((hHS_meas k).eNorm.pow_const (2 : ℝ)))).symm
        _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (wS k r) *
              (ENNReal.ofReal (C_base * K_shell * (q ^ 2) ^ k) * ENNReal.ofReal (‖g‖ ^ 2)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
            rw [lintegral_const_mul'' _ (hHS_x_meas k r hr)]
            have htt := gaussian_ttstar_estimate hα0
              (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (-(k : ℝ)))
              (by have := hw_pos r; positivity) hμ (hmS_meas k r) (hmS_bound k r hr) g
            have hcoeff : ((2 * Real.pi) ^ n)⁻¹ * Real.pi ^ ((n : ℝ) / 2) * (4 : ℝ) ^ (α / 2) *
                frostmanLogConst α * C_F.toReal *
                (K_shell * (wS k r) ^ 2 * (4 : ℝ) ^ (-((k : ℝ) * s))) *
                ((4 : ℝ) ^ (-(k : ℝ))) ^ ((α - (n : ℝ)) / 2) =
                (wS k r) * ((wS k r) * (C_base * K_shell * (q ^ 2) ^ k)) := by
              rw [← hq_exp]; dsimp [C_base]; ring
            rw [hcoeff, ENNReal.ofReal_mul (hw_pos r).le,
              ENNReal.ofReal_mul (hw_pos r).le] at htt
            calc (ENNReal.ofReal (wS k r))⁻¹ * ∫⁻ x, ‖HS k r x‖ₑ ^ (2 : ℝ) ∂μ
                ≤ (ENNReal.ofReal (wS k r))⁻¹ * (ENNReal.ofReal (wS k r) *
                    (ENNReal.ofReal (wS k r) * ENNReal.ofReal (C_base * K_shell * (q ^ 2) ^ k)) *
                    ENNReal.ofReal (‖g‖ ^ 2)) := mul_le_mul_right htt _
              _ = _ := by
                  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel
                    (ENNReal.ofReal_pos.mpr (hw_pos r)).ne' ENNReal.ofReal_ne_top, one_mul,
                    mul_assoc]
        _ = (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (wS k r)) *
              (ENNReal.ofReal (C_base * K_shell * (q ^ 2) ^ k) * ENNReal.ofReal (‖g‖ ^ 2)) :=
            lintegral_mul_const _ hw_meas
        _ ≤ _ := mul_le_of_le_one_left' hw_int
    have hgeom : (∑' k : ℕ, ENNReal.ofReal (q ^ k)) = ENNReal.ofReal (1 - q)⁻¹ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hq_pos.le k)
        (summable_geometric_of_lt_one hq_pos.le hq_lt1),
        tsum_geometric_of_lt_one hq_pos.le hq_lt1]
    have hmeas_x : ∀ k, AEMeasurable (fun x ↦ ∫⁻ r in Ioo (0 : ℝ) 1, ‖HS k r x‖ₑ) μ := fun k ↦
      ((hHS_meas k).eNorm.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).lintegral_prod_right'
    have htsum_cs : ∀ x, (∑' k : ℕ, ∫⁻ r in Ioo (0 : ℝ) 1, ‖HS k r x‖ₑ) ^ (2 : ℝ) ≤
        ∑' k : ℕ, ENNReal.ofReal (1 - q)⁻¹ * (ENNReal.ofReal ((q ^ k)⁻¹) *
          (∫⁻ r in Ioo (0 : ℝ) 1, ‖HS k r x‖ₑ) ^ (2 : ℝ)) := fun x ↦ by
      rw [ENNReal.tsum_mul_left, ← hgeom]
      have hcs := lintegral_sq_le_mul_lintegral_inv_mul_sq (ν := Measure.count)
        (w := fun k : ℕ ↦ ENNReal.ofReal (q ^ k))
        (f := fun k : ℕ ↦ ∫⁻ r in Ioo (0 : ℝ) 1, ‖HS k r x‖ₑ)
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
        (ae_of_all _ fun k ↦ ⟨(ENNReal.ofReal_pos.mpr (pow_pos hq_pos k)).ne',
          ENNReal.ofReal_ne_top⟩)
      simpa only [lintegral_count, ENNReal.ofReal_inv_of_pos (pow_pos hq_pos _)] using hcs
    have hm_k : ∀ k : ℕ, AEMeasurable (fun x ↦ ENNReal.ofReal (1 - q)⁻¹ *
        (ENNReal.ofReal ((q ^ k)⁻¹) * (∫⁻ r in Ioo (0 : ℝ) 1, ‖HS k r x‖ₑ) ^ (2 : ℝ))) μ :=
      fun k ↦ (((hmeas_x k).pow_const _).const_mul _).const_mul _
    calc (∫⁻ x, (∫⁻ r in Ioo (0 : ℝ) 1, ‖heatDerivOp g r x‖ₑ) ^ (2 : ℝ) ∂μ)
        ≤ ∫⁻ x, (∑' k : ℕ, ∫⁻ r in Ioo (0 : ℝ) 1, ‖HS k r x‖ₑ) ^ (2 : ℝ) ∂μ :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
            ((setLIntegral_mono' measurableSet_Ioo fun r hr ↦ hpart_le r hr x).trans_eq
              (lintegral_tsum fun k ↦ hHS_r_meas k x)) (by norm_num)
      _ ≤ ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (1 - q)⁻¹ * (ENNReal.ofReal ((q ^ k)⁻¹) *
            (∫⁻ r in Ioo (0 : ℝ) 1, ‖HS k r x‖ₑ) ^ (2 : ℝ)) ∂μ := lintegral_mono htsum_cs
      _ = ENNReal.ofReal (1 - q)⁻¹ * ∑' k : ℕ, ENNReal.ofReal ((q ^ k)⁻¹) *
            ∫⁻ x, (∫⁻ r in Ioo (0 : ℝ) 1, ‖HS k r x‖ₑ) ^ (2 : ℝ) ∂μ := by
          rw [lintegral_tsum hm_k, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [lintegral_const_mul'' _ (((hmeas_x k).pow_const _).const_mul _),
            lintegral_const_mul'' _ ((hmeas_x k).pow_const _)]
      _ ≤ ENNReal.ofReal (1 - q)⁻¹ * ∑' k : ℕ, ENNReal.ofReal (q ^ k) *
            (ENNReal.ofReal (C_base * K_shell) * ENNReal.ofReal (‖g‖ ^ 2)) := by
          refine mul_le_mul_right (tsum_le_tsum fun k ↦ ?_) _
          refine (mul_le_mul_right (hShell_bound k) _).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show (q ^ k)⁻¹ * (C_base * K_shell * (q ^ 2) ^ k) = q ^ k * (C_base * K_shell) by
              rw [show (q ^ 2) ^ k = q ^ k * q ^ k by rw [← pow_mul, two_mul, pow_add]]
              field_simp [(pow_pos hq_pos k).ne'],
            ENNReal.ofReal_mul (pow_nonneg hq_pos.le k), mul_assoc]
      _ = ENNReal.ofReal (C_base * K_shell * (1 - q)⁻¹ ^ 2) * ENNReal.ofReal (‖g‖ ^ 2) := by
          rw [ENNReal.tsum_mul_right, hgeom, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ ≤ ENNReal.ofReal C_H * ENNReal.ofReal (‖g‖ ^ 2) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp [C_H]; linarith)) _

/-- **Global $N$-maximal estimate on finite $\alpha$-Frostman measures.**
Whenever $s > 0$, $0 \le \alpha$, $n - 2s < \alpha$, $\psi : \mathbb{R} \to \mathbb{R}$ is
measurable, $t \in \mathbb{R}$, and $\mu$ is a finite $\alpha$-Frostman measure on
$\mathbb{R}^n$ at scale $\infty$, there is a positive constant $C$ (independent of $f$) such that
$\int (\sup_N \|\mathcal{S}^{N + 1}_{\psi, t} f(x)\|)^2\, d\mu(x) \le C \|f\|_{H^s}^2$ for all
$f \in H^s_{\mathrm{freq}}(\mathbb{R}^n)$. -/
theorem nMaximalEstimate_of_isFrostmanMeasure {n : ℕ} {s α : ℝ} (hs : 0 < s)
    (hα0 : 0 ≤ α) (hα : (n : ℝ) - 2 * s < α) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (t : ℝ) {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {C_F : ℝ≥0∞} (hμ : MeasureTheory.IsFrostmanMeasure μ α C_F ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : DispersiveSobolevSpace n s,
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        (⨆ N : ℕ, ‖smoothRadialDispersiveOp ψ (N + 1) t f x‖ₑ) ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖f‖ ^ 2) := by
  obtain ⟨C_H, hCH_pos, hH_all⟩ := heatDeriv_lintegral_sq_le hs hα0 hα hμ
  set C_1 : ℝ := ((2 * Real.pi) ^ n)⁻¹ * Real.pi ^ ((n : ℝ) / 2) * (4 : ℝ) ^ (α / 2) *
    frostmanLogConst α * C_F.toReal * 1 * (2 : ℝ) ^ ((α - (n : ℝ)) / 2)
  have hC1_nn : 0 ≤ C_1 := by
    have := frostmanLogConst_pos α; have := ENNReal.toReal_nonneg (a := C_F); positivity
  refine ⟨2 * C_1 + 2 * C_H, by positivity, fun f ↦ ?_⟩
  obtain ⟨g, hg_norm, hg_ae⟩ := exists_phaseTwist hψ t f
  obtain ⟨hH_meas, hH_bound⟩ := hH_all g
  let S1 : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ ((2 * Real.pi) ^ n : ℝ)⁻¹ •
    ∫ ξ, (dispersiveGaussianCutoff 1 ξ : ℂ) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ
  have hS_eq : ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      smoothRadialDispersiveOp ψ (N + 1) t f x =
        S1 x + ∫ r in ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹)..(1 : ℝ), heatDerivOp g r x := fun N x ↦ by
    rw [smoothRadialDispersiveOp_apply,
      show (∫ ξ, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ) =
        ∫ ξ, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
          Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ by
        refine integral_congr_ae ?_; filter_upwards [hg_ae] with ξ hξ
        rw [hξ, Complex.ofReal_add, mul_add, Complex.exp_add]; ring]
    exact smoothOp_zero_phase_eq_add_intervalIntegral hs g N x
  have hsup_le : ∀ x, (⨆ N : ℕ, ‖smoothRadialDispersiveOp ψ (N + 1) t f x‖ₑ) ≤
      ‖S1 x‖ₑ + ∫⁻ r in Ioo (0 : ℝ) 1, ‖heatDerivOp g r x‖ₑ := fun x ↦
    iSup_le fun N ↦ by
      rw [hS_eq N x]
      refine (eNorm_add_le _ _).trans (add_le_add_right ?_ _)
      have hc_le : ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ (by
        have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
        nlinarith)
      rw [intervalIntegral.integral_of_le hc_le]
      exact (eNorm_integral_le_lintegral_eNorm _).trans
        ((setLIntegral_congr Ioo_ae_eq_Ioc.symm).le.trans
          (lintegral_mono_set (Ioo_subset_Ioo (by positivity) le_rfl)))
  have hcut1_meas : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
      dispersiveGaussianCutoff 1 ξ := by
    simp_rw [dispersiveGaussianCutoff_apply]
    exact Real.continuous_exp.measurable.comp (((continuous_norm.pow 2).div_const _).neg.measurable)
  have hcut1_bd : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (dispersiveGaussianCutoff 1 ξ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤
        1 * Real.exp (-2 * ‖ξ‖ ^ 2) := fun ξ ↦ by
    rw [dispersiveGaussianCutoff_apply, Nat.cast_one, one_pow, div_one, one_mul,
      ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -‖ξ‖ ^ 2 = -2 * ‖ξ‖ ^ 2 by push_cast; ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (neg_nonpos.mpr hs.le))
  have hS1_bound : (∫⁻ x, ‖S1 x‖ₑ ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal C_1 * ENNReal.ofReal (‖g‖ ^ 2) :=
    gaussian_ttstar_estimate hα0 (by norm_num : (0 : ℝ) < 2) zero_le_one hμ hcut1_meas hcut1_bd g
  have hS1_meas : AEMeasurable (fun x ↦ ‖S1 x‖ₑ ^ (2 : ℝ)) μ :=
    (continuous_and_bound_fourierMult hcut1_meas g
      (gaussian_mult_integrable (by norm_num : (0 : ℝ) < 2) hcut1_meas hcut1_bd g)).1
      |>.eNorm.aemeasurable.pow_const _
  calc (∫⁻ x, (⨆ N : ℕ, ‖smoothRadialDispersiveOp ψ (N + 1) t f x‖ₑ) ^ (2 : ℝ) ∂μ)
      ≤ 2 * (∫⁻ x, ‖S1 x‖ₑ ^ (2 : ℝ) ∂μ) +
          2 * (∫⁻ x, (∫⁻ r in Ioo (0 : ℝ) 1, ‖heatDerivOp g r x‖ₑ) ^ (2 : ℝ) ∂μ) :=
        (lintegral_mono fun x ↦
          (ENNReal.rpow_le_rpow (hsup_le x) (by norm_num)).trans (ennreal_add_sq_le _ _)).trans_eq
          (by rw [lintegral_add_left' (hS1_meas.const_mul 2),
                lintegral_const_mul'' _ hS1_meas, lintegral_const_mul'' _ hH_meas])
    _ ≤ 2 * (ENNReal.ofReal C_1 * ENNReal.ofReal (‖g‖ ^ 2)) +
          2 * (ENNReal.ofReal C_H * ENNReal.ofReal (‖g‖ ^ 2)) :=
        add_le_add (mul_le_mul_right hS1_bound 2) (mul_le_mul_right hH_bound 2)
    _ = ENNReal.ofReal (2 * C_1 + 2 * C_H) * ENNReal.ofReal (‖f‖ ^ 2) := by
        rw [hg_norm, ← mul_assoc, ← mul_assoc, ← add_mul]; congr 1
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]

private lemma ae_mem_radialDispersiveTimeDomain_of_frostman {n : ℕ} {s α : ℝ} (hs : 0 < s)
    (hα0 : 0 ≤ α) (hα : (n : ℝ) - 2 * s < α) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (t : ℝ) {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {C_F : ℝ≥0∞} (hμ : MeasureTheory.IsFrostmanMeasure μ α C_F ⊤)
    (f : DispersiveSobolevSpace n s) :
    ∀ᵐ x ∂μ, t ∈ radialDispersiveTimeDomain ψ f x := by
  obtain ⟨_, _, hH_all⟩ := heatDeriv_lintegral_sq_le hs hα0 hα hμ
  obtain ⟨g, _, hg_ae⟩ := exists_phaseTwist hψ t f
  obtain ⟨hH_meas, hH_bound⟩ := hH_all g
  have hae_fin : ∀ᵐ x ∂μ, (∫⁻ r in Ioo (0 : ℝ) 1, ‖heatDerivOp g r x‖ₑ) < ⊤ := by
    have hlt := hH_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    filter_upwards [ae_lt_top' hH_meas hlt.ne] with x hx
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hx; exact lt_irrefl ⊤ hx
  filter_upwards [hae_fin] with x hx
  rw [mem_radialDispersiveTimeDomain_iff]
  let S1x : ℂ := ((2 * Real.pi) ^ n : ℝ)⁻¹ •
    ∫ ξ, (dispersiveGaussianCutoff 1 ξ : ℂ) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ
  have hcont_r : ContinuousOn (fun r : ℝ ↦ heatDerivOp g r x) (Ioo (0 : ℝ) 1) :=
    (continuousOn_heatDerivOp hs g).comp (continuousOn_id.prodMk continuousOn_const)
      fun r hr ↦ ⟨hr, trivial⟩
  have hint_r : IntegrableOn (fun r : ℝ ↦ heatDerivOp g r x) (Ioo (0 : ℝ) 1) volume :=
    ⟨hcont_r.aestronglyMeasurable measurableSet_Ioo, hx⟩
  refine ⟨S1x + ∫ r in Ioo (0 : ℝ) 1, heatDerivOp g r x, ?_⟩
  rw [hasRadialDispersiveCanonicalSol_iff]
  have hS_eq : ∀ N : ℕ, smoothRadialDispersiveOp ψ (N + 1) t f x =
      S1x + ∫ r in Ioo (0 : ℝ) 1,
        (Ioo ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) 1).indicator (fun r ↦ heatDerivOp g r x) r := fun N ↦ by
    rw [smoothRadialDispersiveOp_apply,
      show (∫ ξ, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ) =
        ∫ ξ, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
          Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ by
        refine integral_congr_ae ?_; filter_upwards [hg_ae] with ξ hξ
        rw [hξ, Complex.ofReal_add, mul_add, Complex.exp_add]; ring,
      smoothOp_zero_phase_eq_add_intervalIntegral hs g N x]
    have hc_le : ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      nlinarith)
    congr 1
    rw [intervalIntegral.integral_of_le hc_le, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo (by positivity) le_rfl)]
  simp_rw [hS_eq]
  refine tendsto_const_nhds.add <| tendsto_integral_of_dominated_convergence
    (fun r ↦ ‖heatDerivOp g r x‖)
    (fun N ↦ (hcont_r.aestronglyMeasurable measurableSet_Ioo).indicator measurableSet_Ioo)
    hint_r.norm (fun N ↦ ae_of_all _ fun r ↦ by
      by_cases hr : r ∈ Ioo ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) 1
      · rw [Set.indicator_of_mem hr]
      · rw [Set.indicator_of_notMem hr, norm_zero]; exact norm_nonneg _) ?_
  have hlim_c : Tendsto (fun N : ℕ ↦ ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) + 1)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
    simpa [one_div, inv_pow, zero_pow two_ne_zero] using h1
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr1 : 0 < r := hr.1; have hr2 : r < 1 := hr.2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlim_c.eventually (gt_mem_nhds hr1)] with N hN
  have hmem : r ∈ Ioo ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) 1 := ⟨hN, hr2⟩
  exact (Set.indicator_of_mem hmem (fun r ↦ heatDerivOp g r x)).symm

/-! ### Section 4: Windowed Baire–Rademacher Contradiction Engine -/

private lemma ennreal_limsup_const_mul (a : ℝ≥0∞) (ha : a ≠ ⊤) (u : ℕ → ℝ≥0∞) :
    limsup (fun N : ℕ ↦ a * u N) atTop = a * limsup u atTop := by
  rcases eq_or_ne a 0 with rfl | ha0; · simp
  let e : ℝ≥0∞ ≃o ℝ≥0∞ :=
    { toFun := fun x ↦ a * x, invFun := fun x ↦ a⁻¹ * x
      left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ha, one_mul]
      right_inv := fun x ↦ by dsimp only; rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 ha, one_mul]
      map_rel_iff' := fun {x y} ↦ ⟨fun h ↦ by
          change a * x ≤ a * y at h
          have h1 := mul_le_mul_right h a⁻¹
          rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel ha0 ha, one_mul, one_mul] at h1,
        fun h ↦ mul_le_mul_right h a⟩ }
  exact (e.limsup_apply (f := atTop) (u := u)).symm

private lemma lintegral_finset_sum_meas {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset ι) {f : ι → X → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂ν) = ∑ i ∈ s, ∫⁻ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma isClosed_sublevel_iSup {H X : Type*} [NormedAddCommGroup H] [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {T : ℕ → H → X → ℝ≥0∞}
    (hadd : ∀ k f g x, T k (f + g) x ≤ T k f x + T k g x)
    (hcont : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f : H, ‖f‖ ≤ δ → ν {x | ENNReal.ofReal ε < T k f x} ≤ ENNReal.ofReal ε)
    (n : ℕ) (η : ℝ≥0∞) : IsClosed {f : H | ν {x | (n : ℝ≥0∞) < ⨆ k, T k f x} ≤ η} := by
  have hmeas_sup : ∀ (f : H) (c : ℝ≥0∞),
      ν {x | c < ⨆ k : ℕ, T k f x} = ⨆ M : ℕ, ν {x | c < ⨆ k < M, T k f x} := fun f c ↦ by
    have hmono : Monotone fun M : ℕ ↦ {x | c < ⨆ k < M, T k f x} := fun M₁ M₂ hM x hx ↦ by
      simp only [mem_ofPred_eq, lt_iSup_iff] at hx ⊢
      rcases hx with ⟨k, hk, hlt⟩; exact ⟨k, lt_of_lt_of_le hk hM, hlt⟩
    rw [show {x | c < ⨆ k : ℕ, T k f x} = ⋃ M : ℕ, {x | c < ⨆ k < M, T k f x} by
      ext x; simp only [mem_ofPred_eq, mem_iUnion, lt_iSup_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩,
      hmono.measure_iUnion]
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro f hf
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hf
  rw [hmeas_sup, lt_iSup_iff] at hf; rcases hf with ⟨M, hM⟩
  have hmono_seq : Monotone fun m : ℕ ↦
      {x | (n : ℝ≥0∞) + ((m : ℝ≥0∞) + 1)⁻¹ < ⨆ k < M, T k f x} := fun m₁ m₂ hm x hx ↦
    lt_of_le_of_lt (by gcongr) (show (n : ℝ≥0∞) + ((m₁ : ℝ≥0∞) + 1)⁻¹ < _ from hx)
  have hunion_seq : {x | (n : ℝ≥0∞) < ⨆ k < M, T k f x} =
      ⋃ m : ℕ, {x | (n : ℝ≥0∞) + ((m : ℝ≥0∞) + 1)⁻¹ < ⨆ k < M, T k f x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hm⟩ ↦ lt_of_le_of_lt le_self_add hm⟩
    rcases ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hx).ne' with ⟨m, hm⟩
    refine ⟨m, lt_tsub_iff_left.mp (lt_of_le_of_lt ?_ hm)⟩
    by_cases hm0 : m = 0; · subst hm0; simp
    · gcongr; exact le_self_add
  rw [hunion_seq, hmono_seq.measure_iUnion, lt_iSup_iff] at hM; rcases hM with ⟨m, hm⟩
  set γ : ℝ := ((m : ℝ) + 1)⁻¹
  have hγ_eq : ENNReal.ofReal γ = ((m : ℝ≥0∞) + 1)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg m)
      zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  set gap : ℝ≥0∞ := ν {x | (n : ℝ≥0∞) + ENNReal.ofReal γ < ⨆ k < M, T k f x} - η
  have hgap_lt_top : gap < ∞ := lt_of_le_of_lt tsub_le_self (measure_lt_top ν _)
  have hg_pos : 0 < gap.toReal :=
    ENNReal.toReal_pos (tsub_pos_of_lt (hγ_eq.symm ▸ hm)).ne' hgap_lt_top.ne
  set ε : ℝ := min γ (gap.toReal / (2 * (M + 1 : ℝ)))
  have hMε_lt : (M : ℝ≥0∞) * ENNReal.ofReal ε < gap := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
      ← ENNReal.ofReal_toReal hgap_lt_top.ne, ENNReal.ofReal_lt_ofReal_iff hg_pos]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg M)).trans_lt <| by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  choose δ hδ_pos hδ_bound using fun k : Fin M ↦
    hcont k ε (lt_min (inv_pos.mpr (by positivity)) (div_pos hg_pos (by positivity)))
  set r : ℝ := if hM0 : M = 0 then 1 else Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hM0))) δ
  have hr_pos : 0 < r := by
    by_cases hM0 : M = 0
    · simp [r, hM0]
    · simp only [r, hM0, ↓reduceDIte, Finset.lt_inf'_iff]; exact fun k _ ↦ hδ_pos k
  refine ⟨r, hr_pos, fun g hg ↦ ?_⟩
  simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  have hfg : ∀ k : Fin M, ‖f - g‖ ≤ δ k := fun k ↦ by
    have hM0 : M ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos k)
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hg
    refine hg.le.trans ?_
    simp only [r, hM0, ↓reduceDIte]; exact Finset.inf'_le δ (Finset.mem_univ k)
  have hsub : {x | (n : ℝ≥0∞) + ENNReal.ofReal γ < ⨆ k < M, T k f x} ⊆
      {x | (n : ℝ≥0∞) < ⨆ k, T k g x} ∪ ⋃ k : Fin M, {x | ENNReal.ofReal ε < T k (f - g) x} := by
    intro x hx; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_lt, not_exists] at hnot
    simp only [mem_ofPred_eq, lt_iSup_iff] at hx; rcases hx with ⟨k, hkM, hkx⟩
    exact not_lt_of_ge (((by simpa [add_sub_cancel] using hadd k g (f - g) x : T k f x ≤ _).trans <|
      add_le_add ((le_iSup (fun j ↦ T j g x) k).trans hnot.1)
        ((hnot.2 ⟨k, hkM⟩).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))) hkx
  have hmeas_le : ν {x | (n : ℝ≥0∞) + ENNReal.ofReal γ < ⨆ k < M, T k f x} ≤
      ν {x | (n : ℝ≥0∞) < ⨆ k, T k g x} + (M : ℝ≥0∞) * ENNReal.ofReal ε :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans <| add_le_add_right
      ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
        hδ_bound k (f - g) (hfg k)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))) _)
  by_contra hle; push Not at hle
  exact lt_irrefl _ <| (hmeas_le.trans (add_le_add_left hle _)).trans_lt <|
    (ENNReal.add_lt_add_left (lt_of_lt_of_le (hγ_eq.symm ▸ hm) (measure_lt_top ν _).le).ne
      hMε_lt).trans_eq (add_tsub_cancel_of_le (hγ_eq.symm ▸ hm).le)

private def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

private lemma rademacher_orthogonality {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (f : Fin N → H) :
    (∑ ε : Fin N → Bool, ‖∑ j : Fin N, rademacherSign (ε j) • f j‖ ^ 2) =
      (2 : ℝ) ^ N * ∑ j : Fin N, ‖f j‖ ^ 2 := by
  have hexp : ∀ ε : Fin N → Bool, ‖∑ j : Fin N, rademacherSign (ε j) • f j‖ ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, (rademacherSign (ε i) * rademacherSign (ε j)) * ⟪f i, f j⟫_ℝ :=
    fun ε ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [inner_smul_left, inner_smul_right]; simp [mul_assoc]
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hinner : ∀ i : Fin N, (∑ ε : Fin N → Bool, ∑ j : Fin N,
      (rademacherSign (ε i) * rademacherSign (ε j)) * ⟪f i, f j⟫_ℝ) = (2 : ℝ) ^ N * ‖f i‖ ^ 2 :=
    fun i ↦ by
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · rw [← Finset.sum_mul, real_inner_self_eq_norm_sq]
        simp_rw [show ∀ ε : Fin N → Bool, rademacherSign (ε i) * rademacherSign (ε i) = 1 from
          fun ε ↦ by cases ε i <;> simp [rademacherSign]]
        simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
      · intro j _ hji; rw [← Finset.sum_mul]
        have h0 : (∑ ε : Fin N → Bool, rademacherSign (ε i) * rademacherSign (ε j)) = 0 := by
          let flip : (Fin N → Bool) → (Fin N → Bool) := fun ε ↦ Function.update ε i (!ε i)
          have hbij : Function.Bijective flip := Function.Involutive.bijective fun ε ↦ by
            funext k; by_cases hk : k = i <;> simp [flip, hk]
          have hneg : (∑ ε : Fin N → Bool, rademacherSign (ε i) * rademacherSign (ε j)) =
              -(∑ ε : Fin N → Bool, rademacherSign (ε i) * rademacherSign (ε j)) := by
            rw [← Finset.sum_neg_distrib]
            refine Fintype.sum_bijective flip hbij _ _ fun ε ↦ ?_
            simp only [flip, Function.update_self, Function.update_of_ne hji]
            cases ε i <;> cases ε j <;> simp [rademacherSign]
          linarith
        rw [h0, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, ← Finset.mul_sum]

private lemma rademacher_symm_lower {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : H → X → ℝ≥0∞} (hadd : ∀ f g x, T (f + g) x ≤ T f x + T g x)
    (hsmul : ∀ (c : ℝ) (f : H) x, T (c • f) x = ENNReal.ofReal |c| * T f x)
    {N : ℕ} (f : Fin N → H) (x : X) (hx : ∃ j : Fin N, 1 < T (f j) x) :
    (2 : ℝ≥0∞) ^ N ≤
      2 * ∑ ε : Fin N → Bool,
        if 1 < T (∑ j : Fin N, rademacherSign (ε j) • f j) x then (1 : ℝ≥0∞) else 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hx
  let F : (Fin N → Bool) → H := fun ε ↦ ∑ j : Fin N, rademacherSign (ε j) • f j
  let flip : (Fin N → Bool) → (Fin N → Bool) := fun ε ↦ Function.update ε j₀ (!ε j₀)
  have hbij : Function.Bijective flip := Function.Involutive.bijective fun ε ↦ by
    funext k; by_cases hk : k = j₀ <;> simp [flip, hk]
  have hpair : ∀ ε : Fin N → Bool, (1 : ℝ≥0∞) ≤
      (if 1 < T (F ε) x then (1 : ℝ≥0∞) else 0) +
        (if 1 < T (F (flip ε)) x then (1 : ℝ≥0∞) else 0) := fun ε ↦ by
    have hdiff : F ε + (-1 : ℝ) • F (flip ε) = (2 * rademacherSign (ε j₀)) • f j₀ := by
      dsimp [F]; rw [neg_one_smul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single j₀]
      · simp only [flip, Function.update_self]
        cases ε j₀ <;> simp [rademacherSign, two_smul, neg_smul, sub_eq_add_neg]
      · intro j _ hj; simp [flip, Function.update_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have h2lt : (2 : ℝ≥0∞) < T (F ε) x + T (F (flip ε)) x := by
      have hTneg : T ((-1 : ℝ) • F (flip ε)) x = T (F (flip ε)) x := by
        simpa [abs_neg, abs_one] using hsmul (-1 : ℝ) (F (flip ε)) x
      have h2le : 2 * T (f j₀) x ≤ T (F ε) x + T (F (flip ε)) x := by
        have hleft := hsmul (2 * rademacherSign (ε j₀)) (f j₀) x
        rw [show |2 * rademacherSign (ε j₀)| = 2 by cases ε j₀ <;> simp [rademacherSign],
          ENNReal.ofReal_ofNat, ← hdiff] at hleft
        exact hleft.symm.trans_le ((hadd (F ε) ((-1 : ℝ) • F (flip ε)) x).trans_eq (by rw [hTneg]))
      have hlt2 : (2 : ℝ≥0∞) < 2 * T (f j₀) x := by
        simpa using ENNReal.mul_lt_mul_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hj₀
      exact hlt2.trans_le h2le
    by_cases h1 : 1 < T (F ε) x; · simp [h1]
    · have h2 : 1 < T (F (flip ε)) x := by
        by_contra h2; push Not at h1 h2
        exact not_lt_of_ge ((add_le_add h1 h2).trans_eq (by norm_num)) h2lt
      simp [h2]
  have hsum_flip : (∑ ε : Fin N → Bool, if 1 < T (F (flip ε)) x then (1 : ℝ≥0∞) else 0) =
      ∑ ε : Fin N → Bool, if 1 < T (F ε) x then (1 : ℝ≥0∞) else 0 :=
    Fintype.sum_bijective flip hbij _ _ fun _ ↦ rfl
  calc (2 : ℝ≥0∞) ^ N = ∑ _ : Fin N → Bool, (1 : ℝ≥0∞) := by
        simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
    _ ≤ ∑ ε : Fin N → Bool, ((if 1 < T (F ε) x then (1 : ℝ≥0∞) else 0) +
          (if 1 < T (F (flip ε)) x then (1 : ℝ≥0∞) else 0)) :=
        Finset.sum_le_sum fun ε _ ↦ hpair ε
    _ = 2 * ∑ ε : Fin N → Bool, if 1 < T (F ε) x then (1 : ℝ≥0∞) else 0 := by
        rw [Finset.sum_add_distrib, hsum_flip, two_mul]

private lemma baire_rademacher_contradiction {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {B : Set X} (hB_meas : MeasurableSet B) (hν_B : ν B =
      1)
    {T : ℕ → ℕ → H → X → ℝ≥0∞}
    (hT_add : ∀ m k f g x, T m k (f + g) x ≤ T m k f x + T m k g x)
    (hT_smul : ∀ m k (c : ℝ) f x, T m k (c • f) x = ENNReal.ofReal |c| * T m k f x)
    (hT_meas : ∀ m k f, Measurable (T m k f))
    (hT_cont : ∀ m k, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f : H, ‖f‖ ≤ δ → ν {x | ENNReal.ofReal ε < T m k f x} ≤ ENNReal.ofReal ε)
    (hS_anti : ∀ f, Antitone fun m : ℕ ↦ fun x ↦ ⨆ k : ℕ, T m k f x)
    (hae_fin : ∀ f : H, ∀ᵐ x ∂ν, ∃ m : ℕ, (⨆ k : ℕ, T m k f x) < ⊤) :
    ∃ (m₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ {N : ℕ} (f : Fin N → H), C ^ 2 * (∑ j : Fin N, ‖f j‖ ^ 2) < 1 →
        ¬ (∀ x ∈ B, ∃ j : Fin N, 1 < ⨆ k : ℕ, T m₀ k (f j) x) := by
  classical
  let S : ℕ → H → X → ℝ≥0∞ := fun m f x ↦ ⨆ k : ℕ, T m k f x
  have hS_add : ∀ m f g x, S m (f + g) x ≤ S m f x + S m g x := fun m f g x ↦
    iSup_le fun k ↦ (hT_add m k f g x).trans
      (add_le_add (le_iSup (fun j ↦ T m j f x) k) (le_iSup (fun j ↦ T m j g x) k))
  have hS_smul : ∀ m (c : ℝ) f x, S m (c • f) x = ENNReal.ofReal |c| * S m f x := fun m c f x ↦ by
    dsimp [S]; simp_rw [hT_smul]; rw [ENNReal.mul_iSup]
  have hS_meas : ∀ m f, Measurable (S m f) := fun m f ↦ Measurable.iSup (hT_meas m · f)
  let F_diag : ℕ → Set H := fun k ↦ {f | ν {x | (k : ℝ≥0∞) < S k f x} ≤ ENNReal.ofReal (1 / 32)}
  have hF_closed : ∀ k, IsClosed (F_diag k) := fun k ↦
    isClosed_sublevel_iSup (hT_add k) (hT_cont k) k (ENNReal.ofReal (1 / 32))
  have hF_cover : ⋃ k : ℕ, F_diag k = univ := by
    ext f; simp only [mem_iUnion, mem_univ, iff_true, F_diag, mem_ofPred_eq]
    have hanti : Antitone fun k : ℕ ↦ {x | (k : ℝ≥0∞) < S k f x} := fun _ _ hk x hx ↦
      lt_of_le_of_lt (Nat.cast_le.mpr hk) (lt_of_lt_of_le hx (hS_anti f hk x))
    have hinter_null : ν (⋂ k : ℕ, {x | (k : ℝ≥0∞) < S k f x}) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (hae_fin f))
      simp only [mem_iInter, mem_ofPred_eq] at hx
      simp only [mem_ofPred_eq, not_exists, not_lt, top_le_iff]
      intro m; by_contra hne
      obtain ⟨N, hN⟩ := exists_nat_gt (S m f x).toReal
      have hlt1 : (N : ℝ≥0∞) < S m f x :=
        lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right m N))
          (lt_of_lt_of_le (hx (max m N)) (hS_anti f (le_max_left m N) x))
      have hge1 : S m f x < (N : ℝ≥0∞) := by
        have hne' : S m f x ≠ ⊤ := hne
        rw [← ENNReal.ofReal_toReal hne', ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hN)).mpr hN
      exact lt_asymm hlt1 hge1
    have htend : Tendsto (fun k : ℕ ↦ ν {x | (k : ℝ≥0∞) < S k f x}) atTop
        (𝓝 (ν (⋂ k : ℕ, {x | (k : ℝ≥0∞) < S k f x}))) :=
      tendsto_measure_iInter_atTop
        (fun k ↦ (hS_meas k f).nullMeasurable measurableSet_Ioi) hanti ⟨0, measure_ne_top ν _⟩
    rw [hinter_null] at htend
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 32)))).exists
    exact ⟨k, hk.le⟩
  obtain ⟨m₀, f₀, hf₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior f₀ hf₀
  have hball_F : Metric.ball f₀ r ⊆ F_diag m₀ := hball.trans interior_subset
  set Cε : ℝ := (2 * (m₀ : ℝ) + 1) / (r / 2)
  have _hCε_pos : 0 < Cε := div_pos (by positivity) (by positivity)
  have hcont_m₀ : ∀ f : H, ν {x | ENNReal.ofReal (Cε * ‖f‖) < S m₀ f x} ≤
      ENNReal.ofReal (1 / 16) := fun f ↦ by
    by_cases hf0 : f = 0
    · subst hf0; simp [show ∀ x, S m₀ 0 x = 0 from fun x ↦ by simpa using hS_smul m₀ 0 0 x]
    · have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      set sc : ℝ := (r / 2) / ‖f‖; have hsc_pos : 0 < sc := div_pos (half_pos hr_pos) hnorm_pos
      set g : H := sc • f
      have hfg_mem : f₀ + g ∈ F_diag m₀ := hball_F <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hsc_pos.le, div_mul_cancel₀ _ hnorm_pos.ne']; linarith
      have hsub : {x | ENNReal.ofReal (Cε * ‖f‖) < S m₀ f x} ⊆
          {x | (m₀ : ℝ≥0∞) < S m₀ (f₀ + g) x} ∪ {x | (m₀ : ℝ≥0∞) < S m₀ f₀ x} := by
        intro x hx
        have hgx : (2 * (m₀ : ℝ≥0∞)) < S m₀ g x := by
          simp only [mem_ofPred_eq] at hx
          rw [show S m₀ g x = ENNReal.ofReal sc * S m₀ f x by
            simpa [g, abs_of_pos hsc_pos] using hS_smul m₀ sc f x]
          have hC_mul : sc * (Cε * ‖f‖) = 2 * (m₀ : ℝ) + 1 := by
            dsimp [sc, Cε]; field_simp [hnorm_pos.ne', (half_pos hr_pos).ne']
          calc (2 * (m₀ : ℝ≥0∞)) = ENNReal.ofReal (2 * (m₀ : ℝ)) := by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal (2 * (m₀ : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
            _ = ENNReal.ofReal sc * ENNReal.ofReal (Cε * ‖f‖) := by
                rw [← hC_mul, ENNReal.ofReal_mul hsc_pos.le]
            _ < ENNReal.ofReal sc * S m₀ f x :=
                ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hsc_pos).ne'
                  ENNReal.ofReal_ne_top hx
        by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
        have hneg : S m₀ (-f₀) x = S m₀ f₀ x := by simpa using hS_smul m₀ (-1 : ℝ) f₀ x
        exact not_lt_of_ge ((by simpa [hneg] using hS_add m₀ (f₀ + g) (-f₀) x :
          S m₀ g x ≤ _).trans ((add_le_add hnot.1 hnot.2).trans_eq (two_mul _).symm)) hgx
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans
        ((add_le_add hfg_mem (hball_F (Metric.mem_ball_self hr_pos))).trans_eq ?_))
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  refine ⟨m₀, 4 * Cε, by positivity, fun {N} f hsmall hB_hit ↦ ?_⟩
  let F : (Fin N → Bool) → H := fun ε ↦ ∑ j : Fin N, rademacherSign (ε j) • f j
  have hlower : (2 : ℝ≥0∞) ^ N ≤ 2 * ∑ ε : Fin N → Bool, ν {x | 1 < S m₀ (F ε) x} := by
    have hm : ∀ ε, Measurable fun x ↦ if 1 < S m₀ (F ε) x then (1 : ℝ≥0∞) else 0 := fun ε ↦
      measurable_const.ite ((hS_meas m₀ (F ε)) measurableSet_Ioi) measurable_const
    have hsum_lint : (∫⁻ x, (∑ ε : Fin N → Bool,
          if 1 < S m₀ (F ε) x then (1 : ℝ≥0∞) else 0) ∂ν) =
        ∑ ε : Fin N → Bool, ν {x | 1 < S m₀ (F ε) x} := by
      rw [lintegral_finset_sum_meas _ fun ε _ ↦ hm ε]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      have hms : MeasurableSet {x | 1 < S m₀ (F ε) x} := (hS_meas m₀ (F ε)) measurableSet_Ioi
      rw [show (fun x ↦ if 1 < S m₀ (F ε) x then (1 : ℝ≥0∞) else 0) =
          {x | 1 < S m₀ (F ε) x}.indicator (fun _ ↦ 1) by
        funext x; by_cases hx : 1 < S m₀ (F ε) x <;> simp [Set.indicator, hx],
        lintegral_indicator hms, setLIntegral_const, one_mul]
    calc (2 : ℝ≥0∞) ^ N = ∫⁻ _ in B, (2 : ℝ≥0∞) ^ N ∂ν := by rw [setLIntegral_const, hν_B, mul_one]
      _ ≤ ∫⁻ x in B, (2 * ∑ ε : Fin N → Bool,
            if 1 < S m₀ (F ε) x then (1 : ℝ≥0∞) else 0) ∂ν :=
          setLIntegral_mono' hB_meas fun x hxB ↦
            rademacher_symm_lower (hS_add m₀) (hS_smul m₀) f x (hB_hit x hxB)
      _ ≤ ∫⁻ x, (2 * ∑ ε : Fin N → Bool,
            if 1 < S m₀ (F ε) x then (1 : ℝ≥0∞) else 0) ∂ν := setLIntegral_le_lintegral B _
      _ = 2 * ∑ ε : Fin N → Bool, ν {x | 1 < S m₀ (F ε) x} := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun ε _ ↦ hm ε), hsum_lint]
  have hε_bound : ∀ ε : Fin N → Bool, ν {x | 1 < S m₀ (F ε) x} ≤
      ENNReal.ofReal (1 / 16) + ENNReal.ofReal (Cε ^ 2 * ‖F ε‖ ^ 2) := fun ε ↦ by
    rcases le_or_gt (Cε * ‖F ε‖) 1 with hle | hgt
    · have hsub : {x | 1 < S m₀ (F ε) x} ⊆ {x | ENNReal.ofReal (Cε * ‖F ε‖) < S m₀ (F ε) x} :=
        fun _ hx ↦ lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one) hx
      exact (measure_mono hsub).trans ((hcont_m₀ (F ε)).trans le_self_add)
    · have h1le : (1 : ℝ) ≤ Cε ^ 2 * ‖F ε‖ ^ 2 := by
        have := mul_le_mul hgt.le hgt.le zero_le_one (by positivity); nlinarith
      exact (measure_mono (subset_univ _)).trans (by
        rw [measure_univ, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_le_ofReal h1le).trans le_add_self)
  have hupper : (∑ ε : Fin N → Bool, ν {x | 1 < S m₀ (F ε) x}) ≤
      (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (1 / 8) := by
    calc (∑ ε : Fin N → Bool, ν {x | 1 < S m₀ (F ε) x})
        ≤ ∑ ε : Fin N → Bool, (ENNReal.ofReal (1 / 16) + ENNReal.ofReal (Cε ^ 2 * ‖F ε‖ ^ 2)) :=
          Finset.sum_le_sum fun ε _ ↦ hε_bound ε
      _ = (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (1 / 16) +
            ENNReal.ofReal (Cε ^ 2 * ∑ ε : Fin N → Bool, ‖F ε‖ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.mul_sum]
      _ = (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (1 / 16) +
            (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (Cε ^ 2 * ∑ j : Fin N, ‖f j‖ ^ 2) := by
          rw [rademacher_orthogonality f,
            show Cε ^ 2 * ((2 : ℝ) ^ N * ∑ j : Fin N, ‖f j‖ ^ 2) =
              (2 : ℝ) ^ N * (Cε ^ 2 * ∑ j : Fin N, ‖f j‖ ^ 2) by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
              ENNReal.ofReal_ofNat]
      _ ≤ (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (1 / 16) +
            (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (1 / 16) := by gcongr; linarith
      _ = (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (1 / 8) := by
          rw [← mul_add, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hcontra : (2 : ℝ≥0∞) ^ N * 1 ≤ (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (1 / 4) :=
    calc (2 : ℝ≥0∞) ^ N * 1 = (2 : ℝ≥0∞) ^ N := mul_one _
      _ ≤ 2 * ((2 : ℝ≥0∞) ^ N * ENNReal.ofReal (1 / 8)) := hlower.trans (mul_le_mul_right hupper 2)
      _ = (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (1 / 4) := by
          rw [mul_left_comm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 4) := by
    have := mul_le_mul_right hcontra ((2 : ℝ≥0∞) ^ N)⁻¹
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero N (by norm_num))
      (ENNReal.pow_ne_top (by norm_num)), one_mul, one_mul] at this
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1le
  norm_num at h1le

/-- **Windowed Baire–Nikishin–Bernoulli–Rademacher contradiction engine.**
Let $s > 0$, $0 \le \alpha$, and $n - 2s < \alpha$, let $\psi : \mathbb{R} \to \mathbb{R}$ be
measurable, and let $\mu$ be a finite $\alpha$-Frostman measure supported on a measurable set
$B \subseteq \mathbb{R}^n$ with $\mu(B) > 0$. If `dispersiveDivergenceDim ψ n s < ENNReal.ofReal α`,
then there exist a time window $\delta_0 > 0$ and a constant $C > 0$ such that no finite family of
frequency-integrable waves $f_0, \dots, f_{N-1} \in H^s_{\mathrm{freq}}(\mathbb{R}^n)$ with
$C^2 \sum_j \|f_j\|_{H^s}^2 < 1$ can satisfy
$\sup_{j,\, |t| < \delta_0} |\mathcal{U}_{\psi, t} f_j(x)| > 1$ at every point $x \in B$. -/
theorem exists_fractal_window_bernoulli_contradiction {n : ℕ} {s α : ℝ} (hs : 0 < s)
    (hα0 : 0 ≤ α) (hα : (n : ℝ) - 2 * s < α) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_meas : MeasurableSet B)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {C_F : ℝ≥0∞} (hμ : MeasureTheory.IsFrostmanMeasure μ α C_F ⊤)
    (hμ_supp : μ Bᶜ = 0) (hμ_pos : 0 < μ B)
    (hlt : dispersiveDivergenceDim ψ n s < ENNReal.ofReal α) :
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 < C ∧
      ∀ {N : ℕ} (f : Fin N → DispersiveSobolevSpace n s),
        (∀ j, Integrable (f j : EuclideanSpace ℝ (Fin n) → ℂ) volume) →
        C ^ 2 * (∑ j : Fin N, ‖f j‖ ^ 2) < 1 →
        ¬ (∀ x ∈ B, ∃ j : Fin N, ∃ t : ℝ, |t| < δ₀ ∧
            1 < ‖fourierDispersiveOp ψ t (f j) x‖) := by
  classical
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := (μ B)⁻¹ • μ
  have hμB_ne_top : μ B ≠ ⊤ := measure_ne_top μ B
  have hμ_univ : μ univ = μ B := by
    have := measure_add_measure_compl hB_meas (μ := μ); rw [hμ_supp, add_zero] at this
    exact this.symm
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by simp [ν, hμ_univ, ENNReal.inv_mul_cancel hμ_pos.ne' hμB_ne_top]⟩
  have hν_B : ν B = 1 := by simp [ν, ENNReal.inv_mul_cancel hμ_pos.ne' hμB_ne_top]
  have hν_frost : MeasureTheory.IsFrostmanMeasure ν α ((μ B)⁻¹ * C_F) ⊤ :=
    hμ.smul (ENNReal.inv_ne_top.mpr hμ_pos.ne')
  have hdiv_null : ∀ f : DispersiveSobolevSpace n s,
      ν (radialDispersiveDivergenceSet ψ f) = 0 := fun f ↦ by
    by_contra hne
    have h2 : dimH (radialDispersiveDivergenceSet ψ f) ≤ dispersiveDivergenceDim ψ n s := by
      rw [dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim,
        radialDispersiveDivergenceDim_def]
      exact le_iSup (fun g : DispersiveSobolevSpace n s ↦
        dimH (radialDispersiveDivergenceSet ψ g)) f
    exact not_lt_of_ge ((hν_frost.ofReal_le_dimH hne).trans h2) hlt
  obtain ⟨qEnum, hqEnum⟩ := exists_surjective_nat ℚ
  let T_time : ℝ → DispersiveSobolevSpace n s → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun t f x ↦ limsup (fun N : ℕ ↦ ‖smoothRadialDispersiveOp ψ (N + 1) t f x‖ₑ) atTop
  let T_win : ℕ → ℕ → DispersiveSobolevSpace n s → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun m k f x ↦ if |(qEnum k : ℝ)| < ((m : ℝ) + 1)⁻¹ then T_time (qEnum k) f x else 0
  have hT_time_add : ∀ t f g x, T_time t (f + g) x ≤ T_time t f x + T_time t g x := fun t f g x ↦
    (Filter.limsup_le_limsup (Eventually.of_forall fun N ↦ by
      have hadd : smoothRadialDispersiveOp ψ (N + 1) t (f + g) x =
          smoothRadialDispersiveOp ψ (N + 1) t f x +
            smoothRadialDispersiveOp ψ (N + 1) t g x := by
        simp_rw [smoothRadialDispersiveOp_apply]
        rw [← smul_add, ← integral_add (integrable_cutoff_osc hs hψ N t f x)
          (integrable_cutoff_osc hs hψ N t g x)]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [weightMeasure_ae_eq_iff.mp (Lp.coeFn_add f g)] with ξ hξ
        rw [hξ, Pi.add_apply, mul_add]
      rw [hadd]; exact eNorm_add_le _ _)).trans (ENNReal.limsup_add_le' _ _)
  have hT_time_smul : ∀ (t c : ℝ) (f : DispersiveSobolevSpace n s) x,
      T_time t (c • f) x = ENNReal.ofReal |c| * T_time t f x := fun t c f x ↦ by
    have heq : (fun N : ℕ ↦ ‖smoothRadialDispersiveOp ψ (N + 1) t (c • f) x‖ₑ) =
        fun N : ℕ ↦ ENNReal.ofReal |c| * ‖smoothRadialDispersiveOp ψ (N + 1) t f x‖ₑ := by
      funext N
      have hsm : smoothRadialDispersiveOp ψ (N + 1) t (c • f) x =
          (c : ℂ) * smoothRadialDispersiveOp ψ (N + 1) t f x := by
        simp_rw [smoothRadialDispersiveOp_apply]
        rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, mul_comm (c : ℂ), mul_assoc,
          ← integral_const_mul (c : ℂ)]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [weightMeasure_ae_eq_iff.mp (Lp.coeFn_smul c f)] with ξ hξ
        rw [hξ, Pi.smul_apply, Complex.real_smul]; ring
      rw [hsm, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        ENNReal.ofReal_mul (abs_nonneg _), ofReal_norm]
    change limsup (fun N : ℕ ↦ ‖smoothRadialDispersiveOp ψ (N + 1) t (c • f) x‖ₑ) atTop = _
    rw [heq]; exact ennreal_limsup_const_mul _ ENNReal.ofReal_ne_top _
  have hT_time_meas : ∀ t f, Measurable (T_time t f) := fun t f ↦ by
    have hN_cont : ∀ N : ℕ, Continuous fun x ↦ smoothRadialDispersiveOp ψ (N + 1) t f x :=
      fun N ↦ by
        obtain ⟨g, _, hg_ae⟩ := exists_phaseTwist hψ t f
        have hcut : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
            dispersiveGaussianCutoff (N + 1) ξ := by
          simp_rw [dispersiveGaussianCutoff_apply]
          exact Real.continuous_exp.measurable.comp
            (((continuous_norm.pow 2).div_const _).neg.measurable)
        have hmg : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
            |dispersiveGaussianCutoff (N + 1) ξ| * ‖g ξ‖) volume :=
          (integrable_cutoff_osc hs (ψ := fun _ ↦ 0) measurable_const N 0 g 0).norm.congr
            (ae_of_all _ fun ξ ↦ by
              dsimp only; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                inner_zero_left, zero_mul, add_zero, Complex.ofReal_zero, mul_zero,
                Complex.exp_zero, norm_one, mul_one])
        refine (continuous_and_bound_fourierMult hcut g hmg).1.congr fun x ↦ ?_
        rw [smoothRadialDispersiveOp_apply]; congr 1
        refine integral_congr_ae ?_; filter_upwards [hg_ae] with ξ hξ
        rw [hξ, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
    rw [show T_time t f = fun x ↦ ⨅ N : ℕ, ⨆ M ≥ N,
        ‖smoothRadialDispersiveOp ψ (M + 1) t f x‖ₑ by
      funext x; exact Filter.limsup_eq_iInf_iSup_of_nat]
    exact Measurable.iInf fun _ ↦ Measurable.iSup fun M ↦ Measurable.iSup fun _ ↦
      (hN_cont M).eNorm.measurable
  have hT_win_add : ∀ m k f g x, T_win m k (f + g) x ≤ T_win m k f x + T_win m k g x :=
    fun m k f g x ↦ by
      by_cases hq : |(qEnum k : ℝ)| < ((m : ℝ) + 1)⁻¹
      · simp only [T_win, hq, ↓reduceIte]; exact hT_time_add _ f g x
      · simp [T_win, hq]
  have hT_win_smul : ∀ m k (c : ℝ) f x,
      T_win m k (c • f) x = ENNReal.ofReal |c| * T_win m k f x := fun m k c f x ↦ by
    by_cases hq : |(qEnum k : ℝ)| < ((m : ℝ) + 1)⁻¹
    · simp only [T_win, hq, ↓reduceIte]; exact hT_time_smul _ c f x
    · simp [T_win, hq]
  have hT_win_meas : ∀ m k f, Measurable (T_win m k f) := fun m k f ↦ by
    by_cases hq : |(qEnum k : ℝ)| < ((m : ℝ) + 1)⁻¹
    · simpa [T_win, hq] using hT_time_meas (qEnum k) f
    · simp [T_win, hq]
  have hT_win_cont : ∀ m k, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f : DispersiveSobolevSpace n s, ‖f‖ ≤ δ →
        ν {x | ENNReal.ofReal ε < T_win m k f x} ≤ ENNReal.ofReal ε := fun m k ε hε ↦ by
    obtain ⟨C_k, hCk_pos, hCk⟩ :=
      nMaximalEstimate_of_isFrostmanMeasure hs hα0 hα hψ (qEnum k) hν_frost
    refine ⟨Real.sqrt (ε ^ 3 / C_k), Real.sqrt_pos.mpr (by positivity), fun f hf ↦ ?_⟩
    have hle_sup : ∀ x, T_win m k f x ≤
        ⨆ N : ℕ, ‖smoothRadialDispersiveOp ψ (N + 1) (qEnum k) f x‖ₑ := fun x ↦ by
      by_cases hq : |(qEnum k : ℝ)| < ((m : ℝ) + 1)⁻¹
      · simp only [T_win, hq, ↓reduceIte]; exact Filter.limsup_le_iSup
      · simp only [T_win, hq, ↓reduceIte]; exact bot_le
    have hsub : {x | ENNReal.ofReal ε < T_win m k f x} ⊆
        {x | ENNReal.ofReal ε ^ (2 : ℝ) ≤ (T_win m k f x) ^ (2 : ℝ)} := fun _ hx ↦
      ENNReal.rpow_le_rpow hx.le (by norm_num)
    have hmarkov : ENNReal.ofReal ε ^ (2 : ℝ) * ν {x | ENNReal.ofReal ε < T_win m k f x} ≤
        ENNReal.ofReal ε ^ (2 : ℝ) * ENNReal.ofReal ε := by
      calc ENNReal.ofReal ε ^ (2 : ℝ) * ν {x | ENNReal.ofReal ε < T_win m k f x}
          ≤ ENNReal.ofReal ε ^ (2 : ℝ) *
              ν {x | ENNReal.ofReal ε ^ (2 : ℝ) ≤ (T_win m k f x) ^ (2 : ℝ)} :=
            mul_le_mul_right (measure_mono hsub) _
        _ ≤ ∫⁻ x, (T_win m k f x) ^ (2 : ℝ) ∂ν :=
            mul_meas_ge_le_lintegral₀ ((hT_win_meas m k f).pow_const (2 : ℝ)).aemeasurable _
        _ ≤ ∫⁻ x, (⨆ N : ℕ, ‖smoothRadialDispersiveOp ψ (N + 1) (qEnum k) f x‖ₑ) ^ (2 : ℝ)
              ∂ν := lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hle_sup x) (by norm_num)
        _ ≤ ENNReal.ofReal C_k * ENNReal.ofReal (‖f‖ ^ 2) := hCk f
        _ ≤ ENNReal.ofReal ε ^ (2 : ℝ) * ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_mul hCk_pos.le,
              ENNReal.ofReal_rpow_of_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two,
              ← ENNReal.ofReal_mul (sq_nonneg ε), show ε ^ 2 * ε = ε ^ 3 by ring]
            refine ENNReal.ofReal_le_ofReal ?_
            have hsq : ‖f‖ ^ 2 ≤ ε ^ 3 / C_k := (pow_le_pow_left₀ (norm_nonneg _) hf 2).trans_eq
              (Real.sq_sqrt (by positivity))
            exact (mul_le_mul_of_nonneg_left hsq hCk_pos.le).trans_eq
              (mul_div_cancel₀ _ hCk_pos.ne')
    have hε2_0 : ENNReal.ofReal ε ^ (2 : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top).ne'
    have hε2_t : ENNReal.ofReal ε ^ (2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have := mul_le_mul_right hmarkov (ENNReal.ofReal ε ^ (2 : ℝ))⁻¹
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hε2_0 hε2_t, one_mul, one_mul] at this
  have hS_anti : ∀ f : DispersiveSobolevSpace n s,
      Antitone fun k : ℕ ↦ fun x ↦ ⨆ j : ℕ, T_win k j f x := fun f k₁ k₂ hk x ↦ iSup_mono fun j ↦ by
    by_cases h2 : |(qEnum j : ℝ)| < ((k₂ : ℝ) + 1)⁻¹
    · have h1 : |(qEnum j : ℝ)| < ((k₁ : ℝ) + 1)⁻¹ := lt_of_lt_of_le h2
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1))
      simp only [T_win, h2, h1, ↓reduceIte]; exact le_rfl
    · simp only [T_win, h2, ↓reduceIte]; exact bot_le
  have hae_exists_m : ∀ f : DispersiveSobolevSpace n s,
      ∀ᵐ x ∂ν, ∃ m : ℕ, (⨆ k : ℕ, T_win m k f x) < ⊤ := fun f ↦ by
    have hae_nd : ∀ᵐ x ∂ν, x ∉ radialDispersiveDivergenceSet ψ f := by
      rw [ae_iff]; simp only [not_not]; exact hdiv_null f
    have hae_dom : ∀ᵐ x ∂ν, ∀ k : ℕ, (qEnum k : ℝ) ∈ radialDispersiveTimeDomain ψ f x :=
      ae_all_iff.mpr fun k ↦
        ae_mem_radialDispersiveTimeDomain_of_frostman hs hα0 hα hψ (qEnum k) hν_frost f
    filter_upwards [hae_nd, hae_dom] with x hx_nd hx_dom
    rw [mem_radialDispersiveDivergenceSet_iff, not_not] at hx_nd
    obtain ⟨v, _, _, htend⟩ := hx_nd
    have hev := Filter.tendsto_def.mp htend _ (Metric.ball_mem_nhds v one_pos)
    rw [Filter.mem_inf_principal, Metric.mem_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hev
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨m, lt_of_le_of_lt (iSup_le fun k ↦ ?_) (ENNReal.ofReal_lt_top (r := ‖v‖ + 1))⟩
    by_cases hk : |(qEnum k : ℝ)| < ((m : ℝ) + 1)⁻¹
    · simp only [T_win, hk, ↓reduceIte]
      have hsol_ball : radialDispersiveCanonicalSol ψ f (qEnum k) x ∈ Metric.ball v 1 :=
        hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]
                   exact hk.trans (by simpa [one_div] using hm)) (hx_dom k)
      obtain ⟨w, hw⟩ := mem_radialDispersiveTimeDomain_iff.mp (hx_dom k)
      have hTw : T_time (qEnum k) f x = ‖w‖ₑ :=
        ((continuous_eNorm.tendsto w).comp
          (hasRadialDispersiveCanonicalSol_iff.mp hw)).limsup_eq
      have hw_eq : radialDispersiveCanonicalSol ψ f (qEnum k) x = w := by
        rw [radialDispersiveCanonicalSol_apply, hw.limUnder_eq]
      rw [hTw, ← hw_eq, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Metric.mem_ball, dist_eq_norm] at hsol_ball
      linarith [norm_sub_norm_le (radialDispersiveCanonicalSol ψ f (qEnum k) x) v]
    · simp only [T_win, hk, ↓reduceIte]; exact bot_le
  let instR : InnerProductSpace ℝ (DispersiveSobolevSpace n s) :=
    InnerProductSpace.rclikeToReal ℂ _
  obtain ⟨m₀, C, hC_pos, hcontra⟩ :=
    @baire_rademacher_contradiction (DispersiveSobolevSpace n s) _ _ instR _ _ ν hν_prob B
      hB_meas hν_B T_win hT_win_add hT_win_smul hT_win_meas hT_win_cont hS_anti hae_exists_m
  refine ⟨((m₀ : ℝ) + 1)⁻¹, C, by positivity, hC_pos, fun {N} f hf_int hsmall hcov ↦
    hcontra f hsmall fun x hxB ↦ ?_⟩
  obtain ⟨j, t, ht_lt, ht_gt⟩ := hcov x hxB
  have hcont_t : Continuous fun t' : ℝ ↦ ‖fourierDispersiveOp ψ t' (f j) x‖ :=
    ((continuous_fourierDispersiveOp hψ (hf_int j)).comp
      (continuous_id.prodMk continuous_const)).norm
  have hopen : IsOpen {t' : ℝ | |t'| < ((m₀ : ℝ) + 1)⁻¹ ∧
      1 < ‖fourierDispersiveOp ψ t' (f j) x‖} :=
    (isOpen_lt continuous_abs continuous_const).inter (isOpen_lt continuous_const hcont_t)
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨t, ht_lt, ht_gt⟩
  obtain ⟨k, rfl⟩ := hqEnum q
  refine ⟨j, lt_of_lt_of_le ?_ (le_iSup (fun i ↦ T_win m₀ i (f j) x) k)⟩
  simp only [T_win, hq.1, ↓reduceIte]
  have hhas := hasRadialDispersiveCanonicalSol_of_integrable hψ (f j) (hf_int j) (qEnum k) x
  have hT_eq : T_time (qEnum k) (f j) x = ‖fourierDispersiveOp ψ (qEnum k) (f j) x‖ₑ :=
    ((continuous_eNorm.tendsto _).comp
      (hasRadialDispersiveCanonicalSol_iff.mp hhas)).limsup_eq
  rw [hT_eq, ← ofReal_norm, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hq.2)).mpr hq.2

end PaperLib.DispersiveDivergence

end
