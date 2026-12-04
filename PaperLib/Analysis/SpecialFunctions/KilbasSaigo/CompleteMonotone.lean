module

public import PaperLib.Analysis.SpecialFunctions.KilbasSaigo.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.Analysis.CompletelyMonotone.HankelKernel
import PaperLib.Analysis.CompletelyMonotone.PostWidder
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.CompletelyMonotone.Limits
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms

/-!
# Complete Monotonicity, Laplace Representation, and Decay of $E_{\alpha, m, m-1}(-x)$

Establishes the complete monotonicity on $[0, \infty)$, Hausdorff–Bernstein–Widder probability
measure representation and factorial moments, strict positivity, origin upper bound, quantitative
decay at $\infty$, and parameter-sharpness witnesses for the negated three-parameter Kilbas–Saigo
function $x \mapsto E_{\alpha, m, m-1}(-x)$ with $0 < \alpha \le 1$ and $m > 0$
(Boudabsa–Simon–Vallois 2020; Boudabsa–Simon 2021).

## Main definitions

None; builds on `PaperLib.Real.kilbasSaigo` and `PaperLib.Real.kilbasSaigoCoeff`.

## Main results

- `PaperLib.Real.integrableOn_exp_sub_mul_one_sub_div_Ioi`,
  `PaperLib.Real.log_Gamma_add_div_Gamma_sub_eq_integral`: Gauss–Malmsten integral on $(0, \infty)$
  for $\log(\Gamma(z_2 + \gamma)/\Gamma(z_2)) - \log(\Gamma(z_1 + \gamma)/\Gamma(z_1))$ when
  $0 < z_1 < z_2$ and $\gamma > 0$.
- `PaperLib.Real.isCompletelyMonotone_kilbasSaigo_neg`: complete monotonicity of
  $x \mapsto E_{\alpha, m, m-1}(-x)$ on $[0, \infty)$ for $0 < \alpha \le 1$ and $m > 0$.
- `PaperLib.Real.neg_one_pow_mul_iteratedDeriv_kilbasSaigo_neg_nonneg`,
  `PaperLib.Real.iteratedDeriv_kilbasSaigo_neg_nonneg`: nonnegativity of
  $(-1)^n \frac{\mathrm{d}^n}{\mathrm{d}x^n} E_{\alpha, m, m-1}(-x)$ and
  $E_{\alpha, m, m-1}^{(n)}(-x)$ for all $n \in \mathbb{N}$ and $x \ge 0$.
- `PaperLib.Real.exists_representsLaplace_kilbasSaigo_neg`: probability measure $\sigma$ on
  $[0, \infty)$ representing $E_{\alpha, m, m-1}(-x)$ with moments
  $\int u^n\,\mathrm{d}\sigma = n!\, c_n(\alpha, m, m-1)$.
- `PaperLib.Real.kilbasSaigo_neg_pos`, `PaperLib.Real.kilbasSaigo_neg_le_one`,
  `PaperLib.Real.tendsto_kilbasSaigo_neg_atTop`: strict positivity
  $0 < E_{\alpha, m, m-1}(-x) \le 1$ on $[0, \infty)$ and decay at $\infty$.
- `PaperLib.Real.isCompletelyMonotone_kilbasSaigo_one_one_zero_neg`,
  `PaperLib.Real.not_isCompletelyMonotone_kilbasSaigo_one_two_zero_neg`: positive witness
  $E_{1, 1, 0}(-x)$ and sharpness counterexample $E_{1, 2, 0}(-x)$ for $l < m - 1$.

## References

- L. Boudabsa, T. Simon, and P. Vallois, *Fractional extreme distributions*, Electron. J. Probab.
  **25** (2020), Paper No. 115, 20 pp.
- L. Boudabsa and T. Simon, *Some properties of the Kilbas–Saigo function*, Mathematics **9**
  (2021), no. 3, 217.
- H. Pollard, *The completely monotonic character of the Mittag-Leffler function
  $E_\alpha(-x)$*, Bull. Amer. Math. Soc. **54** (1948), 1115–1116.
  DOI: `10.1090/s0002-9904-1948-09132-7`.
- R. L. Schilling, R. Song, and Z. Vondraček, *Bernstein Functions: Theory and Applications*,
  2nd ed., Walter de Gruyter, Berlin, 2012. DOI: `10.1515/9783110269338`.
- R. Gorenflo, A. A. Kilbas, F. Mainardi, and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer-Verlag, Berlin, 2014. DOI: `10.1007/978-3-662-43930-2`.

## Tags

Kilbas-Saigo function, complete monotonicity, Bernstein-Widder theorem, Laplace transform,
special functions
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Nat Topology

namespace PaperLib.Real

open _root_.Real

/-! ### Gamma-Ratio Logarithm Difference Integral and Frullani Identity -/

private lemma one_sub_exp_pos {u : ℝ} (hu : u < 0) : 0 < 1 - Real.exp u :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr hu)

private lemma integrableOn_exp_neg_mul_Ioi_pos {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t))) (Ioi (0 : ℝ)) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi

private lemma integral_exp_neg_mul_Ioc_eq {a b t : ℝ} (hab : a ≤ b) (ht : 0 < t) :
    ∫ s in Ioc a b, Real.exp (-(s * t)) = (Real.exp (-a * t) - Real.exp (-b * t)) / t := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-(s * t)) / t) (Real.exp (-(s * t))) s := fun s _ ↦
    ((((hasDerivAt_mul_const t (x := s)).neg.exp.neg).div_const t).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp; field_simp [ht.ne'])
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(s * t))).intervalIntegrable _ _),
    show -(a * t) = -a * t by ring, show -(b * t) = -b * t by ring]; ring

private lemma integrableOn_and_integral_digamma_add_Ioc {z γ : ℝ} (hz : 0 < z) (hγ : 0 ≤ γ) :
    IntegrableOn (fun u : ℝ ↦ Real.digamma (z + u)) (Ioc (0 : ℝ) γ) ∧
      ∫ u in Ioc (0 : ℝ) γ, Real.digamma (z + u) =
        Real.log (Real.Gamma (z + γ) / Real.Gamma z) := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) γ,
      HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma (z + u))) (Real.digamma (z + u)) u := by
    intro u hu; rw [uIcc_of_le hγ] at hu
    simpa [Function.comp_def] using (Real.hasDerivAt_log_Gamma fun m ↦ by
      linarith [hu.1, Nat.cast_nonneg (α := ℝ) m]).comp u ((hasDerivAt_id' u).const_add z)
  have hcont_dig : ContinuousOn Real.digamma (Ioi 0) := by
    simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn
  have hcomp : ContinuousOn (fun u : ℝ ↦ Real.digamma (z + u)) (Icc 0 γ) :=
    hcont_dig.comp (by fun_prop) fun u hu ↦ mem_Ioi.mpr (by linarith [hu.1])
  refine ⟨hcomp.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le hγ, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcomp.intervalIntegrable_of_Icc hγ), add_zero,
    Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos hz).ne']

private lemma ae_nonneg_gauss_malmsten {z₁ z₂ γ : ℝ} (hz₂ : z₁ < z₂) (hγ : 0 < γ) :
    0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦
      (Real.exp (-z₁ * t) - Real.exp (-z₂ * t)) * (1 - Real.exp (-γ * t)) /
        (t * (1 - Real.exp (-t))) :=
  (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
    have h1 := sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith : -z₂ * t ≤ -z₁ * t))
    have h2 := one_sub_exp_pos (by nlinarith : -γ * t < 0)
    have h3 := one_sub_exp_pos (neg_lt_zero.mpr ht)
    positivity

private lemma lintegral_exp_sub_mul_one_sub_div {z₁ z₂ γ : ℝ} (hz₁ : 0 < z₁) (hz₂ : z₁ < z₂)
    (hγ : 0 < γ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((Real.exp (-z₁ * t) - Real.exp (-z₂ * t)) *
        (1 - Real.exp (-γ * t)) / (t * (1 - Real.exp (-t))))) =
      ENNReal.ofReal (Real.log (Real.Gamma (z₂ + γ) / Real.Gamma z₂) -
        Real.log (Real.Gamma (z₁ + γ) / Real.Gamma z₁)) ∧
      0 ≤ Real.log (Real.Gamma (z₂ + γ) / Real.Gamma z₂) -
        Real.log (Real.Gamma (z₁ + γ) / Real.Gamma z₁) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioc (0 : ℝ) γ)
  let K : ℝ → ℝ → ℝ := fun t u ↦
    (Real.exp (-(z₁ + u) * t) - Real.exp (-(z₂ + u) * t)) / (1 - Real.exp (-t))
  have htonelli := lintegral_lintegral_swap (μ := μ) (ν := ν)
    (f := fun t u ↦ ENNReal.ofReal (K t u)) (by fun_prop)
  have hlhs : (∫⁻ t, (∫⁻ u, ENNReal.ofReal (K t u) ∂ν) ∂μ) = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
      ((Real.exp (-z₁ * t) - Real.exp (-z₂ * t)) * (1 - Real.exp (-γ * t)) /
        (t * (1 - Real.exp (-t)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    let c : ℝ := (Real.exp (-z₁ * t) - Real.exp (-z₂ * t)) / (1 - Real.exp (-t))
    have hd_pos := one_sub_exp_pos (neg_lt_zero.mpr ht)
    have hc_nn : 0 ≤ c :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) hd_pos.le
    have hK_eq (u : ℝ) : K t u = c * Real.exp (-(u * t)) := by
      dsimp [K, c]; rw [div_mul_eq_mul_div, sub_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; congr 1 <;> (congr 1; ring)
    have hint_u : IntegrableOn (fun u : ℝ ↦ K t u) (Ioc 0 γ) := by
      simp_rw [hK_eq]
      exact (by fun_prop : Continuous fun u ↦ c * Real.exp (-(u * t))).integrableOn_Ioc
    have hnn_u : 0 ≤ᵐ[ν] fun u : ℝ ↦ K t u := ae_of_all _ fun u ↦ by
      dsimp only [Pi.zero_apply]; rw [hK_eq]; exact mul_nonneg hc_nn (Real.exp_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u]; congr 1; simp_rw [hK_eq]
    rw [integral_const_mul, integral_exp_neg_mul_Ioc_eq hγ.le ht]; dsimp [c]
    simp only [neg_zero, zero_mul, Real.exp_zero]; field_simp [ht.ne', hd_pos.ne']
  obtain ⟨hi1, hv1⟩ := integrableOn_and_integral_digamma_add_Ioc hz₁ hγ.le
  obtain ⟨hi2, hv2⟩ := integrableOn_and_integral_digamma_add_Ioc (hz₁.trans hz₂) hγ.le
  have hdig_nn : 0 ≤ᵐ[ν] fun u : ℝ ↦ Real.digamma (z₂ + u) - Real.digamma (z₁ + u) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ sub_nonneg.mpr
      (Real.strictMonoOn_digamma_Ioi.monotoneOn (mem_Ioi.mpr (by linarith [hu.1]))
        (mem_Ioi.mpr (by linarith [hu.1])) (by linarith))
  have hdig_val : ∫ u in Ioc (0 : ℝ) γ, (Real.digamma (z₂ + u) - Real.digamma (z₁ + u)) =
      Real.log (Real.Gamma (z₂ + γ) / Real.Gamma z₂) -
        Real.log (Real.Gamma (z₁ + γ) / Real.Gamma z₁) := by rw [integral_sub hi2 hi1, hv2, hv1]
  have hrhs : (∫⁻ u, (∫⁻ t, ENNReal.ofReal (K t u) ∂μ) ∂ν) =
      ENNReal.ofReal (Real.log (Real.Gamma (z₂ + γ) / Real.Gamma z₂) -
        Real.log (Real.Gamma (z₁ + γ) / Real.Gamma z₁)) := by
    have hinner : (∫⁻ u, (∫⁻ t, ENNReal.ofReal (K t u) ∂μ) ∂ν) =
        ∫⁻ u in Ioc (0 : ℝ) γ, ENNReal.ofReal (Real.digamma (z₂ + u) - Real.digamma (z₁ + u)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        have hu1 : 0 < z₁ + u := by linarith [hu.1]
        have hu2 : 0 < z₂ + u := by linarith [hu.1]
        have hnn_t : 0 ≤ᵐ[μ] fun t : ℝ ↦ K t u := (ae_restrict_mem measurableSet_Ioi).mono
          fun t (ht : 0 < t) ↦ div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
            (one_sub_exp_pos (neg_lt_zero.mpr ht)).le
        rw [← ofReal_integral_eq_lintegral_ofReal
          (Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi hu1 hu2) hnn_t,
          ← Real.digamma_sub_digamma_eq_integral hu1 hu2]
    have hint_diff : IntegrableOn (fun u : ℝ ↦ Real.digamma (z₂ + u) - Real.digamma (z₁ + u))
        (Ioc 0 γ) := hi2.sub hi1
    rw [hinner, ← ofReal_integral_eq_lintegral_ofReal hint_diff hdig_nn, hdig_val]
  exact ⟨hlhs ▸ htonelli.trans hrhs, hdig_val ▸ integral_nonneg_of_ae hdig_nn⟩

/-- Integrability on $(0, \infty)$ of the Gauss–Malmsten kernel
$\frac{(\mathrm{e}^{-z_1 t} - \mathrm{e}^{-z_2 t})(1 - \mathrm{e}^{-\gamma t})}
{t(1 - \mathrm{e}^{-t})}$ for $0 < z_1 < z_2$ and $\gamma > 0$. -/
theorem integrableOn_exp_sub_mul_one_sub_div_Ioi {z₁ z₂ γ : ℝ} (hz₁ : 0 < z₁) (hz₂ : z₁ < z₂)
    (hγ : 0 < γ) :
    IntegrableOn
      (fun t : ℝ ↦ (Real.exp (-z₁ * t) - Real.exp (-z₂ * t)) * (1 - Real.exp (-γ * t)) /
        (t * (1 - Real.exp (-t)))) (Set.Ioi (0 : ℝ)) := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_nonneg_gauss_malmsten hz₂ hγ),
    (lintegral_exp_sub_mul_one_sub_div hz₁ hz₂ hγ).1]
  exact ENNReal.ofReal_lt_top

/-- **Gamma-ratio logarithm difference integral** on $(0, \infty)$: for $0 < z_1 < z_2$ and
$\gamma > 0$,
$$\log\frac{\Gamma(z_2 + \gamma)}{\Gamma(z_2)} - \log\frac{\Gamma(z_1 + \gamma)}{\Gamma(z_1)}
= \int_0^\infty \frac{(\mathrm{e}^{-z_1 t} - \mathrm{e}^{-z_2 t})(1 - \mathrm{e}^{-\gamma t})}
{t(1 - \mathrm{e}^{-t})}\,\mathrm{d}t.$$ -/
theorem log_Gamma_add_div_Gamma_sub_eq_integral {z₁ z₂ γ : ℝ} (hz₁ : 0 < z₁) (hz₂ : z₁ < z₂)
    (hγ : 0 < γ) :
    Real.log (Real.Gamma (z₂ + γ) / Real.Gamma z₂) -
        Real.log (Real.Gamma (z₁ + γ) / Real.Gamma z₁) =
      ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-z₁ * t) - Real.exp (-z₂ * t)) * (1 - Real.exp (-γ * t)) /
          (t * (1 - Real.exp (-t))) := by
  obtain ⟨hlint, hnn_val⟩ := lintegral_exp_sub_mul_one_sub_div hz₁ hz₂ hγ
  rw [integral_eq_lintegral_of_nonneg_ae (ae_nonneg_gauss_malmsten hz₂ hγ)
    (Measurable.aestronglyMeasurable (by fun_prop)), hlint, ENNReal.toReal_ofReal hnn_val]

private lemma frullani_exp_Ioi {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-a * t) - Real.exp (-b * t)) / t) (Ioi (0 : ℝ)) ∧
      ∫ t in Ioi (0 : ℝ), (Real.exp (-a * t) - Real.exp (-b * t)) / t = Real.log (b / a) := by
  have hb : 0 < b := ha.trans hab
  have hcongr (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (Real.exp (-a * t) - Real.exp (-b * t)) * (1 - Real.exp (-1 * t)) /
        (t * (1 - Real.exp (-t))) = (Real.exp (-a * t) - Real.exp (-b * t)) / t := by
    have hd := (one_sub_exp_pos (neg_lt_zero.mpr ht)).ne'
    rw [neg_one_mul]; field_simp [ht.ne', hd]
  refine ⟨(integrableOn_exp_sub_mul_one_sub_div_Ioi ha hab zero_lt_one).congr_fun
    hcongr measurableSet_Ioi, ?_⟩
  have hg := log_Gamma_add_div_Gamma_sub_eq_integral ha hab zero_lt_one
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, Real.Gamma_add_one hb.ne',
    Real.Gamma_add_one ha.ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hb).ne',
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos ha).ne', ← Real.log_div hb.ne' ha.ne'] at hg
  exact hg.symm

/-! ### Lévy Density, Cumulant Exponent, and Factorial Moment Recurrence (`0 < α < 1`) -/

private def ksLevyDensity (α m t : ℝ) : ℝ :=
  Real.exp (-(α * m) * t) * (1 - Real.exp (-(1 - α) * t)) /
    (t * (1 - Real.exp (-(α * m) * t)) * (1 - Real.exp (-t)))

@[fun_prop]
private lemma measurable_ksLevyDensity (α m : ℝ) : Measurable (ksLevyDensity α m) := by
  unfold ksLevyDensity; fun_prop

private lemma ksLevyDensity_pos {α m t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    (ht : 0 < t) : 0 < ksLevyDensity α m t := by
  have hn1 := one_sub_exp_pos (by nlinarith [sub_pos.mpr hα1] : -(1 - α) * t < 0)
  have hd1 := one_sub_exp_pos (by nlinarith [mul_pos hα0 hm] : -(α * m) * t < 0)
  have hd2 := one_sub_exp_pos (neg_lt_zero.mpr ht)
  dsimp [ksLevyDensity]; positivity

private lemma mul_exp_neg_le_one_sub_exp_neg (u : ℝ) :
    u * Real.exp (-u) ≤ 1 - Real.exp (-u) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_nonneg (-u))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, one_mul] at h; linarith

private lemma ksLevyDensity_le_of_Ioc {α m t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    ksLevyDensity α m t ≤ ((1 - α) * Real.exp 1 / (α * m)) / t ^ 2 := by
  obtain ⟨ht0, ht1⟩ := ht
  have hγ : 0 < α * m := mul_pos hα0 hm
  have hd1_pos := one_sub_exp_pos (by nlinarith : -(α * m) * t < 0)
  have hd2_pos := one_sub_exp_pos (neg_lt_zero.mpr ht0)
  have hnum : 1 - Real.exp (-(1 - α) * t) ≤ (1 - α) * t := by
    linarith [Real.add_one_le_exp (-(1 - α) * t)]
  have hden1 : (α * m) * t * Real.exp (-(α * m) * t) ≤ 1 - Real.exp (-(α * m) * t) := by
    simpa [neg_mul] using mul_exp_neg_le_one_sub_exp_neg ((α * m) * t)
  have hden2 : t * Real.exp (-1) ≤ 1 - Real.exp (-t) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ht0.le).trans
      (mul_exp_neg_le_one_sub_exp_neg t)
  have hprod_den : (α * m) * Real.exp (-(α * m) * t) * Real.exp (-1) * t ^ 3 ≤
      t * (1 - Real.exp (-(α * m) * t)) * (1 - Real.exp (-t)) := calc
    (α * m) * Real.exp (-(α * m) * t) * Real.exp (-1) * t ^ 3
      = t * ((α * m) * t * Real.exp (-(α * m) * t)) * (t * Real.exp (-1)) := by ring
    _ ≤ t * (1 - Real.exp (-(α * m) * t)) * (1 - Real.exp (-t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hden1 ht0.le) hden2 (by positivity) (by positivity)
  have hcancel : Real.exp (-(α * m) * t) * ((1 - α) * t) * t ^ 2 =
      ((1 - α) * Real.exp 1 / (α * m)) *
        ((α * m) * Real.exp (-(α * m) * t) * Real.exp (-1) * t ^ 3) := by
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add, add_neg_cancel, exp_zero]
    symm; calc ((1 - α) * Real.exp 1 / (α * m)) *
          ((α * m) * Real.exp (-(α * m) * t) * Real.exp (-1) * t ^ 3)
        = ((1 - α) / (α * m)) * (α * m) * Real.exp (-(α * m) * t) *
            (Real.exp 1 * Real.exp (-1)) * t ^ 3 := by ring
      _ = Real.exp (-(α * m) * t) * ((1 - α) * t) * t ^ 2 := by
            rw [hexp, div_mul_cancel₀ _ hγ.ne']; ring
  dsimp [ksLevyDensity]; rw [div_le_div_iff₀ (by positivity) (pow_pos ht0 2)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (Real.exp_nonneg _))
    (sq_nonneg t)).trans (hcancel.trans_le (mul_le_mul_of_nonneg_left hprod_den (by positivity)))

private lemma ksLevyDensity_le_of_Ici {α m ε t : ℝ} (hα0 : 0 < α) (hm : 0 < m)
    (hε : 0 < ε) (ht : t ∈ Ici ε) :
    ksLevyDensity α m t ≤
      (ε * (1 - Real.exp (-(α * m) * ε)) * (1 - Real.exp (-ε)))⁻¹ * Real.exp (-(α * m) * t) := by
  have ht0 : 0 < t := hε.trans_le ht
  have hγ : 0 < α * m := mul_pos hα0 hm
  have hd1_ε := one_sub_exp_pos (by nlinarith : -(α * m) * ε < 0)
  have hd2_ε := one_sub_exp_pos (neg_lt_zero.mpr hε)
  have hd1_le : 1 - Real.exp (-(α * m) * ε) ≤ 1 - Real.exp (-(α * m) * t) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp ht])) 1
  have hd2_le : 1 - Real.exp (-ε) ≤ 1 - Real.exp (-t) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by linarith [mem_Ici.mp ht])) 1
  have hden := mul_le_mul (mul_le_mul ht hd1_le hd1_ε.le ht0.le) hd2_le hd2_ε.le
    (mul_nonneg ht0.le (hd1_ε.le.trans hd1_le))
  have hnum := mul_le_of_le_one_right (Real.exp_nonneg (-(α * m) * t))
    (by linarith [Real.exp_pos (-(1 - α) * t)] : 1 - Real.exp (-(1 - α) * t) ≤ 1)
  dsimp [ksLevyDensity]; rw [inv_mul_eq_div]
  exact div_le_div₀ (Real.exp_nonneg _) hnum (by positivity) hden

private lemma exp_neg_sub_one_add_bounds (u : ℝ) :
    0 ≤ Real.exp (-u) - 1 + u ∧ Real.exp (-u) - 1 + u ≤ u ^ 2 * Real.exp |u| := by
  refine ⟨by linarith [Real.add_one_le_exp (-u)], ?_⟩
  rcases le_total 0 u with hu | hu
  · have hinv : Real.exp (-u) ≤ 1 / (1 + u) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp u])
    have hfrac : 1 / (1 + u) - 1 + u = u ^ 2 / (1 + u) := by
      field_simp [show (1 : ℝ) + u ≠ 0 by linarith]; ring
    nlinarith [div_le_self (sq_nonneg u) (by linarith : 1 ≤ 1 + u),
      Real.one_le_exp (abs_nonneg u), sq_nonneg u]
  · set w : ℝ := -u
    have h1 : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
    have h3 := mul_le_mul_of_nonneg_right (by nlinarith : 1 - w ^ 2 ≤ (1 + w) * Real.exp (-w))
      (Real.exp_nonneg w)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h3
    rw [abs_of_nonpos hu, show Real.exp (-u) - 1 + u = Real.exp w - 1 - w by dsimp [w]; ring_nf,
      show u ^ 2 = w ^ 2 by dsimp [w]; ring]; linarith

private lemma integrableOn_exp_mul_ksLevyDensity_Ici {α m ε p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hε : 0 < ε) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * (α * m) * t) * ksLevyDensity α m t) (Ici ε) := by
  have hr : 0 < (p + 1) * (α * m) := mul_pos (by linarith) (mul_pos hα0 hm)
  let C : ℝ := (ε * (1 - Real.exp (-(α * m) * ε)) * (1 - Real.exp (-ε)))⁻¹
  refine (((integrableOn_exp_neg_mul_Ioi_pos hr).mono_set (Ici_subset_Ioi.mpr hε)).const_mul
    C).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : ε ≤ t)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _)
    (ksLevyDensity_pos hα0 hα1 hm (hε.trans_le ht)))]
  exact (mul_le_mul_of_nonneg_left (ksLevyDensity_le_of_Ici hα0 hm hε ht)
    (Real.exp_nonneg _)).trans_eq (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)

private lemma integrableOn_ksLevyDensity_Ici {α m ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hε : 0 < ε) : IntegrableOn (ksLevyDensity α m) (Ici ε) := by
  simpa using integrableOn_exp_mul_ksLevyDensity_Ici hα0 hα1 hm hε (p := 0) (by norm_num)

private lemma integrableOn_mul_ksLevyDensity_Ici {α m ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hε : 0 < ε) : IntegrableOn (fun t : ℝ ↦ t * ksLevyDensity α m t) (Ici ε) := by
  have hγ : 0 < α * m := mul_pos hα0 hm
  let C : ℝ := (ε * (1 - Real.exp (-(α * m) * ε)) * (1 - Real.exp (-ε)))⁻¹
  have h1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(α * m * t))) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) (by positivity) hγ).congr_fun
      (fun t _ ↦ by dsimp; rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]) measurableSet_Ioi
  refine ((h1.mono_set (Ici_subset_Ioi.mpr hε)).const_mul C).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : ε ≤ t)
  have ht0 : 0 < t := hε.trans_le ht
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos ht0 (ksLevyDensity_pos hα0 hα1 hm ht0))]
  exact (mul_le_mul_of_nonneg_left (ksLevyDensity_le_of_Ici hα0 hm hε ht) ht0.le).trans_eq
    (by dsimp [C]; ring_nf)

private def ksCumulantIntegrand (α m s t : ℝ) : ℝ :=
  (Real.exp (-s * (α * m) * t) - 1 + s * (α * m) * t) * ksLevyDensity α m t

@[fun_prop]
private lemma measurable_ksCumulantIntegrand (α m s : ℝ) :
    Measurable (ksCumulantIntegrand α m s) := by unfold ksCumulantIntegrand; fun_prop

private lemma ksCumulantIntegrand_nonneg {α m s t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    (ht : 0 < t) : 0 ≤ ksCumulantIntegrand α m s t := by
  obtain ⟨h0, -⟩ := exp_neg_sub_one_add_bounds (s * (α * m) * t)
  rw [show -(s * (α * m) * t) = -s * (α * m) * t by ring] at h0
  exact mul_nonneg h0 (ksLevyDensity_pos hα0 hα1 hm ht).le

private lemma integrableOn_ksCumulantIntegrand_Ioi {α m s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hs : -(1 / 2 : ℝ) ≤ s) :
    IntegrableOn (ksCumulantIntegrand α m s) (Ioi (0 : ℝ)) := by
  have hγ : 0 < α * m := mul_pos hα0 hm
  have h_near : IntegrableOn (ksCumulantIntegrand α m s) (Ioc (0 : ℝ) 1) := by
    let B : ℝ := (s * (α * m)) ^ 2 * Real.exp (|s| * (α * m)) * ((1 - α) * Real.exp 1 / (α * m))
    refine (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨-, hup⟩ := exp_neg_sub_one_add_bounds (s * (α * m) * t)
    rw [show -(s * (α * m) * t) = -s * (α * m) * t by ring] at hup
    rw [Real.norm_eq_abs, abs_of_nonneg (ksCumulantIntegrand_nonneg hα0 hα1 hm ht.1)]
    have habs : |s * (α * m) * t| ≤ |s| * (α * m) := by
      rw [abs_mul, abs_mul, abs_of_pos hγ, abs_of_pos ht.1]
      exact mul_le_of_le_one_right (by positivity) ht.2
    have hup' := hup.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr habs)
      (sq_nonneg _)).trans_eq (by ring :
        (s * (α * m) * t) ^ 2 * Real.exp (|s| * (α * m)) =
          (s * (α * m)) ^ 2 * Real.exp (|s| * (α * m)) * t ^ 2))
    exact (mul_le_mul hup' (ksLevyDensity_le_of_Ioc hα0 hα1 hm ht)
      (ksLevyDensity_pos hα0 hα1 hm ht.1).le (by positivity)).trans_eq
      (by dsimp [B]; field_simp [ht.1.ne', hγ.ne'])
  have h_far : IntegrableOn (ksCumulantIntegrand α m s) (Ioi (1 : ℝ)) := by
    have hcomb : IntegrableOn (ksCumulantIntegrand α m s) (Ici (1 : ℝ)) :=
      (((integrableOn_exp_mul_ksLevyDensity_Ici hα0 hα1 hm zero_lt_one (by linarith)).sub
        (integrableOn_ksLevyDensity_Ici hα0 hα1 hm zero_lt_one)).add
        ((integrableOn_mul_ksLevyDensity_Ici hα0 hα1 hm zero_lt_one).const_mul
          (s * (α * m)))).congr_fun (fun _ _ ↦ by dsimp [ksCumulantIntegrand]; ring)
        measurableSet_Ici
    exact hcomb.mono_set Ioi_subset_Ici_self
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]; exact h_near.union h_far

private def ksMoment (α m : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * kilbasSaigoCoeff α m (m - 1) n

private lemma ksMoment_pos {α m : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hm : 0 < m) (n : ℕ) :
    0 < ksMoment α m n := by
  have hl : 0 < α * (m - 1) + 1 := by
    rw [show α * (m - 1) + 1 = α * m + (1 - α) by ring]; nlinarith
  exact mul_pos (Nat.cast_pos.mpr n.factorial_pos) (kilbasSaigoCoeff_pos hα0 hm.le hl n)

private def ksDrift (α m : ℝ) : ℝ :=
  Real.log (ksMoment α m 1) - ∫ t in Ioi (0 : ℝ), ksCumulantIntegrand α m 1 t

private def ksCumulant (α m s : ℝ) : ℝ :=
  s * ksDrift α m + ∫ t in Ioi (0 : ℝ), ksCumulantIntegrand α m s t

private def ksSecondDiffKernel (α m : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-((n : ℝ) + 1) * (α * m) * t) * (1 - Real.exp (-(α * m) * t)) *
    (1 - Real.exp (-(1 - α) * t)) / (t * (1 - Real.exp (-t)))

private lemma ksCumulant_second_diff {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    (n : ℕ) :
    ksCumulant α m ((n : ℝ) + 2) - 2 * ksCumulant α m ((n : ℝ) + 1) + ksCumulant α m (n : ℝ) =
      ∫ t in Ioi (0 : ℝ), ksSecondDiffKernel α m n t := by
  let g₀ := ksCumulantIntegrand α m (n : ℝ)
  let g₁ := ksCumulantIntegrand α m ((n : ℝ) + 1)
  let g₂ := ksCumulantIntegrand α m ((n : ℝ) + 2)
  have hi0 : IntegrableOn g₀ (Ioi 0) :=
    integrableOn_ksCumulantIntegrand_Ioi hα0 hα1 hm (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hi1 : IntegrableOn g₁ (Ioi 0) := integrableOn_ksCumulantIntegrand_Ioi hα0 hα1 hm
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hi2 : IntegrableOn g₂ (Ioi 0) := integrableOn_ksCumulantIntegrand_Ioi hα0 hα1 hm
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hint_comb : ∫ t in Ioi (0 : ℝ), (g₂ t - 2 * g₁ t + g₀ t) =
      (∫ t in Ioi (0 : ℝ), g₂ t) - 2 * (∫ t in Ioi (0 : ℝ), g₁ t) + ∫ t in Ioi (0 : ℝ), g₀ t := by
    have hi12 : IntegrableOn (fun t : ℝ ↦ g₂ t - 2 * g₁ t) (Ioi 0) := hi2.sub (hi1.const_mul 2)
    rw [integral_add hi12 hi0, integral_sub hi2 (hi1.const_mul 2), integral_const_mul]
  have hlin : ksCumulant α m ((n : ℝ) + 2) - 2 * ksCumulant α m ((n : ℝ) + 1) +
      ksCumulant α m (n : ℝ) = ∫ t in Ioi (0 : ℝ), (g₂ t - 2 * g₁ t + g₀ t) := by
    dsimp [ksCumulant, g₀, g₁, g₂]; linarith [hint_comb]
  rw [hlin]; refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  dsimp only [g₀, g₁, g₂, ksCumulantIntegrand, ksLevyDensity, ksSecondDiffKernel]
  let En : ℝ := Real.exp (-(n : ℝ) * (α * m) * t)
  let Eγ : ℝ := Real.exp (-(α * m) * t)
  have he2 : Real.exp (-((n : ℝ) + 2) * (α * m) * t) = En * Eγ ^ 2 := by
    dsimp [En, Eγ]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he1 : Real.exp (-((n : ℝ) + 1) * (α * m) * t) = En * Eγ := by
    dsimp [En, Eγ]; rw [← Real.exp_add]; congr 1; ring
  have hd1 : 1 - Eγ ≠ 0 := (one_sub_exp_pos (by nlinarith [mul_pos hα0 hm] : -(α * m) * t < 0)).ne'
  have hd2 := (one_sub_exp_pos (neg_lt_zero.mpr ht)).ne'
  rw [he2, he1]
  change ((En * Eγ ^ 2 - 1 + ((n : ℝ) + 2) * (α * m) * t) *
        (Eγ * (1 - Real.exp (-(1 - α) * t)) / (t * (1 - Eγ) * (1 - Real.exp (-t)))) -
      2 * ((En * Eγ - 1 + ((n : ℝ) + 1) * (α * m) * t) *
        (Eγ * (1 - Real.exp (-(1 - α) * t)) / (t * (1 - Eγ) * (1 - Real.exp (-t))))) +
      (En - 1 + (n : ℝ) * (α * m) * t) *
        (Eγ * (1 - Real.exp (-(1 - α) * t)) / (t * (1 - Eγ) * (1 - Real.exp (-t))))) =
    En * Eγ * (1 - Eγ) * (1 - Real.exp (-(1 - α) * t)) / (t * (1 - Real.exp (-t)))
  field_simp [ht.ne', hd1, hd2]; ring

private lemma log_ksMoment_second_diff {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    (n : ℕ) :
    Real.log (ksMoment α m (n + 2)) - 2 * Real.log (ksMoment α m (n + 1)) +
        Real.log (ksMoment α m n) = ∫ t in Ioi (0 : ℝ), ksSecondDiffKernel α m n t := by
  set γ : ℝ := α * m
  have hγ : 0 < γ := mul_pos hα0 hm
  have hratio (k : ℕ) : Real.log (ksMoment α m (k + 1)) - Real.log (ksMoment α m k) =
      Real.log ((k : ℝ) + 1) - Real.log (Real.Gamma (((k : ℝ) + 1) * γ + 1) /
        Real.Gamma (((k : ℝ) + 1) * γ + 1 - α)) := by
    have hM0 := ksMoment_pos hα0 hα1.le hm k
    have hz_pos : 0 < ((k : ℝ) + 1) * γ + 1 - α := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hzα_pos : 0 < ((k : ℝ) + 1) * γ + 1 := by linarith
    have hrec : ksMoment α m (k + 1) = ksMoment α m k * (((k : ℝ) + 1) *
        (Real.Gamma (((k : ℝ) + 1) * γ + 1 - α) / Real.Gamma (((k : ℝ) + 1) * γ + 1))) := by
      dsimp [ksMoment]; rw [Nat.factorial_succ, kilbasSaigoCoeff_succ]
      rw [show α * ((k : ℝ) * m + (m - 1)) + 1 = ((k : ℝ) + 1) * γ + 1 - α by dsimp [γ]; ring,
        show α * ((k : ℝ) * m + (m - 1) + 1) + 1 = ((k : ℝ) + 1) * γ + 1 by dsimp [γ]; ring]
      push_cast; ring
    rw [hrec, Real.log_mul hM0.ne' (by positivity), Real.log_mul (by positivity)
      (div_pos (Real.Gamma_pos_of_pos hz_pos) (Real.Gamma_pos_of_pos hzα_pos)).ne',
      Real.log_div (Real.Gamma_pos_of_pos hz_pos).ne' (Real.Gamma_pos_of_pos hzα_pos).ne',
      Real.log_div (Real.Gamma_pos_of_pos hzα_pos).ne' (Real.Gamma_pos_of_pos hz_pos).ne']; ring
  rw [show Real.log (ksMoment α m (n + 2)) - 2 * Real.log (ksMoment α m (n + 1)) +
      Real.log (ksMoment α m n) =
      (Real.log (ksMoment α m (n + 2)) - Real.log (ksMoment α m (n + 1))) -
        (Real.log (ksMoment α m (n + 1)) - Real.log (ksMoment α m n)) by ring,
    hratio (n + 1), hratio n]; push_cast
  let z₁ : ℝ := ((n : ℝ) + 1) * γ + 1 - α
  let z₂ : ℝ := ((n : ℝ) + 2) * γ + 1 - α
  have hz₁ : 0 < z₁ := by dsimp [z₁]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hz₂ : z₁ < z₂ := by dsimp [z₁, z₂]; linarith
  obtain ⟨hfrul_int, hfrul_val⟩ := frullani_exp_Ioi (mul_pos (by positivity : 0 < (n : ℝ) + 1) hγ)
    (by nlinarith : ((n : ℝ) + 1) * γ < ((n : ℝ) + 2) * γ)
  rw [mul_div_mul_right _ _ hγ.ne'] at hfrul_val
  have halg : (Real.log ((n : ℝ) + 1 + 1) - Real.log (Real.Gamma (((n : ℝ) + 1 + 1) * γ + 1) /
        Real.Gamma (((n : ℝ) + 1 + 1) * γ + 1 - α))) -
      (Real.log ((n : ℝ) + 1) - Real.log (Real.Gamma (((n : ℝ) + 1) * γ + 1) /
        Real.Gamma (((n : ℝ) + 1) * γ + 1 - α))) =
      Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) -
        (Real.log (Real.Gamma (z₂ + α) / Real.Gamma z₂) -
          Real.log (Real.Gamma (z₁ + α) / Real.Gamma z₁)) := by
    have hdiv : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) =
        Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1) := by
      rw [Real.log_div (by positivity) (by positivity), show (n : ℝ) + 2 = (n : ℝ) + 1 + 1 by ring]
    rw [hdiv, show z₁ + α = ((n : ℝ) + 1) * γ + 1 by dsimp [z₁]; ring,
      show z₂ + α = ((n : ℝ) + 1 + 1) * γ + 1 by dsimp [z₂]; ring,
      show ((n : ℝ) + 1 + 1) * γ + 1 - α = z₂ by dsimp [z₂]; ring]; dsimp [z₁]; ring
  rw [halg, ← hfrul_val, log_Gamma_add_div_Gamma_sub_eq_integral hz₁ hz₂ hα0,
    ← integral_sub hfrul_int (integrableOn_exp_sub_mul_one_sub_div_Ioi hz₁ hz₂ hα0)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  let En : ℝ := Real.exp (-(((n : ℝ) + 1) * γ) * t)
  let Eγ : ℝ := Real.exp (-γ * t)
  let E1α : ℝ := Real.exp (-(1 - α) * t)
  let Eα : ℝ := Real.exp (-α * t)
  let E1 : ℝ := Real.exp (-t)
  have hd : 1 - E1 ≠ 0 := (one_sub_exp_pos (neg_lt_zero.mpr ht)).ne'
  have he_b : Real.exp (-(((n : ℝ) + 2) * γ) * t) = En * Eγ := by
    dsimp [En, Eγ]; rw [← Real.exp_add]; congr 1; ring
  have he_z1 : Real.exp (-z₁ * t) = En * E1α := by
    dsimp [En, E1α]; rw [← Real.exp_add]; congr 1; dsimp [z₁]; ring
  have he_z2 : Real.exp (-z₂ * t) = En * Eγ * E1α := by
    dsimp [En, Eγ, E1α]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [z₂]; ring
  have he_α : E1α * Eα = E1 := by dsimp [E1α, Eα, E1]; rw [← Real.exp_add]; congr 1; ring
  have hrhs_eq : ksSecondDiffKernel α m n t = En * (1 - Eγ) * (1 - E1α) / (t * (1 - E1)) := by
    dsimp [ksSecondDiffKernel, En, Eγ, E1α, E1, γ]
    rw [show -((n : ℝ) + 1) * (α * m) * t = -(((n : ℝ) + 1) * (α * m)) * t by ring]
  rw [hrhs_eq]; change (En - Real.exp (-(((n : ℝ) + 2) * γ) * t)) / t -
      (Real.exp (-z₁ * t) - Real.exp (-z₂ * t)) * (1 - Eα) / (t * (1 - E1)) =
    En * (1 - Eγ) * (1 - E1α) / (t * (1 - E1))
  rw [he_b, he_z1, he_z2]; field_simp [ht.ne', hd]; linear_combination En * (1 - Eγ) * he_α

private lemma exp_ksCumulant_nat_eq {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    (n : ℕ) : Real.exp (ksCumulant α m (n : ℝ)) = ksMoment α m n := by
  have heq_pair : ∀ k : ℕ, ksCumulant α m (k : ℝ) = Real.log (ksMoment α m k) ∧
      ksCumulant α m (((k + 1 : ℕ) : ℝ)) = Real.log (ksMoment α m (k + 1)) := fun k ↦ by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, ksCumulant, ksDrift, ksCumulantIntegrand,
        neg_zero, zero_mul, Real.exp_zero, sub_self, add_zero, integral_zero, one_mul,
        sub_add_cancel, ksMoment, Nat.factorial_zero, kilbasSaigoCoeff_zero, mul_one,
        Real.log_one, and_self]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.cast_add_one] at ih
      rw [show ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 by push_cast; ring]
      linarith [ksCumulant_second_diff hα0 hα1 hm k, log_ksMoment_second_diff hα0 hα1 hm k,
        ih.1, ih.2]
  rw [(heq_pair n).1, Real.exp_log (ksMoment_pos hα0 hα1.le hm n)]

/-! ### Truncated Compound Poisson Approximants and Pointwise Laplace Convergence -/

private def ksLevyMeasure (α m : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (ksLevyDensity α m t)

private lemma ksLevyMeasure_Ici_pos_and_ne_top {α m ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hε : 0 < ε) :
    ksLevyMeasure α m (Ici ε) ≠ 0 ∧ ksLevyMeasure α m (Ici ε) ≠ (⊤ : ℝ≥0∞) ∧
      (ksLevyMeasure α m).real (Ici ε) = ∫ t in Ici ε, ksLevyDensity α m t := by
  have hint := integrableOn_ksLevyDensity_Ici hα0 hα1 hm hε
  have hnn : 0 ≤ᵐ[volume.restrict (Ici ε)] ksLevyDensity α m :=
    (ae_restrict_mem measurableSet_Ici).mono fun t (ht : ε ≤ t) ↦
      (ksLevyDensity_pos hα0 hα1 hm (hε.trans_le ht)).le
  have hmeas_eq : ksLevyMeasure α m (Ici ε) = ENNReal.ofReal (∫ t in Ici ε, ksLevyDensity α m t) :=
    (withDensity_apply _ measurableSet_Ici).trans
      (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
  have hint_pos : 0 < ∫ t in Ici ε, ksLevyDensity α m t := by
    have hγ : 0 < α * m := mul_pos hα0 hm
    let c : ℝ := Real.exp (-(α * m) * (ε + 1)) * (1 - Real.exp (-(1 - α) * ε)) / (ε + 1)
    have hnε := one_sub_exp_pos (by nlinarith : -(1 - α) * ε < 0)
    have hlow : ∀ t ∈ Ioc ε (ε + 1), c ≤ ksLevyDensity α m t := fun t ht ↦ by
      have ht0 : 0 < t := hε.trans ht.1
      have hd1 := one_sub_exp_pos (by nlinarith : -(α * m) * t < 0)
      have hd2 := one_sub_exp_pos (neg_lt_zero.mpr ht0)
      have hn1 := one_sub_exp_pos (by nlinarith : -(1 - α) * t < 0)
      have hprod1 : (1 - Real.exp (-(α * m) * t)) * (1 - Real.exp (-t)) ≤ 1 :=
        (mul_le_of_le_one_right hd1.le (by linarith [Real.exp_pos (-t)])).trans
          (by linarith [Real.exp_pos (-(α * m) * t)])
      have hnum_ge := mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.2] :
          -(α * m) * (ε + 1) ≤ -(α * m) * t))
        (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [ht.1] :
          -(1 - α) * t ≤ -(1 - α) * ε)) 1) hnε.le (Real.exp_nonneg _)
      dsimp [c, ksLevyDensity]
      exact div_le_div₀ (mul_nonneg (Real.exp_nonneg _) hn1.le) hnum_ge (by positivity)
        (by nlinarith [ht.2])
    have hsub : Ioc ε (ε + 1) ⊆ Ici ε := fun _ ht ↦ ht.1.le
    calc 0 < c := by dsimp [c]; positivity
      _ = ∫ _ in Ioc ε (ε + 1), c := by simp [Real.volume_real_Ioc_of_le (by linarith : ε ≤ ε + 1)]
      _ ≤ ∫ t in Ioc ε (ε + 1), ksLevyDensity α m t :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hint.mono_set hsub) measurableSet_Ioc hlow
      _ ≤ ∫ t in Ici ε, ksLevyDensity α m t := setIntegral_mono_set hint hnn hsub.eventuallySubset
  exact ⟨hmeas_eq ▸ ENNReal.ofReal_ne_zero_iff.mpr hint_pos, hmeas_eq ▸ ENNReal.ofReal_ne_top,
    by rw [measureReal_def, hmeas_eq, ENNReal.toReal_ofReal hint_pos.le]⟩

private def ksCompoundLaw (α m ε : ℝ) : Measure ℝ :=
  TauCeti.Probability.compoundPoissonMeasure
    (ksLevyMeasure α m (Ici ε)).toNNReal ((ksLevyMeasure α m)[|Ici ε])

private def ksMapFun (α m ε y : ℝ) : ℝ≥0 :=
  Real.toNNReal
    (Real.exp (ksDrift α m + (α * m) * (∫ t in Ici ε, t * ksLevyDensity α m t) - (α * m) * y))

@[fun_prop]
private lemma measurable_ksMapFun (α m ε : ℝ) : Measurable (ksMapFun α m ε) :=
  continuous_real_toNNReal.measurable.comp (by fun_prop)

private lemma coe_ksMapFun (α m ε y : ℝ) :
    (ksMapFun α m ε y : ℝ) =
      Real.exp (ksDrift α m + (α * m) * (∫ t in Ici ε, t * ksLevyDensity α m t) - (α * m) * y) :=
  Real.coe_toNNReal _ (Real.exp_nonneg _)

private def ksApproxMeasure (α m ε : ℝ) : Measure ℝ≥0 :=
  (ksCompoundLaw α m ε).map (ksMapFun α m ε)

private lemma isProbabilityMeasure_ksApproxMeasure {α m ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hε : 0 < ε) : IsProbabilityMeasure (ksApproxMeasure α m ε) := by
  obtain ⟨hs0, hs_top, -⟩ := ksLevyMeasure_Ici_pos_and_ne_top hα0 hα1 hm hε
  have : IsProbabilityMeasure ((ksLevyMeasure α m)[|Ici ε]) :=
    cond_isProbabilityMeasure_of_finite hs0 hs_top
  have : IsProbabilityMeasure (ksCompoundLaw α m ε) := by dsimp [ksCompoundLaw]; infer_instance
  dsimp [ksApproxMeasure]; infer_instance

private lemma ae_pos_ksApproxMeasure (α m ε : ℝ) :
    ∀ᵐ u : ℝ≥0 ∂(ksApproxMeasure α m ε), 0 < (u : ℝ) := by
  rw [ae_iff, show {u : ℝ≥0 | ¬ 0 < (u : ℝ)} = {(0 : ℝ≥0)} by ext u; simp [pos_iff_ne_zero],
    ksApproxMeasure, Measure.map_apply (measurable_ksMapFun α m ε) (measurableSet_singleton 0)]
  convert measure_empty (μ := ksCompoundLaw α m ε)
  ext y; simp [ksMapFun, Real.toNNReal_eq_zero, Real.exp_pos]

private lemma ksApproxMeasure_rpow_moment {α m ε p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hε : 0 < ε) (hp : -(1 / 2 : ℝ) ≤ p) :
    Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ p) (ksApproxMeasure α m ε) ∧
      ∫ u : ℝ≥0, (u : ℝ) ^ p ∂(ksApproxMeasure α m ε) =
        Real.exp (p * ksDrift α m + ∫ t in Ici ε, ksCumulantIntegrand α m p t) ∧
      ∫ u : ℝ≥0, (u : ℝ) ^ p ∂(ksApproxMeasure α m ε) ≤ Real.exp (ksCumulant α m p) := by
  obtain ⟨hs0, hs_top, hs_real⟩ := ksLevyMeasure_Ici_pos_and_ne_top hα0 hα1 hm hε
  have : IsProbabilityMeasure ((ksLevyMeasure α m)[|Ici ε]) :=
    cond_isProbabilityMeasure_of_finite hs0 hs_top
  let f : ℝ →+ ℝ := AddMonoidHom.mulLeft (-(α * m))
  have hf_meas : Measurable f := by dsimp [f]; fun_prop
  have hdens_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (ksLevyDensity α m t) := by fun_prop
  have hdens_lt_top : ∀ᵐ t ∂(volume.restrict (Ici ε)),
      ENNReal.ofReal (ksLevyDensity α m t) < (⊤ : ℝ≥0∞) := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hint_vol := integrableOn_exp_mul_ksLevyDensity_Ici hα0 hα1 hm hε (by linarith : -1 < p)
  have hint_ν : IntegrableOn (fun y : ℝ ↦ Real.exp (p * f y)) (Ici ε) (ksLevyMeasure α m) := by
    rw [IntegrableOn, ksLevyMeasure, restrict_withDensity measurableSet_Ici,
      integrable_withDensity_iff hdens_meas hdens_lt_top]
    refine hint_vol.congr_fun (fun t (ht : ε ≤ t) ↦ ?_) measurableSet_Ici
    dsimp [f]; rw [ENNReal.toReal_ofReal (ksLevyDensity_pos hα0 hα1 hm (hε.trans_le ht)).le,
      show p * (-(α * m) * t) = -p * (α * m) * t by ring]
  have hval_ν : ∫ y in Ici ε, Real.exp (p * f y) ∂(ksLevyMeasure α m) =
      ∫ t in Ici ε, Real.exp (-p * (α * m) * t) * ksLevyDensity α m t := by
    rw [ksLevyMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul hdens_meas hdens_lt_top
      _ measurableSet_Ici]
    refine setIntegral_congr_fun measurableSet_Ici fun t (ht : ε ≤ t) ↦ ?_
    dsimp [f]; rw [ENNReal.toReal_ofReal (ksLevyDensity_pos hα0 hα1 hm (hε.trans_le ht)).le,
      show p * (-(α * m) * t) = -p * (α * m) * t by ring]; ring
  have hcond_int : Integrable (fun y : ℝ ↦ Real.exp (p * f y)) ((ksLevyMeasure α m)[|Ici ε]) := by
    rw [ProbabilityTheory.cond]; exact hint_ν.smul_measure (ENNReal.inv_ne_top.mpr hs0)
  have hS_int := TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure
    (ksLevyMeasure α m (Ici ε)).toNNReal hf_meas hcond_int
  have hmgf := TauCeti.Probability.mgf_compoundPoissonMeasure_cond hf_meas hs_top hint_ν
  let bε : ℝ := ksDrift α m + (α * m) * ∫ t in Ici ε, t * ksLevyDensity α m t
  have hpull (y : ℝ) : (ksMapFun α m ε y : ℝ) ^ p = Real.exp (p * bε) * Real.exp (p * f y) := by
    rw [coe_ksMapFun, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
    dsimp [bε, f]; congr 1; ring
  have hmap_meas := measurable_ksMapFun α m ε
  have hint_σ : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ p) (ksApproxMeasure α m ε) := by
    rw [ksApproxMeasure, integrable_map_measure
      (Measurable.aestronglyMeasurable (by fun_prop)) hmap_meas.aemeasurable]
    exact (hS_int.const_mul (Real.exp (p * bε))).congr (Eventually.of_forall fun y ↦ (hpull y).symm)
  have hval_σ : ∫ u : ℝ≥0, (u : ℝ) ^ p ∂(ksApproxMeasure α m ε) =
      Real.exp (p * ksDrift α m + ∫ t in Ici ε, ksCumulantIntegrand α m p t) := by
    rw [ksApproxMeasure, integral_map hmap_meas.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    simp_rw [hpull]; rw [integral_const_mul]
    change _ * mgf f (ksCompoundLaw α m ε) p = _; dsimp [ksCompoundLaw]
    rw [hmgf, ← Real.exp_add, hval_ν, hs_real]; congr 1
    have hi2 := integrableOn_ksLevyDensity_Ici hα0 hα1 hm hε
    have hi3 := (integrableOn_mul_ksLevyDensity_Ici hα0 hα1 hm hε).const_mul (p * (α * m))
    have h12 : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-p * (α * m) * t) * ksLevyDensity α m t - ksLevyDensity α m t)
        (Ici ε) := hint_vol.sub hi2
    have hcomb : ∫ t in Ici ε, ksCumulantIntegrand α m p t =
        (∫ t in Ici ε, Real.exp (-p * (α * m) * t) * ksLevyDensity α m t) -
          (∫ t in Ici ε, ksLevyDensity α m t) +
          p * (α * m) * ∫ t in Ici ε, t * ksLevyDensity α m t := by
      rw [← integral_const_mul, ← integral_sub hint_vol hi2, ← integral_add h12 hi3]
      exact setIntegral_congr_fun measurableSet_Ici fun _ _ ↦ by dsimp [ksCumulantIntegrand]; ring
    dsimp [bε]; linarith [hcomb]
  refine ⟨hint_σ, hval_σ, hval_σ ▸ Real.exp_le_exp.mpr (add_le_add_right
    (setIntegral_mono_set (integrableOn_ksCumulantIntegrand_Ioi hα0 hα1 hm hp)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ ksCumulantIntegrand_nonneg hα0 hα1 hm ht)
      (Eventually.of_forall (Ici_subset_Ioi.mpr hε))) _)⟩

private lemma ksApproxMeasure_nat_moment {α m ε x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hε : 0 < ε) (n : ℕ) :
    Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ n) (ksApproxMeasure α m ε) ∧
      (|x| ^ n / (n.factorial : ℝ)) * ∫ u : ℝ≥0, (u : ℝ) ^ n ∂(ksApproxMeasure α m ε) ≤
        |kilbasSaigoCoeff α m (m - 1) n| * |x| ^ n := by
  obtain ⟨hi, -, hle⟩ := ksApproxMeasure_rpow_moment hα0 hα1 hm hε
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(1 / 2 : ℝ) ≤ (n : ℝ))
  rw [exp_ksCumulant_nat_eq hα0 hα1 hm n] at hle
  have hle' := (integral_congr_ae
    (Eventually.of_forall fun u : ℝ≥0 ↦ (Real.rpow_natCast (u : ℝ) n).symm)).trans_le hle
  have hc_pos := pos_of_mul_pos_right (ksMoment_pos hα0 hα1.le hm n) (Nat.cast_nonneg _)
  refine ⟨hi.congr (Eventually.of_forall fun u : ℝ≥0 ↦ Real.rpow_natCast (u : ℝ) n),
    (mul_le_mul_of_nonneg_left hle' (by positivity)).trans_eq ?_⟩
  dsimp [ksMoment]; rw [abs_of_pos hc_pos]; field_simp [(Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

private lemma ksApproxMeasure_laplaceTransform_eq_tsum {α m ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hε : 0 < ε) (x : ℝ) :
    TauCeti.laplaceTransform (ksApproxMeasure α m ε) x =
      ∑' n : ℕ, ((-x) ^ n / (n.factorial : ℝ)) *
        ∫ u : ℝ≥0, (u : ℝ) ^ n ∂(ksApproxMeasure α m ε) := by
  let σ := ksApproxMeasure α m ε
  let h : ℕ → ℝ≥0 → ℝ := fun n u ↦ ((-x * (u : ℝ)) ^ n) / (n.factorial : ℝ)
  have hh_meas (n : ℕ) : AEStronglyMeasurable (h n) σ :=
    Measurable.aestronglyMeasurable (by dsimp [h]; fun_prop)
  have hh_enorm : (∑' n : ℕ, ∫⁻ u : ℝ≥0, ‖h n u‖ₑ ∂σ) ≠ ⊤ := by
    have hle_term (n : ℕ) : (∫⁻ u : ℝ≥0, ‖h n u‖ₑ ∂σ) ≤
        ENNReal.ofReal (|kilbasSaigoCoeff α m (m - 1) n| * |x| ^ n) := by
      obtain ⟨hm_int, hm_le⟩ := ksApproxMeasure_nat_moment (x := x) hα0 hα1 hm hε n
      have hnorm_eq (u : ℝ≥0) : ‖h n u‖ₑ =
          ENNReal.ofReal ((|x| ^ n / (n.factorial : ℝ)) * (u : ℝ) ^ n) := by
        rw [← ofReal_norm, Real.norm_eq_abs]; dsimp [h]
        have hf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
        rw [abs_div, abs_pow, abs_mul, abs_neg, abs_of_nonneg u.coe_nonneg, abs_of_pos hf_pos,
          mul_pow, div_mul_eq_mul_div]
      simp_rw [hnorm_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal (hm_int.const_mul _)
        (Eventually.of_forall fun _ ↦ by positivity), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal hm_le
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_term)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_abs_kilbasSaigoCoeff_mul_pow hα0 hm (m - 1) (abs_nonneg x))]
    exact ENNReal.ofReal_ne_top
  have hpoint (u : ℝ≥0) : (∑' n : ℕ, h n u) = Real.exp (-(x * (u : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; congr 1; ext n; dsimp [h]; rw [neg_mul]
  rw [TauCeti.laplaceTransform_apply]; simp_rw [← hpoint]; rw [integral_tsum hh_meas hh_enorm]
  congr 1; ext n
  simp_rw [show ∀ u : ℝ≥0, h n u = ((-x) ^ n / (n.factorial : ℝ)) * (u : ℝ) ^ n from
    fun _ ↦ by dsimp [h]; rw [mul_pow, div_mul_eq_mul_div]]
  exact integral_const_mul _ _

private lemma tendsto_ksApproxMeasure_laplaceTransform {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (x : ℝ) :
    Tendsto (fun k : ℕ ↦ TauCeti.laplaceTransform (ksApproxMeasure α m (1 / ((k : ℝ) + 1))) x)
      atTop (𝓝 (kilbasSaigo α m (m - 1) (-x))) := by
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hmom_lim (n : ℕ) :
      Tendsto (fun k : ℕ ↦ ∫ u : ℝ≥0, (u : ℝ) ^ n ∂(ksApproxMeasure α m (ε k)))
        atTop (𝓝 (ksMoment α m n)) := by
    have hn : -(1 / 2 : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    let g := ksCumulantIntegrand α m (n : ℝ)
    have hset_lim : Tendsto (fun k : ℕ ↦ ∫ t in Ici (ε k), g t) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
      let μ := volume.restrict (Ioi (0 : ℝ))
      simp_rw [show ∀ k : ℕ, (∫ t in Ici (ε k), g t) = ∫ t, (Ici (ε k)).indicator g t ∂μ from
        fun k ↦ by rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict
          measurableSet_Ici, inter_eq_self_of_subset_left (Ici_subset_Ioi.mpr (hε_pos k))]]
      refine tendsto_integral_of_dominated_convergence (bound := g)
        (fun _ ↦ (Measurable.aestronglyMeasurable (by dsimp [g]; fun_prop)).indicator
          measurableSet_Ici) (integrableOn_ksCumulantIntegrand_Ioi hα0 hα1 hm hn) (fun k ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hgnn := ksCumulantIntegrand_nonneg (s := (n : ℝ)) hα0 hα1 hm ht
        by_cases hmem : t ∈ Ici (ε k) <;> simp [g, hmem, abs_of_nonneg hgnn, hgnn]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        refine tendsto_const_nhds.congr' ?_
        have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [hε_lim.eventually (eventually_lt_nhds ht)] with k hk
        simp [mem_Ici.mpr hk.le]
    have hexp_lim : Tendsto
        (fun k : ℕ ↦ Real.exp ((n : ℝ) * ksDrift α m + ∫ t in Ici (ε k), g t))
        atTop (𝓝 (Real.exp (ksCumulant α m (n : ℝ)))) :=
      (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds).add hset_lim)
    rw [exp_ksCumulant_nat_eq hα0 hα1 hm n] at hexp_lim
    exact hexp_lim.congr fun k ↦ by
      rw [← (ksApproxMeasure_rpow_moment hα0 hα1 hm (hε_pos k) hn).2.1]
      exact integral_congr_ae (Eventually.of_forall fun u : ℝ≥0 ↦ Real.rpow_natCast (u : ℝ) n)
  let F : ℕ → ℕ → ℝ := fun k n ↦
    ((-x) ^ n / (n.factorial : ℝ)) * ∫ u : ℝ≥0, (u : ℝ) ^ n ∂(ksApproxMeasure α m (ε k))
  have hF_lim (n : ℕ) : Tendsto (fun k : ℕ ↦ F k n) atTop
      (𝓝 (kilbasSaigoCoeff α m (m - 1) n * (-x) ^ n)) := by
    have h1 := (hmom_lim n).const_mul ((-x) ^ n / (n.factorial : ℝ))
    rwa [show ((-x) ^ n / (n.factorial : ℝ)) * ksMoment α m n =
      kilbasSaigoCoeff α m (m - 1) n * (-x) ^ n by
        dsimp [ksMoment]; field_simp [(Nat.cast_ne_zero.mpr n.factorial_ne_zero)]] at h1
  have hF_bound (k n : ℕ) : ‖F k n‖ ≤ |kilbasSaigoCoeff α m (m - 1) n| * |x| ^ n := by
    have hf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    rw [Real.norm_eq_abs]; dsimp [F]; rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hf_pos,
      abs_of_nonneg (integral_nonneg fun u ↦ pow_nonneg u.coe_nonneg n)]
    exact (ksApproxMeasure_nat_moment (x := x) hα0 hα1 hm (hε_pos k) n).2
  have hdct := tendsto_tsum_of_dominated_convergence
    (summable_abs_kilbasSaigoCoeff_mul_pow hα0 hm (m - 1) (abs_nonneg x)) hF_lim
    (Eventually.of_forall hF_bound)
  rw [(hasSum_kilbasSaigo hα0 hm (m - 1) (-x)).tsum_eq] at hdct
  exact hdct.congr fun k ↦ (ksApproxMeasure_laplaceTransform_eq_tsum hα0 hα1 hm (hε_pos k) x).symm

/-! ### Complete Monotonicity, Moments, Positivity, and Decay of $E_{\alpha, m, m-1}(-x)$ -/

private lemma iteratedDeriv_kilbasSaigo_zero {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ)
    (n : ℕ) :
    iteratedDeriv n (kilbasSaigo α m l) 0 = (n.factorial : ℝ) * kilbasSaigoCoeff α m l n := by
  rw [← (hasSum_iteratedDeriv_kilbasSaigo hα hm l n 0).tsum_eq,
    tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp

private lemma iteratedDerivWithin_kilbasSaigo_neg_Ici {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (l : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    iteratedDerivWithin n (fun y : ℝ ↦ kilbasSaigo α m l (-y)) (Ici 0) x =
      iteratedDeriv n (fun y : ℝ ↦ kilbasSaigo α m l (-y)) x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (((contDiff_kilbasSaigo hα hm l).comp contDiff_neg).contDiffAt.of_le (by simp)) (mem_Ici.mpr hx)

/-- **Complete monotonicity of $x \mapsto E_{\alpha, m, m-1}(-x)$** on $[0, \infty)$ for
$0 < \alpha \le 1$ and $m > 0$ (Boudabsa–Simon–Vallois 2020; Boudabsa–Simon 2021). -/
theorem isCompletelyMonotone_kilbasSaigo_neg {α m : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hm : 0 < m) :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ kilbasSaigo α m (m - 1) (-x)) := by
  rcases hα1.lt_or_eq with hlt | rfl
  · let g : ℝ → ℝ := fun x ↦ kilbasSaigo α m (m - 1) (-x)
    have hcm_open : TauCeti.IsCompletelyMonotoneOnIoi g := by
      refine TauCeti.isCompletelyMonotoneOnIoi_of_tendsto
        (F := fun k : ℕ ↦ TauCeti.laplaceTransform (ksApproxMeasure α m (1 / ((k : ℝ) + 1))))
        (Eventually.of_forall fun k ↦ ?_)
        fun u _ ↦ tendsto_ksApproxMeasure_laplaceTransform hα0 hlt hm u
      have : IsProbabilityMeasure (ksApproxMeasure α m (1 / ((k : ℝ) + 1))) :=
        isProbabilityMeasure_ksApproxMeasure hα0 hlt hm (by positivity)
      exact (TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform
        _).isCompletelyMonotoneOnIoi
    have hg_smooth : ContDiff ℝ ∞ g := (contDiff_kilbasSaigo hα0 hm (m - 1)).comp contDiff_neg
    rw [TauCeti.isCompletelyMonotone_iff_completelyMonotoneOn]
    refine TauCeti.CompletelyMonotoneOn.of_contDiff hg_smooth fun n x hx ↦ ?_
    rcases (mem_Ici.mp hx).lt_or_eq with hx_pos | rfl
    · exact hcm_open.neg_one_pow_mul_iteratedDeriv_nonneg n hx_pos
    · have hcont : Continuous fun y : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n g y :=
        continuous_const.mul (hg_smooth.continuous_iteratedDeriv n (by simp))
      exact ge_of_tendsto ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
        (eventually_mem_nhdsWithin.mono fun _ hy ↦
          hcm_open.neg_one_pow_mul_iteratedDeriv_nonneg n hy)
  · refine (TauCeti.isCompletelyMonotone_exp_neg_mul (x := m⁻¹) (inv_nonneg.mpr hm.le)).congr
      fun x _ ↦ by rw [kilbasSaigo_one_self_sub_one hm (-x)]; congr 1; ring

/-- Alternating iterated derivatives of $x \mapsto E_{\alpha, m, m-1}(-x)$ are nonnegative on
$[0, \infty)$ for $0 < \alpha \le 1$ and $m > 0$:
$(-1)^n \frac{\mathrm{d}^n}{\mathrm{d}x^n} E_{\alpha, m, m-1}(-x) \ge 0$. -/
theorem neg_one_pow_mul_iteratedDeriv_kilbasSaigo_neg_nonneg {α m x : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hm : 0 < m) (n : ℕ) (hx : 0 ≤ x) :
    0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun y : ℝ ↦ kilbasSaigo α m (m - 1) (-y)) x := by
  rw [← iteratedDerivWithin_kilbasSaigo_neg_Ici hα0 hm (m - 1) n hx]
  exact (isCompletelyMonotone_kilbasSaigo_neg hα0 hα1 hm).neg_one_pow_mul_iteratedDerivWithin_nonneg
    n hx

/-- All iterated derivatives of $E_{\alpha, m, m-1}$ are nonnegative on $(-\infty, 0]$ when
$0 < \alpha \le 1$ and $m > 0$: $E_{\alpha, m, m-1}^{(n)}(-x) \ge 0$ for all $n \in \mathbb{N}$
and $x \ge 0$. -/
theorem iteratedDeriv_kilbasSaigo_neg_nonneg {α m x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hm : 0 < m) (n : ℕ) (hx : 0 ≤ x) :
    0 ≤ iteratedDeriv n (kilbasSaigo α m (m - 1)) (-x) := by
  have h := neg_one_pow_mul_iteratedDeriv_kilbasSaigo_neg_nonneg hα0 hα1 hm n hx
  rwa [iteratedDeriv_comp_neg, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul] at h

/-- **Hausdorff–Bernstein–Widder probability representation and factorial moments of
$E_{\alpha, m, m-1}(-x)$.** For $0 < \alpha \le 1$ and $m > 0$, there exists a Borel probability
measure $\sigma$ on $[0, \infty)$ with finite moments of all orders satisfying
$\int_0^\infty u^n\,\mathrm{d}\sigma(u) = n!\, c_n(\alpha, m, m-1)$ for all $n \in \mathbb{N}$
and $E_{\alpha, m, m-1}(-x) = \int_0^\infty \mathrm{e}^{-x u}\,\mathrm{d}\sigma(u)$ for all
$x \ge 0$. -/
theorem exists_representsLaplace_kilbasSaigo_neg {α m : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hm : 0 < m) :
    ∃ σ : Measure NNReal, IsProbabilityMeasure σ ∧
      (∀ n : ℕ, Integrable (fun u : NNReal ↦ (u : ℝ) ^ n) σ ∧
        ∫ u : NNReal, (u : ℝ) ^ n ∂σ = (n.factorial : ℝ) * kilbasSaigoCoeff α m (m - 1) n) ∧
      ∀ x : ℝ, 0 ≤ x →
        kilbasSaigo α m (m - 1) (-x) = ∫ u : NNReal, Real.exp (-(x * (u : ℝ))) ∂σ := by
  let g : ℝ → ℝ := fun y ↦ kilbasSaigo α m (m - 1) (-y)
  have hg_cm : TauCeti.IsCompletelyMonotone g := isCompletelyMonotone_kilbasSaigo_neg hα0 hα1 hm
  have hg_ccm : TauCeti.IsContinuousCompletelyMonotoneOnIoi g := .of_isCompletelyMonotone hg_cm
  refine ⟨TauCeti.bernsteinMeasure g,
    TauCeti.isProbabilityMeasure_bernsteinMeasure hg_ccm (by simp [g]), fun n ↦ ?_, fun x hx ↦ ?_⟩
  · refine ⟨hg_cm.integrable_pow_bernsteinMeasure n, ?_⟩
    rw [hg_cm.integral_pow_bernsteinMeasure n,
      iteratedDerivWithin_kilbasSaigo_neg_Ici hα0 hm (m - 1) n le_rfl,
      iteratedDeriv_comp_neg, smul_eq_mul, neg_zero, ← mul_assoc, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_mul, iteratedDeriv_kilbasSaigo_zero hα0 hm (m - 1) n]
  · change g x = _
    rw [← TauCeti.laplaceTransform_bernsteinMeasure hg_ccm hx, TauCeti.laplaceTransform_apply]

/-- Strict positivity $0 < E_{\alpha, m, m-1}(-x)$ for $0 < \alpha \le 1$, $m > 0$, and
$x \ge 0$. -/
theorem kilbasSaigo_neg_pos {α m x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hm : 0 < m) (hx : 0 ≤ x) :
    0 < kilbasSaigo α m (m - 1) (-x) :=
  (TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
    (isCompletelyMonotone_kilbasSaigo_neg hα0 hα1 hm)).pos_of_ne_zero (t₀ := 0) le_rfl (by simp) hx

/-- Upper bound $E_{\alpha, m, m-1}(-x) \le 1$ for $0 < \alpha \le 1$, $m > 0$, and $x \ge 0$. -/
theorem kilbasSaigo_neg_le_one {α m x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hm : 0 < m)
    (hx : 0 ≤ x) : kilbasSaigo α m (m - 1) (-x) ≤ 1 := by
  simpa using (TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
    (isCompletelyMonotone_kilbasSaigo_neg hα0 hα1 hm)).le_apply_zero hx

private lemma exp_neg_mul_le_exp_neg_sqrt_add_rpow {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    Real.exp (-(x * u)) ≤ Real.exp (-Real.sqrt x) + x ^ (-(1 / 4 : ℝ)) * u ^ (-(1 / 2 : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rcases le_or_gt 1 (Real.sqrt x * u) with hge | hlt
  · have hxu : Real.sqrt x ≤ x * u := by
      have hmul := mul_le_mul_of_nonneg_left hge hsqrt_pos.le
      rwa [mul_one, ← mul_assoc, Real.mul_self_sqrt hx.le] at hmul
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxu),
      mul_nonneg (Real.rpow_nonneg hx.le (-(1 / 4 : ℝ))) (Real.rpow_nonneg hu.le (-(1 / 2 : ℝ)))]
  · have hcomb : x ^ (-(1 / 4 : ℝ)) * u ^ (-(1 / 2 : ℝ)) = (Real.sqrt x * u) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow hsqrt_pos.le hu.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
      congr 2; norm_num
    have hone_le : 1 ≤ (Real.sqrt x * u) ^ (-(1 / 2 : ℝ)) := by
      simpa using Real.rpow_le_rpow_of_nonpos (mul_pos hsqrt_pos hu) hlt.le (by norm_num)
    linarith [Real.exp_pos (-Real.sqrt x), hcomb,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hx hu).le)]

/-- Decay $\lim_{x \to \infty} E_{\alpha, m, m-1}(-x) = 0$ for $0 < \alpha \le 1$ and $m > 0$. -/
theorem tendsto_kilbasSaigo_neg_atTop {α m : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hm : 0 < m) :
    Tendsto (fun x : ℝ ↦ kilbasSaigo α m (m - 1) (-x)) atTop (𝓝 0) := by
  rcases hα1.lt_or_eq with hlt | rfl
  · let C : ℝ := Real.exp (ksCumulant α m (-(1 / 2 : ℝ)))
    have hupper (x : ℝ) (hx : 0 < x) :
        kilbasSaigo α m (m - 1) (-x) ≤ Real.exp (-Real.sqrt x) + C * x ^ (-(1 / 4 : ℝ)) := by
      let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      have hε_pos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
      refine le_of_tendsto (tendsto_ksApproxMeasure_laplaceTransform hα0 hlt hm x)
        (Eventually.of_forall fun k ↦ ?_)
      have : IsProbabilityMeasure (ksApproxMeasure α m (ε k)) :=
        isProbabilityMeasure_ksApproxMeasure hα0 hlt hm (hε_pos k)
      obtain ⟨hint_half, -, hle_half⟩ := ksApproxMeasure_rpow_moment hα0 hlt hm (hε_pos k)
        (le_refl (-(1 / 2 : ℝ)))
      rw [TauCeti.laplaceTransform_apply]
      have hle_int := integral_mono_ae
        (g := fun u : ℝ≥0 ↦ Real.exp (-Real.sqrt x) + x ^ (-(1 / 4 : ℝ)) * (u : ℝ) ^ (-(1 / 2 : ℝ)))
        (TauCeti.integrable_exp_neg_mul _ hx.le)
        ((integrable_const _).add (hint_half.const_mul (x ^ (-(1 / 4 : ℝ)))))
        ((ae_pos_ksApproxMeasure α m (ε k)).mono fun _ hu ↦
          exp_neg_mul_le_exp_neg_sqrt_add_rpow hx hu)
      rw [integral_add (integrable_const _) (hint_half.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul] at hle_int
      exact hle_int.trans (add_le_add_right
        ((mul_le_mul_of_nonneg_left hle_half (Real.rpow_nonneg hx.le _)).trans_eq (mul_comm _ _)) _)
    have hlim_rhs : Tendsto (fun x : ℝ ↦ Real.exp (-Real.sqrt x) + C * x ^ (-(1 / 4 : ℝ)))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ ↦ C * x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
      simpa using (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_sqrt_atTop).add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (eventually_ge_atTop 0 |>.mono fun _ hx ↦ (kilbasSaigo_neg_pos hα0 hα1 hm hx).le)
      (eventually_gt_atTop 0 |>.mono hupper)
  · refine (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (inv_pos.mpr hm))).congr fun x ↦ ?_
    dsimp; rw [kilbasSaigo_one_self_sub_one hm (-x)]; congr 1; ring

/-! ### Witnesses and Parameter Sharpness (`l = m - 1`) -/

/-- Positive specialization witness: $x \mapsto E_{1, 1, 0}(-x) = \mathrm{e}^{-x}$ is completely
monotone on $[0, \infty)$. -/
theorem isCompletelyMonotone_kilbasSaigo_one_one_zero_neg :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ kilbasSaigo 1 1 0 (-x)) := by
  simpa using isCompletelyMonotone_kilbasSaigo_neg zero_lt_one le_rfl zero_lt_one

/-- Sharpness counterexample for $l < m - 1$: $x \mapsto E_{1, 2, 0}(-x)$ is not completely
monotone on $[0, \infty)$, failing Turán–Hankel logarithmic convexity at $0$ since
$f(0) = 1$, $f'(0) = -1$, and $f''(0) = 2/3$. -/
theorem not_isCompletelyMonotone_kilbasSaigo_one_two_zero_neg :
    ¬ TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ kilbasSaigo 1 2 0 (-x)) := by
  intro hf
  let f : ℝ → ℝ := fun x ↦ kilbasSaigo 1 2 0 (-x)
  have hturan := hf.sq_derivWithin_le_mul_iteratedDerivWithin_two (le_rfl : (0 : ℝ) ≤ 0)
  have hd1_eq : derivWithin f (Ici 0) 0 = iteratedDeriv 1 f 0 := by
    rw [← iteratedDerivWithin_one]
    exact iteratedDerivWithin_kilbasSaigo_neg_Ici zero_lt_one zero_lt_two 0 1 le_rfl
  have hd2_eq : iteratedDerivWithin 2 f (Ici 0) 0 = iteratedDeriv 2 f 0 :=
    iteratedDerivWithin_kilbasSaigo_neg_Ici zero_lt_one zero_lt_two 0 2 le_rfl
  have hc1 : kilbasSaigoCoeff 1 2 0 1 = 1 := by
    rw [kilbasSaigoCoeff_succ, kilbasSaigoCoeff_zero]; norm_num [Real.Gamma_one, Real.Gamma_two]
  have hc2 : kilbasSaigoCoeff 1 2 0 2 = 1 / 3 := by
    rw [kilbasSaigoCoeff_succ, hc1]
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hG4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    norm_num [hG3, hG4]
  have hf1 : iteratedDeriv 1 f 0 = -1 := by
    dsimp [f]; rw [iteratedDeriv_comp_neg, smul_eq_mul, neg_zero,
      iteratedDeriv_kilbasSaigo_zero zero_lt_one zero_lt_two 0 1, hc1]; norm_num
  have hf2 : iteratedDeriv 2 f 0 = 2 / 3 := by
    dsimp [f]; rw [iteratedDeriv_comp_neg, smul_eq_mul, neg_zero,
      iteratedDeriv_kilbasSaigo_zero zero_lt_one zero_lt_two 0 2, hc2]; norm_num
  change (derivWithin f (Ici 0) 0) ^ 2 ≤ f 0 * iteratedDerivWithin 2 f (Ici 0) 0 at hturan
  rw [hd1_eq, hd2_eq, show f 0 = 1 by simp [f], hf1, hf2] at hturan; norm_num at hturan

end PaperLib.Real
