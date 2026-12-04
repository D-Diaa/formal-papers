module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Pole Integrability and Cubic-Logarithmic Mertens Estimates

This module provides the first two building blocks for Andersson's short-interval $L^1$
asymptotics of $\zeta(1 + i t)$ and $\zeta(1 + i t)^{-1}$:

1. **Pole singularity, extended Lebesgue infimum, and reciprocal integrability**:
   - when $0 \notin [T, T + \delta]$, $t \mapsto \|\zeta(1 + i t)\|$ is continuous and
     interval-integrable on $[T, T + \delta]$;
   - when $0 \in [T, T + \delta]$ ($\delta > 0$), the simple pole at $s = 1$ forces
     $\int_{[T, T + \delta]}^{-} \|\zeta(1 + i t)\|\,dt = \infty$, so the
     $\mathbb{R}_{\ge 0}^\infty$ infimum over all $T \in \mathbb{R}$ projects to the real Bochner
     infimum over $\{T \in \mathbb{R} : 0 \notin [T, T + \delta]\}$;
   - for every $T \in \mathbb{R}$ (even when $0 \in [T, T + \delta]$),
     $t \mapsto \|\zeta(1 + i t)\|^{-1}$ is interval-integrable on $[T, T + \delta]$ because $\{0\}$
     has measure zero and $(s - 1)\zeta(s) \to 1$ implies $\|\zeta(1 + i t)\|^{-1} \to 0$ as
     $t \to 0$.
2. **Cubic-logarithmic Mertens estimates**:
   - combining `Chebyshev.exists_abs_theta_sub_self_le` at $A = 3$ with Abel summation refines
     Mertens's second and third theorems to $O((\log x)^{-3})$ remainders.

## Main declarations

- `RiemannZeta.shortIntervalDirectConst`, `RiemannZeta.shortIntervalRecipConst`,
  `RiemannZeta.shortIntervalDirectConst_pos`, `RiemannZeta.shortIntervalRecipConst_pos`,
  `RiemannZeta.shortIntervalDirectConst_div_recipConst`
- `RiemannZeta.intervalIntegrable_norm_one_add_mul_I`,
  `RiemannZeta.setLIntegral_norm_one_add_mul_I_eq_ofReal`,
  `RiemannZeta.setLIntegral_norm_one_add_mul_I_eq_top`,
  `RiemannZeta.not_intervalIntegrable_norm_one_add_mul_I_zero`,
  `RiemannZeta.iInf_setLIntegral_norm_one_add_mul_I_ne_top`,
  `RiemannZeta.toReal_iInf_setLIntegral_norm_one_add_mul_I`,
  `RiemannZeta.toReal_iInf_setLIntegral_norm_one_add_mul_I_eq_iInf_subtype`,
  `RiemannZeta.intervalIntegrable_inv_norm_one_add_mul_I`,
  `RiemannZeta.integral_inv_norm_one_add_mul_I_pos`
- `EulerProduct.exists_abs_mertensSecondSum_sub_log_log_sub_le_cube`,
  `EulerProduct.exists_abs_log_prod_prime_one_sub_one_div_add_le_cube`
-/

@[expose] public section

open Complex Filter MeasureTheory
open scoped ENNReal Interval Real Topology

namespace RiemannZeta

/-! ### 1. Pole Singularity, Extended Lebesgue Infimum, and Reciprocal Integrability -/

/-- The leading coefficient $e^{-\gamma} \pi^2 / 24$ of the direct short-interval $L^1$ asymptotic
for $\|\zeta(1 + i t)\|$. -/
noncomputable def shortIntervalDirectConst : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant) * Real.pi ^ 2 / 24

/-- Defining equation for `RiemannZeta.shortIntervalDirectConst`. -/
lemma shortIntervalDirectConst_def :
    shortIntervalDirectConst = Real.exp (-Real.eulerMascheroniConstant) * Real.pi ^ 2 / 24 := rfl

/-- The leading coefficient $e^{-\gamma} / 4$ of the reciprocal short-interval $L^1$ asymptotic
for $\|\zeta(1 + i t)\|^{-1}$. -/
noncomputable def shortIntervalRecipConst : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant) / 4

/-- Defining equation for `RiemannZeta.shortIntervalRecipConst`. -/
lemma shortIntervalRecipConst_def :
    shortIntervalRecipConst = Real.exp (-Real.eulerMascheroniConstant) / 4 := rfl

/-- Strict positivity of `RiemannZeta.shortIntervalDirectConst`. -/
theorem shortIntervalDirectConst_pos : 0 < shortIntervalDirectConst := by
  rw [shortIntervalDirectConst_def]
  positivity

/-- Strict positivity of `RiemannZeta.shortIntervalRecipConst`. -/
theorem shortIntervalRecipConst_pos : 0 < shortIntervalRecipConst := by
  rw [shortIntervalRecipConst_def]
  positivity

/-- Exact ratio $\frac{e^{-\gamma}\pi^2/24}{e^{-\gamma}/4} = \frac{\pi^2}{6}$ between the direct
and reciprocal short-interval $L^1$ constants. -/
theorem shortIntervalDirectConst_div_recipConst :
    shortIntervalDirectConst / shortIntervalRecipConst = Real.pi ^ 2 / 6 := by
  rw [shortIntervalDirectConst_def, shortIntervalRecipConst_def]
  have hexp : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp]
  ring

private lemma one_add_mul_I_ne_one {t : ℝ} (ht : t ≠ 0) : (1 : ℂ) + (t : ℂ) * I ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
    add_zero, zero_add] at him
  exact ht him

private lemma continuousAt_riemannZeta_one_add_mul_I {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt (fun u : ℝ ↦ riemannZeta (1 + (u : ℂ) * I)) t := by
  have hdiff : DifferentiableAt ℂ riemannZeta (1 + (t : ℂ) * I) :=
    differentiableAt_riemannZeta (one_add_mul_I_ne_one ht)
  have hpath : Continuous (fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * I) := by fun_prop
  exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * I)
    hdiff.continuousAt (hpath.continuousAt (x := t))

private lemma continuousOn_norm_one_add_mul_I_compl_zero :
    ContinuousOn (fun t : ℝ ↦ ‖riemannZeta (1 + (t : ℂ) * I)‖) ({0}ᶜ : Set ℝ) := fun _ ht ↦
  (continuousAt_riemannZeta_one_add_mul_I (by simpa using ht)).norm.continuousWithinAt

/-- Whenever $0 \notin [T, T + \delta]$ ($\delta > 0$), $t \mapsto \|\zeta(1 + i t)\|$ is
interval-integrable on $[T, T + \delta]$. -/
theorem intervalIntegrable_norm_one_add_mul_I {T δ : ℝ} (hδ : 0 < δ)
    (h0 : (0 : ℝ) ∉ Set.Icc T (T + δ)) :
    IntervalIntegrable (fun t : ℝ ↦ ‖riemannZeta (1 + (t : ℂ) * I)‖) volume T (T + δ) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by linarith)]
  exact continuousOn_norm_one_add_mul_I_compl_zero.mono fun t ht htz ↦ h0 (htz ▸ ht)

/-- When $0 \notin [T, T + \delta]$ ($\delta > 0$), the extended Lebesgue integral on
$[T, T + \delta]$ equals `ENNReal.ofReal` of the Bochner interval integral. -/
theorem setLIntegral_norm_one_add_mul_I_eq_ofReal {T δ : ℝ} (hδ : 0 < δ)
    (h0 : (0 : ℝ) ∉ Set.Icc T (T + δ)) :
    (∫⁻ t in Set.Icc T (T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ₑ) =
      ENNReal.ofReal (∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖) := by
  have hle : T ≤ T + δ := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖riemannZeta (1 + (t : ℂ) * I)‖) (Set.Icc T (T + δ)) :=
    continuousOn_norm_one_add_mul_I_compl_zero.mono fun t ht htz ↦ h0 (htz ▸ ht)
  have hint : IntegrableOn (fun t : ℝ ↦ ‖riemannZeta (1 + (t : ℂ) * I)‖) (Set.Icc T (T + δ)) :=
    hcont.integrableOn_Icc
  rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact lintegral_congr_ae (Eventually.of_forall fun t ↦ (ofReal_norm _).symm)

private lemma tendsto_abs_mul_norm_one_add_mul_I :
    Tendsto (fun t : ℝ ↦ |t| * ‖riemannZeta (1 + (t : ℂ) * I)‖) (𝓝[≠] 0) (𝓝 1) := by
  have hpath : Tendsto (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) := by fun_prop
      have h0 := hc.tendsto 0
      simp only [ofReal_zero, zero_mul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact one_add_mul_I_ne_one ht
  have hres := (riemannZeta_residue_one.comp hpath).norm
  rw [norm_one] at hres
  refine hres.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  dsimp only [Function.comp_apply]
  rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]

private lemma setLIntegral_inv_Ioc_zero_eq_top {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Set.Ioc (0 : ℝ) r, ENNReal.ofReal ((2 * t)⁻¹)) = ⊤ := by
  by_contra hne
  set M : ℝ := (∫⁻ t in Set.Ioc (0 : ℝ) r, ENNReal.ofReal ((2 * t)⁻¹)).toReal
  set ε : ℝ := min (r / 2) (r * Real.exp (-(2 * (M + 1))))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmono : (∫⁻ t in Set.Ioc ε r, ENNReal.ofReal ((2 * t)⁻¹)) ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) r, ENNReal.ofReal ((2 * t)⁻¹) :=
    lintegral_mono_set (Set.Ioc_subset_Ioc_left hε_pos.le)
  have hcont : ContinuousOn (fun t : ℝ ↦ (2 * t)⁻¹) (Set.Icc ε r) :=
    (continuousOn_const.mul continuousOn_id).inv₀ fun t ht ↦ by
      dsimp only [Pi.mul_apply, id_eq]; linarith [ht.1]
  have hint_eq : (∫⁻ t in Set.Ioc ε r, ENNReal.ofReal ((2 * t)⁻¹)) =
      ENNReal.ofReal (∫ t in ε..r, (2 * t)⁻¹) := by
    rw [intervalIntegral.integral_of_le hε_lt.le, ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := hε_pos.trans ht.1
    positivity
  have hval : ∫ t in ε..r, (2 * t)⁻¹ = (Real.log r - Real.log ε) / 2 := by
    have hd : ∀ t ∈ Set.uIcc ε r, HasDerivAt (fun u : ℝ ↦ Real.log u / 2) ((2 * t)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hε_lt.le] at ht
      have ht0 : 0 < t := hε_pos.trans_le ht.1
      refine ((Real.hasDerivAt_log ht0.ne').div_const 2).congr_deriv ?_
      field_simp [ht0.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable_of_Icc hε_lt.le)]
    ring
  rw [hint_eq, hval] at hmono
  have hle_M : (Real.log r - Real.log ε) / 2 ≤ M := by
    have hnn : 0 ≤ (Real.log r - Real.log ε) / 2 :=
      div_nonneg (sub_nonneg.mpr (Real.log_le_log hε_pos hε_lt.le)) zero_le_two
    have := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne).mpr hmono
    rwa [ENNReal.toReal_ofReal hnn] at this
  have hlog_le : Real.log ε ≤ Real.log r - 2 * (M + 1) := by
    calc Real.log ε ≤ Real.log (r * Real.exp (-(2 * (M + 1)))) :=
          Real.log_le_log hε_pos (min_le_right _ _)
      _ = Real.log r + Real.log (Real.exp (-(2 * (M + 1)))) :=
          Real.log_mul hr.ne' (Real.exp_pos _).ne'
      _ = Real.log r - 2 * (M + 1) := by rw [Real.log_exp]; ring
  linarith

private lemma setLIntegral_inv_Ico_neg_eq_top {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Set.Ico (-r) (0 : ℝ), ENNReal.ofReal ((2 * |t|)⁻¹)) = ⊤ := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun t : ℝ ↦ ENNReal.ofReal ((2 * |t|)⁻¹))
    (Set.Ico (-r) 0)
  have hpre : (Neg.neg ⁻¹' Set.Ico (-r) (0 : ℝ)) = Set.Ioc 0 r := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]; constructor <;>
      (intro h; constructor <;> linarith [h.1, h.2])
  rw [← hmp, hpre, ← setLIntegral_inv_Ioc_zero_eq_top hr]
  exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [abs_of_pos ht.1]

/-- Whenever $0 \in [T, T + \delta]$ ($\delta > 0$), the simple pole at $s = 1$ forces
$\int_{[T, T + \delta]}^{-} \|\zeta(1 + i t)\|\,dt = \infty$. -/
theorem setLIntegral_norm_one_add_mul_I_eq_top {T δ : ℝ} (hδ : 0 < δ)
    (h0 : (0 : ℝ) ∈ Set.Icc T (T + δ)) :
    (∫⁻ t in Set.Icc T (T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ₑ) = ⊤ := by
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, (1 / 2 : ℝ) < |t| * ‖riemannZeta (1 + (t : ℂ) * I)‖ :=
    tendsto_abs_mul_norm_one_add_mul_I.eventually (lt_mem_nhds (by norm_num))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁, hball⟩ := hev
  set r : ℝ := min (r₁ / 2) (δ / 3)
  have hr_pos : 0 < r := by positivity
  have hr_lt_r₁ : r < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hbound : ∀ t : ℝ, t ≠ 0 → |t| ≤ r →
      ENNReal.ofReal ((2 * |t|)⁻¹) ≤ ‖riemannZeta (1 + (t : ℂ) * I)‖ₑ := by
    intro t ht0 htr
    have hlt : dist t 0 < r₁ := by simpa [Real.dist_eq] using htr.trans_lt hr_lt_r₁
    have hgt := hball hlt ht0
    have habs_pos : 0 < |t| := abs_pos.mpr ht0
    have hle : (2 * |t|)⁻¹ ≤ ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      linarith
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hle
  rcases h0 with ⟨hT0, h0Tδ⟩
  by_cases hright : r ≤ T + δ
  · have hsub : Set.Ioc 0 r ⊆ Set.Icc T (T + δ) :=
      fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans hright⟩
    rw [← top_le_iff, ← setLIntegral_inv_Ioc_zero_eq_top hr_pos]
    refine (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_).trans (lintegral_mono_set hsub)
    have h := hbound t ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2)
    rwa [abs_of_pos ht.1] at h
  · push Not at hright
    have hleft : T ≤ -r := by
      have : r ≤ δ / 3 := min_le_right _ _
      linarith
    have hsub : Set.Ico (-r) 0 ⊆ Set.Icc T (T + δ) := fun t ht ↦
      ⟨hleft.trans ht.1, by linarith [ht.2]⟩
    rw [← top_le_iff, ← setLIntegral_inv_Ico_neg_eq_top hr_pos]
    refine (setLIntegral_mono' measurableSet_Ico fun t ht ↦ ?_).trans (lintegral_mono_set hsub)
    exact hbound t ht.2.ne (by rw [abs_of_neg ht.2]; linarith [ht.1])

/-- At $T = 0$, $t \mapsto \|\zeta(1 + i t)\|$ is not interval-integrable on $[0, \delta]$ for any
$\delta > 0$. -/
theorem not_intervalIntegrable_norm_one_add_mul_I_zero {δ : ℝ} (hδ : 0 < δ) :
    ¬ IntervalIntegrable (fun t : ℝ ↦ ‖riemannZeta (1 + (t : ℂ) * I)‖) volume 0 δ := by
  intro hint
  have hint_Icc : IntegrableOn (fun t : ℝ ↦ ‖riemannZeta (1 + (t : ℂ) * I)‖) (Set.Icc 0 δ) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp hint
  have hlt : (∫⁻ t in Set.Icc (0 : ℝ) (0 + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ₑ) < ⊤ := by
    have hfin := hint_Icc.2
    rw [HasFiniteIntegral] at hfin
    simpa [zero_add] using hfin
  have htop := setLIntegral_norm_one_add_mul_I_eq_top hδ (T := 0) ⟨le_rfl, by linarith⟩
  exact hlt.ne htop

/-- For every $\delta > 0$, the extended Lebesgue short-interval infimum over all $T \in \mathbb{R}$
is finite. -/
theorem iInf_setLIntegral_norm_one_add_mul_I_ne_top {δ : ℝ} (hδ : 0 < δ) :
    (⨅ T : ℝ, ∫⁻ t in Set.Icc T (T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ₑ) ≠ ⊤ := by
  have h0 : (0 : ℝ) ∉ Set.Icc (1 : ℝ) (1 + δ) := fun h ↦ by linarith [h.1]
  have hle : (⨅ T : ℝ, ∫⁻ t in Set.Icc T (T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ₑ) ≤
      ∫⁻ t in Set.Icc (1 : ℝ) (1 + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ₑ := iInf_le _ 1
  rw [setLIntegral_norm_one_add_mul_I_eq_ofReal hδ h0] at hle
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- For every $\delta > 0$, projecting the extended Lebesgue infimum over all $T \in \mathbb{R}$ to
$\mathbb{R}$ yields the Bochner interval-integral infimum `sInf` over
$\{T \in \mathbb{R} : 0 \notin [T, T + \delta]\}$ (alongside its subtype `⨅` form). -/
theorem toReal_iInf_setLIntegral_norm_one_add_mul_I {δ : ℝ} (hδ : 0 < δ) :
    (⨅ T : ℝ, ∫⁻ t in Set.Icc T (T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ₑ).toReal =
      sInf ((fun T : ℝ ↦ ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖) ''
        {T : ℝ | (0 : ℝ) ∉ Set.Icc T (T + δ)}) := by
  set S : Set ℝ := {T : ℝ | (0 : ℝ) ∉ Set.Icc T (T + δ)}
  have h1S : (1 : ℝ) ∈ S := fun h ↦ by linarith [h.1]
  have hneS : S.Nonempty := ⟨1, h1S⟩
  set f : ℝ → ℝ := fun T ↦ ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖
  have hnn : ∀ T ∈ S, 0 ≤ f T := fun T _ ↦
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  have hbdd : BddBelow (f '' S) := ⟨0, by rintro _ ⟨T, hT, rfl⟩; exact hnn T hT⟩
  have heq_enn : (⨅ T : ℝ, ∫⁻ t in Set.Icc T (T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ₑ) =
      ⨅ T ∈ S, ENNReal.ofReal (f T) := by
    refine le_antisymm (le_iInf₂ fun T hT ↦ ?_) (le_iInf fun T ↦ ?_)
    · rw [← setLIntegral_norm_one_add_mul_I_eq_ofReal hδ hT]
      exact iInf_le _ T
    · by_cases hT : T ∈ S
      · rw [setLIntegral_norm_one_add_mul_I_eq_ofReal hδ hT]
        exact iInf₂_le T hT
      · have h0 : (0 : ℝ) ∈ Set.Icc T (T + δ) := by simpa [S] using hT
        rw [setLIntegral_norm_one_add_mul_I_eq_top hδ h0]
        exact le_top
  have hinf_nn : 0 ≤ sInf (f '' S) :=
    le_csInf (hneS.image f) (by rintro _ ⟨T, hT, rfl⟩; exact hnn T hT)
  have hinf_eq : (⨅ T ∈ S, ENNReal.ofReal (f T)) = ENNReal.ofReal (sInf (f '' S)) := by
    refine le_antisymm ?_
      (le_iInf₂ fun T hT ↦ ENNReal.ofReal_le_ofReal (csInf_le hbdd ⟨T, hT, rfl⟩))
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_r : 0 < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨_, ⟨T, hT, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hneS.image f)
      (lt_add_of_pos_right (sInf (f '' S)) hε_r)
    calc (⨅ u ∈ S, ENNReal.ofReal (f u))
        ≤ ENNReal.ofReal (f T) := iInf₂_le T hT
      _ ≤ ENNReal.ofReal (sInf (f '' S) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hy.le
      _ = ENNReal.ofReal (sInf (f '' S)) + ε := by
          rw [ENNReal.ofReal_add hinf_nn hε_r.le, ENNReal.ofReal_coe_nnreal]
  rw [heq_enn, hinf_eq, ENNReal.toReal_ofReal hinf_nn]

/-- Subtype-indexed reformulation of `RiemannZeta.toReal_iInf_setLIntegral_norm_one_add_mul_I`. -/
theorem toReal_iInf_setLIntegral_norm_one_add_mul_I_eq_iInf_subtype {δ : ℝ} (hδ : 0 < δ) :
    (⨅ T : ℝ, ∫⁻ t in Set.Icc T (T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ₑ).toReal =
      ⨅ T : {T : ℝ // (0 : ℝ) ∉ Set.Icc T (T + δ)},
        ∫ t in (T : ℝ)..((T : ℝ) + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
  rw [toReal_iInf_setLIntegral_norm_one_add_mul_I hδ, sInf_image']
  rfl

/-- Continuous totalization of $t \mapsto \|\zeta(1 + i t)\|^{-1}$ taking value $0$ at $t = 0$. -/
private noncomputable def zetaRecipLine (t : ℝ) : ℝ :=
  if t = 0 then 0 else ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹

private lemma continuous_zetaRecipLine : Continuous zetaRecipLine := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have hnum : Tendsto (fun u : ℝ ↦ |u|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h0 := (continuous_abs (G := ℝ)).tendsto 0
      rw [abs_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun u : ℝ ↦ |u| / (|u| * ‖riemannZeta (1 + (u : ℂ) * I)‖))
        (𝓝[≠] 0) (𝓝 0) := by
      have hd := hnum.div tendsto_abs_mul_norm_one_add_mul_I one_ne_zero
      rw [zero_div] at hd
      exact hd
    have hlim' : Tendsto zetaRecipLine (𝓝[≠] 0) (𝓝 (zetaRecipLine 0)) := by
      have hz0 : zetaRecipLine 0 = 0 := by simp [zetaRecipLine]
      rw [hz0]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : u ≠ 0 := hu
      have habs : |u| ≠ 0 := abs_ne_zero.mpr hu0
      simp only [zetaRecipLine, ite_eq_right_iff.mpr fun h ↦ (hu0 h).elim]
      field_simp [habs]
    exact continuousWithinAt_compl_self.mp hlim'
  · have hne : ‖riemannZeta (1 + (t : ℂ) * I)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp))
    have hcont_at : ContinuousAt (fun u : ℝ ↦ ‖riemannZeta (1 + (u : ℂ) * I)‖⁻¹) t :=
      (continuousAt_riemannZeta_one_add_mul_I ht).norm.inv₀ hne
    refine hcont_at.congr ?_
    filter_upwards [eventually_ne_nhds ht] with u hu
    simp [zetaRecipLine, hu]

private lemma zetaRecipLine_ae_eq :
    zetaRecipLine =ᶠ[ae volume] fun t : ℝ ↦ ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹ := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht
  have ht0 : t ≠ 0 := by simpa using ht
  simp [zetaRecipLine, ht0]

/-- For **every** $T \in \mathbb{R}$ and $b \in \mathbb{R}$ (even when $0 \in [T, b]$),
$t \mapsto \|\zeta(1 + i t)\|^{-1}$ is interval-integrable on $[T, b]$. -/
theorem intervalIntegrable_inv_norm_one_add_mul_I (T b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹) volume T b :=
  (continuous_zetaRecipLine.intervalIntegrable T b).congr_ae
    (ae_restrict_of_ae zetaRecipLine_ae_eq)

/-- For every $T \in \mathbb{R}$ and $\delta > 0$, the short-interval integral of
$\|\zeta(1 + i t)\|^{-1}$ on $[T, T + \delta]$ is strictly positive. -/
theorem integral_inv_norm_one_add_mul_I_pos (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹ := by
  have heq : (∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹) =
      ∫ t in T..(T + δ), zetaRecipLine t :=
    intervalIntegral.integral_congr_ae (zetaRecipLine_ae_eq.mono fun _ h _ ↦ h.symm)
  rw [heq]
  set t₀ : ℝ := if T + δ / 2 = 0 then T + δ / 3 else T + δ / 2
  have ht₀_mem : t₀ ∈ Set.Icc T (T + δ) := by
    dsimp only [t₀]; split_ifs <;> constructor <;> linarith
  have ht₀_ne : t₀ ≠ 0 := by
    dsimp only [t₀]; split_ifs with h
    · linarith
    · exact h
  have ht₀_pos : 0 < zetaRecipLine t₀ := by
    simp only [zetaRecipLine, ite_eq_right_iff.mpr fun h ↦ (ht₀_ne h).elim, inv_pos, norm_pos_iff]
    exact riemannZeta_ne_zero_of_one_le_re (by simp)
  exact intervalIntegral.integral_pos (by linarith)
    continuous_zetaRecipLine.continuousOn
    (fun t _ ↦ by dsimp only [zetaRecipLine]; split_ifs <;> positivity)
    ⟨t₀, ht₀_mem, ht₀_pos⟩

end RiemannZeta

/-! ### 2. Cubic-Logarithmic Refinement of Mertens's Second and Third Theorems -/

namespace EulerProduct

private lemma hasDerivAt_inv_mul_log {t : ℝ} (ht1 : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ (u * Real.log u)⁻¹)
      (-(Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog : 0 < Real.log t := Real.log_pos ht1
  have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
  refine (hmul.inv (mul_pos ht0 hlog).ne').congr_deriv ?_
  have : t ≠ 0 := ht0.ne'; have : Real.log t ≠ 0 := hlog.ne'; field_simp

private lemma hasDerivAt_log_log_sub_inv_log {t : ℝ} (ht1 : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u) - (Real.log u)⁻¹)
      ((Real.log t + 1) / (t * Real.log t ^ 2)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog : 0 < Real.log t := Real.log_pos ht1
  have h1 := (Real.hasDerivAt_log hlog.ne').comp t (Real.hasDerivAt_log ht0.ne')
  have h2 := (Real.hasDerivAt_log ht0.ne').inv hlog.ne'
  refine (h1.sub h2).congr_deriv ?_
  have : t ≠ 0 := ht0.ne'; have : Real.log t ≠ 0 := hlog.ne'; field_simp; ring

private lemma mertensSecondSum_sub_log_log_eq {x : ℝ} (hx : 2 ≤ x) :
    mertensSecondSum x - Real.log (Real.log x) =
      (1 / Real.log 2 - Real.log (Real.log 2)) + (Chebyshev.theta x - x) / (x * Real.log x) +
        ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) *
          ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) := by
  have hx1 : 1 < x := one_lt_two.trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ (t * Real.log t)⁻¹
  have hc_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) x,
      HasDerivAt f (-(Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) t :=
    fun t ht ↦ hasDerivAt_inv_mul_log (one_lt_two.trans_le ht.1)
  have hlog_c : ContinuousOn Real.log (Set.Icc (2 : ℝ) x) :=
    Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc (2 : ℝ) x) ↦
      (zero_lt_two.trans_le ht.1).ne'
  have hdf_c : ContinuousOn (fun t : ℝ ↦ -(Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
      (Set.Icc (2 : ℝ) x) :=
    ((hlog_c.add continuousOn_const).neg).div ((continuousOn_id.pow 2).mul (hlog_c.pow 2))
      fun t ht ↦ (mul_pos (sq_pos_of_pos (zero_lt_two.trans_le ht.1))
        (sq_pos_of_pos (Real.log_pos (one_lt_two.trans_le ht.1)))).ne'
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) x) :=
    hdf_c.integrableOn_Icc.congr_fun (fun t ht ↦ ((hf_deriv t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c (ite_eq_right_iff.mpr fun h ↦
      (Nat.not_prime_zero h).elim) (ite_eq_right_iff.mpr fun h ↦ (Nat.not_prime_one h).elim) x
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k = mertensSecondSum x := by
    rw [mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, f]; split_ifs with hk
    · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne_zero
      have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      field_simp [hk0, hlk]
    · ring
  rw [hlhs, hc_sum] at habel
  have hint_main : ∫ t in (2 : ℝ)..x, (Real.log t + 1) / (t * Real.log t ^ 2) =
      (Real.log (Real.log x) - (Real.log x)⁻¹) - (Real.log (Real.log 2) - (Real.log 2)⁻¹) := by
    have hcont_m : ContinuousOn (fun t : ℝ ↦ (Real.log t + 1) / (t * Real.log t ^ 2))
        (Set.Icc (2 : ℝ) x) :=
      (hlog_c.add continuousOn_const).div (continuousOn_id.mul (hlog_c.pow 2)) fun t ht ↦
        (mul_pos (zero_lt_two.trans_le ht.1)
          (sq_pos_of_pos (Real.log_pos (one_lt_two.trans_le ht.1)))).ne'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hasDerivAt_log_log_sub_inv_log
        (one_lt_two.trans_le (by rw [Set.uIcc_of_le hx] at ht; exact ht.1)))
      (hcont_m.intervalIntegrable_of_Icc hx)
  have hint_split : ∫ t in Set.Ioc (2 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -(∫ t in (2 : ℝ)..x, (Real.log t + 1) / (t * Real.log t ^ 2)) -
        ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) *
          ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) := by
    have hi_θ : IntervalIntegrable
        (fun t : ℝ ↦ ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) * Chebyshev.theta t)
        volume 2 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
      have h := integrableOn_mul_sum_Icc c (m := 0) zero_le_two hdf_c.neg.integrableOn_Icc
      refine (h.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
      dsimp only [Pi.neg_apply]; rw [hc_sum]; ring
    have hi_m : IntervalIntegrable (fun t : ℝ ↦ (Real.log t + 1) / (t * Real.log t ^ 2))
        volume 2 x := by
      refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
      exact (hlog_c.add continuousOn_const).div (continuousOn_id.mul (hlog_c.pow 2)) fun t ht ↦
        (mul_pos (zero_lt_two.trans_le ht.1)
          (sq_pos_of_pos (Real.log_pos (one_lt_two.trans_le ht.1)))).ne'
    have hi_d : IntervalIntegrable
        (fun t : ℝ ↦ (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)))
        volume 2 x := by
      refine (hi_θ.sub hi_m).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le hx] at ht
      have ht0 : t ≠ 0 := (zero_lt_two.trans ht.1).ne'
      have hlt : Real.log t ≠ 0 := (Real.log_pos (one_lt_two.trans ht.1)).ne'
      field_simp [ht0, hlt]
    rw [← intervalIntegral.integral_of_le hx, ← neg_add', ← intervalIntegral.integral_add hi_m hi_d,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hx] at ht
    have ht0 : t ≠ 0 := (zero_lt_two.trans ht.1).ne'
    have hlt : Real.log t ≠ 0 := (Real.log_pos (one_lt_two.trans ht.1)).ne'
    rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]
    field_simp [ht0, hlt]; ring
  rw [hint_split, hint_main] at habel
  have hfx : f x * Chebyshev.theta x =
      (Real.log x)⁻¹ + (Chebyshev.theta x - x) / (x * Real.log x) := by
    have hlt : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    dsimp only [f]; field_simp [hx0.ne', hlt]; ring
  rw [hfx] at habel
  rw [one_div]
  linarith

/-- **Cubic-logarithmic Mertens second theorem**: there exists $C_2 > 0$ such that
$|M_2(x) - \log\log x - B| \le C_2 / (\log x)^3$ for all $x \ge 2$. -/
theorem exists_abs_mertensSecondSum_sub_log_log_sub_le_cube :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x : ℝ, 2 ≤ x →
      |mertensSecondSum x - Real.log (Real.log x) - meisselMertensConstant| ≤
        C₂ / (Real.log x) ^ 3 := by
  obtain ⟨K, hK, hθ⟩ := Chebyshev.exists_abs_theta_sub_self_le 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set M : ℝ := K * (1 + (Real.log 2)⁻¹)
  have hM_pos : 0 < M := by positivity
  let g : ℝ → ℝ := fun t ↦ (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
  have hg_le : ∀ t : ℝ, 2 ≤ t → |g t| ≤ M / (t * (Real.log t) ^ 4) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_two.trans_le ht
    have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ht)
    have hlt2 : Real.log 2 ≤ Real.log t := Real.log_le_log zero_lt_two ht
    have h1 : (Real.log t + 1) / Real.log t ≤ 1 + (Real.log 2)⁻¹ := by
      rw [add_div, div_self hlt.ne', one_div]
      gcongr
    have hw_pos : 0 < (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) := by positivity
    dsimp only [g]
    rw [abs_mul, abs_of_pos hw_pos]
    calc |Chebyshev.theta t - t| * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
        ≤ (K * t / (Real.log t) ^ 3) * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) :=
          mul_le_mul_of_nonneg_right (hθ t ht) hw_pos.le
      _ = K * ((Real.log t + 1) / Real.log t) / (t * (Real.log t) ^ 4) := by
          field_simp [ht0.ne', hlt.ne']
      _ ≤ M / (t * (Real.log t) ^ 4) := by dsimp only [M]; gcongr
  have hint_g : ∀ a b : ℝ, 2 ≤ a → a ≤ b → IntervalIntegrable g volume a b := by
    intro a b ha hab
    have hlog_c : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc a b) ↦
        (zero_lt_two.trans_le (ha.trans ht.1)).ne'
    have hw_c : ContinuousOn (fun t : ℝ ↦ (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
        (Set.Icc a b) :=
      (hlog_c.add continuousOn_const).div ((continuousOn_id.pow 2).mul (hlog_c.pow 2)) fun t ht ↦
        (mul_pos (sq_pos_of_pos (zero_lt_two.trans_le (ha.trans ht.1)))
          (sq_pos_of_pos (Real.log_pos (one_lt_two.trans_le (ha.trans ht.1))))).ne'
    let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
    have hθ_int : IntegrableOn
        (fun t : ℝ ↦ ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) * Chebyshev.theta t)
        (Set.Icc a b) := by
      have h := integrableOn_mul_sum_Icc c (m := 0) (zero_le_two.trans ha) hw_c.integrableOn_Icc
      refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
      dsimp only; rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
    have ht_int : IntegrableOn
        (fun t : ℝ ↦ ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) * t) (Set.Icc a b) :=
      (hw_c.mul continuousOn_id).integrableOn_Icc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine ((hθ_int.sub ht_int).mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_)
      measurableSet_Ioc
    dsimp only [g, Pi.sub_apply]; ring
  have htail_bound : ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |∫ t in x..y, g t| ≤ (M / 3) * ((Real.log x) ^ 3)⁻¹ := by
    intro x y hx hxy
    have hdom_c : ContinuousOn (fun t : ℝ ↦ M / (t * (Real.log t) ^ 4)) (Set.Icc x y) := by
      have hlc : ContinuousOn Real.log (Set.Icc x y) :=
        Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc x y) ↦
          (zero_lt_two.trans_le (hx.trans ht.1)).ne'
      exact continuousOn_const.div (continuousOn_id.mul (hlc.pow 4)) fun t ht ↦
        (mul_pos (zero_lt_two.trans_le (hx.trans ht.1))
          (pow_pos (Real.log_pos (one_lt_two.trans_le (hx.trans ht.1))) 4)).ne'
    have hftc : ∫ t in x..y, M / (t * (Real.log t) ^ 4) =
        (-M / 3 * ((Real.log y) ^ 3)⁻¹) - (-M / 3 * ((Real.log x) ^ 3)⁻¹) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ -M / 3 * ((Real.log u) ^ 3)⁻¹) (fun t ht ↦ ?_)
        (hdom_c.intervalIntegrable_of_Icc hxy)
      rw [Set.uIcc_of_le hxy] at ht
      have ht0 : 0 < t := zero_lt_two.trans_le (hx.trans ht.1)
      have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le (hx.trans ht.1))
      have hpow : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ 3)
          (((3 : ℕ) : ℝ) * (Real.log t) ^ (3 - 1) * t⁻¹) t :=
        (Real.hasDerivAt_log ht0.ne').fun_pow 3
      refine ((hpow.inv (pow_pos hlt 3).ne').const_mul (-M / 3)).congr_deriv ?_
      push_cast; field_simp [ht0.ne', hlt.ne']
    have hle1 : |∫ t in x..y, g t| ≤ ∫ t in x..y, |g t| :=
      intervalIntegral.abs_integral_le_integral_abs hxy
    have hle2 : ∫ t in x..y, |g t| ≤ ∫ t in x..y, M / (t * (Real.log t) ^ 4) :=
      intervalIntegral.integral_mono_on hxy (hint_g x y hx hxy).abs
        (hdom_c.intervalIntegrable_of_Icc hxy) fun t ht ↦ hg_le t (hx.trans ht.1)
    have hly : 0 < Real.log y := Real.log_pos (one_lt_two.trans_le (hx.trans hxy))
    have hpos_y : 0 ≤ M / 3 * ((Real.log y) ^ 3)⁻¹ := by positivity
    calc |∫ t in x..y, g t|
        ≤ (-M / 3 * ((Real.log y) ^ 3)⁻¹) - (-M / 3 * ((Real.log x) ^ 3)⁻¹) :=
          (hle1.trans hle2).trans_eq hftc
      _ = (M / 3) * ((Real.log x) ^ 3)⁻¹ - (M / 3) * ((Real.log y) ^ 3)⁻¹ := by ring
      _ ≤ (M / 3) * ((Real.log x) ^ 3)⁻¹ := by linarith
  refine ⟨K * (Real.log 2)⁻¹ + M / 3, by positivity, fun x hx ↦ ?_⟩
  have hlx : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  have hlx2 : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
  have hx0 : 0 < x := zero_lt_two.trans_le hx
  have hdiff_tendsto : Tendsto (fun y : ℝ ↦
      |(mertensSecondSum x - Real.log (Real.log x)) -
        (mertensSecondSum y - Real.log (Real.log y))|)
      atTop (𝓝 |mertensSecondSum x - Real.log (Real.log x) - meisselMertensConstant|) :=
    (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub tendsto_mertensSecondSum_sub_log_log)
  have hrhs_tendsto : Tendsto (fun y : ℝ ↦
      (K * (Real.log 2)⁻¹ + M / 3) / (Real.log x) ^ 3 + K * (Real.log 2)⁻¹ / (Real.log y) ^ 3)
      atTop (𝓝 ((K * (Real.log 2)⁻¹ + M / 3) / (Real.log x) ^ 3)) := by
    have h0 : Tendsto (fun y : ℝ ↦ K * (Real.log 2)⁻¹ / (Real.log y) ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp Real.tendsto_log_atTop)
    simpa using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto hdiff_tendsto hrhs_tendsto ?_
  filter_upwards [eventually_ge_atTop x] with y hxy
  have hy2 : 2 ≤ y := hx.trans hxy
  have hy0 : 0 < y := zero_lt_two.trans_le hy2
  have hly : 0 < Real.log y := Real.log_pos (one_lt_two.trans_le hy2)
  have hly2 : Real.log 2 ≤ Real.log y := Real.log_le_log zero_lt_two hy2
  have hsplit_int : (∫ t in (2 : ℝ)..y, g t) =
      (∫ t in (2 : ℝ)..x, g t) + ∫ t in x..y, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_g 2 x le_rfl hx) (hint_g x y hx hxy)).symm
  have hsub : (mertensSecondSum x - Real.log (Real.log x)) -
      (mertensSecondSum y - Real.log (Real.log y)) =
      (Chebyshev.theta x - x) / (x * Real.log x) -
        (Chebyshev.theta y - y) / (y * Real.log y) - ∫ t in x..y, g t := by
    rw [mertensSecondSum_sub_log_log_eq hx, mertensSecondSum_sub_log_log_eq hy2]
    linarith [hsplit_int]
  have hterm_le : ∀ z : ℝ, 2 ≤ z →
      |(Chebyshev.theta z - z) / (z * Real.log z)| ≤ K * (Real.log 2)⁻¹ / (Real.log z) ^ 3 := by
    intro z hz
    have hz0 : 0 < z := zero_lt_two.trans_le hz
    have hlz : 0 < Real.log z := Real.log_pos (one_lt_two.trans_le hz)
    have hlz2 : Real.log 2 ≤ Real.log z := Real.log_le_log zero_lt_two hz
    rw [abs_div, abs_of_pos (mul_pos hz0 hlz)]
    calc |Chebyshev.theta z - z| / (z * Real.log z)
        ≤ (K * z / (Real.log z) ^ 3) / (z * Real.log z) :=
          div_le_div_of_nonneg_right (hθ z hz) (by positivity)
      _ = K * (Real.log z)⁻¹ / (Real.log z) ^ 3 := by field_simp [hz0.ne', hlz.ne']
      _ ≤ K * (Real.log 2)⁻¹ / (Real.log z) ^ 3 := by gcongr
  rw [hsub]
  calc |(Chebyshev.theta x - x) / (x * Real.log x) -
          (Chebyshev.theta y - y) / (y * Real.log y) - ∫ t in x..y, g t|
      ≤ |(Chebyshev.theta x - x) / (x * Real.log x) -
          (Chebyshev.theta y - y) / (y * Real.log y)| + |∫ t in x..y, g t| := abs_sub _ _
    _ ≤ |(Chebyshev.theta x - x) / (x * Real.log x)| +
          |(Chebyshev.theta y - y) / (y * Real.log y)| + |∫ t in x..y, g t| := by
        gcongr; exact abs_sub _ _
    _ ≤ K * (Real.log 2)⁻¹ / (Real.log x) ^ 3 + K * (Real.log 2)⁻¹ / (Real.log y) ^ 3 +
          (M / 3) * ((Real.log x) ^ 3)⁻¹ :=
        add_le_add (add_le_add (hterm_le x hx) (hterm_le y hy2)) (htail_bound x y hx hxy)
    _ = (K * (Real.log 2)⁻¹ + M / 3) / (Real.log x) ^ 3 +
          K * (Real.log 2)⁻¹ / (Real.log y) ^ 3 := by ring

/-- **Cubic-logarithmic Mertens third theorem**: there exists $C_3 > 0$ such that
$\bigl|\log \prod_{p \le \lfloor x \rfloor} (1 - 1 / p) + \log\log x + \gamma\bigr| \le
C_3 / (\log x)^3$ for all $x \ge 2$. -/
theorem exists_abs_log_prod_prime_one_sub_one_div_add_le_cube :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ x : ℝ, 2 ≤ x →
      |Real.log (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) + Real.log (Real.log x) +
          Real.eulerMascheroniConstant| ≤ C₃ / (Real.log x) ^ 3 := by
  obtain ⟨C₂, hC₂, hM₂⟩ := exists_abs_mertensSecondSum_sub_log_log_sub_le_cube
  set D₀ : ℝ := ∑' p : ℕ, primeLogDefect p
  have hD₀_nn : 0 ≤ D₀ := tsum_nonneg primeLogDefect_nonneg
  set C_tail : ℝ := max (16 * Real.log 4) ((D₀ + 1) * (Real.log 3) ^ 3)
  have hC_tail : 0 < C_tail :=
    lt_max_of_lt_left (by have := Real.log_pos (by norm_num : (1 : ℝ) < 4); positivity)
  refine ⟨C₂ + C_tail, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_two.trans_le hx
  have hlx : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  have hprod_nz : ∀ p ∈ Nat.primesLE ⌊x⌋₊, 1 - 1 / (p : ℝ) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
    linarith
  have hlog_prod : Real.log (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) =
      -mertensSecondSum x - ∑ p ∈ Finset.range (⌊x⌋₊ + 1), primeLogDefect p := by
    rw [Real.log_prod hprod_nz, mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero]
    have hrange : Finset.Icc 0 ⌊x⌋₊ = Finset.range (⌊x⌋₊ + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hrange, Finset.sum_filter, Finset.sum_filter]
    have hcongr : ∑ p ∈ Finset.range (⌊x⌋₊ + 1),
        (if p.Prime then Real.log (1 - 1 / (p : ℝ)) else 0) =
        ∑ p ∈ Finset.range (⌊x⌋₊ + 1),
          (-(if p.Prime then 1 / (p : ℝ) else 0) - primeLogDefect p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.Prime
      · simp only [hp, ↓reduceIte, primeLogDefect_apply_of_prime hp]; ring
      · simp [hp]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hsplit := summable_primeLogDefect.sum_add_tsum_nat_add (⌊x⌋₊ + 1)
  have hγ := meisselMertensConstant_add_tsum_primeLogDefect
  have hid : Real.log (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) + Real.log (Real.log x) +
      Real.eulerMascheroniConstant =
      -(mertensSecondSum x - Real.log (Real.log x) - meisselMertensConstant) +
        ∑' k : ℕ, primeLogDefect (k + (⌊x⌋₊ + 1)) := by
    rw [hlog_prod]; linarith [hsplit, hγ]
  have htail_nn : 0 ≤ ∑' k : ℕ, primeLogDefect (k + (⌊x⌋₊ + 1)) :=
    tsum_nonneg fun k ↦ primeLogDefect_nonneg _
  have htail_le : ∑' k : ℕ, primeLogDefect (k + (⌊x⌋₊ + 1)) ≤ C_tail / (Real.log x) ^ 3 := by
    by_cases hx3 : 3 ≤ x
    · have hxe : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9]
      let g : ℕ → ℝ := fun p ↦ if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0
      have hg_sum : Summable g := summable_prime_gt_one_div_sq x
      have hle_g : (∑' k : ℕ, primeLogDefect (k + (⌊x⌋₊ + 1))) ≤ ∑' p : ℕ, g p := by
        have h1 : (∑' k : ℕ, primeLogDefect (k + (⌊x⌋₊ + 1))) ≤
            ∑' k : ℕ, g (k + (⌊x⌋₊ + 1)) := by
          refine ((summable_nat_add_iff (⌊x⌋₊ + 1)).mpr summable_primeLogDefect).tsum_le_tsum
            (fun k ↦ ?_) ((summable_nat_add_iff (⌊x⌋₊ + 1)).mpr hg_sum)
          set p := k + (⌊x⌋₊ + 1)
          have hxp : x < (p : ℝ) := (Nat.floor_lt hx0.le).mp (by omega : ⌊x⌋₊ < p)
          by_cases hp : p.Prime
          · simp only [g, hp, hxp, and_self, ↓reduceIte, primeLogDefect_apply_of_prime hp]
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
            have hhalf : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
            calc -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)
                ≤ (1 / (p : ℝ)) ^ 2 / (2 * (1 - 1 / (p : ℝ))) :=
                  Real.neg_log_one_sub_sub_le (by positivity) (by linarith)
              _ ≤ (1 / (p : ℝ)) ^ 2 := div_le_self (sq_nonneg _) (by linarith)
              _ = 1 / (p : ℝ) ^ 2 := one_div_pow _ 2
          · simp [g, hp]
        have hfull := hg_sum.sum_add_tsum_nat_add (⌊x⌋₊ + 1)
        have hfin_nn : 0 ≤ ∑ p ∈ Finset.range (⌊x⌋₊ + 1), g p :=
          Finset.sum_nonneg fun _ _ ↦ by dsimp only [g]; split_ifs <;> positivity
        linarith
      have hsq_le : (Real.log x) ^ 2 ≤ 4 * x := by
        have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
        have hl : Real.log x = 2 * Real.log (Real.sqrt x) := by
          rw [Real.log_sqrt hx0.le]; ring
        have hsub1 : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
          linarith [Real.log_le_sub_one_of_pos hsq_pos]
        have hnn : 0 ≤ Real.log (Real.sqrt x) :=
          Real.log_nonneg (Real.le_sqrt_of_sq_le (by linarith))
        rw [hl]
        calc (2 * Real.log (Real.sqrt x)) ^ 2 = 4 * (Real.log (Real.sqrt x)) ^ 2 := by ring
          _ ≤ 4 * (Real.sqrt x) ^ 2 := by gcongr
          _ = 4 * x := by rw [Real.sq_sqrt hx0.le]
      calc (∑' k : ℕ, primeLogDefect (k + (⌊x⌋₊ + 1)))
          ≤ 4 * Real.log 4 / (x * Real.log x) := hle_g.trans (tsum_prime_gt_one_div_sq_le hxe)
        _ = (4 * Real.log 4 * (Real.log x) ^ 2 / x) / (Real.log x) ^ 3 := by
            field_simp [hx0.ne', hlx.ne']
        _ ≤ (16 * Real.log 4) / (Real.log x) ^ 3 := by
            gcongr
            rw [div_le_iff₀ hx0]
            have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            nlinarith
        _ ≤ C_tail / (Real.log x) ^ 3 := by gcongr; exact le_max_left _ _
    · push Not at hx3
      have hle_D₀ : (∑' k : ℕ, primeLogDefect (k + (⌊x⌋₊ + 1))) ≤ D₀ + 1 := by
        have hfin_nn : 0 ≤ ∑ p ∈ Finset.range (⌊x⌋₊ + 1), primeLogDefect p :=
          Finset.sum_nonneg fun p _ ↦ primeLogDefect_nonneg p
        dsimp only [D₀]; linarith [hsplit]
      have hlx3 : (Real.log x) ^ 3 ≤ (Real.log 3) ^ 3 :=
        pow_le_pow_left₀ hlx.le (Real.log_le_log hx0 hx3.le) 3
      calc (∑' k : ℕ, primeLogDefect (k + (⌊x⌋₊ + 1)))
          ≤ D₀ + 1 := hle_D₀
        _ ≤ (D₀ + 1) * ((Real.log 3) ^ 3 / (Real.log x) ^ 3) :=
            le_mul_of_one_le_right (by positivity) ((one_le_div (pow_pos hlx 3)).mpr hlx3)
        _ = ((D₀ + 1) * (Real.log 3) ^ 3) / (Real.log x) ^ 3 := by ring
        _ ≤ C_tail / (Real.log x) ^ 3 := by gcongr; exact le_max_right _ _
  rw [hid]
  calc |-(mertensSecondSum x - Real.log (Real.log x) - meisselMertensConstant) +
          ∑' k : ℕ, primeLogDefect (k + (⌊x⌋₊ + 1))|
      ≤ |mertensSecondSum x - Real.log (Real.log x) - meisselMertensConstant| +
          |∑' k : ℕ, primeLogDefect (k + (⌊x⌋₊ + 1))| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_neg]
    _ ≤ C₂ / (Real.log x) ^ 3 + C_tail / (Real.log x) ^ 3 := by
        rw [abs_of_nonneg htail_nn]
        exact add_le_add (hM₂ x hx) htail_le
    _ = (C₂ + C_tail) / (Real.log x) ^ 3 := by ring

end EulerProduct
