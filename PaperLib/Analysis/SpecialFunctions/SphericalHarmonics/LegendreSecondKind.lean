module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.CutQuadSqrt
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Legendre Functions of the Second Kind via Neumann's Integral

Develops the complex-analytic theory of Legendre functions of the second kind `Complex.legendreQ`
defined by Neumann's integral representation on the slit complex plane
$\mathbb{C} \setminus [-1, 1]$ for arbitrary degree $n \in \mathbb{N}$: closed forms for
$Q_0$, $Q_0'$, and $Q_1$, holomorphicity and $C^\infty$ ray smoothness along $(1, \infty)$ and
$i(0, \infty)$, Cauchy-type integral representations and derivatives of arbitrary order $k$,
$O(|z|^{-(n+1+k)})$ decay at infinity via Legendre orthogonality, Bonnet's three-term recurrence,
and the differentiated Legendre Sturm–Liouville ODE.

## Main declarations

* `Complex.legendreQ`, `Complex.legendreQ_def`, `Complex.legendreQ_zero_ofReal`,
  `Complex.hasDerivAt_legendreQ_zero`, `Complex.legendreQ_one`.
* `Complex.differentiableOn_legendreQ`, `Complex.contDiffOn_legendreQ_ofReal`,
  `Complex.contDiffOn_legendreQ_I_mul`.
* `Complex.iteratedDeriv_legendreQ_eq_integral`, `Complex.hasDerivAt_iteratedDeriv_legendreQ`,
  `Complex.exists_norm_iteratedDeriv_legendreQ_le`.
* `Complex.legendreQ_three_term_recurrence`, `Complex.legendreQ_three_term_recurrence_sub_one`,
  `Complex.iteratedDeriv_legendreQ_ode`.

## References

* E. W. Hobson, *The Theory of Spherical and Ellipsoidal Harmonics*, Cambridge University Press
  (1931).
* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark (eds.), *NIST Handbook of
  Mathematical Functions*, Cambridge University Press (2010), Chapter 14.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Nat Real Topology ContDiff

namespace Complex

/-- Legendre function of the second kind $Q_n(z)$ defined via Neumann's integral
$\frac{1}{2} \int_{-1}^1 \frac{P_n(t)}{z - t}\,dt$ on $\mathbb{C} \setminus [-1, 1]$. -/
def legendreQ (n : ℕ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre n).eval t : ℝ) : ℂ) / (z - (t : ℂ))

/-- Definitional unfolding of `Complex.legendreQ`. -/
theorem legendreQ_def (n : ℕ) (z : ℂ) :
    legendreQ n z = (1 / 2 : ℂ) *
      ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre n).eval t : ℝ) : ℂ) / (z - (t : ℂ)) := by
  rfl

/-- Closed form $Q_0(u) = \frac{1}{2} \log\frac{u + 1}{u - 1}$ for real $u > 1$. -/
theorem legendreQ_zero_ofReal {u : ℝ} (hu : 1 < u) :
    legendreQ 0 (u : ℂ) = ((1 / 2 : ℝ) * Real.log ((u + 1) / (u - 1)) : ℂ) := by
  rw [legendreQ_def]
  have hcongr : ∫ t in (-1 : ℝ)..1,
      (((Polynomial.legendre 0).eval t : ℝ) : ℂ) / ((u : ℂ) - (t : ℂ)) =
      ((∫ t in (-1 : ℝ)..1, (1 : ℝ) / (u - t) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [Polynomial.legendre_zero]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -Real.log (u - s)) ((1 : ℝ) / (u - t)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hpos : u - t ≠ 0 := by linarith [ht.2]
    refine ((((hasDerivAt_id t).const_sub u).log hpos).neg).congr_deriv ?_
    simp only [id_eq]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / (u - t)) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ by linarith [ht.2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc, show -Real.log (u - 1) - -Real.log (u - -1) =
      Real.log ((u + 1) / (u - 1)) by
      rw [Real.log_div (by linarith) (by linarith), show u - -1 = u + 1 by ring]; ring]
  push_cast
  ring

private lemma exists_pos_norm_sub_ge_of_not_inUnitCut {z : ℂ} (hz : ¬ InUnitCut z) :
    ∃ r > 0, ∀ w ∈ Metric.ball z r, ∀ t ∈ Set.Icc (-1 : ℝ) 1, r ≤ ‖w - (t : ℂ)‖ := by
  have hne : Set.Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨0, by norm_num, by norm_num⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖z - (t : ℂ)‖) (Set.Icc (-1) 1) :=
    (continuous_const.sub continuous_ofReal).norm.continuousOn
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hd_pos : 0 < ‖z - (t₀ : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero_of_not_inUnitCut hz ht₀)
  refine ⟨‖z - (t₀ : ℂ)‖ / 2, half_pos hd_pos, fun w hw t ht ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hle : ‖z - (t₀ : ℂ)‖ ≤ ‖z - (t : ℂ)‖ := hmin ht
  have htri : ‖z - (t : ℂ)‖ ≤ ‖w - (t : ℂ)‖ + ‖z - w‖ := by
    simpa [sub_add_sub_cancel'] using norm_add_le (w - (t : ℂ)) (z - w)
  rw [norm_sub_rev z w] at htri
  linarith

private lemma hasDerivAt_integral_div_sub_pow {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) (m : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in (-1 : ℝ)..1, g t / (w - (t : ℂ)) ^ (m + 1))
      (-(((m + 1 : ℕ) : ℂ) * ∫ t in (-1 : ℝ)..1, g t / (z - (t : ℂ)) ^ (m + 2))) z := by
  obtain ⟨r, hr, hbound⟩ := exists_pos_norm_sub_ge_of_not_inUnitCut hz
  obtain ⟨tM, htM, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩
    hg.norm
  set M : ℝ := ‖g tM‖
  set μ : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
  have hsub_Icc : ∀ {t : ℝ}, t ∈ Set.Ioc (-1 : ℝ) 1 → t ∈ Set.Icc (-1 : ℝ) 1 :=
    fun ht ↦ Set.Ioc_subset_Icc_self ht
  have hcont_w (k : ℕ) {w : ℂ} (hw : w ∈ Metric.ball z r) :
      ContinuousOn (fun t : ℝ ↦ g t / (w - (t : ℂ)) ^ k) (Set.Icc (-1) 1) :=
    hg.div ((continuousOn_const.sub continuous_ofReal.continuousOn).pow k) fun t ht ↦
      pow_ne_zero k fun h0 ↦ by have := hbound w hw t ht; simp [h0] at this; linarith
  have hint_z : Integrable (fun t : ℝ ↦ g t / (z - (t : ℂ)) ^ (m + 1)) μ :=
    (hcont_w (m + 1) (Metric.mem_ball_self hr)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmeas_F : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (fun t : ℝ ↦ g t / (w - (t : ℂ)) ^ (m + 1)) μ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) fun w hw ↦
      ((hcont_w (m + 1) hw).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable
      (fun t : ℝ ↦ -(((m + 1 : ℕ) : ℂ) * (g t / (z - (t : ℂ)) ^ (m + 2)))) μ :=
    (((continuousOn_const.mul (hcont_w (m + 2)
      (Metric.mem_ball_self hr))).neg).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).aestronglyMeasurable
  set B : ℝ := ((m + 1 : ℕ) : ℝ) * (M / r ^ (m + 2))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (t : ℝ) ↦ g t / (w - (t : ℂ)) ^ (m + 1))
    (F' := fun (w : ℂ) (t : ℝ) ↦ -(((m + 1 : ℕ) : ℂ) * (g t / (w - (t : ℂ)) ^ (m + 2))))
    (bound := fun _ : ℝ ↦ B) (μ := μ)
    (Metric.ball_mem_nhds z hr) hmeas_F hint_z hmeas_F'
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht w hw ↦ ?_))
    (integrable_const B)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht w hw ↦ ?_))
  · simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine key.2.congr_deriv ?_
    rw [integral_neg, integral_const_mul]
  · have ht_cc := hsub_Icc ht
    have hg_le : ‖g t‖ ≤ M := hmax ht_cc
    have hr_le : r ≤ ‖w - (t : ℂ)‖ := hbound w hw t ht_cc
    dsimp only [B]
    rw [norm_neg, norm_mul, Complex.norm_natCast, norm_div, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (m + 1))
    exact div_le_div₀ (le_trans (norm_nonneg _) hg_le) hg_le (pow_pos hr (m + 2))
      (pow_le_pow_left₀ hr.le hr_le (m + 2))
  · have hne : w - (t : ℂ) ≠ 0 := fun h0 ↦ by
      have := hbound w hw t (hsub_Icc ht); simp [h0] at this; linarith
    have hd_pow : HasDerivAt (fun u : ℂ ↦ (u - (t : ℂ)) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (w - (t : ℂ)) ^ m * 1) w := by
      rw [show (fun u : ℂ ↦ (u - (t : ℂ)) ^ (m + 1)) = ((fun u : ℂ ↦ u - (t : ℂ)) ^ (m + 1)) by
        rfl]
      exact (((hasDerivAt_id w).sub_const (t : ℂ)).pow (m + 1)).congr_deriv (by simp)
    refine ((hasDerivAt_const w (g t)).div hd_pow (pow_ne_zero (m + 1) hne)).congr_deriv ?_
    field_simp [hne]
    rw [pow_add, pow_two]
    ring

/-- Complex derivative $Q_0'(z) = \frac{1}{1 - z^2}$ for $z \notin [-1, 1]$. -/
theorem hasDerivAt_legendreQ_zero {z : ℂ} (hz : ¬ InUnitCut z) :
    HasDerivAt (legendreQ 0) (1 / (1 - z ^ 2)) z := by
  have hfun : legendreQ 0 = fun w : ℂ ↦
      (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, (1 : ℂ) / (w - (t : ℂ)) ^ 1 := by
    ext w; simp [legendreQ_def]
  rw [hfun]
  have hd := (hasDerivAt_integral_div_sub_pow (continuousOn_const (c := (1 : ℂ))) 0
    hz).const_mul (1 / 2 : ℂ)
  refine hd.congr_deriv ?_
  have hftc : ∫ t in (-1 : ℝ)..1, (1 : ℂ) / (z - (t : ℂ)) ^ 2 =
      (1 / (z - 1)) - (1 / (z + 1)) := by
    have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ 1 / (z - (s : ℂ))) ((1 : ℂ) / (z - (t : ℂ)) ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hne := sub_ne_zero_of_not_inUnitCut hz ht
      have hs : HasDerivAt (fun s : ℝ ↦ z - (s : ℂ)) (-1 : ℂ) t :=
        ((hasDerivAt_id t).ofReal_comp.const_sub z).congr_deriv (by simp)
      refine ((hasDerivAt_const t (1 : ℂ)).div hs hne).congr_deriv ?_
      field_simp [hne]; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ (1 : ℂ) / (z - (t : ℂ)) ^ 2) volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact continuousOn_const.div
        ((continuousOn_const.sub continuous_ofReal.continuousOn).pow 2)
        fun t ht ↦ pow_ne_zero 2 (sub_ne_zero_of_not_inUnitCut hz ht)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa [sub_neg_eq_add] using h
  rw [hftc]
  have h1 : z - 1 ≠ 0 := by
    simpa using sub_ne_zero_of_not_inUnitCut hz ⟨by norm_num, le_rfl⟩
  have h2 : z + 1 ≠ 0 := by
    simpa [sub_neg_eq_add] using sub_ne_zero_of_not_inUnitCut hz ⟨le_rfl, by norm_num⟩
  have hsq : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_not_inUnitCut hz
  simp only [zero_add, Nat.cast_one]
  field_simp [h1, h2, hsq]
  ring

/-- Closed form $Q_1(z) = z Q_0(z) - 1$ for $z \notin [-1, 1]$. -/
theorem legendreQ_one {z : ℂ} (hz : ¬ InUnitCut z) :
    legendreQ 1 z = z * legendreQ 0 z - 1 := by
  rw [legendreQ_def, legendreQ_def]
  have h1 : ContinuousOn (fun t : ℝ ↦ z / (z - (t : ℂ))) (Set.uIcc (-1) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact continuousOn_const.div (continuousOn_const.sub continuous_ofReal.continuousOn)
      fun t ht ↦ sub_ne_zero_of_not_inUnitCut hz ht
  have hcongr : ∫ t in (-1 : ℝ)..1,
      (((Polynomial.legendre 1).eval t : ℝ) : ℂ) / (z - (t : ℂ)) =
      ∫ t in (-1 : ℝ)..1, (z / (z - (t : ℂ)) - 1) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hne := sub_ne_zero_of_not_inUnitCut hz ht
    simp only [Polynomial.legendre_one, Polynomial.eval_X]
    field_simp [hne]; ring
  rw [hcongr, intervalIntegral.integral_sub h1.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const]
  have hz_pull : ∫ t in (-1 : ℝ)..1, z / (z - (t : ℂ)) =
      z * ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre 0).eval t : ℝ) : ℂ) / (z - (t : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [Polynomial.legendre_zero, div_eq_mul_inv]
  rw [hz_pull, Complex.real_smul]
  push_cast
  ring

private lemma continuous_poly_eval_real (p : Polynomial ℝ) : Continuous fun t : ℝ ↦ p.eval t :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma continuous_legendre_ofReal (n : ℕ) :
    Continuous fun t : ℝ ↦ (((Polynomial.legendre n).eval t : ℝ) : ℂ) :=
  continuous_ofReal.comp (continuous_poly_eval_real (Polynomial.legendre n))

/-- `Complex.legendreQ n` is complex differentiable on $\mathbb{C} \setminus [-1, 1]$. -/
theorem differentiableOn_legendreQ (n : ℕ) :
    DifferentiableOn ℂ (legendreQ n) {z | ¬ InUnitCut z} := by
  intro z hz
  have hfun : legendreQ n = fun w : ℂ ↦
      (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
        (((Polynomial.legendre n).eval t : ℝ) : ℂ) / (w - (t : ℂ)) ^ 1 := by
    ext w; simp [legendreQ_def]
  rw [hfun]
  exact (((hasDerivAt_integral_div_sub_pow (continuous_legendre_ofReal n).continuousOn 0
    hz).const_mul (1 / 2 : ℂ)).differentiableAt).differentiableWithinAt

/-- Real-analytic / $C^\infty$ smoothness of $u \mapsto Q_n(u)$ on $(1, \infty)$. -/
theorem contDiffOn_legendreQ_ofReal (n : ℕ) :
    ContDiffOn ℝ ∞ (fun u : ℝ ↦ legendreQ n (u : ℂ)) (Set.Ioi 1) := by
  have hc : ContDiffOn ℝ ∞ (legendreQ n) {z | ¬ InUnitCut z} :=
    ((differentiableOn_legendreQ n).contDiffOn (n := ∞)
      isOpen_compl_inUnitCut).restrict_scalars ℝ
  exact hc.comp ofRealCLM.contDiff.contDiffOn fun u hu ↦ not_inUnitCut_ofReal_of_one_lt hu

/-- Real-analytic / $C^\infty$ smoothness of $u \mapsto Q_n(i u)$ on $(0, \infty)$. -/
theorem contDiffOn_legendreQ_I_mul (n : ℕ) :
    ContDiffOn ℝ ∞ (fun u : ℝ ↦ legendreQ n (I * (u : ℂ))) (Set.Ioi 0) := by
  have hc : ContDiffOn ℝ ∞ (legendreQ n) {z | ¬ InUnitCut z} :=
    ((differentiableOn_legendreQ n).contDiffOn (n := ∞)
      isOpen_compl_inUnitCut).restrict_scalars ℝ
  have hmap : ContDiff ℝ ∞ (fun u : ℝ ↦ I * (u : ℂ)) :=
    contDiff_const.mul ofRealCLM.contDiff
  exact hc.comp hmap.contDiffOn fun u hu ↦ not_inUnitCut_I_mul_of_pos hu

/-- Integral representation of the $k$-th complex derivative of `Complex.legendreQ n` on
$\mathbb{C} \setminus [-1, 1]$. -/
theorem iteratedDeriv_legendreQ_eq_integral (n k : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    iteratedDeriv k (legendreQ n) z =
      ((-1 : ℂ) ^ k * (k.factorial : ℂ) / 2) *
        ∫ t in (-1 : ℝ)..1,
          (((Polynomial.legendre n).eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ (k + 1) := by
  induction k generalizing z with
  | zero => simp [legendreQ_def]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (legendreQ n) =ᶠ[𝓝 z] fun w : ℂ ↦
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) / 2) *
          ∫ t in (-1 : ℝ)..1,
            (((Polynomial.legendre n).eval t : ℝ) : ℂ) / (w - (t : ℂ)) ^ (k + 1) :=
      Filter.eventually_of_mem (isOpen_compl_inUnitCut.mem_nhds hz) fun w hw ↦ ih hw
    have hd := (hasDerivAt_integral_div_sub_pow (continuous_legendre_ofReal n).continuousOn k
      hz).const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ) / 2)
    rw [(hd.congr_of_eventuallyEq heq).deriv, pow_succ (-1 : ℂ) k, Nat.factorial_succ]
    push_cast
    ring

/-- Complex differentiability of `iteratedDeriv k (Complex.legendreQ n)` off the branch cut
$[-1, 1]$, with derivative `iteratedDeriv (k + 1) (Complex.legendreQ n) z`. -/
theorem hasDerivAt_iteratedDeriv_legendreQ (n k : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    HasDerivAt (iteratedDeriv k (legendreQ n)) (iteratedDeriv (k + 1) (legendreQ n) z) z := by
  have heq : iteratedDeriv k (legendreQ n) =ᶠ[𝓝 z] fun w : ℂ ↦
      ((-1 : ℂ) ^ k * (k.factorial : ℂ) / 2) *
        ∫ t in (-1 : ℝ)..1,
          (((Polynomial.legendre n).eval t : ℝ) : ℂ) / (w - (t : ℂ)) ^ (k + 1) :=
    Filter.eventually_of_mem (isOpen_compl_inUnitCut.mem_nhds hz) fun w hw ↦
      iteratedDeriv_legendreQ_eq_integral n k hw
  have hd := (hasDerivAt_integral_div_sub_pow (continuous_legendre_ofReal n).continuousOn k
    hz).const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ) / 2)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [iteratedDeriv_legendreQ_eq_integral n (k + 1) hz, pow_succ (-1 : ℂ) k, Nat.factorial_succ]
  push_cast
  ring

-- ### Large-|z| decay via Legendre orthogonality

private lemma eval_sum_C_mul_poly (m : ℕ) (c : ℕ → ℝ) (q : ℕ → Polynomial ℝ) (t : ℝ) :
    (∑ j ∈ Finset.range m, Polynomial.C (c j) * q j).eval t =
      ∑ j ∈ Finset.range m, c j * (q j).eval t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, ih]

private lemma intervalIntegrable_sum_range {E : Type*} [NormedAddCommGroup E]
    (m : ℕ) {f : ℕ → ℝ → E}
    (hf : ∀ j, IntervalIntegrable (f j) volume (-1 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ j ∈ Finset.range m, f j t) volume (-1 : ℝ) 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simpa only [Finset.sum_range_succ] using ih.add (hf m)

private lemma integral_sum_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (f : ℕ → ℝ → E)
    (hf : ∀ j, IntervalIntegrable (f j) volume (-1 : ℝ) 1) :
    (∫ t in (-1 : ℝ)..1, ∑ j ∈ Finset.range m, f j t) =
      ∑ j ∈ Finset.range m, ∫ t in (-1 : ℝ)..1, f j t := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add (intervalIntegrable_sum_range m hf) (hf m), ih]

private lemma integral_pow_mul_legendre_eq_zero {j n : ℕ} (hjn : j < n) :
    ∫ t in (-1 : ℝ)..1, t ^ j * (Polynomial.legendre n).eval t = 0 := by
  have hdeg : (Polynomial.X ^ j : Polynomial ℝ).degree < (n : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr hjn
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_legendre hdeg
  have hfun : (fun t : ℝ ↦ t ^ j * (Polynomial.legendre n).eval t) =
      fun t : ℝ ↦ ∑ m ∈ Finset.range n,
        c m * ((Polynomial.legendre m).eval t * (Polynomial.legendre n).eval t) := by
    ext t
    have hev := congr_arg (Polynomial.eval t) hc
    rw [Polynomial.eval_pow, Polynomial.eval_X, eval_sum_C_mul_poly] at hev
    rw [hev, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have hterm (m : ℕ) : IntervalIntegrable
      (fun t : ℝ ↦ c m * ((Polynomial.legendre m).eval t * (Polynomial.legendre n).eval t))
      volume (-1) 1 := by
    have hcont : Continuous fun t : ℝ ↦
        c m * ((Polynomial.legendre m).eval t * (Polynomial.legendre n).eval t) :=
      continuous_const.mul ((continuous_poly_eval_real _).mul (continuous_poly_eval_real _))
    exact hcont.intervalIntegrable (-1) 1
  rw [hfun, integral_sum_range n _ hterm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre,
    ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hm)), mul_zero]

private lemma inv_sub_eq_geom_sum_add_rem (n : ℕ) {z w : ℂ} (hz : z ≠ 0) (hzw : z - w ≠ 0) :
    (1 : ℂ) / (z - w) =
      (∑ j ∈ Finset.range n, w ^ j / z ^ (j + 1)) + w ^ n / (z ^ n * (z - w)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have hzn : z ^ n ≠ 0 := pow_ne_zero n hz
    have hzn1 : z ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hz
    field_simp [hzn, hzn1, hzw]
    rw [pow_succ]
    ring

private def legendreTailTerm (n a b : ℕ) (z : ℂ) : ℂ :=
  z⁻¹ ^ a * ∫ t in (-1 : ℝ)..1,
    (((t ^ n * (Polynomial.legendre n).eval t) : ℝ) : ℂ) / (z - (t : ℂ)) ^ (b + 1)

private lemma legendreQ_eq_tailTerm (n : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hz : ¬ InUnitCut z) :
    legendreQ n z = (1 / 2 : ℂ) * legendreTailTerm n n 0 z := by
  rw [legendreQ_def, legendreTailTerm]
  congr 1
  have hcont_P := continuous_poly_eval_real (Polynomial.legendre n)
  have hterm_int (j : ℕ) : IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ j * (((Polynomial.legendre n).eval t : ℝ) : ℂ) / z ^ (j + 1))
      volume (-1) 1 := by
    have hc : Continuous fun t : ℝ ↦
        (t : ℂ) ^ j * (((Polynomial.legendre n).eval t : ℝ) : ℂ) / z ^ (j + 1) :=
      ((continuous_ofReal.pow j).mul (continuous_legendre_ofReal n)).div_const _
    exact hc.intervalIntegrable (-1) 1
  have hcongr : ∫ t in (-1 : ℝ)..1,
      (((Polynomial.legendre n).eval t : ℝ) : ℂ) / (z - (t : ℂ)) =
      ∫ t in (-1 : ℝ)..1,
        ((∑ j ∈ Finset.range n,
          (t : ℂ) ^ j * (((Polynomial.legendre n).eval t : ℝ) : ℂ) / z ^ (j + 1)) +
          (((t ^ n * (Polynomial.legendre n).eval t) : ℝ) : ℂ) /
            (z ^ n * (z - (t : ℂ)))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hne := sub_ne_zero_of_not_inUnitCut hz ht
    have hgeom : (((Polynomial.legendre n).eval t : ℝ) : ℂ) / (z - (t : ℂ)) =
        (((Polynomial.legendre n).eval t : ℝ) : ℂ) *
          ((∑ j ∈ Finset.range n, (t : ℂ) ^ j / z ^ (j + 1)) +
            (t : ℂ) ^ n / (z ^ n * (z - (t : ℂ)))) := by
      rw [← mul_one_div, inv_sub_eq_geom_sum_add_rem n hz0 hne]
    rw [hgeom, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · push_cast; ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ ∑ j ∈ Finset.range n,
      (t : ℂ) ^ j * (((Polynomial.legendre n).eval t : ℝ) : ℂ) / z ^ (j + 1)) volume (-1) 1 :=
    intervalIntegrable_sum_range n hterm_int
  have hint2 : IntervalIntegrable (fun t : ℝ ↦
      (((t ^ n * (Polynomial.legendre n).eval t) : ℝ) : ℂ) / (z ^ n * (z - (t : ℂ))))
      volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (continuous_ofReal.comp ((continuous_pow n).mul hcont_P)).continuousOn.div
      (continuousOn_const.mul (continuousOn_const.sub continuous_ofReal.continuousOn))
      fun t ht ↦ mul_ne_zero (pow_ne_zero n hz0) (sub_ne_zero_of_not_inUnitCut hz ht)
  rw [hcongr, intervalIntegral.integral_add hint1 hint2]
  have hsum0 : ∫ t in (-1 : ℝ)..1, (∑ j ∈ Finset.range n,
      (t : ℂ) ^ j * (((Polynomial.legendre n).eval t : ℝ) : ℂ) / z ^ (j + 1)) = 0 := by
    rw [integral_sum_range n _ hterm_int]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [intervalIntegral.integral_div]
    have hreal : ∫ t in (-1 : ℝ)..1,
        (t : ℂ) ^ j * (((Polynomial.legendre n).eval t : ℝ) : ℂ) =
        ((∫ t in (-1 : ℝ)..1, t ^ j * (Polynomial.legendre n).eval t : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; rfl
    rw [hreal, integral_pow_mul_legendre_eq_zero (Finset.mem_range.mp hj), ofReal_zero, zero_div]
  rw [hsum0, zero_add, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [inv_pow, pow_one, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

private lemma hasDerivAt_legendreTailTerm (n a b : ℕ) {z : ℂ} (hz1 : 1 < ‖z‖) :
    HasDerivAt (legendreTailTerm n a b)
      (-(a : ℂ) * legendreTailTerm n (a + 1) b z -
        ((b + 1 : ℕ) : ℂ) * legendreTailTerm n a (b + 1) z) z := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hz_cut : ¬ InUnitCut z := not_inUnitCut_of_one_lt_norm hz1
  have hd_inv : HasDerivAt (fun w : ℂ ↦ w⁻¹ ^ a) (-(a : ℂ) * z⁻¹ ^ (a + 1)) z := by
    rcases a with _ | a
    · simp only [pow_zero, Nat.cast_zero, neg_zero, zero_mul]
      exact hasDerivAt_const z 1
    · have h1 : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz0
      have h2 : HasDerivAt ((fun w : ℂ ↦ w⁻¹) ^ (a + 1))
          (((a + 1 : ℕ) : ℂ) * z⁻¹ ^ a * -(z ^ 2)⁻¹) z := by
        simpa [Nat.add_sub_cancel] using h1.pow (a + 1)
      refine h2.congr_deriv ?_
      rw [← inv_pow, pow_succ (z⁻¹) (a + 1), pow_succ (z⁻¹) a, pow_two]
      push_cast; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ (((t ^ n * (Polynomial.legendre n).eval t) : ℝ) : ℂ))
      (Set.Icc (-1) 1) :=
    (continuous_ofReal.comp ((continuous_pow n).mul
      (continuous_poly_eval_real (Polynomial.legendre n)))).continuousOn
  have hd_int := hasDerivAt_integral_div_sub_pow hcont b hz_cut
  refine (hd_inv.mul hd_int).congr_deriv ?_
  dsimp only [legendreTailTerm]
  ring

private lemma norm_legendreTailTerm_le (n a b : ℕ) {z : ℂ} (hz : 2 ≤ ‖z‖) :
    ‖legendreTailTerm n a b z‖ ≤ (2 : ℝ) ^ (b + 2) / ‖z‖ ^ (a + b + 1) := by
  rw [legendreTailTerm, norm_mul, norm_pow, norm_inv]
  have hz_pos : 0 < ‖z‖ := by linarith
  have hint_le : ‖∫ t in (-1 : ℝ)..1,
      (((t ^ n * (Polynomial.legendre n).eval t) : ℝ) : ℂ) / (z - (t : ℂ)) ^ (b + 1)‖ ≤
      ((1 : ℝ) / (‖z‖ / 2) ^ (b + 1)) * |(1 : ℝ) - (-1)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have ht_cc : t ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have hnum : ‖(((t ^ n * (Polynomial.legendre n).eval t) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
      have ht_pow : |t| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht_cc.1, ht_cc.2⟩)
      have hp_le := Polynomial.abs_legendre_eval_le_one n ht_cc
      nlinarith [abs_nonneg ((Polynomial.legendre n).eval t)]
    have hden : ‖z‖ / 2 ≤ ‖z - (t : ℂ)‖ := by
      have htri : ‖z‖ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := by
        simpa using norm_add_le (z - (t : ℂ)) (t : ℂ)
      have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
        rw [norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨ht_cc.1, ht_cc.2⟩
      linarith
    rw [norm_div, norm_pow]
    exact div_le_div₀ zero_le_one hnum (pow_pos (half_pos hz_pos) _)
      (pow_le_pow_left₀ (half_pos hz_pos).le hden _)
  have hrhs : ((1 : ℝ) / (‖z‖ / 2) ^ (b + 1)) * |(1 : ℝ) - (-1)| =
      (2 : ℝ) ^ (b + 2) / ‖z‖ ^ (b + 1) := by
    rw [show |(1 : ℝ) - (-1)| = 2 by norm_num, div_pow, pow_succ (2 : ℝ) (b + 1)]
    field_simp [hz_pos.ne']
  rw [hrhs] at hint_le
  calc ‖z‖⁻¹ ^ a * ‖∫ t in (-1 : ℝ)..1,
          (((t ^ n * (Polynomial.legendre n).eval t) : ℝ) : ℂ) / (z - (t : ℂ)) ^ (b + 1)‖
      ≤ ‖z‖⁻¹ ^ a * ((2 : ℝ) ^ (b + 2) / ‖z‖ ^ (b + 1)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (2 : ℝ) ^ (b + 2) / ‖z‖ ^ (a + b + 1) := by
        rw [inv_pow, show a + b + 1 = a + (b + 1) by omega, pow_add ‖z‖ a (b + 1)]
        field_simp [hz_pos.ne']

private inductive IsLegendreDecayCombo (n : ℕ) : ℕ → (ℂ → ℂ) → Prop
  | term (a b : ℕ) (c : ℂ) :
      IsLegendreDecayCombo n (a + b) (fun z ↦ c * legendreTailTerm n a b z)
  | add {m : ℕ} {f₁ f₂ : ℂ → ℂ} :
      IsLegendreDecayCombo n m f₁ → IsLegendreDecayCombo n m f₂ →
        IsLegendreDecayCombo n m (fun z ↦ f₁ z + f₂ z)

private lemma IsLegendreDecayCombo.exists_hasDerivAt {n m : ℕ} {f : ℂ → ℂ}
    (hf : IsLegendreDecayCombo n m f) :
    ∃ f' : ℂ → ℂ, IsLegendreDecayCombo n (m + 1) f' ∧
      ∀ z : ℂ, 1 < ‖z‖ → HasDerivAt f (f' z) z := by
  induction hf with
  | term a b c =>
    have hidx : (a + 1) + b = a + b + 1 := by omega
    refine ⟨fun z ↦ (-c * (a : ℂ)) * legendreTailTerm n (a + 1) b z +
        (-c * ((b + 1 : ℕ) : ℂ)) * legendreTailTerm n a (b + 1) z,
      .add (hidx ▸ .term (a + 1) b _) (.term a (b + 1) _), fun z hz ↦ ?_⟩
    exact ((hasDerivAt_legendreTailTerm n a b hz).const_mul c).congr_deriv (by ring)
  | add _ _ ih₁ ih₂ =>
    obtain ⟨f₁', hc₁, hd₁⟩ := ih₁
    obtain ⟨f₂', hc₂, hd₂⟩ := ih₂
    exact ⟨fun z ↦ f₁' z + f₂' z, .add hc₁ hc₂, fun z hz ↦ (hd₁ z hz).add (hd₂ z hz)⟩

private lemma IsLegendreDecayCombo.exists_norm_le {n m : ℕ} {f : ℂ → ℂ}
    (hf : IsLegendreDecayCombo n m f) :
    ∃ C > 0, ∀ z : ℂ, 2 ≤ ‖z‖ → ‖f z‖ ≤ C / ‖z‖ ^ (m + 1) := by
  induction hf with
  | term a b c =>
    refine ⟨‖c‖ * (2 : ℝ) ^ (b + 2) + 1, by positivity, fun z hz ↦ ?_⟩
    have hz_pos : 0 < ‖z‖ ^ (a + b + 1) := pow_pos (by linarith) _
    calc ‖c * legendreTailTerm n a b z‖
        = ‖c‖ * ‖legendreTailTerm n a b z‖ := norm_mul _ _
      _ ≤ ‖c‖ * ((2 : ℝ) ^ (b + 2) / ‖z‖ ^ (a + b + 1)) :=
          mul_le_mul_of_nonneg_left (norm_legendreTailTerm_le n a b hz) (norm_nonneg c)
      _ = (‖c‖ * (2 : ℝ) ^ (b + 2)) / ‖z‖ ^ (a + b + 1) := (mul_div_assoc _ _ _).symm
      _ ≤ (‖c‖ * (2 : ℝ) ^ (b + 2) + 1) / ‖z‖ ^ (a + b + 1) :=
          div_le_div_of_nonneg_right (by linarith) hz_pos.le
  | add _ _ ih₁ ih₂ =>
    obtain ⟨C₁, hC₁, hb₁⟩ := ih₁
    obtain ⟨C₂, hC₂, hb₂⟩ := ih₂
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun z hz ↦ ?_⟩
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ C₁ / ‖z‖ ^ (_ + 1) + C₂ / ‖z‖ ^ (_ + 1) := add_le_add (hb₁ z hz) (hb₂ z hz)
      _ = (C₁ + C₂) / ‖z‖ ^ (_ + 1) := (add_div _ _ _).symm

private lemma exists_isLegendreDecayCombo_iteratedDeriv (n k : ℕ) :
    ∃ f : ℂ → ℂ, IsLegendreDecayCombo n (n + k) f ∧
      ∀ z : ℂ, 1 < ‖z‖ → iteratedDeriv k (legendreQ n) z = f z := by
  induction k with
  | zero =>
    refine ⟨fun z ↦ (1 / 2 : ℂ) * legendreTailTerm n n 0 z, .term n 0 _, fun z hz ↦ ?_⟩
    simpa using legendreQ_eq_tailTerm n (norm_pos_iff.mp (by linarith))
      (not_inUnitCut_of_one_lt_norm hz)
  | succ k ih =>
    obtain ⟨f, hf_combo, hf_eq⟩ := ih
    obtain ⟨f', hf'_combo, hf'_deriv⟩ := hf_combo.exists_hasDerivAt
    refine ⟨f', by simpa [Nat.add_assoc] using hf'_combo, fun z hz ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (legendreQ n) =ᶠ[𝓝 z] f :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
        fun w hw ↦ hf_eq w hw
    exact ((hf'_deriv z hz).congr_of_eventuallyEq heq).deriv

/-- Large-$|z|$ decay of iterated derivatives of `Complex.legendreQ`:
$|Q_n^{(k)}(z)| \le C / |z|^{n + 1 + k}$ for all $|z| \ge 2$. -/
theorem exists_norm_iteratedDeriv_legendreQ_le (n k : ℕ) :
    ∃ C > 0, ∀ z : ℂ, 2 ≤ ‖z‖ →
      ‖iteratedDeriv k (legendreQ n) z‖ ≤ C / ‖z‖ ^ (n + 1 + k) := by
  obtain ⟨f, hf_combo, hf_eq⟩ := exists_isLegendreDecayCombo_iteratedDeriv n k
  obtain ⟨C, hC, hbound⟩ := hf_combo.exists_norm_le
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  rw [hf_eq z (by linarith), show n + 1 + k = n + k + 1 by omega]
  exact hbound z hz

-- ### Three-term recurrence and iterated-derivative ODE for `legendreQ`

/-- Bonnet's three-term recurrence for `Complex.legendreQ`:
$(n + 2) Q_{n+2}(z) - (2n + 3) z Q_{n+1}(z) + (n + 1) Q_n(z) = 0$ for $z \notin [-1, 1]$. -/
theorem legendreQ_three_term_recurrence (n : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    ((n : ℂ) + 2) * legendreQ (n + 2) z -
      (2 * (n : ℂ) + 3) * z * legendreQ (n + 1) z +
      ((n : ℂ) + 1) * legendreQ n z = 0 := by
  have hint (m : ℕ) : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre m).eval t : ℝ) : ℂ) / (z - (t : ℂ)))
      volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (continuous_legendre_ofReal m).continuousOn.div
      (continuousOn_const.sub continuous_ofReal.continuousOn)
      fun t ht ↦ sub_ne_zero_of_not_inUnitCut hz ht
  have hint_P : ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (n + 1)).eval t : ℝ) : ℂ) = 0 := by
    have h0 := Polynomial.integral_legendre_mul_legendre (n + 1) 0
    simp only [Nat.succ_ne_zero, ↓reduceIte, Polynomial.legendre_zero, Polynomial.eval_one,
      mul_one] at h0
    rw [intervalIntegral.integral_ofReal, h0, ofReal_zero]
  rw [legendreQ_def, legendreQ_def, legendreQ_def]
  have hcongr : ∫ t in (-1 : ℝ)..1,
      (((n : ℂ) + 2) * ((((Polynomial.legendre (n + 2)).eval t : ℝ) : ℂ) / (z - (t : ℂ))) -
        ((2 * (n : ℂ) + 3) * z) *
          ((((Polynomial.legendre (n + 1)).eval t : ℝ) : ℂ) / (z - (t : ℂ))) +
        ((n : ℂ) + 1) * ((((Polynomial.legendre n).eval t : ℝ) : ℂ) / (z - (t : ℂ)))) =
      -(2 * (n : ℂ) + 3) * ∫ t in (-1 : ℝ)..1,
        (((Polynomial.legendre (n + 1)).eval t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hne := sub_ne_zero_of_not_inUnitCut hz ht
    have hbonnet := congr_arg (fun x : ℝ ↦ (x : ℂ))
      (congr_arg (Polynomial.eval t) (Polynomial.legendre_three_term_recurrence n))
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, ofReal_add, ofReal_sub, ofReal_mul, ofReal_natCast,
      ofReal_ofNat, ofReal_one, ofReal_zero] at hbonnet
    field_simp [hne]
    linear_combination hbonnet
  have hcomb : ((n : ℂ) + 2) * ((1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
        (((Polynomial.legendre (n + 2)).eval t : ℝ) : ℂ) / (z - (t : ℂ))) -
      (2 * (n : ℂ) + 3) * z * ((1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
        (((Polynomial.legendre (n + 1)).eval t : ℝ) : ℂ) / (z - (t : ℂ))) +
      ((n : ℂ) + 1) * ((1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
        (((Polynomial.legendre n).eval t : ℝ) : ℂ) / (z - (t : ℂ))) =
      (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
        (((n : ℂ) + 2) * ((((Polynomial.legendre (n + 2)).eval t : ℝ) : ℂ) / (z - (t : ℂ))) -
          ((2 * (n : ℂ) + 3) * z) *
            ((((Polynomial.legendre (n + 1)).eval t : ℝ) : ℂ) / (z - (t : ℂ))) +
          ((n : ℂ) + 1) * ((((Polynomial.legendre n).eval t : ℝ) : ℂ) / (z - (t : ℂ)))) := by
    rw [intervalIntegral.integral_add
        (((hint (n + 2)).const_mul ((n : ℂ) + 2)).sub
          ((hint (n + 1)).const_mul ((2 * (n : ℂ) + 3) * z)))
        ((hint n).const_mul ((n : ℂ) + 1)),
      intervalIntegral.integral_sub
        ((hint (n + 2)).const_mul ((n : ℂ) + 2))
        ((hint (n + 1)).const_mul ((2 * (n : ℂ) + 3) * z)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  rw [hcomb, hcongr, hint_P, mul_zero, mul_zero]

/-- Degree-shifted Bonnet three-term recurrence for `Complex.legendreQ` ($n \ge 1$):
$(n + 1) Q_{n+1}(z) - (2n + 1) z Q_n(z) + n Q_{n-1}(z) = 0$ for $z \notin [-1, 1]$. -/
theorem legendreQ_three_term_recurrence_sub_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ¬ InUnitCut z) :
    ((n : ℂ) + 1) * legendreQ (n + 1) z -
      (2 * (n : ℂ) + 1) * z * legendreQ n z +
      (n : ℂ) * legendreQ (n - 1) z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := legendreQ_three_term_recurrence k hz
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, show k + 1 + 1 = k + 2 by omega]
  push_cast
  linear_combination h

private lemma legendreQ_ode_zero (n : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    (1 - z ^ 2) * iteratedDeriv 2 (legendreQ n) z -
      2 * z * iteratedDeriv 1 (legendreQ n) z +
      (n : ℂ) * (n + 1) * legendreQ n z = 0 := by
  let P := Polynomial.legendre n
  let dP := Polynomial.derivative P
  let u : ℝ → ℂ := fun t ↦
    ((1 - (t : ℂ) ^ 2) * ((dP.eval t : ℝ) : ℂ)) / (z - (t : ℂ)) -
      ((1 - (t : ℂ) ^ 2) * ((P.eval t : ℝ) : ℂ)) / (z - (t : ℂ)) ^ 2
  let du : ℝ → ℂ := fun t ↦
    -2 * (1 - z ^ 2) * ((P.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 3 -
      2 * z * ((P.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 2 -
      (n : ℂ) * ((n : ℂ) + 1) * ((P.eval t : ℝ) : ℂ) / (z - (t : ℂ))
  have hu_deriv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt u (du t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hne := sub_ne_zero_of_not_inUnitCut hz ht
    have hd_sub : HasDerivAt (fun s : ℝ ↦ z - (s : ℂ)) (-1 : ℂ) t :=
      ((hasDerivAt_id t).ofReal_comp.const_sub z).congr_deriv (by simp)
    have hd_sub2 : HasDerivAt (fun s : ℝ ↦ (z - (s : ℂ)) ^ 2) (-2 * (z - (t : ℂ))) t := by
      rw [show (fun s : ℝ ↦ (z - (s : ℂ)) ^ 2) = ((fun s : ℝ ↦ z - (s : ℂ)) ^ 2) by rfl]
      exact (hd_sub.pow 2).congr_deriv (by ring)
    have hd_w : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) ^ 2) (-2 * (t : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t :=
        ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
      have h2 := h1.ofReal_comp
      simp only [ofReal_sub, ofReal_one, ofReal_pow, ofReal_mul, ofReal_neg, ofReal_ofNat] at h2
      exact h2
    have hd_P : HasDerivAt (fun s : ℝ ↦ ((P.eval s : ℝ) : ℂ)) ((dP.eval t : ℝ) : ℂ) t :=
      (P.hasDerivAt t).ofReal_comp
    have hd_dP : HasDerivAt (fun s : ℝ ↦ ((dP.eval s : ℝ) : ℂ))
        (((Polynomial.derivative dP).eval t : ℝ) : ℂ) t :=
      (dP.hasDerivAt t).ofReal_comp
    have hd1 := ((hd_w.mul hd_dP).div hd_sub hne)
    have hd2 := ((hd_w.mul hd_P).div hd_sub2 (pow_ne_zero 2 hne))
    refine (hd1.sub hd2).congr_deriv ?_
    have hode_real := Polynomial.iterate_derivative_legendre_eval_ode n 0 t
    simp only [zero_add, Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero,
      Function.iterate_succ_apply'] at hode_real
    have hode : (1 - (t : ℂ) ^ 2) * (((Polynomial.derivative dP).eval t : ℝ) : ℂ) -
        2 * (t : ℂ) * ((dP.eval t : ℝ) : ℂ) +
        (n : ℂ) * ((n : ℂ) + 1) * ((P.eval t : ℝ) : ℂ) = 0 := by
      have h := congr_arg (fun x : ℝ ↦ (x : ℂ)) hode_real
      simpa [P, dP] using h
    dsimp only [du, Pi.mul_apply]
    field_simp [hne]
    linear_combination (z - (t : ℂ)) ^ 2 * hode
  have hc_sub (k : ℕ) : ContinuousOn (fun t : ℝ ↦ ((P.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ k)
      (Set.Icc (-1) 1) :=
    (continuous_legendre_ofReal n).continuousOn.div
      ((continuousOn_const.sub continuous_ofReal.continuousOn).pow k)
      fun t ht ↦ pow_ne_zero k (sub_ne_zero_of_not_inUnitCut hz ht)
  have hc1 : ContinuousOn (fun t : ℝ ↦ -2 * (1 - z ^ 2) * (((P.eval t : ℝ) : ℂ) /
      (z - (t : ℂ)) ^ 3)) (Set.Icc (-1) 1) := continuousOn_const.mul (hc_sub 3)
  have hc2 : ContinuousOn (fun t : ℝ ↦ 2 * z * (((P.eval t : ℝ) : ℂ) /
      (z - (t : ℂ)) ^ 2)) (Set.Icc (-1) 1) := continuousOn_const.mul (hc_sub 2)
  have hc3 : ContinuousOn (fun t : ℝ ↦ (n : ℂ) * ((n : ℂ) + 1) * (((P.eval t : ℝ) : ℂ) /
      (z - (t : ℂ)) ^ 1)) (Set.Icc (-1) 1) := continuousOn_const.mul (hc_sub 1)
  have hdu_eq : du = fun t ↦
      -2 * (1 - z ^ 2) * (((P.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 3) -
        2 * z * (((P.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 2) -
        (n : ℂ) * ((n : ℂ) + 1) * (((P.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 1) := by
    ext t; dsimp only [du]; rw [pow_one]; ring
  have hint_du : IntervalIntegrable du volume (-1) 1 := by
    rw [hdu_eq]
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (hc1.sub hc2).sub hc3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hu_deriv hint_du
  have hu1 : u 1 = 0 := by simp [u]
  have hun1 : u (-1) = 0 := by simp [u]
  rw [hu1, hun1, sub_self, hdu_eq] at hftc
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ -2 * (1 - z ^ 2) *
      (((P.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 3)) volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ 2 * z *
      (((P.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 2)) volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ (n : ℂ) * ((n : ℂ) + 1) *
      (((P.eval t : ℝ) : ℂ) / (z - (t : ℂ)) ^ 1)) volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])
  rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  rw [iteratedDeriv_legendreQ_eq_integral n 2 hz, iteratedDeriv_legendreQ_eq_integral n 1 hz,
    legendreQ_def]
  dsimp only [P] at hftc
  have hfac2 : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num [Nat.factorial]
  have hfac1 : ((1 : ℕ).factorial : ℂ) = 1 := by norm_num [Nat.factorial]
  rw [hfac2, hfac1, show (2 + 1 : ℕ) = 3 by rfl, show (1 + 1 : ℕ) = 2 by rfl]
  simp only [pow_one] at hftc
  linear_combination -(1 / 2 : ℂ) * hftc

/-- Differentiated Legendre Sturm–Liouville ODE for `Complex.legendreQ`:
$(1 - z^2) Q_n^{(k+2)}(z) - 2(k + 1) z Q_n^{(k+1)}(z) + (n - k)(n + k + 1) Q_n^{(k)}(z) = 0$
for all $n, k \in \mathbb{N}$ and $z \notin [-1, 1]$. -/
theorem iteratedDeriv_legendreQ_ode (n k : ℕ) {z : ℂ} (hz : ¬ InUnitCut z) :
    (1 - z ^ 2) * iteratedDeriv (k + 2) (legendreQ n) z -
      2 * ((k : ℂ) + 1) * z * iteratedDeriv (k + 1) (legendreQ n) z +
      ((n : ℂ) - k) * ((n : ℂ) + k + 1) * iteratedDeriv k (legendreQ n) z = 0 := by
  induction k generalizing z with
  | zero =>
    simpa using legendreQ_ode_zero n hz
  | succ k ih =>
    let F : ℂ → ℂ := fun w ↦
      (1 - w ^ 2) * iteratedDeriv (k + 2) (legendreQ n) w -
        2 * ((k : ℂ) + 1) * w * iteratedDeriv (k + 1) (legendreQ n) w +
        ((n : ℂ) - k) * ((n : ℂ) + k + 1) * iteratedDeriv k (legendreQ n) w
    have hF_zero : (fun _ : ℂ ↦ (0 : ℂ)) =ᶠ[𝓝 z] F :=
      Filter.eventually_of_mem (isOpen_compl_inUnitCut.mem_nhds hz) fun w hw ↦ (ih hw).symm
    have hd_1 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z :=
      ((hasDerivAt_pow 2 z).const_sub 1).congr_deriv (by ring)
    have hd_2 : HasDerivAt (fun w : ℂ ↦ 2 * ((k : ℂ) + 1) * w) (2 * ((k : ℂ) + 1)) z :=
      ((hasDerivAt_id z).const_mul (2 * ((k : ℂ) + 1))).congr_deriv (by ring)
    have hdF : HasDerivAt F
        ((-2 * z * iteratedDeriv (k + 2) (legendreQ n) z +
            (1 - z ^ 2) * iteratedDeriv (k + 3) (legendreQ n) z) -
          (2 * ((k : ℂ) + 1) * iteratedDeriv (k + 1) (legendreQ n) z +
            2 * ((k : ℂ) + 1) * z * iteratedDeriv (k + 2) (legendreQ n) z) +
          ((n : ℂ) - k) * ((n : ℂ) + k + 1) * iteratedDeriv (k + 1) (legendreQ n) z) z :=
      ((hd_1.mul (hasDerivAt_iteratedDeriv_legendreQ n (k + 2) hz)).sub
        (hd_2.mul (hasDerivAt_iteratedDeriv_legendreQ n (k + 1) hz))).add
        ((hasDerivAt_iteratedDeriv_legendreQ n k hz).const_mul _)
    have h0 : (-2 * z * iteratedDeriv (k + 2) (legendreQ n) z +
          (1 - z ^ 2) * iteratedDeriv (k + 3) (legendreQ n) z) -
        (2 * ((k : ℂ) + 1) * iteratedDeriv (k + 1) (legendreQ n) z +
          2 * ((k : ℂ) + 1) * z * iteratedDeriv (k + 2) (legendreQ n) z) +
        ((n : ℂ) - k) * ((n : ℂ) + k + 1) * iteratedDeriv (k + 1) (legendreQ n) z = 0 :=
      (hdF.congr_of_eventuallyEq hF_zero).unique (hasDerivAt_const z 0)
    push_cast
    linear_combination h0

end Complex

end
