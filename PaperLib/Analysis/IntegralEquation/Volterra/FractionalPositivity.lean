module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Basic
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay

/-!
# Mittag-Leffler Resolvent Representation and Positivity for Fractional Volterra Equations

Develops the Mittag-Leffler resolvent integral operator and positivity preservation theorems for
linear and nonlinear weakly singular Volterra integral equations of order $\alpha \in (0, 1]$,
built on `Real.mittagLeffler`, `Real.mittagLefflerOne`, `MeasureTheory.riemannLiouvilleIntegral`,
and `MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable`:

1. **Riemann-Liouville action on one-parameter Mittag-Leffler kernels**: for $\alpha > 0$,
   $M \in \mathbb{R}$, and $t \ge 0$,
   $$(I_{0^+}^\alpha (s \mapsto E_\alpha(-M s^\alpha)))(t)
     = t^\alpha E_{\alpha, \alpha + 1}(-M t^\alpha), \qquad
     -M (I_{0^+}^\alpha (s \mapsto E_\alpha(-M s^\alpha)))(t)
     = E_\alpha(-M t^\alpha) - 1.$$
2. **Volterra Mittag-Leffler resolvent integral operator**:
   $$(R_{\alpha, M} H)(t)
     := \int_{(0, t)} (t - s)^{\alpha - 1} E_{\alpha, \alpha}(-M (t - s)^\alpha) H(s)\,ds,$$
   its nonnegativity for $0 < \alpha \le 1$, $M \ge 0$, and $H \ge 0$, continuity on $[0, T]$, and
   the resolvent integral equation
   $(R_{\alpha, M} H)(t) = (I_{0^+}^\alpha (H - M R_{\alpha, M} H))(t)$.
3. **Positivity and strict positivity preservation**: for $0 < \alpha \le 1$, $T \ge 0$,
   $u_0 \ge 0$ (respectively $u_0 > 0$), and continuous $a, b \ge 0$ on $[0, T]$, every continuous
   solution on $[0, T]$ of either
   $u(t) = u_0 + (I_{0^+}^\alpha (b - a \max(u, 0)))(t)$ or
   $u(t) = u_0 + (I_{0^+}^\alpha (b - a u))(t)$ satisfies $u(t) \ge 0$ (respectively $u(t) > 0$) on
   $[0, T]$.
4. **Explicit evaluation and sharpness witnesses**: exact evaluation of $R_{1/2, M}(c)(t)$ with
   closed form $2 c \sqrt{t} / \sqrt{\pi}$ at $M = 0$, and a negative initial-condition
   counterexample
   showing that $u_0 < 0$ can yield $u(t) < 0$.

## Main declarations

* `PaperLib.MeasureTheory.riemannLiouvilleIntegral_mittagLefflerOne_neg`: Riemann-Liouville
  integral and resolvent identity for $s \mapsto E_\alpha(-M s^\alpha)$.
* `PaperLib.MeasureTheory.volterraResolventIntegral`,
  `PaperLib.MeasureTheory.volterraResolventIntegral_def`,
  `PaperLib.MeasureTheory.volterraResolventIntegral_nonneg`,
  `PaperLib.MeasureTheory.continuousOn_volterraResolventIntegral`,
  `PaperLib.MeasureTheory.volterraResolventIntegral_eq_riemannLiouvilleIntegral_sub`: Volterra
  Mittag-Leffler resolvent integral operator and its analytical properties.
* `PaperLib.MeasureTheory.nonneg_of_volterra_sub_mul_nonneg`,
  `PaperLib.MeasureTheory.pos_of_volterra_sub_mul_nonneg`,
  `PaperLib.MeasureTheory.nonneg_of_volterra_linear_sub`,
  `PaperLib.MeasureTheory.pos_of_volterra_linear_sub`: nonnegativity and strict positivity
  preservation for damped nonlinear and linear Volterra equations.
* `PaperLib.MeasureTheory.volterraResolventIntegral_half_const`,
  `PaperLib.MeasureTheory.exists_neg_of_volterra_linear_sub_neg_init`: explicit order-$1/2$
  evaluation and negative-initial-value sharpness witness.
-/

public section

open Filter _root_.MeasureTheory Set
open scoped ENNReal Real Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Riemann-Liouville Action on One-Parameter Mittag-Leffler Kernels -/

private lemma rl_mlOne_term_eq {α M t s : ℝ} (hs : 0 < s) (n : ℕ) :
    ((t - s) ^ (α - 1) / Real.Gamma α) *
        ((-M * s ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1)) =
      ((-M) ^ n / Real.Gamma (α * (n : ℝ) + 1)) *
        (((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (α * (n : ℝ))) := by
  rw [mul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.le]
  ring

private lemma integral_rl_mlOne_term {α : ℝ} (hα : 0 < α) (M : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫ s in Ioo (0 : ℝ) t, ((t - s) ^ (α - 1) / Real.Gamma α) *
        ((-M * s ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1))) =
      t ^ α * ((-M * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (α + 1))) := by
  have hpos : 0 < α * (n : ℝ) + 1 := by positivity
  have hG_ne : Real.Gamma (α * (n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ rl_mlOne_term_eq hs.1 n,
    integral_const_mul]
  have hrl := riemannLiouvilleIntegral_sub_rpow (α := α) (β := α * (n : ℝ)) (a := 0) (x := t) hα
    (by linarith [show (0 : ℝ) ≤ α * (n : ℝ) by positivity]) ht
  rw [riemannLiouvilleIntegral_def] at hrl
  have hrl' : (∫ s in Ioo (0 : ℝ) t,
      ((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (α * (n : ℝ))) =
      Real.Gamma (α * (n : ℝ) + 1) / Real.Gamma (α * (n : ℝ) + (α + 1)) *
        t ^ (α + α * (n : ℝ)) := by
    simpa only [sub_zero, smul_eq_mul,
      show α + α * (n : ℝ) + 1 = α * (n : ℝ) + (α + 1) by ring] using hrl
  rw [hrl', mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le,
    show t ^ (α + α * (n : ℝ)) = t ^ α * t ^ (α * (n : ℝ)) by rw [Real.rpow_add ht]]
  field_simp [hG_ne]

/-- Riemann-Liouville fractional integral and algebraic resolvent identity for the one-parameter
Mittag-Leffler kernel $s \mapsto E_\alpha(-M s^\alpha)$ on $[0, \infty)$ for $\alpha > 0$:
$$(I_{0^+}^\alpha (s \mapsto E_\alpha(-M s^\alpha)))(t)
  = t^\alpha E_{\alpha, \alpha + 1}(-M t^\alpha)$$
and
$$-M (I_{0^+}^\alpha (s \mapsto E_\alpha(-M s^\alpha)))(t) = E_\alpha(-M t^\alpha) - 1.$$ -/
theorem riemannLiouvilleIntegral_mittagLefflerOne_neg {α : ℝ} (hα : 0 < α) (M : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    riemannLiouvilleIntegral α 0 (fun s ↦ Real.mittagLefflerOne α (-M * s ^ α)) t =
      t ^ α * Real.mittagLeffler α (α + 1) (-M * t ^ α) ∧
    -M * riemannLiouvilleIntegral α 0 (fun s ↦ Real.mittagLefflerOne α (-M * s ^ α)) t =
      Real.mittagLefflerOne α (-M * t ^ α) - 1 := by
  have hfirst : riemannLiouvilleIntegral α 0 (fun s ↦ Real.mittagLefflerOne α (-M * s ^ α)) t =
      t ^ α * Real.mittagLeffler α (α + 1) (-M * t ^ α) := by
    rcases ht.eq_or_lt with rfl | hpos
    · rw [riemannLiouvilleIntegral_same, Real.zero_rpow hα.ne', zero_mul]
    · let F : ℕ → ℝ → ℝ := fun n s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) *
        ((-M * s ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1))
      have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo 0 t) := fun n ↦ by
        have hpos_n : 0 < α * (n : ℝ) + 1 := by positivity
        have hrl_int := (ContinuousOn.riemannLiouvilleIntegrable (a := 0) (x := t)
          (f := fun s : ℝ ↦ s ^ (α * (n : ℝ))) hα
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by positivity)))
        rw [riemannLiouvilleIntegrable_iff] at hrl_int
        exact IntegrableOn.congr_fun
          (hrl_int.const_mul ((-M) ^ n / Real.Gamma (α * (n : ℝ) + 1)))
          (fun s hs ↦ (rl_mlOne_term_eq hs.1 n).symm) measurableSet_Ioo
      have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) t, ‖F n s‖ := by
        refine ((Real.hasSum_mittagLeffler hα (α + 1) (|M| * t ^ α)).summable.mul_left
          (t ^ α)).congr fun n ↦ ?_
        have habs := integral_rl_mlOne_term hα (-|M|) hpos n
        rw [neg_neg] at habs
        rw [← habs]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hs0 : 0 < s := hs.1
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hGn : 0 < Real.Gamma (α * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
        dsimp only [F]
        symm
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_pow, abs_mul, abs_neg,
          abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hGα,
          abs_of_nonneg (Real.rpow_nonneg hs0.le _), abs_of_pos hGn]
      have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
      have hint_eq : riemannLiouvilleIntegral α 0
            (fun s ↦ Real.mittagLefflerOne α (-M * s ^ α)) t =
          ∫ s in Ioo (0 : ℝ) t, ∑' n : ℕ, F n s := by
        rw [riemannLiouvilleIntegral_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        dsimp only [F]
        rw [smul_eq_mul, Real.mittagLefflerOne_def,
          ← (Real.hasSum_mittagLeffler hα 1 (-M * s ^ α)).tsum_eq, ← tsum_mul_left]
      have hsum_val : HasSum (fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) t, F n s)
          (t ^ α * Real.mittagLeffler α (α + 1) (-M * t ^ α)) := by
        rw [funext (integral_rl_mlOne_term hα M hpos)]
        exact (Real.hasSum_mittagLeffler hα (α + 1) (-M * t ^ α)).mul_left _
      rw [hint_eq, htsum.unique hsum_val]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, ← mul_assoc, Real.mul_mittagLeffler_add_left hα 1 (-M * t ^ α),
    Real.Gamma_one, inv_one, Real.mittagLefflerOne_def]

/-! ### 2. Volterra Mittag-Leffler Resolvent Integral Operator -/

/-- Volterra Mittag-Leffler resolvent integral operator of order $\alpha$ and damping $M$:
$$(R_{\alpha, M} H)(t)
  := \int_{(0, t)} (t - s)^{\alpha - 1} E_{\alpha, \alpha}(-M (t - s)^\alpha) H(s)\,ds.$$ -/
@[expose] noncomputable def volterraResolventIntegral (α M : ℝ) (H : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (-M * (t - s) ^ α) * H s

/-- Definitional unfolding of `MeasureTheory.volterraResolventIntegral`. -/
lemma volterraResolventIntegral_def (α M : ℝ) (H : ℝ → ℝ) (t : ℝ) :
    volterraResolventIntegral α M H t =
      ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (-M * (t - s) ^ α) * H s :=
  rfl

/-- Nonnegativity of `MeasureTheory.volterraResolventIntegral` for $0 < \alpha \le 1$, $M \ge 0$,
$t \ge 0$, and $H \ge 0$ on $(0, t)$. -/
theorem volterraResolventIntegral_nonneg {α M t : ℝ} {H : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hH : ∀ s ∈ Ioo 0 t, 0 ≤ H s) :
    0 ≤ volterraResolventIntegral α M H t := by
  rcases ht.eq_or_lt with rfl | _
  · simp [volterraResolventIntegral_def]
  · rw [volterraResolventIntegral_def]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hml : 0 < Real.mittagLeffler α α (-M * (t - s) ^ α) := by
      rw [neg_mul]
      exact Real.mittagLeffler_neg_pos hα0 hα1 le_rfl (by positivity)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hts.le _) hml.le) (hH s hs)

private lemma exists_continuous_extension_Icc {T : ℝ} {H : ℝ → ℝ} (hT : 0 ≤ T)
    (hH : ContinuousOn H (Icc 0 T)) :
    ∃ Hext : ℝ → ℝ, Continuous Hext ∧ EqOn Hext H (Icc 0 T) ∧ ∃ C ≥ 0, ∀ t, |Hext t| ≤ C := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min T t)
  have hmem : ∀ t, clamp t ∈ Icc 0 T := fun t ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hcont : Continuous fun t ↦ H (clamp t) :=
    hH.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  refine ⟨fun t ↦ H (clamp t), hcont, fun t ht ↦ ?_, C,
    (norm_nonneg (H 0)).trans (hC 0 ⟨le_rfl, hT⟩), fun t ↦ ?_⟩
  · simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  · simpa [Real.norm_eq_abs] using hC (clamp t) (hmem t)

/-- Continuity of `MeasureTheory.volterraResolventIntegral α M H` on $[0, T]$ for
$\alpha > 0$, $M \in \mathbb{R}$, $T \ge 0$, and $H$ continuous on $[0, T]$. -/
theorem continuousOn_volterraResolventIntegral {α T : ℝ} (M : ℝ) {H : ℝ → ℝ}
    (hα0 : 0 < α) (hT : 0 ≤ T)
    (hH : ContinuousOn H (Icc 0 T)) :
    ContinuousOn (volterraResolventIntegral α M H) (Icc 0 T) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [continuousOn_singleton]
  · obtain ⟨Hext, hHext_cont, hHext_eq, C₂, hC₂_nn, hHext_le⟩ :=
      exists_continuous_extension_Icc hT hH
    have hml_cont : ContinuousOn (fun u : ℝ ↦ Real.mittagLeffler α α (-M * u ^ α)) (Icc 0 T) :=
      (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hml_cont
    have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 ⟨le_rfl, hT⟩)
    let μ : Measure ℝ := volume.restrict (Ioo 0 T)
    let F : ℝ → ℝ → ℝ := fun t u ↦
      (Ioo 0 t).indicator
        (fun u ↦ u ^ (α - 1) * Real.mittagLeffler α α (-M * u ^ α) * Hext (t - u)) u
    have hdom : Integrable (fun u : ℝ ↦ (C₁ * C₂) * u ^ (α - 1)) μ := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 T :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp h0).const_mul _
    have hcont : Continuous (fun t ↦ ∫ u, F t u ∂μ) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      refine continuousAt_of_dominated ?_ ?_ hdom ?_
      · refine Eventually.of_forall fun t ↦ AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
        have hm1 : Measurable fun u : ℝ ↦ u ^ (α - 1) := measurable_id.pow_const _
        have hm2 : Measurable fun u : ℝ ↦ Real.mittagLeffler α α (-M * u ^ α) :=
          (Real.contDiff_mittagLeffler hα0 α).continuous.measurable.comp
            (measurable_const.mul (measurable_id.pow_const _))
        exact ((hm1.mul hm2).aestronglyMeasurable).mul
          (hHext_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · refine Eventually.of_forall fun t ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        by_cases hut : u ∈ Ioo 0 t
        · simp only [F, indicator_of_mem hut, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
          have hbd1 : |Real.mittagLeffler α α (-M * u ^ α)| ≤ C₁ := by
            simpa [Real.norm_eq_abs] using hC₁ u (Ioo_subset_Icc_self hu)
          calc u ^ (α - 1) * |Real.mittagLeffler α α (-M * u ^ α)| * |Hext (t - u)|
              ≤ u ^ (α - 1) * C₁ * C₂ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hbd1 (Real.rpow_nonneg hu.1.le _))
                  (hHext_le _) (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hu.1.le _) hC₁_nn)
            _ = (C₁ * C₂) * u ^ (α - 1) := by ring
        · simp only [F, indicator_of_notMem hut, norm_zero]
          exact mul_nonneg (mul_nonneg hC₁_nn hC₂_nn) (Real.rpow_nonneg hu.1.le _)
      · have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t₀ := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with u hu hne'
        rcases lt_or_gt_of_ne hne' with hlt_u | hgt_u
        · have hcont_pt : ContinuousAt
              (fun t ↦ u ^ (α - 1) * Real.mittagLeffler α α (-M * u ^ α) * Hext (t - u)) t₀ :=
            continuousAt_const.mul (hHext_cont.continuousAt.comp
              (continuousAt_id.sub continuousAt_const))
          refine hcont_pt.congr ?_
          filter_upwards [Ioi_mem_nhds hlt_u] with t ht
          dsimp only [F]
          rw [indicator_of_mem (s := Ioo 0 t) ⟨hu.1, mem_Ioi.mp ht⟩]
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [Iio_mem_nhds hgt_u] with t ht
          dsimp only [F]
          rw [indicator_of_notMem (s := Ioo 0 t) fun h ↦ by linarith [h.2, mem_Iio.mp ht]]
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [volterraResolventIntegral_def]
    · have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u ↦ u ^ (α - 1) * Real.mittagLeffler α α (-M * u ^ α) * Hext (t - u)) t
        (a := 0) (b := t)
      simp only [sub_self, sub_zero] at hcomp
      rw [volterraResolventIntegral_def]
      have h1 : (∫ s in Ioo 0 t,
            (t - s) ^ (α - 1) * Real.mittagLeffler α α (-M * (t - s) ^ α) * H s) =
          ∫ s in Ioo 0 t,
            (t - s) ^ (α - 1) * Real.mittagLeffler α α (-M * (t - s) ^ α) *
              Hext (t - (t - s)) :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [sub_sub_cancel, hHext_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩]
      rw [h1]; symm
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht_pos.le,
        ← intervalIntegral.integral_of_le ht_pos.le, ← hcomp]

private lemma resolvent_inner_identity {α M t s : ℝ} (hα : 0 < α) (hst : s < t) :
    (∫ τ in Ioo s t, ((t - τ) ^ (α - 1) / Real.Gamma α) *
        ((τ - s) ^ (α - 1) * Real.mittagLeffler α α (-M * (τ - s) ^ α))) =
      (t - s) ^ (α + α - 1) * Real.mittagLeffler α (α + α) (-M * (t - s) ^ α) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun ξ ↦ ((t - s - ξ) ^ (α - 1) / Real.Gamma α) *
      (ξ ^ (α - 1) * Real.mittagLeffler α α (-M * ξ ^ α))) s (a := s) (b := t)
  simp only [sub_self] at hcomp
  have hrl := PaperLib.Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self hα hα (-M) hts
  rw [riemannLiouvilleIntegral_def] at hrl
  have hshift : (∫ τ in Ioo s t, ((t - τ) ^ (α - 1) / Real.Gamma α) *
        ((τ - s) ^ (α - 1) * Real.mittagLeffler α α (-M * (τ - s) ^ α))) =
      ∫ ξ in Ioo 0 (t - s), (((t - s) - ξ) ^ (α - 1) / Real.Gamma α) *
        (ξ ^ (α - 1) * Real.mittagLeffler α α (-M * ξ ^ α)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hst.le, ← intervalIntegral.integral_of_le hts.le,
      ← hcomp]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [show t - s - (τ - s) = t - τ by ring]
  rw [hshift]; simpa only [smul_eq_mul] using hrl

private lemma rl_volterraResolventIntegral_eq {α T : ℝ} (M : ℝ) {H : ℝ → ℝ}
    (hα0 : 0 < α)
    (hH : ContinuousOn H (Icc 0 T)) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    riemannLiouvilleIntegral α 0 (volterraResolventIntegral α M H) t =
      ∫ s in Ioo 0 t,
        ((t - s) ^ (α + α - 1) * Real.mittagLeffler α (α + α) (-M * (t - s) ^ α)) * H s := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦
    ((t - p.1) ^ (α - 1) / Real.Gamma α) *
      ((p.1 - p.2) ^ (α - 1) * Real.mittagLeffler α α (-M * (p.1 - p.2) ^ α)) * H p.2
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hml_cont : ContinuousOn (fun u : ℝ ↦ Real.mittagLeffler α α (-M * u ^ α)) (Icc 0 T) :=
    (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hml_cont
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 ⟨le_rfl, ht0.le.trans htT⟩)
  have hC₂_nn : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0 ⟨le_rfl, ht0.le.trans htT⟩)
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (α - 1) / Real.Gamma α :=
      ((measurable_const.sub measurable_fst).pow_const _).div_const _
    have hm2 : Measurable fun p : ℝ × ℝ ↦
        (p.1 - p.2) ^ (α - 1) * Real.mittagLeffler α α (-M * (p.1 - p.2) ^ α) :=
      ((measurable_fst.sub measurable_snd).pow_const _).mul
        ((Real.contDiff_mittagLeffler hα0 α).continuous.measurable.comp
          (measurable_const.mul ((measurable_fst.sub measurable_snd).pow_const _)))
    have hmH : AEStronglyMeasurable H μ :=
      (hH.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right htT))).aestronglyMeasurable
        measurableSet_Ioo
    exact ((hm1.mul hm2).aestronglyMeasurable).mul hmH.comp_snd
  let B : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦
    ENNReal.ofReal ((C₁ * C₂ / Real.Gamma α) * (t - p.1) ^ (α - 1) * (p.1 - p.2) ^ (α - 1))
  have hB_meas : Measurable B :=
    (((measurable_const.mul ((measurable_const.sub measurable_fst).pow_const _)).mul
      ((measurable_fst.sub measurable_snd).pow_const _)).ennreal_ofReal).indicator hS
  have hK_int : Integrable K (μ.prod μ) := by
    refine ⟨hK_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle : ∫⁻ p, ‖K p‖ₑ ∂(μ.prod μ) ≤ ∫⁻ p, B p ∂(μ.prod μ) := by
      rw [lintegral_prod _ hK_meas.eNorm, lintegral_prod _ hB_meas.aemeasurable]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      by_cases hpS : (x, y) ∈ S
      · simp only [K, B, indicator_of_mem hpS, S, mem_ofPred_eq] at hpS ⊢
        have htp1 : 0 < t - x := sub_pos.mpr hx.2
        have hp12 : 0 < x - y := sub_pos.mpr hpS
        have hp2T : y ∈ Icc 0 T := ⟨hy.1.le, hy.2.le.trans htT⟩
        have hp12T : x - y ∈ Icc 0 T := ⟨hp12.le, by linarith [hx.2, hy.1, htT]⟩
        have hbd1 : |Real.mittagLeffler α α (-M * (x - y) ^ α)| ≤ C₁ := by
          simpa [Real.norm_eq_abs] using hC₁ (x - y) hp12T
        have hbd2 : |H y| ≤ C₂ := by simpa [Real.norm_eq_abs] using hC₂ y hp2T
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos htp1 _), abs_of_pos hG,
          abs_of_pos (Real.rpow_pos_of_pos hp12 _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (t - x) ^ (α - 1) / Real.Gamma α *
              ((x - y) ^ (α - 1) * |Real.mittagLeffler α α (-M * (x - y) ^ α)|) * |H y|
            ≤ (t - x) ^ (α - 1) / Real.Gamma α * ((x - y) ^ (α - 1) * C₁) * C₂ := by
              gcongr
          _ = (C₁ * C₂ / Real.Gamma α) * (t - x) ^ (α - 1) * (x - y) ^ (α - 1) := by ring
      · simp [K, B, indicator_of_notMem hpS]
    refine hle.trans_lt ?_
    rw [lintegral_prod _ hB_meas.aemeasurable]
    have hinner_t : ∀ τ ∈ Ioo 0 t,
        ∫⁻ s, B (τ, s) ∂μ ≤ ENNReal.ofReal ((C₁ * C₂ / Real.Gamma α) *
          (t - τ) ^ (α - 1) * (t ^ α / α)) := by
      intro τ hτ
      have hcongr : ∫⁻ s, B (τ, s) ∂μ =
          ∫⁻ s in Ioo 0 τ, ENNReal.ofReal ((C₁ * C₂ / Real.Gamma α) *
            (t - τ) ^ (α - 1) * (τ - s) ^ (α - 1)) := by
        have h1 : ∫⁻ s, B (τ, s) ∂μ =
            ∫⁻ s in Ioo 0 t, (Ioo 0 τ).indicator
              (fun s ↦ ENNReal.ofReal ((C₁ * C₂ / Real.Gamma α) *
                (t - τ) ^ (α - 1) * (τ - s) ^ (α - 1))) s :=
          setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            by_cases hsτ : s < τ
            · simp [B, S, hsτ, indicator_of_mem (show s ∈ Ioo 0 τ from ⟨hs.1, hsτ⟩)]
            · simp [B, S, hsτ, show s ∉ Ioo 0 τ from fun h ↦ hsτ h.2]
        rw [h1, lintegral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le)]
      rw [hcongr]
      have hsub_on : IntegrableOn (fun s : ℝ ↦ (τ - s) ^ (α - 1)) (Ioo 0 τ) volume := by
        have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 τ :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h1 : IntervalIntegrable (fun s : ℝ ↦ (τ - s) ^ (α - 1)) volume 0 τ := by
          simpa [sub_self] using (h0.comp_sub_left τ).symm
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.1.le).mp h1
      have hpow_int : ∫⁻ s in Ioo 0 τ, ENNReal.ofReal ((τ - s) ^ (α - 1)) =
          ENNReal.ofReal (τ ^ α / α) := by
        have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 τ)] fun s ↦ (τ - s) ^ (α - 1) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
        rw [← ofReal_integral_eq_lintegral_ofReal hsub_on hnn, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hτ.1.le,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) τ, sub_self,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα0.ne',
          sub_zero, sub_zero]
      have hrew : ∫⁻ s in Ioo 0 τ, ENNReal.ofReal ((C₁ * C₂ / Real.Gamma α) *
            (t - τ) ^ (α - 1) * (τ - s) ^ (α - 1)) =
          ENNReal.ofReal ((C₁ * C₂ / Real.Gamma α) * (t - τ) ^ (α - 1)) *
            ∫⁻ s in Ioo 0 τ, ENNReal.ofReal ((τ - s) ^ (α - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity)
            (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)), mul_assoc]
      rw [hrew, hpow_int, ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
        (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hτ_coeff : 0 ≤ C₁ * C₂ / Real.Gamma α * (t - τ) ^ (α - 1) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)
      have hτ_le : τ ^ α / α ≤ t ^ α / α := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hτ.1.le hτ.2.le hα0.le) hα0.le
      exact mul_le_mul_of_nonneg_left hτ_le hτ_coeff
    have houter : ∫⁻ τ, ∫⁻ s, B (τ, s) ∂μ ∂μ ≤
        ENNReal.ofReal ((C₁ * C₂ / Real.Gamma α) * (t ^ α / α) * (t ^ α / α)) := by
      calc ∫⁻ τ, ∫⁻ s, B (τ, s) ∂μ ∂μ
          ≤ ∫⁻ τ in Ioo 0 t, ENNReal.ofReal ((C₁ * C₂ / Real.Gamma α) *
              (t - τ) ^ (α - 1) * (t ^ α / α)) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ; exact hinner_t τ hτ
        _ = ENNReal.ofReal ((C₁ * C₂ / Real.Gamma α) * (t ^ α / α)) *
              ∫⁻ τ in Ioo 0 t, ENNReal.ofReal ((t - τ) ^ (α - 1)) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
              rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
        _ = ENNReal.ofReal ((C₁ * C₂ / Real.Gamma α) * (t ^ α / α) * (t ^ α / α)) := by
            have hsub_on : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α - 1)) (Ioo 0 t) volume := by
              have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 t :=
                intervalIntegral.intervalIntegrable_rpow' (by linarith)
              have h1 : IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (α - 1)) volume 0 t := by
                simpa [sub_self] using (h0.comp_sub_left t).symm
              exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp h1
            have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] fun τ ↦ (t - τ) ^ (α - 1) := by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
              exact Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _
            rw [← ofReal_integral_eq_lintegral_ofReal hsub_on hnn, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le ht0.le,
              intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) t, sub_self,
              integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα0.ne',
              sub_zero, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    exact houter.trans_lt ENNReal.ofReal_lt_top
  have hslice_τ : ∀ τ ∈ Ioo 0 t,
      ∫ s, K (τ, s) ∂μ = ((t - τ) ^ (α - 1) / Real.Gamma α) *
        volterraResolventIntegral α M H τ := by
    intro τ hτ
    have h1 : ∫ s, K (τ, s) ∂μ = ∫ s in Ioo 0 t, (Ioo 0 τ).indicator
        (fun s ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) *
          ((τ - s) ^ (α - 1) * Real.mittagLeffler α α (-M * (τ - s) ^ α)) * H s) s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        by_cases hsτ : s < τ
        · simp [K, S, hsτ, indicator_of_mem (show s ∈ Ioo 0 τ from ⟨hs.1, hsτ⟩)]
        · simp [K, S, hsτ, show s ∉ Ioo 0 τ from fun h ↦ hsτ h.2]
    rw [h1, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le),
      volterraResolventIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  have hslice_s : ∀ s ∈ Ioo 0 t,
      ∫ τ, K (τ, s) ∂μ =
        ((t - s) ^ (α + α - 1) * Real.mittagLeffler α (α + α) (-M * (t - s) ^ α)) * H s := by
    intro s hs
    have h1 : ∫ τ, K (τ, s) ∂μ = ∫ τ in Ioo 0 t, (Ioo s t).indicator
        (fun τ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) *
          ((τ - s) ^ (α - 1) * Real.mittagLeffler α α (-M * (τ - s) ^ α)) * H s) τ :=
      setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
        by_cases hsτ : s < τ
        · simp [K, S, hsτ, indicator_of_mem (show τ ∈ Ioo s t from ⟨hsτ, hτ.2⟩)]
        · simp [K, S, hsτ, show τ ∉ Ioo s t from fun h ↦ hsτ h.1]
    rw [h1, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
      integral_mul_const, resolvent_inner_identity hα0 hs.2]
  rw [riemannLiouvilleIntegral_def]
  have hL : (∫ τ in Ioo 0 t, ((t - τ) ^ (α - 1) / Real.Gamma α) •
        volterraResolventIntegral α M H τ) =
      ∫ τ, ∫ s, K (τ, s) ∂μ ∂μ :=
    setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
      rw [smul_eq_mul, hslice_τ τ hτ]
  have hR : (∫ s in Ioo 0 t,
        ((t - s) ^ (α + α - 1) * Real.mittagLeffler α (α + α) (-M * (t - s) ^ α)) * H s) =
      ∫ s, ∫ τ, K (τ, s) ∂μ ∂μ :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (hslice_s s hs).symm
  rw [hL, hR]; exact integral_integral_swap (f := Function.curry K) hK_int

private lemma integrableOn_rpow_two_sub_mul_mittagLeffler {α M T t : ℝ}
    (hα0 : 0 < α) (ht0 : 0 < t) (htT : t ≤ T) {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 T)) :
    IntegrableOn
      (fun s ↦ (t - s) ^ (α + α - 1) * Real.mittagLeffler α (α + α) (-M * (t - s) ^ α) * H s)
      (Ioo 0 t) := by
  have hprod_cont : ContinuousOn
      (fun s ↦ Real.mittagLeffler α (α + α) (-M * (t - s) ^ α) * H s) (Icc 0 t) := by
    have hm : ContinuousOn
        (fun s : ℝ ↦ Real.mittagLeffler α (α + α) (-M * (t - s) ^ α)) (Icc 0 t) :=
      (Real.contDiff_mittagLeffler hα0 (α + α)).continuous.comp_continuousOn
        (continuousOn_const.mul
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun _ _ ↦ Or.inr hα0.le))
    exact hm.mul (hH.mono (Icc_subset_Icc_right htT))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hprod_cont
  have hpow_int : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α + α - 1)) (Ioo 0 t) volume := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α + α - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α + α - 1)) volume 0 t := by
      simpa [sub_self] using (h0.comp_sub_left t).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp h1
  refine (hpow_int.const_mul (max C 0)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hp : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (α + α - 1)) (Ioo 0 t) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne')
    exact (hp.mul (hprod_cont.mono Ioo_subset_Icc_self)).congr fun s _ ↦ by
      dsimp only [Pi.mul_apply]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hts _)]
    have hbd := (hC s (Ioo_subset_Icc_self hs)).trans (le_max_left C 0)
    rw [Real.norm_eq_abs] at hbd
    calc (t - s) ^ (α + α - 1) *
          |Real.mittagLeffler α (α + α) (-M * (t - s) ^ α)| * |H s|
        = (t - s) ^ (α + α - 1) *
            |Real.mittagLeffler α (α + α) (-M * (t - s) ^ α) * H s| := by
          rw [abs_mul, mul_assoc]
      _ ≤ (t - s) ^ (α + α - 1) * max C 0 :=
          mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hts.le _)
      _ = max C 0 * (t - s) ^ (α + α - 1) := mul_comm _ _

/-- Resolvent integral equation satisfied by `MeasureTheory.volterraResolventIntegral`: for
$\alpha > 0$, $M \in \mathbb{R}$, $T \ge 0$, and $H$ continuous on $[0, T]$,
$$(R_{\alpha, M} H)(t) = (I_{0^+}^\alpha (H - M R_{\alpha, M} H))(t)
  \qquad \text{for all } t \in [0, T].$$ -/
theorem volterraResolventIntegral_eq_riemannLiouvilleIntegral_sub {α T : ℝ} (M : ℝ) {H : ℝ → ℝ}
    (hα0 : 0 < α) (hT : 0 ≤ T)
    (hH : ContinuousOn H (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      volterraResolventIntegral α M H t =
        riemannLiouvilleIntegral α 0 (fun s ↦ H s - M * volterraResolventIntegral α M H s) t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [volterraResolventIntegral_def]
  · have hres_cont : ContinuousOn (volterraResolventIntegral α M H) (Icc 0 T) :=
      continuousOn_volterraResolventIntegral M hα0 hT hH
    have hH_int : RiemannLiouvilleIntegrable α 0 H t :=
      (hH.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
    have hR_int : RiemannLiouvilleIntegrable α 0 (volterraResolventIntegral α M H) t :=
      (hres_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
    have hsub_eq : riemannLiouvilleIntegral α 0
          (fun s ↦ H s - M * volterraResolventIntegral α M H s) t =
        riemannLiouvilleIntegral α 0 H t -
          M * riemannLiouvilleIntegral α 0 (volterraResolventIntegral α M H) t := by
      change riemannLiouvilleIntegral α 0 (H - M • volterraResolventIntegral α M H) t = _
      rw [riemannLiouvilleIntegral_sub hH_int (hR_int.smul M),
        riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    rw [hsub_eq, rl_volterraResolventIntegral_eq M hα0 hH ht_pos ht.2,
      riemannLiouvilleIntegral_def, ← integral_const_mul,
      ← integral_sub hH_int
        ((integrableOn_rpow_two_sub_mul_mittagLeffler hα0 ht_pos ht.2 hH).const_mul M),
      volterraResolventIntegral_def]
    refine (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_).symm
    simp only [smul_eq_mul]
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hshift := Real.mul_mittagLeffler_add_left hα0 α (-M * (t - s) ^ α)
    have hpow : (t - s) ^ (α + α - 1) = (t - s) ^ (α - 1) * (t - s) ^ α := by
      rw [← Real.rpow_add hts]; congr 1; ring
    have hker : ((t - s) ^ (α - 1) / Real.Gamma α) -
          M * ((t - s) ^ (α + α - 1) * Real.mittagLeffler α (α + α) (-M * (t - s) ^ α)) =
        (t - s) ^ (α - 1) * Real.mittagLeffler α α (-M * (t - s) ^ α) := by
      rw [hpow]
      have h1 : M * ((t - s) ^ (α - 1) * (t - s) ^ α *
            Real.mittagLeffler α (α + α) (-M * (t - s) ^ α)) =
          -(t - s) ^ (α - 1) * ((-M * (t - s) ^ α) *
            Real.mittagLeffler α (α + α) (-M * (t - s) ^ α)) := by ring
      rw [h1, hshift]; ring
    calc ((t - s) ^ (α - 1) / Real.Gamma α) * H s -
          M * ((t - s) ^ (α + α - 1) * Real.mittagLeffler α (α + α) (-M * (t - s) ^ α) * H s)
        = (((t - s) ^ (α - 1) / Real.Gamma α) -
            M * ((t - s) ^ (α + α - 1) * Real.mittagLeffler α (α + α) (-M * (t - s) ^ α))) *
            H s := by ring
      _ = (t - s) ^ (α - 1) * Real.mittagLeffler α α (-M * (t - s) ^ α) * H s := by rw [hker]

/-! ### 3. Positivity Preservation for Damped Nonlinear and Linear Volterra Equations -/

private lemma volterra_sub_eq_resolvent {α T u₀ : ℝ} {b a u : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T) (hu₀ : 0 ≤ u₀)
    (hb_cont : ContinuousOn b (Icc 0 T)) (hb_nn : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (ha_cont : ContinuousOn a (Icc 0 T))
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_eq : ∀ t ∈ Icc 0 T,
      u t = u₀ + riemannLiouvilleIntegral α 0 (fun s ↦ b s - a s * max (u s) 0) t) :
    ∃ M > 0, (∀ s ∈ Icc 0 T, a s ≤ M) ∧ ∀ t ∈ Icc 0 T,
      u t = Real.mittagLefflerOne α (-M * t ^ α) * u₀ +
        volterraResolventIntegral α M (fun s ↦ b s + (M - a s) * max (u s) 0) t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_cont
  let M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  have ha_le_M : ∀ s ∈ Icc 0 T, a s ≤ M := fun s hs ↦ by
    have h1 : a s ≤ C := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC s hs)
    have h2 : C ≤ max C 0 := le_max_left C 0
    dsimp only [M]; linarith
  let H : ℝ → ℝ := fun s ↦ b s + (M - a s) * max (u s) 0
  have hH_cont : ContinuousOn H (Icc 0 T) :=
    hb_cont.add ((continuousOn_const.sub ha_cont).mul
      ((continuous_id.max continuous_const).comp_continuousOn hu_cont))
  have hH_nn : ∀ s ∈ Icc 0 T, 0 ≤ H s := fun s hs ↦
    add_nonneg (hb_nn s hs)
      (mul_nonneg (sub_nonneg.mpr (ha_le_M s hs)) (le_max_right _ _))
  let v : ℝ → ℝ := fun t ↦
    Real.mittagLefflerOne α (-M * t ^ α) * u₀ + volterraResolventIntegral α M H t
  have hv_nn : ∀ t ∈ Icc 0 T, 0 ≤ v t := fun t ht ↦ by
    have hml : 0 < Real.mittagLefflerOne α (-M * t ^ α) := by
      rw [Real.mittagLefflerOne_def, neg_mul]
      exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 (mul_nonneg hM_pos.le (Real.rpow_nonneg ht.1 _))
    exact add_nonneg (mul_nonneg hml.le hu₀)
      (volterraResolventIntegral_nonneg hα0 hα1 hM_pos.le ht.1 fun s hs ↦
        hH_nn s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  have hv_cont : ContinuousOn v (Icc 0 T) := by
    have hml_cont : ContinuousOn (fun t : ℝ ↦ Real.mittagLefflerOne α (-M * t ^ α) * u₀) (Icc 0 T)
      :=
      ((Real.contDiff_mittagLeffler hα0 1).continuous.comp_continuousOn
        (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))).mul
        continuousOn_const
    exact hml_cont.add (continuousOn_volterraResolventIntegral M hα0 hT hH_cont)
  have hv_eq : ∀ t ∈ Icc 0 T,
      v t = u₀ + riemannLiouvilleIntegral α 0 (fun s ↦ H s - M * v s) t := by
    intro t ht
    have hml_id := (riemannLiouvilleIntegral_mittagLefflerOne_neg hα0 M ht.1).2
    have hml_sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hml_int : RiemannLiouvilleIntegrable α 0
        (fun s ↦ Real.mittagLefflerOne α (-M * s ^ α)) t := by
      have hcont_ml : ContinuousOn (fun s : ℝ ↦ Real.mittagLefflerOne α (-M * s ^ α)) (Icc 0 t) :=
        (Real.contDiff_mittagLeffler hα0 1).continuous.comp_continuousOn
          (continuousOn_const.mul
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))
      exact hcont_ml.riemannLiouvilleIntegrable hα0
    have hml_term : Real.mittagLefflerOne α (-M * t ^ α) * u₀ =
        u₀ + riemannLiouvilleIntegral α 0
          (fun s ↦ -(M * (Real.mittagLefflerOne α (-M * s ^ α) * u₀))) t := by
      have h1 : Real.mittagLefflerOne α (-M * t ^ α) * u₀ =
          u₀ + (-M * riemannLiouvilleIntegral α 0
            (fun s ↦ Real.mittagLefflerOne α (-M * s ^ α)) t) * u₀ := by
        rw [hml_id]; ring
      rw [h1]
      congr 1
      have hfn : (fun s ↦ -(M * (Real.mittagLefflerOne α (-M * s ^ α) * u₀))) =
          (-M * u₀) • fun s ↦ Real.mittagLefflerOne α (-M * s ^ α) := by
        ext s; simp [Pi.smul_apply]; ring
      rw [hfn, riemannLiouvilleIntegral_const_smul, smul_eq_mul]; ring
    have hres_term :=
      volterraResolventIntegral_eq_riemannLiouvilleIntegral_sub M hα0 hT hH_cont t ht
    have hres_int : RiemannLiouvilleIntegrable α 0
        (fun s ↦ H s - M * volterraResolventIntegral α M H s) t :=
      ((hH_cont.mono hml_sub).sub (continuousOn_const.mul
        ((continuousOn_volterraResolventIntegral M hα0 hT hH_cont).mono
          hml_sub))).riemannLiouvilleIntegrable hα0
    have hml_term_int : RiemannLiouvilleIntegrable α 0
        (fun s ↦ -(M * (Real.mittagLefflerOne α (-M * s ^ α) * u₀))) t := by
      have hfn : (fun s ↦ -(M * (Real.mittagLefflerOne α (-M * s ^ α) * u₀))) =
          (-M * u₀) • fun s ↦ Real.mittagLefflerOne α (-M * s ^ α) := by
        ext s; simp [Pi.smul_apply]; ring
      rw [hfn]; exact hml_int.smul _
    have hsum_fn : (fun s ↦ -(M * (Real.mittagLefflerOne α (-M * s ^ α) * u₀))) +
        (fun s ↦ H s - M * volterraResolventIntegral α M H s) =
        fun s ↦ H s - M * v s := by
      ext s; dsimp only [Pi.add_apply, v]; ring
    dsimp only [v]
    rw [hml_term, hres_term, add_assoc, ← riemannLiouvilleIntegral_add hml_term_int hres_int,
      hsum_fn]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let w : ℝ → ℝ := fun t ↦ |u t - v t|
  have hw_cont : ContinuousOn w (Icc 0 T) := (hu_cont.sub hv_cont).abs
  have hw_step : ∀ r ∈ Ioc 0 T,
      w r ≤ 0 + (M / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * w s := by
    intro r hr
    have hr_cc : r ∈ Icc 0 T := Ioc_subset_Icc_self hr
    have hr_sub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
    have hu_int : RiemannLiouvilleIntegrable α 0
        (fun s ↦ b s - a s * max (u s) 0) r :=
      ((hb_cont.mono hr_sub).sub ((ha_cont.mono hr_sub).mul
        ((continuous_id.max continuous_const).comp_continuousOn
          (hu_cont.mono hr_sub)))).riemannLiouvilleIntegrable hα0
    have hv_int : RiemannLiouvilleIntegrable α 0 (fun s ↦ H s - M * v s) r :=
      ContinuousOn.riemannLiouvilleIntegrable hα0
        ((hH_cont.mono hr_sub).sub (continuousOn_const.mul (hv_cont.mono hr_sub)))
    have hdiff : u r - v r =
        riemannLiouvilleIntegral α 0 (fun s ↦ M * (v s - max (u s) 0)) r := by
      rw [hu_eq r hr_cc, hv_eq r hr_cc, add_sub_add_left_eq_sub,
        ← riemannLiouvilleIntegral_sub hu_int hv_int]
      refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
      dsimp only [Pi.sub_apply, H]; ring
    have hdom : Integrable (fun s ↦ (M / Real.Gamma α) * ((r - s) ^ (α - 1) * w s))
        (volume.restrict (Ioo 0 r)) := by
      have hrl_w := (hw_cont.mono hr_sub).riemannLiouvilleIntegrable hα0
      rw [riemannLiouvilleIntegrable_iff] at hrl_w
      exact (hrl_w.const_mul M).congr (Eventually.of_forall fun s ↦ by
        simp only [smul_eq_mul]; ring)
    dsimp only [w]
    rw [hdiff, riemannLiouvilleIntegral_def, zero_add,
      intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hrs : 0 < r - s := sub_pos.mpr hs.2
    have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hr.2⟩
    have hmax_le : |v s - max (u s) 0| ≤ |u s - v s| := by
      rcases le_or_gt 0 (u s) with hu_nn | hu_neg
      · rw [max_eq_left hu_nn, abs_sub_comm]
      · rw [max_eq_right hu_neg.le, sub_zero, abs_of_nonneg (hv_nn s hs_cc),
          abs_of_neg (sub_neg.mpr (hu_neg.trans_le (hv_nn s hs_cc)))]
        linarith
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hrs _), abs_of_pos hG, abs_mul, abs_of_pos hM_pos]
    calc (r - s) ^ (α - 1) / Real.Gamma α * (M * |v s - max (u s) 0|)
        ≤ (r - s) ^ (α - 1) / Real.Gamma α * (M * |u s - v s|) := by gcongr
      _ = M / Real.Gamma α * ((r - s) ^ (α - 1) * |u s - v s|) := by ring
  have hw0 : w 0 ≤ 0 := by
    dsimp only [w]
    rw [hu_eq 0 ⟨le_rfl, hT⟩, hv_eq 0 ⟨le_rfl, hT⟩, riemannLiouvilleIntegral_same,
      riemannLiouvilleIntegral_same, sub_self, abs_zero]
  refine ⟨M, hM_pos, ha_le_M, fun t ht ↦ ?_⟩
  have hgr := fractional_gronwall_Icc_of_intervalIntegrable hα0
    (fun _ _ ↦ le_rfl)
    (fun s _ ↦ abs_nonneg _)
    intervalIntegrable_const
    (hw_cont.intervalIntegrable_of_Icc hT)
    (fun _ _ ↦ by positivity)
    monotoneOn_const
    hw0 hw_step ht
    (fun _ _ ↦ by simp [intervalIntegrable_const])
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hgr
  have habs0 : |u t - v t| = 0 := le_antisymm hgr (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

/-- Nonnegativity preservation for nonlinear damped fractional Volterra equations of order
$\alpha \in (0, 1]$: if $u_0 \ge 0$, $b \ge 0$ and $a$ are continuous on $[0, T]$, and $u$ is
continuous on $[0, T]$ with $u(t) = u_0 + (I_{0^+}^\alpha (b - a \max(u, 0)))(t)$ on $[0, T]$,
then $u(t) \ge 0$ for all $t \in [0, T]$. -/
theorem nonneg_of_volterra_sub_mul_nonneg {α T u₀ : ℝ} {b a u : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T) (hu₀ : 0 ≤ u₀)
    (hb_cont : ContinuousOn b (Icc 0 T)) (hb_nn : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (ha_cont : ContinuousOn a (Icc 0 T))
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_eq : ∀ t ∈ Icc 0 T,
      u t = u₀ + riemannLiouvilleIntegral α 0 (fun s ↦ b s - a s * max (u s) 0) t) :
    ∀ t ∈ Icc 0 T, 0 ≤ u t := by
  obtain ⟨M, hM_pos, ha_le_M, hrep⟩ :=
    volterra_sub_eq_resolvent hα0 hα1 hT hu₀ hb_cont hb_nn ha_cont hu_cont hu_eq
  intro t ht
  rw [hrep t ht]
  have hml : 0 < Real.mittagLefflerOne α (-M * t ^ α) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 (mul_nonneg hM_pos.le (Real.rpow_nonneg ht.1 _))
  refine add_nonneg (mul_nonneg hml.le hu₀) ?_
  refine volterraResolventIntegral_nonneg hα0 hα1 hM_pos.le ht.1 fun s hs ↦ ?_
  have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  exact add_nonneg (hb_nn s hs_cc)
    (mul_nonneg (sub_nonneg.mpr (ha_le_M s hs_cc)) (le_max_right _ _))

/-- Strict positivity preservation for nonlinear damped fractional Volterra equations of order
$\alpha \in (0, 1]$: if $u_0 > 0$, $b \ge 0$ and $a$ are continuous on $[0, T]$, and $u$ is
continuous on $[0, T]$ with $u(t) = u_0 + (I_{0^+}^\alpha (b - a \max(u, 0)))(t)$ on $[0, T]$,
then $u(t) > 0$ for all $t \in [0, T]$. -/
theorem pos_of_volterra_sub_mul_nonneg {α T u₀ : ℝ} {b a u : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T) (hu₀ : 0 < u₀)
    (hb_cont : ContinuousOn b (Icc 0 T)) (hb_nn : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (ha_cont : ContinuousOn a (Icc 0 T))
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_eq : ∀ t ∈ Icc 0 T,
      u t = u₀ + riemannLiouvilleIntegral α 0 (fun s ↦ b s - a s * max (u s) 0) t) :
    ∀ t ∈ Icc 0 T, 0 < u t := by
  obtain ⟨M, hM_pos, ha_le_M, hrep⟩ :=
    volterra_sub_eq_resolvent hα0 hα1 hT hu₀.le hb_cont hb_nn ha_cont hu_cont hu_eq
  intro t ht
  rw [hrep t ht]
  have hml : 0 < Real.mittagLefflerOne α (-M * t ^ α) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 (mul_nonneg hM_pos.le (Real.rpow_nonneg ht.1 _))
  refine add_pos_of_pos_of_nonneg (mul_pos hml hu₀) ?_
  refine volterraResolventIntegral_nonneg hα0 hα1 hM_pos.le ht.1 fun s hs ↦ ?_
  have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  exact add_nonneg (hb_nn s hs_cc)
    (mul_nonneg (sub_nonneg.mpr (ha_le_M s hs_cc)) (le_max_right _ _))

/-- Strict positivity preservation for linear damped fractional Volterra equations of order
$\alpha \in (0, 1]$: if $u_0 > 0$, $b \ge 0$ and $a$ are continuous on $[0, T]$, and $u$ is
continuous on $[0, T]$ with $u(t) = u_0 + (I_{0^+}^\alpha (b - a u))(t)$ on $[0, T]$, then
$u(t) > 0$ for all $t \in [0, T]$. -/
theorem pos_of_volterra_linear_sub {α T u₀ : ℝ} {b a u : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu₀ : 0 < u₀)
    (hb_cont : ContinuousOn b (Icc 0 T)) (hb_nn : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (ha_cont : ContinuousOn a (Icc 0 T))
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_eq : ∀ t ∈ Icc 0 T,
      u t = u₀ + riemannLiouvilleIntegral α 0 (fun s ↦ b s - a s * u s) t) :
    ∀ t ∈ Icc 0 T, 0 < u t := by
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t ∈ Icc 0 T | u t ≤ 0}
  have hS_ne : S.Nonempty := hnot
  have hS_closed : IsClosed S :=
    hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ hx ↦ hx.1
  obtain ⟨tstar, htstar_mem, htstar_min⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
  have htstar_sub : Icc 0 tstar ⊆ Icc 0 T := Icc_subset_Icc_right htstar_mem.1.2
  have hpos_tstar := pos_of_volterra_sub_mul_nonneg hα0 hα1 htstar_mem.1.1 hu₀
    (hb_cont.mono htstar_sub) (fun r hr ↦ hb_nn r (htstar_sub hr))
    (ha_cont.mono htstar_sub)
    (hu_cont.mono htstar_sub)
    (fun r hr ↦ by
      rw [hu_eq r (htstar_sub hr)]
      congr 1
      refine riemannLiouvilleIntegral_congr fun ξ hξ ↦ ?_
      have hξ_lt : ξ < tstar := hξ.2.trans_le hr.2
      have hξ_pos : 0 < u ξ := by
        by_contra hξ_le
        push Not at hξ_le
        have hle' : tstar ≤ ξ :=
          htstar_min ⟨htstar_sub ⟨hξ.1.le, hξ_lt.le⟩, hξ_le⟩
        linarith
      rw [max_eq_left hξ_pos.le])
    tstar ⟨htstar_mem.1.1, le_rfl⟩
  linarith [htstar_mem.2]

/-- Nonnegativity preservation for linear damped fractional Volterra equations of order
$\alpha \in (0, 1]$: if $u_0 \ge 0$, $a, b \ge 0$ are continuous on $[0, T]$, and $u$ is continuous
on $[0, T]$ with $u(t) = u_0 + (I_{0^+}^\alpha (b - a u))(t)$ on $[0, T]$, then $u(t) \ge 0$ for
all $t \in [0, T]$. -/
theorem nonneg_of_volterra_linear_sub {α T u₀ : ℝ} {b a u : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu₀ : 0 ≤ u₀)
    (hb_cont : ContinuousOn b (Icc 0 T)) (hb_nn : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nn : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_eq : ∀ t ∈ Icc 0 T,
      u t = u₀ + riemannLiouvilleIntegral α 0 (fun s ↦ b s - a s * u s) t) :
    ∀ t ∈ Icc 0 T, 0 ≤ u t := by
  intro t ht
  by_contra hneg
  push Not at hneg
  let ε : ℝ := -u t / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hpos := pos_of_volterra_linear_sub (u₀ := u₀ + ε) (b := fun s ↦ b s + ε * a s)
    (u := fun s ↦ u s + ε) hα0 hα1 (by linarith)
    (hb_cont.add (continuousOn_const.mul ha_cont))
    (fun s hs ↦ add_nonneg (hb_nn s hs) (mul_nonneg hε.le (ha_nn s hs)))
    ha_cont (hu_cont.add continuousOn_const)
    (fun r hr ↦ by
      have h1 := hu_eq r hr
      have hfn : (fun s ↦ b s + ε * a s - a s * (u s + ε)) = fun s ↦ b s - a s * u s := by
        ext s; ring
      rw [hfn, h1]; ring)
    t ht
  dsimp only [ε] at hpos
  linarith

/-! ### 4. Explicit Evaluation and Sharpness Witnesses -/

/-- Exact evaluation of `MeasureTheory.volterraResolventIntegral` at order $\alpha = 1 / 2$ for a
constant forcing function $H(s) = c$ on $[0, \infty)$, together with its explicit $M = 0$ value
$2 c \sqrt{t} / \sqrt{\pi}$. -/
theorem volterraResolventIntegral_half_const (M c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volterraResolventIntegral (1 / 2) M (fun _ ↦ c) t =
      c * (t ^ (1 / 2 : ℝ) * Real.mittagLeffler (1 / 2) (3 / 2) (-M * t ^ (1 / 2 : ℝ))) ∧
    volterraResolventIntegral (1 / 2) 0 (fun _ ↦ c) t =
      2 * c * t ^ (1 / 2 : ℝ) / Real.sqrt Real.pi := by
  have heval : ∀ M' : ℝ, volterraResolventIntegral (1 / 2) M' (fun _ ↦ c) t =
      c * (t ^ (1 / 2 : ℝ) * Real.mittagLeffler (1 / 2) (3 / 2) (-M' * t ^ (1 / 2 : ℝ))) := by
    intro M'
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [volterraResolventIntegral_def]
    · rw [volterraResolventIntegral_def]
      have hpull : (∫ s in Ioo (0 : ℝ) t,
            (t - s) ^ ((1 / 2 : ℝ) - 1) *
              Real.mittagLeffler (1 / 2) (1 / 2) (-M' * (t - s) ^ (1 / 2 : ℝ)) * c) =
          c * ∫ s in Ioo (0 : ℝ) t,
            (t - s) ^ ((1 / 2 : ℝ) - 1) *
              Real.mittagLeffler (1 / 2) (1 / 2) (-M' * (t - s) ^ (1 / 2 : ℝ)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u ↦ u ^ ((1 / 2 : ℝ) - 1) * Real.mittagLeffler (1 / 2) (1 / 2) (-M' * u ^ (1 / 2 : ℝ)))
        t (a := 0) (b := t)
      simp only [sub_self, sub_zero] at hcomp
      rw [hpull]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
        hcomp, intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo,
        PaperLib.Real.integral_rpow_mul_mittagLeffler_self (by norm_num) (-M') ht,
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
  refine ⟨heval M, ?_⟩
  rw [heval 0, neg_zero, zero_mul, Real.mittagLeffler_zero,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi]

/-- Sharpness witness for the initial-condition nonnegativity hypothesis: when $u_0 < 0$ (here
$\alpha = 1 / 2$, $T = 1$, $u_0 = -1$, $b \equiv 0$, $a \equiv 0$), the continuous solution
$u \equiv -1$ of $u(t) = u_0 + (I_{0^+}^\alpha (b - a u))(t)$ on $[0, 1]$ fails nonnegativity at
$t = 1$. -/
theorem exists_neg_of_volterra_linear_sub_neg_init :
    ∃ (α T u₀ : ℝ) (b a u : ℝ → ℝ),
      0 < α ∧ α ≤ 1 ∧ 0 ≤ T ∧ u₀ < 0 ∧
      ContinuousOn b (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 ≤ b t) ∧
      ContinuousOn a (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 ≤ a t) ∧
      ContinuousOn u (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, u t = u₀ + riemannLiouvilleIntegral α 0 (fun s ↦ b s - a s * u s) t) ∧
      ∃ t ∈ Icc 0 T, u t < 0 := by
  refine ⟨1 / 2, 1, -1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ -1,
    by norm_num, by norm_num, zero_le_one, by norm_num,
    continuousOn_const, fun _ _ ↦ le_rfl,
    continuousOn_const, fun _ _ ↦ le_rfl,
    continuousOn_const, fun t _ ↦ ?_,
    1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
  have hfn : (fun _ : ℝ ↦ (0 : ℝ) - 0 * (-1)) = (0 : ℝ → ℝ) := by ext; norm_num
  rw [hfn, riemannLiouvilleIntegral_zero, add_zero]

end PaperLib.MeasureTheory
