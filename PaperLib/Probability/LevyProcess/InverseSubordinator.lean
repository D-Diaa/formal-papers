module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Inverse Subordinators, Subordinated Laplace Identities, and Cesàro Asymptotics

This module develops continuous Cesàro time-averages, Laplace transform identities for
inverse-subordinator transition densities and subordinated cumulative functionals via
Tonelli/Fubini and fundamental-theorem differentiation, dominated-convergence stability of Laplace
integrals under varying exponents, and the Cesàro-mean Hardy–Littlewood–Karamata Tauberian
theorem.

## Main declarations

- `ProbabilityTheory.continuousCesaroMean`, `ProbabilityTheory.continuousCesaroMean_def`,
  `ProbabilityTheory.continuousCesaroMean_apply`, `ProbabilityTheory.continuousCesaroMean_zero`,
  `ProbabilityTheory.continuousCesaroMean_nonneg`, `ProbabilityTheory.continuousCesaroMean_mono`,
  `ProbabilityTheory.continuousCesaroMean_mono_of_monotoneOn`,
  `ProbabilityTheory.continuousCesaroMean_const`: continuous Cesàro time-average
  $t^{-1}\int_0^t g(s)\,\mathrm{d}s$ and basic order/constant properties.
- `ProbabilityTheory.laplace_primitive_eq`,
  `ProbabilityTheory.laplace_inverseSubordinatorDensity`,
  `ProbabilityTheory.laplace_integral_subordinate`: Fubini integration-by-parts for primitives,
  recovery of the Laplace transform of an inverse-subordinator density $G(t, \tau)$ from its
  cumulative tail Laplace transform, and the Laplace identity for subordinated cumulative
  integrals $U(t) = \int_0^t \int_0^\infty f(\tau) G(s, \tau)\,\mathrm{d}\tau\,\mathrm{d}s$.
- `ProbabilityTheory.tendsto_integral_exp_neg_mul_of_tendsto_zero`,
  `ProbabilityTheory.tendsto_integral_exp_neg_mul_of_tendsto_pos`: dominated convergence for
  Laplace integrals with parameter-dependent decay rates $\varepsilon(\lambda) \to 0^+$ and
  $\varepsilon(\lambda) \to l > 0$.
- `ProbabilityTheory.tendsto_continuousCesaroMean_div_of_tendsto_laplace_integral`:
  Karamata–Tauberian asymptotics for the continuous Cesàro average of a nonnegative locally
  integrable function from the Laplace transform of its primitive.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Continuous Cesàro Time-Averages -/

/-- Continuous Cesàro time-average $\frac{1}{t}\int_0^t g(s)\,\mathrm{d}s$ for $t \in \mathbb{R}$,
with the totalized value $0$ at $t = 0$. -/
noncomputable def continuousCesaroMean (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  t⁻¹ * ∫ s in (0 : ℝ)..t, g s

/-- Definitional unfolding of `continuousCesaroMean g t`. -/
lemma continuousCesaroMean_def (g : ℝ → ℝ) (t : ℝ) :
    continuousCesaroMean g t = t⁻¹ * ∫ s in (0 : ℝ)..t, g s := rfl

/-- Evaluation of `continuousCesaroMean g t` at arbitrary $t$. -/
@[simp, grind =]
lemma continuousCesaroMean_apply (g : ℝ → ℝ) (t : ℝ) :
    continuousCesaroMean g t = t⁻¹ * ∫ s in (0 : ℝ)..t, g s := rfl

/-- The continuous Cesàro time-average at $t = 0$ vanishes. -/
lemma continuousCesaroMean_zero (g : ℝ → ℝ) : continuousCesaroMean g 0 = 0 := by
  simp [continuousCesaroMean]

/-- Nonnegativity of the continuous Cesàro time-average for $t \ge 0$ when $g \ge 0$ on $(0, t]$. -/
theorem continuousCesaroMean_nonneg {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ s ∈ Ioc 0 t, 0 ≤ g s) :
    0 ≤ continuousCesaroMean g t := by
  rw [continuousCesaroMean_def, intervalIntegral.integral_of_le ht]
  exact mul_nonneg (inv_nonneg.mpr ht) (setIntegral_nonneg measurableSet_Ioc hg)

/-- Order monotonicity of the continuous Cesàro time-average with respect to the integrand:
if $g_1, g_2$ are locally integrable on $[0, \infty)$ and $g_1 \le g_2$ on $(0, t]$ with $t \ge 0$,
then `continuousCesaroMean g₁ t ≤ continuousCesaroMean g₂ t`. -/
theorem continuousCesaroMean_mono {g₁ g₂ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg₁ : LocallyIntegrableOn g₁ (Ici 0) volume) (hg₂ : LocallyIntegrableOn g₂ (Ici 0) volume)
    (h : ∀ s ∈ Ioc 0 t, g₁ s ≤ g₂ s) :
    continuousCesaroMean g₁ t ≤ continuousCesaroMean g₂ t := by
  rw [continuousCesaroMean_def, continuousCesaroMean_def, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht)
  have hi₁ : IntegrableOn g₁ (Ioc 0 t) volume :=
    (hg₁.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hi₂ : IntegrableOn g₂ (Ioc 0 t) volume :=
    (hg₂.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  exact setIntegral_mono_on hi₁ hi₂ measurableSet_Ioc h

/-- Time monotonicity of the continuous Cesàro time-average for a locally integrable function that
is monotone nondecreasing on $(0, \infty)$: for $0 < s \le t$,
`continuousCesaroMean g s ≤ continuousCesaroMean g t`. -/
theorem continuousCesaroMean_mono_of_monotoneOn {g : ℝ → ℝ}
    (hloc : LocallyIntegrableOn g (Ici 0) volume) (hmono : MonotoneOn g (Ioi 0))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    continuousCesaroMean g s ≤ continuousCesaroMean g t := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hint_0s : IntervalIntegrable g volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.le).mpr
      (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
  have hint_st : IntervalIntegrable g volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
      (hloc.integrableOn_compact_subset
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs.le)) isCompact_Icc)
  have h_le_gs : ∫ u in (0 : ℝ)..s, g u ≤ s * g s := by
    rw [intervalIntegral.integral_of_le hs.le]
    have h_const : ∫ _ in Ioc (0 : ℝ) s, g s = s * g s := by
      simp [sub_zero, hs.le]
    rw [← h_const]
    refine setIntegral_mono_on hint_0s.1 (integrableOn_const (by simp)) measurableSet_Ioc ?_
    exact fun u hu ↦ hmono hu.1 hs hu.2
  have h_gs_le : (t - s) * g s ≤ ∫ u in s..t, g u := by
    rw [intervalIntegral.integral_of_le hst]
    have h_const : ∫ _ in Ioc s t, g s = (t - s) * g s := by
      simp [hst]
    rw [← h_const]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint_st.1 measurableSet_Ioc ?_
    exact fun u hu ↦ hmono hs (lt_trans hs hu.1) hu.1.le
  rw [continuousCesaroMean_def, continuousCesaroMean_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint_0s hint_st,
    inv_mul_le_iff₀ hs, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ ht]
  nlinarith

/-- The continuous Cesàro time-average of a constant function $c$ at any $t \ne 0$ equals $c$. -/
theorem continuousCesaroMean_const (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    continuousCesaroMean (fun _ ↦ c) t = c := by
  rw [continuousCesaroMean_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ ht]

/-! ### 2. Laplace Identities for Inverse-Subordinator Densities and Subordinated Integrals -/

private lemma laplace_fubini_iff {g : ℝ → ℝ}
    (hloc : LocallyIntegrableOn g (Ici 0) volume) (hg0 : ∀ t > 0, 0 ≤ g t)
    {lam : ℝ} (hlam : 0 < lam) :
    (IntegrableOn (fun s ↦ Real.exp (-lam * s) * g s) (Ioi 0) volume ↔
      IntegrableOn (fun t ↦ Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s) (Ioi 0) volume) ∧
    (IntegrableOn (fun t ↦ Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s) (Ioi 0) volume →
      ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * g s =
        lam * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let h : ℝ → ℝ → ℝ := fun s t ↦ if s < t then lam * Real.exp (-lam * t) * g s else 0
  have hh_meas : AEStronglyMeasurable (Function.uncurry h) (μ.prod μ) := by
    rw [show Function.uncurry h =
      {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ lam * Real.exp (-lam * p.2) * g p.1) by
        ext ⟨s, t⟩; simp [h, indicator]]
    exact (((continuous_const.mul
      ((continuous_const.mul continuous_snd).rexp)).aestronglyMeasurable).mul
      (hloc.mono_set Ioi_subset_Ici_self).aestronglyMeasurable.comp_fst).indicator
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h_col_eq_ind : ∀ t : ℝ,
      (fun s ↦ h s t) = (Iio t).indicator (fun s ↦ (lam * Real.exp (-lam * t)) * g s) :=
    fun t ↦ by
      ext s; dsimp only [h]
      by_cases hs : s < t
      · rw [ite_eq_left hs, indicator_of_mem hs]
      · rw [ite_eq_right hs, indicator_of_notMem hs]
  have h_row_eq_ind : ∀ s : ℝ,
      (fun t ↦ h s t) = (Ioi s).indicator (fun t ↦ (lam * g s) * Real.exp ((-lam) * t)) :=
    fun s ↦ by
      ext t; dsimp only [h]
      by_cases ht : s < t
      · rw [ite_eq_left ht, indicator_of_mem ht]; ring
      · rw [ite_eq_right ht, indicator_of_notMem ht]
  have h_col_int : ∀ t > (0 : ℝ), Integrable (fun s ↦ h s t) μ := fun t _ ↦ by
    rw [h_col_eq_ind t, integrable_indicator_iff measurableSet_Iio]
    change IntegrableOn (fun s ↦ (lam * Real.exp (-lam * t)) * g s) (Iio t)
      (volume.restrict (Ioi 0))
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact ((hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioo_subset_Icc_self).const_mul _
  have h_row_int : ∀ s > (0 : ℝ), Integrable (fun t ↦ h s t) μ := fun s hs ↦ by
    rw [h_row_eq_ind s, integrable_indicator_iff measurableSet_Ioi]
    change IntegrableOn (fun t ↦ (lam * g s) * Real.exp ((-lam) * t)) (Ioi s)
      (volume.restrict (Ioi 0))
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hs.le)]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) s).const_mul _
  have h_col_eq : ∀ t > (0 : ℝ), ∫ s, h s t ∂μ =
      lam * (Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s) := fun t ht ↦ by
    rw [h_col_eq_ind t, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]; ring
  have h_row_eq : ∀ s > (0 : ℝ), ∫ t, h s t ∂μ = Real.exp (-lam * s) * g s := fun s hs ↦ by
    rw [h_row_eq_ind s, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hs.le),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) s]
    field_simp [hlam.ne']
  have hh_nonneg : ∀ s > (0 : ℝ), ∀ t > (0 : ℝ), ‖h s t‖ = h s t := fun s hs t _ ↦ by
    dsimp only [h]; split_ifs with hst
    · rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _)) (hg0 s hs))]
    · exact norm_zero
  have h_left : Integrable (Function.uncurry h) (μ.prod μ) ↔
      IntegrableOn (fun s ↦ Real.exp (-lam * s) * g s) (Ioi 0) volume := by
    refine ⟨fun hG ↦
      hG.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono h_row_eq),
      fun hint ↦ (integrable_prod_iff hh_meas).mpr
        ⟨(ae_restrict_mem measurableSet_Ioi).mono h_row_int, hint.norm.congr ?_⟩⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change ‖Real.exp (-lam * s) * g s‖ = ∫ t, ‖h s t‖ ∂μ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hg0 s hs)),
      ← h_row_eq s hs,
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hh_nonneg s hs t ht).symm]
  have h_right : Integrable (Function.uncurry h) (μ.prod μ) ↔
      IntegrableOn (fun t ↦ Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s) (Ioi 0) volume := by
    refine ⟨fun hG ↦ (hG.integral_prod_right.const_mul lam⁻¹).congr ?_,
      fun hint ↦ (integrable_prod_iff' hh_meas).mpr
        ⟨(ae_restrict_mem measurableSet_Ioi).mono h_col_int, (hint.norm.const_mul lam).congr ?_⟩⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change lam⁻¹ * ∫ s, h s t ∂μ = Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s
      rw [h_col_eq t ht, inv_mul_cancel_left₀ hlam.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hF0 : 0 ≤ ∫ s in (0 : ℝ)..t, g s := by
        rw [intervalIntegral.integral_of_le ht.le]
        exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hg0 s hs.1
      change lam * ‖Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s‖ = ∫ s, ‖h s t‖ ∂μ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hF0), ← h_col_eq t ht,
        setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ (hh_nonneg s hs t ht).symm]
  refine ⟨h_left.symm.trans h_right, fun hint ↦ ?_⟩
  have hswap := integral_integral_swap (h_right.mpr hint)
  have h1 : ∫ s, (∫ t, h s t ∂μ) ∂μ = ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * g s :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ h_row_eq s hs
  have h2 : ∫ t, (∫ s, h s t ∂μ) ∂μ =
      lam * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ h_col_eq t ht
  exact h1.symm.trans (hswap.trans h2)

/-- Laplace transform of the primitive $\int_0^t g(s)\,\mathrm{d}s$ via Tonelli/Fubini on
$0 < s < t < \infty$: for a nonnegative locally integrable function $g$ on $[0, \infty)$ whose
primitive has finite Laplace transform at $\lambda > 0$,
$\int_0^\infty \mathrm{e}^{-\lambda s} g(s)\,\mathrm{d}s =
\lambda \int_0^\infty \mathrm{e}^{-\lambda t} (\int_0^t g(s)\,\mathrm{d}s)\,\mathrm{d}t$. -/
theorem laplace_primitive_eq {g : ℝ → ℝ}
    (hloc : LocallyIntegrableOn g (Ici 0) volume) (hg0 : ∀ t > 0, 0 ≤ g t)
    {lam : ℝ} (hlam : 0 < lam)
    (hint : IntegrableOn (fun t ↦ Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s) (Ioi 0) volume) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * g s =
      lam * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s :=
  (laplace_fubini_iff hloc hg0 hlam).2 hint

/-- Laplace transform of an inverse-subordinator transition density $G(t, \tau)$ recovered from its
cumulative tail Laplace identity: if $G \ge 0$ is jointly measurable, integrable in $s$ on
$(0, u]$ and in $t$ against $\mathrm{e}^{-\lambda t} \int_0^u G(t, s)\,\mathrm{d}s$, satisfies
$\int_0^\infty \mathrm{e}^{-\lambda t} (\int_0^u G(t, s)\,\mathrm{d}s)\,\mathrm{d}t =
(1 - \mathrm{e}^{-u \lambda K(\lambda)}) / \lambda$ for all $\lambda, u > 0$, and the map
$u \mapsto \int_0^\infty \mathrm{e}^{-\lambda t} G(t, u)\,\mathrm{d}t$ is continuous on
$(0, \infty)$, then $\int_0^\infty \mathrm{e}^{-\lambda t} G(t, \tau)\,\mathrm{d}t =
K(\lambda)\,\mathrm{e}^{-\tau \lambda K(\lambda)}$ for all $\lambda, \tau > 0$. -/
theorem laplace_inverseSubordinatorDensity {G : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    (hG_meas : Measurable (Function.uncurry G)) (hG0 : ∀ t τ, 0 ≤ G t τ)
    (hG_int_s : ∀ t > 0, ∀ u > 0, IntervalIntegrable (G t) volume 0 u)
    (hG_int_t : ∀ lam > 0, ∀ u > 0,
      IntegrableOn (fun t ↦ Real.exp (-lam * t) * ∫ s in (0 : ℝ)..u, G t s) (Ioi 0) volume)
    (h_cdf : ∀ lam > 0, ∀ u > 0,
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..u, G t s) =
        (1 - Real.exp (-u * lam * K lam)) / lam)
    (hφ_cont : ∀ lam > 0,
      ContinuousOn (fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * G t u) (Ioi 0))
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * G t τ =
      K lam * Real.exp (-τ * lam * K lam) := by
  let φ : ℝ → ℝ := fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * G t u
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have h_fubini : ∀ u > 0,
      IntervalIntegrable φ volume 0 u ∧
        ∫ s in (0 : ℝ)..u, φ s =
          ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ s in (0 : ℝ)..u, G t s := fun u hu ↦ by
    let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) u)
    let H : ℝ → ℝ → ℝ := fun t s ↦ Real.exp (-lam * t) * G t s
    have hH_meas : AEStronglyMeasurable (Function.uncurry H) (μ.prod ν) :=
      (((continuous_const.mul continuous_fst).rexp).measurable.mul hG_meas).aestronglyMeasurable
    have hH_row_int : ∀ t > (0 : ℝ), Integrable (fun s ↦ H t s) ν := fun t ht ↦
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mp (hG_int_s t ht u hu)).const_mul _
    have hH_row_eq : ∀ t > (0 : ℝ),
        ∫ s, H t s ∂ν = Real.exp (-lam * t) * ∫ s in (0 : ℝ)..u, G t s := fun t _ ↦ by
      rw [integral_const_mul, intervalIntegral.integral_of_le hu.le]
    have hH_prod : Integrable (Function.uncurry H) (μ.prod ν) := by
      refine (integrable_prod_iff hH_meas).mpr
        ⟨(ae_restrict_mem measurableSet_Ioi).mono hH_row_int,
          (hG_int_t lam hlam u hu).norm.congr ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..u, G t s := by
        rw [intervalIntegral.integral_of_le hu.le]
        exact setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hG0 t s
      change ‖Real.exp (-lam * t) * ∫ s in (0 : ℝ)..u, G t s‖ = ∫ s, ‖H t s‖ ∂ν
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) h_int_nonneg),
        ← hH_row_eq t ht, setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_]
      exact (Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hG0 t s))).symm
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mpr hH_prod.integral_prod_right,
      ?_⟩
    rw [intervalIntegral.integral_of_le hu.le]
    have hswap := integral_integral_swap hH_prod
    have h1 : ∫ t, (∫ s, H t s ∂ν) ∂μ =
        ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ s in (0 : ℝ)..u, G t s :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hH_row_eq t ht
    exact hswap.symm.trans h1
  let a : ℝ := τ / 2
  have ha_pos : 0 < a := half_pos hτ
  have ha_lt_τ : a < τ := half_lt_self hτ
  have h_int_0_τ1 : IntervalIntegrable φ volume 0 (τ + 1) := (h_fubini (τ + 1) (by linarith)).1
  have h_int_0a : IntervalIntegrable φ volume 0 a := h_int_0_τ1.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_right (by linarith))
  have h_cont_ab : ContinuousOn φ (Icc a (τ + 1)) :=
    (hφ_cont lam hlam).mono fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  have h_deriv_ab : HasDerivAt (fun u ↦ ∫ s in a..u, φ s) (φ τ) τ := by
    have h_int_ab : IntervalIntegrable φ volume a (τ + 1) :=
      (uIcc_of_le (by linarith : a ≤ τ + 1) ▸ h_cont_ab).intervalIntegrable
    have h_cont_at : ContinuousAt φ τ := (hφ_cont lam hlam).continuousAt (Ioi_mem_nhds hτ)
    have h_mem : Ioo a (τ + 1) ∈ 𝓝 τ := Ioo_mem_nhds ha_lt_τ (by linarith : τ < τ + 1)
    exact intervalIntegral.integral_hasDerivAt_right
      (h_int_ab.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_right (by linarith)))
      ⟨Ioo a (τ + 1), h_mem, (h_cont_ab.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo⟩
      h_cont_at
  have h_deriv_0 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, φ s) (φ τ) τ := by
    have h_eq : (fun u ↦ ∫ s in (0 : ℝ)..u, φ s) =ᶠ[𝓝 τ]
        (fun u ↦ (∫ s in (0 : ℝ)..a, φ s) + ∫ s in a..u, φ s) := by
      filter_upwards [Ioo_mem_nhds ha_lt_τ (by linarith : τ < τ + 1)] with u hu
      have h_int_au : IntervalIntegrable φ volume a u :=
        (uIcc_of_le hu.1.le ▸ h_cont_ab.mono (Icc_subset_Icc_right hu.2.le)).intervalIntegrable
      exact (intervalIntegral.integral_add_adjacent_intervals h_int_0a h_int_au).symm
    exact ((h_deriv_ab.const_add (∫ s in (0 : ℝ)..a, φ s)).congr_of_eventuallyEq h_eq)
  have h_deriv_rhs : HasDerivAt (fun u ↦ (1 - Real.exp (-u * lam * K lam)) / lam)
      (K lam * Real.exp (-τ * lam * K lam)) τ := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -u * lam * K lam) (-lam * K lam) τ := by
      simpa using ((hasDerivAt_id τ).neg.mul_const lam).mul_const (K lam)
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-u * lam * K lam)) / lam)
        ((0 - Real.exp (-τ * lam * K lam) * (-lam * K lam)) / lam) τ :=
      ((hasDerivAt_const τ (1 : ℝ)).sub h1.exp).div_const lam
    convert h2 using 1
    field_simp [hlam.ne']
    ring
  have h_eq_rhs : (fun u ↦ ∫ s in (0 : ℝ)..u, φ s) =ᶠ[𝓝 τ]
      (fun u ↦ (1 - Real.exp (-u * lam * K lam)) / lam) := by
    filter_upwards [Ioi_mem_nhds hτ] with u (hu : 0 < u)
    exact (h_fubini u hu).2.trans (h_cdf lam hlam u hu)
  exact h_deriv_0.unique (h_deriv_rhs.congr_of_eventuallyEq h_eq_rhs)

/-- Laplace transform identity for subordinated cumulative integrals: for nonnegative measurable
$f : \mathbb{R} \to \mathbb{R}$ and jointly measurable
$G : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ with $G \ge 0$ and
$\int_0^\infty \mathrm{e}^{-\lambda t} G(t, \tau)\,\mathrm{d}t =
K(\lambda)\,\mathrm{e}^{-\tau \lambda K(\lambda)}$, the cumulative integral
$U(t) = \int_0^t \int_0^\infty f(\tau) G(s, \tau)\,\mathrm{d}\tau\,\mathrm{d}s$ satisfies
$\int_0^\infty \mathrm{e}^{-\lambda t} U(t)\,\mathrm{d}t = \frac{K(\lambda)}{\lambda}
\int_0^\infty \mathrm{e}^{-\tau \lambda K(\lambda)} f(\tau)\,\mathrm{d}\tau$. -/
theorem laplace_integral_subordinate {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hf_meas : Measurable f) (hf0 : ∀ τ > 0, 0 ≤ f τ)
    (hG_meas : Measurable (Function.uncurry G)) (hG0 : ∀ t τ, 0 ≤ G t τ)
    (hG_lap : ∀ τ > 0, IntegrableOn (fun s ↦ Real.exp (-lam * s) * G s τ) (Ioi 0) volume)
    (hG_lap_eq : ∀ τ > 0,
      ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * G s τ = K lam * Real.exp (-τ * lam * K lam))
    (hu_loc : LocallyIntegrableOn (fun s ↦ ∫ τ in Ioi (0 : ℝ), f τ * G s τ) (Ici 0) volume)
    (hf_lap : IntegrableOn (fun τ ↦ Real.exp (-τ * lam * K lam) * f τ) (Ioi 0) volume) :
    let U : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ∫ τ in Ioi (0 : ℝ), f τ * G s τ
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * U t =
      (K lam / lam) * ∫ τ in Ioi (0 : ℝ), Real.exp (-τ * lam * K lam) * f τ := by
  intro U
  let u : ℝ → ℝ := fun s ↦ ∫ τ in Ioi (0 : ℝ), f τ * G s τ
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let H : ℝ → ℝ → ℝ := fun s τ ↦ Real.exp (-lam * s) * (f τ * G s τ)
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) (μ.prod μ) :=
    (((continuous_const.mul continuous_fst).rexp).measurable.mul
      (hf_meas.comp measurable_snd |>.mul hG_meas)).aestronglyMeasurable
  have hH_col_int : ∀ τ > (0 : ℝ), Integrable (fun s ↦ H s τ) μ := fun τ hτ ↦ by
    have h_eq : (fun s ↦ H s τ) = fun s ↦ f τ * (Real.exp (-lam * s) * G s τ) := by
      ext s; dsimp only [H]; ring
    rw [h_eq]
    exact (hG_lap τ hτ).const_mul (f τ)
  have hH_col_eq : ∀ τ > (0 : ℝ),
      ∫ s, H s τ ∂μ = K lam * (Real.exp (-τ * lam * K lam) * f τ) := fun τ hτ ↦ by
    have h_eq : (fun s ↦ H s τ) = fun s ↦ f τ * (Real.exp (-lam * s) * G s τ) := by
      ext s; dsimp only [H]; ring
    rw [h_eq, integral_const_mul, hG_lap_eq τ hτ]; ring
  have hH_prod : Integrable (Function.uncurry H) (μ.prod μ) := by
    refine (integrable_prod_iff' hH_meas).mpr
      ⟨(ae_restrict_mem measurableSet_Ioi).mono hH_col_int,
        (hf_lap.norm.const_mul (K lam)).congr ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    change K lam * ‖Real.exp (-τ * lam * K lam) * f τ‖ = ∫ s, ‖H s τ‖ ∂μ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf0 τ hτ)), ← hH_col_eq τ hτ,
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_]
    exact (Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (hf0 τ hτ) (hG0 s τ)))).symm
  have hu_lap : IntegrableOn (fun s ↦ Real.exp (-lam * s) * u s) (Ioi 0) volume := by
    refine hH_prod.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    change ∫ τ in Ioi (0 : ℝ), Real.exp (-lam * s) * (f τ * G s τ) =
      Real.exp (-lam * s) * ∫ τ in Ioi (0 : ℝ), f τ * G s τ
    exact integral_const_mul _ _
  have hu0 : ∀ s > 0, 0 ≤ u s := fun s _ ↦
    setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦ mul_nonneg (hf0 τ hτ) (hG0 s τ)
  have h_fub := laplace_fubini_iff hu_loc hu0 hlam
  have h_ibp := h_fub.2 (h_fub.1.mp hu_lap)
  have hswap := integral_integral_swap hH_prod
  have h1 : ∫ s, (∫ τ, H s τ ∂μ) ∂μ = ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * u s :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ integral_const_mul _ _
  have h2 : ∫ τ, (∫ s, H s τ ∂μ) ∂μ =
      K lam * ∫ τ in Ioi (0 : ℝ), Real.exp (-τ * lam * K lam) * f τ := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ hH_col_eq τ hτ
  have h_outer : ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * u s =
      K lam * ∫ τ in Ioi (0 : ℝ), Real.exp (-τ * lam * K lam) * f τ :=
    h1.symm.trans (hswap.trans h2)
  have h_mul : lam * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * U t =
      K lam * ∫ τ in Ioi (0 : ℝ), Real.exp (-τ * lam * K lam) * f τ :=
    h_ibp.symm.trans h_outer
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * U t
      = lam⁻¹ * (lam * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * U t) := by
          rw [inv_mul_cancel_left₀ hlam.ne']
    _ = lam⁻¹ * (K lam * ∫ τ in Ioi (0 : ℝ), Real.exp (-τ * lam * K lam) * f τ) := by
          rw [h_mul]
    _ = (K lam / lam) * ∫ τ in Ioi (0 : ℝ), Real.exp (-τ * lam * K lam) * f τ := by
          rw [div_eq_mul_inv]; ring

/-! ### 3. Dominated Convergence for Parameter-Dependent Laplace Integrals -/

/-- Dominated convergence for Laplace integrals as the decay rate $\varepsilon(\lambda) \to 0^+$:
if $f \in L^1((0, \infty))$ and $\varepsilon(\lambda) \to 0^+$ as $\lambda \to 0^+$, then
$\int_0^\infty \mathrm{e}^{-\varepsilon(\lambda)\tau} f(\tau)\,\mathrm{d}\tau \to
\int_0^\infty f(\tau)\,\mathrm{d}\tau$. -/
theorem tendsto_integral_exp_neg_mul_of_tendsto_zero {f ε : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0) volume)
    (hε : Tendsto ε (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (fun lam ↦ ∫ τ in Ioi (0 : ℝ), Real.exp (-ε lam * τ) * f τ)
      (𝓝[>] 0) (𝓝 (∫ τ in Ioi (0 : ℝ), f τ)) := by
  have hε_pos : ∀ᶠ lam in 𝓝[>] 0, 0 < ε lam := (tendsto_nhdsWithin_iff.mp hε).2
  have hε_zero : Tendsto ε (𝓝[>] 0) (𝓝 0) := (tendsto_nhdsWithin_iff.mp hε).1
  refine tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖f τ‖)
    (Eventually.of_forall fun lam ↦
      ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul
        hf.aestronglyMeasurable)
    ?_ hf.norm ?_
  · filter_upwards [hε_pos] with lam hlam_pos
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp_le : Real.exp (-ε lam * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
  · filter_upwards with τ
    have h_exp : Tendsto (fun lam ↦ Real.exp (-ε lam * τ)) (𝓝[>] 0) (𝓝 (Real.exp (-0 * τ))) :=
      (Real.continuous_exp.tendsto _).comp (hε_zero.neg.mul_const τ)
    simpa using h_exp.mul_const (f τ)

/-- Dominated convergence for Laplace integrals as the decay rate $\varepsilon(\lambda) \to l > 0$:
if $\tau \mapsto \mathrm{e}^{-(l/2)\tau} f(\tau)$ is integrable on $(0, \infty)$ and
$\varepsilon(\lambda) \to l$ as $\lambda \to 0^+$, then
$\int_0^\infty \mathrm{e}^{-\varepsilon(\lambda)\tau} f(\tau)\,\mathrm{d}\tau \to
\int_0^\infty \mathrm{e}^{-l\tau} f(\tau)\,\mathrm{d}\tau$. -/
theorem tendsto_integral_exp_neg_mul_of_tendsto_pos {f ε : ℝ → ℝ} {l : ℝ}
    (hl : 0 < l)
    (hf : IntegrableOn (fun τ ↦ Real.exp (-(l / 2) * τ) * f τ) (Ioi 0) volume)
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun lam ↦ ∫ τ in Ioi (0 : ℝ), Real.exp (-ε lam * τ) * f τ)
      (𝓝[>] 0) (𝓝 (∫ τ in Ioi (0 : ℝ), Real.exp (-l * τ) * f τ)) := by
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
    have h_eq : f = fun τ ↦ Real.exp ((l / 2) * τ) * (Real.exp (-(l / 2) * τ) * f τ) := by
      ext τ; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [h_eq]
    exact ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hε_gt : ∀ᶠ lam in 𝓝[>] 0, l / 2 < ε lam := hε (Ioi_mem_nhds (half_lt_self hl))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ ↦ ‖Real.exp (-(l / 2) * τ) * f τ‖)
    (Eventually.of_forall fun lam ↦
      ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul hf_meas)
    ?_ hf.norm ?_
  · filter_upwards [hε_gt] with lam hlam_gt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith) hτ.le
  · filter_upwards with τ
    have h_exp : Tendsto (fun lam ↦ Real.exp (-ε lam * τ)) (𝓝[>] 0) (𝓝 (Real.exp (-l * τ))) :=
      (Real.continuous_exp.tendsto _).comp (hε.neg.mul_const τ)
    exact h_exp.mul_const (f τ)

/-! ### 4. Cesàro-Mean Hardy–Littlewood–Karamata Tauberian Theorem -/

/-- Cesàro-mean Hardy–Littlewood–Karamata Tauberian Theorem: if $g$ is locally integrable on
$[0, \infty)$ with $g(t) \ge 0$ for all $t > 0$, $L$ is slowly varying at $+\infty$, $\rho \ge 0$,
and the Laplace transform of the primitive $\int_0^t g(s)\,\mathrm{d}s$ satisfies
$\lim_{\lambda \to 0^+} (\int_0^\infty \mathrm{e}^{-\lambda t} (\int_0^t g(s)\,\mathrm{d}s)\,
\mathrm{d}t) / (\lambda^{-1-\rho} L(\lambda^{-1})) = C$, then
$\lim_{t \to +\infty} \mathrm{continuousCesaroMean}(g, t) / (t^{\rho - 1} L(t)) =
C / \Gamma(\rho + 1)$. -/
theorem tendsto_continuousCesaroMean_div_of_tendsto_laplace_integral {L g : ℝ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (hloc : LocallyIntegrableOn g (Ici 0) volume)
    (hint : ∀ lam > 0,
      IntegrableOn (fun t ↦ Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s) (Ioi 0) volume)
    (hg0 : ∀ t > 0, 0 ≤ g t)
    (hlim : Tendsto
      (fun lam : ℝ ↦
        (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s) /
          (lam ^ (-1 - ρ) * L lam⁻¹))
      (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun t : ℝ ↦ continuousCesaroMean g t / (t ^ (ρ - 1) * L t)) atTop
      (𝓝 (C / Real.Gamma (ρ + 1))) := by
  have hint_g : ∀ lam > 0, IntegrableOn (fun s ↦ Real.exp (-lam * s) * g s) (Ioi 0) volume :=
    fun lam hlam ↦ ((laplace_fubini_iff hloc hg0 hlam).1).mpr (hint lam hlam)
  have hlim_g : Tendsto
      (fun lam : ℝ ↦ (∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * g s) / (lam ^ (-ρ) * L lam⁻¹))
      (𝓝[>] 0) (𝓝 C) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [laplace_primitive_eq hloc hg0 hlam (hint lam hlam),
      show (-1 - ρ : ℝ) = (-1 : ℝ) + (-ρ) by ring, Real.rpow_add hlam, Real.rpow_neg_one]
    field_simp [hlam.ne']
  have h_taub := hL.tendsto_integral_div_of_tendsto_laplace hρ hloc hint_g hg0 hlim_g
  refine h_taub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [continuousCesaroMean_def, inv_mul_eq_div, div_div, ← mul_assoc,
    show t * t ^ (ρ - 1) = t ^ (1 : ℝ) * t ^ (ρ - 1) by rw [Real.rpow_one],
    ← Real.rpow_add ht, show (1 : ℝ) + (ρ - 1) = ρ by ring]

end ProbabilityTheory
