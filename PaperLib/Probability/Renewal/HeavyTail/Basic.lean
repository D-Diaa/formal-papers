module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.Renewal.Excess.Basic

import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Heavy-Tail Renewal Constants, Integrated Right Tails, and Dynkin–Lamperti Integrals

This module develops the foundational heavy-tail renewal predicates, integrated right tails,
Erickson and Dynkin–Lamperti constants, Euler–Beta normalization identities, and the probabilistic
normalization obstruction for infinite-mean renewal processes with regularly varying right tail of
index $\alpha \in (0, 1)$.

## Main declarations

- **Regularly varying right tails**: `MeasureTheory.Measure.HasRegularlyVaryingRightTail`,
  `MeasureTheory.Measure.integratedRightTail`, strict positivity lemmas, and Pareto / Dirac
  witnesses.
- **Erickson and Dynkin–Lamperti constants**: `ProbabilityTheory.ericksonRenewalConst`,
  `ProbabilityTheory.dynkinLampertiConst`, `ProbabilityTheory.betaNormEricksonConst`, Euler–Beta
  and reflection identities, generalized-arcsine decomposition, and the normalization obstruction
  `ProbabilityTheory.not_forall_tendsto_measureReal_renewalExcess_div_ericksonRenewalConst`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics ENNReal NNReal

namespace MeasureTheory.Measure

/-! ### 1. Regularly Varying Right Tails and Integrated Right Tails -/

/-- A Borel measure $\mu$ on $\mathbb{R}$ has a regularly varying power-law right tail of index
$\alpha \in \mathbb{R}$ with slowly varying factor $L : \mathbb{R} \to \mathbb{R}$ if $\mu$ is a
probability measure supported on $(0, \infty)$ ($\mu((-\infty, 0]) = 0$), $L$ is slowly varying at
$+\infty$, and $\mu((t, \infty)) = L(t)\,t^{-\alpha}$ in real measure for every $t > 0$. -/
def HasRegularlyVaryingRightTail (μ : Measure ℝ) (α : ℝ) (L : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Iic 0) = 0 ∧ Asymptotics.IsSlowlyVarying L ∧
    ∀ t > 0, μ.real (Set.Ioi t) = L t * t ^ (-α)

/-- Characterization of `MeasureTheory.Measure.HasRegularlyVaryingRightTail`. -/
@[simp, grind =]
lemma hasRegularlyVaryingRightTail_iff {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ} :
    μ.HasRegularlyVaryingRightTail α L ↔
      IsProbabilityMeasure μ ∧ μ (Set.Iic 0) = 0 ∧ Asymptotics.IsSlowlyVarying L ∧
        ∀ t > 0, μ.real (Set.Ioi t) = L t * t ^ (-α) := Iff.rfl

/-- The integrated right tail $m_\mu(t) = \int_0^t \mu((x, \infty))\,dx$ of a Borel measure $\mu$ on
$\mathbb{R}$. -/
noncomputable def integratedRightTail (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, μ.real (Set.Ioi x)

/-- Pointwise evaluation of `MeasureTheory.Measure.integratedRightTail`. -/
@[simp, grind =]
lemma integratedRightTail_apply (μ : Measure ℝ) (t : ℝ) :
    μ.integratedRightTail t = ∫ x in (0 : ℝ)..t, μ.real (Set.Ioi x) := (rfl)

/-- For $t \ge 0$, the integrated right tail $m_\mu(t)$ coincides with the set integral over
$(0, t]$. -/
lemma integratedRightTail_eq_setIntegral_Ioc (μ : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.integratedRightTail t = ∫ x in Set.Ioc 0 t, μ.real (Set.Ioi x) :=
  intervalIntegral.integral_of_le ht

/-- If $\mu$ has a regularly varying right tail with factor $L$, then $\mu$ is a probability
measure. -/
lemma HasRegularlyVaryingRightTail.isProbabilityMeasure {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (h : μ.HasRegularlyVaryingRightTail α L) : IsProbabilityMeasure μ := h.1

/-- If $\mu$ has a regularly varying right tail, then $\mu((-\infty, 0]) = 0$. -/
lemma HasRegularlyVaryingRightTail.measure_Iic_zero {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (h : μ.HasRegularlyVaryingRightTail α L) : μ (Set.Iic 0) = 0 := h.2.1

/-- If $\mu$ has a regularly varying right tail with factor $L$, then $L$ is slowly varying at
$+\infty$. -/
lemma HasRegularlyVaryingRightTail.isSlowlyVarying {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (h : μ.HasRegularlyVaryingRightTail α L) : Asymptotics.IsSlowlyVarying L := h.2.2.1

/-- Right-tail formula $\mu((t, \infty)) = L(t)\,t^{-\alpha}$ for $t > 0$. -/
lemma HasRegularlyVaryingRightTail.measureReal_Ioi {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (h : μ.HasRegularlyVaryingRightTail α L) {t : ℝ} (ht : 0 < t) :
    μ.real (Set.Ioi t) = L t * t ^ (-α) := h.2.2.2 t ht

/-- If $\mu$ has a regularly varying right tail with factor $L$, then $L(t) > 0$ for every
$t > 0$. -/
theorem HasRegularlyVaryingRightTail.slowlyVarying_pos {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (h : μ.HasRegularlyVaryingRightTail α L) {t : ℝ} (ht : 0 < t) : 0 < L t := by
  obtain ⟨u, hu_gt, hLu⟩ := ((eventually_gt_atTop t).and h.isSlowlyVarying.eventually_pos).exists
  have := h.isProbabilityMeasure
  have hmu : 0 < μ.real (Set.Ioi t) :=
    (show 0 < μ.real (Set.Ioi u) by
      rw [h.measureReal_Ioi (ht.trans hu_gt)]
      exact mul_pos hLu (Real.rpow_pos_of_pos (ht.trans hu_gt) _)).trans_le
      (measureReal_mono (Set.Ioi_subset_Ioi hu_gt.le))
  rw [h.measureReal_Ioi ht] at hmu
  exact pos_of_mul_pos_left hmu (Real.rpow_nonneg ht.le _)

/-- If $\mu$ has a regularly varying right tail, then $\mu((t, \infty)) > 0$ for every $t > 0$. -/
theorem HasRegularlyVaryingRightTail.measureReal_Ioi_pos {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (h : μ.HasRegularlyVaryingRightTail α L) {t : ℝ} (ht : 0 < t) : 0 < μ.real (Set.Ioi t) := by
  rw [h.measureReal_Ioi ht]; exact mul_pos (h.slowlyVarying_pos ht) (Real.rpow_pos_of_pos ht _)

/-- If $\mu$ has a regularly varying right tail, then $\mu((M, \infty)) > 0$ for every
$M \in \mathbb{N}$ (including $M = 0$, where $\mu((0, \infty)) = 1$). -/
theorem HasRegularlyVaryingRightTail.measureReal_Ioi_nat_pos {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (h : μ.HasRegularlyVaryingRightTail α L) (M : ℕ) : 0 < μ.real (Set.Ioi (M : ℝ)) := by
  have := h.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [Nat.cast_zero, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      measureReal_def, h.measure_Iic_zero, ENNReal.toReal_zero, sub_zero]
    exact zero_lt_one
  · exact h.measureReal_Ioi_pos (Nat.cast_pos.mpr hM)

/-- If $\mu$ has a regularly varying right tail, then its integrated right tail $m_\mu(t)$ is
strictly positive for every $t > 0$. -/
theorem HasRegularlyVaryingRightTail.integratedRightTail_pos {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (h : μ.HasRegularlyVaryingRightTail α L) {t : ℝ} (ht : 0 < t) :
    0 < μ.integratedRightTail t := by
  have := h.isProbabilityMeasure
  have hle : ∫ x in (0 : ℝ)..t, μ.real (Set.Ioi t) ≤ ∫ x in (0 : ℝ)..t, μ.real (Set.Ioi x) :=
    intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
      (Antitone.intervalIntegrable fun _ _ hxy ↦ measureReal_mono (Set.Ioi_subset_Ioi hxy))
      fun _ hx ↦ measureReal_mono (Set.Ioi_subset_Ioi hx.2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  exact (mul_pos ht (h.measureReal_Ioi_pos ht)).trans_le hle

end MeasureTheory.Measure

namespace ProbabilityTheory

private lemma paretoMeasure_one_real_Ioi {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    (paretoMeasure 1 α).real (Set.Ioi t) = if t < 1 then 1 else t ^ (-α) := by
  have := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα t]
  split_ifs
  · exact sub_zero 1
  · rw [sub_sub_cancel, one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]

/-- For $\alpha > 0$, the scale-$1$ Pareto law `paretoMeasure 1 α` has a regularly varying right
tail of index $\alpha$. -/
theorem exists_hasRegularlyVaryingRightTail_paretoMeasure {α : ℝ} (hα : 0 < α) :
    ∃ L : ℝ → ℝ, (paretoMeasure 1 α).HasRegularlyVaryingRightTail α L := by
  have hprob := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  refine ⟨fun t ↦ if t < 1 then t ^ α else 1, hprob, ?_, ?_, fun t ht ↦ ?_⟩
  · simpa [ite_eq_left zero_lt_one, cdf_eq_real, measureReal_eq_zero_iff] using
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα 0
  · exact (Asymptotics.isSlowlyVarying_const zero_lt_one).congr
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ ht ↦ (ite_eq_right (not_lt.mpr ht)).symm)
  · rw [paretoMeasure_one_real_Ioi hα ht]; dsimp only; split_ifs
    · rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    · rw [one_mul]

/-- Negative witness: the point mass $\delta_1$ at $1$ does not have a regularly varying right tail
of any real index $\alpha$. -/
theorem not_exists_hasRegularlyVaryingRightTail_dirac (α : ℝ) :
    ¬ ∃ L : ℝ → ℝ, (Measure.dirac (1 : ℝ)).HasRegularlyVaryingRightTail α L := by
  rintro ⟨L, h⟩
  have hpos := h.measureReal_Ioi_pos two_pos
  simp [measureReal_def] at hpos

/-- Non-vacuity witness: for every $\alpha > 0$, there exists a probability measure on $\mathbb{R}$
with a regularly varying right tail of index $\alpha$. -/
theorem exists_isProbabilityMeasure_hasRegularlyVaryingRightTail {α : ℝ} (hα : 0 < α) :
    ∃ (μ : Measure ℝ) (L : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ μ.HasRegularlyVaryingRightTail α L :=
  let ⟨L, hL⟩ := exists_hasRegularlyVaryingRightTail_paretoMeasure hα
  ⟨paretoMeasure 1 α, L, hL.isProbabilityMeasure, hL⟩

/-- Non-tautology witness: for every $\alpha \in \mathbb{R}$, there exists a probability measure on
$\mathbb{R}$ supported on $(0, \infty)$ that does not have a regularly varying right tail of index
$\alpha$. -/
theorem exists_isProbabilityMeasure_not_hasRegularlyVaryingRightTail (α : ℝ) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iic 0) = 0 ∧
      ∀ L : ℝ → ℝ, ¬ μ.HasRegularlyVaryingRightTail α L :=
  ⟨Measure.dirac (1 : ℝ), inferInstance, by simp, fun L hL ↦
    not_exists_hasRegularlyVaryingRightTail_dirac α ⟨L, hL⟩⟩

/-! ### 2. Erickson and Dynkin–Lamperti Renewal Constants and Beta Normalization -/

/-- The Erickson renewal constant $c^*(\alpha) = (\Gamma(\alpha)\,\Gamma(2 - \alpha))^{-1}$. -/
noncomputable def ericksonRenewalConst (α : ℝ) : ℝ :=
  (Real.Gamma α * Real.Gamma (2 - α))⁻¹

/-- Pointwise evaluation of `ProbabilityTheory.ericksonRenewalConst`. -/
@[simp, grind =]
lemma ericksonRenewalConst_apply (α : ℝ) :
    ericksonRenewalConst α = (Real.Gamma α * Real.Gamma (2 - α))⁻¹ := (rfl)

/-- The Dynkin–Lamperti constant
$c_{\mathrm{DL}}(\alpha) = (\Gamma(\alpha)\,\Gamma(1 - \alpha))^{-1}$. -/
noncomputable def dynkinLampertiConst (α : ℝ) : ℝ :=
  (Real.Gamma α * Real.Gamma (1 - α))⁻¹

/-- Pointwise evaluation of `ProbabilityTheory.dynkinLampertiConst`. -/
@[simp, grind =]
lemma dynkinLampertiConst_apply (α : ℝ) :
    dynkinLampertiConst α = (Real.Gamma α * Real.Gamma (1 - α))⁻¹ := (rfl)

/-- The Beta-normalized Erickson constant
$\tilde{c}^*(\alpha) = c^*(\alpha) \int_0^1 (1 - r)^{-\alpha} r^{\alpha - 1}\,dr$. -/
noncomputable def betaNormEricksonConst (α : ℝ) : ℝ :=
  ericksonRenewalConst α * ∫ r in (0 : ℝ)..1, (1 - r) ^ (-α) * r ^ (α - 1)

/-- Pointwise evaluation of `ProbabilityTheory.betaNormEricksonConst`. -/
@[simp, grind =]
lemma betaNormEricksonConst_apply (α : ℝ) :
    betaNormEricksonConst α =
      ericksonRenewalConst α * ∫ r in (0 : ℝ)..1, (1 - r) ^ (-α) * r ^ (α - 1) := (rfl)

/-- Open-unit-interval representation of `betaNormEricksonConst`. -/
lemma betaNormEricksonConst_eq_setIntegral_Ioo (α : ℝ) :
    betaNormEricksonConst α =
      ericksonRenewalConst α * ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r) ^ (-α) * r ^ (α - 1) := by
  rw [betaNormEricksonConst_apply, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- For $\alpha \in (0, 2)$, the Erickson renewal constant $c^*(\alpha)$ is strictly positive. -/
theorem ericksonRenewalConst_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 2) :
    0 < ericksonRenewalConst α := by
  rw [ericksonRenewalConst_apply]
  exact inv_pos.mpr (mul_pos (Real.Gamma_pos_of_pos hα.1)
    (Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)))

/-- For $\alpha < 1$, the Dynkin–Lamperti constant satisfies
$c_{\mathrm{DL}}(\alpha) = (1 - \alpha) c^*(\alpha)$. -/
theorem dynkinLampertiConst_eq_one_sub_mul_ericksonRenewalConst {α : ℝ} (hα : α < 1) :
    dynkinLampertiConst α = (1 - α) * ericksonRenewalConst α := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα).ne'
  rw [dynkinLampertiConst_apply, ericksonRenewalConst_apply,
    show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α]
  field_simp [h1α]

/-- Euler reflection representation of the Erickson renewal constant: for any
$\alpha \in \mathbb{R}$ with $\alpha \ne 1$,
$c^*(\alpha) = \frac{\sin(\pi \alpha)}{\pi (1 - \alpha)}$. -/
theorem ericksonRenewalConst_eq_sin_div {α : ℝ} (hne : α ≠ 1) :
    ericksonRenewalConst α = Real.sin (Real.pi * α) / (Real.pi * (1 - α)) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [ericksonRenewalConst_apply, show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α,
    mul_left_comm, Real.Gamma_mul_Gamma_one_sub α]
  field_simp [Real.pi_ne_zero, h1α]

/-- For $\alpha \in (0, 1)$, the unit-interval Beta integral satisfies
$\int_0^1 (1 - r)^{-\alpha} r^{\alpha - 1}\,dr = \Gamma(\alpha)\,\Gamma(1 - \alpha)$. -/
theorem integral_one_sub_rpow_neg_mul_rpow_sub_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ r in (0 : ℝ)..1, (1 - r) ^ (-α) * r ^ (α - 1) = Real.Gamma α * Real.Gamma (1 - α) := by
  rw [intervalIntegral.integral_congr fun r _ ↦
      show (1 - r) ^ (-α) * r ^ (α - 1) = r ^ (α - 1) * (1 - r) ^ ((1 - α) - 1) by
        rw [show (1 - α) - 1 = -α by ring, mul_comm],
    TauCeti.integral_rpow_mul_one_sub_rpow hα.1 (sub_pos.mpr hα.2), beta,
    add_sub_cancel, Real.Gamma_one, div_one]

private lemma one_div_rpow_mul_add_one_eq (α : ℝ) {y : ℝ} (hy : 0 < y) :
    1 / (y ^ α * (y + 1)) = y ^ (1 - α - 1) * (1 + y) ^ (-1 : ℝ) := by
  rw [show 1 - α - 1 = -α by ring, Real.rpow_neg hy.le, Real.rpow_neg_one, add_comm 1 y]
  field_simp

/-- For $\alpha \in (0, 1)$, the positive-half-line Euler integral satisfies
$\int_0^\infty \frac{1}{y^\alpha (y + 1)}\,dy = \Gamma(\alpha)\,\Gamma(1 - \alpha)$. -/
theorem setIntegral_Ioi_one_div_rpow_mul_add_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ y in Set.Ioi (0 : ℝ), 1 / (y ^ α * (y + 1)) = Real.Gamma α * Real.Gamma (1 - α) := by
  have hsecond := TauCeti.integral_rpow_mul_one_add_rpow (sub_pos.mpr hα.2) hα.1
  rw [sub_add_cancel, beta, sub_add_cancel, Real.Gamma_one, div_one, mul_comm] at hsecond
  exact (setIntegral_congr_fun measurableSet_Ioi fun _ hy ↦
    one_div_rpow_mul_add_one_eq α hy).trans hsecond

/-- For $\alpha \in (0, 1)$, $(1 - \alpha)\,\tilde{c}^*(\alpha) = 1$. -/
theorem one_sub_mul_betaNormEricksonConst {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - α) * betaNormEricksonConst α = 1 := by
  rw [betaNormEricksonConst_apply, ← mul_assoc,
    ← dynkinLampertiConst_eq_one_sub_mul_ericksonRenewalConst hα.2,
    integral_one_sub_rpow_neg_mul_rpow_sub_one hα, dynkinLampertiConst_apply]
  exact inv_mul_cancel₀
    (mul_ne_zero (Real.Gamma_pos_of_pos hα.1).ne' (Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)).ne')

private lemma integrableOn_one_div_rpow_mul_add_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun y : ℝ ↦ 1 / (y ^ α * (y + 1))) (Set.Ioi 0) volume := by
  have hint := TauCeti.integrableOn_rpow_mul_one_add_rpow (sub_pos.mpr hα.2) hα.1
  rw [sub_add_cancel] at hint
  exact hint.congr_fun (fun _ hy ↦ (one_div_rpow_mul_add_one_eq α hy).symm) measurableSet_Ioi

/-- For $\alpha \in (0, 1)$, the Dynkin–Lamperti cumulative integral on $(0, x]$ tends to $1$ as
$x \to +\infty$ (set-integral form). -/
theorem tendsto_setIntegral_Ioc_dynkinLampertiConst_div_atTop {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioc 0 x, dynkinLampertiConst α / (y ^ α * (y + 1)))
      atTop (𝓝 1) := by
  have h_mul := (intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
    (integrableOn_one_div_rpow_mul_add_one hα) tendsto_id).const_mul (dynkinLampertiConst α)
  rw [setIntegral_Ioi_one_div_rpow_mul_add_one hα, dynkinLampertiConst_apply,
    inv_mul_cancel₀ (mul_ne_zero (Real.Gamma_pos_of_pos hα.1).ne'
      (Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)).ne')] at h_mul
  refine h_mul.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only [id_eq]
  rw [← dynkinLampertiConst_apply, intervalIntegral.integral_of_le hx, ← integral_const_mul]
  simp_rw [mul_one_div]

/-- For $\alpha \in (0, 1)$, the Dynkin–Lamperti interval integral
$\int_0^x \frac{c_{\mathrm{DL}}(\alpha)}{y^\alpha (y + 1)}\,dy$ tends to $1$ as $x \to +\infty$. -/
theorem tendsto_integral_dynkinLampertiConst_div_atTop {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, dynkinLampertiConst α / (y ^ α * (y + 1)))
      atTop (𝓝 1) :=
  (tendsto_setIntegral_Ioc_dynkinLampertiConst_div_atTop hα).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ (intervalIntegral.integral_of_le hx).symm)

/-- Exact finite-horizon Dynkin–Lamperti tail-and-CDF decomposition: for $\alpha \in (0, 1)$ and
every $x > 0$,
$c_{\mathrm{DL}}(\alpha) \int_0^1 u^{\alpha - 1} (1 + x - u)^{-\alpha}\,du +
\int_0^x \frac{c_{\mathrm{DL}}(\alpha)}{y^\alpha (y + 1)}\,dy = 1$. -/
theorem dynkinLampertiConst_mul_integral_add_integral_eq_one {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    dynkinLampertiConst α * (∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 + x - u) ^ (-α)) +
      (∫ y in (0 : ℝ)..x, dynkinLampertiConst α / (y ^ α * (y + 1))) = 1 := by
  have hx1 : 0 < 1 + x := by linarith
  have hu01 : x / (1 + x) < 1 := (div_lt_one hx1).mpr (by linarith)
  have h1 := TauCeti.integral_Ioi_rpow_one_add_rpow_eq_interval_tail (a := 1 - α) (b := α) hu01
  rw [show (x / (1 + x)) / (1 - x / (1 + x)) = x by field_simp [hx1.ne']; ring,
    sub_add_cancel] at h1
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (fun t : ℝ ↦ t ^ (1 - α - 1) * (1 - t) ^ (α - 1)) (a := 0) (b := 1) (-(1 + x)⁻¹) 1
  simp only [mul_zero, zero_add, mul_one, ← sub_eq_neg_add, smul_eq_mul] at hsub
  rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp [hx1.ne']; ring,
    intervalIntegral.integral_symm (x / (1 + x)) 1] at hsub
  have h_tail_eq : ∫ y in Set.Ioi x, 1 / (y ^ α * (y + 1)) =
      ∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 + x - u) ^ (-α) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun _ hy ↦
        one_div_rpow_mul_add_one_eq α (hx.trans hy),
      h1, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu01.le,
      show ∫ t in x / (1 + x)..1, t ^ (1 - α - 1) * (1 - t) ^ (α - 1) =
        (1 + x)⁻¹ * ∫ u in (0 : ℝ)..1,
          (-(1 + x)⁻¹ * u + 1) ^ (1 - α - 1) * (1 - (-(1 + x)⁻¹ * u + 1)) ^ (α - 1) by linarith,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hu
    rw [show -(1 + x)⁻¹ * u + 1 = (1 + x - u) / (1 + x) by field_simp [hx1.ne']; ring,
      show 1 - (1 + x - u) / (1 + x) = u / (1 + x) by field_simp [hx1.ne']; ring,
      show 1 - α - 1 = -α by ring, Real.div_rpow (by linarith [hu.2]) hx1.le,
      Real.div_rpow hu.1.le hx1.le, div_mul_div_comm, ← Real.rpow_add hx1,
      show -α + (α - 1) = -1 by ring, Real.rpow_neg_one, div_inv_eq_mul]
    field_simp [hx1.ne']
  have hint := integrableOn_one_div_rpow_mul_add_one hα
  rw [← h_tail_eq, intervalIntegral.integral_of_le hx.le]
  simp_rw [← mul_one_div (dynkinLampertiConst α), integral_const_mul]
  rw [← mul_add, add_comm,
    ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx.le)),
    Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_Ioi_one_div_rpow_mul_add_one hα,
    dynkinLampertiConst_apply]
  exact inv_mul_cancel₀
    (mul_ne_zero (Real.Gamma_pos_of_pos hα.1).ne' (Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)).ne')

/-- For $\alpha \in (0, 1)$, the unnormalized Erickson integral
$\int_0^x \frac{c^*(\alpha)}{y^\alpha (y + 1)}\,dy$ tends to $(1 - \alpha)^{-1} > 1$ as
$x \to +\infty$. -/
theorem tendsto_integral_ericksonRenewalConst_div_atTop {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, ericksonRenewalConst α / (y ^ α * (y + 1)))
      atTop (𝓝 ((1 - α)⁻¹)) := by
  have hlim := (tendsto_integral_dynkinLampertiConst_div_atTop hα).const_mul ((1 - α)⁻¹)
  rw [mul_one] at hlim
  refine hlim.congr fun x ↦ ?_
  simp_rw [dynkinLampertiConst_eq_one_sub_mul_ericksonRenewalConst hα.2, mul_div_assoc,
    intervalIntegral.integral_const_mul, inv_mul_cancel_left₀ (sub_pos.mpr hα.2).ne']

/-- Probabilistic normalization obstruction: for $\alpha \in (0, 1)$, on no probability space
$(\Omega, \mathbb{P})$ with waiting times $T : \mathbb{N} \to \Omega \to \mathbb{R}_{\ge 0}$ can
$\mathbb{P}(E_t / t \le x)$ converge to $\int_0^x c^*(\alpha) y^{-\alpha} (y + 1)^{-1}\,dy$ for
every $x > 0$. -/
theorem not_forall_tendsto_measureReal_renewalExcess_div_ericksonRenewalConst
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℕ → Ω → ℝ≥0) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∀ x > 0,
      Tendsto (fun t : ℝ≥0 ↦
        P.real {ω | (TauCeti.Probability.renewalExcess T t ω : ℝ) / (t : ℝ) ≤ x})
        atTop (𝓝 (∫ y in (0 : ℝ)..x, ericksonRenewalConst α / (y ^ α * (y + 1)))) := by
  intro hconv
  obtain ⟨x, hx_pos, hx_gt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_integral_ericksonRenewalConst_div_atTop hα).eventually
      (lt_mem_nhds ((one_lt_inv₀ (sub_pos.mpr hα.2)).mpr (by linarith [hα.1]))))).exists
  have hle1 : ∫ y in (0 : ℝ)..x, ericksonRenewalConst α / (y ^ α * (y + 1)) ≤ 1 :=
    le_of_tendsto (hconv x hx_pos) (Eventually.of_forall fun _ ↦ measureReal_le_one)
  linarith

end ProbabilityTheory
