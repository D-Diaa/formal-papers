module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv
public import TauCeti.Probability.Distributions.Pareto.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Polar Regular Variation and Scale-Invariant Pareto Measures

This module formalizes the scale-invariant Pareto tail measure $\nu_\alpha$ on $(0, \infty)$,
the extended polar transform on normed spaces and its product measure $\nu_\alpha \otimes S$,
polar multivariate regular variation for Borel probability measures on normed spaces, the
regular variation rate $\lambda(\eta) = \eta^{-1} H(\eta^{-1}) \in \mathrm{RV}_{\alpha - 1}$ at
$0^+$, power-product scaling $\eta (\lambda(\eta))^k$, Potter-style polynomial brackets near
$0^+$, and the Pareto-product construction of polar regularly varying measures.

## Main declarations

- `ProbabilityTheory.tailPowerMeasure`, `ProbabilityTheory.tailPowerMeasure_Ioi`,
  `ProbabilityTheory.tailPowerMeasure_map_smul`,
  `ProbabilityTheory.tailPowerMeasure_restrict_Ici_one`,
  `ProbabilityTheory.sigmaFinite_tailPowerMeasure`: the scale-invariant Pareto tail measure
  $\nu_\alpha$ on $(0, \infty)$ with density $\alpha r^{-\alpha - 1} \mathbf{1}_{(0, \infty)}(r)$.
- `ProbabilityTheory.polarCoords`,
  `ProbabilityTheory.polarCoords_eq_homeomorphUnitSphereProdOfNormPos`,
  `ProbabilityTheory.polarMeasure`, `ProbabilityTheory.polarMeasure_compl_ball`,
  `ProbabilityTheory.polarMeasure_eq_map_polarCoords`,
  `ProbabilityTheory.map_polarCoords_polarMeasure`: extended polar coordinates and the polar
  product measure $\nu_\alpha \otimes S$ pushed forward to $E$.
- `ProbabilityTheory.IsPolarRegularlyVarying`,
  `ProbabilityTheory.isRegularlyVaryingAtZero_inv_mul_tail`,
  `ProbabilityTheory.isRegularlyVaryingAtZero_mul_rpow_lambda`,
  `ProbabilityTheory.rpow_eventually_le_of_isRegularlyVaryingAtZero`,
  `ProbabilityTheory.isPolarRegularlyVarying_paretoProd`: polar regular variation, index
  transformations at $0^+$, polynomial Potter brackets, and the Pareto-product construction.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Filter Topology Set Asymptotics TauCeti
open scoped ENNReal NNReal

/-! ### 1. Scale-Invariant Pareto Tail Measure on $(0, \infty)$ -/

/-- The scale-invariant Pareto tail measure $\nu_\alpha$ on $\mathbb{R}$, supported on
$(0, \infty)$ with Lebesgue density $r \mapsto \alpha r^{-\alpha - 1} \mathbf{1}_{(0, \infty)}(r)$.
-/
noncomputable def tailPowerMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity
    (Set.indicator (Set.Ioi (0 : ℝ)) fun r ↦ ENNReal.ofReal (α * r ^ (-α - 1)))

/-- Definitional unfolding of `tailPowerMeasure`. -/
theorem tailPowerMeasure_def (α : ℝ) :
    tailPowerMeasure α =
      volume.withDensity
        (Set.indicator (Set.Ioi (0 : ℝ)) fun r ↦ ENNReal.ofReal (α * r ^ (-α - 1))) :=
  (rfl)

/-- The measure `tailPowerMeasure α` is $\sigma$-finite (and hence s-finite) for every
$\alpha \in \mathbb{R}$. -/
instance sigmaFinite_tailPowerMeasure (α : ℝ) : SigmaFinite (tailPowerMeasure α) := by
  rw [tailPowerMeasure_def]
  refine SigmaFinite.withDensity_of_ne_top' fun r ↦ ?_
  by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [hr]

/-- The tail power measure vanishes on $(-\infty, 0]$. -/
@[simp]
theorem tailPowerMeasure_apply_le_zero (α : ℝ) : tailPowerMeasure α (Set.Iic 0) = 0 := by
  rw [tailPowerMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iic
      fun r hr ↦ Set.indicator_of_notMem (not_lt.mpr hr) _,
    lintegral_zero]

/-- Tail measure of an open upper ray $(x, \infty)$ for $x > 0$ and $\alpha > 0$. -/
theorem tailPowerMeasure_Ioi {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    tailPowerMeasure α (Set.Ioi x) = ENNReal.ofReal (x ^ (-α)) := by
  rw [tailPowerMeasure_def, withDensity_apply _ measurableSet_Ioi]
  have hcongr :
      ∫⁻ r in Set.Ioi x,
          Set.indicator (Set.Ioi (0 : ℝ)) (fun r ↦ ENNReal.ofReal (α * r ^ (-α - 1))) r ∂volume =
        ∫⁻ r in Set.Ioi x, ENNReal.ofReal (α * r ^ (-α - 1)) ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ Set.indicator_of_mem (hx.trans hr) _
  rw [hcongr]
  have hint : IntegrableOn (fun r : ℝ ↦ α * r ^ (-α - 1)) (Set.Ioi x) :=
    ((integrableOn_Ioi_rpow_iff hx).mpr (by linarith)).const_mul α
  have hnonneg : ∀ᵐ r ∂volume.restrict (Set.Ioi x), 0 ≤ α * r ^ (-α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg hα.le (Real.rpow_nonneg (hx.trans hr).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hx]
  congr 1
  rw [show -α - 1 + 1 = -α by ring]
  field_simp [hα.ne']

/-- Tail measure of a closed upper ray $[x, \infty)$ for $x > 0$ and $\alpha > 0$. -/
theorem tailPowerMeasure_Ici {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    tailPowerMeasure α (Set.Ici x) = ENNReal.ofReal (x ^ (-α)) := by
  rw [← tailPowerMeasure_Ioi hα hx, tailPowerMeasure_def]
  exact measure_congr ((withDensity_absolutelyContinuous volume _).ae_le Ioi_ae_eq_Ici.symm)

/-- Tail measure of a bounded half-open interval $(a, b]$ for $0 < a \le b$ and $\alpha > 0$. -/
theorem tailPowerMeasure_Ioc {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b) :
    tailPowerMeasure α (Set.Ioc a b) = ENNReal.ofReal (a ^ (-α) - b ^ (-α)) := by
  have hb : 0 < b := ha.trans_le hab
  have hadd :
      tailPowerMeasure α (Set.Ioi a) =
        tailPowerMeasure α (Set.Ioc a b) + tailPowerMeasure α (Set.Ioi b) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hab, measure_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
  have hfin : tailPowerMeasure α (Set.Ioi b) ≠ ⊤ := by
    rw [tailPowerMeasure_Ioi hα hb]; exact ENNReal.ofReal_ne_top
  rw [ENNReal.eq_sub_of_add_eq hfin hadd.symm, tailPowerMeasure_Ioi hα ha,
    tailPowerMeasure_Ioi hα hb, ENNReal.ofReal_sub _ (Real.rpow_nonneg hb.le _)]

/-- For $x > 0$ and $\alpha > 0$, `tailPowerMeasure α (Set.Ioi x)` is finite. -/
theorem tailPowerMeasure_Ioi_lt_top {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    tailPowerMeasure α (Set.Ioi x) < ⊤ := by
  rw [tailPowerMeasure_Ioi hα hx]; exact ENNReal.ofReal_lt_top

/-- Scaling homogeneity of `tailPowerMeasure α`: dilation by $c > 0$ multiplies the measure by
$c^\alpha$. The hypothesis `0 < α` is kept for API uniformity with the Pareto tail regime. -/
theorem tailPowerMeasure_map_smul {α c : ℝ} (_hα : 0 < α) (hc : 0 < c) :
    (tailPowerMeasure α).map (fun r ↦ c * r) = ENNReal.ofReal (c ^ α) • tailPowerMeasure α := by
  ext s hs
  rw [Measure.map_apply (measurable_const_mul c) hs, smul_apply, smul_eq_mul,
    tailPowerMeasure_def, withDensity_apply _ ((measurable_const_mul c) hs),
    withDensity_apply _ hs]
  let g : ℝ → ℝ≥0∞ :=
    (s ∩ Set.Ioi (0 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (α * y ^ (-α - 1)))
  have hg_meas : Measurable g :=
    Measurable.indicator
      (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).const_mul _))
      (hs.inter measurableSet_Ioi)
  have h_integrand :
      (∫⁻ r in (fun r : ℝ ↦ c * r) ⁻¹' s,
          Set.indicator (Set.Ioi (0 : ℝ)) (fun r ↦ ENNReal.ofReal (α * r ^ (-α - 1))) r ∂volume) =
        ∫⁻ r, ENNReal.ofReal (c ^ (α + 1)) * g (c * r) ∂volume := by
    rw [← lintegral_indicator ((measurable_const_mul c) hs)]
    refine lintegral_congr fun r ↦ ?_
    by_cases hrs : c * r ∈ s <;> by_cases hr0 : 0 < r
    · have hpow : c ^ (α + 1) * (α * (c * r) ^ (-α - 1)) = α * r ^ (-α - 1) := by
        rw [Real.mul_rpow hc.le hr0.le, mul_left_comm α, ← mul_assoc, ← Real.rpow_add hc,
          show α + 1 + (-α - 1) = (0 : ℝ) by ring, Real.rpow_zero, one_mul]
      have hrs' : r ∈ (fun x : ℝ ↦ c * x) ⁻¹' s := hrs
      have hmem_g : c * r ∈ s ∩ Set.Ioi (0 : ℝ) := ⟨hrs, mul_pos hc hr0⟩
      rw [Set.indicator_of_mem hrs', Set.indicator_of_mem hr0]
      dsimp only [g]
      rw [Set.indicator_of_mem hmem_g, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), hpow]
    · have hcr0 : ¬ 0 < c * r := fun h ↦ hr0 (pos_of_mul_pos_right h hc.le)
      simp [hrs, hr0, hcr0, g]
    · simp [hrs, g]
    · simp [hrs, g]
  have hgc : Measurable fun r : ℝ ↦ g (c * r) := hg_meas.comp (measurable_const_mul c)
  rw [h_integrand, lintegral_const_mul _ hgc, ← lintegral_map hg_meas (measurable_const_mul c),
    Real.map_volume_mul_left hc.ne', lintegral_smul_measure, abs_of_pos (inv_pos.mpr hc)]
  change ENNReal.ofReal (c ^ (α + 1)) * (ENNReal.ofReal c⁻¹ * ∫⁻ y, g y ∂volume) = _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), Real.rpow_add hc,
    Real.rpow_one, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  congr 1
  rw [← lintegral_indicator hs]
  exact lintegral_congr fun y ↦ by
    by_cases hys : y ∈ s <;> by_cases hy0 : 0 < y <;> simp [g, hys, hy0]

/-- Restricting `tailPowerMeasure α` to $[1, \infty)$ recovers the unit-scale Pareto probability
measure `paretoMeasure 1 α`. The hypothesis `0 < α` is kept for API uniformity with the Pareto
tail regime. -/
theorem tailPowerMeasure_restrict_Ici_one {α : ℝ} (_hα : 0 < α) :
    (tailPowerMeasure α).restrict (Set.Ici 1) = paretoMeasure 1 α := by
  rw [tailPowerMeasure_def, restrict_withDensity measurableSet_Ici,
    ← withDensity_indicator measurableSet_Ici, paretoMeasure]
  congr 1; ext r
  by_cases hr : 1 ≤ r
  · simp [hr, zero_lt_one.trans_le hr, paretoPDF_of_le, sub_eq_add_neg, add_comm]
  · simp [hr, paretoPDF_of_lt (not_le.mp hr)]

/-! ### 2. Extended Polar Transform and Polar Product Measure -/

/-- Extended polar coordinate map sending $0 \in E$ to $(0, u_0)$ and $x \neq 0$ to
$(\|x\|, \|x\|^{-1} x) \in \mathbb{R} \times \mathbb{S}(0, 1)$. -/
noncomputable def polarCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₀ : Metric.sphere (0 : E) 1) (x : E) : ℝ × Metric.sphere (0 : E) 1 := by
  classical
  exact if hx : x = 0 then (0, u₀)
  else (‖x‖, ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩)

/-- Definitional unfolding of `polarCoords`. -/
theorem polarCoords_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (u₀ : Metric.sphere (0 : E) 1) (x : E) :
    polarCoords u₀ x =
      if hx : x = 0 then (0, u₀)
      else (‖x‖, ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩) := by
  classical
  by_cases hx : x = 0 <;> simp [polarCoords, hx]

/-- Evaluation of `polarCoords` at the origin. -/
@[simp]
theorem polarCoords_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₀ : Metric.sphere (0 : E) 1) :
    polarCoords u₀ (0 : E) = (0, u₀) := by
  classical
  rw [polarCoords_def]; simp

/-- Evaluation of `polarCoords` at a nonzero vector $x \neq 0$. -/
theorem polarCoords_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₀ : Metric.sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    polarCoords u₀ x =
      (‖x‖, ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩) := by
  classical
  rw [polarCoords]; split_ifs with h
  · exact absurd h hx
  · rfl

/-- The radial coordinate of `polarCoords u₀ x` is always `‖x‖`. -/
@[simp]
theorem polarCoords_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₀ : Metric.sphere (0 : E) 1) (x : E) :
    (polarCoords u₀ x).1 = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [polarCoords_of_ne_zero u₀ hx]

/-- For $x \neq 0$, the angular coordinate of `polarCoords u₀ x` coerces to $\|x\|^{-1} x$. -/
theorem polarCoords_snd_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₀ : Metric.sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    ((polarCoords u₀ x).2 : E) = ‖x‖⁻¹ • x := by
  simp [polarCoords_of_ne_zero u₀ hx]

/-- Reconstruction of a nonzero vector from its polar coordinates. -/
theorem polarCoords_snd_smul_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₀ : Metric.sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    (polarCoords u₀ x).1 • ((polarCoords u₀ x).2 : E) = x := by
  rw [polarCoords_fst, polarCoords_snd_of_ne_zero u₀ hx, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

/-- Continuity of `polarCoords u₀` away from the origin. -/
theorem continuousOn_polarCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₀ : Metric.sphere (0 : E) 1) :
    ContinuousOn (polarCoords u₀) {x : E | x ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hnorm : Continuous (fun x : {x : E | x ≠ 0} ↦ ‖(x : E)‖) := continuous_subtype_val.norm
  have hdir : Continuous (fun x : {x : E | x ≠ 0} ↦ ‖(x : E)‖⁻¹ • (x : E)) :=
    (hnorm.inv₀ fun x ↦ norm_ne_zero_iff.mpr x.2).smul continuous_subtype_val
  have hmem : ∀ x : {x : E | x ≠ 0}, ‖(x : E)‖⁻¹ • (x : E) ∈ Metric.sphere (0 : E) 1 := fun x ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]
  refine (hnorm.prodMk (hdir.subtype_mk hmem)).congr fun x ↦ ?_
  symm; simp only [Set.domRestrict_apply, polarCoords_of_ne_zero u₀ x.2]

/-- Measurability of `polarCoords u₀` on any Borel normed space. -/
@[fun_prop]
theorem measurable_polarCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u₀ : Metric.sphere (0 : E) 1) :
    Measurable (polarCoords u₀) := by
  have h1 : Measurable (fun x : E ↦ (polarCoords u₀ x).1) := by
    have heq : (fun x : E ↦ (polarCoords u₀ x).1) = fun x : E ↦ ‖x‖ :=
      funext (polarCoords_fst u₀)
    rw [heq]; exact (continuous_norm (E := E)).measurable
  have h2 : Measurable (fun x : E ↦ (polarCoords u₀ x).2) := by
    have hc : ContinuousOn (fun x : E ↦ (polarCoords u₀ x).2) {(0 : E)}ᶜ :=
      (continuous_snd (X := ℝ) (Y := Metric.sphere (0 : E) 1)).comp_continuousOn
        (continuousOn_polarCoords u₀)
    exact measurable_of_continuousOn_compl_singleton (0 : E) hc
  exact h1.prodMk h2

/-- Link between `polarCoords` on `{x : E | 0 < ‖x‖}` and
`TauCeti.homeomorphUnitSphereProdOfNormPos`. -/
theorem polarCoords_eq_homeomorphUnitSphereProdOfNormPos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₀ : Metric.sphere (0 : E) 1) (x : {x : E | 0 < ‖x‖}) :
    polarCoords u₀ (x : E) =
      (((TauCeti.homeomorphUnitSphereProdOfNormPos E x).2 : ℝ),
        (TauCeti.homeomorphUnitSphereProdOfNormPos E x).1) := by
  have hx : (x : E) ≠ 0 := norm_pos_iff.mp x.2
  ext
  · simp [polarCoords_fst]
  · simp [polarCoords_snd_of_ne_zero u₀ hx]

/-- The polar product measure on $E$, obtained by pushing `(tailPowerMeasure α).prod S`
forward along $(r, u) \mapsto r u$. -/
noncomputable def polarMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (α : ℝ) (S : Measure (Metric.sphere (0 : E) 1)) : Measure E :=
  ((tailPowerMeasure α).prod S).map (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ p.1 • (p.2 : E))

/-- Definitional unfolding of `polarMeasure`. -/
theorem polarMeasure_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (α : ℝ) (S : Measure (Metric.sphere (0 : E) 1)) :
    polarMeasure α S =
      ((tailPowerMeasure α).prod S).map
        (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) :=
  (rfl)

private lemma measurable_smul_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) :=
  measurable_fst.smul (measurable_subtype_coe.comp measurable_snd)

private lemma norm_pos_smul_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (u : Metric.sphere (0 : E) 1) : ‖r • (u : E)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.2, mul_one, abs_of_pos hr]

private lemma polarCoords_pos_smul_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₀ : Metric.sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) (u : Metric.sphere (0 : E) 1) :
    polarCoords u₀ (r • (u : E)) = (r, u) := by
  have hnorm : ‖r • (u : E)‖ = r := norm_pos_smul_sphere hr u
  have hne : r • (u : E) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact hr.ne' hnorm.symm
  rw [polarCoords_of_ne_zero u₀ hne]
  ext
  · exact hnorm
  · simp [hnorm, smul_smul, hr.ne']

private lemma preimage_norm_gt_smul_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) :
    (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) ⁻¹' {x : E | r < ‖x‖} =
      (Set.Iio (-r) ×ˢ Set.univ) ∪ (Set.Ioi r ×ˢ Set.univ) := by
  ext ⟨s, u⟩
  simp [norm_smul, Real.norm_eq_abs, lt_abs, lt_neg, or_comm]

private lemma measure_union_eq_right_of_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hs : μ s = 0) : μ (s ∪ t) = μ t :=
  le_antisymm ((measure_union_le s t).trans (by rw [hs, zero_add]))
    (measure_mono Set.subset_union_right)

/-- The polar product measure assigns zero mass to the origin `{0}`. -/
@[simp]
theorem polarMeasure_singleton_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (α : ℝ) (S : Measure (Metric.sphere (0 : E) 1)) :
    polarMeasure α S {0} = 0 := by
  rw [polarMeasure_def]
  by_cases hS : SFinite S
  · rw [Measure.map_apply measurable_smul_sphere (measurableSet_singleton 0)]
    have hpre :
        (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) ⁻¹' {0} = {0} ×ˢ Set.univ := by
      ext ⟨r, u⟩
      have hu : (u : E) ≠ 0 := fun h0 ↦ by have h := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at h
      simp [smul_eq_zero, hu]
    have h0 : tailPowerMeasure α {0} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl))
        (tailPowerMeasure_apply_le_zero α)
    rw [hpre, Measure.prod_prod, h0, zero_mul]
  · rw [Measure.prod_eq_zero_of_not_sfinite hS, Measure.map_zero, FunLike.coe_zero, Pi.zero_apply]

/-- Polar product measure of the exterior ball $\{x \in E : r < \|x\|\}$ for $r > 0$ and
$\alpha > 0$. -/
theorem polarMeasure_compl_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (S : Measure (Metric.sphere (0 : E) 1)) [SFinite S] :
    polarMeasure α S {x : E | r < ‖x‖} = ENNReal.ofReal (r ^ (-α)) * S Set.univ := by
  have hmset : MeasurableSet {x : E | r < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [polarMeasure_def, Measure.map_apply measurable_smul_sphere hmset,
    preimage_norm_gt_smul_sphere]
  have hnull : ((tailPowerMeasure α).prod S) (Set.Iio (-r) ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, measure_mono_null (Set.Iio_subset_Iic (by linarith))
      (tailPowerMeasure_apply_le_zero α), zero_mul]
  rw [measure_union_eq_right_of_null hnull, Measure.prod_prod, tailPowerMeasure_Ioi hα hr]

/-- On measurable sets $B \subseteq E \setminus \{0\}$, `polarMeasure α S B` equals the
`(tailPowerMeasure α).prod S` measure of `polarCoords u₀ '' B`. -/
theorem polarMeasure_eq_map_polarCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (α : ℝ) (S : Measure (Metric.sphere (0 : E) 1))
    (u₀ : Metric.sphere (0 : E) 1) {B : Set E} (hB : MeasurableSet B)
    (hB0 : B ⊆ {x : E | x ≠ 0}) :
    polarMeasure α S B = ((tailPowerMeasure α).prod S) (polarCoords u₀ '' B) := by
  rw [polarMeasure_def]
  by_cases hS : SFinite S
  · rw [Measure.map_apply measurable_smul_sphere hB]
    let f : ℝ × Metric.sphere (0 : E) 1 → E := fun p ↦ p.1 • (p.2 : E)
    have himg : polarCoords u₀ '' B = (f ⁻¹' B) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      ext ⟨r, u⟩
      refine ⟨?_, fun ⟨hmem, hr0, _⟩ ↦ ⟨r • (u : E), hmem, polarCoords_pos_smul_sphere u₀ hr0 u⟩⟩
      rintro ⟨x, hxB, hxu⟩
      have hx0 : x ≠ 0 := hB0 hxB
      have hfst : (polarCoords u₀ x).1 = r := congr_arg Prod.fst hxu
      have hsnd : (polarCoords u₀ x).2 = u := congr_arg Prod.snd hxu
      have hrec : r • (u : E) = x := by rw [← hfst, ← hsnd]; exact polarCoords_snd_smul_fst u₀ hx0
      exact ⟨by simpa [f, hrec] using hxB,
        ⟨(by rw [← hfst, polarCoords_fst]; exact norm_pos_iff.mpr hx0), trivial⟩⟩
    have hnull :
        ((tailPowerMeasure α).prod S) ((f ⁻¹' B) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)ᶜ) = 0 := by
      refine measure_mono_null ?_ (by rw [Measure.prod_prod, tailPowerMeasure_apply_le_zero,
        zero_mul] : ((tailPowerMeasure α).prod S) (Set.Iic (0 : ℝ) ×ˢ Set.univ) = 0)
      rintro ⟨r, u⟩ ⟨_, hnot⟩
      exact ⟨not_lt.mp fun hr0 ↦ hnot ⟨hr0, trivial⟩, trivial⟩
    change ((tailPowerMeasure α).prod S) (f ⁻¹' B) = _
    rw [← Set.inter_union_compl (f ⁻¹' B) (Set.Ioi (0 : ℝ) ×ˢ Set.univ), Set.union_comm,
      measure_union_eq_right_of_null hnull, himg]
  · rw [Measure.prod_eq_zero_of_not_sfinite hS, Measure.map_zero]; simp

/-- Pushing `polarMeasure α S` forward along `polarCoords u₀` recovers
`(tailPowerMeasure α).prod S`. -/
theorem map_polarCoords_polarMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (α : ℝ) (S : Measure (Metric.sphere (0 : E) 1))
    (u₀ : Metric.sphere (0 : E) 1) :
    (polarMeasure α S).map (polarCoords u₀) = (tailPowerMeasure α).prod S := by
  rw [polarMeasure_def, Measure.map_map (measurable_polarCoords u₀) measurable_smul_sphere]
  by_cases hS : SFinite S
  · have hae :
        (polarCoords u₀ ∘ fun p : ℝ × Metric.sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) =ᵐ[
          (tailPowerMeasure α).prod S] id := by
      have hnull : ((tailPowerMeasure α).prod S) (Set.Iic (0 : ℝ) ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, tailPowerMeasure_apply_le_zero, zero_mul]
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null ?_ hnull
      rintro ⟨r, u⟩ hp
      exact ⟨not_lt.mp fun hr0 ↦ hp (polarCoords_pos_smul_sphere u₀ hr0 u), trivial⟩
    rw [Measure.map_congr hae, Measure.map_id]
  · rw [Measure.prod_eq_zero_of_not_sfinite hS, Measure.map_zero]

/-! ### 3. Regular Variation Rate at $0^+$ and Polar Multivariate Regular Variation -/

/-- Polar multivariate regular variation of index $\alpha > 0$ with angular probability measure $S$
on the unit sphere of a normed space $E$: the radial upper tail is regularly varying of index
$-\alpha$ at $+\infty$, and for every bounded continuous $f : \mathbb{R} \times \mathbb{S}(0, 1)
\to \mathbb{R}$ vanishing near $r = 0$, the normalized polar expectations converge to
$\int f \, \mathrm{d}(\nu_\alpha \otimes S)$. -/
def IsPolarRegularlyVarying {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ)
    (S : Measure (Metric.sphere (0 : E) 1)) : Prop :=
  0 < α ∧
    IsProbabilityMeasure μ ∧
    IsProbabilityMeasure S ∧
    IsRegularlyVarying (fun r : ℝ ↦ μ.real {x : E | r < ‖x‖}) (-α) ∧
    ∀ (u₀ : Metric.sphere (0 : E) 1) (f : ℝ × Metric.sphere (0 : E) 1 → ℝ),
      Continuous f →
      (∃ C : ℝ, ∀ p, |f p| ≤ C) →
      (∃ δ > 0, ∀ r ≤ δ, ∀ u, f (r, u) = 0) →
      Tendsto
        (fun t : ℝ ↦
          (μ.real {x : E | t < ‖x‖})⁻¹ * ∫ x, f (t⁻¹ * ‖x‖, (polarCoords u₀ x).2) ∂μ)
        atTop (𝓝 (∫ p, f p ∂(tailPowerMeasure α).prod S))

/-- Definitional unfolding of `IsPolarRegularlyVarying`. -/
theorem isPolarRegularlyVarying_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ)
    (S : Measure (Metric.sphere (0 : E) 1)) :
    IsPolarRegularlyVarying μ α S =
      (0 < α ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure S ∧
        IsRegularlyVarying (fun r : ℝ ↦ μ.real {x : E | r < ‖x‖}) (-α) ∧
        ∀ (u₀ : Metric.sphere (0 : E) 1) (f : ℝ × Metric.sphere (0 : E) 1 → ℝ),
          Continuous f → (∃ C : ℝ, ∀ p, |f p| ≤ C) →
          (∃ δ > 0, ∀ r ≤ δ, ∀ u, f (r, u) = 0) →
          Tendsto
            (fun t : ℝ ↦
              (μ.real {x : E | t < ‖x‖})⁻¹ * ∫ x, f (t⁻¹ * ‖x‖, (polarCoords u₀ x).2) ∂μ)
            atTop (𝓝 (∫ p, f p ∂(tailPowerMeasure α).prod S))) :=
  (rfl)

/-- Characterization of `IsPolarRegularlyVarying`. -/
theorem isPolarRegularlyVarying_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ)
    (S : Measure (Metric.sphere (0 : E) 1)) :
    IsPolarRegularlyVarying μ α S ↔
      0 < α ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure S ∧
        IsRegularlyVarying (fun r : ℝ ↦ μ.real {x : E | r < ‖x‖}) (-α) ∧
        ∀ (u₀ : Metric.sphere (0 : E) 1) (f : ℝ × Metric.sphere (0 : E) 1 → ℝ),
          Continuous f → (∃ C : ℝ, ∀ p, |f p| ≤ C) →
          (∃ δ > 0, ∀ r ≤ δ, ∀ u, f (r, u) = 0) →
          Tendsto
            (fun t : ℝ ↦
              (μ.real {x : E | t < ‖x‖})⁻¹ * ∫ x, f (t⁻¹ * ‖x‖, (polarCoords u₀ x).2) ∂μ)
            atTop (𝓝 (∫ p, f p ∂(tailPowerMeasure α).prod S)) :=
  Iff.rfl

/-- If $H$ is regularly varying of index $-\alpha$ at $+\infty$, then
$\lambda(\eta) = \eta^{-1} H(\eta^{-1})$ is regularly varying of index $\alpha - 1$ at $0^+$. -/
theorem isRegularlyVaryingAtZero_inv_mul_tail {H : ℝ → ℝ} {α : ℝ}
    (hH : IsRegularlyVarying H (-α)) :
    IsRegularlyVaryingAtZero (fun η : ℝ ↦ η⁻¹ * H η⁻¹) (α - 1) := by
  rw [isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv]
  have hmul : IsRegularlyVarying (fun x : ℝ ↦ x ^ (1 : ℝ) * H x) (1 + -α) :=
    (isRegularlyVarying_rpow 1).mul hH
  rw [show (1 : ℝ) + -α = -(α - 1) by ring] at hmul
  exact hmul.congr (Eventually.of_forall fun x ↦ by simp [Real.rpow_one])

/-- If $\lambda$ is regularly varying of index $\alpha - 1$ at $0^+$, then for every
$k \in \mathbb{N}$ the function $\eta \mapsto \eta (\lambda(\eta))^k$ is regularly varying of
index $k(\alpha - 1) + 1$ at $0^+$. -/
theorem isRegularlyVaryingAtZero_mul_rpow_lambda {lam : ℝ → ℝ} {α : ℝ}
    (hlam : IsRegularlyVaryingAtZero lam (α - 1)) (k : ℕ) :
    IsRegularlyVaryingAtZero (fun η : ℝ ↦ η * (lam η) ^ k) ((k : ℝ) * (α - 1) + 1) := by
  rw [isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv]
  have hlam_inf : IsRegularlyVarying (fun x : ℝ ↦ lam x⁻¹) (-(α - 1)) :=
    isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hlam
  have hpow : IsRegularlyVarying (fun x : ℝ ↦ (lam x⁻¹) ^ k) ((k : ℝ) * (-(α - 1))) :=
    (hlam_inf.rpow_const (k : ℝ)).congr
      (hlam_inf.eventually_pos.mono fun x _ ↦ Real.rpow_natCast (lam x⁻¹) k)
  have hmul := (isRegularlyVarying_rpow (-1)).mul hpow
  rw [show (-1 : ℝ) + (k : ℝ) * -(α - 1) = -((k : ℝ) * (α - 1) + 1) by ring] at hmul
  exact hmul.congr ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by
    dsimp only; rw [Real.rpow_neg_one])

/-- Potter-style polynomial bracket near $0^+$: for any Borel measurable function $f$ regularly
varying of index $\rho$ at $0^+$ and any $\varepsilon > 0$,
$\eta^{\rho + \varepsilon} \le f(\eta) \le \eta^{\rho - \varepsilon}$ eventually as
$\eta \to 0^+$. -/
theorem rpow_eventually_le_of_isRegularlyVaryingAtZero {f : ℝ → ℝ} {ρ ε : ℝ}
    (hf : IsRegularlyVaryingAtZero f ρ) (hmeas : Measurable f) (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ^ (ρ + ε) ≤ f η ∧ f η ≤ η ^ (ρ - ε) := by
  have hg : IsRegularlyVarying (fun x : ℝ ↦ f x⁻¹) (-ρ) :=
    isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hf
  let L : ℝ → ℝ := fun x ↦ x ^ (-(-ρ)) * f x⁻¹
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hg
  have hL_meas : Measurable L :=
    (measurable_id.pow_const (-(-ρ))).mul (hmeas.comp measurable_inv)
  have htop := (hL.tendsto_rpow_mul_atTop hL_meas hε).eventually_ge_atTop (1 : ℝ)
  have hzero := (hL.tendsto_rpow_neg_mul_nhds_zero hL_meas hε).eventually_le_const zero_lt_one
  have hinf : ∀ᶠ x in atTop, x ^ (-(ρ + ε)) ≤ f x⁻¹ ∧ f x⁻¹ ≤ x ^ (-(ρ - ε)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), htop, hzero] with x hx0 h1 h2
    have hL1 : 1 ≤ x ^ (ρ + ε) * f x⁻¹ := by
      rwa [← (by dsimp only [L]; rw [neg_neg, ← mul_assoc, ← Real.rpow_add hx0, add_comm ε ρ] :
        x ^ ε * L x = x ^ (ρ + ε) * f x⁻¹)]
    have hL2 : x ^ (ρ - ε) * f x⁻¹ ≤ 1 := by
      rwa [← (by dsimp only [L]; rw [neg_neg, ← mul_assoc, ← Real.rpow_add hx0, sub_eq_add_neg,
        add_comm (-ε) ρ] : x ^ (-ε) * L x = x ^ (ρ - ε) * f x⁻¹)]
    refine ⟨?_, ?_⟩
    · calc
        x ^ (-(ρ + ε)) ≤ x ^ (-(ρ + ε)) * (x ^ (ρ + ε) * f x⁻¹) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hx0.le _) hL1
        _ = f x⁻¹ := by
          rw [← mul_assoc, ← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero, one_mul]
    · calc
        f x⁻¹ = (x ^ (ρ - ε) * f x⁻¹) * x ^ (-(ρ - ε)) := by
          rw [mul_right_comm, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ x ^ (-(ρ - ε)) := mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) hL2
  refine (tendsto_inv_nhdsGT_zero.eventually hinf).mp ?_
  filter_upwards [eventually_mem_nhdsWithin] with η (hη : 0 < η) h
  simpa [Real.inv_rpow hη.le, ← Real.rpow_neg hη.le] using h

/-- Any Borel probability measure $S$ on the unit sphere of a Borel normed space $E$ combined
with a radial `paretoMeasure 1 α` variable yields a polar regularly varying probability measure
with index $\alpha > 0$ and angular measure $S$. -/
theorem isPolarRegularlyVarying_paretoProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : ℝ} (hα : 0 < α)
    (S : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure S] :
    IsPolarRegularlyVarying
      (((paretoMeasure 1 α).prod S).map
        (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ p.1 • (p.2 : E))) α S := by
  have hP : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  let μ : Measure E :=
    ((paretoMeasure 1 α).prod S).map (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ p.1 • (p.2 : E))
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_smul_sphere.aemeasurable).mpr inferInstance
  have hIio1 : paretoMeasure 1 α (Set.Iio 1) = 0 := by
    refine measure_mono_null Set.Iio_subset_Iic_self ?_
    rw [← ProbabilityTheory.ofReal_cdf,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα 1]
    simp
  have htail : ∀ r : ℝ, 1 ≤ r → μ.real {x : E | r < ‖x‖} = r ^ (-α) := fun r hr ↦ by
    have hmset : MeasurableSet {x : E | r < ‖x‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    rw [measureReal_def, Measure.map_apply measurable_smul_sphere hmset,
      preimage_norm_gt_smul_sphere]
    have hnull : ((paretoMeasure 1 α).prod S) (Set.Iio (-r) ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, measure_mono_null (Set.Iio_subset_Iio (by linarith)) hIio1, zero_mul]
    rw [measure_union_eq_right_of_null hnull, Measure.prod_prod, measure_univ, mul_one,
      ← tailPowerMeasure_restrict_Ici_one hα, Measure.restrict_apply measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ici hr),
      tailPowerMeasure_Ioi hα (zero_lt_one.trans_le hr),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (zero_lt_one.trans_le hr).le _)]
  refine ⟨hα, hμ, inferInstance, ?_, fun u₀ f hfCont hfbdd hfsupp ↦ ?_⟩
  · exact (isRegularlyVarying_rpow (-α)).congr
      ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ (htail r hr).symm)
  · obtain ⟨C, hC⟩ := hfbdd
    obtain ⟨δ, hδ, hsupp⟩ := hfsupp
    have hf_meas : Measurable f := hfCont.measurable
    have hf_prod_int : Integrable f ((tailPowerMeasure α).prod S) := by
      have hm_supp :
          MeasurableSet (Set.Ioi δ ×ˢ (Set.univ : Set (Metric.sphere (0 : E) 1))) :=
        measurableSet_Ioi.prod MeasurableSet.univ
      have hfin : ((tailPowerMeasure α).prod S) (Set.Ioi δ ×ˢ Set.univ) < ⊤ := by
        rw [Measure.prod_prod, measure_univ, mul_one]; exact tailPowerMeasure_Ioi_lt_top hα hδ
      refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, ← lintegral_add_compl _ hm_supp]
      have hzero_compl :
          ∫⁻ p in (Set.Ioi δ ×ˢ (Set.univ : Set (Metric.sphere (0 : E) 1)))ᶜ,
              ‖f p‖ₑ ∂((tailPowerMeasure α).prod S) = 0 :=
        setLIntegral_eq_zero hm_supp.compl fun ⟨r, u⟩ hp ↦ by
          have hrle : r ≤ δ := by by_contra hrgt; exact hp ⟨not_le.mp hrgt, trivial⟩
          simp [hsupp r hrle u]
      rw [hzero_compl, add_zero]
      have hle_C :
          ∫⁻ p in Set.Ioi δ ×ˢ (Set.univ : Set (Metric.sphere (0 : E) 1)),
              ‖f p‖ₑ ∂((tailPowerMeasure α).prod S) ≤
            ENNReal.ofReal C * ((tailPowerMeasure α).prod S) (Set.Ioi δ ×ˢ Set.univ) :=
        (setLIntegral_mono_ae' (g := fun _ ↦ ENNReal.ofReal C) hm_supp
          (ae_of_all _ fun p _ ↦ by
            simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hC p))).trans
          (by rw [setLIntegral_const])
      exact lt_of_le_of_lt hle_C (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
    have hev :
        (fun t : ℝ ↦
            (μ.real {x : E | t < ‖x‖})⁻¹ * ∫ x, f (t⁻¹ * ‖x‖, (polarCoords u₀ x).2) ∂μ) =ᶠ[atTop]
          fun _ ↦ ∫ p, f p ∂(tailPowerMeasure α).prod S := by
      filter_upwards [eventually_ge_atTop (max 1 (1 / δ))] with t ht
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have htδ : 1 / δ ≤ t := (le_max_right _ _).trans ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      rw [htail t ht1, ← Real.rpow_neg ht0.le, neg_neg]
      have hmap_int :
          (∫ x, f (t⁻¹ * ‖x‖, (polarCoords u₀ x).2) ∂μ) =
            ∫ p, f (t⁻¹ * ‖p.1 • (p.2 : E)‖, (polarCoords u₀ (p.1 • (p.2 : E))).2)
              ∂((paretoMeasure 1 α).prod S) :=
        integral_map measurable_smul_sphere.aemeasurable
          (hf_meas.comp ((measurable_norm.const_mul t⁻¹).prodMk
            (measurable_snd.comp (measurable_polarCoords u₀)))).aestronglyMeasurable
      have hae_prod : ∀ᵐ p : ℝ × Metric.sphere (0 : E) 1 ∂(paretoMeasure 1 α).prod S,
          1 ≤ p.1 := by
        rw [ae_iff, show {p : ℝ × Metric.sphere (0 : E) 1 | ¬ 1 ≤ p.1} =
          Set.Iio (1 : ℝ) ×ˢ Set.univ by ext ⟨r, u⟩; simp, Measure.prod_prod, hIio1, zero_mul]
      have hae_integrand :
          (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
              f (t⁻¹ * ‖p.1 • (p.2 : E)‖, (polarCoords u₀ (p.1 • (p.2 : E))).2)) =ᵐ[
            (paretoMeasure 1 α).prod S]
            fun p : ℝ × Metric.sphere (0 : E) 1 ↦ f (t⁻¹ * p.1, p.2) := by
        filter_upwards [hae_prod] with ⟨r, u⟩ hr
        have hr0 : 0 < r := zero_lt_one.trans_le hr
        rw [norm_pos_smul_sphere hr0 u,
          show (polarCoords u₀ (r • (u : E))).2 = u from
            congr_arg Prod.snd (polarCoords_pos_smul_sphere u₀ hr0 u)]
      rw [hmap_int, integral_congr_ae hae_integrand]
      have h_ft_int :
          Integrable (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ f (t⁻¹ * p.1, p.2))
            ((paretoMeasure 1 α).prod S) :=
        Integrable.of_bound
          (hf_meas.comp ((measurable_fst.const_mul t⁻¹).prodMk measurable_snd)).aestronglyMeasurable
          C (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hC (t⁻¹ * p.1, p.2))
      rw [integral_prod _ h_ft_int]
      let g : ℝ → ℝ := fun r ↦ ∫ u : Metric.sphere (0 : E) 1, f (r, u) ∂S
      have hg_zero : ∀ r : ℝ, r ∉ Set.Ici (1 : ℝ) → g (t⁻¹ * r) = 0 := fun r hr ↦ by
        have htr : t⁻¹ * r ≤ δ := by
          have h1 : t⁻¹ * r ≤ t⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (not_le.mp hr).le (inv_nonneg.mpr ht0.le)
          have h2 : t⁻¹ ≤ δ := (inv_le_comm₀ ht0 hδ).mpr (by simpa [one_div] using htδ)
          linarith
        simp [g, hsupp (t⁻¹ * r) htr]
      have hg_int :
          (∫ r : ℝ, g (t⁻¹ * r) ∂paretoMeasure 1 α) =
            ∫ r : ℝ, g (t⁻¹ * r) ∂tailPowerMeasure α := by
        rw [← tailPowerMeasure_restrict_Ici_one hα]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero
      have hg_meas : Measurable g :=
        (StronglyMeasurable.integral_prod_right
          (f := Function.curry f) hf_meas.stronglyMeasurable).measurable
      have hg_map :
          (∫ r : ℝ, g (t⁻¹ * r) ∂tailPowerMeasure α) =
            ∫ y : ℝ, g y ∂((tailPowerMeasure α).map (fun r ↦ t⁻¹ * r)) :=
        (integral_map (measurable_const_mul t⁻¹).aemeasurable hg_meas.aestronglyMeasurable).symm
      rw [hg_int, hg_map, tailPowerMeasure_map_smul hα (inv_pos.mpr ht0), integral_smul_measure,
        smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (inv_nonneg.mpr ht0.le) _),
        Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, ← mul_assoc, ← Real.rpow_add ht0,
        add_neg_cancel, Real.rpow_zero, one_mul]
      exact (integral_prod _ hf_prod_int).symm
    exact tendsto_const_nhds.congr' hev.symm

/-- The Dirac point mass at $0$ is not polar regularly varying. -/
theorem not_isPolarRegularlyVarying_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (α : ℝ)
    (S : Measure (Metric.sphere (0 : E) 1)) :
    ¬ IsPolarRegularlyVarying (Measure.dirac (0 : E)) α S := by
  intro h
  obtain ⟨r, hr0, hrpos⟩ := ((eventually_gt_atTop (0 : ℝ)).and h.2.2.2.1.1).exists
  have hm : MeasurableSet {x : E | r < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hzero : (Measure.dirac (0 : E)).real {x : E | r < ‖x‖} = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ hm]
    simp [not_lt.mpr hr0.le]
  linarith

end ProbabilityTheory
