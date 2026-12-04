module

public import PaperLib.MeasureTheory.Geometric.MetricScale.BallPacking

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scaling Families, Hausdorff and Packing Scales, Local Scales, and Model Families

This module develops continuous *scaling families*
$\mathrm{Scl} = (\mathrm{scl}_\alpha)_{\alpha > 0}$ (`PaperLib.MeasureTheory.IsScaling`), the
global *Hausdorff scale* `PaperLib.Metric.hausdorffScale` ($\mathrm{Scl}_H$) and *packing scale*
`PaperLib.Metric.packingScale` ($\mathrm{Scl}_P$) of subsets in arbitrary pseudometric spaces, and
the *lower and upper local scales* `PaperLib.MeasureTheory.lowerLocalScale` and
`PaperLib.MeasureTheory.upperLocalScale` of measures.

For every scaling family $\mathrm{Scl}$, we establish:
- asymptotic little-$o$ dominance
  $\mathrm{scl}_\beta(c\,\varepsilon)/\mathrm{scl}_\alpha(\varepsilon) \to 0$ and fractional power
  dominance $\mathrm{scl}_\beta(\varepsilon^\kappa)/\mathrm{scl}_\alpha(\varepsilon) \to 0$ for
  $\beta > \alpha > 0$;
- equivalence of the supremum ($\infty$) and infimum ($0$) definitions of $\mathrm{Scl}_H$ and
  $\mathrm{Scl}_P$;
- the universal scale inequality $\mathrm{Scl}_H(S) \le \mathrm{Scl}_P(S)$ on every pseudometric
  space, monotonicity and countable union stability, vanishing on countable sets, and
  $\underline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x) \le
  \overline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x)$;
- exact scale evaluations from finite positive gauge measures and densities; and
- concrete scaling witnesses: power scalings $\mathrm{scl}_\alpha(\varepsilon) = \varepsilon^\alpha$
  (giving $\mathrm{Scl}_H([0, 1]) = \mathrm{Scl}_P([0, 1]) = 1$) and the general iterated
  exponential-logarithmic scaling family
  $\phi_{p, q, \alpha}(\varepsilon) =
  1 / \exp^{\circ p}(\alpha \cdot \log_+^{\circ q}(\varepsilon^{-1}))$ for all $p, q \ge 1$.

## Main definitions

- `PaperLib.MeasureTheory.IsScaling`: continuous one-parameter gauge scaling families.
- `PaperLib.Metric.hausdorffScale`, `PaperLib.Metric.packingScale`: global Hausdorff and packing
  scales of subsets.
- `PaperLib.MeasureTheory.lowerLocalScale`, `PaperLib.MeasureTheory.upperLocalScale`: lower and
  upper local scales of a measure.
- `PaperLib.MeasureTheory.logPlus`, `PaperLib.MeasureTheory.iterExpLogScaling`: truncated
  logarithm and iterated exponential-logarithmic scaling families.

## Main results

- `PaperLib.MeasureTheory.IsScaling.tendsto_div_zero`,
  `PaperLib.MeasureTheory.IsScaling.tendsto_mul_div_zero`,
  `PaperLib.MeasureTheory.IsScaling.tendsto_div_mul_zero`,
  `PaperLib.MeasureTheory.IsScaling.exists_rpow_tendsto_div_zero`
- `PaperLib.Metric.hausdorffScale_eq_iInf`, `PaperLib.Metric.packingScale_eq_iInf`,
  `PaperLib.Metric.hausdorffScale_le_packingScale`
- `PaperLib.Metric.hausdorffScale_iUnion`, `PaperLib.Metric.packingScale_iUnion`,
  `PaperLib.Metric.hausdorffScale_eq_zero_of_countable`,
  `PaperLib.Metric.packingScale_eq_zero_of_countable`
- `PaperLib.MeasureTheory.lowerLocalScale_le_upperLocalScale`
- `PaperLib.Metric.hausdorffScale_eq_of_pos_lt_top`,
  `PaperLib.Metric.packingScale_eq_of_pos_lt_top`,
  `PaperLib.Metric.packingScale_eq_of_half_pos_lt_top`,
  `PaperLib.MeasureTheory.lowerLocalScale_eq_of_pos_lt_top`,
  `PaperLib.MeasureTheory.upperLocalScale_eq_of_half_pos_lt_top`
- `PaperLib.MeasureTheory.isScaling_rpow`, `PaperLib.Metric.hausdorffScale_rpow_Icc_zero_one`,
  `PaperLib.Metric.packingScale_rpow_Icc_zero_one`,
  `PaperLib.MeasureTheory.isScaling_iterExpLogScaling`

## References

- M. Helfter, *Sets with arbitrary Hausdorff and packing scales in infinite dimensional Banach
  spaces*, Journal of Fractal Geometry (2025), `doi:10.4171/jfg/177`.
- C. A. Rogers, *Hausdorff Measures*, Cambridge University Press, 1998, ISBN 0-521-62491-6.
- C. Tricot, *Two definitions of fractional dimension*, Math. Proc. Cambridge Philos. Soc. 91
  (1982), 57–74, `doi:10.1017/s0305004100059119`.
- C. D. Cutler, *The density theorem and Hausdorff inequality for packing measure in general
  metric spaces*, Illinois J. Math. 39 (1995), 676–694, `doi:10.1215/ijm/1255986272`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Continuous Scaling Families -/

namespace PaperLib.MeasureTheory

section Scaling

/-- A one-parameter family `scl : ℝ → ℝ → ℝ` of gauges is a (continuous) *scaling* if each
`scl α` (`α > 0`) is a Hausdorff function and for every `0 < α < β` there exists `l > 1` with
`scl β ε = o(scl α (ε ^ l))` and `scl β ε = o((scl α ε) ^ l)` as `ε → 0⁺`. -/
def IsScaling (scl : ℝ → ℝ → ℝ) : Prop :=
  (∀ α : ℝ, 0 < α → IsHausdorffFunction (scl α)) ∧
    ∀ α β : ℝ, 0 < α → α < β → ∃ l : ℝ, 1 < l ∧
      Filter.Tendsto (fun ε : ℝ ↦ scl β ε / scl α (ε ^ l)) (𝓝[>] 0) (𝓝 0) ∧
      Filter.Tendsto (fun ε : ℝ ↦ scl β ε / (scl α ε) ^ l) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsScaling`. -/
theorem isScaling_def (scl : ℝ → ℝ → ℝ) :
    IsScaling scl =
      ((∀ α : ℝ, 0 < α → IsHausdorffFunction (scl α)) ∧
        ∀ α β : ℝ, 0 < α → α < β → ∃ l : ℝ, 1 < l ∧
          Filter.Tendsto (fun ε : ℝ ↦ scl β ε / scl α (ε ^ l)) (𝓝[>] 0) (𝓝 0) ∧
          Filter.Tendsto (fun ε : ℝ ↦ scl β ε / (scl α ε) ^ l) (𝓝[>] 0) (𝓝 0)) := by rfl

/-- Characterization of `PaperLib.MeasureTheory.IsScaling`. -/
@[grind =]
theorem isScaling_iff {scl : ℝ → ℝ → ℝ} :
    IsScaling scl ↔
      (∀ α : ℝ, 0 < α → IsHausdorffFunction (scl α)) ∧
        ∀ α β : ℝ, 0 < α → α < β → ∃ l : ℝ, 1 < l ∧
          Filter.Tendsto (fun ε : ℝ ↦ scl β ε / scl α (ε ^ l)) (𝓝[>] 0) (𝓝 0) ∧
          Filter.Tendsto (fun ε : ℝ ↦ scl β ε / (scl α ε) ^ l) (𝓝[>] 0) (𝓝 0) := by rfl

/-- Each slice `scl α` (`α > 0`) of a scaling family is a Hausdorff function. -/
theorem IsScaling.isHausdorffFunction {scl : ℝ → ℝ → ℝ} (hscl : IsScaling scl) {α : ℝ}
    (hα : 0 < α) : IsHausdorffFunction (scl α) := by exact hscl.1 α hα

/-- Direct little-$o$ decay $\mathrm{scl}_\beta(\varepsilon)/\mathrm{scl}_\alpha(\varepsilon) \to 0$
as $\varepsilon \to 0^+$ for $0 < \alpha < \beta$. -/
theorem IsScaling.tendsto_div_zero {scl : ℝ → ℝ → ℝ} (hscl : IsScaling scl) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) :
    Filter.Tendsto (fun ε : ℝ ↦ scl β ε / scl α ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨l, hl1, _, hpow⟩ := hscl.2 α β hα hαβ
  have hl0 : 0 < l - 1 := sub_pos.mpr hl1
  have hrpow : Filter.Tendsto (fun ε : ℝ ↦ (scl α ε) ^ (l - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((Real.continuous_rpow_const hl0.le).tendsto 0).comp
      (hscl.isHausdorffFunction hα).tendsto_zero
    simpa [Function.comp_def, Real.zero_rpow hl0.ne'] using h0
  have hprod : Filter.Tendsto
      (fun ε : ℝ ↦ (scl β ε / (scl α ε) ^ l) * (scl α ε) ^ (l - 1)) (𝓝[>] 0) (𝓝 (0 * 0)) :=
    hpow.mul hrpow
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hsα : 0 < scl α ε := (hscl.isHausdorffFunction hα).pos hε
  have hmul : (scl α ε) ^ l = scl α ε * (scl α ε) ^ (l - 1) := by
    have h1 : l = 1 + (l - 1) := by ring
    conv_lhs => rw [h1, Real.rpow_add hsα, Real.rpow_one]
  rw [hmul, div_mul_eq_mul_div]
  field_simp [hsα.ne', (Real.rpow_pos_of_pos hsα (l - 1)).ne']

/-- Scaled-input little-$o$ decay
$\mathrm{scl}_\beta(c\,\varepsilon)/\mathrm{scl}_\alpha(\varepsilon) \to 0$ as $\varepsilon \to 0^+$
for any $c > 0$ and $0 < \alpha < \beta$. -/
theorem IsScaling.tendsto_mul_div_zero {scl : ℝ → ℝ → ℝ} (hscl : IsScaling scl) {α β c : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hc : 0 < c) :
    Filter.Tendsto (fun ε : ℝ ↦ scl β (c * ε) / scl α ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨l, hl1, hcomp, _⟩ := hscl.2 α β hα hαβ
  have hmul_tend : Filter.Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Filter.Tendsto (fun ε : ℝ ↦ c * ε) (𝓝 0) (𝓝 (c * 0)) :=
        continuous_const.mul continuous_id |>.tendsto 0
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using mul_pos hc hε
  have hdom : Filter.Tendsto (fun ε : ℝ ↦ scl β (c * ε) / scl α ((c * ε) ^ l)) (𝓝[>] 0) (𝓝 0) :=
    hcomp.comp hmul_tend
  have hl_sub : 0 < l - 1 := sub_pos.mpr hl1
  have hsmall_pow : ∀ᶠ ε : ℝ in 𝓝[>] 0, (c * ε) ^ l ≤ ε := by
    have ht0 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (l - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (l - 1))) :=
      (Real.continuous_rpow_const hl_sub.le).tendsto 0
    rw [Real.zero_rpow hl_sub.ne'] at ht0
    have ht : Filter.Tendsto (fun ε : ℝ ↦ c ^ l * ε ^ (l - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul ht0).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with ε hlt hε
    have hpow_eq : (c * ε) ^ l = (c ^ l * ε ^ (l - 1)) * ε := by
      rw [Real.mul_rpow hc.le hε.le, show l = (l - 1) + 1 by ring, Real.rpow_add hε,
        Real.rpow_one]
      ring_nf
    rw [hpow_eq]
    exact mul_le_of_le_one_left hε.le hlt.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact div_nonneg ((hscl.isHausdorffFunction (hα.trans hαβ)).nonneg (mul_pos hc hε).le)
      ((hscl.isHausdorffFunction hα).nonneg hε.le)
  · filter_upwards [hsmall_pow, self_mem_nhdsWithin] with ε hpow hε
    have hpow_pos : 0 < (c * ε) ^ l := Real.rpow_pos_of_pos (mul_pos hc hε) l
    have hmono : scl α ((c * ε) ^ l) ≤ scl α ε :=
      (hscl.isHausdorffFunction hα).monotoneOn hpow_pos.le hε.le hpow
    exact div_le_div_of_nonneg_left
      ((hscl.isHausdorffFunction (hα.trans hαβ)).nonneg (mul_pos hc hε).le)
      ((hscl.isHausdorffFunction hα).pos hpow_pos) hmono

/-- Scaled-denominator little-$o$ decay
$\mathrm{scl}_\beta(\varepsilon)/\mathrm{scl}_\alpha(c\,\varepsilon) \to 0$ as
$\varepsilon \to 0^+$ for any $c > 0$ and $0 < \alpha < \beta$. -/
theorem IsScaling.tendsto_div_mul_zero {scl : ℝ → ℝ → ℝ} (hscl : IsScaling scl) {α β c : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hc : 0 < c) :
    Filter.Tendsto (fun ε : ℝ ↦ scl β ε / scl α (c * ε)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨l, hl1, hcomp, _⟩ := hscl.2 α β hα hαβ
  have hl_sub : 0 < l - 1 := sub_pos.mpr hl1
  have hsmall_pow : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ l ≤ c * ε := by
    have ht0 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (l - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (l - 1))) :=
      (Real.continuous_rpow_const hl_sub.le).tendsto 0
    rw [Real.zero_rpow hl_sub.ne'] at ht0
    have ht : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (l - 1)) (𝓝[>] 0) (𝓝 0) :=
      ht0.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with ε hlt hε
    have hpow_eq : ε ^ l = ε ^ (l - 1) * ε := by
      conv_lhs => rw [show l = (l - 1) + 1 by ring, Real.rpow_add hε, Real.rpow_one]
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_right hlt.le hε.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact div_nonneg ((hscl.isHausdorffFunction (hα.trans hαβ)).nonneg hε.le)
      ((hscl.isHausdorffFunction hα).nonneg (mul_pos hc hε).le)
  · filter_upwards [hsmall_pow, self_mem_nhdsWithin] with ε hpow hε
    have hpow_pos : 0 < ε ^ l := Real.rpow_pos_of_pos hε l
    have hmono : scl α (ε ^ l) ≤ scl α (c * ε) :=
      (hscl.isHausdorffFunction hα).monotoneOn hpow_pos.le (mul_pos hc hε).le hpow
    exact div_le_div_of_nonneg_left
      ((hscl.isHausdorffFunction (hα.trans hαβ)).nonneg hε.le)
      ((hscl.isHausdorffFunction hα).pos hpow_pos) hmono

/-- Hölder-exponent comparison for scaling families: for $0 < \alpha < \beta$, there exists
$\kappa \in (0, 1)$ with
$\mathrm{scl}_\beta(\varepsilon^\kappa)/\mathrm{scl}_\alpha(\varepsilon) \to 0$ as
$\varepsilon \to 0^+$. -/
theorem IsScaling.exists_rpow_tendsto_div_zero {scl : ℝ → ℝ → ℝ} (hscl : IsScaling scl)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      Filter.Tendsto (fun ε : ℝ ↦ scl β (ε ^ κ) / scl α ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨l, hl1, hcomp, _⟩ := hscl.2 α β hα hαβ
  let κ : ℝ := 1 / l
  have hκ_pos : 0 < κ := one_div_pos.mpr (zero_lt_one.trans hl1)
  have hκ_lt : κ < 1 := (div_lt_one (zero_lt_one.trans hl1)).mpr hl1
  have hrpow_tend : Filter.Tendsto (fun ε : ℝ ↦ ε ^ κ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ κ) (𝓝 0) (𝓝 ((0 : ℝ) ^ κ)) :=
        (Real.continuous_rpow_const hκ_pos.le).tendsto 0
      rw [Real.zero_rpow hκ_pos.ne'] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact Real.rpow_pos_of_pos hε κ
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ scl β (ε ^ κ) / scl α ((ε ^ κ) ^ l)) (𝓝[>] 0) (𝓝 0) :=
    hcomp.comp hrpow_tend
  refine ⟨κ, hκ_pos, hκ_lt, hlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hpow : (ε ^ κ) ^ l = ε := by
    rw [← Real.rpow_mul hε.le, one_div_mul_cancel (zero_lt_one.trans hl1).ne', Real.rpow_one]
  rw [hpow]

/-- Outer-measure little-$o$ nullity for `PaperLib.MeasureTheory.ballHausdorffOuterMeasure`: if
$\phi(r)/\psi(r) \to 0$ as $r \to 0^+$ (with $\psi(r) > 0$ near $0^+$) and
$\mathcal{H}^\psi(S) < \infty$, then $\mathcal{H}^\phi(S) = 0$. -/
theorem ballHausdorffOuterMeasure_eq_zero_of_tendsto_div_zero {X : Type*} [PseudoMetricSpace X]
    {ϕ ψ : ℝ → ℝ} (hψ : ∀ᶠ r in 𝓝[>] 0, 0 < ψ r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ ϕ r / ψ r) (𝓝[>] 0) (𝓝 0))
    {S : Set X} (hS : ballHausdorffOuterMeasure ψ S < ⊤) :
    ballHausdorffOuterMeasure ϕ S = 0 := by
  by_contra hne
  obtain ⟨c, hc_pos, hc_lt⟩ := ENNReal.exists_nnreal_pos_mul_lt hS.ne hne
  have hle : ∀ᶠ r in 𝓝[>] 0, ϕ r ≤ (c : ℝ) * ψ r := by
    filter_upwards [htend.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hc_pos)), hψ] with r hr hψr
    exact ((div_lt_iff₀ hψr).mp hr).le
  obtain ⟨δ, hδ, hδ_le⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hle
  have hc0 : ENNReal.ofReal (c : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr hc_pos)).ne'
  have hpre : ∀ ε : ℝ, 0 < ε → ε < δ →
      ballHausdorffPreMeasure ε ϕ S ≤ ENNReal.ofReal (c : ℝ) * ballHausdorffPreMeasure ε ψ S :=
    fun ε _ hεδ ↦ by
      rw [ballHausdorffPreMeasure_def, ballHausdorffPreMeasure_def,
        ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
      refine le_iInf fun cover ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
      refine le_iInf fun hcover ↦ ?_
      refine (iInf₂_le (f := fun cov (_ : PaperLib.Metric.IsOpenBallCover ε S cov) ↦
        ∑' n, Option.elim (cov n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2)) cover hcover).trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n ↦ ?_
      cases hcn : cover n with
      | none => simp
      | some p =>
        have hcover' := (PaperLib.Metric.isOpenBallCover_iff.mp hcover).1 n p.1 p.2 hcn
        have hp_pos : 0 < p.2 := hcover'.1
        have hp_lt : p.2 < δ := hcover'.2.trans_lt hεδ
        simp only [Option.elim_some, ← ENNReal.ofReal_mul (NNReal.coe_pos.mpr hc_pos).le]
        exact ENNReal.ofReal_le_ofReal (hδ_le ⟨hp_pos, hp_lt⟩)
  have htend2 : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (c : ℝ) * ballHausdorffPreMeasure ε ψ S)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (c : ℝ) * ballHausdorffOuterMeasure ψ S)) :=
    ENNReal.Tendsto.const_mul (tendsto_ballHausdorffPreMeasure ψ S) (Or.inr ENNReal.ofReal_ne_top)
  have hbound := le_of_tendsto_of_tendsto (tendsto_ballHausdorffPreMeasure ϕ S) htend2
    (Eventually.mono (Ioo_mem_nhdsGT hδ) fun ε hε ↦ hpre ε hε.1 hε.2)
  rw [ENNReal.ofReal_coe_nnreal] at hbound
  exact hc_lt.not_ge hbound

/-- Every singleton has $\mathcal{H}^\phi$-outer measure zero whenever $\phi(r) \to 0$ as
$r \to 0^+$. -/
theorem ballHausdorffOuterMeasure_singleton {X : Type*} [PseudoMetricSpace X] {ϕ : ℝ → ℝ}
    (hϕ : Filter.Tendsto ϕ (𝓝[>] 0) (𝓝 0)) (x : X) :
    ballHausdorffOuterMeasure ϕ ({x} : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [ballHausdorffOuterMeasure_def]
  refine iSup₂_le fun ε hε ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  obtain ⟨r, hr_mem, hr_lt⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT hε)
    (hϕ.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hδ)))).exists
  let cov : ℕ → Option (X × ℝ) := fun n ↦ if n = 0 then some (x, r) else none
  have hcov : PaperLib.Metric.IsOpenBallCover ε ({x} : Set X) cov := by
    rw [PaperLib.Metric.isOpenBallCover_iff]
    refine ⟨fun n y ρ hn ↦ ?_, fun y hy ↦ ?_⟩
    · dsimp [cov] at hn
      split_ifs at hn
      simp only [Option.some.injEq] at hn
      rcases Prod.ext_iff.mp hn with ⟨rfl, rfl⟩
      exact hr_mem
    · simp only [Set.mem_singleton_iff] at hy
      subst hy
      exact mem_iUnion.mpr ⟨0, by simp [cov, Metric.mem_ball_self hr_mem.1]⟩
  rw [ballHausdorffPreMeasure_def (X := X)]
  refine (iInf₂_le (f := fun c (_ : PaperLib.Metric.IsOpenBallCover ε ({x} : Set X) c) ↦
    ∑' n, Option.elim (c n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2)) cov hcov).trans ?_
  rw [tsum_eq_single 0 (fun n hn ↦ by simp [cov, hn])]
  simpa [cov] using (ENNReal.ofReal_le_ofReal hr_lt.le).trans_eq ENNReal.ofReal_coe_nnreal

/-- Every singleton has $\mathcal{P}_0^\phi$-pre-measure zero whenever $\phi(r) \to 0$ as
$r \to 0^+$. -/
theorem ballPackingPreMeasure_singleton {X : Type*} [PseudoMetricSpace X] {ϕ : ℝ → ℝ}
    (hϕ : Filter.Tendsto ϕ (𝓝[>] 0) (𝓝 0)) (x : X) :
    ballPackingPreMeasure ϕ ({x} : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  obtain ⟨ε₀, hε₀, hε₀_lt⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (hϕ.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hδ)))
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  rw [ballPackingPreMeasure_def]
  refine (iInf₂_le ε hε).trans ?_
  rw [ballPackingPreMeasureAux_def]
  refine iSup₂_le fun p hp ↦ ?_
  rw [PaperLib.Metric.isOpenBallPacking_iff] at hp
  by_cases hnone : ∀ n, p n = none
  · simp [hnone]
  push Not at hnone
  obtain ⟨i₀, hi₀⟩ := hnone
  obtain ⟨q₀, hq₀⟩ := Option.ne_none_iff_exists'.mp hi₀
  have huniq : ∀ n, n ≠ i₀ → p n = none := fun n hn ↦ by
    by_contra hne
    obtain ⟨q₁, hq₁⟩ := Option.ne_none_iff_exists'.mp hne
    have hx₀ : q₀.1 = x := (hp.1 i₀ q₀.1 q₀.2 hq₀).1
    have hx₁ : q₁.1 = x := (hp.1 n q₁.1 q₁.2 hq₁).1
    have hdisj := hp.2 hn.symm
    simp only [hq₀, hq₁, Option.elim_some, hx₀, hx₁] at hdisj
    have hmem₀ := Metric.mem_ball_self (x := x) (hp.1 i₀ q₀.1 q₀.2 hq₀).2.1
    have hmem₁ := Metric.mem_ball_self (x := x) (hp.1 n q₁.1 q₁.2 hq₁).2.1
    exact disjoint_left.mp hdisj hmem₀ hmem₁
  rw [tsum_eq_single i₀ (fun n hn ↦ by simp [huniq n hn])]
  rw [hq₀]
  have hq₀_pos : 0 < q₀.2 := (hp.1 i₀ q₀.1 q₀.2 hq₀).2.1
  have hq₀_lt : q₀.2 < ε₀ := (hp.1 i₀ q₀.1 q₀.2 hq₀).2.2.trans_lt (half_lt_self hε₀)
  exact (ENNReal.ofReal_le_ofReal (hε₀_lt ⟨hq₀_pos, hq₀_lt⟩).le).trans_eq
    ENNReal.ofReal_coe_nnreal

/-- Every singleton has $\mathcal{P}^\phi$-outer measure zero whenever $\phi(r) \to 0$ as
$r \to 0^+$. -/
theorem ballPackingOuterMeasure_singleton {X : Type*} [PseudoMetricSpace X] {ϕ : ℝ → ℝ}
    (hϕ : Filter.Tendsto ϕ (𝓝[>] 0) (𝓝 0)) (x : X) :
    ballPackingOuterMeasure ϕ ({x} : Set X) = 0 :=
  le_antisymm ((ballPackingOuterMeasure_le_ballPackingPreMeasure ϕ {x}).trans_eq
    (ballPackingPreMeasure_singleton hϕ x)) zero_le

end Scaling

end PaperLib.MeasureTheory

/-! ### Global Hausdorff and Packing Scales -/

namespace PaperLib.Metric

section GlobalScales

variable {X : Type*} [PseudoMetricSpace X]

/-- The *Hausdorff scale* of $S \subseteq X$ with respect to a scaling family `scl`:
$\mathrm{Scl}_H(S) := \sup \{ \alpha > 0 : \mathcal{H}^{\mathrm{scl}_\alpha}(S) = \infty \}
\in [0, \infty]$. -/
noncomputable def hausdorffScale (scl : ℝ → ℝ → ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨆ (α : ℝ) (_ : 0 < α) (_ : MeasureTheory.ballHausdorffOuterMeasure (scl α) S = ⊤),
    ENNReal.ofReal α

/-- The *packing scale* of $S \subseteq X$ with respect to a scaling family `scl`:
$\mathrm{Scl}_P(S) := \sup \{ \alpha > 0 : \mathcal{P}^{\mathrm{scl}_\alpha}(S) = \infty \}
\in [0, \infty]$. -/
noncomputable def packingScale (scl : ℝ → ℝ → ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨆ (α : ℝ) (_ : 0 < α) (_ : MeasureTheory.ballPackingOuterMeasure (scl α) S = ⊤),
    ENNReal.ofReal α

/-- Definitional unfolding of `PaperLib.Metric.hausdorffScale`. -/
theorem hausdorffScale_def (scl : ℝ → ℝ → ℝ) (S : Set X) :
    hausdorffScale scl S =
      ⨆ (α : ℝ) (_ : 0 < α) (_ : MeasureTheory.ballHausdorffOuterMeasure (scl α) S = ⊤),
        ENNReal.ofReal α := by rfl

/-- Definitional unfolding of `PaperLib.Metric.packingScale`. -/
theorem packingScale_def (scl : ℝ → ℝ → ℝ) (S : Set X) :
    packingScale scl S =
      ⨆ (α : ℝ) (_ : 0 < α) (_ : MeasureTheory.ballPackingOuterMeasure (scl α) S = ⊤),
        ENNReal.ofReal α := by rfl

/-- Monotonicity of `PaperLib.Metric.hausdorffScale` with respect to set inclusion. -/
theorem hausdorffScale_mono (scl : ℝ → ℝ → ℝ) {S T : Set X} (hST : S ⊆ T) :
    hausdorffScale scl S ≤ hausdorffScale scl T := by
  rw [hausdorffScale_def, hausdorffScale_def]
  refine iSup₂_le fun α hα ↦ iSup_le fun htop ↦ ?_
  have hT_top : MeasureTheory.ballHausdorffOuterMeasure (scl α) T = ⊤ :=
    top_unique (htop ▸ (MeasureTheory.ballHausdorffOuterMeasure (scl α)).mono hST)
  exact le_iSup₂_of_le α hα (le_iSup_of_le hT_top le_rfl)

/-- Monotonicity of `PaperLib.Metric.packingScale` with respect to set inclusion. -/
theorem packingScale_mono (scl : ℝ → ℝ → ℝ) {S T : Set X} (hST : S ⊆ T) :
    packingScale scl S ≤ packingScale scl T := by
  rw [packingScale_def, packingScale_def]
  refine iSup₂_le fun α hα ↦ iSup_le fun htop ↦ ?_
  have hT_top : MeasureTheory.ballPackingOuterMeasure (scl α) T = ⊤ :=
    top_unique (htop ▸ (MeasureTheory.ballPackingOuterMeasure (scl α)).mono hST)
  exact le_iSup₂_of_le α hα (le_iSup_of_le hT_top le_rfl)

/-- If $\mathcal{H}^{\mathrm{scl}_\alpha}(S) < \infty$ ($\alpha > 0$) for a scaling `scl`, then
$\mathcal{H}^{\mathrm{scl}_\beta}(S) = 0$ for all $\beta > \alpha$. -/
theorem ballHausdorffOuterMeasure_eq_zero_of_lt {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {S : Set X}
    (hS : MeasureTheory.ballHausdorffOuterMeasure (scl α) S < ⊤) :
    MeasureTheory.ballHausdorffOuterMeasure (scl β) S = 0 := by
  have hpos : ∀ᶠ r in 𝓝[>] 0, 0 < scl α r :=
    eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hα).pos hr
  exact MeasureTheory.ballHausdorffOuterMeasure_eq_zero_of_tendsto_div_zero hpos
    (hscl.tendsto_div_zero hα hαβ) hS

/-- If $\mathcal{P}^{\mathrm{scl}_\alpha}(S) < \infty$ ($\alpha > 0$) for a scaling `scl`, then
$\mathcal{P}^{\mathrm{scl}_\beta}(S) = 0$ for all $\beta > \alpha$. -/
theorem ballPackingOuterMeasure_eq_zero_of_lt {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {S : Set X}
    (hS : MeasureTheory.ballPackingOuterMeasure (scl α) S < ⊤) :
    MeasureTheory.ballPackingOuterMeasure (scl β) S = 0 := by
  have hpos : ∀ᶠ r in 𝓝[>] 0, 0 < scl α r :=
    eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hα).pos hr
  exact MeasureTheory.ballPackingOuterMeasure_eq_zero_of_tendsto_div_zero hpos
    (hscl.tendsto_div_zero hα hαβ) hS

/-- If $\mathrm{Scl}_H(S) < \alpha$ ($\alpha > 0$), then
$\mathcal{H}^{\mathrm{scl}_\alpha}(S) = 0$. -/
theorem ballHausdorffOuterMeasure_of_hausdorffScale_lt {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) {S : Set X} {α : ℝ} (hα : 0 < α)
    (hlt : hausdorffScale scl S < ENNReal.ofReal α) :
    MeasureTheory.ballHausdorffOuterMeasure (scl α) S = 0 := by
  obtain ⟨t, ht1, ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have ht_real : (t : ℝ) < α := (ENNReal.ofReal_lt_ofReal_iff hα).mp (by simpa using ht2)
  let γ : ℝ := ((t : ℝ) + α) / 2
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < α := by dsimp [γ]; linarith
  have ht_lt_γ : (t : ℝ≥0∞) < ENNReal.ofReal γ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hγ_pos).mpr (by dsimp [γ]; linarith)
  have hscale_lt_γ : hausdorffScale scl S < ENNReal.ofReal γ := ht1.trans ht_lt_γ
  have hne_top : MeasureTheory.ballHausdorffOuterMeasure (scl γ) S ≠ ⊤ := fun htop ↦ by
    have hge : ENNReal.ofReal γ ≤ hausdorffScale scl S := by
      rw [hausdorffScale_def]
      exact le_iSup₂_of_le γ hγ_pos (le_iSup_of_le htop le_rfl)
    exact hscale_lt_γ.not_ge hge
  exact ballHausdorffOuterMeasure_eq_zero_of_lt hscl hγ_pos hγ_lt hne_top.lt_top

/-- If $\mathrm{Scl}_P(S) < \alpha$ ($\alpha > 0$), then
$\mathcal{P}^{\mathrm{scl}_\alpha}(S) = 0$. -/
theorem ballPackingOuterMeasure_of_packingScale_lt {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) {S : Set X} {α : ℝ} (hα : 0 < α)
    (hlt : packingScale scl S < ENNReal.ofReal α) :
    MeasureTheory.ballPackingOuterMeasure (scl α) S = 0 := by
  obtain ⟨t, ht1, ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have ht_real : (t : ℝ) < α := (ENNReal.ofReal_lt_ofReal_iff hα).mp (by simpa using ht2)
  let γ : ℝ := ((t : ℝ) + α) / 2
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < α := by dsimp [γ]; linarith
  have ht_lt_γ : (t : ℝ≥0∞) < ENNReal.ofReal γ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hγ_pos).mpr (by dsimp [γ]; linarith)
  have hscale_lt_γ : packingScale scl S < ENNReal.ofReal γ := ht1.trans ht_lt_γ
  have hne_top : MeasureTheory.ballPackingOuterMeasure (scl γ) S ≠ ⊤ := fun htop ↦ by
    have hge : ENNReal.ofReal γ ≤ packingScale scl S := by
      rw [packingScale_def]
      exact le_iSup₂_of_le γ hγ_pos (le_iSup_of_le htop le_rfl)
    exact hscale_lt_γ.not_ge hge
  exact ballPackingOuterMeasure_eq_zero_of_lt hscl hγ_pos hγ_lt hne_top.lt_top

/-- Dual infimum characterization of `PaperLib.Metric.hausdorffScale`:
$\mathrm{Scl}_H(S) = \inf \{ \alpha > 0 : \mathcal{H}^{\mathrm{scl}_\alpha}(S) = 0 \}$. -/
theorem hausdorffScale_eq_iInf {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl) (S : Set X) :
    hausdorffScale scl S =
      ⨅ (α : ℝ) (_ : 0 < α) (_ : MeasureTheory.ballHausdorffOuterMeasure (scl α) S = 0),
        ENNReal.ofReal α := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun α hα ↦ le_iInf fun hzero ↦ ?_
    rw [hausdorffScale_def]
    refine iSup₂_le fun γ hγ ↦ iSup_le fun htop ↦ ?_
    by_contra hlt
    rw [not_le] at hlt
    have hγα : α < γ := (ENNReal.ofReal_lt_ofReal_iff hγ).mp hlt
    have hγ0 : MeasureTheory.ballHausdorffOuterMeasure (scl γ) S = 0 :=
      ballHausdorffOuterMeasure_eq_zero_of_lt hscl hα hγα (by simp [hzero])
    rw [hγ0] at htop
    exact ENNReal.zero_ne_top htop
  · by_contra hnot
    rw [not_le] at hnot
    obtain ⟨t, hscale_lt, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hnot
    have ht_pos : 0 < (t : ℝ) := by
      by_contra h0
      have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp h0) t.coe_nonneg
      have hts : (t : ℝ≥0∞) = 0 := by exact_mod_cast ht0
      rw [hts] at hscale_lt
      exact not_lt_of_ge zero_le hscale_lt
    have hlt_real : hausdorffScale scl S < ENNReal.ofReal (t : ℝ) := by
      simpa using hscale_lt
    have hzero : MeasureTheory.ballHausdorffOuterMeasure (scl (t : ℝ)) S = 0 :=
      ballHausdorffOuterMeasure_of_hausdorffScale_lt hscl ht_pos hlt_real
    have hinf_le : (⨅ (α : ℝ) (_ : 0 < α)
        (_ : MeasureTheory.ballHausdorffOuterMeasure (scl α) S = 0), ENNReal.ofReal α) ≤
        ENNReal.ofReal (t : ℝ) := iInf₂_le_of_le (t : ℝ) ht_pos (iInf_le_of_le hzero le_rfl)
    rw [ENNReal.ofReal_coe_nnreal] at hinf_le
    exact ht_lt.not_ge hinf_le

/-- Dual infimum characterization of `PaperLib.Metric.packingScale`:
$\mathrm{Scl}_P(S) = \inf \{ \alpha > 0 : \mathcal{P}^{\mathrm{scl}_\alpha}(S) = 0 \}$. -/
theorem packingScale_eq_iInf {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl) (S : Set X) :
    packingScale scl S =
      ⨅ (α : ℝ) (_ : 0 < α) (_ : MeasureTheory.ballPackingOuterMeasure (scl α) S = 0),
        ENNReal.ofReal α := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun α hα ↦ le_iInf fun hzero ↦ ?_
    rw [packingScale_def]
    refine iSup₂_le fun γ hγ ↦ iSup_le fun htop ↦ ?_
    by_contra hlt
    rw [not_le] at hlt
    have hγα : α < γ := (ENNReal.ofReal_lt_ofReal_iff hγ).mp hlt
    have hγ0 : MeasureTheory.ballPackingOuterMeasure (scl γ) S = 0 :=
      ballPackingOuterMeasure_eq_zero_of_lt hscl hα hγα (by simp [hzero])
    rw [hγ0] at htop
    exact ENNReal.zero_ne_top htop
  · by_contra hnot
    rw [not_le] at hnot
    obtain ⟨t, hscale_lt, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hnot
    have ht_pos : 0 < (t : ℝ) := by
      by_contra h0
      have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp h0) t.coe_nonneg
      have hts : (t : ℝ≥0∞) = 0 := by exact_mod_cast ht0
      rw [hts] at hscale_lt
      exact not_lt_of_ge zero_le hscale_lt
    have hlt_real : packingScale scl S < ENNReal.ofReal (t : ℝ) := by
      simpa using hscale_lt
    have hzero : MeasureTheory.ballPackingOuterMeasure (scl (t : ℝ)) S = 0 :=
      ballPackingOuterMeasure_of_packingScale_lt hscl ht_pos hlt_real
    have hinf_le : (⨅ (α : ℝ) (_ : 0 < α)
        (_ : MeasureTheory.ballPackingOuterMeasure (scl α) S = 0), ENNReal.ofReal α) ≤
        ENNReal.ofReal (t : ℝ) := iInf₂_le_of_le (t : ℝ) ht_pos (iInf_le_of_le hzero le_rfl)
    rw [ENNReal.ofReal_coe_nnreal] at hinf_le
    exact ht_lt.not_ge hinf_le

/-- Universal scale inequality: $\mathrm{Scl}_H(S) \le \mathrm{Scl}_P(S)$ for any scaling family
`scl` and any subset $S \subseteq X$ of a pseudometric space. -/
theorem hausdorffScale_le_packingScale {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    (S : Set X) : hausdorffScale scl S ≤ packingScale scl S := by
  rw [hausdorffScale_eq_iInf hscl, packingScale_eq_iInf hscl]
  refine le_iInf₂ fun α hα ↦ le_iInf fun hP0 ↦ ?_
  have hP_lt : MeasureTheory.ballPackingOuterMeasure (scl α) S < ⊤ := by simp [hP0]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let β : ℝ := α + (δ : ℝ)
  have hβ : α < β := lt_add_of_pos_right α (NNReal.coe_pos.mpr hδ)
  have hβ_pos : 0 < β := hα.trans hβ
  have hP2 : MeasureTheory.ballPackingOuterMeasure (fun r ↦ scl β (2 * r)) S = 0 := by
    have hpos : ∀ᶠ r in 𝓝[>] 0, 0 < scl α r :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hα).pos hr
    exact MeasureTheory.ballPackingOuterMeasure_eq_zero_of_tendsto_div_zero hpos
      (hscl.tendsto_mul_div_zero hα hβ zero_lt_two) hP_lt
  have hH0 : MeasureTheory.ballHausdorffOuterMeasure (scl β) S = 0 := by
    refine le_antisymm ?_ zero_le
    exact (MeasureTheory.ballHausdorffOuterMeasure_le_ballPackingOuterMeasure_two_mul
      (fun r hr ↦ (hscl.isHausdorffFunction hβ_pos).pos hr) S).trans_eq hP2
  have hinf_le : (⨅ (γ : ℝ) (_ : 0 < γ)
      (_ : MeasureTheory.ballHausdorffOuterMeasure (scl γ) S = 0), ENNReal.ofReal γ) ≤
      ENNReal.ofReal β := iInf₂_le_of_le β hβ_pos (iInf_le_of_le hH0 le_rfl)
  refine hinf_le.trans ?_
  rw [ENNReal.ofReal_add hα.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Upper bound on `PaperLib.Metric.hausdorffScale` from finite
$\mathcal{H}^{\mathrm{scl}_\alpha}$-measure. -/
theorem hausdorffScale_le_of_ne_top {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    {α : ℝ} (hα : 0 < α) {S : Set X}
    (hS : MeasureTheory.ballHausdorffOuterMeasure (scl α) S ≠ ⊤) :
    hausdorffScale scl S ≤ ENNReal.ofReal α := by
  rw [hausdorffScale_eq_iInf hscl]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hβ : α < α + (δ : ℝ) := lt_add_of_pos_right α (NNReal.coe_pos.mpr hδ)
  have hzero := ballHausdorffOuterMeasure_eq_zero_of_lt hscl hα hβ hS.lt_top
  refine (iInf₂_le_of_le (α + (δ : ℝ)) (hα.trans hβ) (iInf_le_of_le hzero le_rfl)).trans ?_
  rw [ENNReal.ofReal_add hα.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Lower bound on `PaperLib.Metric.hausdorffScale` from positive
$\mathcal{H}^{\mathrm{scl}_\alpha}$-measure. -/
theorem le_hausdorffScale_of_ne_zero {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    {α : ℝ} (hα : 0 < α) {S : Set X}
    (hS : MeasureTheory.ballHausdorffOuterMeasure (scl α) S ≠ 0) :
    ENNReal.ofReal α ≤ hausdorffScale scl S := by
  by_contra hlt
  rw [not_le] at hlt
  exact hS (ballHausdorffOuterMeasure_of_hausdorffScale_lt hscl hα hlt)

/-- Exact evaluation of `PaperLib.Metric.hausdorffScale` when
$\mathcal{H}^{\mathrm{scl}_\alpha}(S) \in (0, \infty)$. -/
theorem hausdorffScale_eq_of_pos_lt_top {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    {α : ℝ} (hα : 0 < α) {S : Set X}
    (hpos : 0 < MeasureTheory.ballHausdorffOuterMeasure (scl α) S)
    (htop : MeasureTheory.ballHausdorffOuterMeasure (scl α) S < ⊤) :
    hausdorffScale scl S = ENNReal.ofReal α :=
  le_antisymm (hausdorffScale_le_of_ne_top hscl hα htop.ne)
    (le_hausdorffScale_of_ne_zero hscl hα hpos.ne')

/-- Upper bound on `PaperLib.Metric.packingScale` from finite
$\mathcal{P}^{\mathrm{scl}_\alpha}$-measure. -/
theorem packingScale_le_of_ne_top {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    {α : ℝ} (hα : 0 < α) {S : Set X}
    (hS : MeasureTheory.ballPackingOuterMeasure (scl α) S ≠ ⊤) :
    packingScale scl S ≤ ENNReal.ofReal α := by
  rw [packingScale_eq_iInf hscl]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hβ : α < α + (δ : ℝ) := lt_add_of_pos_right α (NNReal.coe_pos.mpr hδ)
  have hzero := ballPackingOuterMeasure_eq_zero_of_lt hscl hα hβ hS.lt_top
  refine (iInf₂_le_of_le (α + (δ : ℝ)) (hα.trans hβ) (iInf_le_of_le hzero le_rfl)).trans ?_
  rw [ENNReal.ofReal_add hα.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Lower bound on `PaperLib.Metric.packingScale` from positive
$\mathcal{P}^{\mathrm{scl}_\alpha}$-measure. -/
theorem le_packingScale_of_ne_zero {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    {α : ℝ} (hα : 0 < α) {S : Set X}
    (hS : MeasureTheory.ballPackingOuterMeasure (scl α) S ≠ 0) :
    ENNReal.ofReal α ≤ packingScale scl S := by
  by_contra hlt
  rw [not_le] at hlt
  exact hS (ballPackingOuterMeasure_of_packingScale_lt hscl hα hlt)

/-- Exact evaluation of `PaperLib.Metric.packingScale` when
$\mathcal{P}^{\mathrm{scl}_\alpha}(S) \in (0, \infty)$. -/
theorem packingScale_eq_of_pos_lt_top {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    {α : ℝ} (hα : 0 < α) {S : Set X}
    (hpos : 0 < MeasureTheory.ballPackingOuterMeasure (scl α) S)
    (htop : MeasureTheory.ballPackingOuterMeasure (scl α) S < ⊤) :
    packingScale scl S = ENNReal.ofReal α :=
  le_antisymm (packingScale_le_of_ne_top hscl hα htop.ne)
    (le_packingScale_of_ne_zero hscl hα hpos.ne')

/-- Exact evaluation of `PaperLib.Metric.packingScale` from positive finite
$\mathcal{P}^{\mathrm{scl}_\beta(\cdot/2)}$-measure. -/
theorem packingScale_eq_of_half_pos_lt_top {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    {β : ℝ} (hβ : 0 < β) {S : Set X}
    (hpos : 0 < MeasureTheory.ballPackingOuterMeasure (fun r ↦ scl β (r / 2)) S)
    (htop : MeasureTheory.ballPackingOuterMeasure (fun r ↦ scl β (r / 2)) S < ⊤) :
    packingScale scl S = ENNReal.ofReal β := by
  refine le_antisymm ?_ ?_
  · rw [packingScale_eq_iInf hscl]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let γ : ℝ := β + (δ : ℝ)
    have hβγ : β < γ := lt_add_of_pos_right β (NNReal.coe_pos.mpr hδ)
    have hγ_pos : 0 < γ := hβ.trans hβγ
    have hhalf_pos : ∀ᶠ r in 𝓝[>] 0, 0 < scl β (r / 2) :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hβ).pos (half_pos hr)
    have htend : Filter.Tendsto (fun r : ℝ ↦ scl γ r / scl β ((1 / 2 : ℝ) * r)) (𝓝[>] 0) (𝓝 0) :=
      hscl.tendsto_div_mul_zero hβ hβγ (by norm_num)
    have htend' : Filter.Tendsto (fun r : ℝ ↦ scl γ r / scl β (r / 2)) (𝓝[>] 0) (𝓝 0) :=
      htend.congr fun r ↦ by rw [one_div_mul_eq_div]
    have hP0 : MeasureTheory.ballPackingOuterMeasure (scl γ) S = 0 :=
      MeasureTheory.ballPackingOuterMeasure_eq_zero_of_tendsto_div_zero hhalf_pos htend' htop
    refine (iInf₂_le_of_le γ hγ_pos (iInf_le_of_le hP0 le_rfl)).trans ?_
    rw [ENNReal.ofReal_add hβ.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    by_cases hα : β ≤ (δ : ℝ)
    · have : ENNReal.ofReal β ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hα
      simpa using this.trans le_add_self
    push Not at hα
    let γ : ℝ := β - (δ : ℝ)
    have hγ_pos : 0 < γ := sub_pos.mpr hα
    have hγβ : γ < β := sub_lt_self β (NNReal.coe_pos.mpr hδ)
    have hPγ_top : MeasureTheory.ballPackingOuterMeasure (scl γ) S = ⊤ := by
      by_contra hne_top
      have hpos_γ : ∀ᶠ r in 𝓝[>] 0, 0 < scl γ r :=
        eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hγ_pos).pos hr
      have htend : Filter.Tendsto (fun r : ℝ ↦ scl β ((1 / 2 : ℝ) * r) / scl γ r)
          (𝓝[>] 0) (𝓝 0) := hscl.tendsto_mul_div_zero hγ_pos hγβ (by norm_num)
      have htend' : Filter.Tendsto (fun r : ℝ ↦ scl β (r / 2) / scl γ r) (𝓝[>] 0) (𝓝 0) :=
        htend.congr fun r ↦ by rw [one_div_mul_eq_div]
      have hzero := MeasureTheory.ballPackingOuterMeasure_eq_zero_of_tendsto_div_zero hpos_γ htend'
        (Ne.lt_top hne_top)
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
    have hle : ENNReal.ofReal γ ≤ packingScale scl S := by
      rw [packingScale_def]
      exact le_iSup₂_of_le γ hγ_pos (le_iSup_of_le hPγ_top le_rfl)
    calc ENNReal.ofReal β = ENNReal.ofReal γ + ENNReal.ofReal (δ : ℝ) := by
          rw [← ENNReal.ofReal_add hγ_pos.le δ.coe_nonneg, sub_add_cancel]
      _ ≤ packingScale scl S + δ := by gcongr; simp

/-- Countable union stability of `PaperLib.Metric.hausdorffScale`:
$\mathrm{Scl}_H(\bigcup_n S_n) = \sup_n \mathrm{Scl}_H(S_n)$. -/
theorem hausdorffScale_iUnion {ι : Type*} [Countable ι] {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) (S : ι → Set X) :
    hausdorffScale scl (⋃ n, S n) = ⨆ n, hausdorffScale scl (S n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ hausdorffScale_mono scl (subset_iUnion S n))
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, hsup_lt, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have ht_pos : 0 < (t : ℝ) := by
    by_contra h0
    have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp h0) t.coe_nonneg
    have hts : (t : ℝ≥0∞) = 0 := by exact_mod_cast ht0
    rw [hts] at hsup_lt
    exact not_lt_of_ge zero_le hsup_lt
  have hzero_n : ∀ n, MeasureTheory.ballHausdorffOuterMeasure (scl (t : ℝ)) (S n) = 0 :=
    fun n ↦ ballHausdorffOuterMeasure_of_hausdorffScale_lt hscl ht_pos
      (by simpa using (le_iSup (fun k ↦ hausdorffScale scl (S k)) n).trans_lt hsup_lt)
  have hzero : MeasureTheory.ballHausdorffOuterMeasure (scl (t : ℝ)) (⋃ n, S n) = 0 :=
    measure_iUnion_null hzero_n
  have hle : hausdorffScale scl (⋃ n, S n) ≤ (t : ℝ≥0∞) := by
    simpa using hausdorffScale_le_of_ne_top hscl ht_pos (by simp [hzero])
  exact ht_lt.not_ge hle

/-- Countable union stability of `PaperLib.Metric.packingScale`:
$\mathrm{Scl}_P(\bigcup_n S_n) = \sup_n \mathrm{Scl}_P(S_n)$. -/
theorem packingScale_iUnion {ι : Type*} [Countable ι] {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) (S : ι → Set X) :
    packingScale scl (⋃ n, S n) = ⨆ n, packingScale scl (S n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ packingScale_mono scl (subset_iUnion S n))
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, hsup_lt, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have ht_pos : 0 < (t : ℝ) := by
    by_contra h0
    have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp h0) t.coe_nonneg
    have hts : (t : ℝ≥0∞) = 0 := by exact_mod_cast ht0
    rw [hts] at hsup_lt
    exact not_lt_of_ge zero_le hsup_lt
  have hzero_n : ∀ n, MeasureTheory.ballPackingOuterMeasure (scl (t : ℝ)) (S n) = 0 :=
    fun n ↦ ballPackingOuterMeasure_of_packingScale_lt hscl ht_pos
      (by simpa using (le_iSup (fun k ↦ packingScale scl (S k)) n).trans_lt hsup_lt)
  have hzero : MeasureTheory.ballPackingOuterMeasure (scl (t : ℝ)) (⋃ n, S n) = 0 :=
    measure_iUnion_null hzero_n
  have hle : packingScale scl (⋃ n, S n) ≤ (t : ℝ≥0∞) := by
    simpa using packingScale_le_of_ne_top hscl ht_pos (by simp [hzero])
  exact ht_lt.not_ge hle

/-- Every countable subset has Hausdorff scale zero. -/
theorem hausdorffScale_eq_zero_of_countable {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) {S : Set X} (hS : S.Countable) :
    hausdorffScale scl S = 0 := by
  refine le_antisymm ?_ zero_le
  rw [hausdorffScale_def]
  refine iSup₂_le fun α hα ↦ iSup_le fun htop ↦ ?_
  have : Countable S := hS
  have hzero : MeasureTheory.ballHausdorffOuterMeasure (scl α) S = 0 :=
    measure_mono_null (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩)
      (measure_iUnion_null fun x : S ↦
        MeasureTheory.ballHausdorffOuterMeasure_singleton
          (hscl.isHausdorffFunction hα).tendsto_zero x.1)
  rw [hzero] at htop
  exact absurd htop ENNReal.zero_ne_top

/-- Every countable subset has packing scale zero. -/
theorem packingScale_eq_zero_of_countable {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) {S : Set X} (hS : S.Countable) :
    packingScale scl S = 0 := by
  refine le_antisymm ?_ zero_le
  rw [packingScale_def]
  refine iSup₂_le fun α hα ↦ iSup_le fun htop ↦ ?_
  have : Countable S := hS
  have hzero : MeasureTheory.ballPackingOuterMeasure (scl α) S = 0 :=
    measure_mono_null (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩)
      (measure_iUnion_null fun x : S ↦
        MeasureTheory.ballPackingOuterMeasure_singleton
          (hscl.isHausdorffFunction hα).tendsto_zero x.1)
  rw [hzero] at htop
  exact absurd htop ENNReal.zero_ne_top

end GlobalScales

end PaperLib.Metric

/-! ### Local Scales of Measures -/

namespace PaperLib.MeasureTheory

section LocalScales

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The *lower local scale* of a measure $\mu$ at $x \in X$ with respect to `scl`:
$\underline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x) :=
\sup \{ \alpha > 0 : \overline{D}_\mu^{\mathrm{scl}_\alpha}(x) = 0 \}$. -/
noncomputable def lowerLocalScale (μ : Measure X) (scl : ℝ → ℝ → ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ (α : ℝ) (_ : 0 < α) (_ : upperGaugeDensity μ (scl α) x = 0), ENNReal.ofReal α

/-- The *upper local scale* of a measure $\mu$ at $x \in X$ with respect to `scl`:
$\overline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x) :=
\inf \{ \alpha > 0 : \underline{D}_\mu^{\mathrm{scl}_\alpha}(x) = \infty \}$. -/
noncomputable def upperLocalScale (μ : Measure X) (scl : ℝ → ℝ → ℝ) (x : X) : ℝ≥0∞ :=
  ⨅ (α : ℝ) (_ : 0 < α) (_ : lowerGaugeDensity μ (scl α) x = ⊤), ENNReal.ofReal α

/-- Definitional unfolding of `PaperLib.MeasureTheory.lowerLocalScale`. -/
theorem lowerLocalScale_def (μ : Measure X) (scl : ℝ → ℝ → ℝ) (x : X) :
    lowerLocalScale μ scl x =
      ⨆ (α : ℝ) (_ : 0 < α) (_ : upperGaugeDensity μ (scl α) x = 0), ENNReal.ofReal α := by rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.upperLocalScale`. -/
theorem upperLocalScale_def (μ : Measure X) (scl : ℝ → ℝ → ℝ) (x : X) :
    upperLocalScale μ scl x =
      ⨅ (α : ℝ) (_ : 0 < α) (_ : lowerGaugeDensity μ (scl α) x = ⊤), ENNReal.ofReal α := by rfl

/-- If $r \mapsto \phi(r)/\psi(r) \to 0$ as $r \to 0^+$ (with $\phi > 0, \psi > 0$ near $0^+$)
and $\overline{D}_\mu^\phi(x) < \infty$, then $\overline{D}_\mu^\psi(x) = 0$. -/
theorem upperGaugeDensity_eq_zero_of_tendsto_div_zero (μ : Measure X) {ϕ ψ : ℝ → ℝ}
    (hϕ : ∀ᶠ r in 𝓝[>] 0, 0 < ϕ r) (hψ : ∀ᶠ r in 𝓝[>] 0, 0 < ψ r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ ϕ r / ψ r) (𝓝[>] 0) (𝓝 0))
    {x : X} (hfin : upperGaugeDensity μ ϕ x < ⊤) :
    upperGaugeDensity μ ψ x = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  obtain ⟨B, hB_lt, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hfin
  let B' : ℝ := (B : ℝ) + 1
  have hB'_pos : 0 < B' := by positivity
  have hB_lt' : upperGaugeDensity μ ϕ x < ENNReal.ofReal B' :=
    hB_lt.trans (by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hB'_pos).mpr (by simp [B']))
  have hB_ev : ∀ᶠ r in 𝓝[>] 0, μ (Metric.ball x r) / ENNReal.ofReal (ϕ r) < ENNReal.ofReal B' :=
    eventually_lt_of_limsup_lt (upperGaugeDensity_def μ ϕ x ▸ hB_lt')
  have hrat_ev : ∀ᶠ r in 𝓝[>] 0, ϕ r / ψ r < (δ : ℝ) / B' :=
    htend.eventually (gt_mem_nhds (div_pos (NNReal.coe_pos.mpr hδ) hB'_pos))
  have hle_ev : ∀ᶠ r in 𝓝[>] 0, μ (Metric.ball x r) / ENNReal.ofReal (ψ r) ≤ (δ : ℝ≥0∞) := by
    filter_upwards [hϕ, hψ, hB_ev, hrat_ev] with r hϕr hψr hB hrat
    have hμ_le : μ (Metric.ball x r) ≤ ENNReal.ofReal B' * ENNReal.ofReal (ϕ r) := by
      rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hϕr).ne')
        (Or.inl ENNReal.ofReal_ne_top)] at hB
      exact hB.le
    calc μ (Metric.ball x r) / ENNReal.ofReal (ψ r)
        ≤ (ENNReal.ofReal B' * ENNReal.ofReal (ϕ r)) / ENNReal.ofReal (ψ r) :=
          ENNReal.div_le_div_right hμ_le _
      _ = ENNReal.ofReal (B' * (ϕ r / ψ r)) := by
          rw [ENNReal.ofReal_mul hB'_pos.le, ENNReal.ofReal_div_of_pos hψr, mul_div_assoc]
      _ ≤ ENNReal.ofReal (δ : ℝ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc B' * (ϕ r / ψ r) ≤ B' * ((δ : ℝ) / B') :=
                mul_le_mul_of_nonneg_left hrat.le hB'_pos.le
            _ = (δ : ℝ) := mul_div_cancel₀ _ hB'_pos.ne'
      _ = δ := ENNReal.ofReal_coe_nnreal
  rw [upperGaugeDensity_def]
  exact limsup_le_of_le (by isBoundedDefault) hle_ev

/-- If $r \mapsto \phi(r)/\psi(r) \to 0$ as $r \to 0^+$ (with $\phi > 0, \psi > 0$ near $0^+$)
and $\underline{D}_\mu^\psi(x) > 0$, then $\underline{D}_\mu^\phi(x) = \infty$. -/
theorem lowerGaugeDensity_eq_top_of_tendsto_div_zero (μ : Measure X) {ϕ ψ : ℝ → ℝ}
    (hϕ : ∀ᶠ r in 𝓝[>] 0, 0 < ϕ r) (hψ : ∀ᶠ r in 𝓝[>] 0, 0 < ψ r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ ϕ r / ψ r) (𝓝[>] 0) (𝓝 0))
    {x : X} (hpos : 0 < lowerGaugeDensity μ ψ x) :
    lowerGaugeDensity μ ϕ x = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun M hM ↦ ?_)
  obtain ⟨N, hMN, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hM.ne)
  obtain ⟨c, hc_pos, hc_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hc_nn : 0 < c := ENNReal.coe_pos.mp hc_pos
  have hc_real : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc_nn
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hμ_ev : ∀ᶠ r in 𝓝[>] 0, (c : ℝ≥0∞) < μ (Metric.ball x r) / ENNReal.ofReal (ψ r) :=
    eventually_lt_of_lt_liminf (lowerGaugeDensity_def μ ψ x ▸ hc_lt)
  have hrat_ev : ∀ᶠ r in 𝓝[>] 0, ϕ r / ψ r < (c : ℝ) / ((N : ℝ) + 1) :=
    htend.eventually (gt_mem_nhds (div_pos hc_real hN1))
  have hle_ev : ∀ᶠ r in 𝓝[>] 0,
      ENNReal.ofReal ((N : ℝ) + 1) ≤ μ (Metric.ball x r) / ENNReal.ofReal (ϕ r) := by
    filter_upwards [hϕ, hψ, hμ_ev, hrat_ev] with r hϕr hψr hμ hrat
    have hc_le_μ : ENNReal.ofReal (c : ℝ) * ENNReal.ofReal (ψ r) ≤ μ (Metric.ball x r) := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hψr).ne')
        (Or.inl ENNReal.ofReal_ne_top)] at hμ
      rw [ENNReal.ofReal_coe_nnreal]
      exact hμ.le
    have hmul_le : ENNReal.ofReal ((N : ℝ) + 1) * ENNReal.ofReal (ϕ r) ≤
        ENNReal.ofReal (c : ℝ) * ENNReal.ofReal (ψ r) := by
      rw [← ENNReal.ofReal_mul hN1.le, ← ENNReal.ofReal_mul hc_real.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ϕ r < ((c : ℝ) / ((N : ℝ) + 1)) * ψ r := (div_lt_iff₀ hψr).mp hrat
      have h2 : ((N : ℝ) + 1) * ϕ r < (c : ℝ) * ψ r := by
        calc ((N : ℝ) + 1) * ϕ r
            < ((N : ℝ) + 1) * (((c : ℝ) / ((N : ℝ) + 1)) * ψ r) :=
              mul_lt_mul_of_pos_left h1 hN1
          _ = (c : ℝ) * ψ r := by field_simp [hN1.ne']
      exact h2.le
    have hfin : ENNReal.ofReal ((N : ℝ) + 1) * ENNReal.ofReal (ϕ r) ≤ μ (Metric.ball x r) :=
      hmul_le.trans hc_le_μ
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hϕr).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr hfin
  have hle_N1 : ENNReal.ofReal ((N : ℝ) + 1) ≤ lowerGaugeDensity μ ϕ x := by
    rw [lowerGaugeDensity_def]
    exact le_liminf_of_le (by isBoundedDefault) hle_ev
  have hN_lt : (N : ℝ≥0∞) < ENNReal.ofReal ((N : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hN1).mpr (by simp)
  exact hMN.trans (hN_lt.trans_le hle_N1)

/-- Monotonicity of local scales: $\underline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x) \le
\overline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x)$ unconditionally for any scaling family `scl`
and any measure $\mu$. -/
theorem lowerLocalScale_le_upperLocalScale (μ : Measure X) {scl : ℝ → ℝ → ℝ}
    (hscl : IsScaling scl) (x : X) :
    lowerLocalScale μ scl x ≤ upperLocalScale μ scl x := by
  rw [lowerLocalScale_def, upperLocalScale_def]
  refine iSup₂_le fun α hα ↦ iSup_le fun hupp ↦ le_iInf₂ fun β hβ ↦ le_iInf fun hlow ↦ ?_
  by_contra hlt
  rw [not_le] at hlt
  have hβα : β < α := (ENNReal.ofReal_lt_ofReal_iff hα).mp hlt
  have hϕ : ∀ᶠ r in 𝓝[>] 0, 0 < scl α r :=
    eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hα).pos hr
  have hψ : ∀ᶠ r in 𝓝[>] 0, 0 < scl β r :=
    eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hβ).pos hr
  have hβ0 : upperGaugeDensity μ (scl β) x = 0 :=
    upperGaugeDensity_eq_zero_of_tendsto_div_zero μ hϕ hψ (hscl.tendsto_div_zero hβ hβα)
      (by simp [hupp])
  have hcontra : (⊤ : ℝ≥0∞) ≤ 0 :=
    hlow ▸ (lowerGaugeDensity_le_upperGaugeDensity μ (scl β) x).trans_eq hβ0
  exact not_le_of_gt ENNReal.zero_lt_top hcontra

/-- Exact evaluation of `PaperLib.MeasureTheory.lowerLocalScale` from positive finite upper density
$0 < \overline{D}_\mu^{\mathrm{scl}_\alpha}(x) < \infty$. -/
theorem lowerLocalScale_eq_of_pos_lt_top (μ : Measure X) {scl : ℝ → ℝ → ℝ} (hscl : IsScaling scl)
    {α : ℝ} (hα : 0 < α) {x : X}
    (hpos : 0 < upperGaugeDensity μ (scl α) x)
    (htop : upperGaugeDensity μ (scl α) x < ⊤) :
    lowerLocalScale μ scl x = ENNReal.ofReal α := by
  refine le_antisymm ?_ ?_
  · rw [lowerLocalScale_def]
    refine iSup₂_le fun γ hγ ↦ iSup_le fun h0 ↦ ?_
    by_contra hlt
    rw [not_le] at hlt
    have hαγ : α < γ := (ENNReal.ofReal_lt_ofReal_iff hγ).mp hlt
    have hϕ : ∀ᶠ r in 𝓝[>] 0, 0 < scl γ r :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hγ).pos hr
    have hψ : ∀ᶠ r in 𝓝[>] 0, 0 < scl α r :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hα).pos hr
    have hα0 : upperGaugeDensity μ (scl α) x = 0 :=
      upperGaugeDensity_eq_zero_of_tendsto_div_zero μ hϕ hψ (hscl.tendsto_div_zero hα hαγ)
        (by simp [h0])
    rw [hα0] at hpos
    exact lt_irrefl 0 hpos
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    by_cases hαδ : α ≤ (δ : ℝ)
    · have : ENNReal.ofReal α ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hαδ
      simpa using this.trans le_add_self
    push Not at hαδ
    let γ : ℝ := α - (δ : ℝ)
    have hγ_pos : 0 < γ := sub_pos.mpr hαδ
    have hγα : γ < α := sub_lt_self α (NNReal.coe_pos.mpr hδ)
    have hϕ : ∀ᶠ r in 𝓝[>] 0, 0 < scl α r :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hα).pos hr
    have hψ : ∀ᶠ r in 𝓝[>] 0, 0 < scl γ r :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hγ_pos).pos hr
    have hγ0 : upperGaugeDensity μ (scl γ) x = 0 :=
      upperGaugeDensity_eq_zero_of_tendsto_div_zero μ hϕ hψ (hscl.tendsto_div_zero hγ_pos hγα) htop
    have hle : ENNReal.ofReal γ ≤ lowerLocalScale μ scl x := by
      rw [lowerLocalScale_def]
      exact le_iSup₂_of_le γ hγ_pos (le_iSup_of_le hγ0 le_rfl)
    calc ENNReal.ofReal α = ENNReal.ofReal γ + ENNReal.ofReal (δ : ℝ) := by
          rw [← ENNReal.ofReal_add hγ_pos.le δ.coe_nonneg, sub_add_cancel]
      _ ≤ lowerLocalScale μ scl x + δ := by gcongr; simp

/-- Exact evaluation of `PaperLib.MeasureTheory.upperLocalScale` from positive finite shifted
lower density $0 < \underline{D}_\mu^{\mathrm{scl}_\beta(\cdot/2)}(x) < \infty$. -/
theorem upperLocalScale_eq_of_half_pos_lt_top (μ : Measure X) {scl : ℝ → ℝ → ℝ}
    (hscl : IsScaling scl) {β : ℝ} (hβ : 0 < β) {x : X}
    (hpos : 0 < lowerGaugeDensity μ (fun r ↦ scl β (r / 2)) x)
    (htop : lowerGaugeDensity μ (fun r ↦ scl β (r / 2)) x < ⊤) :
    upperLocalScale μ scl x = ENNReal.ofReal β := by
  refine le_antisymm ?_ ?_
  · rw [upperLocalScale_def]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let γ : ℝ := β + (δ : ℝ)
    have hβγ : β < γ := lt_add_of_pos_right β (NNReal.coe_pos.mpr hδ)
    have hγ_pos : 0 < γ := hβ.trans hβγ
    have hϕ : ∀ᶠ r in 𝓝[>] 0, 0 < scl γ r :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hγ_pos).pos hr
    have hψ : ∀ᶠ r in 𝓝[>] 0, 0 < scl β (r / 2) :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hβ).pos (half_pos hr)
    have htend : Filter.Tendsto (fun r : ℝ ↦ scl γ r / scl β (r / 2)) (𝓝[>] 0) (𝓝 0) :=
      (hscl.tendsto_div_mul_zero hβ hβγ (c := 1 / 2) (by norm_num)).congr fun r ↦ by
        rw [one_div_mul_eq_div]
    have hγ_top : lowerGaugeDensity μ (scl γ) x = ⊤ :=
      lowerGaugeDensity_eq_top_of_tendsto_div_zero μ hϕ hψ htend hpos
    refine (iInf₂_le_of_le γ hγ_pos (iInf_le_of_le hγ_top le_rfl)).trans ?_
    rw [ENNReal.ofReal_add hβ.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · rw [upperLocalScale_def]
    refine le_iInf₂ fun γ hγ ↦ le_iInf fun hlow ↦ ?_
    by_contra hlt
    rw [not_le] at hlt
    have hγβ : γ < β := (ENNReal.ofReal_lt_ofReal_iff hβ).mp hlt
    have hϕ : ∀ᶠ r in 𝓝[>] 0, 0 < scl β (r / 2) :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hβ).pos (half_pos hr)
    have hψ : ∀ᶠ r in 𝓝[>] 0, 0 < scl γ r :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hscl.isHausdorffFunction hγ).pos hr
    have htend : Filter.Tendsto (fun r : ℝ ↦ scl β (r / 2) / scl γ r) (𝓝[>] 0) (𝓝 0) :=
      (hscl.tendsto_mul_div_zero hγ hγβ (c := 1 / 2) (by norm_num)).congr fun r ↦ by
        rw [one_div_mul_eq_div]
    have hpos_γ : 0 < lowerGaugeDensity μ (scl γ) x := by simp [hlow]
    have hβ_top : lowerGaugeDensity μ (fun r ↦ scl β (r / 2)) x = ⊤ :=
      lowerGaugeDensity_eq_top_of_tendsto_div_zero μ hϕ hψ htend hpos_γ
    rw [hβ_top] at htop
    exact lt_irrefl ⊤ htop

end LocalScales

/-! ### Power and Iterated Exponential-Logarithmic Scaling Families -/

section ScalingExamples

/-- The classical power-law scaling family $\mathrm{scl}_\alpha(\varepsilon) = \varepsilon^\alpha$
($\alpha > 0$) satisfies `PaperLib.MeasureTheory.IsScaling`. -/
theorem isScaling_rpow : IsScaling (fun α r : ℝ ↦ r ^ α) := by
  refine ⟨fun α hα ↦ isHausdorffFunction_rpow hα, fun α β hα hαβ ↦ ?_⟩
  let l : ℝ := (1 + β / α) / 2
  have hl1 : 1 < l := by
    have h1 : 1 < β / α := (one_lt_div hα).mpr hαβ
    dsimp [l]
    linarith
  have hαl : α * l < β := by
    have heq : α * l = (α + β) / 2 := by
      dsimp [l]
      field_simp [hα.ne']
    linarith
  have hsub_pos : 0 < β - α * l := sub_pos.mpr hαl
  have htend : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (β - α * l)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (β - α * l)) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ (β - α * l))) := (Real.continuous_rpow_const hsub_pos.le).tendsto 0
    rw [Real.zero_rpow hsub_pos.ne'] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine ⟨l, hl1, htend.congr' ?_, htend.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← Real.rpow_mul hε.le, mul_comm l α, ← Real.rpow_sub hε]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← Real.rpow_mul hε.le, ← Real.rpow_sub hε]

end ScalingExamples

end PaperLib.MeasureTheory

namespace PaperLib.Metric

section ScalingExamples

/-- On $\mathbb{R}$, the power Hausdorff scale of $[0, 1]$ equals $1$. -/
theorem hausdorffScale_rpow_Icc_zero_one :
    hausdorffScale (fun α r : ℝ ↦ r ^ α) (Set.Icc (0 : ℝ) 1) = 1 := by
  have hfun : (fun r : ℝ ↦ r ^ (1 : ℝ)) = (id : ℝ → ℝ) := funext Real.rpow_one
  have hpos : 0 < MeasureTheory.ballHausdorffOuterMeasure
      (fun r : ℝ ↦ r ^ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) := by
    rw [hfun, ← MeasureTheory.ballHausdorffMeasure_apply]
    exact MeasureTheory.ballHausdorffMeasure_id_Icc_pos
  have htop : MeasureTheory.ballHausdorffOuterMeasure
      (fun r : ℝ ↦ r ^ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) < ⊤ := by
    rw [hfun, ← MeasureTheory.ballHausdorffMeasure_apply]
    exact MeasureTheory.ballHausdorffMeasure_id_Icc_lt_top
  simpa using hausdorffScale_eq_of_pos_lt_top MeasureTheory.isScaling_rpow zero_lt_one hpos htop

/-- On $\mathbb{R}$, the power packing scale of $[0, 1]$ equals $1$. -/
theorem packingScale_rpow_Icc_zero_one :
    packingScale (fun α r : ℝ ↦ r ^ α) (Set.Icc (0 : ℝ) 1) = 1 := by
  have hfun : (fun r : ℝ ↦ r ^ (1 : ℝ)) = (id : ℝ → ℝ) := funext Real.rpow_one
  have hcont : ContinuousOn (id : ℝ → ℝ) (Set.Ioi 0) := continuous_id.continuousOn
  have hpos : 0 < MeasureTheory.ballPackingOuterMeasure
      (fun r : ℝ ↦ r ^ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) := by
    rw [hfun, ← MeasureTheory.ballPackingMeasure_apply hcont]
    exact MeasureTheory.ballPackingMeasure_id_Icc_pos
  have htop : MeasureTheory.ballPackingOuterMeasure
      (fun r : ℝ ↦ r ^ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) < ⊤ := by
    rw [hfun, ← MeasureTheory.ballPackingMeasure_apply hcont]
    exact MeasureTheory.ballPackingMeasure_id_Icc_lt_top
  simpa using packingScale_eq_of_pos_lt_top MeasureTheory.isScaling_rpow zero_lt_one hpos htop

end ScalingExamples

end PaperLib.Metric

namespace PaperLib.MeasureTheory

section ScalingExamples

/-- Truncated logarithm $\log_+(x) := \mathbf{1}_{(1, \infty)}(x) \log(x) = \log(\max(x, 1))$. -/
noncomputable def logPlus (x : ℝ) : ℝ := Real.log (max x 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.logPlus`. -/
theorem logPlus_def (x : ℝ) : logPlus x = Real.log (max x 1) := by rfl

@[simp]
theorem logPlus_nonneg (x : ℝ) : 0 ≤ logPlus x := by
  exact Real.log_nonneg (le_max_right x 1)

/-- On $[1, \infty)$, `logPlus` agrees with `Real.log`. -/
theorem logPlus_eq_log {x : ℝ} (hx : 1 ≤ x) : logPlus x = Real.log x := by
  simp [logPlus, max_eq_left hx]

/-- On $(-\infty, 1]$, `logPlus` vanishes identically. -/
theorem logPlus_eq_zero {x : ℝ} (hx : x ≤ 1) : logPlus x = 0 := by
  simp [logPlus, max_eq_right hx]

/-- Continuity of `PaperLib.MeasureTheory.logPlus` on `ℝ`. -/
theorem continuous_logPlus : Continuous logPlus := by
  exact Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const) fun x ↦
    (lt_of_lt_of_le zero_lt_one (le_max_right x 1)).ne'

/-- Monotonicity of `PaperLib.MeasureTheory.logPlus` on `ℝ`. -/
theorem monotone_logPlus : Monotone logPlus := by
  intro a b hab
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right a 1)) (max_le_max hab le_rfl)

/-- Divergence of `PaperLib.MeasureTheory.logPlus` to $+\infty$ at $+\infty$. -/
theorem tendsto_logPlus_atTop : Filter.Tendsto logPlus atTop atTop := by
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun x ↦ le_max_left x 1) tendsto_id)

private lemma tendsto_iterate_logPlus_atTop (q : ℕ) :
    Filter.Tendsto (Nat.iterate logPlus q) atTop atTop := by
  induction q with
  | zero => exact tendsto_id
  | succ q ih =>
    have hcomp : Filter.Tendsto (logPlus ∘ Nat.iterate logPlus q) atTop atTop :=
      tendsto_logPlus_atTop.comp ih
    exact hcomp.congr fun x ↦ (Function.iterate_succ_apply' logPlus q x).symm

private lemma monotone_iterate_logPlus (q : ℕ) : Monotone (Nat.iterate logPlus q) := by
  induction q with
  | zero => exact monotone_id
  | succ q ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact monotone_logPlus (ih hab)

private lemma continuous_iterate_logPlus (q : ℕ) : Continuous (Nat.iterate logPlus q) := by
  induction q with
  | zero => exact continuous_id
  | succ q ih =>
    have hcomp : Continuous (logPlus ∘ Nat.iterate logPlus q) := continuous_logPlus.comp ih
    simpa only [Function.iterate_succ'] using hcomp

private lemma iterate_exp_pos {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : 0 < Nat.iterate Real.exp p x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Function.iterate_succ_apply']
  exact Real.exp_pos _

private lemma monotone_iterate_exp (p : ℕ) : Monotone (Nat.iterate Real.exp p) := by
  induction p with
  | zero => exact monotone_id
  | succ p ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Real.exp_le_exp.mpr (ih hab)

private lemma continuous_iterate_exp (p : ℕ) : Continuous (Nat.iterate Real.exp p) := by
  induction p with
  | zero => exact continuous_id
  | succ p ih =>
    have hcomp : Continuous (Real.exp ∘ Nat.iterate Real.exp p) := Real.continuous_exp.comp ih
    simpa only [Function.iterate_succ'] using hcomp

private lemma tendsto_iterate_exp_atTop (p : ℕ) :
    Filter.Tendsto (Nat.iterate Real.exp p) atTop atTop := by
  induction p with
  | zero => exact tendsto_id
  | succ p ih =>
    have hcomp : Filter.Tendsto (Real.exp ∘ Nat.iterate Real.exp p) atTop atTop :=
      Real.tendsto_exp_atTop.comp ih
    exact hcomp.congr fun x ↦ (Function.iterate_succ_apply' Real.exp p x).symm

private lemma iterate_logPlus_rpow_le {q : ℕ} (hq : 1 ≤ q) {l : ℝ} (hl : 1 < l) :
    ∀ᶠ x : ℝ in atTop, Nat.iterate logPlus q (x ^ l) ≤ l * Nat.iterate logPlus q x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  clear hq
  induction k with
  | zero =>
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pow : 1 ≤ x ^ l := Real.one_le_rpow hx (zero_lt_one.trans hl).le
    rw [zero_add, Function.iterate_one, logPlus_eq_log hx_pow, logPlus_eq_log hx,
      Real.log_rpow (zero_lt_one.trans_le hx)]
  | succ k ih =>
    have htend := tendsto_iterate_logPlus_atTop (k + 1 + 1)
    have hl1 : 0 < l - 1 := sub_pos.mpr hl
    let M : ℝ := max 1 (Real.log l / (l - 1))
    have hev_M : ∀ᶠ x : ℝ in atTop, M ≤ Nat.iterate logPlus (k + 1 + 1) x :=
      htend.eventually (eventually_ge_atTop M)
    filter_upwards [ih, hev_M] with x hx_ih hx_M
    have hsucc1 : 1 ≤ Nat.iterate logPlus (k + 1 + 1) x := (le_max_left _ _).trans hx_M
    have hx1 : 1 ≤ Nat.iterate logPlus (k + 1) x := by
      by_contra hlt
      rw [not_le] at hlt
      have h0 : Nat.iterate logPlus (k + 1 + 1) x = 0 := by
        rw [Function.iterate_succ_apply', logPlus_eq_zero hlt.le]
      linarith
    have hlog_le : Real.log l ≤ (l - 1) * Nat.iterate logPlus (k + 1 + 1) x :=
      ((div_le_iff₀ hl1).mp ((le_max_right _ _).trans hx_M)).trans_eq (mul_comm _ _)
    have hprod_ge1 : 1 ≤ l * Nat.iterate logPlus (k + 1) x := by nlinarith
    have hstep1 : Nat.iterate logPlus (k + 1 + 1) (x ^ l) ≤
        logPlus (l * Nat.iterate logPlus (k + 1) x) := by
      rw [Function.iterate_succ_apply']
      exact monotone_logPlus hx_ih
    have hstep2 : logPlus (l * Nat.iterate logPlus (k + 1) x) =
        Real.log l + Nat.iterate logPlus (k + 1 + 1) x := by
      rw [logPlus_eq_log hprod_ge1, Function.iterate_succ_apply' logPlus (k + 1) x,
        logPlus_eq_log hx1, Real.log_mul (zero_lt_one.trans hl).ne' (zero_lt_one.trans_le hx1).ne']
    linarith [hstep1, hstep2]

private lemma iterate_exp_div_tendsto_zero {p : ℕ} (hp : 1 ≤ p) {c d : ℝ} (hc : 0 < c)
    (hcd : c < d) :
    Filter.Tendsto (fun x : ℝ ↦ Nat.iterate Real.exp p (c * x) / Nat.iterate Real.exp p (d * x))
      atTop (𝓝 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  induction k with
  | zero =>
    have hcsub : c - d < 0 := sub_neg.mpr hcd
    have ht : Filter.Tendsto (fun x : ℝ ↦ Real.exp ((c - d) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hcsub)
    refine ht.congr fun x ↦ ?_
    rw [zero_add, Function.iterate_one, ← Real.exp_sub]
    congr 1; ring
  | succ k ih =>
    have hd_pos : 0 < d := hc.trans hcd
    have hd_tend : Filter.Tendsto (fun x : ℝ ↦ Nat.iterate Real.exp (k + 1) (d * x))
        atTop atTop :=
      (tendsto_iterate_exp_atTop (k + 1)).comp (tendsto_id.const_mul_atTop hd_pos)
    have hratio : Filter.Tendsto
        (fun x : ℝ ↦ Nat.iterate Real.exp (k + 1) (c * x) /
          Nat.iterate Real.exp (k + 1) (d * x) - 1) atTop (𝓝 (-1)) := by
      simpa using ih.sub tendsto_const_nhds
    have hneg_half : ∀ᶠ x : ℝ in atTop,
        Nat.iterate Real.exp (k + 1) (c * x) /
          Nat.iterate Real.exp (k + 1) (d * x) - 1 ≤ -(1 / 2) :=
      (hratio.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < -(1 / 2)))).mono
        fun _ h ↦ h.le
    have hdiff_atBot : Filter.Tendsto
        (fun x : ℝ ↦ Nat.iterate Real.exp (k + 1) (c * x) - Nat.iterate Real.exp (k + 1) (d * x))
        atTop atBot := by
      refine tendsto_atBot_mono' atTop ?_
        (hd_tend.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
      filter_upwards [hneg_half, hd_tend.eventually (eventually_gt_atTop 0)] with x hrat hdx
      have heq : Nat.iterate Real.exp (k + 1) (c * x) - Nat.iterate Real.exp (k + 1) (d * x) =
          (Nat.iterate Real.exp (k + 1) (c * x) / Nat.iterate Real.exp (k + 1) (d * x) - 1) *
            Nat.iterate Real.exp (k + 1) (d * x) := by
        rw [sub_mul, div_mul_cancel₀ _ hdx.ne', one_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hrat hdx.le
    refine (Real.tendsto_exp_atBot.comp hdiff_atBot).congr fun x ↦ ?_
    simp only [Function.comp_apply, Function.iterate_succ_apply']
    rw [← Real.exp_sub]

private lemma iterate_exp_rpow_div_tendsto_zero {p : ℕ} (hp : 1 ≤ p) {α β l : ℝ} (hα : 0 < α)
    (hl : 1 < l) (hαl : α * l < β) :
    Filter.Tendsto
      (fun x : ℝ ↦ (Nat.iterate Real.exp p (α * x)) ^ l / Nat.iterate Real.exp p (β * x))
      atTop (𝓝 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  cases k with
  | zero =>
    have hsub : α * l - β < 0 := sub_neg.mpr hαl
    have ht : Filter.Tendsto (fun x : ℝ ↦ Real.exp ((α * l - β) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hsub)
    refine ht.congr fun x ↦ ?_
    rw [zero_add, Function.iterate_one, ← Real.exp_mul, ← Real.exp_sub]
    congr 1; ring
  | succ m =>
    have hαβ : α < β := lt_trans (lt_mul_of_one_lt_right hα hl) hαl
    have hβ_pos : 0 < β := hα.trans hαβ
    have hbase := iterate_exp_div_tendsto_zero (p := m + 1) (Nat.succ_pos m) hα hαβ
    have hβ_tend : Filter.Tendsto (fun x : ℝ ↦ Nat.iterate Real.exp (m + 1) (β * x))
        atTop atTop :=
      (tendsto_iterate_exp_atTop (m + 1)).comp (tendsto_id.const_mul_atTop hβ_pos)
    have hlin : Filter.Tendsto
        (fun x : ℝ ↦ l * (Nat.iterate Real.exp (m + 1) (α * x) /
          Nat.iterate Real.exp (m + 1) (β * x)) - 1) atTop (𝓝 (-1)) := by
      simpa using (tendsto_const_nhds.mul hbase).sub tendsto_const_nhds
    have hneg_half : ∀ᶠ x : ℝ in atTop,
        l * (Nat.iterate Real.exp (m + 1) (α * x) /
          Nat.iterate Real.exp (m + 1) (β * x)) - 1 ≤ -(1 / 2) :=
      (hlin.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < -(1 / 2)))).mono
        fun _ h ↦ h.le
    have hdiff_atBot : Filter.Tendsto
        (fun x : ℝ ↦ l * Nat.iterate Real.exp (m + 1) (α * x) -
          Nat.iterate Real.exp (m + 1) (β * x)) atTop atBot := by
      refine tendsto_atBot_mono' atTop ?_
        (hβ_tend.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
      filter_upwards [hneg_half, hβ_tend.eventually (eventually_gt_atTop 0)] with x hrat hbx
      have heq : l * Nat.iterate Real.exp (m + 1) (α * x) -
          Nat.iterate Real.exp (m + 1) (β * x) =
          (l * (Nat.iterate Real.exp (m + 1) (α * x) /
            Nat.iterate Real.exp (m + 1) (β * x)) - 1) * Nat.iterate Real.exp (m + 1) (β * x) := by
        rw [sub_mul, mul_div_assoc', div_mul_cancel₀ _ hbx.ne', one_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hrat hbx.le
    refine (Real.tendsto_exp_atBot.comp hdiff_atBot).congr fun x ↦ ?_
    simp only [Function.comp_apply, Function.iterate_succ_apply']
    rw [← Real.exp_mul, ← Real.exp_sub, mul_comm _ l]

/-- Iterated exponential-logarithmic scaling family:
$\phi_{p, q, \alpha}(r) := \frac{1}{\exp^{\circ p}(\alpha \cdot \log_+^{\circ q}(r^{-1}))}$
for $r > 0$, extended by $0$ at $r \le 0$. -/
noncomputable def iterExpLogScaling (p q : ℕ) (α r : ℝ) : ℝ :=
  if 0 < r then (Nat.iterate Real.exp p (α * Nat.iterate logPlus q r⁻¹))⁻¹ else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.iterExpLogScaling`. -/
theorem iterExpLogScaling_def (p q : ℕ) (α r : ℝ) :
    iterExpLogScaling p q α r =
      if 0 < r then (Nat.iterate Real.exp p (α * Nat.iterate logPlus q r⁻¹))⁻¹ else 0 := by rfl

/-- Evaluation of `PaperLib.MeasureTheory.iterExpLogScaling` at `r > 0`. -/
theorem iterExpLogScaling_of_pos (p q : ℕ) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    iterExpLogScaling p q α r =
      (Nat.iterate Real.exp p (α * Nat.iterate logPlus q r⁻¹))⁻¹ := by
  simp [iterExpLogScaling, hr]

/-- Every slice of `iterExpLogScaling p q` (`p ≥ 1`, `α > 0`) is a Hausdorff function. -/
theorem isHausdorffFunction_iterExpLogScaling {p : ℕ} (hp : 1 ≤ p) (q : ℕ) {α : ℝ} (hα : 0 < α) :
    IsHausdorffFunction (iterExpLogScaling p q α) := by
  have hzero : iterExpLogScaling p q α 0 = 0 := by simp [iterExpLogScaling]
  have hpos : ∀ r : ℝ, 0 < r → 0 < iterExpLogScaling p q α r := fun r hr ↦ by
    rw [iterExpLogScaling_of_pos p q α hr]
    exact inv_pos.mpr (iterate_exp_pos hp _)
  have hmono : MonotoneOn (iterExpLogScaling p q α) (Set.Ici 0) := fun a ha b hb hab ↦ by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | ha_pos
    · rw [hzero]
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hb) with rfl | hb_pos
      · rw [hzero]
      · exact (hpos b hb_pos).le
    · have hb_pos : 0 < b := ha_pos.trans_le hab
      rw [iterExpLogScaling_of_pos p q α ha_pos, iterExpLogScaling_of_pos p q α hb_pos]
      have hinv : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos hab
      have hlog : Nat.iterate logPlus q b⁻¹ ≤ Nat.iterate logPlus q a⁻¹ :=
        monotone_iterate_logPlus q hinv
      have hexp : Nat.iterate Real.exp p (α * Nat.iterate logPlus q b⁻¹) ≤
          Nat.iterate Real.exp p (α * Nat.iterate logPlus q a⁻¹) :=
        monotone_iterate_exp p (mul_le_mul_of_nonneg_left hlog hα.le)
      exact inv_anti₀ (iterate_exp_pos hp _) hexp
  have htend0 : Filter.Tendsto (iterExpLogScaling p q α) (𝓝[>] 0) (𝓝 0) := by
    have hL : Filter.Tendsto (fun r : ℝ ↦ Nat.iterate Real.exp p (α * Nat.iterate logPlus q r⁻¹))
        (𝓝[>] 0) atTop :=
      (tendsto_iterate_exp_atTop p).comp
        (((tendsto_iterate_logPlus_atTop q).comp tendsto_inv_nhdsGT_zero).const_mul_atTop hα)
    refine (tendsto_inv_atTop_zero.comp hL).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (iterExpLogScaling_of_pos p q α hr).symm
  have hcont : ContinuousOn (iterExpLogScaling p q α) (Set.Ici 0) := fun r hr ↦ by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hr_pos
    · rw [ContinuousWithinAt, hzero, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend0 ε hε
      refine ⟨δ, hδ, fun {t} ht htd ↦ ?_⟩
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
      · simpa [hzero] using hε
      · exact hδ_lt ht_pos htd
    · have hcont_at : ContinuousAt
          (fun t : ℝ ↦ (Nat.iterate Real.exp p (α * Nat.iterate logPlus q t⁻¹))⁻¹) r :=
        ((continuous_iterate_exp p).continuousAt.comp (continuousAt_const.mul
          ((continuous_iterate_logPlus q).continuousAt.comp
            (continuousAt_inv₀ hr_pos.ne')))).inv₀ (iterate_exp_pos hp _).ne'
      refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_
        (iterExpLogScaling_of_pos p q α hr_pos)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr_pos)] with t ht
      exact iterExpLogScaling_of_pos p q α ht
  exact isHausdorffFunction_iff.mpr ⟨hcont, hmono, hzero, hpos⟩

/-- For all integers $p, q \ge 1$, the iterated exponential-logarithmic family
`iterExpLogScaling p q` satisfies `PaperLib.MeasureTheory.IsScaling`. -/
theorem isScaling_iterExpLogScaling {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsScaling (iterExpLogScaling p q) := by
  refine ⟨fun α hα ↦ isHausdorffFunction_iterExpLogScaling hp q hα, fun α β hα hαβ ↦ ?_⟩
  let l : ℝ := (1 + β / α) / 2
  have hl1 : 1 < l := by
    have h1 : 1 < β / α := (one_lt_div hα).mpr hαβ
    dsimp [l]
    linarith
  have hαl : α * l < β := by
    have heq : α * l = (α + β) / 2 := by
      dsimp [l]
      field_simp [hα.ne']
    linarith
  let L : ℝ → ℝ := fun ε ↦ Nat.iterate logPlus q ε⁻¹
  have hL_tend : Filter.Tendsto L (𝓝[>] 0) atTop :=
    (tendsto_iterate_logPlus_atTop q).comp tendsto_inv_nhdsGT_zero
  have h1 : Filter.Tendsto
      (fun ε : ℝ ↦ iterExpLogScaling p q β ε / iterExpLogScaling p q α (ε ^ l))
      (𝓝[>] 0) (𝓝 0) := by
    have hbase := (iterate_exp_div_tendsto_zero hp (mul_pos hα (zero_lt_one.trans hl1)) hαl).comp
      hL_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact div_nonneg ((isHausdorffFunction_iterExpLogScaling hp q (hα.trans hαβ)).nonneg hε.le)
        ((isHausdorffFunction_iterExpLogScaling hp q hα).nonneg (Real.rpow_pos_of_pos hε l).le)
    · have hpow_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          Nat.iterate logPlus q (ε ^ l)⁻¹ ≤ l * L ε := by
        filter_upwards [(iterate_logPlus_rpow_le hq hl1).filter_mono tendsto_inv_nhdsGT_zero,
          self_mem_nhdsWithin] with ε hlog hε
        simpa [L, Real.inv_rpow hε.le] using hlog
      filter_upwards [hpow_le, self_mem_nhdsWithin] with ε hpow hε
      have hεl_pos : 0 < ε ^ l := Real.rpow_pos_of_pos hε l
      rw [iterExpLogScaling_of_pos p q β hε, iterExpLogScaling_of_pos p q α hεl_pos,
        inv_div_inv]
      have hexp_le : Nat.iterate Real.exp p (α * Nat.iterate logPlus q (ε ^ l)⁻¹) ≤
          Nat.iterate Real.exp p ((α * l) * L ε) := by
        rw [mul_assoc]
        exact monotone_iterate_exp p (mul_le_mul_of_nonneg_left hpow hα.le)
      exact div_le_div_of_nonneg_right hexp_le (iterate_exp_pos hp _).le
  have h2 : Filter.Tendsto
      (fun ε : ℝ ↦ iterExpLogScaling p q β ε / (iterExpLogScaling p q α ε) ^ l)
      (𝓝[>] 0) (𝓝 0) := by
    have hbase := (iterate_exp_rpow_div_tendsto_zero hp hα hl1 hαl).comp hL_tend
    refine hbase.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [iterExpLogScaling_of_pos p q β hε, iterExpLogScaling_of_pos p q α hε,
      Real.inv_rpow (iterate_exp_pos hp _).le, inv_div_inv]
    rfl
  exact ⟨l, hl1, h1, h2⟩

end ScalingExamples

end PaperLib.MeasureTheory
