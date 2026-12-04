module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Convex.ConvexSpace.NNReal
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Moments

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Multinomial Density Power Divergence, Score, and Sandwich Matrices

Finite-category multinomial density power divergence (DPD) family of Basu, Harris, Hjort, and
Jones (1998), its Kullback–Leibler and small-tuning limits, estimating score, bread and meat
information matrices, and Huber sandwich covariance:

1. **Multinomial DPD (`PaperLib.ProbabilityTheory.dpdLoss`)**: closed-form divergence
   $d_\beta(p, q)$ on `Convexity.StdSimplex ℝ≥0 ι`, matching `klDiv` at $\beta = 0$, converging
   continuously as $\beta \to 0^+$, and satisfying `dpdLoss_nonneg` and `dpdLoss_eq_zero_iff`.
2. **Score and sandwich matrices**: `dpdScore`, `hasFDerivAt_dpdLoss`, Fermat equation
   `dpdScore_eq_zero_of_isLocalMin`, `dpdBreadMatrix`, `dpdMeatMatrix` (congruent to the
   one-trial multinomial covariance via `dpdMeatMatrix_eq_cong_multinomialCov`), `dpdSandwichCov`,
   and the $\beta = 0$ Bartlett identity `dpdMeatMatrix_zero_eq_dpdBreadMatrix`.

## Main declarations

* `PaperLib.ProbabilityTheory.dpdLoss`, `PaperLib.ProbabilityTheory.dpdLoss_def`,
  `PaperLib.ProbabilityTheory.dpdLoss_zero`, `PaperLib.ProbabilityTheory.dpdLoss_of_ne_zero`,
  `PaperLib.ProbabilityTheory.dpdLoss_self`,
  `PaperLib.ProbabilityTheory.klDiv_categoricalMeasure_eq_ofReal_dpdLoss`,
  `PaperLib.ProbabilityTheory.tendsto_dpdLoss_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.dpdLoss_nonneg`,
  `PaperLib.ProbabilityTheory.dpdLoss_zero_eq_toReal_klDiv`,
  `PaperLib.ProbabilityTheory.dpdLoss_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.dpdLoss_eq_zero_of_pos`,
  `PaperLib.ProbabilityTheory.dpdLoss_pos_iff`.
* `PaperLib.ProbabilityTheory.dpdScore`, `PaperLib.ProbabilityTheory.dpdScore_apply`,
  `PaperLib.ProbabilityTheory.sum_col_eq_zero_of_hasFDerivAt_stdSimplex`,
  `PaperLib.ProbabilityTheory.hasFDerivAt_dpdLoss`,
  `PaperLib.ProbabilityTheory.dpdScore_eq_zero_of_isLocalMin`.
* `PaperLib.ProbabilityTheory.dpdBreadMatrix`,
  `PaperLib.ProbabilityTheory.posSemidef_dpdBreadMatrix`,
  `PaperLib.ProbabilityTheory.posDef_dpdBreadMatrix`,
  `PaperLib.ProbabilityTheory.dpdMeatMatrix`,
  `PaperLib.ProbabilityTheory.dpdMeatMatrix_eq_cong_multinomialCov`,
  `PaperLib.ProbabilityTheory.posSemidef_dpdMeatMatrix`,
  `PaperLib.ProbabilityTheory.dpdSandwichCov`,
  `PaperLib.ProbabilityTheory.posSemidef_dpdSandwichCov`,
  `PaperLib.ProbabilityTheory.dpdMeatMatrix_zero_eq_dpdBreadMatrix`,
  `PaperLib.ProbabilityTheory.dpdSandwichCov_zero_eq_inv_dpdBreadMatrix`.

## References

* A. Basu, I. R. Harris, N. L. Hjort, and M. C. Jones, *Robust and efficient estimation by
  minimising a density power divergence*, Biometrika 85 (1998), 549–559.
-/

public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability WithLp
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Multinomial Density Power Divergence, KL Bridge, and Definiteness -/

section DensityPowerDivergence

variable {ι : Type*} [Fintype ι]

/-- Multinomial density power divergence $d_\beta(p, q)$ of order `β : ℝ` on
`Convexity.StdSimplex ℝ≥0 ι`. -/
def dpdLoss (β : ℝ) (p q : StdSimplex ℝ≥0 ι) : ℝ :=
  if β = 0 then ∑ j, (p.weights j : ℝ) * Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))
  else ∑ j, ((q.weights j : ℝ) ^ (β + 1) -
    (1 + 1 / β) * (q.weights j : ℝ) ^ β * (p.weights j : ℝ) +
    (1 / β) * (p.weights j : ℝ) ^ (β + 1))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdLoss`. -/
theorem dpdLoss_def (β : ℝ) (p q : StdSimplex ℝ≥0 ι) :
    dpdLoss β p q = if β = 0 then
      ∑ j, (p.weights j : ℝ) * Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))
    else ∑ j, ((q.weights j : ℝ) ^ (β + 1) -
      (1 + 1 / β) * (q.weights j : ℝ) ^ β * (p.weights j : ℝ) +
      (1 / β) * (p.weights j : ℝ) ^ (β + 1)) := by rfl

/-- Explicit formula for `PaperLib.ProbabilityTheory.dpdLoss` at `β = 0`. -/
theorem dpdLoss_zero (p q : StdSimplex ℝ≥0 ι) :
    dpdLoss 0 p q = ∑ j, (p.weights j : ℝ) * Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) := by
  simp [dpdLoss_def]

/-- Explicit formula for `PaperLib.ProbabilityTheory.dpdLoss` when `β ≠ 0`. -/
theorem dpdLoss_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (p q : StdSimplex ℝ≥0 ι) :
    dpdLoss β p q = ∑ j, ((q.weights j : ℝ) ^ (β + 1) -
      (1 + 1 / β) * (q.weights j : ℝ) ^ β * (p.weights j : ℝ) +
      (1 / β) * (p.weights j : ℝ) ^ (β + 1)) := by simp [dpdLoss_def, hβ]

/-- Vanishing of `PaperLib.ProbabilityTheory.dpdLoss` on identical simplex points for every
`β : ℝ`. -/
@[simp, grind =]
theorem dpdLoss_self (β : ℝ) (p : StdSimplex ℝ≥0 ι) : dpdLoss β p p = 0 := by
  by_cases hβ : β = 0
  · subst hβ; rw [dpdLoss_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hp : (p.weights j : ℝ) = 0
    · simp [hp]
    · rw [div_self hp, Real.log_one, mul_zero]
  · rw [dpdLoss_of_ne_zero hβ]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hp : (p.weights j : ℝ) = 0
    · by_cases hβ1 : β + 1 = 0
      · simp [hp, eq_neg_of_add_eq_zero_left hβ1]
      · simp [hp, Real.zero_rpow hβ1]
    · have hp_pos : 0 < (p.weights j : ℝ) := lt_of_le_of_ne (p.weights j).coe_nonneg (Ne.symm hp)
      rw [Real.rpow_add hp_pos, Real.rpow_one]; ring

/-- At `β = 0`, `klDiv (categoricalMeasure p) (categoricalMeasure q)` equals
`ENNReal.ofReal (dpdLoss 0 p q)` for full-support `q`. -/
theorem klDiv_categoricalMeasure_eq_ofReal_dpdLoss [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p q : StdSimplex ℝ≥0 ι) (hq : ∀ j, 0 < q.weights j) :
    klDiv (categoricalMeasure p) (categoricalMeasure q) = ENNReal.ofReal (dpdLoss 0 p q) := by
  have hq_ne : ∀ j : ι, categoricalMeasure q {j} ≠ 0 := fun j ↦ by
    rw [categoricalMeasure_singleton]; exact_mod_cast (hq j).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq_ne, probReal_univ, probReal_univ,
    add_sub_cancel_right, dpdLoss_zero]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [categoricalMeasure_real_singleton, categoricalMeasure_real_singleton]

private lemma tendsto_rpow_sub_one_div_nhdsGT_zero {u : ℝ} (hu : 0 < u) :
    Tendsto (fun β : ℝ ↦ (u ^ β - 1) / β) (𝓝[>] 0) (𝓝 (Real.log u)) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ u ^ x) (Real.log u) 0 := by
    simpa only [Real.rpow_zero, one_mul] using (Real.hasStrictDerivAt_const_rpow hu 0).hasDerivAt
  refine (hderiv.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β _
  simp only [zero_add, Real.rpow_zero, smul_eq_mul, div_eq_inv_mul]

/-- **Continuous limit as `β → 0⁺`**: when `∀ j, 0 < q.weights j`, `dpdLoss β p q → dpdLoss 0 p q`
as `β → 0⁺`. -/
theorem tendsto_dpdLoss_nhdsGT_zero (p q : StdSimplex ℝ≥0 ι) (hq : ∀ j, 0 < q.weights j) :
    Tendsto (fun β : ℝ ↦ dpdLoss β p q) (𝓝[>] 0) (𝓝 (dpdLoss 0 p q)) := by
  have hsum_zero : ∑ j : ι, ((q.weights j : ℝ) - (p.weights j : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, StdSimplex.sum_coe_weights, StdSimplex.sum_coe_weights, sub_self]
  have hlim_sum : Tendsto (fun β : ℝ ↦ ∑ j : ι, ((q.weights j : ℝ) ^ (β + 1) -
        (1 + 1 / β) * (q.weights j : ℝ) ^ β * (p.weights j : ℝ) +
        (1 / β) * (p.weights j : ℝ) ^ (β + 1))) (𝓝[>] 0)
      (𝓝 (∑ j : ι, (((q.weights j : ℝ) - (p.weights j : ℝ)) +
        (p.weights j : ℝ) * Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))))) := by
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hq_pos : 0 < (q.weights j : ℝ) := hq j
    have hq1 : Tendsto (fun β : ℝ ↦ (q.weights j : ℝ) ^ (β + 1)) (𝓝[>] 0)
        (𝓝 ((q.weights j : ℝ) ^ (0 + 1 : ℝ))) :=
      (((Real.continuousAt_const_rpow hq_pos.ne').comp
        (continuousAt_id.add continuousAt_const)).tendsto).mono_left nhdsWithin_le_nhds
    rw [zero_add, Real.rpow_one] at hq1
    by_cases hp : (p.weights j : ℝ) = 0
    · have hconst : (fun β : ℝ ↦ (q.weights j : ℝ) ^ (β + 1) -
          (1 + 1 / β) * (q.weights j : ℝ) ^ β * (p.weights j : ℝ) +
          (1 / β) * (p.weights j : ℝ) ^ (β + 1)) =ᶠ[𝓝[>] 0]
          fun β ↦ (q.weights j : ℝ) ^ (β + 1) := by
        filter_upwards [self_mem_nhdsWithin] with β hβ
        simp [hp, Real.zero_rpow (by linarith [Set.mem_Ioi.mp hβ] : β + 1 ≠ 0)]
      simpa only [hp, sub_zero, zero_div, Real.log_zero, mul_zero, add_zero] using
        hq1.congr' hconst.symm
    · have hp_pos : 0 < (p.weights j : ℝ) := lt_of_le_of_ne (p.weights j).coe_nonneg (Ne.symm hp)
      have hqβ : Tendsto (fun β : ℝ ↦ (q.weights j : ℝ) ^ β) (𝓝[>] 0)
          (𝓝 ((q.weights j : ℝ) ^ (0 : ℝ))) :=
        ((Real.continuousAt_const_rpow hq_pos.ne').tendsto).mono_left nhdsWithin_le_nhds
      rw [Real.rpow_zero] at hqβ
      have hcomb := (hq1.sub (hqβ.mul_const (p.weights j : ℝ))).add
        ((tendsto_const_nhds (x := (p.weights j : ℝ))).mul
          ((tendsto_rpow_sub_one_div_nhdsGT_zero hp_pos).sub
            (tendsto_rpow_sub_one_div_nhdsGT_zero hq_pos)))
      rw [show ((q.weights j : ℝ) - 1 * (p.weights j : ℝ)) +
          (p.weights j : ℝ) * (Real.log (p.weights j : ℝ) - Real.log (q.weights j : ℝ)) =
          ((q.weights j : ℝ) - (p.weights j : ℝ)) +
            (p.weights j : ℝ) * Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) by
          rw [one_mul, Real.log_div hp_pos.ne' hq_pos.ne']] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with β hβ
      have hp_add : (p.weights j : ℝ) ^ (β + 1) = (p.weights j : ℝ) * (p.weights j : ℝ) ^ β := by
        rw [Real.rpow_add hp_pos, Real.rpow_one, mul_comm]
      rw [hp_add]; field_simp [ne_of_gt hβ]; ring
  rw [Finset.sum_add_distrib, hsum_zero, zero_add, ← dpdLoss_zero] at hlim_sum
  refine hlim_sum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact (dpdLoss_of_ne_zero (ne_of_gt hβ) p q).symm

private def dpdScalarTerm (β u v : ℝ) : ℝ :=
  v ^ (β + 1) - (1 + 1 / β) * v ^ β * u + (1 / β) * u ^ (β + 1)

private lemma dpdScalarTerm_self {β v : ℝ} (hβ : 0 < β) (hv : 0 ≤ v) :
    dpdScalarTerm β v v = 0 := by
  dsimp [dpdScalarTerm]
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp [Real.zero_rpow (by linarith : β + 1 ≠ 0)]
  · rw [Real.rpow_add hv_pos, Real.rpow_one]; ring

private lemma hasDerivAt_dpdScalarTerm {β v : ℝ} (hβ : 0 < β) (x : ℝ) :
    HasDerivAt (fun u ↦ dpdScalarTerm β u v) ((1 + 1 / β) * (x ^ β - v ^ β)) x := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ v ^ (β + 1)) 0 x := hasDerivAt_const x _
  have h2 : HasDerivAt (fun u ↦ (1 + 1 / β) * v ^ β * u) ((1 + 1 / β) * v ^ β * 1) x :=
    (hasDerivAt_id x).const_mul _
  have h3 : HasDerivAt (fun u ↦ (1 / β) * u ^ (β + 1))
      ((1 / β) * ((β + 1) * x ^ ((β + 1) - 1))) x :=
    (Real.hasDerivAt_rpow_const (x := x) (Or.inr (by linarith : 1 ≤ β + 1))).const_mul (1 / β)
  refine ((h1.sub h2).add h3).congr_deriv ?_
  rw [add_sub_cancel_right]; field_simp [hβ.ne']; ring

private lemma dpdScalarTerm_pos_of_ne {β u v : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hne : u ≠ v) : 0 < dpdScalarTerm β u v := by
  have hcont (a b : ℝ) : ContinuousOn (fun t ↦ dpdScalarTerm β t v) (Icc a b) :=
    fun t _ ↦ (hasDerivAt_dpdScalarTerm hβ t).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with huv | hvu
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ dpdScalarTerm β t v)
      (fun t ↦ (1 + 1 / β) * (t ^ β - v ^ β)) huv (hcont u v)
      fun t _ ↦ hasDerivAt_dpdScalarTerm hβ t
    have hneg : (1 + 1 / β) * (c ^ β - v ^ β) < 0 := mul_neg_of_pos_of_neg (by positivity)
      (sub_neg.mpr (Real.rpow_lt_rpow (lt_of_le_of_lt hu hc.1).le hc.2 hβ))
    rw [dpdScalarTerm_self hβ hv, zero_sub] at hslope
    linarith [(div_neg_iff.mp (hslope ▸ hneg)).elim
      (fun h ↦ absurd h.2 (not_lt_of_gt (sub_pos.mpr huv))) (fun h ↦ h.1)]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ dpdScalarTerm β t v)
      (fun t ↦ (1 + 1 / β) * (t ^ β - v ^ β)) hvu (hcont v u)
      fun t _ ↦ hasDerivAt_dpdScalarTerm hβ t
    rw [dpdScalarTerm_self hβ hv, sub_zero] at hslope
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hvu)).mp
      (hslope ▸ mul_pos (by positivity) (sub_pos.mpr (Real.rpow_lt_rpow hv hc.1 hβ)))

private lemma dpdScalarTerm_nonneg {β u v : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ dpdScalarTerm β u v :=
  if h : u = v then h ▸ (dpdScalarTerm_self hβ hv).ge
  else (dpdScalarTerm_pos_of_ne hβ hu hv h).le

private lemma dpdLoss_zero_eq_sum_klFun (p q : StdSimplex ℝ≥0 ι) (hq : ∀ j, 0 < q.weights j) :
    dpdLoss 0 p q = ∑ j, (q.weights j : ℝ) * klFun ((p.weights j : ℝ) / (q.weights j : ℝ)) := by
  have hsum_zero : ∑ j : ι, ((q.weights j : ℝ) - (p.weights j : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, StdSimplex.sum_coe_weights, StdSimplex.sum_coe_weights, sub_self]
  rw [dpdLoss_zero, ← add_zero (∑ j, _), ← hsum_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [klFun_apply]; field_simp [NNReal.coe_ne_zero.mpr (hq j).ne']; ring

/-- **Nonnegativity of multinomial DPD**: for `0 ≤ β` (requiring full support of `q` at `β = 0`),
`0 ≤ dpdLoss β p q`. -/
theorem dpdLoss_nonneg {β : ℝ} (hβ : 0 ≤ β) (p q : StdSimplex ℝ≥0 ι)
    (hq : β = 0 → ∀ j, 0 < q.weights j) : 0 ≤ dpdLoss β p q := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · rw [dpdLoss_zero_eq_sum_klFun p q (hq rfl)]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (q.weights j).coe_nonneg
      (klFun_nonneg (div_nonneg (p.weights j).coe_nonneg (q.weights j).coe_nonneg))
  · rw [dpdLoss_of_ne_zero hβ_pos.ne']
    exact Finset.sum_nonneg fun j _ ↦
      dpdScalarTerm_nonneg hβ_pos (p.weights j).coe_nonneg (q.weights j).coe_nonneg

/-- At `β = 0` with full-support `q`, `dpdLoss 0 p q` equals `(klDiv ...).toReal`. -/
theorem dpdLoss_zero_eq_toReal_klDiv [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p q : StdSimplex ℝ≥0 ι) (hq : ∀ j, 0 < q.weights j) :
    dpdLoss 0 p q = (klDiv (categoricalMeasure p) (categoricalMeasure q)).toReal := by
  rw [klDiv_categoricalMeasure_eq_ofReal_dpdLoss p q hq,
    ENNReal.toReal_ofReal (dpdLoss_nonneg le_rfl p q fun _ ↦ hq)]

/-- **Strict definiteness of multinomial DPD**: for `0 ≤ β` (with full support of `q` at `β = 0`),
`dpdLoss β p q = 0 ↔ p = q`. -/
theorem dpdLoss_eq_zero_iff {β : ℝ} (hβ : 0 ≤ β) (p q : StdSimplex ℝ≥0 ι)
    (hq : β = 0 → ∀ j, 0 < q.weights j) : dpdLoss β p q = 0 ↔ p = q := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hq0 := hq rfl
    rw [dpdLoss_zero_eq_sum_klFun p q hq0,
      Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (q.weights j).coe_nonneg
        (klFun_nonneg (div_nonneg (p.weights j).coe_nonneg (q.weights j).coe_nonneg))]
    refine ⟨fun h ↦ StdSimplex.ext (Finsupp.ext fun j ↦ NNReal.coe_injective ?_),
      fun h j _ ↦ ?_⟩
    · have hqj_pos : 0 < (q.weights j : ℝ) := hq0 j
      exact (div_eq_one_iff_eq hqj_pos.ne').mp
        ((klFun_eq_zero_iff (div_nonneg (p.weights j).coe_nonneg hqj_pos.le)).mp
          ((mul_eq_zero.mp (h j (Finset.mem_univ j))).resolve_left hqj_pos.ne'))
    · subst h; rw [div_self (NNReal.coe_ne_zero.mpr (hq0 j).ne'), klFun_one, mul_zero]
  · rw [dpdLoss_of_ne_zero hβ_pos.ne']
    change (∑ j, dpdScalarTerm β (p.weights j : ℝ) (q.weights j : ℝ)) = 0 ↔ p = q
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        dpdScalarTerm_nonneg hβ_pos (p.weights j).coe_nonneg (q.weights j).coe_nonneg]
    refine ⟨fun h ↦ StdSimplex.ext (Finsupp.ext fun j ↦ NNReal.coe_injective ?_),
      fun h ↦ by subst h; intro j _; exact dpdScalarTerm_self hβ_pos (p.weights j).coe_nonneg⟩
    by_contra hne
    exact (dpdScalarTerm_pos_of_ne hβ_pos (p.weights j).coe_nonneg
      (q.weights j).coe_nonneg hne).ne' (h j (Finset.mem_univ j))

/-- For strictly positive `0 < β`, `dpdLoss β p q = 0 ↔ p = q` unconditionally. -/
@[simp]
theorem dpdLoss_eq_zero_of_pos {β : ℝ} (hβ : 0 < β) (p q : StdSimplex ℝ≥0 ι) :
    dpdLoss β p q = 0 ↔ p = q := dpdLoss_eq_zero_iff hβ.le p q fun h ↦ absurd h hβ.ne'

/-- Strict positivity characterization of `PaperLib.ProbabilityTheory.dpdLoss` for `0 ≤ β`. -/
theorem dpdLoss_pos_iff {β : ℝ} (hβ : 0 ≤ β) (p q : StdSimplex ℝ≥0 ι)
    (hq : β = 0 → ∀ j, 0 < q.weights j) : 0 < dpdLoss β p q ↔ p ≠ q := by
  rw [← not_iff_not, not_lt, not_ne_iff, ← dpdLoss_eq_zero_iff hβ p q hq]
  exact ⟨fun hle ↦ le_antisymm hle (dpdLoss_nonneg hβ p q hq), fun heq ↦ heq.le⟩

end DensityPowerDivergence

/-! ### 2. DPD Score, Derivative, Sandwich Matrices, and Bartlett Identity -/

section ScoreAndSandwich

variable {ι I₀ : Type*}

/-- Multinomial DPD estimating score
$U_\beta(\theta; \hat{p}) = W^\top \mathrm{diag}(p_j^{\beta - 1}) (\hat{p} - p)$. -/
def dpdScore [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ)
    (p pHat : ι → ℝ) : EuclideanSpace ℝ I₀ :=
  (Wᵀ * Matrix.diagonal fun j ↦ (p j) ^ (β - 1)).toEuclideanLin (WithLp.toLp 2 (pHat - p))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdScore`. -/
theorem dpdScore_def [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ) (p pHat : ι → ℝ) :
    dpdScore β W p pHat =
      (Wᵀ * Matrix.diagonal fun j ↦ (p j) ^ (β - 1)).toEuclideanLin
        (WithLp.toLp 2 (pHat - p)) := by
  rfl

/-- Coordinatewise formula for `PaperLib.ProbabilityTheory.dpdScore`. -/
@[simp, grind =]
theorem dpdScore_apply [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ)
    (p pHat : ι → ℝ) (i : I₀) :
    dpdScore β W p pHat i = ∑ j, W j i * (p j) ^ (β - 1) * (pHat j - p j) := by
  rw [dpdScore_def, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.transpose_apply,
    Pi.sub_apply, mul_assoc]

/-- Evaluating `PaperLib.ProbabilityTheory.dpdScore` at `pHat = p` yields `0`. -/
@[simp, grind =]
theorem dpdScore_self [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ) (p : ι → ℝ) :
    dpdScore β W p p = 0 := by ext i; simp

/-- Evaluating `PaperLib.ProbabilityTheory.dpdScore` with zero Jacobian `W = 0` yields `0`. -/
@[simp]
theorem dpdScore_zero_matrix [Fintype ι] [DecidableEq ι] (β : ℝ) (p pHat : ι → ℝ) :
    dpdScore β (0 : Matrix ι I₀ ℝ) p pHat = 0 := by ext i; simp

/-- Every column of the Jacobian `W` of a simplex-valued map sums to `0`. -/
theorem sum_col_eq_zero_of_hasFDerivAt_stdSimplex [Fintype ι] [Fintype I₀] [DecidableEq I₀]
    {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι} {W : Matrix ι I₀ ℝ} {θ : EuclideanSpace ℝ I₀}
    (hpm : HasFDerivAt (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ))
      (LinearMap.toContinuousLinearMap W.toEuclideanLin) θ) (i : I₀) : ∑ j, W j i = 0 := by
  let S : EuclideanSpace ℝ ι →L[ℝ] ℝ := ∑ j : ι, EuclideanSpace.proj j
  have hcomp := S.hasFDerivAt.comp θ hpm
  have hconst : (fun x ↦ S (WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ))) = fun _ ↦ (1 : ℝ) := by
    ext x
    simp only [S, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, StdSimplex.sum_coe_weights]
  change HasFDerivAt (fun x ↦ S (WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ))) _ θ at hcomp
  rw [hconst] at hcomp
  have heval := congrArg (fun f : EuclideanSpace ℝ I₀ →L[ℝ] ℝ ↦ f (EuclideanSpace.single i 1))
    (hcomp.unique (hasFDerivAt_const (1 : ℝ) θ))
  simp only [S, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    PiLp.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    zero_apply] at heval
  exact (Finset.sum_congr rfl fun j _ ↦ by
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]).trans heval

/-- **Fréchet derivative of the multinomial DPD loss**: at any `θ` with strictly positive cell
weights and Jacobian `W`, `x ↦ dpdLoss β pHat (pm x)` has gradient
`-(β + 1) • dpdScore β W (pm θ) pHat`. -/
theorem hasFDerivAt_dpdLoss [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
    (β : ℝ) (pHat : StdSimplex ℝ≥0 ι)
    {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι} {W : Matrix ι I₀ ℝ} {θ : EuclideanSpace ℝ I₀}
    (hpm_pos : ∀ j, 0 < ((pm θ).weights j : ℝ))
    (hpm : HasFDerivAt (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ))
      (LinearMap.toContinuousLinearMap W.toEuclideanLin) θ) :
    HasFDerivAt (fun x ↦ dpdLoss β pHat (pm x))
      (innerSL ℝ (-(β + 1) • dpdScore β W (fun j ↦ (pm θ).weights j)
        (fun j ↦ pHat.weights j))) θ := by
  have hq (j : ι) : HasFDerivAt (fun x ↦ ((pm x).weights j : ℝ))
      ((EuclideanSpace.proj j).comp (LinearMap.toContinuousLinearMap W.toEuclideanLin)) θ := by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (EuclideanSpace.proj j).hasFDerivAt.comp θ hpm
  have hgrad_eval (c : ι → ℝ) :
      (∑ j : ι, c j • ((EuclideanSpace.proj j).comp
        (LinearMap.toContinuousLinearMap W.toEuclideanLin))) =
      innerSL ℝ (WithLp.toLp 2 fun i ↦ ∑ j : ι, W j i * c j) := by
    ext h
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, smul_eq_mul,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c j * (W j i * h i) = h i * (W j i * c j); ring
  by_cases hβ : β = 0
  · subst hβ
    have hterm (j : ι) : HasFDerivAt
        (fun x ↦ (pHat.weights j : ℝ) * Real.log ((pHat.weights j : ℝ) / ((pm x).weights j : ℝ)))
        ((-(pHat.weights j : ℝ) / ((pm θ).weights j : ℝ)) •
          ((EuclideanSpace.proj j).comp (LinearMap.toContinuousLinearMap W.toEuclideanLin))) θ := by
      by_cases hpj : (pHat.weights j : ℝ) = 0
      · simp only [hpj, zero_mul, neg_zero, zero_div, zero_smul]; exact hasFDerivAt_const (0 : ℝ) θ
      · have hqj_pos : 0 < ((pm θ).weights j : ℝ) := hpm_pos j
        have heq_ev : (fun x ↦ (pHat.weights j : ℝ) *
              Real.log ((pHat.weights j : ℝ) / ((pm x).weights j : ℝ))) =ᶠ[𝓝 θ]
            fun x ↦ (pHat.weights j : ℝ) * Real.log (pHat.weights j : ℝ) -
              (pHat.weights j : ℝ) * Real.log ((pm x).weights j : ℝ) := by
          filter_upwards [(hq j).continuousAt.eventually (lt_mem_nhds hqj_pos)] with x hx
          rw [Real.log_div hpj hx.ne', mul_sub]
        have hc : HasFDerivAt (fun _ : EuclideanSpace ℝ I₀ ↦
            (pHat.weights j : ℝ) * Real.log (pHat.weights j : ℝ))
            (0 : EuclideanSpace ℝ I₀ →L[ℝ] ℝ) θ := hasFDerivAt_const _ θ
        refine ((hc.sub (((hq j).log hqj_pos.ne').const_mul
          (pHat.weights j : ℝ))).congr_of_eventuallyEq heq_ev).congr_fderiv ?_
        rw [zero_sub, ← neg_smul]; ext h; simp only [smul_apply, smul_eq_mul]; ring
    have hsum : HasFDerivAt (fun x ↦ dpdLoss 0 pHat (pm x))
        (∑ j : ι, (-(pHat.weights j : ℝ) / ((pm θ).weights j : ℝ)) •
          ((EuclideanSpace.proj j).comp (LinearMap.toContinuousLinearMap W.toEuclideanLin))) θ := by
      simp_rw [dpdLoss_zero]; exact HasFDerivAt.fun_sum fun j _ ↦ hterm j
    refine hsum.congr_fderiv ?_; rw [hgrad_eval]; congr 1; ext i
    have hcol := sum_col_eq_zero_of_hasFDerivAt_stdSimplex hpm i
    simp only [PiLp.smul_apply, smul_eq_mul, dpdScore_apply, zero_add, zero_sub,
      Real.rpow_neg_one, Finset.mul_sum]
    rw [← add_zero (∑ j : ι, W j i * (-(pHat.weights j : ℝ) / ((pm θ).weights j : ℝ))), ← hcol,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [(hpm_pos j).ne']; ring
  · have hterm (j : ι) : HasFDerivAt
        (fun x ↦ ((pm x).weights j : ℝ) ^ (β + 1) -
          (1 + 1 / β) * ((pm x).weights j : ℝ) ^ β * (pHat.weights j : ℝ) +
          (1 / β) * (pHat.weights j : ℝ) ^ (β + 1))
        ((-(β + 1) * ((pm θ).weights j : ℝ) ^ (β - 1) *
          ((pHat.weights j : ℝ) - ((pm θ).weights j : ℝ))) •
          ((EuclideanSpace.proj j).comp (LinearMap.toContinuousLinearMap W.toEuclideanLin))) θ := by
      have hqj_pos : 0 < ((pm θ).weights j : ℝ) := hpm_pos j
      have hd1 := (hq j).rpow_const (Or.inl hqj_pos.ne') (p := β + 1)
      have hd2 := (((hq j).rpow_const (Or.inl hqj_pos.ne') (p := β)).const_mul
        (1 + 1 / β)).mul_const (pHat.weights j : ℝ)
      have hd3 : HasFDerivAt (fun _ : EuclideanSpace ℝ I₀ ↦
          (1 / β) * (pHat.weights j : ℝ) ^ (β + 1)) (0 : EuclideanSpace ℝ I₀ →L[ℝ] ℝ) θ :=
        hasFDerivAt_const _ θ
      refine ((hd1.sub hd2).add hd3).congr_fderiv ?_
      ext h; simp only [sub_apply, smul_apply, smul_eq_mul, add_sub_cancel_right, add_zero]
      have hpow : ((pm θ).weights j : ℝ) ^ β =
          ((pm θ).weights j : ℝ) ^ (β - 1) * ((pm θ).weights j : ℝ) := by
        rw [Real.rpow_sub hqj_pos, Real.rpow_one, div_mul_cancel₀ _ hqj_pos.ne']
      rw [hpow]; field_simp [hβ]; ring
    have hsum : HasFDerivAt (fun x ↦ dpdLoss β pHat (pm x))
        (∑ j : ι, (-(β + 1) * ((pm θ).weights j : ℝ) ^ (β - 1) *
          ((pHat.weights j : ℝ) - ((pm θ).weights j : ℝ))) •
          ((EuclideanSpace.proj j).comp (LinearMap.toContinuousLinearMap W.toEuclideanLin))) θ := by
      simp_rw [dpdLoss_of_ne_zero hβ]; exact HasFDerivAt.fun_sum fun j _ ↦ hterm j
    refine hsum.congr_fderiv ?_; rw [hgrad_eval]; congr 1; ext i
    simp only [PiLp.smul_apply, smul_eq_mul, dpdScore_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- **Fermat interior score equation for DPD minimizers**: for `0 ≤ β`, at any local minimizer
`θ` of `x ↦ dpdLoss β pHat (pm x)` with strictly positive `pm θ` and Jacobian `W`,
`dpdScore β W (pm θ) pHat = 0`. -/
theorem dpdScore_eq_zero_of_isLocalMin [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
    {β : ℝ} (hβ : 0 ≤ β) (pHat : StdSimplex ℝ≥0 ι)
    {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι} {W : Matrix ι I₀ ℝ} {θ : EuclideanSpace ℝ I₀}
    (hmin : IsLocalMin (fun x ↦ dpdLoss β pHat (pm x)) θ)
    (hpm_pos : ∀ j, 0 < ((pm θ).weights j : ℝ))
    (hpm : HasFDerivAt (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ))
      (LinearMap.toContinuousLinearMap W.toEuclideanLin) θ) :
    dpdScore β W (fun j ↦ (pm θ).weights j) (fun j ↦ pHat.weights j) = 0 := by
  have hf := hmin.hasFDerivAt_eq_zero (hasFDerivAt_dpdLoss β pHat hpm_pos hpm)
  have hinner := congrArg (fun f : EuclideanSpace ℝ I₀ →L[ℝ] ℝ ↦
    f (-(β + 1) • dpdScore β W (fun j ↦ (pm θ).weights j) (fun j ↦ pHat.weights j))) hf
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply,
    sq_eq_zero_iff, norm_eq_zero, smul_eq_zero] at hinner
  exact hinner.resolve_left (neg_ne_zero.mpr (by linarith))

/-- The DPD bread matrix $J_\beta = W^\top \mathrm{diag}(p_j^{\beta - 1}) W$. -/
def dpdBreadMatrix [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ) (p : ι → ℝ) :
    Matrix I₀ I₀ ℝ := Wᵀ * Matrix.diagonal (fun j ↦ (p j) ^ (β - 1)) * W

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdBreadMatrix`. -/
theorem dpdBreadMatrix_def [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ) (p : ι → ℝ) :
    dpdBreadMatrix β W p = Wᵀ * Matrix.diagonal (fun j ↦ (p j) ^ (β - 1)) * W := by rfl

/-- Entrywise formula for `PaperLib.ProbabilityTheory.dpdBreadMatrix`. -/
@[simp, grind =]
theorem dpdBreadMatrix_apply [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ)
    (p : ι → ℝ) (i k : I₀) :
    dpdBreadMatrix β W p i k = ∑ j, W j i * (p j) ^ (β - 1) * W j k := by
  rw [dpdBreadMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [Matrix.mul_diagonal]

/-- With zero Jacobian `W = 0`, `PaperLib.ProbabilityTheory.dpdBreadMatrix` vanishes. -/
@[simp]
theorem dpdBreadMatrix_zero_matrix [Fintype ι] [DecidableEq ι] (β : ℝ) (p : ι → ℝ) :
    dpdBreadMatrix β (0 : Matrix ι I₀ ℝ) p = 0 := by ext i k; simp

/-- The DPD bread matrix is symmetric. -/
theorem isSymm_dpdBreadMatrix [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ) (p : ι → ℝ) :
    (dpdBreadMatrix β W p).IsSymm := by
  ext i k; simp only [Matrix.transpose_apply, dpdBreadMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- The DPD bread matrix is Hermitian. -/
theorem isHermitian_dpdBreadMatrix [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ)
    (p : ι → ℝ) : (dpdBreadMatrix β W p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_dpdBreadMatrix β W p)

/-- The DPD bread matrix is positive semidefinite whenever `∀ j, 0 ≤ p j`. -/
theorem posSemidef_dpdBreadMatrix [Fintype ι] [DecidableEq ι]
    (β : ℝ) (W : Matrix ι I₀ ℝ) {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) :
    (dpdBreadMatrix β W p).PosSemidef := by
  have hdiag : (Matrix.diagonal fun j ↦ (p j) ^ (β - 1)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ Real.rpow_nonneg (hp j) _
  rw [dpdBreadMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hdiag.conjTranspose_mul_mul_same W

/-- The DPD bread matrix is positive definite when `∀ j, 0 < p j` and `W.mulVec` is injective. -/
theorem posDef_dpdBreadMatrix [Fintype ι] [DecidableEq ι] [Fintype I₀]
    (β : ℝ) (W : Matrix ι I₀ ℝ) {p : ι → ℝ} (hp : ∀ j, 0 < p j)
    (hW : Function.Injective W.mulVec) : (dpdBreadMatrix β W p).PosDef := by
  have hdiag : (Matrix.diagonal fun j ↦ (p j) ^ (β - 1)).PosDef :=
    Matrix.PosDef.diagonal fun j ↦ Real.rpow_pos_of_pos (hp j) _
  rw [dpdBreadMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.conjTranspose_mul_mul_same hW

/-- The DPD meat matrix
$K_\beta = W^\top (\mathrm{diag}(p_j^{2\beta - 1}) - p^\beta (p^\beta)^\top) W$. -/
def dpdMeatMatrix [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ) (p : ι → ℝ) :
    Matrix I₀ I₀ ℝ :=
  Wᵀ * (Matrix.diagonal (fun j ↦ (p j) ^ (2 * β - 1)) -
    Matrix.vecMulVec (fun j ↦ (p j) ^ β) (fun j ↦ (p j) ^ β)) * W

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdMeatMatrix`. -/
theorem dpdMeatMatrix_def [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ) (p : ι → ℝ) :
    dpdMeatMatrix β W p = Wᵀ * (Matrix.diagonal (fun j ↦ (p j) ^ (2 * β - 1)) -
      Matrix.vecMulVec (fun j ↦ (p j) ^ β) (fun j ↦ (p j) ^ β)) * W := by rfl

/-- Entrywise formula for `PaperLib.ProbabilityTheory.dpdMeatMatrix`. -/
@[simp, grind =]
theorem dpdMeatMatrix_apply [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ)
    (p : ι → ℝ) (i k : I₀) :
    dpdMeatMatrix β W p i k = (∑ j, W j i * (p j) ^ (2 * β - 1) * W j k) -
      (∑ j, W j i * (p j) ^ β) * (∑ l, W l k * (p l) ^ β) := by
  rw [dpdMeatMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [Matrix.mul_diagonal]
  · simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring

/-- With zero Jacobian `W = 0`, `PaperLib.ProbabilityTheory.dpdMeatMatrix` vanishes. -/
@[simp]
theorem dpdMeatMatrix_zero_matrix [Fintype ι] [DecidableEq ι] (β : ℝ) (p : ι → ℝ) :
    dpdMeatMatrix β (0 : Matrix ι I₀ ℝ) p = 0 := by ext i k; simp

/-- The DPD meat matrix is symmetric. -/
theorem isSymm_dpdMeatMatrix [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ) (p : ι → ℝ) :
    (dpdMeatMatrix β W p).IsSymm := by
  ext i k; simp only [Matrix.transpose_apply, dpdMeatMatrix_apply]
  congr 1; · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  ring

/-- The DPD meat matrix is Hermitian. -/
theorem isHermitian_dpdMeatMatrix [Fintype ι] [DecidableEq ι] (β : ℝ) (W : Matrix ι I₀ ℝ)
    (p : ι → ℝ) : (dpdMeatMatrix β W p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_dpdMeatMatrix β W p)

/-- Congruence identity relating `PaperLib.ProbabilityTheory.dpdMeatMatrix` to the one-trial
multinomial covariance matrix. -/
theorem dpdMeatMatrix_eq_cong_multinomialCov [Fintype ι] [DecidableEq ι]
    (β : ℝ) (W : Matrix ι I₀ ℝ) (p : StdSimplex ℝ≥0 ι) (hp : ∀ j, 0 < (p.weights j : ℝ)) :
    dpdMeatMatrix β W (fun j ↦ (p.weights j : ℝ)) =
      (Wᵀ * Matrix.diagonal fun j ↦ (p.weights j : ℝ) ^ (β - 1)) *
        TauCeti.covMatrix ((multinomialMeasure 1 p).map multinomialToEuclidean) *
        (Wᵀ * Matrix.diagonal fun j ↦ (p.weights j : ℝ) ^ (β - 1))ᵀ := by
  rw [covMatrix_map_multinomialToEuclidean_multinomialMeasure 1 p, Nat.cast_one, one_smul]
  have hdiag :
      Matrix.diagonal (fun j ↦ (p.weights j : ℝ) ^ (β - 1)) *
        (Matrix.diagonal (fun j ↦ (p.weights j : ℝ)) -
          Matrix.vecMulVec (fun j ↦ (p.weights j : ℝ)) (fun j ↦ (p.weights j : ℝ))) *
        Matrix.diagonal (fun j ↦ (p.weights j : ℝ) ^ (β - 1)) =
      Matrix.diagonal (fun j ↦ (p.weights j : ℝ) ^ (2 * β - 1)) -
        Matrix.vecMulVec (fun j ↦ (p.weights j : ℝ) ^ β) (fun j ↦ (p.weights j : ℝ) ^ β) := by
    ext j k
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.sub_apply]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.vecMulVec_apply]
    have hp_mul (t : ι) :
        (p.weights t : ℝ) ^ (β - 1) * (p.weights t : ℝ) = (p.weights t : ℝ) ^ β := by
      rw [Real.rpow_sub (hp t), Real.rpow_one, div_mul_cancel₀ _ (hp t).ne']
    congr 1
    · by_cases hjk : j = k
      · subst hjk; simp only [Matrix.diagonal_apply_eq]
        rw [hp_mul j, ← Real.rpow_add (hp j)]; congr 1; ring
      · simp [Matrix.diagonal_apply_ne _ hjk]
    · calc (p.weights j : ℝ) ^ (β - 1) * ((p.weights j : ℝ) * (p.weights k : ℝ)) *
            (p.weights k : ℝ) ^ (β - 1)
          = ((p.weights j : ℝ) ^ (β - 1) * (p.weights j : ℝ)) *
            ((p.weights k : ℝ) ^ (β - 1) * (p.weights k : ℝ)) := by ring
        _ = (p.weights j : ℝ) ^ β * (p.weights k : ℝ) ^ β := by rw [hp_mul j, hp_mul k]
  have htr : (Wᵀ * Matrix.diagonal fun j ↦ (p.weights j : ℝ) ^ (β - 1))ᵀ =
      Matrix.diagonal (fun j ↦ (p.weights j : ℝ) ^ (β - 1)) * W := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose]
  rw [dpdMeatMatrix_def, ← hdiag, htr]; simp only [Matrix.mul_assoc]; congr!

/-- The DPD meat matrix is positive semidefinite whenever `∀ j, 0 < p j` and `∑ j, p j = 1`. -/
theorem posSemidef_dpdMeatMatrix [Fintype ι] [DecidableEq ι] [Finite I₀]
    (β : ℝ) (W : Matrix ι I₀ ℝ) {p : ι → ℝ} (hp : ∀ j, 0 < p j) (hsum : ∑ j, p j = 1) :
    (dpdMeatMatrix β W p).PosSemidef := by
  have : Fintype I₀ := Fintype.ofFinite I₀
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_dpdMeatMatrix β W p)
    fun x ↦ ?_
  let v : ι → ℝ := W *ᵥ x
  have hquad : star x ⬝ᵥ (dpdMeatMatrix β W p) *ᵥ x =
      (∑ j, p j ^ (2 * β - 1) * v j ^ 2) - (∑ j, p j ^ β * v j) ^ 2 := by
    have hmul : star x ⬝ᵥ (dpdMeatMatrix β W p) *ᵥ x =
        v ⬝ᵥ (Matrix.diagonal (fun j ↦ p j ^ (2 * β - 1)) -
          Matrix.vecMulVec (fun j ↦ p j ^ β) (fun j ↦ p j ^ β)) *ᵥ v := by
      rw [dpdMeatMatrix_def, star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    rw [hmul, Matrix.sub_mulVec, dotProduct_sub]
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
    · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hquad, sub_nonneg]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun j ↦ p j ^ (β - 1 / 2) * v j) (fun j ↦ p j ^ (1 / 2 : ℝ))
  have hlhs : (∑ j : ι, (p j ^ (β - 1 / 2) * v j) * p j ^ (1 / 2 : ℝ)) =
      ∑ j : ι, p j ^ β * v j := Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_right_comm, ← Real.rpow_add (hp j)]; congr 2; ring
  have hrhs1 : (∑ j : ι, (p j ^ (β - 1 / 2) * v j) ^ 2) =
      ∑ j : ι, p j ^ (2 * β - 1) * v j ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_pow, ← Real.rpow_natCast (p j ^ (β - 1 / 2)) 2, ← Real.rpow_mul (hp j).le]
    congr 2; norm_num; ring
  have hrhs2 : (∑ j : ι, (p j ^ (1 / 2 : ℝ)) ^ 2) = 1 := by
    calc ∑ j : ι, (p j ^ (1 / 2 : ℝ)) ^ 2 = ∑ j : ι, p j := Finset.sum_congr rfl fun j _ ↦ by
          rw [← Real.rpow_natCast (p j ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (hp j).le]; norm_num
      _ = 1 := hsum
  rw [hlhs, hrhs1, hrhs2, mul_one] at hcs; exact hcs

/-- The DPD Huber sandwich asymptotic covariance matrix $J_\beta^{-1} K_\beta J_\beta^{-1}$. -/
def dpdSandwichCov [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
    (β : ℝ) (W : Matrix ι I₀ ℝ) (p : ι → ℝ) : Matrix I₀ I₀ ℝ :=
  (dpdBreadMatrix β W p)⁻¹ * dpdMeatMatrix β W p * (dpdBreadMatrix β W p)⁻¹

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdSandwichCov`. -/
theorem dpdSandwichCov_def [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
    (β : ℝ) (W : Matrix ι I₀ ℝ) (p : ι → ℝ) :
    dpdSandwichCov β W p =
      (dpdBreadMatrix β W p)⁻¹ * dpdMeatMatrix β W p * (dpdBreadMatrix β W p)⁻¹ := by rfl

/-- The DPD sandwich covariance matrix is symmetric. -/
theorem isSymm_dpdSandwichCov [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
    (β : ℝ) (W : Matrix ι I₀ ℝ) (p : ι → ℝ) : (dpdSandwichCov β W p).IsSymm := by
  have hJinv_symm : (dpdBreadMatrix β W p)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_dpdBreadMatrix β W p).eq]
  rw [dpdSandwichCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    hJinv_symm.eq, (isSymm_dpdMeatMatrix β W p).eq, Matrix.mul_assoc]

/-- The DPD sandwich covariance matrix is Hermitian. -/
theorem isHermitian_dpdSandwichCov [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
    (β : ℝ) (W : Matrix ι I₀ ℝ) (p : ι → ℝ) : (dpdSandwichCov β W p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_dpdSandwichCov β W p)

/-- The DPD sandwich covariance matrix is positive semidefinite when `∀ j, 0 < p j` and
`∑ j, p j = 1`. -/
theorem posSemidef_dpdSandwichCov [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
    (β : ℝ) (W : Matrix ι I₀ ℝ) {p : ι → ℝ} (hp : ∀ j, 0 < p j) (hsum : ∑ j, p j = 1) :
    (dpdSandwichCov β W p).PosSemidef := by
  have hJinv_symm : (dpdBreadMatrix β W p)⁻¹ᵀ = (dpdBreadMatrix β W p)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_dpdBreadMatrix β W p).eq]
  rw [dpdSandwichCov_def]; nth_rw 2 [← hJinv_symm]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_dpdMeatMatrix β W hp hsum).mul_mul_conjTranspose_same (dpdBreadMatrix β W p)⁻¹

/-- **Bartlett information identity at `β = 0`**: when every column of `W` sums to `0`,
`dpdMeatMatrix 0 W p = dpdBreadMatrix 0 W p`. -/
theorem dpdMeatMatrix_zero_eq_dpdBreadMatrix [Fintype ι] [DecidableEq ι]
    (W : Matrix ι I₀ ℝ) {p : ι → ℝ} (hW : ∀ i, ∑ j, W j i = 0) :
    dpdMeatMatrix 0 W p = dpdBreadMatrix 0 W p := by
  ext i k; simp only [dpdMeatMatrix_apply, dpdBreadMatrix_apply, mul_zero, zero_sub,
    Real.rpow_zero, mul_one, hW i, hW k, sub_zero]

/-- **Fisher inverse-information collapse at `β = 0`**: when every column of `W` sums to `0` and
`dpdBreadMatrix 0 W p` is positive definite, `dpdSandwichCov 0 W p = (dpdBreadMatrix 0 W p)⁻¹`. -/
theorem dpdSandwichCov_zero_eq_inv_dpdBreadMatrix [Fintype ι] [DecidableEq ι]
    [Fintype I₀] [DecidableEq I₀] (W : Matrix ι I₀ ℝ) {p : ι → ℝ}
    (hW : ∀ i, ∑ j, W j i = 0) (hBread : (dpdBreadMatrix 0 W p).PosDef) :
    dpdSandwichCov 0 W p = (dpdBreadMatrix 0 W p)⁻¹ := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hBread.isUnit
  rw [dpdSandwichCov_def, dpdMeatMatrix_zero_eq_dpdBreadMatrix W hW,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

end ScoreAndSandwich

end PaperLib.ProbabilityTheory
