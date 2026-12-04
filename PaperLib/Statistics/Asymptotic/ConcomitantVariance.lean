module

public import PaperLib.MeasureTheory.Measure.StieltjesCalculus
public import PaperLib.Probability.Copula.Measure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Probability.Cdf

/-!
# Influence Function and Asymptotic Variance Equivalence for Concomitant L-Statistics

Given a Borel probability measure $\nu$ on $\mathbb{R}$ with atomless cumulative distribution
function $F(x) = \nu((-\infty, x])$, a $C^1([0, 1])$ weight function $J$, and a right-continuous
locally bounded-variation regression function $\alpha \in L^2(\nu)$ satisfying
$\int_{-\infty}^{\infty} \sqrt{F(x)(1 - F(x))}\,|d\alpha(x)| < \infty$ in the improper
Lebesgue–Stieltjes sense (`ImproperStieltjesIntegrable`), this file defines the first-order
Hoeffding–Sandström influence function
$$\psi_1(z) = J(F(z))\alpha(z) - \int J(F(x))\alpha(x)\,d\nu(x) +
  \int \bigl(\mathbf{1}_{z \le x} - F(x)\bigr) J'(F(x))\alpha(x)\,d\nu(x)$$
and proves unconditionally under standard Lean axioms that Sandström's double improper
Lebesgue–Stieltjes variance $\sigma_{11}^2$ coincides with $\mathrm{Var}_\nu(\psi_1)$.

## Main declarations

- `ProbabilityTheory.exists_c1_extension_Icc01`: every function differentiable on `[0, 1]` with
  continuous `deriv` on `[0, 1]` admits a globally $C^1(\mathbb{R})$ extension agreeing with `J`
  and `deriv J` on `[0, 1]`.
- `ProbabilityTheory.sandstromInfluence`: the centered influence function $\psi_1$.
- `ProbabilityTheory.memLp_two_sandstromInfluence` and
  `ProbabilityTheory.integral_sandstromInfluence`: $\psi_1 \in L^2(\nu)$ with
  $\mathbb{E}_\nu[\psi_1] = 0$.
- `ProbabilityTheory.improperStieltjesIntegral_inner_cov_cdf_eq`: explicit Stieltjes evaluation of
  the inner covariance integral
  $\int_{-\infty}^\infty (\min(F(x), F(z)) - F(x) F(z)) J(F(x)) J(F(z))\,d\alpha(x)
  = -J(F(z)) \int_{(-\infty, z]} \psi_1(x)\,d\nu(x)$.
- `ProbabilityTheory.sandstromConcomitantVar11_eq_variance`: outer integration by parts and Fubini
  identity establishing $\sigma_{11}^2 = \mathrm{Var}_\nu(\psi_1)$.
- `ProbabilityTheory.sandstromInfluence_witness`: explicit evaluation on `unitUniformMeasure`
  with $J(u) = u$ and $\alpha(x) = x$, yielding $\sigma_{11}^2 = 1/45$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Global $C^1(\mathbb{R})$ Extension from $[0, 1]$ -/

private lemma hasDerivWithinAt_Ici_zero_of_continuousOn_deriv {J : ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1)) :
    HasDerivWithinAt J (deriv J 0) (Ici 0) 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hJ_deriv 0 (left_mem_Icc.mpr zero_le_one)) ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun u hu_dist hu_mem ↦ ?_⟩
  have hu_pos : 0 < u := hu_mem.1
  have hu_lt1 : u < 1 := by
    have : |u - 0| < min δ 1 := by simpa [Real.dist_eq] using hu_dist
    linarith [min_le_right δ 1, (abs_lt.mp this).2]
  have hsub : Icc 0 u ⊆ Icc 0 1 := Icc_subset_Icc_right hu_lt1.le
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope J (deriv J) hu_pos
    (hJ_diff.continuousOn.mono hsub) fun x hx ↦
    (((hJ_diff.mono hsub) x (Ioo_subset_Icc_self hx)).differentiableAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  have hc_mem : c ∈ Icc 0 1 := ⟨hc.1.le, hc.2.le.trans hu_lt1.le⟩
  have hc_dist : dist c 0 < δ := by
    have : |u - 0| < min δ 1 := by simpa [Real.dist_eq] using hu_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    linarith [hc.2, (abs_lt.mp this).2, min_le_left δ 1]
  simpa [slope, vsub_eq_sub, sub_zero, smul_eq_mul, inv_mul_eq_div, hc_eq] using
    hδ hc_mem hc_dist

private lemma hasDerivWithinAt_Iic_one_of_continuousOn_deriv {J : ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1)) :
    HasDerivWithinAt J (deriv J 1) (Iic 1) 1 := by
  rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hJ_deriv 1 (right_mem_Icc.mpr zero_le_one)) ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun u hu_dist hu_mem ↦ ?_⟩
  have hu_lt1 : u < 1 := hu_mem.1
  have hu_pos : 0 < u := by
    have : |u - 1| < min δ 1 := by simpa [Real.dist_eq] using hu_dist
    linarith [min_le_right δ 1, (abs_lt.mp this).1]
  have hsub : Icc u 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hu_pos.le
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope J (deriv J) hu_lt1
    (hJ_diff.continuousOn.mono hsub) fun x hx ↦
    (((hJ_diff.mono hsub) x (Ioo_subset_Icc_self hx)).differentiableAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  have hc_mem : c ∈ Icc 0 1 := ⟨hu_pos.le.trans hc.1.le, hc.2.le⟩
  have hc_dist : dist c 1 < δ := by
    have : |u - 1| < min δ 1 := by simpa [Real.dist_eq] using hu_dist
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
    linarith [hc.1, (abs_lt.mp this).1, min_le_left δ 1]
  have hslope_eq : slope J 1 u = deriv J c := by
    rw [slope_def_field, ← neg_div_neg_eq (J u - J 1) (u - 1), neg_sub, neg_sub, hc_eq]
  rw [hslope_eq]
  exact hδ hc_mem hc_dist

/-- **Smooth $C^1(\mathbb{R})$ affine-tail extension from $[0, 1]$**: every function `J : ℝ → ℝ`
differentiable on `[0, 1]` with continuous `deriv J` on `[0, 1]` admits a globally $C^1$
function `J' : ℝ → ℝ` agreeing with `J` and `deriv J` on `[0, 1]`. -/
theorem exists_c1_extension_Icc01 {J : ℝ → ℝ} (hJ_diff : DifferentiableOn ℝ J (Icc 0 1))
    (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1)) :
    ∃ J' : ℝ → ℝ, Differentiable ℝ J' ∧ Continuous (deriv J') ∧
      (∀ u ∈ Icc 0 1, J' u = J u) ∧ (∀ u ∈ Icc 0 1, deriv J' u = deriv J u) := by
  let J' : ℝ → ℝ := fun u ↦
    if u < 0 then J 0 + u * deriv J 0
    else if u ≤ 1 then J u
    else J 1 + (u - 1) * deriv J 1
  have hJ'_eq : ∀ u ∈ Icc 0 1, J' u = J u := fun u hu ↦ by
    dsimp only [J']
    rw [ite_eq_right (not_lt.mpr hu.1), ite_eq_left hu.2]
  have hJ'_le0 : ∀ u ≤ 0, J' u = J 0 + u * deriv J 0 := fun u hu ↦ by
    rcases lt_or_eq_of_le hu with hlt | rfl
    · dsimp only [J']; exact ite_eq_left hlt
    · simp [J']
  have hJ'_ge1 : ∀ u, 1 ≤ u → J' u = J 1 + (u - 1) * deriv J 1 := fun u hu ↦ by
    rcases lt_or_eq_of_le hu with hlt | rfl
    · dsimp only [J']
      rw [ite_eq_right (not_lt.mpr (zero_le_one.trans hu)), ite_eq_right (not_le.mpr hlt)]
    · simp [J']
  have hderiv_lin0 (u : ℝ) :
      HasDerivAt (fun t : ℝ ↦ J 0 + t * deriv J 0) (deriv J 0) u :=
    ((hasDerivAt_const u (J 0)).add ((hasDerivAt_id u).mul_const (deriv J 0))).congr_deriv
      (by simp)
  have hderiv_lin1 (u : ℝ) :
      HasDerivAt (fun t : ℝ ↦ J 1 + (t - 1) * deriv J 1) (deriv J 1) u :=
    ((hasDerivAt_const u (J 1)).add
      (((hasDerivAt_id u).sub_const 1).mul_const (deriv J 1))).congr_deriv (by simp)
  have hhas : ∀ u : ℝ, HasDerivAt J' (deriv J (projIcc 0 1 zero_le_one u : ℝ)) u := fun u ↦ by
    rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
    · rw [projIcc_of_le_left zero_le_one hlt0.le]
      exact (hderiv_lin0 u).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hlt0) fun t ht ↦ hJ'_le0 t (mem_Iio.mp ht).le)
    · rw [projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)]
      have hleft : HasDerivWithinAt J' (deriv J 0) (Iic 0) 0 :=
        (hderiv_lin0 0).hasDerivWithinAt.congr (fun t ht ↦ hJ'_le0 t ht) (hJ'_le0 0 le_rfl)
      have hright_J : HasDerivWithinAt J (deriv J 0) (Ioo 0 1) 0 :=
        ((hasDerivWithinAt_Ioi_iff_Ici.mpr
          (hasDerivWithinAt_Ici_zero_of_continuousOn_deriv hJ_diff hJ_deriv)).mono
          Ioo_subset_Ioi_self)
      have hright_Ioo : HasDerivWithinAt J' (deriv J 0) (Ioo 0 1) 0 :=
        hright_J.congr (fun t ht ↦ hJ'_eq t (Ioo_subset_Icc_self ht))
          (hJ'_eq 0 (left_mem_Icc.mpr zero_le_one))
      have hright : HasDerivWithinAt J' (deriv J 0) (Ici 0) 0 := by
        rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope]
        have hs1 : Ioo (0 : ℝ) 1 \ {0} = Ioo 0 1 :=
          Set.sdiff_singleton_eq_self fun h ↦ lt_irrefl _ h.1
        have hs2 : Ioi (0 : ℝ) \ {0} = Ioi 0 := Set.sdiff_singleton_eq_self (lt_irrefl _)
        have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hright_Ioo
        rw [hs1] at hslope
        rw [hs2, ← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
        exact hslope
      exact hasDerivWithinAt_univ.mp (Iic_union_Ici (a := (0 : ℝ)) ▸ hleft.union hright)
    · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
      · rw [projIcc_of_mem zero_le_one ⟨hgt0.le, hlt1.le⟩]
        have hJ_at : HasDerivAt J (deriv J u) u :=
          (((hJ_diff.mono Ioo_subset_Icc_self) u ⟨hgt0, hlt1⟩).differentiableAt
            (Ioo_mem_nhds hgt0 hlt1)).hasDerivAt
        exact hJ_at.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hgt0 hlt1) fun t ht ↦
          hJ'_eq t (Ioo_subset_Icc_self ht))
      · rw [projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)]
        have hleft_J : HasDerivWithinAt J (deriv J 1) (Ioo 0 1) 1 :=
          ((hasDerivWithinAt_Iio_iff_Iic.mpr
            (hasDerivWithinAt_Iic_one_of_continuousOn_deriv hJ_diff hJ_deriv)).mono
            Ioo_subset_Iio_self)
        have hleft_Ioo : HasDerivWithinAt J' (deriv J 1) (Ioo 0 1) 1 :=
          hleft_J.congr (fun t ht ↦ hJ'_eq t (Ioo_subset_Icc_self ht))
            (hJ'_eq 1 (right_mem_Icc.mpr zero_le_one))
        have hleft : HasDerivWithinAt J' (deriv J 1) (Iic 1) 1 := by
          rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope]
          have hs1 : Ioo (0 : ℝ) 1 \ {1} = Ioo 0 1 :=
            Set.sdiff_singleton_eq_self fun h ↦ lt_irrefl _ h.2
          have hs2 : Iio (1 : ℝ) \ {1} = Iio 1 := Set.sdiff_singleton_eq_self (lt_irrefl _)
          have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hleft_Ioo
          rw [hs1] at hslope
          rw [hs2, ← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
          exact hslope
        have hright : HasDerivWithinAt J' (deriv J 1) (Ici 1) 1 :=
          (hderiv_lin1 1).hasDerivWithinAt.congr (fun t ht ↦ hJ'_ge1 t ht) (hJ'_ge1 1 le_rfl)
        exact hasDerivWithinAt_univ.mp (Iic_union_Ici (a := (1 : ℝ)) ▸ hleft.union hright)
      · rw [projIcc_of_right_le zero_le_one hgt1.le]
        exact (hderiv_lin1 u).congr_of_eventuallyEq
          (eventually_of_mem (Ioi_mem_nhds hgt1) fun t ht ↦ hJ'_ge1 t (mem_Ioi.mp ht).le)
  have hderiv_eq : deriv J' = fun u ↦ deriv J (projIcc 0 1 zero_le_one u : ℝ) :=
    funext fun u ↦ (hhas u).deriv
  have hcont_deriv : Continuous (deriv J') := by
    rw [hderiv_eq]
    exact hJ_deriv.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (a := 0)
      (b := 1))) fun u ↦ (projIcc 0 1 zero_le_one u).property
  refine ⟨J', fun u ↦ (hhas u).differentiableAt, hcont_deriv, hJ'_eq, fun u hu ↦ ?_⟩
  simp only [hderiv_eq, projIcc_of_mem zero_le_one hu]

/-! ### 2. Sandström Influence Function, $L^2(\nu)$ Regularity, and Zero Mean -/

/-- The first-order Hoeffding–Sandström influence function of a concomitant $L$-statistic with
weight $J$, conditional regression $\alpha$, and marginal CDF $F = \mathrm{cdf}\,\nu$:
$$\psi_1(z) = J(F(z))\,\alpha(z) - \int J(F(x))\,\alpha(x)\,d\nu(x) +
  \int \bigl(\mathbf{1}_{z \le x} - F(x)\bigr)\,J'(F(x))\,\alpha(x)\,d\nu(x).$$ -/
@[expose] def sandstromInfluence (ν : Measure ℝ) (J α : ℝ → ℝ) (z : ℝ) : ℝ :=
  let F : ℝ → ℝ := cdf ν
  J (F z) * α z - ∫ x, J (F x) * α x ∂ν +
    ∫ x, ((if z ≤ x then (1 : ℝ) else 0) - F x) * deriv J (F x) * α x ∂ν

theorem sandstromInfluence_def (ν : Measure ℝ) (J α : ℝ → ℝ) (z : ℝ) :
    sandstromInfluence ν J α z =
      let F : ℝ → ℝ := cdf ν
      J (F z) * α z - ∫ x, J (F x) * α x ∂ν +
        ∫ x, ((if z ≤ x then (1 : ℝ) else 0) - F x) * deriv J (F x) * α x ∂ν := rfl

private lemma stieltjesOfMonotoneContinuous_cdf_measure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    (stieltjesOfMonotoneContinuous (cdf ν) (cdf ν).mono
      (Measure.continuous_cdf_of_noAtoms ν)).measure = ν := by
  let sm := stieltjesOfMonotoneContinuous (cdf ν) (cdf ν).mono
    (Measure.continuous_cdf_of_noAtoms ν)
  change sm.measure = ν
  refine Measure.ext_of_Ioc' sm.measure ν (fun a b _ ↦ ?_) fun a b hab ↦ ?_
  · rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
  · rw [StieltjesFunction.measure_Ioc, stieltjesOfMonotoneContinuous_apply,
      stieltjesOfMonotoneContinuous_apply, ← Measure.measureReal_Ioc_eq_cdf_sub ν hab.le,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]

private lemma memLp_two_mul_comp_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {φ α : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hα : MemLp α 2 ν) :
    MemLp (fun x ↦ φ (cdf ν x) * α x) 2 ν := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hC_nn : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hcont_F : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
  have hcont_comp : Continuous (fun x ↦ φ (cdf ν x)) :=
    hφ.comp_continuous hcont_F fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩
  have hasm : AEStronglyMeasurable (fun x ↦ φ (cdf ν x) * α x) ν :=
    hcont_comp.aestronglyMeasurable.mul hα.aestronglyMeasurable
  refine (hα.const_mul C).mono hasm (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC_nn]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using (hC (cdf ν x) ⟨cdf_nonneg ν x, cdf_le_one ν x⟩))
    (abs_nonneg _)

private lemma continuous_sandstromShift {ν : Measure ℝ} [NullSingletonClass ν]
    {g : ℝ → ℝ} (hg : Integrable g ν) :
    Continuous (fun z : ℝ ↦ ∫ x, ((if z ≤ x then (1 : ℝ) else 0) - cdf ν x) * g x ∂ν) := by
  let Φ : ℝ → ℝ → ℝ := fun z x ↦ ((if z ≤ x then (1 : ℝ) else 0) - cdf ν x) * g x
  refine continuous_iff_continuousAt.mpr fun z₀ ↦
    continuousAt_of_dominated (F := Φ) (bound := fun x ↦ ‖g x‖) ?_ ?_ hg.norm ?_
  · refine Eventually.of_forall fun z ↦ ?_
    have hm1 : Measurable (fun x : ℝ ↦ (if z ≤ x then (1 : ℝ) else 0) - cdf ν x) :=
      (Measurable.ite measurableSet_Ici measurable_const measurable_const).sub
        (cdf ν).mono.measurable
    exact hm1.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · refine Eventually.of_forall fun z ↦ ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    have h0 : 0 ≤ cdf ν x := cdf_nonneg ν x
    have h1 : cdf ν x ≤ 1 := cdf_le_one ν x
    by_cases hzx : z ≤ x <;> simp [hzx, abs_le] <;> constructor <;> linarith
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton z₀)] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (-cdf ν x) * g x) z₀).congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with z (hz : x < z)
      simp [Φ, not_le.mpr hz]
    · refine (continuousAt_const :
        ContinuousAt (fun _ : ℝ ↦ (1 - cdf ν x) * g x) z₀).congr ?_
      filter_upwards [Iio_mem_nhds hgt] with z (hz : z < x)
      simp [Φ, hz.le]

private lemma memLp_two_sandstromShift {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {g : ℝ → ℝ} (hg : Integrable g ν) :
    MemLp (fun z : ℝ ↦ ∫ x, ((if z ≤ x then (1 : ℝ) else 0) - cdf ν x) * g x ∂ν) 2 ν := by
  let T : ℝ → ℝ := fun z ↦ ∫ x, ((if z ≤ x then (1 : ℝ) else 0) - cdf ν x) * g x ∂ν
  have hcont : Continuous T := continuous_sandstromShift hg
  refine MemLp.of_bound hcont.aestronglyMeasurable (∫ x, ‖g x‖ ∂ν) (ae_of_all _ fun z ↦ ?_)
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ hg.norm fun x ↦ ?_)
  · have hm : Measurable (fun x : ℝ ↦ (if z ≤ x then (1 : ℝ) else 0) - cdf ν x) :=
      (Measurable.ite measurableSet_Ici measurable_const measurable_const).sub
        (cdf ν).mono.measurable
    exact (hg.norm.mono' (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable).norm
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul]
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        have h0 : 0 ≤ cdf ν x := cdf_nonneg ν x
        have h1 : cdf ν x ≤ 1 := cdf_le_one ν x
        by_cases hzx : z ≤ x <;> simp [hzx, abs_le] <;> constructor <;> linarith))
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    have h0 : 0 ≤ cdf ν x := cdf_nonneg ν x
    have h1 : cdf ν x ≤ 1 := cdf_le_one ν x
    by_cases hzx : z ≤ x <;> simp [hzx, abs_le] <;> constructor <;> linarith

/-- Under `hnoAtoms`, `hJ_diff`, `hJ_deriv`, and `hα_mem`, the influence function
`sandstromInfluence ν J α` belongs to $L^2(\nu)$. -/
theorem memLp_two_sandstromInfluence {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {J α : ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hα_mem : MemLp α 2 ν) :
    MemLp (sandstromInfluence ν J α) 2 ν := by
  have h1 : MemLp (fun x ↦ J (cdf ν x) * α x) 2 ν :=
    memLp_two_mul_comp_cdf hJ_diff.continuousOn hα_mem
  have h2 : MemLp (fun _ : ℝ ↦ ∫ x, J (cdf ν x) * α x ∂ν) 2 ν := memLp_const _
  have hg : Integrable (fun x ↦ deriv J (cdf ν x) * α x) ν :=
    (memLp_two_mul_comp_cdf hJ_deriv hα_mem).integrable one_le_two
  have h3 := memLp_two_sandstromShift hg
  have heq : sandstromInfluence ν J α =
      (fun z ↦ (J (cdf ν z) * α z - ∫ x, J (cdf ν x) * α x ∂ν) +
        ∫ x, ((if z ≤ x then (1 : ℝ) else 0) - cdf ν x) * (deriv J (cdf ν x) * α x) ∂ν) := by
    ext z; simp only [sandstromInfluence_def, mul_assoc]
  rw [heq]
  exact (h1.sub h2).add h3

/-- The influence function `sandstromInfluence ν J α` is centered under $\nu$:
$\int \psi_1(z)\,d\nu(z) = 0$. -/
theorem integral_sandstromInfluence {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {J α : ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hα_mem : MemLp α 2 ν) :
    ∫ z, sandstromInfluence ν J α z ∂ν = 0 := by
  have hJα_int : Integrable (fun x ↦ J (cdf ν x) * α x) ν :=
    (memLp_two_mul_comp_cdf hJ_diff.continuousOn hα_mem).integrable one_le_two
  have hg_int : Integrable (fun x ↦ deriv J (cdf ν x) * α x) ν :=
    (memLp_two_mul_comp_cdf hJ_deriv hα_mem).integrable one_le_two
  let T : ℝ → ℝ := fun z ↦
    ∫ x, ((if z ≤ x then (1 : ℝ) else 0) - cdf ν x) * (deriv J (cdf ν x) * α x) ∂ν
  have hT_int : Integrable T ν := (memLp_two_sandstromShift hg_int).integrable one_le_two
  have hpart1 : ∫ z, (J (cdf ν z) * α z - ∫ x, J (cdf ν x) * α x ∂ν) ∂ν = 0 := by
    change ∫ z, ((fun x ↦ J (cdf ν x) * α x) z -
      (fun _ ↦ ∫ x, J (cdf ν x) * α x ∂ν) z) ∂ν = 0
    rw [integral_sub hJα_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have heq : sandstromInfluence ν J α =
      fun z ↦ (J (cdf ν z) * α z - ∫ x, J (cdf ν x) * α x ∂ν) + T z := by
    ext z; simp only [sandstromInfluence_def, T, mul_assoc]
  have hint1 : Integrable (fun z ↦ J (cdf ν z) * α z - ∫ x, J (cdf ν x) * α x ∂ν) ν :=
    hJα_int.sub (integrable_const _)
  rw [heq, show ∫ z, ((J (cdf ν z) * α z - ∫ x, J (cdf ν x) * α x ∂ν) + T z) ∂ν =
      (∫ z, (J (cdf ν z) * α z - ∫ x, J (cdf ν x) * α x ∂ν) ∂ν) + ∫ z, T z ∂ν from
      integral_add hint1 hT_int,
    hpart1, zero_add]
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    ((if p.1 ≤ p.2 then (1 : ℝ) else 0) - cdf ν p.2) * (deriv J (cdf ν p.2) * α p.2)
  have hΦ_meas : AEStronglyMeasurable Φ (ν.prod ν) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      measurableSet_le measurable_fst measurable_snd
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ (if p.1 ≤ p.2 then (1 : ℝ) else 0) - cdf ν p.2) :=
      (Measurable.ite hs measurable_const measurable_const).sub
        ((cdf ν).mono.measurable.comp measurable_snd)
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv J (cdf ν p.2) * α p.2) (ν.prod ν) :=
      hg_int.aestronglyMeasurable.comp_measurePreserving measurePreserving_snd
    exact hm1.aestronglyMeasurable.mul hm2
  have hΦ_int : Integrable Φ (ν.prod ν) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖deriv J (cdf ν p.2) * α p.2‖) (ν.prod ν) :=
      measurePreserving_snd.integrable_comp_of_integrable hg_int.norm
    refine hdom.mono' hΦ_meas (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    have h0 : 0 ≤ cdf ν p.2 := cdf_nonneg ν p.2
    have h1 : cdf ν p.2 ≤ 1 := cdf_le_one ν p.2
    by_cases hp : p.1 ≤ p.2 <;> simp [hp, abs_le] <;> constructor <;> linarith
  change ∫ z, (∫ x, Φ (z, x) ∂ν) ∂ν = 0
  rw [← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Φ]
  rw [integral_mul_const]
  have hle : ∫ z, ((if z ≤ x then (1 : ℝ) else 0) - cdf ν x) ∂ν = 0 := by
    simp_rw [show ∀ z : ℝ, (if z ≤ x then (1 : ℝ) else 0) =
      (Iic x).indicator (fun _ ↦ (1 : ℝ)) z from fun z ↦ by by_cases hz : z ≤ x <;> simp [hz]]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (integrable_const _), integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
      mul_one, integral_const, probReal_univ, one_smul, ← cdf_eq_real, sub_self]
  rw [hle, zero_mul]; rfl

/-! ### 3. Inner Covariance Stieltjes Integral Evaluation -/

private lemma integral_Iic_sandstromInfluence_eq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {J α : ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hα_mem : MemLp α 2 ν) (z : ℝ) :
    (∫ x in Iic z, sandstromInfluence ν J α x ∂ν) =
      ∫ x, ((if x ≤ z then (1 : ℝ) else 0) - cdf ν z) * (J (cdf ν x) * α x) ∂ν +
        ∫ y, (min (cdf ν y) (cdf ν z) - cdf ν y * cdf ν z) *
          (deriv J (cdf ν y) * α y) ∂ν := by
  let F : ℝ → ℝ := cdf ν
  let ψ := sandstromInfluence ν J α
  let c₀ : ℝ := ∫ x, J (F x) * α x ∂ν
  let g : ℝ → ℝ := fun x ↦ deriv J (F x) * α x
  let T : ℝ → ℝ := fun x ↦ ∫ y, ((if x ≤ y then (1 : ℝ) else 0) - F y) * g y ∂ν
  have hJα_int : Integrable (fun x ↦ J (F x) * α x) ν :=
    (memLp_two_mul_comp_cdf hJ_diff.continuousOn hα_mem).integrable one_le_two
  have hg_int : Integrable g ν := (memLp_two_mul_comp_cdf hJ_deriv hα_mem).integrable one_le_two
  have hT_int : Integrable T ν := (memLp_two_sandstromShift hg_int).integrable one_le_two
  have hψ_eq : ψ = fun x ↦ (J (F x) * α x - c₀) + T x := by
    ext x; simp only [ψ, sandstromInfluence_def, c₀, T, g, F, mul_assoc]
  rw [← integral_indicator measurableSet_Iic]
  have hsum : (Iic z).indicator ψ =
      fun x ↦ (Iic z).indicator (fun x ↦ J (F x) * α x - c₀) x + (Iic z).indicator T x := by
    ext x; rw [hψ_eq, Set.indicator_add]
  have hint_l : Integrable ((Iic z).indicator (fun x ↦ J (F x) * α x - c₀)) ν :=
    (hJα_int.sub (integrable_const c₀)).indicator measurableSet_Iic
  have hint_r : Integrable ((Iic z).indicator T) ν :=
    hT_int.indicator measurableSet_Iic
  rw [hsum, integral_add hint_l hint_r]
  congr 1
  · have hsub : (Iic z).indicator (fun x ↦ J (F x) * α x - c₀) =
        (Iic z).indicator (fun x ↦ J (F x) * α x) - (Iic z).indicator (fun _ ↦ c₀) := by
      ext x; rw [Pi.sub_apply, Set.indicator_sub]
    rw [hsub]
    simp_rw [Pi.sub_apply]
    rw [integral_sub (hJα_int.indicator measurableSet_Iic)
        ((integrable_const c₀).indicator measurableSet_Iic),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iic,
      setIntegral_const, smul_eq_mul, ← cdf_eq_real]
    have h1 : ∫ x in Iic z, J (F x) * α x ∂ν =
        ∫ x, (if x ≤ z then (1 : ℝ) else 0) * (J (F x) * α x) ∂ν := by
      rw [← integral_indicator measurableSet_Iic]
      congr 1; ext x; by_cases hx : x ≤ z <;> simp [hx]
    have h2 : cdf ν z * c₀ = ∫ x, F z * (J (F x) * α x) ∂ν := by
      dsimp only [c₀, F]; rw [integral_const_mul]
    have h_ind_Jα : Integrable (fun x ↦ (if x ≤ z then (1 : ℝ) else 0) * (J (F x) * α x)) ν := by
      refine hJα_int.norm.mono'
        (((Measurable.ite (measurableSet_Iic : MeasurableSet (Iic z))
          (measurable_const (a := (1 : ℝ))) measurable_const).aestronglyMeasurable).mul
          hJα_int.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          by_cases hx : x ≤ z
          · simp only [ite_eq_left hx, one_mul, le_refl]
          · simp only [ite_eq_right hx, zero_mul, norm_zero, norm_nonneg])
    rw [h1, h2, ← integral_sub h_ind_Jα (hJα_int.const_mul (F z))]
    congr 1; ext x; ring
  · let Ψ : ℝ × ℝ → ℝ := fun p ↦
      (if p.1 ≤ z then ((if p.1 ≤ p.2 then (1 : ℝ) else 0) - F p.2) else 0) * g p.2
    have hΨ_meas : AEStronglyMeasurable Ψ (ν.prod ν) := by
      have hs1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ z} :=
        measurableSet_le measurable_fst measurable_const
      have hs2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
        measurableSet_le measurable_fst measurable_snd
      have hm1 : Measurable (fun p : ℝ × ℝ ↦
          if p.1 ≤ z then ((if p.1 ≤ p.2 then (1 : ℝ) else 0) - F p.2) else 0) :=
        Measurable.ite hs1
          ((Measurable.ite hs2 measurable_const measurable_const).sub
            ((cdf ν).mono.measurable.comp measurable_snd))
          measurable_const
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2) (ν.prod ν) :=
        hg_int.aestronglyMeasurable.comp_measurePreserving measurePreserving_snd
      exact hm1.aestronglyMeasurable.mul hm2
    have hΨ_int : Integrable Ψ (ν.prod ν) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖g p.2‖) (ν.prod ν) :=
        measurePreserving_snd.integrable_comp_of_integrable hg_int.norm
      refine hdom.mono' hΨ_meas (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      have h0 : 0 ≤ F p.2 := cdf_nonneg ν p.2
      have h1 : F p.2 ≤ 1 := cdf_le_one ν p.2
      by_cases h1p : p.1 ≤ z
      · by_cases h2p : p.1 ≤ p.2 <;> simp [h1p, h2p, abs_le] <;> constructor <;> linarith
      · simp [h1p]
    have hslice : ∀ x : ℝ, (Iic z).indicator T x = ∫ y, Ψ (x, y) ∂ν := fun x ↦ by
      by_cases hx : x ≤ z
      · simp [hx, T, Ψ]
      · simp [hx, Ψ]
    simp_rw [hslice]
    rw [← integral_prod Ψ hΨ_int, integral_prod_symm Ψ hΨ_int]
    congr 1; ext y
    dsimp only [Ψ]
    rw [integral_mul_const]
    congr 1
    have hind : ∀ x : ℝ, (if x ≤ z then (if x ≤ y then (1 : ℝ) else 0) - F y else 0) =
        (Iic (min z y)).indicator (fun _ ↦ (1 : ℝ)) x - (Iic z).indicator (fun _ ↦ F y) x :=
      fun x ↦ by
        by_cases hxz : x ≤ z <;> by_cases hxy : x ≤ y <;> simp [hxz, hxy, mem_Iic, le_min_iff]
    simp_rw [hind]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
        ((integrable_const (F y)).indicator measurableSet_Iic),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iic,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, ← cdf_eq_real,
      ← cdf_eq_real, (cdf ν).mono.map_min, min_comm (F z) (F y)]
    dsimp only [F]; ring

private lemma tendsto_cdf_mul_eq_zero_of_improperStieltjesIntegrable
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] {α : ℝ → ℝ}
    (hα_bv : IsLocallyBV α) (hα_rc : ∀ x, ContinuousWithinAt α (Ici x) x)
    (hα_wt : ImproperStieltjesIntegrable
      (fun x ↦ √(cdf ν x * (1 - cdf ν x))) α) :
    Tendsto (fun b ↦ (1 - cdf ν b) * α b) atTop (𝓝 0) ∧
      Tendsto (fun a ↦ cdf ν a * α a) atBot (𝓝 0) := by
  let F : ℝ → ℝ := cdf ν
  let w : ℝ → ℝ := fun x ↦ √(F x * (1 - F x))
  have htail := tendsto_mul_eq_zero_of_improperStieltjesIntegrable (cdf ν).mono
    (Measure.continuous_cdf_of_noAtoms ν) (tendsto_cdf_atBot ν) (tendsto_cdf_atTop ν)
    hα_bv hα_rc hα_wt
  constructor
  · refine squeeze_zero_norm' (a := fun b ↦ √2 * |w b * α b|) ?_ ?_
    · filter_upwards [(tendsto_cdf_atTop ν).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with b hb
      have h0 : 0 ≤ 1 - F b := sub_nonneg.mpr (cdf_le_one ν b)
      have hle : 1 - F b ≤ √2 * w b := by
        rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        refine Real.sqrt_le_sqrt ?_
        have h1 : 1 / 2 ≤ F b := (mem_Ioi.mp hb).le
        nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _ : 0 ≤ w b), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    · simpa using (tendsto_const_nhds (x := √2)).mul htail.1.norm
  · refine squeeze_zero_norm' (a := fun a ↦ √2 * |w a * α a|) ?_ ?_
    · filter_upwards [(tendsto_cdf_atBot ν).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with a ha
      have h0 : 0 ≤ F a := cdf_nonneg ν a
      have hle : F a ≤ √2 * w a := by
        rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        refine Real.sqrt_le_sqrt ?_
        have h1 : F a ≤ 1 / 2 := (mem_Iio.mp ha).le
        nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _ : 0 ≤ w a), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    · simpa using (tendsto_const_nhds (x := √2)).mul htail.2.norm

/-- **Inner covariance Stieltjes integral identity**: for every `z : ℝ`, the inner improper
Lebesgue–Stieltjes integral in $\sigma_{11}^2$ converges and equals
$-J(F(z)) \int_{(-\infty, z]} \psi_1(x)\,d\nu(x)$. -/
theorem improperStieltjesIntegral_inner_cov_cdf_eq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {J α : ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hα_bv : IsLocallyBV α) (hα_rc : ∀ x, ContinuousWithinAt α (Ici x) x)
    (hα_mem : MemLp α 2 ν)
    (hα_wt : ImproperStieltjesIntegrable
      (fun x ↦ √(cdf ν x * (1 - cdf ν x))) α) (z : ℝ) :
    ImproperStieltjesIntegrable
        (fun x ↦ (min (cdf ν x) (cdf ν z) - cdf ν x * cdf ν z) *
          J (cdf ν x) * J (cdf ν z)) α ∧
      improperStieltjesIntegral
          (fun x ↦ (min (cdf ν x) (cdf ν z) - cdf ν x * cdf ν z) *
            J (cdf ν x) * J (cdf ν z)) α =
        -J (cdf ν z) * ∫ x in Iic z, sandstromInfluence ν J α x ∂ν := by
  let F : ℝ → ℝ := cdf ν
  have hF_mono : Monotone F := (cdf ν).mono
  have hF_cont : Continuous F := Measure.continuous_cdf_of_noAtoms ν
  have hF_ran : ∀ x, F x ∈ Icc 0 1 := fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩
  have hμF : (stieltjesOfMonotoneContinuous F hF_mono hF_cont).measure = ν :=
    stieltjesOfMonotoneContinuous_cdf_measure ν
  obtain ⟨J', hJ'_diff, hJ'_cont, hJ'_eq, hJ'_deriv⟩ := exists_c1_extension_Icc01 hJ_diff hJ_deriv
  obtain ⟨C_J, hC_J⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_diff.continuousOn
  have htail := tendsto_cdf_mul_eq_zero_of_improperStieltjesIntegrable hα_bv hα_rc hα_wt
  let φ_neg : ℝ → ℝ := fun u ↦ u * J' u
  let φ_pos : ℝ → ℝ := fun u ↦ (1 - u) * J' u
  have hφ_neg_has : ∀ u : ℝ, HasDerivAt φ_neg (J' u + u * deriv J' u) u := fun u ↦ by
    have h := (hasDerivAt_id u).mul (hJ'_diff u).hasDerivAt
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [id_eq, one_mul])
  have hφ_pos_has : ∀ u : ℝ, HasDerivAt φ_pos (-J' u + (1 - u) * deriv J' u) u := fun u ↦ by
    have h := ((hasDerivAt_id u).const_sub 1).mul (hJ'_diff u).hasDerivAt
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [id_eq]; ring)
  have hφ_neg_diff : DifferentiableOn ℝ φ_neg (Icc 0 1) := fun u _ ↦
    (hφ_neg_has u).differentiableAt.differentiableWithinAt
  have hφ_pos_diff : DifferentiableOn ℝ φ_pos (Icc 0 1) := fun u _ ↦
    (hφ_pos_has u).differentiableAt.differentiableWithinAt
  have hφ_neg_deriv_eq : deriv φ_neg = fun u ↦ J' u + u * deriv J' u :=
    funext fun u ↦ (hφ_neg_has u).deriv
  have hφ_pos_deriv_eq : deriv φ_pos = fun u ↦ -J' u + (1 - u) * deriv J' u :=
    funext fun u ↦ (hφ_pos_has u).deriv
  have hφ_neg_deriv : ContinuousOn (deriv φ_neg) (Icc 0 1) := by
    rw [hφ_neg_deriv_eq]
    exact (hJ'_diff.continuous.add (continuous_id.mul hJ'_cont)).continuousOn
  have hφ_pos_deriv : ContinuousOn (deriv φ_pos) (Icc 0 1) := by
    rw [hφ_pos_deriv_eq]
    exact (hJ'_diff.continuous.neg.add ((continuous_const.sub continuous_id).mul
      hJ'_cont)).continuousOn
  have hJα_int : Integrable (fun x ↦ J (F x) * α x) ν :=
    (memLp_two_mul_comp_cdf hJ_diff.continuousOn hα_mem).integrable one_le_two
  have hg_int : Integrable (fun x ↦ deriv J (F x) * α x) ν :=
    (memLp_two_mul_comp_cdf hJ_deriv hα_mem).integrable one_le_two
  have hF_g_int : Integrable (fun x ↦ F x * (deriv J (F x) * α x)) ν :=
    (memLp_two_mul_comp_cdf (continuousOn_id.mul hJ_deriv) hα_mem).integrable one_le_two |>.congr
      (ae_of_all _ fun x ↦ by dsimp; ring)
  let f_neg : ℝ → ℝ := fun x ↦ J (F x) * α x + F x * (deriv J (F x) * α x)
  let f_pos : ℝ → ℝ := fun x ↦ -J (F x) * α x + (1 - F x) * (deriv J (F x) * α x)
  have hf_neg_int : Integrable f_neg ν := hJα_int.add hF_g_int
  have hf_pos_int : Integrable f_pos ν := (hJα_int.neg.congr (ae_of_all _ fun x ↦ by
    dsimp; ring)).add (hg_int.sub hF_g_int |>.congr (ae_of_all _ fun x ↦ by dsimp; ring))
  have h_left_ibp (a : ℝ) (ha : a ≤ z) :
      localStieltjesIntegral (fun x ↦ φ_neg (F x)) α a z =
        F z * J (F z) * α z - F a * J (F a) * α a - ∫ x in Ioc a z, f_neg x ∂ν := by
    rw [localStieltjesIntegral_comp_cdf_eq_sub hF_mono hF_cont hF_ran hφ_neg_diff hφ_neg_deriv
      hα_bv hα_rc ha, hμF]
    simp only [φ_neg, hJ'_eq _ (hF_ran z), hJ'_eq _ (hF_ran a), hφ_neg_deriv_eq, f_neg]
    have heq : (fun x ↦ α x * (J' (F x) + F x * deriv J' (F x))) = f_neg := by
      ext x
      simp only [f_neg, hJ'_eq _ (hF_ran x), hJ'_deriv _ (hF_ran x)]
      ring
    rw [heq]
  have h_right_ibp (b : ℝ) (hb : z ≤ b) :
      localStieltjesIntegral (fun x ↦ φ_pos (F x)) α z b =
        (1 - F b) * J (F b) * α b - (1 - F z) * J (F z) * α z - ∫ x in Ioc z b, f_pos x ∂ν := by
    rw [localStieltjesIntegral_comp_cdf_eq_sub hF_mono hF_cont hF_ran hφ_pos_diff hφ_pos_deriv
      hα_bv hα_rc hb, hμF]
    simp only [φ_pos, hJ'_eq _ (hF_ran b), hJ'_eq _ (hF_ran z), hφ_pos_deriv_eq, f_pos]
    have heq : (fun x ↦ α x * (-J' (F x) + (1 - F x) * deriv J' (F x))) = f_pos := by
      ext x
      simp only [f_pos, hJ'_eq _ (hF_ran x), hJ'_deriv _ (hF_ran x)]
      ring
    rw [heq]
  let L_neg : ℝ := F z * J (F z) * α z - ∫ x in Iic z, f_neg x ∂ν
  let L_pos : ℝ := -(1 - F z) * J (F z) * α z - ∫ x in Ioi z, f_pos x ∂ν
  have hlim_neg : Tendsto (fun a ↦ localStieltjesIntegral (fun x ↦ φ_neg (F x)) α a z)
      atBot (𝓝 L_neg) := by
    have hbd_tail : Tendsto (fun a ↦ F a * J (F a) * α a) atBot (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun a ↦ C_J * |F a * α a|) ?_ ?_
      · filter_upwards with a
        have hJ_le : |J (F a)| ≤ C_J := by
          simpa [Real.norm_eq_abs] using hC_J (F a) (hF_ran a)
        calc ‖F a * J (F a) * α a‖ = |J (F a)| * |F a * α a| := by
              rw [Real.norm_eq_abs]; simp only [abs_mul]; ring
          _ ≤ C_J * |F a * α a| := mul_le_mul_of_nonneg_right hJ_le (abs_nonneg _)
      · simpa using (tendsto_const_nhds (x := C_J)).mul htail.2.norm
    have hdom_int : Tendsto (fun a ↦ ∫ x in Ioc a z, f_neg x ∂ν)
        atBot (𝓝 (∫ x in Iic z, f_neg x ∂ν)) := by
      simp_rw [← integral_indicator measurableSet_Ioc]
      rw [← integral_indicator measurableSet_Iic]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f_neg x‖)
        (Eventually.of_forall fun a ↦ hf_neg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun a ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ Ioc a z <;> simp [hx])
        hf_neg_int.norm (ae_of_all _ fun x ↦ ?_)
      by_cases hxz : x ≤ z
      · rw [Set.indicator_of_mem (mem_Iic.mpr hxz)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_lt_atBot x] with a ha
        exact (Set.indicator_of_mem (mem_Ioc.mpr ⟨ha, hxz⟩) f_neg).symm
      · rw [Set.indicator_of_notMem (fun h ↦ hxz (mem_Iic.mp h))]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards with a
        exact (Set.indicator_of_notMem (fun h ↦ hxz (mem_Ioc.mp h).2) f_neg).symm
    have hlim' : Tendsto (fun a ↦ F z * J (F z) * α z - F a * J (F a) * α a -
        ∫ x in Ioc a z, f_neg x ∂ν) atBot (𝓝 L_neg) := by
      simpa [L_neg] using ((tendsto_const_nhds (x := F z * J (F z) * α z)).sub hbd_tail).sub
        hdom_int
    refine hlim'.congr' ?_
    filter_upwards [eventually_le_atBot z] with a ha
    exact (h_left_ibp a ha).symm
  have hlim_pos : Tendsto (fun b ↦ localStieltjesIntegral (fun x ↦ φ_pos (F x)) α z b)
      atTop (𝓝 L_pos) := by
    have hbd_tail : Tendsto (fun b ↦ (1 - F b) * J (F b) * α b) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun b ↦ C_J * |(1 - F b) * α b|) ?_ ?_
      · filter_upwards with b
        have hJ_le : |J (F b)| ≤ C_J := by
          simpa [Real.norm_eq_abs] using hC_J (F b) (hF_ran b)
        calc ‖(1 - F b) * J (F b) * α b‖ = |J (F b)| * |(1 - F b) * α b| := by
              rw [Real.norm_eq_abs]; simp only [abs_mul]; ring
          _ ≤ C_J * |(1 - F b) * α b| := mul_le_mul_of_nonneg_right hJ_le (abs_nonneg _)
      · simpa using (tendsto_const_nhds (x := C_J)).mul htail.1.norm
    have hdom_int : Tendsto (fun b ↦ ∫ x in Ioc z b, f_pos x ∂ν)
        atTop (𝓝 (∫ x in Ioi z, f_pos x ∂ν)) := by
      simp_rw [← integral_indicator measurableSet_Ioc]
      rw [← integral_indicator measurableSet_Ioi]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f_pos x‖)
        (Eventually.of_forall fun b ↦ hf_pos_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun b ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ Ioc z b <;> simp [hx])
        hf_pos_int.norm (ae_of_all _ fun x ↦ ?_)
      by_cases hzx : z < x
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hzx)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop x] with b hb
        exact (Set.indicator_of_mem (mem_Ioc.mpr ⟨hzx, hb⟩) f_pos).symm
      · rw [Set.indicator_of_notMem (fun h ↦ hzx (mem_Ioi.mp h))]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards with b
        exact (Set.indicator_of_notMem (fun h ↦ hzx (mem_Ioc.mp h).1) f_pos).symm
    have hlim' : Tendsto (fun b ↦ (1 - F b) * J (F b) * α b - (1 - F z) * J (F z) * α z -
        ∫ x in Ioc z b, f_pos x ∂ν) atTop (𝓝 L_pos) := by
      have hL_eq : 0 - (1 - F z) * J (F z) * α z - ∫ x in Ioi z, f_pos x ∂ν = L_pos := by
        dsimp only [L_pos]; ring
      rw [← hL_eq]
      exact (hbd_tail.sub (tendsto_const_nhds (x := (1 - F z) * J (F z) * α z))).sub hdom_int
    refine hlim'.congr' ?_
    filter_upwards [eventually_ge_atTop z] with b hb
    exact (h_right_ibp b hb).symm
  let K : ℝ → ℝ := fun x ↦ (min (F x) (F z) - F x * F z) * J (F x) * J (F z)
  have hK_cont : Continuous K :=
    Continuous.congr (f := fun x ↦ (min (F x) (F z) - F x * F z) * J' (F x) * J (F z))
      ((((hF_cont.min continuous_const).sub (hF_cont.mul continuous_const)).mul
        (hJ'_diff.continuous.comp hF_cont)).mul continuous_const) fun x ↦ by
      simp only [K, hJ'_eq _ (hF_ran x)]
  have hsplit_eq (p : ℝ × ℝ) (ha : p.1 ≤ z) (hb : z ≤ p.2) :
      localStieltjesIntegral K α p.1 p.2 =
        J (F z) * ((1 - F z) * localStieltjesIntegral (fun x ↦ φ_neg (F x)) α p.1 z +
          F z * localStieltjesIntegral (fun x ↦ φ_pos (F x)) α z p.2) := by
    rw [← localStieltjesIntegral_add_adjacent hα_bv hα_rc ha hb hK_cont.continuousOn]
    have hL : EqOn K (fun x ↦ (J (F z) * (1 - F z)) * φ_neg (F x)) (Ioc p.1 z) := fun x hx ↦ by
      have hxz : F x ≤ F z := hF_mono hx.2
      dsimp only [K, φ_neg]
      rw [min_eq_left hxz, hJ'_eq _ (hF_ran x)]
      ring
    have hR : EqOn K (fun x ↦ (J (F z) * F z) * φ_pos (F x)) (Ioc z p.2) := fun x hx ↦ by
      have hzx : F z ≤ F x := hF_mono hx.1.le
      dsimp only [K, φ_pos]
      rw [min_eq_right hzx, hJ'_eq _ (hF_ran x)]
      ring
    rw [localStieltjesIntegral_congr_fun hα_bv ha hL, localStieltjesIntegral_congr_fun hα_bv hb hR,
      localStieltjesIntegral_const_mul, localStieltjesIntegral_const_mul]
    ring
  have h_eval_lim : J (F z) * ((1 - F z) * L_neg + F z * L_pos) =
      -J (F z) * ∫ x in Iic z, sandstromInfluence ν J α x ∂ν := by
    rw [integral_Iic_sandstromInfluence_eq hJ_diff hJ_deriv hα_mem z]
    have hinner : (1 - F z) * L_neg + F z * L_pos =
        -(∫ x, ((if x ≤ z then (1 : ℝ) else 0) - F z) * (J (F x) * α x) ∂ν +
          ∫ y, (min (F y) (F z) - F y * F z) * (deriv J (F y) * α y) ∂ν) := by
      have h_int_neg : ∫ x in Iic z, f_neg x ∂ν =
          ∫ x, (Iic z).indicator (fun x ↦ J (F x) * α x) x ∂ν +
            ∫ x, (Iic z).indicator (fun x ↦ F x * (deriv J (F x) * α x)) x ∂ν := by
        rw [← integral_indicator measurableSet_Iic]
        have heq : (Iic z).indicator f_neg =
            fun x ↦ (Iic z).indicator (fun x ↦ J (F x) * α x) x +
              (Iic z).indicator (fun x ↦ F x * (deriv J (F x) * α x)) x := by
          ext x
          simp only [Set.indicator_apply, f_neg]
          split_ifs <;> ring
        rw [heq, integral_add (hJα_int.indicator measurableSet_Iic)
          (hF_g_int.indicator measurableSet_Iic)]
      have h_int_pos : ∫ x in Ioi z, f_pos x ∂ν =
          -∫ x, (Ioi z).indicator (fun x ↦ J (F x) * α x) x ∂ν +
            ∫ x, (Ioi z).indicator (fun x ↦ (1 - F x) * (deriv J (F x) * α x)) x ∂ν := by
        rw [← integral_indicator measurableSet_Ioi]
        have heq : (Ioi z).indicator f_pos =
            fun x ↦ (Ioi z).indicator (fun x ↦ -(J (F x) * α x)) x +
              (Ioi z).indicator (fun x ↦ (1 - F x) * (deriv J (F x) * α x)) x := by
          ext x
          simp only [Set.indicator_apply, f_pos]
          split_ifs <;> ring
        have heq_neg : Integrable (fun x ↦ (Ioi z).indicator (fun x ↦ -(J (F x) * α x)) x) ν := by
          have heq1 : (fun x ↦ (Ioi z).indicator (fun x ↦ -(J (F x) * α x)) x) =
              (Ioi z).indicator (-(fun x ↦ J (F x) * α x)) := rfl
          rw [heq1]
          exact hJα_int.neg.indicator measurableSet_Ioi
        have heq_pos : Integrable
            (fun x ↦ (Ioi z).indicator (fun x ↦ (1 - F x) * (deriv J (F x) * α x)) x) ν :=
          ((hg_int.sub hF_g_int).congr (ae_of_all _ fun x ↦ by dsimp; ring)).indicator
            measurableSet_Ioi
        rw [heq, integral_add heq_neg heq_pos]
        congr 1
        have heq2 : ∀ x : ℝ, (Ioi z).indicator (fun x ↦ -(J (F x) * α x)) x =
            -((Ioi z).indicator (fun x ↦ J (F x) * α x) x) := fun x ↦ by
          by_cases hx : x ∈ Ioi z <;> simp [hx]
        simp_rw [heq2]
        rw [integral_neg]
      dsimp only [L_neg, L_pos]
      rw [h_int_neg, h_int_pos]
      have hpart1 :
          (1 - F z) * ∫ x, (Iic z).indicator (fun x ↦ J (F x) * α x) x ∂ν -
            F z * ∫ x, (Ioi z).indicator (fun x ↦ J (F x) * α x) x ∂ν =
          ∫ x, ((if x ≤ z then (1 : ℝ) else 0) - F z) * (J (F x) * α x) ∂ν := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub ((hJα_int.indicator measurableSet_Iic).const_mul _)
            ((hJα_int.indicator measurableSet_Ioi).const_mul _)]
        congr 1; ext x
        by_cases hx : x ≤ z <;> simp [hx]
      have hpart2 :
          (1 - F z) * ∫ x, (Iic z).indicator (fun x ↦ F x * (deriv J (F x) * α x)) x ∂ν +
            F z * ∫ x, (Ioi z).indicator (fun x ↦ (1 - F x) * (deriv J (F x) * α x)) x ∂ν =
          ∫ y, (min (F y) (F z) - F y * F z) * (deriv J (F y) * α y) ∂ν := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hF_g_int.indicator measurableSet_Iic).const_mul _)
            (((hg_int.sub hF_g_int).congr (ae_of_all _ fun x ↦ by dsimp; ring) |>.indicator
              measurableSet_Ioi).const_mul _)]
        congr 1; ext y
        by_cases hy : y ≤ z
        · have hy_F : F y ≤ F z := hF_mono hy
          simp [hy, min_eq_left hy_F]; ring
        · have hy_F : F z ≤ F y := hF_mono (not_le.mp hy).le
          simp [hy, not_le.mp hy, min_eq_right hy_F]; ring
      linear_combination -hpart1 - hpart2
    rw [hinner]; ring
  have hlim_K : Tendsto (fun p : ℝ × ℝ ↦ localStieltjesIntegral K α p.1 p.2)
      (atBot ×ˢ atTop) (𝓝 (-J (F z) * ∫ x in Iic z, sandstromInfluence ν J α x ∂ν)) := by
    rw [← h_eval_lim]
    have hprod : Tendsto (fun p : ℝ × ℝ ↦ J (F z) *
        ((1 - F z) * localStieltjesIntegral (fun x ↦ φ_neg (F x)) α p.1 z +
          F z * localStieltjesIntegral (fun x ↦ φ_pos (F x)) α z p.2))
        (atBot ×ˢ atTop) (𝓝 (J (F z) * ((1 - F z) * L_neg + F z * L_pos))) :=
      (tendsto_const_nhds.mul (((tendsto_const_nhds.mul (hlim_neg.comp tendsto_fst)).add
        (tendsto_const_nhds.mul (hlim_pos.comp tendsto_snd)))))
    refine hprod.congr' ?_
    filter_upwards [(eventually_le_atBot z).prod_mk (eventually_ge_atTop z)] with p hp
    exact (hsplit_eq p hp.1 hp.2).symm
  exact ImproperStieltjesIntegrable.hasLimit hlim_K

/-! ### 4. Outer IBP and Variance Identity $\sigma_{11}^2 = \mathrm{Var}(\psi_1)$ -/

private lemma localStieltjesIntegral_eq_setIntegral_of_sub_eq {ν : Measure ℝ}
    {G dG α : ℝ → ℝ}
    (hG_bv : IsLocallyBV G) (hG_rc : ∀ z, ContinuousWithinAt G (Ici z) z)
    (hdG_int : Integrable dG ν)
    (hG_sub : ∀ c d, c ≤ d → G d - G c = ∫ z in Ioc c d, dG z ∂ν)
    {c d : ℝ} (hcd : c ≤ d) :
    localStieltjesIntegral α G c d = ∫ z in Ioc c d, α z * dG z ∂ν := by
  let μ₁ := (hG_bv c d hcd).vectorMeasureIcc hcd
  let μ₂ := (ν.restrict (Ioc c d)).withDensityᵥ dG
  have hres1 : μ₁.restrict (Ioc c d) = μ₁ := (hG_bv c d hcd).vectorMeasureIcc_restrict hcd
  have hres2 : μ₂.restrict (Ioc c d) = μ₂ := by
    ext s hs
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hs,
      withDensityᵥ_apply hdG_int.restrict (hs.inter measurableSet_Ioc),
      withDensityᵥ_apply hdG_int.restrict hs,
      ← integral_indicator (hs.inter measurableSet_Ioc), ← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    by_cases hxs : x ∈ s <;> simp [hx, hxs]
  have hvm : μ₁ = μ₂ := by
    refine VectorMeasure.ext_of_restrict_Ioc hcd hres1 hres2 fun x hx ↦ ?_
    rw [BoundedVariationOn.vectorMeasureIcc_Ioc _ hcd ((hG_rc c).mono Icc_subset_Ici_self)
        ((hG_rc x).mono Icc_subset_Ici_self) (left_mem_Icc.mpr hcd) hx hx.1,
      withDensityᵥ_apply hdG_int.restrict measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hx.2)]
    exact hG_sub c x hx.1
  rw [localStieltjesIntegral_of_le _ _ hcd (hG_bv c d hcd)]
  change ∫ᵛ z, α z ∂[ContinuousLinearMap.mul ℝ ℝ; μ₁.restrict (Ioc c d)] = _
  rw [hres1, hvm, VectorMeasure.integral_mul_withDensityᵥ hdG_int.restrict]

private lemma eVariationOn_le_of_monotone_bound {H M : ℝ → ℝ} {s : Set ℝ}
    (hH_le : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → |H y - H x| ≤ M y - M x) :
    eVariationOn H s ≤ eVariationOn M s := by
  refine iSup_le fun p ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (eVariationOn.sum_le p.2.2.1 p.2.2.2)
  have hu : p.2.1 i ≤ p.2.1 (i + 1) := p.2.2.1 (Nat.le_succ i)
  have hle := hH_le _ (p.2.2.2 i) _ (p.2.2.2 (i + 1)) hu
  have hM_nn : 0 ≤ M (p.2.1 (i + 1)) - M (p.2.1 i) := (abs_nonneg _).trans hle
  calc edist (H (p.2.1 (i + 1))) (H (p.2.1 i))
      = ENNReal.ofReal |H (p.2.1 (i + 1)) - H (p.2.1 i)| := by
        rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (M (p.2.1 (i + 1)) - M (p.2.1 i)) := ENNReal.ofReal_le_ofReal hle
    _ = edist (M (p.2.1 (i + 1))) (M (p.2.1 i)) := by
        rw [edist_dist, Real.dist_eq, abs_of_nonneg hM_nn]

private lemma continuous_setIntegral_Iic {ν : Measure ℝ} [NullSingletonClass ν]
    {f : ℝ → ℝ} (hf : Integrable f ν) :
    Continuous (fun z : ℝ ↦ ∫ x in Iic z, f x ∂ν) := by
  let Φ : ℝ → ℝ → ℝ := fun z x ↦ (Iic z).indicator f x
  simp_rw [← integral_indicator measurableSet_Iic]
  refine continuous_iff_continuousAt.mpr fun z₀ ↦
    continuousAt_of_dominated (F := Φ) (bound := fun x ↦ ‖f x‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun z ↦ hf.aestronglyMeasurable.indicator measurableSet_Iic
  · refine Eventually.of_forall fun z ↦ ae_of_all _ fun x ↦ ?_
    by_cases hx : x ≤ z <;> simp [Φ, hx]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton z₀)] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ f x) z₀).congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with z hz
      exact (Set.indicator_of_mem (mem_Iic.mpr (mem_Ioi.mp hz).le) f).symm
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) z₀).congr ?_
      filter_upwards [Iio_mem_nhds hgt] with z hz
      exact (Set.indicator_of_notMem (fun h ↦ not_lt_of_ge (mem_Iic.mp h) (mem_Iio.mp hz)) f).symm

private lemma isLocallyBV_setIntegral_Iic {ν : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f ν) :
    IsLocallyBV (fun z : ℝ ↦ ∫ x in Iic z, f x ∂ν) := by
  let P : ℝ → ℝ := fun z ↦ ∫ x in Iic z, |f x| ∂ν
  have hP_mono : Monotone P := fun x y hxy ↦
    setIntegral_mono_set hf.abs.integrableOn (ae_of_all _ fun t ↦ abs_nonneg (f t))
      (Eventually.of_forall fun t ht ↦ mem_Iic.mpr ((mem_Iic.mp ht).trans hxy))
  intro c d hcd
  refine ne_top_of_le_ne_top (hP_mono.isLocallyBV c d hcd)
    (eVariationOn_le_of_monotone_bound fun x _ y _ hxy ↦ ?_)
  have hsub : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic hxy).symm
  have hdisj : Disjoint (Iic x) (Ioc x y) := Set.disjoint_left.mpr fun t ht1 ht2 ↦
    not_lt_of_ge (mem_Iic.mp ht1) ht2.1
  have h1 : (∫ t in Iic y, f t ∂ν) - ∫ t in Iic x, f t ∂ν = ∫ t in Ioc x y, f t ∂ν := by
    rw [hsub, setIntegral_union hdisj measurableSet_Ioc hf.integrableOn hf.integrableOn]
    ring
  have h2 : P y - P x = ∫ t in Ioc x y, |f t| ∂ν := by
    dsimp only [P]
    rw [hsub, setIntegral_union hdisj measurableSet_Ioc hf.abs.integrableOn hf.abs.integrableOn]
    ring
  rw [h1, h2]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f

private lemma abs_setIntegral_Iic_le_l2_mul_sqrt_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 ν) (z : ℝ) :
    |∫ x in Iic z, ψ x ∂ν| ≤ (∫ x, ψ x ^ 2 ∂ν) ^ (1 / 2 : ℝ) * √(cdf ν z) := by
  rw [← integral_indicator measurableSet_Iic]
  have hle : |∫ x, (Iic z).indicator ψ x ∂ν| ≤ ∫ x, |ψ x| * (Iic z).indicator (fun _ ↦ 1) x ∂ν := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ ?_ fun x ↦ ?_)
    · exact ((hψ.integrable one_le_two).indicator measurableSet_Iic).norm
    · exact (hψ.integrable one_le_two).norm.mono'
        ((hψ.aestronglyMeasurable.norm).mul
          ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Iic z <;> simp [hx])
    · by_cases hx : x ∈ Iic z <;> simp [hx]
  refine hle.trans ?_
  have hind_mem : MemLp ((Iic z).indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal 2) ν := by
    rw [show (ENNReal.ofReal (2 : ℝ)) = 2 by norm_num]
    exact MemLp.of_bound
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Iic z <;> simp [hx])
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (ae_of_all _ fun x ↦ abs_nonneg (ψ x))
    (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (by simpa [ENNReal.ofReal_ofNat] using hψ.norm) hind_mem
  refine hcs.trans_eq ?_
  have hrpow : ∀ x : ℝ, |ψ x| ^ (2 : ℝ) = ψ x ^ 2 := fun x ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hind : (fun x : ℝ ↦ ((Iic z).indicator (fun _ ↦ (1 : ℝ)) x) ^ (2 : ℝ)) =
      (Iic z).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ Iic z <;> simp [hx]
  simp_rw [hrpow, hind]
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    ← cdf_eq_real, Real.sqrt_eq_rpow]

private lemma abs_setIntegral_Ioi_le_l2_mul_sqrt_one_sub_cdf {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 ν) (z : ℝ) :
    |∫ x in Ioi z, ψ x ∂ν| ≤ (∫ x, ψ x ^ 2 ∂ν) ^ (1 / 2 : ℝ) * √(1 - cdf ν z) := by
  rw [← integral_indicator measurableSet_Ioi]
  have hle : |∫ x, (Ioi z).indicator ψ x ∂ν| ≤ ∫ x, |ψ x| * (Ioi z).indicator (fun _ ↦ 1) x ∂ν := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ ?_ fun x ↦ ?_)
    · exact ((hψ.integrable one_le_two).indicator measurableSet_Ioi).norm
    · exact (hψ.integrable one_le_two).norm.mono'
        ((hψ.aestronglyMeasurable.norm).mul
          ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Ioi z <;> simp [hx])
    · by_cases hx : x ∈ Ioi z <;> simp [hx]
  refine hle.trans ?_
  have hind_mem : MemLp ((Ioi z).indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal 2) ν := by
    rw [show (ENNReal.ofReal (2 : ℝ)) = 2 by norm_num]
    exact MemLp.of_bound
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Ioi z <;> simp [hx])
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (ae_of_all _ fun x ↦ abs_nonneg (ψ x))
    (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (by simpa [ENNReal.ofReal_ofNat] using hψ.norm) hind_mem
  refine hcs.trans_eq ?_
  have hrpow : ∀ x : ℝ, |ψ x| ^ (2 : ℝ) = ψ x ^ 2 := fun x ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hind : (fun x : ℝ ↦ ((Ioi z).indicator (fun _ ↦ (1 : ℝ)) x) ^ (2 : ℝ)) =
      (Ioi z).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ Ioi z <;> simp [hx]
  have hioi : ν.real (Ioi z) = 1 - cdf ν z := by
    have hcomp : Ioi z = (Iic z)ᶜ := by ext w; simp
    rw [Measure.real, hcomp, measure_compl measurableSet_Iic (measure_ne_top ν _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← Measure.real, cdf_eq_real]
  simp_rw [hrpow, hind]
  rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    hioi, Real.sqrt_eq_rpow]

/-- **Sandström $\sigma_{11}^2 = \mathrm{Var}_\nu(\psi_1)$ Identity** (proved unconditionally under
standard Lean axioms): for every atomless probability law $\nu$ on $\mathbb{R}$,
$J \in C^1([0, 1])$, and right-continuous locally-BV $\alpha \in L^2(\nu)$ satisfying the improper
tail condition `ImproperStieltjesIntegrable (fun x ↦ √(F x * (1 - F x))) α`, the outer improper
Lebesgue–Stieltjes integral defining $\sigma_{11}^2$ converges and equals
$\mathrm{Var}_\nu(\psi_1)$. -/
theorem sandstromConcomitantVar11_eq_variance {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {J α : ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hα_bv : IsLocallyBV α) (hα_rc : ∀ x, ContinuousWithinAt α (Ici x) x)
    (hα_mem : MemLp α 2 ν)
    (hα_wt : ImproperStieltjesIntegrable
      (fun x ↦ √(cdf ν x * (1 - cdf ν x))) α) :
    ImproperStieltjesIntegrable
        (fun z ↦ improperStieltjesIntegral
          (fun x ↦ (min (cdf ν x) (cdf ν z) - cdf ν x * cdf ν z) *
            J (cdf ν x) * J (cdf ν z)) α) α ∧
      improperStieltjesIntegral
          (fun z ↦ improperStieltjesIntegral
            (fun x ↦ (min (cdf ν x) (cdf ν z) - cdf ν x * cdf ν z) *
              J (cdf ν x) * J (cdf ν z)) α) α =
        Var[sandstromInfluence ν J α; ν] := by
  let F : ℝ → ℝ := cdf ν
  let ψ : ℝ → ℝ := sandstromInfluence ν J α
  let H : ℝ → ℝ := fun z ↦ ∫ x in Iic z, ψ x ∂ν
  let m : ℝ → ℝ := fun z ↦ J (F z)
  let θ : ℝ → ℝ := fun z ↦ -(m z * H z)
  have hF_mono : Monotone F := (cdf ν).mono
  have hF_cont : Continuous F := Measure.continuous_cdf_of_noAtoms ν
  have hF_ran : ∀ x, F x ∈ Icc 0 1 := fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩
  have hμF : (stieltjesOfMonotoneContinuous F hF_mono hF_cont).measure = ν :=
    stieltjesOfMonotoneContinuous_cdf_measure ν
  have hψ_mem : MemLp ψ 2 ν := memLp_two_sandstromInfluence hJ_diff hJ_deriv hα_mem
  have hψ_int : Integrable ψ ν := hψ_mem.integrable one_le_two
  have hψ_zero : ∫ x, ψ x ∂ν = 0 := integral_sandstromInfluence hJ_diff hJ_deriv hα_mem
  have hH_cont : Continuous H := continuous_setIntegral_Iic hψ_int
  have hH_bv : IsLocallyBV H := isLocallyBV_setIntegral_Iic hψ_int
  have hH_sub : ∀ c d, c ≤ d → H d - H c = ∫ x in Ioc c d, ψ x ∂ν := fun c d hcd ↦ by
    have hsub : Iic d = Iic c ∪ Ioc c d := (Iic_union_Ioc_eq_Iic hcd).symm
    have hdisj : Disjoint (Iic c) (Ioc c d) := Set.disjoint_left.mpr fun t ht1 ht2 ↦
      not_lt_of_ge (mem_Iic.mp ht1) ht2.1
    dsimp only [H]
    rw [hsub, setIntegral_union hdisj measurableSet_Ioc hψ_int.integrableOn hψ_int.integrableOn]
    ring
  obtain ⟨C_J, hC_J⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_diff.continuousOn
  have hC_J_nn : 0 ≤ C_J := (norm_nonneg (J 0)).trans (hC_J 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨C_dJ, hC_dJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_deriv
  have hC_dJ_nn : 0 ≤ C_dJ := (norm_nonneg _).trans (hC_dJ 0 ⟨le_rfl, zero_le_one⟩)
  have hm_cont : Continuous m := hJ_diff.continuousOn.comp_continuous hF_cont hF_ran
  have hm_sub : ∀ c d, c ≤ d → m d - m c = ∫ z in Ioc c d, deriv J (F z) ∂ν := fun c d hcd ↦ by
    have hibp := localStieltjesIntegral_comp_cdf_eq_sub hF_mono hF_cont hF_ran hJ_diff hJ_deriv
      (isLocallyBV_const (1 : ℝ)) (fun _ ↦ continuousWithinAt_const) hcd
    rw [localStieltjesIntegral_const_right _ 1 hcd, hμF] at hibp
    have heq : (fun x ↦ (1 : ℝ) * deriv J (F x)) = fun x ↦ deriv J (F x) := by
      ext x; rw [one_mul]
    rw [heq] at hibp
    dsimp only [m]
    linarith
  have hdJ_int : Integrable (fun z ↦ deriv J (F z)) ν := by
    have hm_cont' : Continuous (fun z ↦ deriv J (F z)) :=
      hJ_deriv.comp_continuous hF_cont hF_ran
    exact Integrable.of_bound hm_cont'.aestronglyMeasurable C_dJ (ae_of_all _ fun z ↦
      hC_dJ (F z) (hF_ran z))
  have hm_bv : IsLocallyBV m := by
    let Pm : ℝ → ℝ := fun z ↦ ∫ x in Iic z, |deriv J (F x)| ∂ν
    have hPm_mono : Monotone Pm := fun x y hxy ↦
      setIntegral_mono_set hdJ_int.abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun t ht ↦ mem_Iic.mpr ((mem_Iic.mp ht).trans hxy))
    intro c d hcd
    refine ne_top_of_le_ne_top (hPm_mono.isLocallyBV c d hcd)
      (eVariationOn_le_of_monotone_bound fun x _ y _ hxy ↦ ?_)
    have hsub : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic hxy).symm
    have hdisj : Disjoint (Iic x) (Ioc x y) := Set.disjoint_left.mpr fun t ht1 ht2 ↦
      not_lt_of_ge (mem_Iic.mp ht1) ht2.1
    have hP_sub : Pm y - Pm x = ∫ t in Ioc x y, |deriv J (F t)| ∂ν := by
      dsimp only [Pm]
      rw [hsub, setIntegral_union hdisj measurableSet_Ioc hdJ_int.abs.integrableOn
        hdJ_int.abs.integrableOn]
      ring
    rw [hm_sub x y hxy, hP_sub]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t ↦ deriv J (F t))
  let dθ : ℝ → ℝ := fun z ↦ -(m z * ψ z + H z * deriv J (F z))
  have hmψ_mem : MemLp (fun z ↦ m z * ψ z) 2 ν := by
    refine (hψ_mem.const_mul C_J).mono
      (hm_cont.aestronglyMeasurable.mul hψ_mem.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC_J_nn]
    exact mul_le_mul_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using (hC_J (F z) (hF_ran z))) (abs_nonneg _)
  have hHdJ_mem : MemLp (fun z ↦ H z * deriv J (F z)) 2 ν := by
    have hH_bd : ∀ z, |H z| ≤ ∫ x, |ψ x| ∂ν := fun z ↦
      (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hψ_int.norm
        (ae_of_all _ fun _ ↦ abs_nonneg _))
    refine MemLp.of_bound (hH_cont.aestronglyMeasurable.mul hdJ_int.aestronglyMeasurable)
      ((∫ x, |ψ x| ∂ν) * C_dJ) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hH_bd z)
      (by simpa [Real.norm_eq_abs] using (hC_dJ (F z) (hF_ran z)))
      (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hdθ_int : Integrable dθ ν := (hmψ_mem.add hHdJ_mem).neg.integrable one_le_two
  have hθ_cont : Continuous θ := (hm_cont.mul hH_cont).neg
  have hθ_sub : ∀ c d, c ≤ d → θ d - θ c = ∫ z in Ioc c d, dθ z ∂ν := fun c d hcd ↦ by
    have hibp := localStieltjesIntegral_ibp_continuous hm_bv hm_cont hH_bv
      (fun z ↦ hH_cont.continuousAt.continuousWithinAt) hcd
    have hlhs : localStieltjesIntegral m H c d = ∫ z in Ioc c d, m z * ψ z ∂ν :=
      localStieltjesIntegral_eq_setIntegral_of_sub_eq hH_bv
        (fun z ↦ hH_cont.continuousAt.continuousWithinAt) hψ_int hH_sub hcd
    have hrhs : localStieltjesIntegral H m c d = ∫ z in Ioc c d, H z * deriv J (F z) ∂ν :=
      localStieltjesIntegral_eq_setIntegral_of_sub_eq hm_bv
        (fun z ↦ hm_cont.continuousAt.continuousWithinAt) hdJ_int hm_sub hcd
    have hsum : m d * H d - m c * H c =
        ∫ z in Ioc c d, (m z * ψ z + H z * deriv J (F z)) ∂ν := by
      rw [integral_add (hmψ_mem.integrable one_le_two).integrableOn
        (hHdJ_mem.integrable one_le_two).integrableOn, ← hlhs, ← hrhs]
      linarith
    dsimp only [θ, dθ]
    rw [integral_neg]
    linarith
  have hθ_bv : IsLocallyBV θ := by
    let Pθ : ℝ → ℝ := fun z ↦ ∫ x in Iic z, |dθ x| ∂ν
    have hPθ_mono : Monotone Pθ := fun x y hxy ↦
      setIntegral_mono_set hdθ_int.abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun t ht ↦ mem_Iic.mpr ((mem_Iic.mp ht).trans hxy))
    intro c d hcd
    refine ne_top_of_le_ne_top (hPθ_mono.isLocallyBV c d hcd)
      (eVariationOn_le_of_monotone_bound fun x _ y _ hxy ↦ ?_)
    have hsub : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic hxy).symm
    have hdisj : Disjoint (Iic x) (Ioc x y) := Set.disjoint_left.mpr fun t ht1 ht2 ↦
      not_lt_of_ge (mem_Iic.mp ht1) ht2.1
    have hP_sub : Pθ y - Pθ x = ∫ t in Ioc x y, |dθ t| ∂ν := by
      dsimp only [Pθ]
      rw [hsub, setIntegral_union hdisj measurableSet_Ioc hdθ_int.abs.integrableOn
        hdθ_int.abs.integrableOn]
      ring
    rw [hθ_sub x y hxy, hP_sub]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm dθ
  have hinner_eq :
      (fun z ↦ improperStieltjesIntegral
        (fun x ↦ (min (cdf ν x) (cdf ν z) - cdf ν x * cdf ν z) *
          J (cdf ν x) * J (cdf ν z)) α) = θ := by
    funext z
    exact (improperStieltjesIntegral_inner_cov_cdf_eq hJ_diff hJ_deriv hα_bv hα_rc hα_mem
      hα_wt z).2.trans (by dsimp only [θ, m, H, F, ψ]; ring)
  rw [hinner_eq]
  have htail_w := tendsto_mul_eq_zero_of_improperStieltjesIntegrable hF_mono hF_cont
    (tendsto_cdf_atBot ν) (tendsto_cdf_atTop ν) hα_bv hα_rc hα_wt
  let M2 : ℝ := (∫ x, ψ x ^ 2 ∂ν) ^ (1 / 2 : ℝ)
  let w : ℝ → ℝ := fun x ↦ √(F x * (1 - F x))
  have hlim_top : Tendsto (fun d ↦ θ d * α d) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun d ↦ C_J * M2 * √2 * |w d * α d|) ?_ ?_
    · filter_upwards [(tendsto_cdf_atTop ν).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with d hd
      have hH_neg : H d = - ∫ x in Ioi d, ψ x ∂ν := by
        have hcomp : Iic d ∪ Ioi d = Set.univ := Iic_union_Ioi
        have hdisj : Disjoint (Iic d) (Ioi d) := Set.Iic_disjoint_Ioi le_rfl
        have hsum : (∫ x in Iic d, ψ x ∂ν) + ∫ x in Ioi d, ψ x ∂ν = ∫ x, ψ x ∂ν := by
          rw [← setIntegral_union hdisj measurableSet_Ioi hψ_int.integrableOn hψ_int.integrableOn,
            hcomp, setIntegral_univ]
        dsimp only [H]
        linarith [hψ_zero]
      have hH_le : |H d| ≤ M2 * √(1 - F d) := by
        rw [hH_neg, abs_neg]
        exact abs_setIntegral_Ioi_le_l2_mul_sqrt_one_sub_cdf hψ_mem d
      have hsqrt_le : √(1 - F d) ≤ √2 * w d := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        refine Real.sqrt_le_sqrt ?_
        have h0 : 0 ≤ 1 - F d := sub_nonneg.mpr (cdf_le_one ν d)
        have h1 : 1 / 2 ≤ F d := (mem_Ioi.mp hd).le
        nlinarith
      have hJ_le : |m d| ≤ C_J := by simpa [m, Real.norm_eq_abs] using hC_J (F d) (hF_ran d)
      have hM2_nn : 0 ≤ M2 := Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _
      calc ‖θ d * α d‖ = |m d| * (|H d| * |α d|) := by
            rw [Real.norm_eq_abs]; simp [θ, abs_mul, mul_assoc]
        _ ≤ C_J * (M2 * √(1 - F d) * |α d|) := by
            refine mul_le_mul hJ_le (mul_le_mul_of_nonneg_right hH_le (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              ((abs_nonneg _).trans hJ_le)
        _ ≤ C_J * (M2 * (√2 * w d) * |α d|) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqrt_le hM2_nn) (abs_nonneg _))
              ((abs_nonneg _).trans hJ_le)
        _ = C_J * M2 * √2 * |w d * α d| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    · simpa using (tendsto_const_nhds (x := C_J * M2 * √2)).mul htail_w.1.norm
  have hlim_bot : Tendsto (fun c ↦ θ c * α c) atBot (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun c ↦ C_J * M2 * √2 * |w c * α c|) ?_ ?_
    · filter_upwards [(tendsto_cdf_atBot ν).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with c hc
      have hH_le : |H c| ≤ M2 * √(F c) := abs_setIntegral_Iic_le_l2_mul_sqrt_cdf hψ_mem c
      have hsqrt_le : √(F c) ≤ √2 * w c := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        refine Real.sqrt_le_sqrt ?_
        have h0 : 0 ≤ F c := cdf_nonneg ν c
        have h1 : F c ≤ 1 / 2 := (mem_Iio.mp hc).le
        nlinarith
      have hJ_le : |m c| ≤ C_J := by simpa [m, Real.norm_eq_abs] using hC_J (F c) (hF_ran c)
      have hM2_nn : 0 ≤ M2 := Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _
      calc ‖θ c * α c‖ = |m c| * (|H c| * |α c|) := by
            rw [Real.norm_eq_abs]; simp [θ, abs_mul, mul_assoc]
        _ ≤ C_J * (M2 * √(F c) * |α c|) := by
            refine mul_le_mul hJ_le (mul_le_mul_of_nonneg_right hH_le (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              ((abs_nonneg _).trans hJ_le)
        _ ≤ C_J * (M2 * (√2 * w c) * |α c|) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqrt_le hM2_nn) (abs_nonneg _))
              ((abs_nonneg _).trans hJ_le)
        _ = C_J * M2 * √2 * |w c * α c| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    · simpa using (tendsto_const_nhds (x := C_J * M2 * √2)).mul htail_w.2.norm
  have hdθ_mem : MemLp dθ 2 ν := (hmψ_mem.add hHdJ_mem).neg
  have hαdθ_int : Integrable (fun z ↦ -(α z * dθ z)) ν :=
    (hα_mem.integrable_mul hdθ_mem).neg
  have hlim_int : Tendsto (fun p : ℝ × ℝ ↦ -(∫ z in Ioc p.1 p.2, α z * dθ z ∂ν))
      (atBot ×ˢ atTop) (𝓝 (∫ z, -(α z * dθ z) ∂ν)) := by
    simp_rw [← integral_neg, ← integral_indicator measurableSet_Ioc]
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖-(α z * dθ z)‖)
      (Eventually.of_forall fun p ↦ hαdθ_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun p ↦ ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ Ioc p.1 p.2
        · simp only [Set.indicator_of_mem hz, le_refl]
        · simp only [Set.indicator_of_notMem hz, norm_zero, norm_nonneg])
      hαdθ_int.norm (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [(eventually_lt_atBot z).prod_mk (eventually_ge_atTop z)] with p hp
    exact (Set.indicator_of_mem (mem_Ioc.mpr ⟨hp.1, hp.2⟩) (fun t ↦ -(α t * dθ t))).symm
  have hlim_outer : Tendsto (fun p : ℝ × ℝ ↦ localStieltjesIntegral θ α p.1 p.2)
      (atBot ×ˢ atTop) (𝓝 (∫ z, -(α z * dθ z) ∂ν)) := by
    have hcomb : Tendsto (fun p : ℝ × ℝ ↦
        θ p.2 * α p.2 - θ p.1 * α p.1 - ∫ z in Ioc p.1 p.2, α z * dθ z ∂ν)
        (atBot ×ˢ atTop) (𝓝 (0 - 0 + ∫ z, -(α z * dθ z) ∂ν)) :=
      (((hlim_top.comp tendsto_snd).sub (hlim_bot.comp tendsto_fst)).add hlim_int).congr fun p ↦ by
        dsimp only [Function.comp_apply]; ring
    rw [sub_zero, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [(eventually_le_atBot (0 : ℝ)).prod_mk (eventually_ge_atTop (0 : ℝ))] with p hp
    have h12 : p.1 ≤ p.2 := hp.1.trans hp.2
    rw [localStieltjesIntegral_ibp_continuous hθ_bv hθ_cont hα_bv hα_rc h12,
      localStieltjesIntegral_eq_setIntegral_of_sub_eq hθ_bv
        (fun z ↦ hθ_cont.continuousAt.continuousWithinAt) hdθ_int hθ_sub h12]
  have hvar_eq : ∫ z, -(α z * dθ z) ∂ν = Var[ψ; ν] := by
    have hα_m_ψ : Integrable (fun z ↦ α z * (m z * ψ z)) ν :=
      hα_mem.integrable_mul hmψ_mem
    have hα_H_dJ : Integrable (fun z ↦ α z * (H z * deriv J (F z))) ν :=
      hα_mem.integrable_mul hHdJ_mem
    have hsplit : ∫ z, -(α z * dθ z) ∂ν =
        (∫ z, α z * (m z * ψ z) ∂ν) + ∫ z, α z * (H z * deriv J (F z)) ∂ν := by
      have heq : (fun z ↦ -(α z * dθ z)) =
          fun z ↦ α z * (m z * ψ z) + α z * (H z * deriv J (F z)) := by
        ext z; dsimp only [dθ]; ring
      rw [heq, integral_add hα_m_ψ hα_H_dJ]
    have hg_int : Integrable (fun z ↦ deriv J (F z) * α z) ν :=
      (memLp_two_mul_comp_cdf hJ_deriv hα_mem).integrable one_le_two
    let K : ℝ × ℝ → ℝ := fun p ↦
      (if p.1 ≤ p.2 then (1 : ℝ) else 0) * ψ p.1 * (deriv J (F p.2) * α p.2)
    have hK_meas : AEStronglyMeasurable K (ν.prod ν) := by
      have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
        measurableSet_le measurable_fst measurable_snd
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then (1 : ℝ) else 0) :=
        Measurable.ite hs measurable_const measurable_const
      exact ((hm1.aestronglyMeasurable.mul
        (hψ_int.aestronglyMeasurable.comp_measurePreserving measurePreserving_fst)).mul
        (hg_int.aestronglyMeasurable.comp_measurePreserving measurePreserving_snd))
    have hK_int : Integrable K (ν.prod ν) := by
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦ |ψ p.1| * |deriv J (F p.2) * α p.2|)
          (ν.prod ν) := hψ_int.norm.mul_prod hg_int.norm
      refine hprod_int.mono' hK_meas (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp only [K]
      rw [abs_mul, abs_mul]
      by_cases hp : p.1 ≤ p.2
      · simp only [ite_eq_left hp, abs_one, one_mul, le_refl]
      · simp only [ite_eq_right hp, abs_zero, zero_mul]
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hfub : ∫ z, α z * (H z * deriv J (F z)) ∂ν =
        ∫ x, ψ x * (∫ z, (if x ≤ z then (1 : ℝ) else 0) * (deriv J (F z) * α z) ∂ν) ∂ν := by
      have hslice1 : ∀ z, α z * (H z * deriv J (F z)) = ∫ x, K (x, z) ∂ν := fun z ↦ by
        have hind : ∫ x, (if x ≤ z then (1 : ℝ) else 0) * ψ x ∂ν = H z := by
          dsimp only [H]
          rw [← integral_indicator measurableSet_Iic]
          congr 1; ext x; by_cases hx : x ≤ z <;> simp [hx]
        simp_rw [show ∀ x, K (x, z) =
          (deriv J (F z) * α z) * ((if x ≤ z then (1 : ℝ) else 0) * ψ x) from fun x ↦ by
            dsimp only [K]; ring]
        rw [integral_const_mul, hind]
        ring
      have hslice2 : ∀ x, ψ x * (∫ z, (if x ≤ z then (1 : ℝ) else 0) * (deriv J (F z) * α z) ∂ν) =
          ∫ z, K (x, z) ∂ν := fun x ↦ by
        dsimp only [K]
        simp_rw [show ∀ z, (if x ≤ z then (1 : ℝ) else 0) * ψ x * (deriv J (F z) * α z) =
          ψ x * ((if x ≤ z then (1 : ℝ) else 0) * (deriv J (F z) * α z)) from fun z ↦ by ring,
          integral_const_mul]
      simp_rw [hslice1]
      rw [← integral_prod_symm K hK_int, integral_prod K hK_int]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (hslice2 x).symm)
    have hc_orth : ∫ x, ψ x * (-(∫ y, J (F y) * α y ∂ν) -
        ∫ z, F z * (deriv J (F z) * α z) ∂ν) ∂ν = 0 := by
      rw [integral_mul_const, hψ_zero, zero_mul]
    have hψ_sq : ∫ x, ψ x ^ 2 ∂ν =
        (∫ x, α x * (m x * ψ x) ∂ν) + ∫ z, α z * (H z * deriv J (F z)) ∂ν := by
      have hsub_int : Integrable (fun x ↦ ψ x * (m x * α x)) ν :=
        hα_m_ψ.congr (ae_of_all _ fun x ↦ by ring)
      have hadd_int : Integrable
          (fun x ↦ ψ x * ∫ z, (if x ≤ z then (1 : ℝ) else 0) * (deriv J (F z) * α z) ∂ν) ν :=
        (hK_int.integral_prod_left).congr (ae_of_all _ fun x ↦ by
          dsimp only [K]
          simp_rw [show ∀ z, (if x ≤ z then (1 : ℝ) else 0) * ψ x * (deriv J (F z) * α z) =
            ψ x * ((if x ≤ z then (1 : ℝ) else 0) * (deriv J (F z) * α z)) from fun z ↦ by ring,
            integral_const_mul])
      have hc1_int : Integrable (fun x ↦ ψ x * (-(∫ y, J (F y) * α y ∂ν) -
          ∫ z, F z * (deriv J (F z) * α z) ∂ν)) ν := hψ_int.mul_const _
      have heq_ψ : (fun x ↦ ψ x ^ 2) =
          fun x ↦ ψ x * (m x * α x) +
            ψ x * (∫ z, (if x ≤ z then (1 : ℝ) else 0) * (deriv J (F z) * α z) ∂ν) +
            ψ x * (-(∫ y, J (F y) * α y ∂ν) - ∫ z, F z * (deriv J (F z) * α z) ∂ν) := by
        ext x
        have hF_g_int : Integrable (fun z ↦ F z * (deriv J (F z) * α z)) ν :=
          ((memLp_two_mul_comp_cdf (continuousOn_id.mul hJ_deriv) hα_mem).integrable
            one_le_two).congr (ae_of_all _ fun z ↦ by dsimp; ring)
        have h1_g_int : Integrable (fun z ↦ (if x ≤ z then (1 : ℝ) else 0) * (deriv J (F z) * α z))
            ν := by
          refine hg_int.norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
          · exact ((Measurable.ite (measurableSet_Ici : MeasurableSet (Ici x))
              (measurable_const (a := (1 : ℝ))) measurable_const).aestronglyMeasurable.mul
              hg_int.aestronglyMeasurable)
          · by_cases hx : x ≤ z
            · simp only [ite_eq_left hx, one_mul, le_refl]
            · simp only [ite_eq_right hx, zero_mul, norm_zero, norm_nonneg]
        have hdiff : ∫ z, ((if x ≤ z then (1 : ℝ) else 0) - F z) * deriv J (F z) * α z ∂ν =
            (∫ z, (if x ≤ z then (1 : ℝ) else 0) * (deriv J (F z) * α z) ∂ν) -
              ∫ z, F z * (deriv J (F z) * α z) ∂ν := by
          rw [← integral_sub h1_g_int hF_g_int]
          congr 1; ext z; ring
        have hψx : ψ x = m x * α x - ∫ y, J (F y) * α y ∂ν +
            ((∫ z, (if x ≤ z then (1 : ℝ) else 0) * (deriv J (F z) * α z) ∂ν) -
              ∫ z, F z * (deriv J (F z) * α z) ∂ν) := by
          rw [← hdiff]; simp only [ψ, sandstromInfluence_def, F, m]
        rw [sq]
        conv_lhs => rhs; rw [hψx]
        ring
      have hadd_sub : Integrable (fun x ↦ ψ x * (m x * α x) +
          ψ x * ∫ z, (if x ≤ z then (1 : ℝ) else 0) * (deriv J (F z) * α z) ∂ν) ν :=
        hsub_int.add hadd_int
      rw [heq_ψ, integral_add hadd_sub hc1_int, hc_orth, add_zero,
        integral_add hsub_int hadd_int, ← hfub]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hsplit, ← hψ_sq, variance_of_integral_eq_zero hψ_mem.aemeasurable hψ_zero]
  rw [hvar_eq] at hlim_outer
  exact ImproperStieltjesIntegrable.hasLimit hlim_outer

/-- **Non-vacuity witness for `sandstromConcomitantVar11_eq_variance`**: on
`unitUniformMeasure`, `J := id`, and `α := id`, all regularity hypotheses hold simultaneously with
$\sigma_{11}^2 = \mathrm{Var}(\psi_1) = 1/45$, where $\psi_1(z) = z^2 / 2 - 1 / 6$ on $[0, 1]$. -/
theorem sandstromInfluence_witness :
    let ν : Measure ℝ := unitUniformMeasure
    let J : ℝ → ℝ := id
    let α : ℝ → ℝ := id
    ImproperStieltjesIntegrable
        (fun z ↦ improperStieltjesIntegral
          (fun x ↦ (min (cdf ν x) (cdf ν z) - cdf ν x * cdf ν z) *
            J (cdf ν x) * J (cdf ν z)) α) α ∧
      improperStieltjesIntegral
          (fun z ↦ improperStieltjesIntegral
            (fun x ↦ (min (cdf ν x) (cdf ν z) - cdf ν x * cdf ν z) *
              J (cdf ν x) * J (cdf ν z)) α) α = 1 / 45 ∧
      Var[sandstromInfluence ν J α; ν] = 1 / 45 := by
  intro ν J α
  dsimp only [ν, J, α]
  have hJ_diff : DifferentiableOn ℝ id (Icc (0 : ℝ) 1) := differentiable_id.differentiableOn
  have hJ_deriv : ContinuousOn (deriv (id : ℝ → ℝ)) (Icc 0 1) := by
    rw [deriv_id']; exact continuousOn_const
  have hα_bv : IsLocallyBV (id : ℝ → ℝ) := monotone_id.isLocallyBV
  have hα_rc : ∀ x : ℝ, ContinuousWithinAt id (Ici x) x := fun x ↦
    continuous_id.continuousWithinAt
  have hα_mem : MemLp (id : ℝ → ℝ) 2 unitUniformMeasure :=
    memLp_of_bounded (a := (0 : ℝ)) (b := 1) ae_mem_Icc_unitUniformMeasure
      aestronglyMeasurable_id 2
  have hwt_int : Integrable (fun x : ℝ ↦ √(cdf unitUniformMeasure x *
      (1 - cdf unitUniformMeasure x))) volume := by
    have hdom : Integrable ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Icc])).integrable_indicator
        measurableSet_Icc
    have hm :
        Measurable (fun x : ℝ ↦ √(cdf unitUniformMeasure x * (1 - cdf unitUniformMeasure x))) :=
      ((cdf unitUniformMeasure).mono.measurable.mul
        (measurable_const.sub (cdf unitUniformMeasure).mono.measurable)).sqrt
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), cdf_unitUniformMeasure]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, min_eq_left hx.2, max_eq_right hx.1]
      exact Real.sqrt_le_one.mpr (by nlinarith [hx.1, hx.2])
    · rw [Set.indicator_of_notMem hx]
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx0 | hx1
      · rw [min_eq_left (hx0.le.trans zero_le_one), max_eq_left hx0.le, zero_mul, Real.sqrt_zero]
      · rw [min_eq_right hx1.le, max_eq_right zero_le_one, sub_self, mul_zero, Real.sqrt_zero]
  have hα_wt : ImproperStieltjesIntegrable
      (fun x ↦ √(cdf unitUniformMeasure x * (1 - cdf unitUniformMeasure x))) id := by
    have hid : (id : ℝ → ℝ) = fun x : ℝ ↦ (1 : ℝ) * x := funext fun x ↦ (one_mul x).symm
    rw [hid]
    exact (improperStieltjesIntegral_const_mul_id 1 hwt_int).1
  obtain ⟨hint, heq⟩ := sandstromConcomitantVar11_eq_variance hJ_diff hJ_deriv hα_bv hα_rc hα_mem
    hα_wt
  have hψ_ae : ∀ z ∈ Icc (0 : ℝ) 1,
      sandstromInfluence unitUniformMeasure id id z = z ^ 2 / 2 - 1 / 6 := fun z hz ↦ by
    have hd : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := deriv_id'
    have hF_id : ∀ x ∈ Icc (0 : ℝ) 1, cdf unitUniformMeasure x = x := fun x hx ↦ by
      rw [cdf_unitUniformMeasure, min_eq_left hx.2, max_eq_right hx.1]
    have hI1 : ∫ x, cdf unitUniformMeasure x * x ∂unitUniformMeasure = 1 / 3 := by
      have heq1 : (fun x : ℝ ↦ cdf unitUniformMeasure x * x) =ᵐ[unitUniformMeasure]
          fun x : ℝ ↦ x ^ 2 := by
        filter_upwards [ae_mem_Icc_unitUniformMeasure] with x hx
        simp only [hF_id x hx, sq]
      rw [integral_congr_ae heq1, integral_unitUniformMeasure, integral_pow]
      norm_num
    have hI2 : ∫ x, ((if z ≤ x then (1 : ℝ) else 0) - cdf unitUniformMeasure x) *
          deriv (id : ℝ → ℝ) (cdf unitUniformMeasure x) * x ∂unitUniformMeasure =
        1 / 6 - z ^ 2 / 2 := by
      have hsing : ∀ᵐ x ∂unitUniformMeasure, x ≠ z :=
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton z)
      have heq2 : (fun x : ℝ ↦ ((if z ≤ x then (1 : ℝ) else 0) - cdf unitUniformMeasure x) *
            deriv (id : ℝ → ℝ) (cdf unitUniformMeasure x) * x) =ᵐ[unitUniformMeasure]
          fun x : ℝ ↦ (Ioi z).indicator (fun x : ℝ ↦ x) x - x ^ 2 := by
        filter_upwards [ae_mem_Icc_unitUniformMeasure, hsing] with x hx hxz
        simp only [hd, hF_id x hx, mul_one]
        rcases lt_or_gt_of_ne hxz with hlt | hgt
        · rw [ite_eq_right (not_le.mpr hlt),
            Set.indicator_of_notMem (by simpa [mem_Ioi] using hlt.le)]
          ring
        · rw [ite_eq_left hgt.le, Set.indicator_of_mem (by simpa [mem_Ioi] using hgt)]
          ring
      have hint_ind : IntervalIntegrable (fun x : ℝ ↦ (Ioi z).indicator (fun x : ℝ ↦ x) x)
          volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact (continuous_id.continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self).indicator measurableSet_Ioi
      have hint_0z : IntervalIntegrable (fun x : ℝ ↦ (Ioi z).indicator (fun x : ℝ ↦ x) x)
          volume 0 z := hint_ind.mono_set (uIcc_subset_uIcc_left (by simp [hz.1, hz.2]))
      have hint_z1 : IntervalIntegrable (fun x : ℝ ↦ (Ioi z).indicator (fun x : ℝ ↦ x) x)
          volume z 1 := hint_ind.mono_set (uIcc_subset_uIcc_right (by simp [hz.1, hz.2]))
      have hp1 : ∫ x in (0 : ℝ)..z, (Ioi z).indicator (fun x : ℝ ↦ x) x = 0 := by
        rw [intervalIntegral.integral_of_le hz.1]
        have heq0 : EqOn (fun x : ℝ ↦ (Ioi z).indicator (fun x : ℝ ↦ x) x) (fun _ ↦ 0)
            (Ioc 0 z) := fun x hx ↦ Set.indicator_of_notMem (not_lt.mpr hx.2) _
        rw [setIntegral_congr_fun measurableSet_Ioc heq0, setIntegral_const, smul_eq_mul, mul_zero]
      have hp2 : ∫ x in z..1, (Ioi z).indicator (fun x : ℝ ↦ x) x = (1 - z ^ 2) / 2 := by
        rw [intervalIntegral.integral_of_le hz.2]
        have heqz : EqOn (fun x : ℝ ↦ (Ioi z).indicator (fun x : ℝ ↦ x) x) (fun t ↦ t)
            (Ioc z 1) := fun x hx ↦ Set.indicator_of_mem hx.1 _
        rw [setIntegral_congr_fun measurableSet_Ioc heqz, ← intervalIntegral.integral_of_le hz.2,
          integral_id]
        ring
      have hpiece : ∫ x in (0 : ℝ)..1, (Ioi z).indicator (fun x : ℝ ↦ x) x = (1 - z ^ 2) / 2 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_0z hint_z1, hp1, hp2, zero_add]
      rw [integral_congr_ae heq2, integral_unitUniformMeasure,
        intervalIntegral.integral_sub hint_ind (continuous_pow 2 |>.intervalIntegrable 0 1),
        hpiece, integral_pow]
      norm_num; ring
    rw [sandstromInfluence_def]
    dsimp only [id_eq]
    rw [hF_id z hz, hI1, hI2]
    ring
  have hvar_val :
      Var[sandstromInfluence unitUniformMeasure id id; unitUniformMeasure] = 1 / 45 := by
    have hψ_mem : MemLp (sandstromInfluence unitUniformMeasure id id) 2 unitUniformMeasure :=
      memLp_two_sandstromInfluence hJ_diff hJ_deriv hα_mem
    have hψ_zero : ∫ x, sandstromInfluence unitUniformMeasure id id x ∂unitUniformMeasure = 0 :=
      integral_sandstromInfluence hJ_diff hJ_deriv hα_mem
    rw [variance_of_integral_eq_zero hψ_mem.aemeasurable hψ_zero]
    have hsq_ae :
        (fun z : ℝ ↦ sandstromInfluence unitUniformMeasure id id z ^ 2) =ᵐ[unitUniformMeasure]
        fun z : ℝ ↦ z ^ 4 / 4 - z ^ 2 / 6 + 1 / 36 := by
      filter_upwards [ae_mem_Icc_unitUniformMeasure] with z hz
      rw [hψ_ae z hz]; ring
    rw [integral_congr_ae hsq_ae, integral_unitUniformMeasure]
    have hp4 : IntervalIntegrable (fun z : ℝ ↦ z ^ 4 / 4) volume 0 1 :=
      ((continuous_pow 4).div_const 4).intervalIntegrable 0 1
    have hp2 : IntervalIntegrable (fun z : ℝ ↦ z ^ 2 / 6) volume 0 1 :=
      ((continuous_pow 2).div_const 6).intervalIntegrable 0 1
    have hc : IntervalIntegrable (fun _ : ℝ ↦ (1 / 36 : ℝ)) volume 0 1 :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add (hp4.sub hp2) hc, intervalIntegral.integral_sub hp4 hp2,
      intervalIntegral.integral_div, intervalIntegral.integral_div, integral_pow, integral_pow,
      intervalIntegral.integral_const]
    norm_num
  exact ⟨hint, heq.trans hvar_val, hvar_val⟩

end ProbabilityTheory

end
