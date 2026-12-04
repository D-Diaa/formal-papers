/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.Concentration.TalagrandConvex
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.EmpiricalProcess.Bracketing
public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.EmpiricalProcess.DudleyContinuity
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.HalfspaceVC
public import PaperLib.Probability.EmpiricalProcess.L2VCCovering
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import PaperLib.Probability.EmpiricalProcess.UniformEntropy
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Statistics.HighDimensional.EmpiricalChaining
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.Concentration.Hoeffding
import PaperLib.Probability.Concentration.TalagrandExpMoment
import PaperLib.Probability.FunctionalLimit.MarginalConvergence
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Concentration Inequalities, VC Bounds, and Dudley Entropy Chaining

High-dimensional concentration inequalities, empirical-process symmetrization and contraction,
Vapnik–Chervonenkis combinatorial and uniform Glivenko–Cantelli bounds, and Dudley's metric-entropy
chaining expectation inequality on pseudometric spaces, built directly on canonical `Mathlib` and
`PaperLib` carriers (`ProbabilityTheory.HasSubgaussianMGF`,
`ProbabilityTheory.populationRademacherComplexity`, `ProbabilityTheory.vcDim`,
`Metric.coveringNumber`, and `ProbabilityTheory.IsSubgaussianIncrementProcess`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Sec. 1**: `Statistics.IsSubExponential`, `Statistics.hasSubgaussianMGF_isSubExponential`,
  `Statistics.IsSubExponential.integral_eq_zero`.
- **Sec. 2**: `Statistics.subGaussian_subExponential_tails`.
- **Sec. 3**: `Statistics.mcdiarmid_bounded_differences`,
  `Statistics.talagrand_convexDistance_concentration`.
- **Sec. 4**: `Statistics.gineZinn_symmetrization_contraction`.
- **Sec. 5**: `Statistics.sauer_shelah_perles`, `Statistics.vc_rademacher_glivenkoCantelli`.
- **Sec. 6**: `Statistics.dudley_entropy_integral_le`,
  `Statistics.dudley_entropy_integral_countable_le`,
  `Statistics.dudley_entropy_integral_continuous_le`,
  `Statistics.exists_dudley_entropy_integral_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Statistics

/-! ### 1. Sub-Exponential Random Variables -/

section CoreDefinitions

/-- A real random variable `X` is `(ν^2, b)`-sub-exponential under `P` if
`∫ ω, exp (lam * X ω) ∂P ≤ exp (lam ^ 2 * ν ^ 2 / 2)` whenever `b * |lam| < 1`. -/
def IsSubExponential {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (ν b : ℝ) : Prop :=
  (∀ lam : ℝ, b * |lam| < 1 → Integrable (fun ω ↦ Real.exp (lam * X ω)) P) ∧
    ∀ lam : ℝ, b * |lam| < 1 →
      ∫ ω, Real.exp (lam * X ω) ∂P ≤ Real.exp (lam ^ 2 * ν ^ 2 / 2)

/-- Definitional expansion of `IsSubExponential`. -/
lemma isSubExponential_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (ν b : ℝ) :
    IsSubExponential P X ν b =
      ((∀ lam : ℝ, b * |lam| < 1 → Integrable (fun ω ↦ Real.exp (lam * X ω)) P) ∧
        ∀ lam : ℝ, b * |lam| < 1 →
          ∫ ω, Real.exp (lam * X ω) ∂P ≤ Real.exp (lam ^ 2 * ν ^ 2 / 2)) := by rfl

/-- Characterization of `IsSubExponential`. -/
@[simp, grind =]
theorem isSubExponential_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {ν b : ℝ} :
    IsSubExponential P X ν b ↔
      (∀ lam : ℝ, b * |lam| < 1 → Integrable (fun ω ↦ Real.exp (lam * X ω)) P) ∧
        ∀ lam : ℝ, b * |lam| < 1 →
          ∫ ω, Real.exp (lam * X ω) ∂P ≤ Real.exp (lam ^ 2 * ν ^ 2 / 2) := Iff.rfl

/-- Every `σ^2`-sub-Gaussian variable is `(σ^2, b)`-sub-exponential for every `b : ℝ`. -/
theorem hasSubgaussianMGF_isSubExponential {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σ : ℝ} (h : ProbabilityTheory.HasSubgaussianMGF X (Real.toNNReal (σ ^ 2)) P)
    (b : ℝ) :
    IsSubExponential P X σ b := by
  refine ⟨fun lam _ ↦ h.integrable_exp_mul lam, fun lam _ ↦ (h.mgf_le lam).trans_eq ?_⟩
  congr 1; rw [Real.coe_toNNReal _ (sq_nonneg σ)]; ring

/-- Every `(ν^2, b)`-sub-exponential variable on a probability space has expectation zero. -/
theorem IsSubExponential.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {ν b : ℝ} (h : IsSubExponential P X ν b) :
    ∫ ω, X ω ∂P = 0 := by
  rw [isSubExponential_iff] at h
  set r : ℝ := (max b 0 + 1)⁻¹
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hsmall : ∀ lam : ℝ, |lam| < r → b * |lam| < 1 := fun lam hlam ↦ by
    calc b * |lam| ≤ max b 0 * |lam| := mul_le_mul_of_nonneg_right (le_max_left b 0) (abs_nonneg _)
      _ ≤ max b 0 * r := mul_le_mul_of_nonneg_left hlam.le (le_max_right b 0)
      _ < 1 := by dsimp [r]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith
  have hX_int : Integrable X P := integrable_of_mem_interior_integrableExpSet <|
    mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset
      (Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos)
      fun lam hl ↦ h.1 lam (hsmall lam (abs_lt.mpr hl))
  have hbound : ∀ lam : ℝ, |lam| < r → lam * ∫ ω, X ω ∂P ≤ lam ^ 2 * ν ^ 2 / 2 := fun lam hlam ↦ by
    set μX : ℝ := ∫ ω', X ω' ∂P
    have hpt : ∀ ω, Real.exp (lam * μX) * (1 + lam * (X ω - μX)) ≤ Real.exp (lam * X ω) :=
      fun ω ↦
        (mul_le_mul_of_nonneg_left
          (show 1 + lam * (X ω - μX) ≤ Real.exp (lam * (X ω - μX)) by
            linarith [Real.add_one_le_exp (lam * (X ω - μX))])
          (Real.exp_nonneg _)).trans_eq
          (by rw [← Real.exp_add, show lam * μX + lam * (X ω - μX) = lam * X ω by ring])
    have hint1 : Integrable (fun ω ↦ Real.exp (lam * μX) * (1 + lam * (X ω - μX))) P :=
      ((integrable_const _).add ((hX_int.sub (integrable_const _)).const_mul _)).const_mul _
    have hj : Real.exp (lam * μX) ≤ ∫ ω, Real.exp (lam * X ω) ∂P := by
      refine (integral_mono hint1 (h.1 lam (hsmall lam hlam)) hpt).trans_eq' ?_
      have hint_sub : Integrable (fun ω ↦ lam * (X ω - μX)) P :=
        (hX_int.sub (integrable_const μX)).const_mul lam
      rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_sub,
        integral_const, probReal_univ, smul_eq_mul, mul_one,
        integral_const_mul, integral_sub hX_int (integrable_const μX),
        integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, add_zero, mul_one]
    exact Real.exp_le_exp.mp (hj.trans (h.2 lam (hsmall lam hlam)))
  have hpos_le : ∀ lam ∈ Ioo 0 r, ∫ ω, X ω ∂P ≤ lam * ν ^ 2 / 2 := fun lam hl ↦
    le_of_mul_le_mul_left
      (by convert hbound lam (by rw [abs_of_pos hl.1]; exact hl.2) using 1; ring) hl.1
  have hneg_ge : ∀ lam ∈ Ioo 0 r, -(lam * ν ^ 2 / 2) ≤ ∫ ω, X ω ∂P := fun lam hl ↦
    le_of_mul_le_mul_left (by
      have h1 := hbound (-lam) (by rw [abs_neg, abs_of_pos hl.1]; exact hl.2)
      linarith [show (-lam) * ∫ ω, X ω ∂P ≤ lam ^ 2 * ν ^ 2 / 2 by convert h1 using 1; ring]) hl.1
  have ht1 : Tendsto (fun lam : ℝ ↦ lam * ν ^ 2 / 2) (𝓝[>] 0) (𝓝 0) :=
    ((Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by simp)
  have ht2 : Tendsto (fun lam : ℝ ↦ -(lam * ν ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by simp)
  exact le_antisymm
    (ge_of_tendsto ht1 (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr_pos) hpos_le))
    (le_of_tendsto ht2 (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr_pos) hneg_ge))

end CoreDefinitions

/-! ### 2. Sub-Gaussian Hoeffding and Sub-Exponential Bernstein Tail Bounds -/

section SubGaussianSubExponentialTails

private theorem measureReal_sum_ge_le_of_isSubExponential {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι} {ν : ι → ℝ} {b : ℝ}
    (hb : 0 < b) (hindep : iIndepFun X P)
    (hsub : ∀ i ∈ s, IsSubExponential P (X i) (ν i) b)
    (hV : 0 < ∑ i ∈ s, ν i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(1 / 2) * min (t ^ 2 / (∑ i ∈ s, ν i ^ 2)) (t / b)) := by
  simp_rw [isSubExponential_iff] at hsub
  set V : ℝ := ∑ i ∈ s, ν i ^ 2
  have hchernoff : ∀ lam : ℝ, 0 ≤ lam → lam < 1 / b →
      P.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-lam * t + lam ^ 2 * V / 2) := by
    intro lam hlam0 hlam_lt
    have hblam : b * |lam| < 1 := by
      rw [abs_of_nonneg hlam0]; exact (lt_div_iff₀' hb).mp hlam_lt
    classical
    have hexp_eq : (fun ω ↦ Real.exp (lam * ∑ i ∈ s, X i ω)) =
        fun ω ↦ ∏ i : s, Real.exp (lam * X i.1 ω) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum, Finset.prod_coe_sort s (fun i ↦ Real.exp (lam * X i ω))]
    let Y : s → Ω → ℝ := fun i ω ↦ Real.exp (lam * X i.1 ω)
    have hY_indep : iIndepFun Y P :=
      (hindep.precomp Subtype.val_injective).comp
        (fun _ x ↦ Real.exp (lam * x)) (fun _ ↦ (measurable_const.mul measurable_id).exp)
    have hY_int : ∀ i : s, Integrable (Y i) P := fun i ↦ (hsub i.1 i.2).1 lam hblam
    have hY_aem : ∀ i : s, AEMeasurable (Y i) P := fun i ↦ (hY_int i).aemeasurable
    have hprod_aux : ∀ t' : Finset s,
        Integrable (fun ω ↦ ∏ i ∈ t', Y i ω) P ∧
          ∫ ω, ∏ i ∈ t', Y i ω ∂P = ∏ i ∈ t', ∫ ω, Y i ω ∂P := by
      intro t'
      induction t' using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, integrable_const, integral_const, probReal_univ, smul_eq_mul,
          mul_one, and_self]
      | @insert a t' ha ih =>
        obtain ⟨hint_t', hEq_t'⟩ := ih
        have hind0 : IndepFun (∏ i ∈ t', Y i) (Y a) P :=
          hY_indep.indepFun_finsetProd_of_notMem₀ hY_aem ha
        have hind : IndepFun (fun ω ↦ ∏ i ∈ t', Y i ω) (Y a) P := by
          convert hind0 using 1
          ext ω; simp [Finset.prod_apply]
        have hmul_int : Integrable (fun ω ↦ (∏ i ∈ t', Y i ω) * Y a ω) P :=
          ProbabilityTheory.IndepFun.integrable_mul hind hint_t' (hY_int a)
        have hmul_eq : ∫ ω, (∏ i ∈ t', Y i ω) * Y a ω ∂P =
            (∫ ω, ∏ i ∈ t', Y i ω ∂P) * ∫ ω, Y a ω ∂P :=
          ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
            hint_t'.aestronglyMeasurable (hY_int a).aestronglyMeasurable
        exact ⟨by simpa [Finset.prod_insert ha, mul_comm] using hmul_int,
          by simpa [Finset.prod_insert ha, mul_comm, hEq_t'] using hmul_eq⟩
    have hint_sum : Integrable (fun ω ↦ Real.exp (lam * ∑ i ∈ s, X i ω)) P :=
      hexp_eq ▸ (hprod_aux Finset.univ).1
    have hmgf_sum : mgf (fun ω ↦ ∑ i ∈ s, X i ω) P lam ≤ Real.exp (lam ^ 2 * V / 2) := by
      rw [mgf, hexp_eq, (hprod_aux Finset.univ).2]
      have hprod_eq : (∏ i : s, ∫ ω, Y i ω ∂P) = ∏ i ∈ s, ∫ ω, Real.exp (lam * X i ω) ∂P :=
        Finset.prod_coe_sort s (fun i ↦ ∫ ω, Real.exp (lam * X i ω) ∂P)
      rw [hprod_eq]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg)
        fun i hi ↦ (hsub i hi).2 lam hblam).trans_eq ?_
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_div, ← Finset.mul_sum]
    exact (measure_ge_le_exp_mul_mgf t hlam0 hint_sum).trans
      ((mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm)
  have hlim_b : P.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(1 / b) * t + (1 / b) ^ 2 * V / 2) := by
    let seq : ℕ → ℝ := fun k ↦ (1 / b) * (1 - 1 / ((k : ℝ) + 2))
    have hseq_tend : Tendsto seq atTop (𝓝 (1 / b)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ((tendsto_const_nhds (x := 1 / b)).mul (tendsto_const_nhds.sub h1)).trans_eq (by simp)
    refine ge_of_tendsto (((show Continuous (fun u : ℝ ↦ Real.exp (-u * t + u ^ 2 * V / 2))
      by fun_prop).tendsto (1 / b)).comp hseq_tend) (Filter.Eventually.of_forall fun k ↦ ?_)
    have hden : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hfrac : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one hden).mpr (by linarith)
    refine hchernoff (seq k) (mul_nonneg (by positivity) (by linarith)) ?_
    dsimp [seq]
    nlinarith [show (0 : ℝ) < 1 / b by positivity, show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  by_cases hcase : t ≤ V / b
  · rw [min_eq_left (by rw [div_le_div_iff₀ hV hb]; nlinarith [(le_div_iff₀ hb).mp hcase])]
    rcases eq_or_lt_of_le hcase with heq | hlt
    · exact hlim_b.trans_eq (by congr 1; rw [heq]; field_simp [hb.ne', hV.ne']; ring)
    · have hlam_lt : t / V < 1 / b := by
        rw [div_lt_div_iff₀ hV hb]; simpa [one_mul] using (lt_div_iff₀ hb).mp hlt
      exact (hchernoff (t / V) (div_nonneg ht hV.le) hlam_lt).trans_eq
        (by congr 1; field_simp [hV.ne']; ring)
  · push Not at hcase
    rw [min_eq_right (by
      rw [div_le_div_iff₀ hb hV]
      nlinarith [((div_lt_iff₀ hb).mp (by simpa [mul_one] using hcase)).le])]
    have hsq : (1 / b) ^ 2 * V / 2 ≤ t / (2 * b) := by
      rw [show (1 / b) ^ 2 * V / 2 = V / (2 * b ^ 2) by ring,
        show t / (2 * b) = (t * b) / (2 * b ^ 2) by field_simp [hb.ne'],
        div_le_div_iff_of_pos_right (by positivity)]
      exact (div_le_iff₀ hb).mp hcase.le
    have hlin : -(1 / b) * t + (1 / b) ^ 2 * V / 2 ≤ -(1 / 2) * (t / b) := by
      linarith [show -(1 / b) * t = -(t / b) by ring,
        show -(1 / 2) * (t / b) = -(t / b) + t / (2 * b) by ring]
    exact hlim_b.trans (Real.exp_le_exp.mpr hlin)

/-- **Hoeffding's lemma, independent sub-Gaussian tail, and sub-exponential Bernstein tail**. -/
theorem subGaussian_subExponential_tails {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    (∀ (X : Ω → ℝ) (a b : ℝ), AEMeasurable X P → a ≤ b → (∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) →
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P)
        (Real.toNNReal (((b - a) / 2) ^ 2)) P) ∧
    (∀ (X : ι → Ω → ℝ) (s : Finset ι) (σ : ι → ℝ≥0) (t : ℝ),
      iIndepFun X P → (∀ i ∈ s, ProbabilityTheory.HasSubgaussianMGF (X i) (σ i ^ 2) P) →
      0 ≤ t →
      P.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
        Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, (σ i : ℝ) ^ 2))) ∧
    (∀ (X : ι → Ω → ℝ) (s : Finset ι) (ν : ι → ℝ) (b t : ℝ),
      0 < b → iIndepFun X P → (∀ i ∈ s, IsSubExponential P (X i) (ν i) b) →
      0 < ∑ i ∈ s, ν i ^ 2 → 0 ≤ t →
      P.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
        Real.exp (-(1 / 2) * min (t ^ 2 / (∑ i ∈ s, ν i ^ 2)) (t / b))) := by
  refine ⟨fun X a b hX hab hbdd ↦ ?_, fun X s σ t hindep hsub ht ↦ ?_,
    fun X s ν b t hb hindep hsub hV ht ↦
      measureReal_sum_ge_le_of_isSubExponential hb hindep hsub hV ht⟩
  · have hnn : (‖b - a‖₊ / 2) ^ 2 = Real.toNNReal (((b - a) / 2) ^ 2) := NNReal.coe_injective <| by
      rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat,
        Real.norm_of_nonneg (sub_nonneg.mpr hab), Real.coe_toNNReal _ (sq_nonneg _)]
    have hmgf := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hX hbdd
    rwa [hnn] at hmgf
  · refine (ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hindep hsub ht).trans_eq ?_
    push_cast; rfl

end SubGaussianSubExponentialTails

/-! ### 3. McDiarmid Bounded-Differences and Talagrand Convex-Distance Inequalities -/

section McDiarmidAndTalagrand

/-- **McDiarmid's bounded-differences inequality**: for independent measurable `X_i` and measurable
`g` with coordinate oscillations bounded by `c_i`, `g(X) - E[g(X)]` is
`((1/4) ∑ i, c_i^2)`-sub-Gaussian and obeys `P(g(X) - E[g(X)] ≥ t) ≤ exp(-2 t^2 / ∑ i, c_i^2)`. -/
theorem mcdiarmid_bounded_differences {ι Ω : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ i : ι, Ω → α i} (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    {g : (∀ i, α i) → ℝ} (hg : Measurable g) {c : ι → ℝ}
    (hbd : ∀ (i : ι) (x x' : ∀ j, α j), (∀ j, j ≠ i → x j = x' j) → |g x - g x'| ≤ c i) :
    ProbabilityTheory.HasSubgaussianMGF
        (fun ω ↦ g (fun i ↦ X i ω) - ∫ ω', g (fun i ↦ X i ω') ∂P)
        (Real.toNNReal ((1 / 4) * ∑ i, c i ^ 2)) P ∧
      ∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ g (fun i ↦ X i ω) - ∫ ω', g (fun i ↦ X i ω') ∂P} ≤
          Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ by
    have hΩ : (Set.univ : Set Ω).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ by
        have h1 : P Set.univ = 1 := measure_univ
        rw [h, measure_empty] at h1; exact zero_ne_one h1
    obtain ⟨ω₀, _⟩ := hΩ
    have h0 := hbd i (fun j ↦ X j ω₀) (fun j ↦ X j ω₀) fun _ _ ↦ rfl
    simpa only [sub_self, abs_zero] using h0
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (X i)
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨by rw [Measure.map_apply (hX i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let φ : Ω → ∀ i, α i := fun ω i ↦ X i ω
  have hφ_meas : Measurable φ := Measurable.of_eval hX
  have hmap : P.map φ = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable).mp hindep
  have hmean : ∫ ω', g (φ ω') ∂P = ∫ y, g y ∂Measure.pi μ := by
    rw [← hmap, integral_map hφ_meas.aemeasurable hg.aestronglyMeasurable]
  have hbd' : ProbabilityTheory.HasBoundedDifferences g c :=
    ProbabilityTheory.hasBoundedDifferences_iff.mpr hbd
  have hmgf_pi := hbd'.hasSubgaussianMGF_sub_integral μ hg
  have hproxy : (∑ i : ι, (c i).toNNReal ^ 2 / 4) =
      Real.toNNReal ((1 / 4) * ∑ i, c i ^ 2) := NNReal.coe_injective <| by
    have hsum_nn : 0 ≤ (1 / 4 : ℝ) * ∑ i, c i ^ 2 := by positivity
    rw [Real.coe_toNNReal _ hsum_nn]
    push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.coe_toNNReal (c i) (hc_nn i)]; ring
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [← hproxy]
    let m : ℝ := ∫ y, g y ∂Measure.pi μ
    have hm_fn : ∀ lam : ℝ, Measurable fun y : ∀ i, α i ↦ Real.exp (lam * (g y - m)) := fun lam ↦
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).measurable.comp hg
    have hint_map : ∀ lam : ℝ, Integrable (fun y : ∀ i, α i ↦ Real.exp (lam * (g y - m)))
        (P.map φ) := fun lam ↦ by
      rw [hmap]; exact hmgf_pi.integrable_exp_mul lam
    refine ⟨fun lam ↦ ?_, fun lam ↦ ?_⟩
    · have hint_comp := (integrable_map_measure (hm_fn lam).aestronglyMeasurable
        hφ_meas.aemeasurable).mp (hint_map lam)
      simpa only [Function.comp_def, φ, m, hmean] using hint_comp
    · rw [mgf]
      have heq : ∫ ω, Real.exp (lam * (g (φ ω) - ∫ ω', g (φ ω') ∂P)) ∂P =
          ∫ y, Real.exp (lam * (g y - m)) ∂Measure.pi μ := by
        simp_rw [hmean]
        exact (integral_map hφ_meas.aemeasurable (hm_fn lam).aestronglyMeasurable).symm.trans
          (by rw [hmap])
      rw [heq]; exact hmgf_pi.mgf_le lam
  · have hm_set : MeasurableSet {y : ∀ i, α i | t ≤ g y - ∫ z, g z ∂Measure.pi μ} :=
      measurableSet_le measurable_const (hg.sub measurable_const)
    have hpre : φ ⁻¹' {y : ∀ i, α i | t ≤ g y - ∫ z, g z ∂Measure.pi μ} =
        {ω | t ≤ g (φ ω) - ∫ ω', g (φ ω') ∂P} := by ext ω; simp [hmean]
    have hpi : (P.map φ).real {y : ∀ i, α i | t ≤ g y - ∫ z, g z ∂Measure.pi μ} ≤
        Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
      simpa only [hmap] using hbd'.measureReal_sub_integral_ge_le μ hg ht
    rw [measureReal_def, Measure.map_apply hφ_meas hm_set, hpre, ← measureReal_def] at hpi
    exact hpi

/-- **Talagrand's convex-distance concentration inequalities**:
exponential moment bound on compact sets, `μ(d_T(·, A) ≥ t) ≤ μ(A)^{-1} exp(-t^2 / 4)`,
and two-sided median concentration for convex Euclidean `L`-Lipschitz functions on `[0, 1]^ι`. -/
theorem talagrand_convexDistance_concentration {ι : Type*} [Fintype ι] :
    (∀ {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, TopologicalSpace (α i)]
      [∀ i, PolishSpace (α i)] [∀ i, BorelSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      {K : Set (∀ i, α i)}, IsCompact K → 0 < (Measure.pi μ).real K →
      ∫ x, Real.exp ((ProbabilityTheory.talagrandConvexDist x K).toReal ^ 2 / 4)
        ∂Measure.pi μ ≤ ((Measure.pi μ).real K)⁻¹) ∧
    (∀ {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      {A : Set (∀ i, α i)}, MeasurableSet A → 0 < (Measure.pi μ).real A →
      ∀ t : ℝ, 0 ≤ t →
        (Measure.pi μ).real {x | ENNReal.ofReal t ≤ ProbabilityTheory.talagrandConvexDist x A} ≤
          ((Measure.pi μ).real A)⁻¹ * Real.exp (-(t ^ 2) / 4)) ∧
    (∀ (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
      {M L : ℝ} (_ : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (0 : ℝ) 1)
      {f : (ι → ℝ) → ℝ}, Measurable f →
      ConvexOn ℝ (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) f →
      0 < L →
      (∀ x ∈ Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1),
        ∀ y ∈ Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1),
          |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) →
      1 / 2 ≤ (Measure.pi μ).real {x | f x ≤ M} →
      1 / 2 ≤ (Measure.pi μ).real {x | M ≤ f x} →
      ∀ s : ℝ, 0 ≤ s →
        (Measure.pi μ).real {x | s ≤ |f x - M|} ≤
          4 * Real.exp (-(s ^ 2) / (4 * L ^ 2))) := by
  refine ⟨fun {_} _ _ _ _ μ _ {K} hK hK_pos ↦ ?_,
    fun {_} _ _ μ _ {A} hA hA_pos t ht ↦ ?_,
    fun μ _ {M L} hsupp {f} hf_meas hf_conv hL hf_lip hM_le hM_ge s hs ↦ ?_⟩
  · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hK_pos
    rw [← one_div, le_div_iff₀' hK_pos]
    exact ProbabilityTheory.talagrand_convexDist_exp_moment_isCompact μ hK hK_ne
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [ENNReal.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, zero_div, Real.exp_zero, mul_one]
      exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans
        ((one_le_inv₀ hA_pos).mpr ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
    · let seq : ℕ → ℝ := fun n ↦ t * (1 - 1 / ((n : ℝ) + 2))
      have hseq_tend : Tendsto seq atTop (𝓝 t) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using
          (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
      refine ge_of_tendsto (((show Continuous (fun u : ℝ ↦
        ((Measure.pi μ).real A)⁻¹ * Real.exp (-(u ^ 2) / 4)) by fun_prop).tendsto t).comp hseq_tend)
        (Filter.Eventually.of_forall fun n ↦ ?_)
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hfrac : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hden).mpr (by linarith)
      have hseq_lt : seq n < t := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hden; nlinarith
      have hsub : {x | ENNReal.ofReal t ≤ ProbabilityTheory.talagrandConvexDist x A} ⊆
          (ProbabilityTheory.talagrandEnlargement A (seq n))ᶜ := fun x hx hmem ↦ by
        rw [ProbabilityTheory.mem_talagrandEnlargement_iff] at hmem
        exact ((ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr hseq_lt).not_ge (hx.trans hmem)
      exact (measureReal_mono hsub).trans
        ((ProbabilityTheory.talagrand_convexDist_measureReal_compl_le
          μ hA hA_pos (mul_nonneg ht_pos.le (by linarith))).trans_eq (div_eq_inv_mul _ _))
  · exact ProbabilityTheory.talagrand_convex_lipschitz_unitCube_median μ hsupp hf_meas
      hf_conv hf_lip hL hM_le hM_ge hs

end McDiarmidAndTalagrand

/-! ### 4. Giné–Zinn Symmetrization and Ledoux–Talagrand Contraction -/

section SymmetrizationAndContraction

/-- **Giné–Zinn symmetrization, McDiarmid tail, and Ledoux–Talagrand Lipschitz contraction**. -/
theorem gineZinn_symmetrization_contraction {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {b : ℝ} (hb : 0 < b)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ b) :
    (∫ x : Fin n → α, ProbabilityTheory.empiricalSupExcess P ℱ x
        ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P ℱ) ∧
    ((-·) '' ℱ = ℱ →
      (∫ x : Fin n → α, ProbabilityTheory.empiricalSupDiscrepancy P ℱ x
          ∂Measure.pi (fun _ : Fin n ↦ P) ≤
        2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P ℱ) ∧
      ∀ t : ℝ, 0 ≤ t →
        (Measure.pi fun _ : Fin n ↦ P).real
          {x : Fin n → α | 2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P ℱ + t ≤
            ProbabilityTheory.empiricalSupDiscrepancy P ℱ x} ≤
          Real.exp (-(n : ℝ) * t ^ 2 / (2 * b ^ 2))) ∧
    (∀ {L : ℝ}, 0 ≤ L → ∀ φ : ℝ → ℝ,
      (∀ u v, |φ u - φ v| ≤ L * |u - v|) → φ 0 = 0 →
      ProbabilityTheory.populationRademacherComplexity (Fin n) P ((fun f a ↦ φ (f a)) '' ℱ) ≤
        L * ProbabilityTheory.populationRademacherComplexity (Fin n) P ℱ) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ⟨ProbabilityTheory.integral_empiricalSupExcess_le_two_mul_of_bdd P hcount hmeas hb.le
      hbdd,
    fun hsym ↦ ?_, fun {L} hL φ hφ hφ0 ↦ ?_⟩
  · have hrad_eq : ProbabilityTheory.absPopulationRademacherComplexity (Fin n) P ℱ =
        ProbabilityTheory.populationRademacherComplexity (Fin n) P ℱ := by
      simp_rw [ProbabilityTheory.absPopulationRademacherComplexity_def,
        ProbabilityTheory.populationRademacherComplexity_def,
        ProbabilityTheory.absEmpiricalRademacherComplexity_eq_union_neg, hsym, Set.union_self]
    refine ⟨(ProbabilityTheory.integral_empiricalSupDiscrepancy_le_two_mul_of_bdd P hcount
        hmeas hb.le hbdd).trans_eq (by rw [hrad_eq]), fun t ht ↦ ?_⟩
    have hmc := ProbabilityTheory.measureReal_empiricalSupDiscrepancy_ge_two_mul_absRad_add_le
      P hn (ProbabilityTheory.HasCountablePointwiseDense.of_countable hcount) hmeas hb hbdd ht
    rwa [hrad_eq] at hmc
  · rw [ProbabilityTheory.populationRademacherComplexity_def,
      ProbabilityTheory.populationRademacherComplexity_def, ← integral_const_mul]
    have hcomp_meas : ∀ g ∈ (fun f a ↦ φ (f a)) '' ℱ, Measurable g := by
      rintro _ ⟨f, hf, rfl⟩
      have hlip : LipschitzWith (Real.toNNReal L) φ := LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [Real.coe_toNNReal L hL]; simpa [Real.dist_eq] using hφ u v
      exact hlip.continuous.measurable.comp (hmeas f hf)
    have hcomp_bdd : ∀ g ∈ (fun f a ↦ φ (f a)) '' ℱ, ∀ a : α, |g a| ≤ L * b := by
      rintro _ ⟨f, hf, rfl⟩ a
      calc |φ (f a)| = |φ (f a) - φ 0| := by rw [hφ0, sub_zero]
        _ ≤ L * |f a - 0| := hφ (f a) 0
        _ ≤ L * b := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left (hbdd f hf a) hL
    refine integral_mono
      (ProbabilityTheory.integrable_empiricalRademacherComplexity_of_bdd P (hcount.image _)
        hcomp_meas (mul_nonneg hL hb.le) hcomp_bdd)
      ((ProbabilityTheory.integrable_empiricalRademacherComplexity_of_bdd P hcount hmeas
        hb.le hbdd).const_mul L) fun x ↦ ?_
    exact ProbabilityTheory.empiricalRademacherComplexity_comp_lipschitz_le
      ⟨b, fun f hf i ↦ hbdd f hf (x i)⟩ hL φ hφ

end SymmetrizationAndContraction

/-! ### 5. Sauer–Shelah–Perles VC Lemma and Uniform Glivenko–Cantelli Convergence -/

section SauerShelahAndVC

/-- **Sauer–Shelah–Perles lemma**: every set family `𝒞` with `ProbabilityTheory.vcDim 𝒞 ≤ d`
traces at most `∑_{k=0}^d choose n k` subsets on any `n`-element set `S`, and at most
`(e n / d)^d` when `1 ≤ d ≤ n`. -/
theorem sauer_shelah_perles {α : Type*} {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : ProbabilityTheory.vcDim 𝒞 ≤ (d : ℕ∞)) (S : Finset α) :
    ((ProbabilityTheory.tupleTrace 𝒞 (Subtype.val : S → α)).card : ℝ) ≤
        ∑ k ∈ Finset.range (d + 1), (S.card.choose k : ℝ) ∧
      (1 ≤ d → d ≤ S.card →
        ∑ k ∈ Finset.range (d + 1), (S.card.choose k : ℝ) ≤
          (Real.exp 1 * (S.card : ℝ) / (d : ℝ)) ^ d) := by
  have hvc' : ProbabilityTheory.HasVCDimLe 𝒞 d :=
    ProbabilityTheory.vcDim_le_iff_hasVCDimLe.mp hvc
  refine ⟨?_, fun hd hdn ↦ ProbabilityTheory.sum_choose_le_exp_mul_div_pow hd hdn⟩
  have h1 := hvc'.card_tupleTrace_le_sum_choose (Subtype.val : S → α)
  rw [Fintype.card_coe] at h1; exact_mod_cast h1

/-- **VC Rademacher complexity and uniform Glivenko–Cantelli theorem**. -/
theorem vc_rademacher_glivenkoCantelli {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hvc : ProbabilityTheory.vcDim 𝒞 = (d : ℕ∞)) (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    ProbabilityTheory.populationRademacherComplexity (Fin n) P
        (ProbabilityTheory.indicatorClass 𝒞) ≤
        ProbabilityTheory.vcRademacherConst * √((d : ℝ) / (n : ℝ)) ∧
      ProbabilityTheory.IsGlivenkoCantelli P (ProbabilityTheory.indicatorClass 𝒞) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hvc' : ProbabilityTheory.HasVCDimLe 𝒞 d :=
    ProbabilityTheory.vcDim_le_iff_hasVCDimLe.mp hvc.le
  refine ⟨?_, hvc'.isGlivenkoCantelli_indicatorClass P hcount hmeas⟩
  have hrad := hvc'.absPopulationRademacherComplexity_indicatorClass_le_sqrt_div (κ := Fin n) P
    hd hcount hmeas
  rw [Fintype.card_fin] at hrad
  refine le_trans ?_ hrad
  rw [ProbabilityTheory.populationRademacherComplexity_def,
    ProbabilityTheory.absPopulationRademacherComplexity_def]
  refine integral_mono
    (ProbabilityTheory.integrable_empiricalRademacherComplexity_of_bdd P hcount.indicatorClass
      (fun _ hf ↦ ProbabilityTheory.measurable_of_mem_indicatorClass hmeas hf) zero_le_one
      (fun _ hf a ↦ ProbabilityTheory.abs_le_one_of_mem_indicatorClass hf a))
    (ProbabilityTheory.integrable_absEmpiricalRademacherComplexity_of_bdd P hcount.indicatorClass
      (fun _ hf ↦ ProbabilityTheory.measurable_of_mem_indicatorClass hmeas hf) zero_le_one
      (fun _ hf a ↦ ProbabilityTheory.abs_le_one_of_mem_indicatorClass hf a)) fun x ↦ ?_
  exact ProbabilityTheory.empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
    ⟨1, fun _ hf i ↦ ProbabilityTheory.abs_le_one_of_mem_indicatorClass hf (x i)⟩

end SauerShelahAndVC

/-! ### 6. Dudley's Metric-Entropy Chaining Expectation Bound -/

section DudleyEntropyChaining

private lemma one_le_coveringNumber_toNat {T : Type*} [PseudoMetricSpace T] [Nonempty T] {ε : ℝ}
    (hfin : Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤) :
    (1 : ℝ) ≤ ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ) := by
  have hpos : 0 < (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat :=
    Nat.pos_of_ne_zero fun h0 ↦
      (Metric.coveringNumber_pos_iff.mpr Set.univ_nonempty).ne'
        ((ENat.natCast_toNat hfin).symm.trans (by simp [h0]))
  exact_mod_cast Nat.succ_le_of_lt hpos

private lemma coveringNumber_toNat_anti {T : Type*} [PseudoMetricSpace T] {ε₁ ε₂ : ℝ}
    (hle : ε₁ ≤ ε₂) (hfin : Metric.coveringNumber (Real.toNNReal ε₁) (Set.univ : Set T) ≠ ⊤) :
    ((Metric.coveringNumber (Real.toNNReal ε₂) (Set.univ : Set T)).toNat : ℝ) ≤
      ((Metric.coveringNumber (Real.toNNReal ε₁) (Set.univ : Set T)).toNat : ℝ) :=
  Nat.cast_le.mpr
    (ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono hle)) hfin)

private lemma measurable_sup'_finset_epl {β ι : Type*} [MeasurableSpace β] (S : Finset ι)
    (hS : S.Nonempty) (g : ι → β → ℝ) (hg : ∀ j ∈ S, Measurable (g j)) :
    Measurable (fun x ↦ S.sup' hS fun j ↦ g j x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hg a (Finset.mem_cons_self a s)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma exists_univ_dyadic_nets {T : Type*} [PseudoMetricSpace T] (t₀ : T) {D : ℝ}
    (hD : 0 < D) (hdiam : ∀ s t : T, dist s t ≤ D)
    (hCov : ∀ ε ∈ Set.Ioo 0 D,
      Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤)
    (S : Finset T) (hS : S.Nonempty) :
    ∃ (P : ℕ → Finset (T × T)) (proj : ℕ → T → T),
      (∀ t, proj 0 t = t₀) ∧ (∀ k, ∀ t : T, dist t (proj k t) ≤ D / 2 ^ k) ∧
      (∀ k, ∀ t ∈ S, (proj k t, proj (k - 1) t) ∈ P k) ∧
      (∀ k, 1 ≤ k → ∀ p ∈ P k, dist p.1 p.2 ≤ 3 * (D / 2 ^ k)) ∧
      (∀ k, (P k).Nonempty) ∧
      (∀ k, 1 ≤ k → (P k).card ≤
        ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) (Set.univ : Set T)).toNat) ^ 2) := by
  classical
  have _ : Nonempty T := ⟨t₀⟩
  let r : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (D / 2 ^ k)
  have hfin_pos : ∀ m : ℕ, Metric.coveringNumber (r (m + 1)) (Set.univ : Set T) ≠ ⊤ := fun m ↦
    hCov (D / 2 ^ (m + 1)) ⟨by positivity,
      div_lt_self hD (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.succ_ne_zero m))⟩
  have hex_cov : ∀ m : ℕ, ∃ (C : Finset T) (q : T → T),
      C.card = (Metric.coveringNumber (r (m + 1)) (Set.univ : Set T)).toNat ∧
      ∀ t : T, q t ∈ C ∧ dist t (q t) ≤ D / 2 ^ (m + 1) := by
    intro m
    let C : Finset T :=
      (Metric.finite_minimalCover (ε := r (m + 1)) (A := (Set.univ : Set T))).toFinset
    have hC_coe : (C : Set T) = Metric.minimalCover (r (m + 1)) (Set.univ : Set T) :=
      Set.Finite.coe_toFinset _
    have hcover : Metric.IsCover (r (m + 1)) (Set.univ : Set T) (C : Set T) :=
      hC_coe ▸ Metric.isCover_minimalCover (hfin_pos m)
    have hex : ∀ t : T, ∃ c : T, c ∈ C ∧ dist t c ≤ D / 2 ^ (m + 1) := fun t ↦ by
      obtain ⟨c, hc_mem, htc⟩ :=
        Set.mem_iUnion₂.mp (hcover.subset_iUnion_closedBall (Set.mem_univ t))
      exact ⟨c, Finset.mem_coe.mp hc_mem,
        (Metric.mem_closedBall.mp htc).trans_eq (Real.coe_toNNReal _ (by positivity))⟩
    choose q hq using hex
    refine ⟨C, q, ?_, hq⟩
    have henc := Metric.encard_minimalCover (hfin_pos m)
    rw [← hC_coe, Set.encard_coe_eq_coe_finsetCard] at henc
    exact (ENat.toNat_natCast C.card).symm.trans (congrArg ENat.toNat henc)
  choose C_pos q_pos hC_card hq_pos using hex_cov
  let C : ℕ → Finset T := fun k ↦ Nat.casesOn k {t₀} C_pos
  let proj : ℕ → T → T := fun k ↦ Nat.casesOn k (fun _ ↦ t₀) q_pos
  have hq_mem_dist : ∀ k : ℕ, ∀ t : T, proj k t ∈ C k ∧ dist t (proj k t) ≤ D / 2 ^ k := by
    intro k t; cases k with | zero => simpa [C, proj] using hdiam t t₀ | succ m => exact hq_pos m t
  let P : ℕ → Finset (T × T) := fun k ↦ S.image (fun t ↦ (proj k t, proj (k - 1) t))
  have hlink : ∀ k, 1 ≤ k → ∀ p ∈ P k, dist p.1 p.2 ≤ 3 * (D / 2 ^ k) := by
    intro k hk1 p hp; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    have hscale : D / 2 ^ (k - 1) = 2 * (D / 2 ^ k) := by
      conv_rhs => rw [(Nat.sub_add_cancel hk1).symm, pow_succ]
      ring
    linarith [dist_triangle_left (proj k t) (proj (k - 1) t) t,
      (hq_mem_dist k t).2, (hq_mem_dist (k - 1) t).2, hscale]
  refine ⟨P, proj, fun _ ↦ rfl, fun k t ↦ (hq_mem_dist k t).2,
    fun k t ht ↦ Finset.mem_image_of_mem _ ht, hlink, fun _ ↦ hS.image _, fun k hk1 ↦ ?_⟩
  let Nk : ℕ := (Metric.coveringNumber (r k) (Set.univ : Set T)).toNat
  have hfin_k : Metric.coveringNumber (r k) (Set.univ : Set T) ≠ ⊤ := by
    cases k with | zero => omega | succ m => exact hfin_pos m
  have hNk_pos : 1 ≤ Nk := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦
    (Metric.coveringNumber_pos_iff.mpr Set.univ_nonempty).ne'
      ((ENat.natCast_toNat hfin_k).symm.trans (by simp [Nk, h0])))
  have hCk_eq : (C k).card = Nk := by cases k with | zero => omega | succ m => exact hC_card m
  have hCprev_le : (C (k - 1)).card ≤ Nk := by
    cases k with | zero => omega | succ m => cases m with
      | zero => simpa [C] using hNk_pos
      | succ j =>
        rw [show j + 1 + 1 - 1 = j + 1 by omega, hC_card j]
        exact ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono
          (div_le_div_of_nonneg_left hD.le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ (j + 1)))))) hfin_k
  have hP_sub : P k ⊆ C k ×ˢ C (k - 1) := fun p hp ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(hq_mem_dist k t).1, (hq_mem_dist (k - 1) t).1⟩
  exact ((Finset.card_le_card hP_sub).trans_eq
    (by rw [Finset.card_product, hCk_eq])).trans ((Nat.mul_le_mul_left Nk hCprev_le).trans_eq
      (sq Nk).symm)

private lemma dudley_finset_univ_le {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [PseudoMetricSpace T] (Z : T → Ω → ℝ) (t₀ : T) {D : ℝ}
    (hD : 0 < D) (hSub : ProbabilityTheory.IsSubgaussianIncrementProcess Z 1 P)
    (hdiam : ∀ s t : T, dist s t ≤ D)
    (hCov : ∀ ε ∈ Set.Ioo 0 D,
      Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤)
    (hInt : IntegrableOn
      (fun ε : ℝ ↦ Real.sqrt (Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)))
      (Set.Ioo 0 D))
    {S : Finset T} (hS : S.Nonempty) :
    ∫ ω, S.sup' hS (fun t ↦ Z t ω - Z t₀ ω) ∂P ≤
      12 * ∫ ε in Set.Ioo 0 D, Real.sqrt (Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)) := by
  have _ : Nonempty T := ⟨t₀⟩
  have hSub' := ProbabilityTheory.isSubgaussianIncrementProcess_iff.mp hSub
  have hsub_of_dist : ∀ {u v : T} {b : ℝ}, 0 ≤ b → dist u v ≤ b →
      HasSubgaussianMGF (fun ω ↦ Z u ω - Z v ω) (Real.toNNReal b ^ 2) P := fun {u v b} hb hd ↦ by
    have hnnd : nndist u v ≤ Real.toNNReal b := by
      rw [← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal b hb]; exact hd
    have hbase : HasSubgaussianMGF (fun ω ↦ Z u ω - Z v ω) (nndist u v ^ 2) P := by
      simpa only [one_pow, one_mul] using hSub'.2 u v
    exact hbase.mono (pow_le_pow_left' hnnd 2)
  let g : ℝ → ℝ := fun ε ↦
    Real.sqrt (Real.log ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ))
  have hg_anti : AntitoneOn g (Set.Ioo 0 D) := fun ε₁ hε₁ ε₂ hε₂ hle ↦
    Real.sqrt_le_sqrt (Real.log_le_log
      (lt_of_lt_of_le zero_lt_one (one_le_coveringNumber_toNat (hCov ε₂ hε₂)))
      (coveringNumber_toNat_anti hle (hCov ε₁ hε₁)))
  have hInt_ioc : IntegrableOn g (Set.Ioc 0 D) := hInt.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hdyadic_le : ∀ K : ℕ, (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k)) ≤
      2 * ∫ ε in Set.Ioo 0 D, g ε := fun K ↦ by
    rw [← integral_Ioc_eq_integral_Ioo]
    let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (D / 2 ^ (k + 1)) (D / 2 ^ k)
    have hsub_ioo : ∀ k ∈ Finset.Icc 1 K, I k ⊆ Set.Ioo 0 D := fun k hk ε hε ↦ by
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.mp hk).1
      exact ⟨lt_trans (by positivity) hε.1, lt_of_le_of_lt hε.2 (div_lt_self hD (by linarith))⟩
    have hsub_ioc : ∀ k ∈ Finset.Icc 1 K, I k ⊆ Set.Ioc 0 D :=
      fun k hk ↦ (hsub_ioo k hk).trans Set.Ioo_subset_Ioc_self
    have hterm : ∀ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k) ≤ 2 * ∫ ε in I k, g ε := by
      intro k hk
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.mp hk).1
      have hconst_le : ∫ _ in I k, g (D / 2 ^ k) ≤ ∫ ε in I k, g ε :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hInt_ioc.mono_set (hsub_ioc k hk)) measurableSet_Ioc fun ε hε ↦
            hg_anti (hsub_ioo k hk hε) ⟨by positivity, div_lt_self hD (by linarith)⟩ hε.2
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_left hD.le
        (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k))),
        smul_eq_mul] at hconst_le
      rw [show D / 2 ^ k * g (D / 2 ^ k) =
        2 * ((D / 2 ^ k - D / 2 ^ (k + 1)) * g (D / 2 ^ k)) by rw [pow_succ]; ring]
      exact mul_le_mul_of_nonneg_left hconst_le zero_le_two
    have hdisj : ((Finset.Icc 1 K : Set ℕ)).Pairwise (Function.onFun Disjoint I) := by
      have haux : ∀ m n : ℕ, m < n → Disjoint (I m) (I n) := fun m n hmn ↦
        Set.disjoint_left.mpr fun x hxm hxn ↦ by
          have hbd : D / 2 ^ n ≤ D / 2 ^ (m + 1) := div_le_div_of_nonneg_left hD.le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hmn))
          linarith [hxm.1, hxn.2]
      exact fun k₁ _ k₂ _ hne ↦
        (lt_or_gt_of_ne hne).elim (haux k₁ k₂) fun hgt ↦ (haux k₂ k₁ hgt).symm
    calc (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k))
        ≤ 2 * ∑ k ∈ Finset.Icc 1 K, ∫ ε in I k, g ε :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
      _ = 2 * ∫ ε in ⋃ k ∈ Finset.Icc 1 K, I k, g ε := by
          rw [integral_biUnion_finset (Finset.Icc 1 K) (fun _ _ ↦ measurableSet_Ioc) hdisj
            (fun k hk ↦ hInt_ioc.mono_set (hsub_ioc k hk))]
      _ ≤ 2 * ∫ ε in Set.Ioc 0 D, g ε := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hInt_ioc (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
            (Set.iUnion₂_subset hsub_ioc).eventuallySubset) zero_le_two
  obtain ⟨P_net, proj, hproj0, hproj_dist, hproj_mem, hlink, hP_ne, hP_card⟩ :=
    exists_univ_dyadic_nets t₀ hD hdiam hCov S hS
  change ∫ ω, S.sup' hS (fun t ↦ Z t ω - Z t₀ ω) ∂P ≤ 12 * ∫ ε in Set.Ioo 0 D, g ε
  refine ge_of_tendsto (f := fun K : ℕ ↦ 12 * (∫ ε in Set.Ioo 0 D, g ε) +
      (D * √(2 * Real.log S.card)) * (1 / 2 : ℝ) ^ K)
    (by simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul _))
    (Filter.Eventually.of_forall fun K ↦ ?_)
  have hP_subg : ∀ k ∈ Finset.Icc 1 K, ∀ p ∈ P_net k,
      HasSubgaussianMGF (fun ω ↦ Z p.1 ω - Z p.2 ω)
        (Real.toNNReal (3 * (D / 2 ^ k)) ^ 2) P := fun k hk p hp ↦
    hsub_of_dist (by positivity) (hlink k (Finset.mem_Icc.mp hk).1 p hp)
  have hrem_subg : ∀ t ∈ S, HasSubgaussianMGF (fun ω ↦ Z t ω - Z (proj K t) ω)
      (Real.toNNReal (D / 2 ^ K) ^ 2) P := fun t _ ↦ hsub_of_dist (by positivity) (hproj_dist K t)
  have hstep_le : ∀ k ∈ Finset.Icc 1 K,
      ∫ ω, (P_net k).sup' (hP_ne k) (fun p ↦ Z p.1 ω - Z p.2 ω) ∂P ≤
        6 * ((D / 2 ^ k) * g (D / 2 ^ k)) := fun k hk ↦ by
    let c : ℝ := 2 * ((Real.toNNReal (3 * (D / 2 ^ k)) ^ 2 : ℝ≥0) : ℝ)
    have h1 := ProbabilityTheory.integral_sup'_le_sqrt_of_hasSubgaussianMGF (hP_ne k) (hP_subg k hk)
    have hlog : Real.log ((P_net k).card : ℝ) ≤
        2 * Real.log (((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
          (Set.univ : Set T)).toNat : ℝ)) :=
      (Real.log_le_log (by exact_mod_cast (hP_ne k).card_pos)
        (Nat.cast_le.mpr (hP_card k (Finset.mem_Icc.mp hk).1))).trans_eq
        (by push_cast; rw [Real.log_pow]; norm_num)
    refine (h1.trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ c)))).trans_eq ?_
    dsimp only [c, g]
    rw [show 2 * ((Real.toNNReal (3 * (D / 2 ^ k)) ^ 2 : ℝ≥0) : ℝ) *
        (2 * Real.log (((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
          (Set.univ : Set T)).toNat : ℝ))) =
        (6 * (D / 2 ^ k)) ^ 2 * Real.log (((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
          (Set.univ : Set T)).toNat : ℝ)) by
        push_cast; rw [Real.coe_toNNReal _ (by positivity)]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have hrem_le : ∫ ω, S.sup' hS (fun t ↦ Z t ω - Z (proj K t) ω) ∂P ≤
      (D * √(2 * Real.log S.card)) * (1 / 2 : ℝ) ^ K := by
    refine (ProbabilityTheory.integral_sup'_le_sqrt_of_hasSubgaussianMGF hS hrem_subg).trans_eq ?_
    rw [show 2 * ((Real.toNNReal (D / 2 ^ K) ^ 2 : ℝ≥0) : ℝ) * Real.log S.card =
        (D / 2 ^ K) ^ 2 * (2 * Real.log S.card) by
        push_cast; rw [Real.coe_toNNReal _ (by positivity)]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), one_div, inv_pow, div_eq_mul_inv]
    ring
  have hf_int := ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF hS fun t _ ↦
    hsub_of_dist hD.le (hdiam t t₀)
  have hs_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K,
      (P_net k).sup' (hP_ne k) (fun p ↦ Z p.1 ω - Z p.2 ω)) P :=
    integrable_finsetSum _ fun k hk ↦
      ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF (hP_ne k) (hP_subg k hk)
  have hr_int := ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF hS hrem_subg
  have hpt : ∀ ω, S.sup' hS (fun t ↦ Z t ω - Z t₀ ω) ≤
      (∑ k ∈ Finset.Icc 1 K, (P_net k).sup' (hP_ne k) (fun p ↦ Z p.1 ω - Z p.2 ω)) +
        S.sup' hS (fun t ↦ Z t ω - Z (proj K t) ω) := fun ω ↦ by
    refine Finset.sup'_le hS _ fun t ht ↦ ?_
    have hsum : (∑ k ∈ Finset.Icc 1 K, (Z (proj k t) ω - Z (proj (k - 1) t) ω)) =
        ∑ j ∈ Finset.range K, (Z (proj (j + 1) t) ω - Z (proj j t) ω) :=
      Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
          by omega⟩)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
    have htel : Z t ω - Z (proj 0 t) ω =
        (∑ k ∈ Finset.Icc 1 K, (Z (proj k t) ω - Z (proj (k - 1) t) ω)) +
          (Z t ω - Z (proj K t) ω) := by
      rw [hsum, Finset.sum_range_sub (fun j ↦ Z (proj j t) ω) K]; ring
    rw [← hproj0 t, htel]
    exact add_le_add
      (Finset.sum_le_sum fun k _ ↦ Finset.le_sup' (s := P_net k)
        (fun p : T × T ↦ Z p.1 ω - Z p.2 ω) (hproj_mem k t ht))
      (Finset.le_sup' (fun s ↦ Z s ω - Z (proj K s) ω) ht)
  have hmono := (integral_mono hf_int (hs_int.add hr_int) hpt).trans_eq
    ((integral_add hs_int hr_int).trans (congrArg (· + _) (integral_finsetSum _ fun k hk ↦
      ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF (hP_ne k) (hP_subg k hk))))
  calc ∫ ω, S.sup' hS (fun t ↦ Z t ω - Z t₀ ω) ∂P
      ≤ (∑ k ∈ Finset.Icc 1 K, 6 * ((D / 2 ^ k) * g (D / 2 ^ k))) +
          (D * √(2 * Real.log S.card)) * (1 / 2 : ℝ) ^ K :=
        hmono.trans (add_le_add (Finset.sum_le_sum hstep_le) hrem_le)
    _ ≤ 12 * (∫ ε in Set.Ioo 0 D, g ε) + (D * √(2 * Real.log S.card)) * (1 / 2 : ℝ) ^ K := by
        rw [← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left (hdyadic_le K) (by norm_num : (0 : ℝ) ≤ 6)]

/-- **Dudley's metric-entropy chaining expectation bound**: for any Doob-separable
sub-Gaussian-increment process `(Z_t)_{t ∈ T}` on a bounded pseudometric space `(T, ρ)` of
diameter at most `D ≥ 0` with finite covering numbers and integrable metric-entropy integrand on
`(0, D)`, `E[sup_{t ∈ T} (Z_t - Z_{t_0})] ≤ 12 ∫_0^D √(log N(T, ρ, ε)) dε`. -/
theorem dudley_entropy_integral_le {Ω T : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    [PseudoMetricSpace T] (Z : T → Ω → ℝ) (t₀ : T) {D : ℝ} (hD : 0 ≤ D)
    (hSub : ProbabilityTheory.IsSubgaussianIncrementProcess Z 1 P)
    (hBounded : Bornology.IsBounded (Set.univ : Set T))
    (hDiam : Metric.diam (Set.univ : Set T) ≤ D)
    (hSep : ProbabilityTheory.IsSeparableProcess Z P)
    (hCov : ∀ ε ∈ Set.Ioo 0 D,
      Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤)
    (hInt : MeasureTheory.IntegrableOn
      (fun ε : ℝ ↦ Real.sqrt (Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)))
      (Set.Ioo 0 D)) :
    ∫ ω, ⨆ t : T, (Z t ω - Z t₀ ω) ∂P ≤
      12 * ∫ ε in Set.Ioo 0 D, Real.sqrt (Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)) := by
  classical
  have _ : Nonempty T := ⟨t₀⟩
  have hSub' := ProbabilityTheory.isSubgaussianIncrementProcess_iff.mp hSub
  have hdiam_pt : ∀ s t : T, dist s t ≤ D := fun s t ↦
    (Metric.dist_le_diam_of_mem hBounded (Set.mem_univ s) (Set.mem_univ t)).trans hDiam
  obtain ⟨D₀, hD₀_cnt, _, hD₀_sep⟩ := ProbabilityTheory.isSeparableProcess_iff.mp hSep
  let D₁ : Set T := insert t₀ D₀
  have hD₁_cnt : D₁.Countable := hD₀_cnt.insert t₀
  have _ : Countable D₁ := hD₁_cnt.to_subtype
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · simp only [Set.Ioo_self, setIntegral_empty, mul_zero]
    have hae_D₁ : ∀ᵐ ω ∂P, ∀ y ∈ D₁, Z y ω - Z t₀ ω = 0 := (ae_ball_iff hD₁_cnt).mpr fun y _ ↦ by
      have hd0 : nndist y t₀ = 0 := by
        rw [← NNReal.coe_eq_zero, coe_nndist]; exact le_antisymm (hdiam_pt y t₀) dist_nonneg
      exact (by simpa [hd0] using hSub'.2 y t₀ :
        HasSubgaussianMGF (fun ω ↦ Z y ω - Z t₀ ω) 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae_sup : (fun ω ↦ ⨆ t : T, (Z t ω - Z t₀ ω)) =ᵐ[P] 0 := by
      filter_upwards [hD₀_sep, hae_D₁] with ω hω_sep hω_eq
      have hall : ∀ t : T, Z t ω - Z t₀ ω = 0 := fun t ↦ sub_eq_zero.mpr <|
        ((closure_mono (by
          rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
          exact sub_eq_zero.mp (hω_eq y (Set.mem_insert_of_mem t₀ hy)) :
          (fun y ↦ Z y ω) '' (D₀ ∩ Set.univ) ⊆ {Z t₀ ω})).trans_eq
          isClosed_singleton.closure_eq) (hω_sep t Set.univ Filter.univ_mem)
      simp [hall]
    rw [integral_congr_ae hae_sup]; simp
  · obtain ⟨u, hu⟩ := exists_surjective_nat D₁
    let u₀ : ℕ → T := fun k ↦ Nat.casesOn k t₀ (fun m ↦ (u m).1)
    have hu₀ : ∀ y ∈ D₁, ∃ k : ℕ, u₀ k = y := fun y hy ↦
      let ⟨m, hm⟩ := hu ⟨y, hy⟩; ⟨m + 1, congrArg Subtype.val hm⟩
    let S : ℕ → Finset T := fun m ↦ (Finset.range (m + 1)).image u₀
    have ht₀_mem : ∀ m, t₀ ∈ S m := fun m ↦
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), rfl⟩
    have hSm_ne : ∀ m, (S m).Nonempty := fun m ↦ ⟨t₀, ht₀_mem m⟩
    let M : ℕ → Ω → ℝ := fun m ω ↦ (S m).sup' (hSm_ne m) (fun t ↦ Z t ω - Z t₀ ω)
    have hM_meas : ∀ m, Measurable (M m) := fun m ↦
      measurable_sup'_finset_epl (S m) (hSm_ne m) _ fun t _ ↦ (hSub'.1 t).sub (hSub'.1 t₀)
    have hM_nn : ∀ m ω, 0 ≤ M m ω := fun m ω ↦
      (sub_self (Z t₀ ω)).symm.trans_le (Finset.le_sup' (fun t ↦ Z t ω - Z t₀ ω) (ht₀_mem m))
    have hM_mono : Monotone M := fun m k hmk ω ↦
      Finset.sup'_mono _ (Finset.image_subset_image (Finset.range_mono (by omega))) (hSm_ne m)
    let C : ℝ := 12 * ∫ ε in Set.Ioo 0 D,
      Real.sqrt (Real.log ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ))
    have hM_le : ∀ m, ∫ ω, M m ω ∂P ≤ C := fun m ↦
      dudley_finset_univ_le P Z t₀ hD_pos hSub hdiam_pt hCov hInt (hSm_ne m)
    have hM_int : ∀ m, Integrable (M m) P := fun m ↦
      ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF (hSm_ne m) fun t _ ↦ by
        have hnnd : nndist t t₀ ≤ Real.toNNReal D := by
          rw [← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal D hD_pos.le]; exact hdiam_pt t t₀
        have hbase : HasSubgaussianMGF (fun ω ↦ Z t ω - Z t₀ ω) (nndist t t₀ ^ 2) P := by
          simpa only [one_pow, one_mul] using hSub'.2 t t₀
        exact hbase.mono (pow_le_pow_left' hnnd 2)
    have hlint_lt : (∫⁻ ω, ⨆ m, ENNReal.ofReal (M m ω) ∂P) < ⊤ := by
      rw [lintegral_iSup (f := fun m ω ↦ ENNReal.ofReal (M m ω))
        (fun m ↦ ENNReal.measurable_ofReal.comp (hM_meas m))
        (fun m k hmk ω ↦ ENNReal.ofReal_le_ofReal (hM_mono hmk ω))]
      refine (iSup_le fun m ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
      rw [← ofReal_integral_eq_lintegral_ofReal (hM_int m) (ae_of_all _ (hM_nn m))]
      exact ENNReal.ofReal_le_ofReal (hM_le m)
    have hae_lt : ∀ᵐ ω ∂P, (⨆ m, ENNReal.ofReal (M m ω)) < ⊤ :=
      ae_lt_top (Measurable.iSup fun m ↦ ENNReal.measurable_ofReal.comp (hM_meas m)) hlint_lt.ne
    let G : Ω → ℝ := fun ω ↦ (⨆ m, ENNReal.ofReal (M m ω)).toReal
    have hG_int : Integrable G P := by
      refine ⟨(Measurable.iSup fun m ↦
        ENNReal.measurable_ofReal.comp (hM_meas m)).ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      change (∫⁻ a, ‖G a‖ₑ ∂P) < ⊤
      have hae_enorm : (fun a ↦ ‖G a‖ₑ) =ᵐ[P] fun ω ↦ ⨆ m, ENNReal.ofReal (M m ω) := by
        filter_upwards [hae_lt] with ω hω
        rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]
      rw [lintegral_congr_ae hae_enorm]
      exact hlint_lt
    have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun m ↦ M m ω) atTop (𝓝 (⨆ t : T, (Z t ω - Z t₀ ω))) := by
      filter_upwards [hD₀_sep, hae_lt] with ω hω_sep hω_lt
      have hM_bdd : BddAbove (Set.range fun m ↦ M m ω) := ⟨G ω, by
        rintro _ ⟨m, rfl⟩; change M m ω ≤ (⨆ k, ENNReal.ofReal (M k ω)).toReal
        rw [← ENNReal.toReal_ofReal (hM_nn m ω)]
        exact ENNReal.toReal_mono hω_lt.ne (le_iSup (fun k ↦ ENNReal.ofReal (M k ω)) m)⟩
      have hD₁_bdd : ∀ y ∈ D₁, Z y ω - Z t₀ ω ≤ ⨆ m, M m ω := fun y hy ↦ by
        obtain ⟨k, rfl⟩ := hu₀ y hy
        exact (Finset.le_sup' (fun t ↦ Z t ω - Z t₀ ω)
          (Finset.mem_image_of_mem u₀ (Finset.mem_range.mpr (Nat.lt_succ_self k)))).trans
          (le_ciSup hM_bdd k)
      have hT_bdd_pt : ∀ t : T, Z t ω - Z t₀ ω ≤ ⨆ m, M m ω := fun t ↦
        le_of_forall_pos_le_add fun ε hε ↦ by
          obtain ⟨_, ⟨y, ⟨hy, _⟩, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
            (hω_sep t Set.univ Filter.univ_mem) ε hε
          rw [Real.dist_eq, abs_sub_lt_iff] at hdist
          linarith [hD₁_bdd y (Set.mem_insert_of_mem t₀ hy)]
      have hT_bdd : BddAbove (Set.range fun t : T ↦ Z t ω - Z t₀ ω) :=
        ⟨⨆ m, M m ω, Set.forall_mem_range.mpr hT_bdd_pt⟩
      rw [le_antisymm (ciSup_le hT_bdd_pt)
        (ciSup_le fun m ↦ Finset.sup'_le (hSm_ne m) _ fun t _ ↦ le_ciSup hT_bdd t)]
      exact tendsto_atTop_ciSup (fun m k hmk ↦ hM_mono hmk ω) hM_bdd
    exact le_of_tendsto (tendsto_integral_of_dominated_convergence G
      (fun m ↦ (hM_meas m).aestronglyMeasurable) hG_int (fun m ↦ by
        filter_upwards [hae_lt] with ω hω
        rw [Real.norm_of_nonneg (hM_nn m ω), ← ENNReal.toReal_ofReal (hM_nn m ω)]
        exact ENNReal.toReal_mono hω.ne (le_iSup (fun k ↦ ENNReal.ofReal (M k ω)) m)) hae_lim)
      (Filter.Eventually.of_forall hM_le)

/-- Countable-index specialization of `dudley_entropy_integral_le`. -/
theorem dudley_entropy_integral_countable_le {Ω T : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    [PseudoMetricSpace T] [Countable T] (Z : T → Ω → ℝ) (t₀ : T) {D : ℝ} (hD : 0 ≤ D)
    (hSub : ProbabilityTheory.IsSubgaussianIncrementProcess Z 1 P)
    (hBounded : Bornology.IsBounded (Set.univ : Set T))
    (hDiam : Metric.diam (Set.univ : Set T) ≤ D)
    (hCov : ∀ ε ∈ Set.Ioo 0 D,
      Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤)
    (hInt : MeasureTheory.IntegrableOn
      (fun ε : ℝ ↦ Real.sqrt (Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)))
      (Set.Ioo 0 D)) :
    ∫ ω, ⨆ t : T, (Z t ω - Z t₀ ω) ∂P ≤
      12 * ∫ ε in Set.Ioo 0 D, Real.sqrt (Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)) :=
  dudley_entropy_integral_le P Z t₀ hD hSub hBounded hDiam
    (ProbabilityTheory.isSeparableProcess_iff.mpr
      ⟨Set.univ, Set.countable_univ, dense_univ,
        ae_of_all _ fun _ z _ hU ↦ subset_closure ⟨z, ⟨Set.mem_univ z, mem_of_mem_nhds hU⟩, rfl⟩⟩)
    hCov hInt

/-- Separable path-continuous specialization of `dudley_entropy_integral_le`. -/
theorem dudley_entropy_integral_continuous_le {Ω T : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    [PseudoMetricSpace T] [TopologicalSpace.SeparableSpace T]
    (Z : T → Ω → ℝ) (t₀ : T) {D : ℝ} (hD : 0 ≤ D)
    (hSub : ProbabilityTheory.IsSubgaussianIncrementProcess Z 1 P)
    (hBounded : Bornology.IsBounded (Set.univ : Set T))
    (hDiam : Metric.diam (Set.univ : Set T) ≤ D)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω))
    (hCov : ∀ ε ∈ Set.Ioo 0 D,
      Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤)
    (hInt : MeasureTheory.IntegrableOn
      (fun ε : ℝ ↦ Real.sqrt (Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)))
      (Set.Ioo 0 D)) :
    ∫ ω, ⨆ t : T, (Z t ω - Z t₀ ω) ∂P ≤
      12 * ∫ ε in Set.Ioo 0 D, Real.sqrt (Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)) :=
  dudley_entropy_integral_le P Z t₀ hD hSub hBounded hDiam
    (ProbabilityTheory.isSeparableProcess_of_ae_continuous hCont) hCov hInt

/-- **Unconditional non-degenerate witness for Dudley's chaining bound**: the Rademacher linear
process `Z t ω = t * ω` indexed by `[0, 1]` under `TauCeti.Probability.rademacherMeasure` jointly
satisfies all hypotheses of `dudley_entropy_integral_le` and
`dudley_entropy_integral_continuous_le` with `D = 1` and expected supremum `1 / 2 > 0`. -/
theorem exists_dudley_entropy_integral_witness :
    let T := Set.Icc (0 : ℝ) 1
    let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let Z : T → ℝ → ℝ := fun t ω ↦ (t : ℝ) * ω
    let t₀ : T := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    Nontrivial T ∧ IsProbabilityMeasure P ∧
      ProbabilityTheory.IsSubgaussianIncrementProcess Z 1 P ∧
      Bornology.IsBounded (Set.univ : Set T) ∧
      Metric.diam (Set.univ : Set T) ≤ 1 ∧
      (∀ᵐ ω ∂P, Continuous (fun t : T ↦ Z t ω)) ∧
      ProbabilityTheory.IsSeparableProcess Z P ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤) ∧
      MeasureTheory.IntegrableOn
        (fun ε : ℝ ↦ Real.sqrt (Real.log
          ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)))
        (Set.Ioo 0 1) ∧
      0 < ∫ ω, ⨆ t : T, (Z t ω - Z t₀ ω) ∂P := by
  intro T P Z t₀
  have hT_nontriv : Nontrivial T := ⟨⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, ⟨1, ⟨zero_le_one, le_rfl⟩⟩, by
    intro h; exact zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hSub : ProbabilityTheory.IsSubgaussianIncrementProcess Z 1 P := by
    rw [ProbabilityTheory.isSubgaussianIncrementProcess_iff]
    refine ⟨fun t ↦ measurable_const.mul measurable_id, fun t s ↦ ?_⟩
    have hfun : (fun ω : ℝ ↦ Z t ω - Z s ω) = fun ω ↦ ((t : ℝ) - (s : ℝ)) * ω := by
      ext ω; dsimp only [Z]; ring
    rw [hfun]
    refine (ProbabilityTheory.hasSubgaussianMGF_id_rademacherMeasure.const_mul
      ((t : ℝ) - (s : ℝ))).mono ?_
    change ((t : ℝ) - (s : ℝ)) ^ 2 * 1 ≤ (1 * dist t s) ^ 2
    rw [mul_one, one_mul, Subtype.dist_eq, Real.dist_eq, sq_abs]
  have hBdd : Bornology.IsBounded (Set.univ : Set T) :=
    isCompact_univ.isBounded
  have hDiam : Metric.diam (Set.univ : Set T) ≤ 1 := by
    refine Metric.diam_le_of_forall_dist_le zero_le_one fun s _ t _ ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
  have hCont : ∀ᵐ ω ∂P, Continuous (fun t : T ↦ Z t ω) :=
    ae_of_all _ fun ω ↦ continuous_subtype_val.mul continuous_const
  have hSep : ProbabilityTheory.IsSeparableProcess Z P :=
    ProbabilityTheory.isSeparableProcess_of_ae_continuous hCont
  have hCov_le : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T) ≤
        ((Nat.ceil (1 / ε) + 1 : ℕ) : ℕ∞) := fun ε hε ↦ by
    set N : ℕ := Nat.ceil (1 / ε)
    let c : Fin (N + 1) → T := fun k ↦
      ⟨min 1 ((k : ℝ) * ε), ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) hε.1.le),
        min_le_left _ _⟩⟩
    let S : Finset T := Finset.univ.image c
    have hcov : Metric.IsCover (Real.toNNReal ε) (Set.univ : Set T) (S : Set T) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro x _
      set k : ℕ := Nat.floor ((x : ℝ) / ε)
      have hk_le : k ≤ N := Nat.floor_le_of_le <|
        (div_le_div_of_nonneg_right x.2.2 hε.1.le).trans (Nat.le_ceil (1 / ε))
      refine Set.mem_iUnion₂.mpr ⟨c ⟨k, Nat.lt_succ_of_le hk_le⟩,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_univ _)), ?_⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, Real.coe_toNNReal ε hε.1.le]
      have hk_lo : (k : ℝ) * ε ≤ (x : ℝ) :=
        (le_div_iff₀ hε.1).mp (Nat.floor_le (div_nonneg x.2.1 hε.1.le))
      have hk_hi : (x : ℝ) < ((k : ℝ) + 1) * ε :=
        (div_lt_iff₀ hε.1).mp (Nat.lt_floor_add_one ((x : ℝ) / ε))
      have hmin : min 1 ((k : ℝ) * ε) = (k : ℝ) * ε := min_eq_right (hk_lo.trans x.2.2)
      dsimp only [c]; rw [hmin, abs_of_nonneg (by linarith)]; linarith
    refine (hcov.coveringNumber_le_encard (Set.subset_univ _)).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Finset.card_image_le.trans_eq (Fintype.card_fin (N + 1)))
  have hCov : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T) ≠ ⊤ := fun ε hε ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hCov_le ε hε)
  have hInt : IntegrableOn
      (fun ε : ℝ ↦ Real.sqrt (Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)))
      (Set.Ioo 0 1) := by
    let g : ℝ → ℝ := fun ε ↦ Real.sqrt (Real.log
      ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ))
    have hg_anti : AntitoneOn g (Set.Ioo 0 1) := fun ε₁ hε₁ ε₂ hε₂ hle ↦
      Real.sqrt_le_sqrt (Real.log_le_log
        (lt_of_lt_of_le zero_lt_one (one_le_coveringNumber_toNat (hCov ε₂ hε₂)))
        (coveringNumber_toNat_anti hle (hCov ε₁ hε₁)))
    have hdom_int : IntegrableOn (fun ε : ℝ ↦ Real.sqrt 3 * ε ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) := by
      have h1 : IntervalIntegrable (fun ε : ℝ ↦ ε ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h1).const_mul _
    refine hdom_int.mono'
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hg_anti).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hnat_le : ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ) ≤
        3 / ε := by
      have h1 : (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat ≤
          Nat.ceil (1 / ε) + 1 := ENat.toNat_le_of_le_natCast (hCov_le ε hε)
      have h2 : (Nat.ceil (1 / ε) : ℝ) < 1 / ε + 1 :=
        Nat.ceil_lt_add_one (div_nonneg zero_le_one hε.1.le)
      have h3 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε.1).mpr hε.2.le
      calc ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)
          ≤ (Nat.ceil (1 / ε) : ℝ) + 1 := by exact_mod_cast h1
        _ ≤ 1 / ε + 2 := by linarith
        _ ≤ 3 / ε := by rw [show (3 : ℝ) / ε = 1 / ε + 2 * (1 / ε) by ring]; linarith
    have hlog_le : Real.log ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ)
        ≤ 3 / ε := by
      have hpos : (0 : ℝ) <
          ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ) :=
        lt_of_lt_of_le zero_lt_one (one_le_coveringNumber_toNat (hCov ε hε))
      exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    calc g ε ≤ Real.sqrt (3 / ε) := Real.sqrt_le_sqrt hlog_le
      _ = Real.sqrt 3 * ε ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.sqrt_mul (by norm_num), Real.sqrt_inv, Real.sqrt_eq_rpow ε,
            ← Real.rpow_neg hε.1.le]
  have hpos : 0 < ∫ ω, ⨆ t : T, (Z t ω - Z t₀ ω) ∂P := by
    have hsup_eq : ∀ ω : ℝ, (⨆ t : T, (Z t ω - Z t₀ ω)) = max 0 ω := fun ω ↦ by
      have hsimp : ∀ t : T, Z t ω - Z t₀ ω = (t : ℝ) * ω := fun t ↦ by simp [Z, t₀]
      simp_rw [hsimp]
      refine le_antisymm (ciSup_le fun t ↦ ?_) (max_le ?_ ?_)
      · rcases le_total 0 ω with hω | hω
        · exact (mul_le_of_le_one_left hω t.2.2).trans (le_max_right 0 ω)
        · exact (mul_nonpos_of_nonneg_of_nonpos t.2.1 hω).trans (le_max_left 0 ω)
      · have hbdd : BddAbove (Set.range fun t : T ↦ (t : ℝ) * ω) := ⟨|ω|, by
          rintro _ ⟨t, rfl⟩
          exact (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg t.2.1]; exact mul_le_of_le_one_left (abs_nonneg _) t.2.2)⟩
        have h0 := le_ciSup hbdd t₀
        simpa [t₀] using h0
      · have hbdd : BddAbove (Set.range fun t : T ↦ (t : ℝ) * ω) := ⟨|ω|, by
          rintro _ ⟨t, rfl⟩
          exact (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg t.2.1]; exact mul_le_of_le_one_left (abs_nonneg _) t.2.2)⟩
        simpa using le_ciSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    simp_rw [hsup_eq]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  exact ⟨hT_nontriv, inferInstance, hSub, hBdd, hDiam, hCont, hSep, hCov, hInt, hpos⟩

end DudleyEntropyChaining

end Statistics
