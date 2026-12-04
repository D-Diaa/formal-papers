module

public import PaperLib.Probability.EmpiricalProcess.LocalizedRademacher
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Empirical Risk Minimization: PAC Tail Bounds, Curvature, and Least-Squares Projection

General utilities for empirical risk minimization (ERM) and statistical learning theory:
Borel--Cantelli almost-sure eventual bounds, finite union bounds for high-probability events,
PAC-to-exponential-tail conversions, tail integration for expectation bounds, first-order
optimality and quadratic growth of strongly convex population risks, and excess-risk
decomposition and convex/subspace projection inequalities for squared-error loss.

## Main declarations
- `ProbabilityTheory.eventually_ae_le_of_summable_measure_gt`,
  `ProbabilityTheory.measure_iInter_ge_of_forall_ge`,
  `ProbabilityTheory.exp_tail_of_pac_bound`,
  `ProbabilityTheory.mult_exp_tail_of_pac_bound`,
  `ProbabilityTheory.integral_le_of_exp_tail_bound`,
  `ProbabilityTheory.integral_le_of_pac_tail_bound`.
- `ProbabilityTheory.derivWithin_nonneg_of_isMinOn_convex`,
  `ProbabilityTheory.quadratic_growth_of_strongly_convex_minimizer`,
  `ProbabilityTheory.l2Norm_le_of_quadratic_growth`,
  `ProbabilityTheory.l2Norm_le_sqrt_div_of_quadratic_growth`.
- `ProbabilityTheory.integral_sub_condExp_mul_eq_zero`,
  `ProbabilityTheory.sqLoss_excess_risk_eq_sub_two_mul_inner`,
  `ProbabilityTheory.sqLoss_convex_proj_inner_nonpos`,
  `ProbabilityTheory.sqLoss_convex_quadratic_growth`,
  `ProbabilityTheory.sqLoss_subspace_proj_inner_eq_zero`,
  `ProbabilityTheory.sqLoss_subspace_excess_risk_eq`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### PAC-Style Bounds, Borel--Cantelli, Union Bounds, and Tail Conversions -/

/-- If the measures of the exceedance events `{ω | ε n < X n ω}` have finite sum, then
almost surely `X n ω ≤ ε n` for all sufficiently large `n`. -/
theorem eventually_ae_le_of_summable_measure_gt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {ε : ℕ → ℝ}
    (hsum : ∑' n, μ {ω | ε n < X n ω} ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω ≤ ε n := by
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  exact hω.mono fun n hn ↦ le_of_not_gt hn

/-- Finite union bound in high-probability form: if each measurable event `A k` in a finite
nonempty family holds with probability at least `1 - η / |ι|`, then their intersection holds
with probability at least `1 - η`. -/
theorem measure_iInter_ge_of_forall_ge {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι]
    {A : ι → Set Ω} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hA_meas : ∀ k : ι, MeasurableSet (A k))
    (hA : ∀ k : ι, ENNReal.ofReal (1 - η / (Fintype.card ι : ℝ)) ≤ μ (A k)) :
    ENNReal.ofReal (1 - η) ≤ μ (⋂ k : ι, A k) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hdiv_nonneg : 0 ≤ η / (Fintype.card ι : ℝ) := div_nonneg hη0 hcard_pos.le
  have hdiv_le_one : η / (Fintype.card ι : ℝ) ≤ 1 := by
    rw [div_le_one hcard_pos]
    exact hη1.trans hcard_ge_one
  have hcompl_le : ∀ k : ι, μ (A k)ᶜ ≤ ENNReal.ofReal (η / (Fintype.card ι : ℝ)) := by
    intro k
    rw [measure_compl (hA_meas k) (measure_ne_top μ _), measure_univ]
    have h1 : (1 : ℝ≥0∞) - μ (A k) ≤ 1 - ENNReal.ofReal (1 - η / (Fintype.card ι : ℝ)) :=
      tsub_le_tsub_left (hA k) 1
    refine h1.trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    simp [sub_sub_cancel]
  have hcompl_inter : μ (⋂ k : ι, A k)ᶜ ≤ ENNReal.ofReal η := by
    rw [Set.compl_iInter]
    calc
      μ (⋃ k : ι, (A k)ᶜ) ≤ ∑' k : ι, μ (A k)ᶜ := measure_iUnion_le _
      _ = ∑ k : ι, μ (A k)ᶜ := tsum_fintype _
      _ ≤ ∑ _k : ι, ENNReal.ofReal (η / (Fintype.card ι : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hcompl_le k
      _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (η / (Fintype.card ι : ℝ)) := by
        simp
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (η / (Fintype.card ι : ℝ))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hcard_pos.le]
      _ = ENNReal.ofReal η := by
        congr 1
        exact mul_div_cancel₀ η hcard_pos.ne'
  have hmeas_inter : MeasurableSet (⋂ k : ι, A k) := MeasurableSet.iInter hA_meas
  have hsub : 1 - ENNReal.ofReal η ≤ μ (⋂ k : ι, A k) := by
    have hEq := measure_compl hmeas_inter (measure_ne_top μ _)
    rw [measure_univ] at hEq
    have hadd : μ (⋂ k : ι, A k)ᶜ + μ (⋂ k : ι, A k) = 1 := by
      rw [hEq]
      exact tsub_add_cancel_of_le (prob_le_one)
    have hle : ENNReal.ofReal η + (1 - ENNReal.ofReal η) ≤
        ENNReal.ofReal η + μ (⋂ k : ι, A k) := by
      rw [add_tsub_cancel_of_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hη1)]
      calc
        (1 : ℝ≥0∞) = μ (⋂ k : ι, A k)ᶜ + μ (⋂ k : ι, A k) := hadd.symm
        _ ≤ ENNReal.ofReal η + μ (⋂ k : ι, A k) := add_le_add hcompl_inter le_rfl
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
  refine (le_of_eq ?_).trans hsub
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hη0]

/-- Converting a PAC-style bound with logarithmic confidence penalty `log (1 / η) / n` into
an additive exponential tail bound. -/
theorem exp_tail_of_pac_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {C ε : ℝ} {n : ℕ} (hn : 0 < n)
    (hpac : ∀ η ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - η) ≤ μ {ω | X ω ≤ C * (ε + Real.log (1 / η) / (n : ℝ))})
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ENNReal.ofReal (1 - Real.exp (-(n : ℝ) * Δ)) ≤ μ {ω | X ω ≤ C * (ε + Δ)} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set η : ℝ := Real.exp (-(n : ℝ) * Δ)
  have hη_mem : η ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨Real.exp_pos _, ?_⟩
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hlog : Real.log (1 / η) / (n : ℝ) = Δ := by
    rw [one_div, Real.log_inv, Real.log_exp]
    field_simp [hn_pos.ne']
  have h := hpac η hη_mem
  rwa [hlog] at h

/-- Converting a PAC-style bound with `ε > 0` into a multiplicative exponential tail bound
at inflation factor `1 + t`. -/
theorem mult_exp_tail_of_pac_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {C ε : ℝ} {n : ℕ} (hn : 0 < n) (hε : 0 < ε)
    (hpac : ∀ η ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - η) ≤ μ {ω | X ω ≤ C * (ε + Real.log (1 / η) / (n : ℝ))})
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (1 - Real.exp (-t * (n : ℝ) * ε)) ≤ μ {ω | X ω ≤ C * (1 + t) * ε} := by
  have h := exp_tail_of_pac_bound hn hpac (mul_pos ht hε)
  have h1 : -(n : ℝ) * (t * ε) = -t * (n : ℝ) * ε := by ring
  have h2 : C * (ε + t * ε) = C * (1 + t) * ε := by ring
  simpa [h1, h2] using h

/-- Integrating an exponential upper tail bound yields an upper bound on the expectation
of a nonnegative random variable. -/
theorem integral_le_of_exp_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hX_nonneg : 0 ≤ᵐ[μ] X)
    {ε c A : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) (hA : 0 ≤ A)
    (htail : ∀ t : ℝ, 0 < t → μ {ω | ε + t / c < X ω} ≤ ENNReal.ofReal (A * Real.exp (-t))) :
    ∫ ω, X ω ∂μ ≤ ε + A / c := by
  rw [integral_eq_lintegral_of_nonneg_ae hX_nonneg hX_meas]
  have hlint : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ ENNReal.ofReal (ε + A / c) := by
    rw [lintegral_eq_lintegral_meas_lt μ hX_nonneg hX_meas.aemeasurable]
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) ε ∪ Ioi ε := (Ioc_union_Ioi_eq_Ioi hε).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) ε) (Ioi ε) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    have hpart1 : ∫⁻ u in Ioc (0 : ℝ) ε, μ {ω | u < X ω} ≤ ENNReal.ofReal ε := by
      calc
        ∫⁻ u in Ioc (0 : ℝ) ε, μ {ω | u < X ω}
            ≤ ∫⁻ _u in Ioc (0 : ℝ) ε, (1 : ℝ≥0∞) := by
              refine setLIntegral_mono' measurableSet_Ioc fun u _ ↦ ?_
              exact (measure_mono (subset_univ _)).trans_eq measure_univ
        _ = volume (Ioc (0 : ℝ) ε) := by simp
        _ = ENNReal.ofReal ε := by simp [Real.volume_Ioc, sub_zero]
    have hpart2 : ∫⁻ u in Ioi ε, μ {ω | u < X ω} ≤ ENNReal.ofReal (A / c) := by
      have hpoint : ∀ u ∈ Ioi ε,
          μ {ω | u < X ω} ≤ ENNReal.ofReal (A * Real.exp (-(c * (u - ε)))) := by
        intro u hu
        have ht : 0 < c * (u - ε) := mul_pos hc (sub_pos.mpr hu)
        have heq : ε + (c * (u - ε)) / c = u := by
          field_simp [hc.ne']
          ring
        simpa [heq] using htail (c * (u - ε)) ht
      have hmono : ∫⁻ u in Ioi ε, μ {ω | u < X ω} ≤
          ∫⁻ u in Ioi ε, ENNReal.ofReal (A * Real.exp (-(c * (u - ε)))) :=
        setLIntegral_mono' measurableSet_Ioi hpoint
      refine hmono.trans ?_
      have hrew : ∀ u : ℝ,
          A * Real.exp (-(c * (u - ε))) = (A * Real.exp (c * ε)) * Real.exp ((-c) * u) := by
        intro u
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      simp_rw [hrew]
      have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp ((-c) * u)) (Ioi ε) volume :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) ε
      have hint : IntegrableOn
          (fun u : ℝ ↦ (A * Real.exp (c * ε)) * Real.exp ((-c) * u)) (Ioi ε) volume :=
        hint_exp.const_mul _
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi ε)]
          fun u : ℝ ↦ (A * Real.exp (c * ε)) * Real.exp ((-c) * u) :=
        Filter.Eventually.of_forall fun u ↦ by positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
      have hval : ∫ u in Ioi ε, (A * Real.exp (c * ε)) * Real.exp ((-c) * u) = A / c := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) ε]
        have hexp_cancel : Real.exp (c * ε) * Real.exp ((-c) * ε) = 1 := by
          rw [← Real.exp_add]
          simp [neg_mul]
        calc
          A * Real.exp (c * ε) * (-Real.exp ((-c) * ε) / -c)
              = A * (Real.exp (c * ε) * Real.exp ((-c) * ε)) / c := by
                field_simp [hc.ne']
          _ = A / c := by rw [hexp_cancel, mul_one]
      rw [hval]
    calc
      (∫⁻ u in Ioc (0 : ℝ) ε, μ {ω | u < X ω}) + (∫⁻ u in Ioi ε, μ {ω | u < X ω})
          ≤ ENNReal.ofReal ε + ENNReal.ofReal (A / c) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (ε + A / c) := (ENNReal.ofReal_add hε (div_nonneg hA hc.le)).symm
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rwa [ENNReal.toReal_ofReal (add_nonneg hε (div_nonneg hA hc.le))] at htoReal

/-- Expectation upper bound deduced from a high-probability exponential tail lower bound
`μ {ω | X ω ≤ ε + t / c} ≥ 1 - exp (-t)`. -/
theorem integral_le_of_pac_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : 0 ≤ᵐ[μ] X)
    {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c)
    (hpac : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (1 - Real.exp (-t)) ≤ μ {ω | X ω ≤ ε + t / c}) :
    ∫ ω, X ω ∂μ ≤ ε + 1 / c := by
  refine integral_le_of_exp_tail_bound hX_meas.aestronglyMeasurable hX_nonneg hε hc zero_le_one ?_
  intro t ht
  have hcompl_eq : {ω | ε + t / c < X ω} = {ω | X ω ≤ ε + t / c}ᶜ := by
    ext ω
    simp [not_le]
  have hmeas_le : MeasurableSet {ω | X ω ≤ ε + t / c} :=
    measurableSet_le hX_meas measurable_const
  rw [hcompl_eq, measure_compl hmeas_le (measure_ne_top μ _), measure_univ]
  have h1 : (1 : ℝ≥0∞) - μ {ω | X ω ≤ ε + t / c} ≤
      1 - ENNReal.ofReal (1 - Real.exp (-t)) := tsub_le_tsub_left (hpac t ht) 1
  refine h1.trans ?_
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
  simp [sub_sub_cancel]

/-! ### Curvature, Strong Convexity, and Least-Squares Convex Projection -/

/-- First-order optimality along segments in a convex set: if `f₀ ∈ ℱ` minimizes `R` over a
convex set `ℱ`, then the right-hand directional derivative at `0` along `t ↦ f₀ + t • (f - f₀)`
for any `f ∈ ℱ` is nonnegative. -/
theorem derivWithin_nonneg_of_isMinOn_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ℱ : Set E} (hℱ : Convex ℝ ℱ) {R : E → ℝ} {f₀ f : E}
    (hf₀ : f₀ ∈ ℱ) (hf : f ∈ ℱ) (hmin : ∀ g ∈ ℱ, R f₀ ≤ R g) {d : ℝ}
    (hd : HasDerivWithinAt (fun t : ℝ ↦ R (f₀ + t • (f - f₀))) d (Icc (0 : ℝ) 1) 0) :
    0 ≤ d := by
  let g : ℝ → ℝ := fun t ↦ R (f₀ + t • (f - f₀))
  have hslope : Tendsto (slope g 0) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope).mp hd
  have hIoc_sub : Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 \ {0} := by
    intro t ht
    exact ⟨⟨ht.1.le, ht.2⟩, ne_of_gt ht.1⟩
  have hslope_Ioc : Tendsto (slope g 0) (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 d) :=
    hslope.mono_left (nhdsWithin_mono 0 hIoc_sub)
  have hne : (𝓝[Ioc (0 : ℝ) 1] (0 : ℝ)).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hnonneg : ∀ᶠ t in 𝓝[Ioc (0 : ℝ) 1] (0 : ℝ), 0 ≤ slope g 0 t := by
    refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    have hmem : f₀ + t • (f - f₀) ∈ ℱ := by
      have hcomb : (1 - t) • f₀ + t • f = f₀ + t • (f - f₀) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [← hcomb]
      exact hℱ hf₀ hf (by linarith [ht.2]) ht.1.le (by ring)
    have hle : R f₀ ≤ R (f₀ + t • (f - f₀)) := hmin _ hmem
    rw [slope_def_field]
    have hg0 : g 0 = R f₀ := by simp [g]
    rw [hg0, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hle) ht.1.le
  exact ge_of_tendsto hslope_Ioc hnonneg

/-- Quadratic growth from directional strong convexity around a minimizer `f₀` on a convex
class `ℱ`: if `κ ‖f - f₀‖_{L²(P)}² ≤ R(f) - R(f₀) - D_{f - f₀} R(f₀)` for every `f ∈ ℱ`, then
`κ ‖f - f₀‖_{L²(P)}² ≤ R(f) - R(f₀)`. -/
theorem quadratic_growth_of_strongly_convex_minimizer {Z : Type*} [MeasurableSpace Z]
    {P : Measure Z} {ℱ : Set (Z → ℝ)} (hℱ : Convex ℝ ℱ)
    {R : (Z → ℝ) → ℝ} {f₀ : Z → ℝ} (hf₀ : f₀ ∈ ℱ)
    (hmin : ∀ f ∈ ℱ, R f₀ ≤ R f) {κ : ℝ}
    (hcurv : ∀ f ∈ ℱ, ∃ d : ℝ,
      HasDerivWithinAt (fun t : ℝ ↦ R (f₀ + t • (f - f₀))) d (Icc (0 : ℝ) 1) 0 ∧
      κ * (l2Norm P (f - f₀)) ^ 2 ≤ R f - R f₀ - d) :
    ∀ f ∈ ℱ, κ * (l2Norm P (f - f₀)) ^ 2 ≤ R f - R f₀ := by
  intro f hf
  rcases hcurv f hf with ⟨d, hd, hle⟩
  have hd0 : 0 ≤ d := derivWithin_nonneg_of_isMinOn_convex hℱ hf₀ hf hmin hd
  linarith

/-- Converting a quadratic growth lower bound and an excess-risk upper bound `ε` into a
population `L²(P)` error bound `(√κ)⁻¹ * √ε`. -/
theorem l2Norm_le_of_quadratic_growth {Z : Type*} [MeasurableSpace Z]
    {P : Measure Z} {R : (Z → ℝ) → ℝ} {f f₀ : Z → ℝ} {κ ε : ℝ}
    (hκ : 0 < κ) (hε : 0 ≤ ε)
    (hquad : κ * (l2Norm P (f - f₀)) ^ 2 ≤ R f - R f₀)
    (hexcess : R f - R f₀ ≤ ε) :
    l2Norm P (f - f₀) ≤ (√κ)⁻¹ * √ε := by
  have hsq : (l2Norm P (f - f₀)) ^ 2 ≤ ε / κ := by
    rw [le_div_iff₀ hκ, mul_comm]
    exact hquad.trans hexcess
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (l2Norm_nonneg P _), Real.sqrt_div hε, div_eq_inv_mul] at hsqrt
  exact hsqrt

/-- Converting a quadratic growth lower bound and an excess-risk upper bound `ε` into a
population `L²(P)` error bound `√(ε / κ)`. -/
theorem l2Norm_le_sqrt_div_of_quadratic_growth {Z : Type*} [MeasurableSpace Z]
    {P : Measure Z} {R : (Z → ℝ) → ℝ} {f f₀ : Z → ℝ} {κ ε : ℝ}
    (hκ : 0 < κ) (hε : 0 ≤ ε)
    (hquad : κ * (l2Norm P (f - f₀)) ^ 2 ≤ R f - R f₀)
    (hexcess : R f - R f₀ ≤ ε) :
    l2Norm P (f - f₀) ≤ √(ε / κ) := by
  have h := l2Norm_le_of_quadratic_growth hκ hε hquad hexcess
  rwa [Real.sqrt_div hε, div_eq_inv_mul]

/-- Orthogonality of the conditional expectation residual `Y - E[Y | X]` to every measurable
`L²(P)` function of the covariates `X`. -/
theorem integral_sub_condExp_mul_eq_zero {X : Type*} [mX : MeasurableSpace X]
    {P : Measure (X × ℝ)} [IsFiniteMeasure P] {fStar h : X → ℝ}
    (hfStar : (fun z : X × ℝ ↦ fStar z.1) =ᵐ[P]
      P[Prod.snd | MeasurableSpace.comap Prod.fst mX])
    (hY : MemLp (Prod.snd : X × ℝ → ℝ) 2 P)
    (hh_meas : Measurable h)
    (hh : MemLp (fun z : X × ℝ ↦ h z.1) 2 P) :
    ∫ z : X × ℝ, (z.2 - fStar z.1) * h z.1 ∂P = 0 := by
  have hm : MeasurableSpace.comap (Prod.fst : X × ℝ → X) mX ≤
      (inferInstance : MeasurableSpace (X × ℝ)) :=
    measurable_fst.comap_le
  have hh_sm : StronglyMeasurable[MeasurableSpace.comap Prod.fst mX] (fun z : X × ℝ ↦ h z.1) :=
    (hh_meas.comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hY_int : Integrable (Prod.snd : X × ℝ → ℝ) P := hY.integrable one_le_two
  have hYh_int : Integrable (fun z : X × ℝ ↦ z.2 * h z.1) P := hY.integrable_mul hh
  have hpull : P[fun z : X × ℝ ↦ z.2 * h z.1 | MeasurableSpace.comap Prod.fst mX] =ᵐ[P]
      fun z : X × ℝ ↦ (P[Prod.snd | MeasurableSpace.comap Prod.fst mX] z) * h z.1 :=
    condExp_mul_of_stronglyMeasurable_right hh_sm hYh_int hY_int
  have hfh_ae : (fun z : X × ℝ ↦ fStar z.1 * h z.1) =ᵐ[P]
      P[fun z : X × ℝ ↦ z.2 * h z.1 | MeasurableSpace.comap Prod.fst mX] := by
    filter_upwards [hfStar, hpull] with z hz1 hz2
    rw [hz1, ← hz2]
  have hfh_int : Integrable (fun z : X × ℝ ↦ fStar z.1 * h z.1) P :=
    integrable_condExp.congr hfh_ae.symm
  have hsub : (fun z : X × ℝ ↦ (z.2 - fStar z.1) * h z.1) =
      fun z : X × ℝ ↦ z.2 * h z.1 - fStar z.1 * h z.1 := by
    ext z
    ring
  rw [hsub, integral_sub hYh_int hfh_int, integral_congr_ae hfh_ae, integral_condExp hm, sub_self]

/-- Exact excess-risk decomposition for squared-error loss under regression-function
orthogonality `∫ (Y - f*(X)) (f(X) - f₀(X)) dP = 0`. -/
theorem sqLoss_excess_risk_eq_sub_two_mul_inner {X : Type*} [MeasurableSpace X]
    {P : Measure (X × ℝ)} {f f₀ fStar : X → ℝ}
    (hnoise : MemLp (fun z : X × ℝ ↦ z.2 - fStar z.1) 2 P)
    (hf : MemLp (fun z : X × ℝ ↦ f z.1) 2 P)
    (hf₀ : MemLp (fun z : X × ℝ ↦ f₀ z.1) 2 P)
    (hfStar : MemLp (fun z : X × ℝ ↦ fStar z.1) 2 P)
    (horth : ∫ z : X × ℝ, (z.2 - fStar z.1) * (f z.1 - f₀ z.1) ∂P = 0) :
    (∫ z : X × ℝ, (z.2 - f z.1) ^ 2 ∂P) - (∫ z : X × ℝ, (z.2 - f₀ z.1) ^ 2 ∂P) =
      (l2Norm P (fun z : X × ℝ ↦ f z.1 - f₀ z.1)) ^ 2 -
        2 * ∫ z : X × ℝ, (f z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1) ∂P := by
  have hY : MemLp (fun z : X × ℝ ↦ z.2) 2 P := by
    have heq : (fun z : X × ℝ ↦ z.2) =
        (fun z : X × ℝ ↦ z.2 - fStar z.1) + (fun z : X × ℝ ↦ fStar z.1) := by
      ext z; simp
    rw [heq]
    exact hnoise.add hfStar
  have hint_f : Integrable (fun z : X × ℝ ↦ (z.2 - f z.1) ^ 2) P :=
    (hY.sub hf).integrable_sq
  have hint_f₀ : Integrable (fun z : X × ℝ ↦ (z.2 - f₀ z.1) ^ 2) P :=
    (hY.sub hf₀).integrable_sq
  have hdiff : MemLp (fun z : X × ℝ ↦ f z.1 - f₀ z.1) 2 P := hf.sub hf₀
  have hstar_diff : MemLp (fun z : X × ℝ ↦ fStar z.1 - f₀ z.1) 2 P := hfStar.sub hf₀
  have hint_sq : Integrable (fun z : X × ℝ ↦ (f z.1 - f₀ z.1) ^ 2) P := hdiff.integrable_sq
  have hint_noise_mul : Integrable (fun z : X × ℝ ↦ (z.2 - fStar z.1) * (f z.1 - f₀ z.1)) P :=
    hnoise.integrable_mul hdiff
  have hint_inner : Integrable (fun z : X × ℝ ↦ (f z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1)) P :=
    hdiff.integrable_mul hstar_diff
  rw [← integral_sub hint_f hint_f₀]
  have halg : (fun z : X × ℝ ↦ (z.2 - f z.1) ^ 2 - (z.2 - f₀ z.1) ^ 2) =
      fun z : X × ℝ ↦ (f z.1 - f₀ z.1) ^ 2 -
        2 * ((z.2 - fStar z.1) * (f z.1 - f₀ z.1)) -
        2 * ((f z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1)) := by
    ext z
    ring
  have hint_sub : Integrable
      (fun z : X × ℝ ↦ (f z.1 - f₀ z.1) ^ 2 - 2 * ((z.2 - fStar z.1) * (f z.1 - f₀ z.1))) P :=
    hint_sq.sub (hint_noise_mul.const_mul 2)
  rw [halg, integral_sub hint_sub (hint_inner.const_mul 2),
    integral_sub hint_sq (hint_noise_mul.const_mul 2),
    integral_const_mul, integral_const_mul, horth, mul_zero, sub_zero, l2Norm_sq]

/-- Hilbert projection inequality for squared-error loss over a convex class `ℱ`: if `f₀ ∈ ℱ`
minimizes the population squared-error risk on `ℱ`, then `⟨f - f₀, f* - f₀⟩_{L²(P)} ≤ 0` for
every `f ∈ ℱ` satisfying the `L²` and orthogonality hypotheses. -/
theorem sqLoss_convex_proj_inner_nonpos {X : Type*} [MeasurableSpace X]
    {P : Measure (X × ℝ)} {ℱ : Set (X → ℝ)} (hℱ : Convex ℝ ℱ)
    {f₀ f fStar : X → ℝ} (hf₀ : f₀ ∈ ℱ) (hf : f ∈ ℱ)
    (hmin : ∀ g ∈ ℱ, (∫ z : X × ℝ, (z.2 - f₀ z.1) ^ 2 ∂P) ≤
      ∫ z : X × ℝ, (z.2 - g z.1) ^ 2 ∂P)
    (hnoise : MemLp (fun z : X × ℝ ↦ z.2 - fStar z.1) 2 P)
    (hf_mem : MemLp (fun z : X × ℝ ↦ f z.1) 2 P)
    (hf₀_mem : MemLp (fun z : X × ℝ ↦ f₀ z.1) 2 P)
    (hfStar_mem : MemLp (fun z : X × ℝ ↦ fStar z.1) 2 P)
    (horth : ∫ z : X × ℝ, (z.2 - fStar z.1) * (f z.1 - f₀ z.1) ∂P = 0) :
    ∫ z : X × ℝ, (f z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1) ∂P ≤ 0 := by
  set I : ℝ := ∫ z : X × ℝ, (f z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1) ∂P
  set V : ℝ := (l2Norm P (fun z : X × ℝ ↦ f z.1 - f₀ z.1)) ^ 2
  have hV_nonneg : 0 ≤ V := sq_nonneg _
  by_contra hI_pos
  push Not at hI_pos
  set t : ℝ := min 1 (I / (V + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hI_pos (by linarith))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ I / (V + 1) := min_le_right _ _
  let g : X → ℝ := (1 - t) • f₀ + t • f
  have hg_mem_F : g ∈ ℱ := hℱ hf₀ hf (by linarith) ht_pos.le (by ring)
  have hg_sub : ∀ z : X × ℝ, g z.1 - f₀ z.1 = t * (f z.1 - f₀ z.1) := by
    intro z
    simp [g]
    ring
  have hg_L2 : MemLp (fun z : X × ℝ ↦ g z.1) 2 P := by
    have heq : (fun z : X × ℝ ↦ g z.1) =
        (1 - t) • (fun z : X × ℝ ↦ f₀ z.1) + t • (fun z : X × ℝ ↦ f z.1) := by
      ext z; simp [g]
    rw [heq]
    exact (hf₀_mem.const_smul (1 - t)).add (hf_mem.const_smul t)
  have hg_orth : ∫ z : X × ℝ, (z.2 - fStar z.1) * (g z.1 - f₀ z.1) ∂P = 0 := by
    have heq : (fun z : X × ℝ ↦ (z.2 - fStar z.1) * (g z.1 - f₀ z.1)) =
        fun z : X × ℝ ↦ t * ((z.2 - fStar z.1) * (f z.1 - f₀ z.1)) := by
      ext z; rw [hg_sub z]; ring
    rw [heq, integral_const_mul, horth, mul_zero]
  have hdecomp := sqLoss_excess_risk_eq_sub_two_mul_inner
    hnoise hg_L2 hf₀_mem hfStar_mem hg_orth
  have hge0 : 0 ≤ (∫ z : X × ℝ, (z.2 - g z.1) ^ 2 ∂P) -
      (∫ z : X × ℝ, (z.2 - f₀ z.1) ^ 2 ∂P) := sub_nonneg.mpr (hmin g hg_mem_F)
  have hnorm_g : (l2Norm P (fun z : X × ℝ ↦ g z.1 - f₀ z.1)) ^ 2 = t ^ 2 * V := by
    dsimp only [V]
    rw [l2Norm_sq, l2Norm_sq]
    have heq : (fun z : X × ℝ ↦ (g z.1 - f₀ z.1) ^ 2) =
        fun z : X × ℝ ↦ t ^ 2 * (f z.1 - f₀ z.1) ^ 2 := by
      ext z; rw [hg_sub z]; ring
    rw [heq, integral_const_mul]
  have hinner_g : ∫ z : X × ℝ, (g z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1) ∂P = t * I := by
    have heq : (fun z : X × ℝ ↦ (g z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1)) =
        fun z : X × ℝ ↦ t * ((f z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1)) := by
      ext z; rw [hg_sub z]; ring
    rw [heq, integral_const_mul]
  rw [hdecomp, hnorm_g, hinner_g] at hge0
  have hineq : 2 * I ≤ t * V := by
    have hmul : t * (2 * I) ≤ t * (t * V) := by nlinarith
    exact le_of_mul_le_mul_left hmul ht_pos
  have htV_lt : t * V < I := by
    calc
      t * V ≤ (I / (V + 1)) * V := mul_le_mul_of_nonneg_right ht_le_div hV_nonneg
      _ = I * (V / (V + 1)) := by ring
      _ < I * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hI_pos
        rw [div_lt_one (by linarith)]
        linarith
      _ = I := mul_one I
  linarith

/-- Quadratic growth of squared-error excess risk over a convex class `ℱ`: the excess risk
dominates the squared population `L²(P)` distance to the population minimizer `f₀`. -/
theorem sqLoss_convex_quadratic_growth {X : Type*} [MeasurableSpace X]
    {P : Measure (X × ℝ)} {ℱ : Set (X → ℝ)} (hℱ : Convex ℝ ℱ)
    {f₀ f fStar : X → ℝ} (hf₀ : f₀ ∈ ℱ) (hf : f ∈ ℱ)
    (hmin : ∀ g ∈ ℱ, (∫ z : X × ℝ, (z.2 - f₀ z.1) ^ 2 ∂P) ≤
      ∫ z : X × ℝ, (z.2 - g z.1) ^ 2 ∂P)
    (hnoise : MemLp (fun z : X × ℝ ↦ z.2 - fStar z.1) 2 P)
    (hf_mem : MemLp (fun z : X × ℝ ↦ f z.1) 2 P)
    (hf₀_mem : MemLp (fun z : X × ℝ ↦ f₀ z.1) 2 P)
    (hfStar_mem : MemLp (fun z : X × ℝ ↦ fStar z.1) 2 P)
    (horth : ∫ z : X × ℝ, (z.2 - fStar z.1) * (f z.1 - f₀ z.1) ∂P = 0) :
    (l2Norm P (fun z : X × ℝ ↦ f z.1 - f₀ z.1)) ^ 2 ≤
      (∫ z : X × ℝ, (z.2 - f z.1) ^ 2 ∂P) - (∫ z : X × ℝ, (z.2 - f₀ z.1) ^ 2 ∂P) := by
  have hdecomp := sqLoss_excess_risk_eq_sub_two_mul_inner
    hnoise hf_mem hf₀_mem hfStar_mem horth
  have hinner := sqLoss_convex_proj_inner_nonpos
    hℱ hf₀ hf hmin hnoise hf_mem hf₀_mem hfStar_mem horth
  linarith

/-- Normal equations for squared-error minimization over a linear subspace `ℱ`: the residual
`f* - f₀` is `L²(P)`-orthogonal to `f - f₀` for every `f ∈ ℱ`. -/
theorem sqLoss_subspace_proj_inner_eq_zero {X : Type*} [MeasurableSpace X]
    {P : Measure (X × ℝ)} {ℱ : Submodule ℝ (X → ℝ)}
    {f₀ f fStar : X → ℝ} (hf₀ : f₀ ∈ ℱ) (hf : f ∈ ℱ)
    (hmin : ∀ g ∈ ℱ, (∫ z : X × ℝ, (z.2 - f₀ z.1) ^ 2 ∂P) ≤
      ∫ z : X × ℝ, (z.2 - g z.1) ^ 2 ∂P)
    (hnoise : MemLp (fun z : X × ℝ ↦ z.2 - fStar z.1) 2 P)
    (hf_mem : MemLp (fun z : X × ℝ ↦ f z.1) 2 P)
    (hf₀_mem : MemLp (fun z : X × ℝ ↦ f₀ z.1) 2 P)
    (hfStar_mem : MemLp (fun z : X × ℝ ↦ fStar z.1) 2 P)
    (horth : ∫ z : X × ℝ, (z.2 - fStar z.1) * (f z.1 - f₀ z.1) ∂P = 0) :
    ∫ z : X × ℝ, (f z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1) ∂P = 0 := by
  have hle : ∫ z : X × ℝ, (f z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1) ∂P ≤ 0 :=
    sqLoss_convex_proj_inner_nonpos ℱ.convex hf₀ hf hmin hnoise hf_mem hf₀_mem hfStar_mem horth
  let f' : X → ℝ := (2 : ℝ) • f₀ - f
  have hf'_mem_F : f' ∈ ℱ := ℱ.sub_mem (ℱ.smul_mem 2 hf₀) hf
  have hf'_sub : ∀ z : X × ℝ, f' z.1 - f₀ z.1 = -(f z.1 - f₀ z.1) := by
    intro z
    simp [f']
    ring
  have hf'_L2 : MemLp (fun z : X × ℝ ↦ f' z.1) 2 P := by
    have heq : (fun z : X × ℝ ↦ f' z.1) =
        (2 : ℝ) • (fun z : X × ℝ ↦ f₀ z.1) - (fun z : X × ℝ ↦ f z.1) := by
      ext z; simp [f']
    rw [heq]
    exact (hf₀_mem.const_smul 2).sub hf_mem
  have hf'_orth : ∫ z : X × ℝ, (z.2 - fStar z.1) * (f' z.1 - f₀ z.1) ∂P = 0 := by
    have heq : (fun z : X × ℝ ↦ (z.2 - fStar z.1) * (f' z.1 - f₀ z.1)) =
        fun z : X × ℝ ↦ -((z.2 - fStar z.1) * (f z.1 - f₀ z.1)) := by
      ext z; rw [hf'_sub z]; ring
    rw [heq, integral_neg, horth, neg_zero]
  have hge_neg := sqLoss_convex_proj_inner_nonpos
    ℱ.convex hf₀ hf'_mem_F hmin hnoise hf'_L2 hf₀_mem hfStar_mem hf'_orth
  have heq_neg : (fun z : X × ℝ ↦ (f' z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1)) =
      fun z : X × ℝ ↦ -((f z.1 - f₀ z.1) * (fStar z.1 - f₀ z.1)) := by
    ext z; rw [hf'_sub z]; ring
  rw [heq_neg, integral_neg] at hge_neg
  linarith

/-- Exact Pythagorean identity for squared-error excess risk over a linear subspace `ℱ`:
excess risk equals the squared population `L²(P)` distance to the minimizer `f₀`. -/
theorem sqLoss_subspace_excess_risk_eq {X : Type*} [MeasurableSpace X]
    {P : Measure (X × ℝ)} {ℱ : Submodule ℝ (X → ℝ)}
    {f₀ f fStar : X → ℝ} (hf₀ : f₀ ∈ ℱ) (hf : f ∈ ℱ)
    (hmin : ∀ g ∈ ℱ, (∫ z : X × ℝ, (z.2 - f₀ z.1) ^ 2 ∂P) ≤
      ∫ z : X × ℝ, (z.2 - g z.1) ^ 2 ∂P)
    (hnoise : MemLp (fun z : X × ℝ ↦ z.2 - fStar z.1) 2 P)
    (hf_mem : MemLp (fun z : X × ℝ ↦ f z.1) 2 P)
    (hf₀_mem : MemLp (fun z : X × ℝ ↦ f₀ z.1) 2 P)
    (hfStar_mem : MemLp (fun z : X × ℝ ↦ fStar z.1) 2 P)
    (horth : ∫ z : X × ℝ, (z.2 - fStar z.1) * (f z.1 - f₀ z.1) ∂P = 0) :
    (∫ z : X × ℝ, (z.2 - f z.1) ^ 2 ∂P) - (∫ z : X × ℝ, (z.2 - f₀ z.1) ^ 2 ∂P) =
      (l2Norm P (fun z : X × ℝ ↦ f z.1 - f₀ z.1)) ^ 2 := by
  rw [sqLoss_excess_risk_eq_sub_two_mul_inner hnoise hf_mem hf₀_mem hfStar_mem horth,
    sqLoss_subspace_proj_inner_eq_zero hf₀ hf hmin hnoise hf_mem hf₀_mem hfStar_mem horth,
    mul_zero, sub_zero]

end ProbabilityTheory
