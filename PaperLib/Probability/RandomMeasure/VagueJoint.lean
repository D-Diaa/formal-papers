module

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Joint Vague–Real Weak Convergence and Parameter Continuity of Random Measures

This module extends `PaperLib.Probability.RandomMeasure.VagueConvergence` from sequential
vague convergence of random locally finite measures on a locally compact second-countable
Hausdorff (LCSC) Borel space `X` to:

1. **Countably-generated filter convergence and parameter continuity**: lifting Kallenberg's
   Laplace functional convergence theorem from `atTop` on `ℕ` to arbitrary countably generated
   filters (in particular neighborhoods `𝓝 θ₀` in parameter spaces) via metrizability of
   `ProbabilityMeasure (LocallyFiniteMeasure X)`.
2. **Joint determination on `LocallyFiniteMeasure X × ℝ`**: uniqueness of Borel probability laws
   on `LocallyFiniteMeasure X × ℝ` from Laplace-tail expectations
   `∫ ω, Real.exp (- ∫ z, f z ∂(ξ ω : Measure X)) * Set.indicator (Set.Ici x) 1 (Y ω) ∂P`
   for nonnegative `f : C_c(X, ℝ)` and `x : ℝ` (or `x ≥ 0` when `Y ≥ 0` a.s.).
3. **Joint weak convergence on `LocallyFiniteMeasure X × ℝ`**: weak convergence of joint laws
   along any countably generated filter from marginal Laplace convergence and Laplace-tail
   convergence at continuity points of `Y'`, together with the `Y ≥ 0` a.s. and independent
   `expMeasure θ` limit specializations.
4. **Examples on `ℝ`**: a non-constant approximating sequence `(δ_{1/(n+1)}, Y_n)` with
   `Y_n ~ expMeasure (1 + 1/(n+1))` converging jointly to `(δ_0, expMeasure 1)`, and a
   deterministic counterexample `(δ_0, 0)` vs `(δ_0, 1)` where marginal convergence holds while
   joint convergence fails.

## Main declarations

* `MeasureTheory.LocallyFiniteMeasure.isTightMeasureSet_range_of_tendsto`: tightness of every
  weakly convergent sequence in `ProbabilityMeasure (LocallyFiniteMeasure X)`.
* `ProbabilityTheory.tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported_filter`,
  `ProbabilityTheory.continuous_probabilityMeasure_map_iff_forall_laplace_compactlySupported`:
  Kallenberg's Laplace convergence theorem along arbitrary countably generated filters and
  parameter continuity characterization.
* `ProbabilityTheory.probabilityMeasure_map_prod_eq_iff_forall_laplace_Ici`,
  `ProbabilityTheory.probabilityMeasure_map_prod_eq_of_nonneg_of_forall_laplace_Ici`: joint
  uniqueness on `LocallyFiniteMeasure X × ℝ` via Laplace-tail functionals.
* `ProbabilityTheory.tendsto_probabilityMeasure_map_prod_of_forall_laplace_Ici`,
  `ProbabilityTheory.tendsto_probabilityMeasure_map_prod_of_nonneg_of_forall_laplace_Ici`,
  `ProbabilityTheory.tendsto_probabilityMeasure_map_prod_exp_of_forall_laplace_Ici`: joint weak
  convergence on `LocallyFiniteMeasure X × ℝ` from Laplace-tail convergence and independent
  exponential limit theorem.
* `ProbabilityTheory.tendsto_probabilityMeasure_map_prod_dirac_inv_expMeasure`,
  `ProbabilityTheory.not_tendsto_probabilityMeasure_map_prod_dirac_zero_one`: example and
  counterexample for joint weak convergence on `ℝ`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-! ### Tightness of weakly convergent sequences on `LocallyFiniteMeasure X` -/

namespace MeasureTheory.LocallyFiniteMeasure

section Tightness

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
private def laplaceTestBCF {f : C_c(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    BoundedContinuousFunction (LocallyFiniteMeasure X) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun ν ↦ Real.exp (- ∫ x, f x ∂(ν : Measure X)), continuous_exp_neg_integral f⟩ 1
    fun ν₁ ν₂ ↦ by
      change dist (Real.exp (- ∫ x, f x ∂(ν₁ : Measure X)))
        (Real.exp (- ∫ x, f x ∂(ν₂ : Measure X))) ≤ 1
      have h1 : 0 ≤ Real.exp (- ∫ x, f x ∂(ν₁ : Measure X)) := (Real.exp_pos _).le
      have h1' : Real.exp (- ∫ x, f x ∂(ν₁ : Measure X)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))
      have h2 : 0 ≤ Real.exp (- ∫ x, f x ∂(ν₂ : Measure X)) := (Real.exp_pos _).le
      have h2' : Real.exp (- ∫ x, f x ∂(ν₂ : Measure X)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
private lemma integrable_exp_neg_integral_id
    (μ : Measure (LocallyFiniteMeasure X)) [IsFiniteMeasure μ]
    {f : C_c(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    Integrable (fun ν : LocallyFiniteMeasure X ↦
      Real.exp (- ∫ x, f x ∂(ν : Measure X))) μ := by
  refine Integrable.of_bound
    (continuous_exp_neg_integral f).measurable.aestronglyMeasurable 1 (ae_of_all _ fun ν ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
private lemma exists_cutoff_bound_of_laplace_seq
    {μs : ℕ → ProbabilityMeasure (LocallyFiniteMeasure X)}
    {μ : ProbabilityMeasure (LocallyFiniteMeasure X)}
    (hlap : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
      Tendsto (fun n ↦ ∫ ν, Real.exp (- ∫ x, f x ∂(ν : Measure X))
          ∂(μs n : Measure (LocallyFiniteMeasure X)))
        atTop (𝓝 (∫ ν, Real.exp (- ∫ x, f x ∂(ν : Measure X))
          ∂(μ : Measure (LocallyFiniteMeasure X)))))
    (χ : C_c(X, ℝ)) (hχ0 : ∀ x, 0 ≤ χ x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      (μs n : Measure (LocallyFiniteMeasure X))
        {ν : LocallyFiniteMeasure X | B < ∫ x, χ x ∂(ν : Measure X)} ≤
          ENNReal.ofReal δ := by
  have hscale (t : ℝ) (ν : LocallyFiniteMeasure X) :
      ∫ x, (t • χ) x ∂(ν : Measure X) = t * ∫ x, χ x ∂(ν : Measure X) :=
    integral_const_mul t _
  have hlim0 : Tendsto (fun k : ℕ ↦
      ∫ ν, Real.exp (- ((1 / (k + 1 : ℝ)) * ∫ x, χ x ∂(ν : Measure X)))
        ∂(μ : Measure (LocallyFiniteMeasure X))) atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∫ _ : LocallyFiniteMeasure X, (1 : ℝ)
        ∂(μ : Measure (LocallyFiniteMeasure X)) := by simp
    conv_rhs => rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦
        (continuous_exp_neg_integral ((1 / (k + 1 : ℝ)) • χ)).measurable.aestronglyMeasurable.congr
          (ae_of_all _ fun ν ↦ by dsimp only; rw [hscale]))
      (integrable_const 1)
      (fun k ↦ ae_of_all _ fun ν ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (by positivity) (integral_nonneg hχ0))))
      (ae_of_all _ fun ν ↦ by
        have h0 : Tendsto (fun k : ℕ ↦
            -((1 / (k + 1 : ℝ)) * ∫ x, χ x ∂(ν : Measure X))) atTop (𝓝 0) := by
          simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
            (∫ x, χ x ∂(ν : Measure X))).neg
        have hexp0 : Tendsto (fun k : ℕ ↦
            Real.exp (-((1 / (k + 1 : ℝ)) * ∫ x, χ x ∂(ν : Measure X)))) atTop
              (𝓝 (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp h0
        simpa [Real.exp_zero, ← h1] using hexp0)
  obtain ⟨k, hk⟩ := (hlim0.eventually (lt_mem_nhds (by linarith : 1 - δ / 4 < 1))).exists
  let t : ℝ := 1 / (k + 1 : ℝ)
  have ht_pos : 0 < t := by positivity
  let f : C_c(X, ℝ) := t • χ
  have hf_nn (x : X) : 0 ≤ f x := mul_nonneg ht_pos.le (hχ0 x)
  have hlap_f := hlap f hf_nn
  have hf_eq (ν : LocallyFiniteMeasure X) :
      ∫ x, f x ∂(ν : Measure X) = t * ∫ x, χ x ∂(ν : Measure X) := hscale t ν
  simp_rw [hf_eq] at hlap_f
  obtain ⟨N, hN⟩ := (hlap_f.eventually (lt_mem_nhds
    (show 1 - δ / 2 < ∫ ν, Real.exp (-(t * ∫ x, χ x ∂(ν : Measure X)))
      ∂(μ : Measure (LocallyFiniteMeasure X)) by linarith))).exists_forall_of_atTop
  have hfin_bound (n : ℕ) (_ : n < N) : ∃ R : ℝ, 0 < R ∧
      (μs n : Measure (LocallyFiniteMeasure X))
        {ν : LocallyFiniteMeasure X | R < ∫ x, χ x ∂(ν : Measure X)} ≤ ENNReal.ofReal δ := by
    have htail : Tendsto (fun j : ℕ ↦ (μs n : Measure (LocallyFiniteMeasure X))
        {ν : LocallyFiniteMeasure X | (j : ℝ) < ∫ x, χ x ∂(ν : Measure X)}) atTop (𝓝 0) := by
      have hinter : (⋂ j : ℕ, {ν : LocallyFiniteMeasure X |
          (j : ℝ) < ∫ x, χ x ∂(ν : Measure X)}) = ∅ := by
        ext ν
        simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
        exact exists_nat_ge _
      have h1 := tendsto_measure_iInter_atTop (μ := (μs n : Measure (LocallyFiniteMeasure X)))
        (fun j ↦ (isOpen_lt continuous_const
          (continuous_integral χ)).measurableSet.nullMeasurableSet)
        (fun a b hab ν hν ↦ lt_of_le_of_lt (Nat.cast_le.mpr hab) hν)
        ⟨0, measure_ne_top _ _⟩
      rwa [hinter, measure_empty] at h1
    obtain ⟨j, hj⟩ := (htail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
    refine ⟨(j : ℝ) + 1, by positivity, (measure_mono fun ν hν ↦ ?_).trans hj.le⟩
    exact lt_trans (show (j : ℝ) < (j : ℝ) + 1 by linarith) hν
  let Rfin : ℕ → ℝ := fun n ↦ if h : n < N then (hfin_bound n h).choose else 0
  let B : ℝ := max (1 / t) (∑ n ∈ Finset.range N, Rfin n)
  refine ⟨B, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hR_le_B : Rfin n ≤ B := (Finset.single_le_sum (fun j _ ↦ by
        dsimp only [Rfin]; split_ifs with hj
        · exact (hfin_bound j hj).choose_spec.1.le
        · exact le_rfl) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    have hspec := (hfin_bound n hn).choose_spec.2
    rw [← show Rfin n = (hfin_bound n hn).choose from dite_eq_left hn] at hspec
    exact (measure_mono fun ν hν ↦ lt_of_le_of_lt hR_le_B hν).trans hspec
  · have hlap_n := hN n (not_lt.mp hn)
    let E : Set (LocallyFiniteMeasure X) :=
      {ν : LocallyFiniteMeasure X | B < ∫ x, χ x ∂(ν : Measure X)}
    have hE_meas : MeasurableSet E :=
      (isOpen_lt continuous_const (continuous_integral χ)).measurableSet
    have hexp_int : Integrable (fun ν : LocallyFiniteMeasure X ↦
        Real.exp (-(t * ∫ x, χ x ∂(ν : Measure X))))
        (μs n : Measure (LocallyFiniteMeasure X)) := by
      simpa only [hf_eq] using
        integrable_exp_neg_integral_id (μs n : Measure (LocallyFiniteMeasure X)) hf_nn
    have hmarkov : (1 / 2 : ℝ) * (μs n : Measure (LocallyFiniteMeasure X)).real E ≤
        ∫ ν, (1 - Real.exp (-(t * ∫ x, χ x ∂(ν : Measure X))))
          ∂(μs n : Measure (LocallyFiniteMeasure X)) := by
      rw [show (1 / 2 : ℝ) * (μs n : Measure (LocallyFiniteMeasure X)).real E =
          ∫ ν, E.indicator (fun _ ↦ (1 / 2 : ℝ)) ν
            ∂(μs n : Measure (LocallyFiniteMeasure X)) by
        rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]]
      refine integral_mono ((integrable_const (1 / 2 : ℝ)).indicator hE_meas)
        ((integrable_const 1).sub hexp_int) fun ν ↦ ?_
      by_cases hν : ν ∈ E
      · simp only [hν, indicator_of_mem]
        have h1_lt : 1 < t * ∫ x, χ x ∂(ν : Measure X) := by
          have := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_left _ _) hν) ht_pos
          rwa [mul_one_div_cancel ht_pos.ne'] at this
        have hexp_le : Real.exp (-(t * ∫ x, χ x ∂(ν : Measure X))) ≤ 1 / 2 :=
          (Real.exp_le_exp.mpr
            (by linarith : -(t * ∫ x, χ x ∂(ν : Measure X)) ≤ -1)).trans <| by
              rw [Real.exp_neg]
              exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
                (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans (by norm_num)
        linarith
      · simp only [hν, not_false_eq_true, indicator_of_notMem]
        have hexp1 : Real.exp (-(t * ∫ x, χ x ∂(ν : Measure X))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht_pos.le (integral_nonneg hχ0)))
        linarith
    have hrhs_eq :
        ∫ ν, (1 - Real.exp (-(t * ∫ x, χ x ∂(ν : Measure X))))
            ∂(μs n : Measure (LocallyFiniteMeasure X)) =
          1 - ∫ ν, Real.exp (-(t * ∫ x, χ x ∂(ν : Measure X)))
            ∂(μs n : Measure (LocallyFiniteMeasure X)) := by
      rw [integral_sub (integrable_const 1) hexp_int, integral_const]; simp
    have hreal_le : (μs n : Measure (LocallyFiniteMeasure X)).real E ≤ δ := by linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μs n : Measure (LocallyFiniteMeasure X)) E)]
    exact ENNReal.ofReal_le_ofReal hreal_le

/-- A weakly convergent sequence of probability measures on `LocallyFiniteMeasure X` (for an LCSC
Hausdorff Borel space `X`) forms a tight family of measures. -/
theorem isTightMeasureSet_range_of_tendsto
    {μs : ℕ → ProbabilityMeasure (LocallyFiniteMeasure X)}
    {μ : ProbabilityMeasure (LocallyFiniteMeasure X)}
    (h : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure (LocallyFiniteMeasure X))) := by
  have hlap : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
      Tendsto (fun n ↦ ∫ ν, Real.exp (- ∫ x, f x ∂(ν : Measure X))
          ∂(μs n : Measure (LocallyFiniteMeasure X)))
        atTop (𝓝 (∫ ν, Real.exp (- ∫ x, f x ∂(ν : Measure X))
          ∂(μ : Measure (LocallyFiniteMeasure X)))) :=
    fun f hf ↦ (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) (laplaceTestBCF hf)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε_top : ε = ∞
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro - ⟨n, rfl⟩; simp [hε_top]
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let K := CompactExhaustion.choice X
  have hcut (m : ℕ) : ∃ χ : C_c(X, ℝ), Set.EqOn χ 1 (K m) ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨g, hg1, hgcomp, -, hgIcc⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (K.isCompact m) isOpen_univ (subset_univ _)
    exact ⟨⟨g, hgcomp⟩, hg1, hgIcc⟩
  choose χ hχ1 hχIcc using hcut
  have hbound (m : ℕ) :=
    exists_cutoff_bound_of_laplace_seq hlap (χ m) (fun x ↦ (hχIcc m x).1)
      (by positivity : 0 < ε.toReal / 2 ^ (m + 1))
  choose B _ hB_le using hbound
  let C : Set (LocallyFiniteMeasure X) :=
    {ν : LocallyFiniteMeasure X | ∀ m, ∫ x, χ m x ∂(ν : Measure X) ≤ B m}
  refine ⟨C, isCompact_setOf_forall_integral_le K (fun m x ↦ (hχIcc m x).1) hχ1 B, ?_⟩
  rintro - ⟨n, rfl⟩
  have hcompl_eq : Cᶜ = ⋃ m : ℕ,
      {ν : LocallyFiniteMeasure X | B m < ∫ x, χ m x ∂(ν : Measure X)} := by
    ext ν; simp [C]
  rw [hcompl_eq]
  calc (μs n : Measure (LocallyFiniteMeasure X))
        (⋃ m : ℕ, {ν : LocallyFiniteMeasure X | B m < ∫ x, χ m x ∂(ν : Measure X)})
      ≤ ∑' m : ℕ, (μs n : Measure (LocallyFiniteMeasure X))
          {ν : LocallyFiniteMeasure X | B m < ∫ x, χ m x ∂(ν : Measure X)} :=
        measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (ε.toReal / 2 ^ (m + 1)) := tsum_le_tsum fun m ↦ hB_le m n
    _ = ENNReal.ofReal (∑' m : ℕ, ε.toReal / 2 / 2 ^ m) := by
        have heq (m : ℕ) : ε.toReal / 2 ^ (m + 1) = ε.toReal / 2 / 2 ^ m := by
          rw [pow_succ', div_div]
        simp_rw [heq]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
          (summable_geometric_two' ε.toReal)).symm
    _ = ε := by rw [tsum_geometric_two', ENNReal.ofReal_toReal hε_top]

end Tightness

end MeasureTheory.LocallyFiniteMeasure

/-! ### Filter Kallenberg theorem, joint Laplace determination, and joint weak convergence -/

namespace ProbabilityTheory

section JointAndFilter

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **Kallenberg's vague convergence theorem along arbitrary countably generated filters**: on an
LCSC Hausdorff Borel space `X`, for any countably generated filter `l` on an index type `ι` (such
as `𝓝 θ₀` in a first-countable parameter space), random locally finite measures `ξ i` converge in
distribution to `ξ'` along `l` if and only if their Laplace functionals converge along `l` for
every nonnegative `f : C_c(X, ℝ)`. -/
theorem tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported_filter
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (i : ι) → Ω i → LocallyFiniteMeasure X} {ξ' : Ω' → LocallyFiniteMeasure X}
    (hξ : ∀ i, Measurable (ξ i)) (hξ' : Measurable ξ') :
    Tendsto
        (fun i ↦ (ProbabilityMeasure.map ⟨P i, inferInstance⟩ (ξ i) :
          ProbabilityMeasure (LocallyFiniteMeasure X)))
        l (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ ξ')) ↔
      ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
        Tendsto (fun i ↦ ∫ ω, Real.exp (- ∫ x, f x ∂(ξ i ω : Measure X)) ∂(P i)) l
          (𝓝 (∫ ω, Real.exp (- ∫ x, f x ∂(ξ' ω : Measure X)) ∂P')) := by
  constructor
  · intro hlim f hf
    let F := LocallyFiniteMeasure.laplaceTestBCF hf
    have hF := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) F
    have hmap_i (i : ι) :
        ∫ ν, F ν ∂(ProbabilityMeasure.map ⟨P i, inferInstance⟩ (ξ i) :
          Measure (LocallyFiniteMeasure X)) =
          ∫ ω, Real.exp (- ∫ x, f x ∂(ξ i ω : Measure X)) ∂(P i) :=
      integral_map (hξ i).aemeasurable F.continuous.aestronglyMeasurable
    have hmap_lim :
        ∫ ν, F ν ∂(ProbabilityMeasure.map ⟨P', inferInstance⟩ ξ' :
          Measure (LocallyFiniteMeasure X)) =
          ∫ ω, Real.exp (- ∫ x, f x ∂(ξ' ω : Measure X)) ∂P' :=
      integral_map hξ'.aemeasurable F.continuous.aestronglyMeasurable
    exact hF.congr (fun i ↦ hmap_i i) |>.trans (by rw [hmap_lim])
  · intro hlap
    refine Filter.tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
    refine (tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
      (fun n ↦ hξ (u n)) hξ').mpr fun f hf ↦ ?_
    exact (hlap f hf).comp hu

/-- **Parameter continuity of random-measure laws via Laplace functionals**: if `Θ` is a
first-countable topological space, a parameterized family
`θ ↦ ProbabilityMeasure.map ⟨P θ, _⟩ (ξ θ)` depends continuously on `θ` in the weak-vague
topology if and only if every Laplace functional
`θ ↦ ∫ ω, Real.exp (- ∫ x, f x ∂(ξ θ ω : Measure X)) ∂(P θ)` is continuous for nonnegative
`f : C_c(X, ℝ)`. -/
theorem continuous_probabilityMeasure_map_iff_forall_laplace_compactlySupported
    {Θ : Type*} [TopologicalSpace Θ] [FirstCountableTopology Θ]
    {Ω : Θ → Type*} [∀ θ, MeasurableSpace (Ω θ)]
    {P : (θ : Θ) → Measure (Ω θ)} [∀ θ, IsProbabilityMeasure (P θ)]
    {ξ : (θ : Θ) → Ω θ → LocallyFiniteMeasure X} (hξ : ∀ θ, Measurable (ξ θ)) :
    Continuous (fun θ ↦ (ProbabilityMeasure.map ⟨P θ, inferInstance⟩ (ξ θ) :
        ProbabilityMeasure (LocallyFiniteMeasure X))) ↔
      ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
        Continuous (fun θ ↦ ∫ ω, Real.exp (- ∫ x, f x ∂(ξ θ ω : Measure X)) ∂(P θ)) := by
  simp only [continuous_iff_continuousAt, ContinuousAt]
  refine ⟨fun h f hf θ₀ ↦
    (tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported_filter hξ (hξ θ₀)).mp
      (h θ₀) f hf,
    fun h θ₀ ↦
    (tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported_filter hξ (hξ θ₀)).mpr
      fun f hf ↦ h f hf θ₀⟩

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
private lemma generateFrom_prod_Ici_eq :
    (inferInstance : MeasurableSpace (LocallyFiniteMeasure X × ℝ)) =
      MeasurableSpace.generateFrom
        {s : Set (LocallyFiniteMeasure X × ℝ) |
          ∃ (A : Set (LocallyFiniteMeasure X)) (_ : MeasurableSet A) (x : ℝ),
            s = A ×ˢ Set.Ici x} := by
  let 𝒮 : Set (Set (LocallyFiniteMeasure X × ℝ)) :=
    {s | ∃ (A : Set (LocallyFiniteMeasure X)) (_ : MeasurableSet A) (x : ℝ),
      s = A ×ˢ Set.Ici x}
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s ⟨A, hA, x, hs⟩ ↦ by
    rw [hs]; exact hA.prod measurableSet_Ici)
  have hfst : MeasurableSpace.comap (Prod.fst : LocallyFiniteMeasure X × ℝ → _) inferInstance ≤
      MeasurableSpace.generateFrom 𝒮 := by
    refine MeasurableSpace.comap_le_iff_le_map.mpr fun A hA ↦ ?_
    have hunion : Prod.fst ⁻¹' A = ⋃ n : ℕ, A ×ˢ Set.Ici (-(n : ℝ)) := by
      ext ⟨η, y⟩
      simp only [mem_preimage, mem_iUnion, mem_prod, mem_Ici]
      refine ⟨fun hη ↦ ?_, fun ⟨_, hη, _⟩ ↦ hη⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (-y)
      exact ⟨n, hη, by linarith⟩
    rw [MeasurableSpace.map_def, hunion]
    exact MeasurableSet.iUnion fun n ↦
      MeasurableSpace.measurableSet_generateFrom ⟨A, hA, -(n : ℝ), rfl⟩
  have hsnd : MeasurableSpace.comap (Prod.snd : LocallyFiniteMeasure X × ℝ → _) inferInstance ≤
      MeasurableSpace.generateFrom 𝒮 := by
    rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ici ℝ,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro - ⟨_, ⟨x, rfl⟩, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, MeasurableSet.univ, x, ?_⟩
    ext ⟨_, _⟩; simp
  exact sup_le hfst hsnd

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
private lemma isPiSystem_prod_Ici :
    IsPiSystem
      {s : Set (LocallyFiniteMeasure X × ℝ) |
        ∃ (A : Set (LocallyFiniteMeasure X)) (_ : MeasurableSet A) (x : ℝ),
          s = A ×ˢ Set.Ici x} := by
  rintro _ ⟨A₁, hA₁, x₁, rfl⟩ _ ⟨A₂, hA₂, x₂, rfl⟩ -
  refine ⟨A₁ ∩ A₂, hA₁.inter hA₂, max x₁ x₂, ?_⟩
  ext ⟨η, y⟩
  simp only [mem_inter_iff, mem_prod, mem_Ici, max_le_iff]
  tauto

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
private lemma integral_laplace_tail_eq_slice
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → LocallyFiniteMeasure X} {Y : Ω → ℝ}
    (hξ : Measurable ξ) (hY : Measurable Y) (f : C_c(X, ℝ)) (x : ℝ) :
    ∫ ω, Real.exp (- ∫ z, f z ∂(ξ ω : Measure X)) *
        Set.indicator (Set.Ici x) 1 (Y ω) ∂P =
      ∫ η, Real.exp (- ∫ z, f z ∂(η : Measure X))
        ∂(((P.map (fun ω ↦ (ξ ω, Y ω))).restrict (Set.univ ×ˢ Set.Ici x)).map Prod.fst) := by
  have hm_exp : Measurable (fun η : LocallyFiniteMeasure X ↦
      Real.exp (- ∫ z, f z ∂(η : Measure X))) :=
    (LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable
  have hmeas_rect : MeasurableSet (Set.univ ×ˢ Set.Ici x : Set (LocallyFiniteMeasure X × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  have hind_eq : (fun p : LocallyFiniteMeasure X × ℝ ↦
      (Set.univ ×ˢ Set.Ici x).indicator
        (fun q : LocallyFiniteMeasure X × ℝ ↦
          Real.exp (- ∫ z, f z ∂(q.1 : Measure X))) p) =
      fun p : LocallyFiniteMeasure X × ℝ ↦
        Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici x) 1 p.2 := by
    ext ⟨η, y⟩
    by_cases hy : x ≤ y
    · simp [hy]
    · simp [hy]
  have hm_prod : Measurable (fun p : LocallyFiniteMeasure X × ℝ ↦
      Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici x) 1 p.2) :=
    (hm_exp.comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_Ici).comp measurable_snd)
  rw [integral_map measurable_fst.aemeasurable hm_exp.aestronglyMeasurable,
    ← integral_indicator hmeas_rect, hind_eq,
    integral_map (hξ.prodMk hY).aemeasurable hm_prod.aestronglyMeasurable]

/-- **Joint determination on `LocallyFiniteMeasure X × ℝ` via Laplace-tail functionals**: on an
LCSC Hausdorff Borel space `X`, two measurable pairs `(ξ₁, Y₁)` (under `P₁`) and `(ξ₂, Y₂)`
(under `P₂`) have the same joint law in `ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)` if and
only if their Laplace-tail expectations agree for every nonnegative `f : C_c(X, ℝ)` and every
threshold `x : ℝ`. -/
theorem probabilityMeasure_map_prod_eq_iff_forall_laplace_Ici
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {ξ₁ : Ω₁ → LocallyFiniteMeasure X} {Y₁ : Ω₁ → ℝ}
    {ξ₂ : Ω₂ → LocallyFiniteMeasure X} {Y₂ : Ω₂ → ℝ}
    (hξ₁ : Measurable ξ₁) (hY₁ : Measurable Y₁)
    (hξ₂ : Measurable ξ₂) (hY₂ : Measurable Y₂) :
    (ProbabilityMeasure.map ⟨P₁, inferInstance⟩ (fun ω ↦ (ξ₁ ω, Y₁ ω)) :
        ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)) =
      ProbabilityMeasure.map ⟨P₂, inferInstance⟩ (fun ω ↦ (ξ₂ ω, Y₂ ω)) ↔
      ∀ f : C_c(X, ℝ), (∀ z, 0 ≤ f z) → ∀ x : ℝ,
        ∫ ω, Real.exp (- ∫ z, f z ∂(ξ₁ ω : Measure X)) *
          Set.indicator (Set.Ici x) 1 (Y₁ ω) ∂P₁ =
        ∫ ω, Real.exp (- ∫ z, f z ∂(ξ₂ ω : Measure X)) *
          Set.indicator (Set.Ici x) 1 (Y₂ ω) ∂P₂ := by
  constructor
  · intro heq f _ x
    have hmap : P₁.map (fun ω ↦ (ξ₁ ω, Y₁ ω)) = P₂.map (fun ω ↦ (ξ₂ ω, Y₂ ω)) :=
      congrArg ProbabilityMeasure.toMeasure heq
    have hm : AEStronglyMeasurable (fun p : LocallyFiniteMeasure X × ℝ ↦
        Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici x) 1 p.2)
        (P₁.map (fun ω ↦ (ξ₁ ω, Y₁ ω))) :=
      (((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp measurable_fst).mul
        ((measurable_const.indicator measurableSet_Ici).comp measurable_snd)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun p : LocallyFiniteMeasure X × ℝ ↦
        Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici x) 1 p.2)
        (P₂.map (fun ω ↦ (ξ₂ ω, Y₂ ω))) := hmap ▸ hm
    rw [← integral_map (hξ₁.prodMk hY₁).aemeasurable hm, hmap,
      integral_map (hξ₂.prodMk hY₂).aemeasurable hm2]
  · intro htail
    let Q₁ : Measure (LocallyFiniteMeasure X × ℝ) := P₁.map (fun ω ↦ (ξ₁ ω, Y₁ ω))
    let Q₂ : Measure (LocallyFiniteMeasure X × ℝ) := P₂.map (fun ω ↦ (ξ₂ ω, Y₂ ω))
    have hQ₁_prob : IsProbabilityMeasure Q₁ :=
      (Measure.isProbabilityMeasure_map_iff (hξ₁.prodMk hY₁).aemeasurable).mpr inferInstance
    have hQ₂_prob : IsProbabilityMeasure Q₂ :=
      (Measure.isProbabilityMeasure_map_iff (hξ₂.prodMk hY₂).aemeasurable).mpr inferInstance
    refine ProbabilityMeasure.toMeasure_injective ?_
    change Q₁ = Q₂
    refine MeasureTheory.ext_of_generate_finite _ generateFrom_prod_Ici_eq isPiSystem_prod_Ici
      ?_ (by simp [Q₁, Q₂])
    rintro - ⟨A, hA, x, rfl⟩
    let μ₁ : Measure (LocallyFiniteMeasure X) :=
      (Q₁.restrict (Set.univ ×ˢ Set.Ici x)).map Prod.fst
    let μ₂ : Measure (LocallyFiniteMeasure X) :=
      (Q₂.restrict (Set.univ ×ˢ Set.Ici x)).map Prod.fst
    have hμ₁_fin : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
    have hμ₂_fin : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map _ _
    have hrect_eq (Q : Measure (LocallyFiniteMeasure X × ℝ)) :
        ((Q.restrict (Set.univ ×ˢ Set.Ici x)).map Prod.fst) A = Q (A ×ˢ Set.Ici x) := by
      rw [Measure.map_apply measurable_fst hA,
        Measure.restrict_apply (measurable_fst hA)]
      congr 1
      ext ⟨η, y⟩
      simp
    have hμ_int (f : C_c(X, ℝ)) (hf : ∀ z, 0 ≤ f z) :
        ∫ η, Real.exp (- ∫ z, f z ∂(η : Measure X)) ∂μ₁ =
          ∫ η, Real.exp (- ∫ z, f z ∂(η : Measure X)) ∂μ₂ := by
      rw [← integral_laplace_tail_eq_slice hξ₁ hY₁ f x,
        ← integral_laplace_tail_eq_slice hξ₂ hY₂ f x]
      exact htail f hf x
    have hmass_real : (μ₁ Set.univ).toReal = (μ₂ Set.univ).toReal := by
      have h0 := hμ_int 0 (fun _ ↦ le_rfl)
      simpa only [CompactlySupportedContinuousMap.coe_zero, Pi.zero_apply, integral_zero,
        neg_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one, Measure.real] using h0
    have hmass : μ₁ Set.univ = μ₂ Set.univ :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp hmass_real
    have hμ_eq : μ₁ = μ₂ := by
      by_cases hc0 : μ₁ Set.univ = 0
      · have h1 : μ₁ = 0 := Measure.measure_univ_eq_zero.mp hc0
        have h2 : μ₂ = 0 := Measure.measure_univ_eq_zero.mp (hmass ▸ hc0)
        rw [h1, h2]
      · let c : ℝ≥0∞ := μ₁ Set.univ
        have hc_ne_top : c ≠ ∞ := measure_ne_top μ₁ _
        let ν₁ : Measure (LocallyFiniteMeasure X) := c⁻¹ • μ₁
        let ν₂ : Measure (LocallyFiniteMeasure X) := c⁻¹ • μ₂
        have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by
          simp only [ν₁, smul_apply, smul_eq_mul, c]
          exact ENNReal.inv_mul_cancel hc0 hc_ne_top⟩
        have hν₂_prob : IsProbabilityMeasure ν₂ := ⟨by
          simp only [ν₂, smul_apply, smul_eq_mul, c, hmass]
          exact ENNReal.inv_mul_cancel (hmass ▸ hc0) (hmass ▸ hc_ne_top)⟩
        have hν_prob_eq :
            (ProbabilityMeasure.map ⟨ν₁, hν₁_prob⟩ id :
                ProbabilityMeasure (LocallyFiniteMeasure X)) =
              ProbabilityMeasure.map ⟨ν₂, hν₂_prob⟩ id := by
          refine (probabilityMeasure_map_eq_iff_forall_laplace_compactlySupported
            measurable_id measurable_id).mpr fun f hf ↦ ?_
          change ∫ η, Real.exp (- ∫ z, f z ∂(η : Measure X)) ∂ν₁ =
            ∫ η, Real.exp (- ∫ z, f z ∂(η : Measure X)) ∂ν₂
          simp only [ν₁, ν₂, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
          rw [hμ_int f hf]
        have hν_eq : ν₁ = ν₂ := by
          have h := congrArg ProbabilityMeasure.toMeasure hν_prob_eq
          change ν₁.map id = ν₂.map id at h
          simpa using h
        have hmul := congrArg (fun ρ : Measure (LocallyFiniteMeasure X) ↦ c • ρ) hν_eq
        dsimp only [ν₁, ν₂] at hmul
        rw [smul_smul, smul_smul, ENNReal.mul_inv_cancel hc0 hc_ne_top, one_smul,
          one_smul] at hmul
        exact hmul
    rw [← hrect_eq Q₁, ← hrect_eq Q₂]
    exact congrArg (fun ρ : Measure (LocallyFiniteMeasure X) ↦ ρ A) hμ_eq

/-- **Nonnegative-threshold joint determination on `LocallyFiniteMeasure X × ℝ`**: when `Y₁ ≥ 0`
`P₁`-a.s. and `Y₂ ≥ 0` `P₂`-a.s., equality of Laplace-tail expectations for all nonnegative
`f : C_c(X, ℝ)` and all nonnegative thresholds `x ≥ 0` already determines the joint law in
`ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)`. -/
theorem probabilityMeasure_map_prod_eq_of_nonneg_of_forall_laplace_Ici
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {ξ₁ : Ω₁ → LocallyFiniteMeasure X} {Y₁ : Ω₁ → ℝ}
    {ξ₂ : Ω₂ → LocallyFiniteMeasure X} {Y₂ : Ω₂ → ℝ}
    (hξ₁ : Measurable ξ₁) (hY₁ : Measurable Y₁)
    (hξ₂ : Measurable ξ₂) (hY₂ : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P₁, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P₂, 0 ≤ Y₂ ω)
    (h : ∀ f : C_c(X, ℝ), (∀ z, 0 ≤ f z) → ∀ x : ℝ, 0 ≤ x →
      ∫ ω, Real.exp (- ∫ z, f z ∂(ξ₁ ω : Measure X)) *
        Set.indicator (Set.Ici x) 1 (Y₁ ω) ∂P₁ =
      ∫ ω, Real.exp (- ∫ z, f z ∂(ξ₂ ω : Measure X)) *
        Set.indicator (Set.Ici x) 1 (Y₂ ω) ∂P₂) :
    (ProbabilityMeasure.map ⟨P₁, inferInstance⟩ (fun ω ↦ (ξ₁ ω, Y₁ ω)) :
        ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)) =
      ProbabilityMeasure.map ⟨P₂, inferInstance⟩ (fun ω ↦ (ξ₂ ω, Y₂ ω)) := by
  refine (probabilityMeasure_map_prod_eq_iff_forall_laplace_Ici hξ₁ hY₁ hξ₂ hY₂).mpr
    fun f hf x ↦ ?_
  rcases le_or_gt 0 x with hx | hx
  · exact h f hf x hx
  · have h1 :
        ∫ ω, Real.exp (- ∫ z, f z ∂(ξ₁ ω : Measure X)) *
          Set.indicator (Set.Ici x) 1 (Y₁ ω) ∂P₁ =
        ∫ ω, Real.exp (- ∫ z, f z ∂(ξ₁ ω : Measure X)) *
          Set.indicator (Set.Ici (0 : ℝ)) 1 (Y₁ ω) ∂P₁ := by
      refine integral_congr_ae (hY₁_nn.mono fun ω hω ↦ ?_)
      have hxω : x ≤ Y₁ ω := hx.le.trans hω
      simp [hxω, hω]
    have h2 :
        ∫ ω, Real.exp (- ∫ z, f z ∂(ξ₂ ω : Measure X)) *
          Set.indicator (Set.Ici x) 1 (Y₂ ω) ∂P₂ =
        ∫ ω, Real.exp (- ∫ z, f z ∂(ξ₂ ω : Measure X)) *
          Set.indicator (Set.Ici (0 : ℝ)) 1 (Y₂ ω) ∂P₂ := by
      refine integral_congr_ae (hY₂_nn.mono fun ω hω ↦ ?_)
      have hxω : x ≤ Y₂ ω := hx.le.trans hω
      simp [hxω, hω]
    rw [h1, h2]
    exact h f hf 0 le_rfl

private lemma integral_ite_Ici_eq_measureReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : Measurable Y) (x : ℝ) :
    ∫ ω, (if x ≤ Y ω then (1 : ℝ) else 0) ∂P = P.real {ω | x ≤ Y ω} := by
  have hmeas : MeasurableSet {ω | x ≤ Y ω} := hY measurableSet_Ici
  have heq : (fun ω ↦ if x ≤ Y ω then (1 : ℝ) else 0) =
      {ω | x ≤ Y ω}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : x ≤ Y ω <;> simp [hω]
  rw [heq, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
private lemma tendsto_snd_probabilityMeasure_of_laplace_Ici_seq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure X} {Y : (n : ℕ) → Ω n → ℝ}
    {ξ' : Ω' → LocallyFiniteMeasure X} {Y' : Ω' → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hY' : Measurable Y')
    (hjoint : ∀ f : C_c(X, ℝ), (∀ z, 0 ≤ f z) → ∀ x : ℝ, P' {ω | Y' ω = x} = 0 →
      Tendsto (fun n ↦ ∫ ω, Real.exp (- ∫ z, f z ∂(ξ n ω : Measure X)) *
          (if x ≤ Y n ω then 1 else 0) ∂(P n))
        atTop (𝓝 (∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) *
          (if x ≤ Y' ω then 1 else 0) ∂P'))) :
    Tendsto (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (Y n) : ProbabilityMeasure ℝ))
      atTop (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ Y')) := by
  refine ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf.mpr fun x hx ↦ ?_
  have htail_lt {r : ℝ} (hr : P' {ω | Y' ω = r} = 0) :
      Tendsto (fun n ↦ (P n).real {ω | Y n ω < r}) atTop (𝓝 (cdf ((P'.map Y') : Measure ℝ) r)) := by
    have h0 := hjoint 0 (fun _ ↦ le_rfl) r hr
    have hzero (ν : LocallyFiniteMeasure X) :
        Real.exp (- ∫ z, (0 : C_c(X, ℝ)) z ∂(ν : Measure X)) = 1 := by simp
    simp_rw [hzero, one_mul, integral_ite_Ici_eq_measureReal (hY _),
      integral_ite_Ici_eq_measureReal hY'] at h0
    have hcompl_n (n : ℕ) : (P n).real {ω | Y n ω < r} = 1 - (P n).real {ω | r ≤ Y n ω} := by
      have hm_n : MeasurableSet {ω | r ≤ Y n ω} := (hY n) measurableSet_Ici
      have hsub : {ω | Y n ω < r} = {ω | r ≤ Y n ω}ᶜ := by ext ω; simp
      rw [hsub, measureReal_compl hm_n, probReal_univ]
    have hcompl' : P'.real {ω | Y' ω < r} = 1 - P'.real {ω | r ≤ Y' ω} := by
      have hm' : MeasurableSet {ω | r ≤ Y' ω} := hY' measurableSet_Ici
      have hsub : {ω | Y' ω < r} = {ω | r ≤ Y' ω}ᶜ := by ext ω; simp
      rw [hsub, measureReal_compl hm', probReal_univ]
    have hcdf_eq : cdf ((P'.map Y') : Measure ℝ) r = P'.real {ω | Y' ω < r} := by
      rw [Measure.cdf_map P' Y' hY'.aemeasurable r]
      have hdiff : Y' ⁻¹' Set.Iic r = {ω | Y' ω < r} ∪ {ω | Y' ω = r} := by
        ext ω; simp [le_iff_lt_or_eq]
      have hm_eq : MeasurableSet {ω | Y' ω = r} := hY' (measurableSet_singleton r)
      have hdisj : Disjoint {ω | Y' ω < r} {ω | Y' ω = r} :=
        Set.disjoint_left.mpr fun ω (h1 : Y' ω < r) (h2 : Y' ω = r) ↦ ne_of_lt h1 h2
      rw [hdiff, measureReal_union hdisj hm_eq (measure_ne_top P' _) (measure_ne_top P' _),
        show P'.real {ω | Y' ω = r} = 0 by simp [Measure.real, hr], add_zero]
    simp_rw [hcompl_n]
    rw [hcdf_eq, hcompl']
    exact tendsto_const_nhds.sub h0
  have hcont_iff (r : ℝ) :
      ContinuousAt (cdf ((P'.map Y') : Measure ℝ)) r ↔ P' {ω | Y' ω = r} = 0 := by
    rw [Measure.continuousAt_cdf_iff, Measure.map_apply hY' (measurableSet_singleton r)]
    rfl
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hx0 : P' {ω | Y' ω = x} = 0 := (hcont_iff x).mp hx
    filter_upwards [(tendsto_order.1 (htail_lt hx0)).1 a ha] with n hn
    refine hn.trans_le ?_
    change (P n).real {ω | Y n ω < x} ≤ cdf ((P n).map (Y n)) x
    rw [Measure.cdf_map (P n) (Y n) (hY n).aemeasurable x]
    exact measureReal_mono (fun ω hω ↦ hω.le)
  · have hdense : Dense ({r : ℝ | ¬ ContinuousAt (cdf ((P'.map Y') : Measure ℝ)) r}ᶜ) :=
      ((cdf ((P'.map Y') : Measure ℝ)).mono.countable_not_continuousAt).dense_compl ℝ
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hx.eventually (gt_mem_nhds hb))
    obtain ⟨y, ⟨hxy, hyδ⟩, hy_cont⟩ :=
      hdense.inter_open_nonempty (Set.Ioo x (x + δ)) isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
    have hy_cont' : ContinuousAt (cdf ((P'.map Y') : Measure ℝ)) y := not_not.mp hy_cont
    have hy_ball : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
      linarith
    have hy_lt : cdf ((P'.map Y') : Measure ℝ) y < b := hball hy_ball
    have hy0 : P' {ω | Y' ω = y} = 0 := (hcont_iff y).mp hy_cont'
    filter_upwards [(tendsto_order.1 (htail_lt hy0)).2 b hy_lt] with n hn
    refine lt_of_le_of_lt ?_ hn
    change cdf ((P n).map (Y n)) x ≤ (P n).real {ω | Y n ω < y}
    rw [Measure.cdf_map (P n) (Y n) (hY n).aemeasurable x]
    exact measureReal_mono (fun ω (hω : Y n ω ≤ x) ↦ hω.trans_lt hxy)

private def clamp01BCF : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t ↦ max 0 (min 1 t), continuous_const.max (continuous_const.min continuous_id)⟩ 1
    fun t₁ t₂ ↦ by
      change dist (max 0 (min 1 t₁)) (max 0 (min 1 t₂)) ≤ 1
      have h1_nn : 0 ≤ max (0 : ℝ) (min 1 t₁) := le_max_left _ _
      have h1_le : max (0 : ℝ) (min 1 t₁) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h2_nn : 0 ≤ max (0 : ℝ) (min 1 t₂) := le_max_left _ _
      have h2_le : max (0 : ℝ) (min 1 t₂) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma clamp01BCF_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    clamp01BCF t = t := by
  change max (0 : ℝ) (min 1 t) = t
  rw [min_eq_right ht1, max_eq_right ht0]

private lemma isTightMeasureSet_prod_of_marginal_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure X} {Y : (n : ℕ) → Ω n → ℝ}
    {ξ' : Ω' → LocallyFiniteMeasure X} {Y' : Ω' → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hY : ∀ n, Measurable (Y n))
    (hξ_lim : Tendsto (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) :
        ProbabilityMeasure (LocallyFiniteMeasure X)))
      atTop (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ ξ')))
    (hY_lim : Tendsto (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (Y n) :
        ProbabilityMeasure ℝ))
      atTop (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ Y'))) :
    IsTightMeasureSet (Set.range fun n ↦
      ((ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ (ξ n ω, Y n ω)) :
        ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)) :
          Measure (LocallyFiniteMeasure X × ℝ))) := by
  let νs : ℕ → ProbabilityMeasure (LocallyFiniteMeasure X × ℝ) :=
    fun n ↦ ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ (ξ n ω, Y n ω))
  have hTight_fst : IsTightMeasureSet
      (Measure.fst '' Set.range fun n ↦ (νs n : Measure (LocallyFiniteMeasure X × ℝ))) := by
    have hfst_n (n : ℕ) : (νs n : Measure (LocallyFiniteMeasure X × ℝ)).fst =
        ((ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) :
          ProbabilityMeasure (LocallyFiniteMeasure X)) : Measure (LocallyFiniteMeasure X)) := by
      change ((P n).map (fun ω ↦ (ξ n ω, Y n ω))).map Prod.fst = (P n).map (ξ n)
      rw [Measure.map_map measurable_fst ((hξ n).prodMk (hY n))]
      rfl
    have himg : (Measure.fst '' Set.range fun n ↦ (νs n : Measure (LocallyFiniteMeasure X × ℝ))) =
        Set.range fun n ↦ ((ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) :
          ProbabilityMeasure (LocallyFiniteMeasure X)) : Measure (LocallyFiniteMeasure X)) := by
      ext μ
      simp only [mem_image, mem_range, exists_exists_eq_and]
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨n, (hfst_n n).symm⟩
      · rintro ⟨n, rfl⟩; exact ⟨n, hfst_n n⟩
    rw [himg]
    exact LocallyFiniteMeasure.isTightMeasureSet_range_of_tendsto hξ_lim
  have hTight_snd : IsTightMeasureSet
      (Measure.snd '' Set.range fun n ↦ (νs n : Measure (LocallyFiniteMeasure X × ℝ))) := by
    have hsnd_n (n : ℕ) : (νs n : Measure (LocallyFiniteMeasure X × ℝ)).snd =
        ((ProbabilityMeasure.map ⟨P n, inferInstance⟩ (Y n) :
          ProbabilityMeasure ℝ) : Measure ℝ) := by
      change ((P n).map (fun ω ↦ (ξ n ω, Y n ω))).map Prod.snd = (P n).map (Y n)
      rw [Measure.map_map measurable_snd ((hξ n).prodMk (hY n))]
      rfl
    have himg : (Measure.snd '' Set.range fun n ↦ (νs n : Measure (LocallyFiniteMeasure X × ℝ))) =
        Set.range fun n ↦ ((ProbabilityMeasure.map ⟨P n, inferInstance⟩ (Y n) :
          ProbabilityMeasure ℝ) : Measure ℝ) := by
      ext μ
      simp only [mem_image, mem_range, exists_exists_eq_and]
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨n, (hsnd_n n).symm⟩
      · rintro ⟨n, rfl⟩; exact ⟨n, hsnd_n n⟩
    rw [himg]
    exact TauCeti.isTightMeasureSet_range_of_tendsto hY_lim
  exact IsTightMeasureSet.prodMk hTight_fst hTight_snd

private lemma eq_of_tendsto_subseq_prod
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure X} {Y : (n : ℕ) → Ω n → ℝ}
    {ξ' : Ω' → LocallyFiniteMeasure X} {Y' : Ω' → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hY : ∀ n, Measurable (Y n))
    (hξ' : Measurable ξ') (hY' : Measurable Y')
    (hY_lim : Tendsto (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (Y n) :
        ProbabilityMeasure ℝ))
      atTop (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ Y')))
    (hjoint : ∀ f : C_c(X, ℝ), (∀ z, 0 ≤ f z) → ∀ x : ℝ, P' {ω | Y' ω = x} = 0 →
      Tendsto (fun n ↦ ∫ ω, Real.exp (- ∫ z, f z ∂(ξ n ω : Measure X)) *
          (if x ≤ Y n ω then 1 else 0) ∂(P n))
        atTop (𝓝 (∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) *
          (if x ≤ Y' ω then 1 else 0) ∂P')))
    {φ : ℕ → ℕ} {ν : ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)}
    (hφ : StrictMono φ)
    (hν : Tendsto
      ((fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ (ξ n ω, Y n ω)) :
        ProbabilityMeasure (LocallyFiniteMeasure X × ℝ))) ∘ φ) atTop (𝓝 ν)) :
    ν = ProbabilityMeasure.map ⟨P', inferInstance⟩ (fun ω ↦ (ξ' ω, Y' ω)) := by
  let νs : ℕ → ProbabilityMeasure (LocallyFiniteMeasure X × ℝ) :=
    fun n ↦ ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ (ξ n ω, Y n ω))
  let ν' : ProbabilityMeasure (LocallyFiniteMeasure X × ℝ) :=
    ProbabilityMeasure.map ⟨P', inferInstance⟩ (fun ω ↦ (ξ' ω, Y' ω))
  have hsnd_sub : Tendsto (fun k ↦ (νs (φ k)).map Prod.snd) atTop (𝓝 (ν.map Prod.snd)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν continuous_snd
  have hsnd_sub' :
      Tendsto (fun k ↦ (νs (φ k)).map Prod.snd) atTop
        (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ Y')) := by
    have hcomp := hY_lim.comp hφ.tendsto_atTop
    refine hcomp.congr fun k ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (P (φ k)).map (Y (φ k)) =
      ((P (φ k)).map (fun ω ↦ (ξ (φ k) ω, Y (φ k) ω))).map Prod.snd
    rw [Measure.map_map measurable_snd ((hξ (φ k)).prodMk (hY (φ k)))]
    rfl
  have hsnd_eq : ν.map Prod.snd = ProbabilityMeasure.map ⟨P', inferInstance⟩ Y' :=
    tendsto_nhds_unique hsnd_sub hsnd_sub'
  have hatom_cont (f : C_c(X, ℝ)) (hf : ∀ z, 0 ≤ f z) (x : ℝ) (hx : P' {ω | Y' ω = x} = 0) :
      ∫ p, Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici x) 1 p.2
          ∂(ν : Measure (LocallyFiniteMeasure X × ℝ)) =
        ∫ p, Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici x) 1 p.2
          ∂(ν' : Measure (LocallyFiniteMeasure X × ℝ)) := by
    let g : LocallyFiniteMeasure X × ℝ → ℝ := fun p ↦
      Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici x) 1 p.2
    have hg_meas : Measurable g :=
      ((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp measurable_fst).mul
        ((measurable_const.indicator measurableSet_Ici).comp measurable_snd)
    have hg_Icc (p : LocallyFiniteMeasure X × ℝ) : 0 ≤ g p ∧ g p ≤ 1 := by
      have hexp0 : 0 ≤ Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) := (Real.exp_pos _).le
      have hexp1 : Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))
      by_cases hp : x ≤ p.2
      · simp [g, hp, hexp0, hexp1]
      · simp [g, hp]
    have hν_null : (ν : Measure (LocallyFiniteMeasure X × ℝ)) (Prod.snd ⁻¹' {x}) = 0 := by
      have h1 : (ν : Measure (LocallyFiniteMeasure X × ℝ)) (Prod.snd ⁻¹' {x}) =
          ((ν.map Prod.snd : ProbabilityMeasure ℝ) : Measure ℝ) {x} := by
        rw [ProbabilityMeasure.toMeasure_map,
          Measure.map_apply measurable_snd (measurableSet_singleton x)]
      rw [h1, hsnd_eq]
      change (P'.map Y') {x} = 0
      rw [Measure.map_apply hY' (measurableSet_singleton x)]
      exact hx
    have hg_cont : ∀ᵐ p ∂(ν : Measure (LocallyFiniteMeasure X × ℝ)), ContinuousAt g p := by
      have hne : ∀ᵐ p ∂(ν : Measure (LocallyFiniteMeasure X × ℝ)), p.2 ≠ x := by
        rw [ae_iff, show {a : LocallyFiniteMeasure X × ℝ | ¬ a.2 ≠ x} = Prod.snd ⁻¹' {x} by
          ext; simp]
        exact hν_null
      filter_upwards [hne] with p hp
      have hfst : ContinuousAt (fun q : LocallyFiniteMeasure X × ℝ ↦
          Real.exp (- ∫ z, f z ∂(q.1 : Measure X))) p :=
        ((LocallyFiniteMeasure.continuous_exp_neg_integral f).comp continuous_fst).continuousAt
      have hsnd : ContinuousAt (fun q : LocallyFiniteMeasure X × ℝ ↦
          Set.indicator (Set.Ici x) (1 : ℝ → ℝ) q.2) p := by
        rcases lt_or_gt_of_ne hp with hlt | hgt
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds hlt] with q (hq : q.2 < x)
          exact (Set.indicator_of_notMem (not_le.mpr hq) (1 : ℝ → ℝ)).symm
        · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
          filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hgt] with q (hq : x < q.2)
          exact (Set.indicator_of_mem (Set.mem_Ici.mpr hq.le) (1 : ℝ → ℝ)).symm
      exact hfst.mul hsnd
    have hmap_lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
      hν hg_meas hg_cont
    have hclamp := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap_lim) clamp01BCF
    have hint_eq (μ : ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)) :
        ∫ t, clamp01BCF t ∂((μ.map g : ProbabilityMeasure ℝ) : Measure ℝ) =
          ∫ p, g p ∂(μ : Measure (LocallyFiniteMeasure X × ℝ)) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hg_meas.aemeasurable clamp01BCF.continuous.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      exact clamp01BCF_of_mem_Icc (hg_Icc p).1 (hg_Icc p).2
    have hlim_ν : Tendsto (fun k ↦ ∫ p, g p ∂(νs (φ k) : Measure _)) atTop
        (𝓝 (∫ p, g p ∂(ν : Measure _))) :=
      (hclamp.congr fun k ↦ hint_eq (νs (φ k))).trans (by rw [hint_eq ν])
    have hlim_ν' : Tendsto (fun k ↦ ∫ p, g p ∂(νs (φ k) : Measure _)) atTop
        (𝓝 (∫ p, g p ∂(ν' : Measure _))) := by
      have hj := (hjoint f hf x hx).comp hφ.tendsto_atTop
      have hrew_k (k : ℕ) :
          ∫ p, g p ∂(νs (φ k) : Measure (LocallyFiniteMeasure X × ℝ)) =
            ∫ ω, Real.exp (- ∫ z, f z ∂(ξ (φ k) ω : Measure X)) *
              (if x ≤ Y (φ k) ω then 1 else 0) ∂(P (φ k)) := by
        change ∫ p, g p ∂((P (φ k)).map (fun ω ↦ (ξ (φ k) ω, Y (φ k) ω))) = _
        rw [integral_map ((hξ (φ k)).prodMk (hY (φ k))).aemeasurable
          hg_meas.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        by_cases hω : x ≤ Y (φ k) ω <;> simp [g, hω]
      have hrew' :
          ∫ p, g p ∂(ν' : Measure (LocallyFiniteMeasure X × ℝ)) =
            ∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) *
              (if x ≤ Y' ω then 1 else 0) ∂P' := by
        change ∫ p, g p ∂(P'.map (fun ω ↦ (ξ' ω, Y' ω))) = _
        rw [integral_map (hξ'.prodMk hY').aemeasurable hg_meas.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        by_cases hω : x ≤ Y' ω <;> simp [g, hω]
      exact (hj.congr fun k ↦ (hrew_k k).symm).trans (by rw [hrew'])
    exact tendsto_nhds_unique hlim_ν hlim_ν'
  have hall (f : C_c(X, ℝ)) (hf : ∀ z, 0 ≤ f z) (x : ℝ) :
      ∫ p, Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici x) 1 p.2
          ∂(ν : Measure (LocallyFiniteMeasure X × ℝ)) =
        ∫ p, Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici x) 1 p.2
          ∂(ν' : Measure (LocallyFiniteMeasure X × ℝ)) := by
    have hdense : Dense ({r : ℝ | ¬ ContinuousAt (cdf ((P'.map Y') : Measure ℝ)) r}ᶜ) :=
      ((cdf ((P'.map Y') : Measure ℝ)).mono.countable_not_continuousAt).dense_compl ℝ
    have hseq :
        ∀ m : ℕ, ∃ r : ℝ, r ∈ Set.Ioo (x - 1 / (m + 1 : ℝ)) x ∧ P' {ω | Y' ω = r} = 0 := by
      intro m
      obtain ⟨r, hr_mem, hr_c⟩ := hdense.inter_open_nonempty (Set.Ioo (x - 1 / (m + 1 : ℝ)) x)
        isOpen_Ioo (nonempty_Ioo.mpr (by linarith [show (0 : ℝ) < 1 / (m + 1 : ℝ) by positivity]))
      have hr_cont : ContinuousAt (cdf ((P'.map Y') : Measure ℝ)) r := not_not.mp hr_c
      rw [Measure.continuousAt_cdf_iff,
        Measure.map_apply hY' (measurableSet_singleton r)] at hr_cont
      exact ⟨r, hr_mem, hr_cont⟩
    choose r hr_mem hr_null using hseq
    have hr_lim : Tendsto r atTop (𝓝 x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (show Tendsto (fun m : ℕ ↦ x - 1 / (m + 1 : ℝ)) atTop (𝓝 x) from by
          simpa using (tendsto_const_nhds (x := x)).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        tendsto_const_nhds
        (fun m ↦ (hr_mem m).1.le) (fun m ↦ (hr_mem m).2.le)
    have hdct (μ : ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)) :
        Tendsto (fun m ↦ ∫ p : LocallyFiniteMeasure X × ℝ,
            Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici (r m)) 1 p.2
              ∂(μ : Measure (LocallyFiniteMeasure X × ℝ)))
          atTop
          (𝓝 (∫ p : LocallyFiniteMeasure X × ℝ,
            Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici x) 1 p.2
              ∂(μ : Measure (LocallyFiniteMeasure X × ℝ)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp
            measurable_fst).mul
          ((measurable_const.indicator measurableSet_Ici).comp
            measurable_snd)).aestronglyMeasurable)
        (integrable_const 1)
        (fun m ↦ ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |Real.exp (- ∫ z, f z ∂(p.1 : Measure X))| ≤ 1 := by
            rw [abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))
          have h2 : |Set.indicator (Set.Ici (r m)) (1 : ℝ → ℝ) p.2| ≤ 1 := by
            by_cases hp : r m ≤ p.2 <;> simp [hp]
          exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
        (ae_of_all _ fun p ↦ by
          rcases lt_or_ge p.2 x with hlt | hge
          · have hev : ∀ᶠ m in atTop, p.2 < r m :=
              hr_lim.eventually (Ioi_mem_nhds hlt)
            refine tendsto_const_nhds.congr' (hev.mono fun m hm ↦ ?_)
            simp [not_le.mpr hlt, not_le.mpr hm]
          · refine tendsto_const_nhds.congr' (.of_forall fun m ↦ ?_)
            have hrm : r m ≤ p.2 := (hr_mem m).2.le.trans hge
            simp [hge, hrm])
    have heq_m : (fun m ↦ ∫ p : LocallyFiniteMeasure X × ℝ,
        Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici (r m)) 1 p.2
          ∂(ν : Measure (LocallyFiniteMeasure X × ℝ))) =
        fun m ↦ ∫ p : LocallyFiniteMeasure X × ℝ,
          Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * Set.indicator (Set.Ici (r m)) 1 p.2
            ∂(ν' : Measure (LocallyFiniteMeasure X × ℝ)) :=
      funext fun m ↦ hatom_cont f hf (r m) (hr_null m)
    exact tendsto_nhds_unique (hdct ν) (heq_m ▸ hdct ν')
  have hν_eq : ν = ProbabilityMeasure.map ⟨(ν : Measure _), ν.prop⟩ id :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id.symm
  have hν'_eq : ν' = ProbabilityMeasure.map ⟨(ν' : Measure _), ν'.prop⟩ id :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id.symm
  refine hν_eq.trans ?_
  refine (ProbabilityMeasure.toMeasure_injective ?_).trans hν'_eq.symm
  have hprob_eq :
      (ProbabilityMeasure.map ⟨(ν : Measure _), ν.prop⟩ id :
          ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)) =
        ProbabilityMeasure.map ⟨(ν' : Measure _), ν'.prop⟩ id :=
    (probabilityMeasure_map_prod_eq_iff_forall_laplace_Ici
      measurable_fst measurable_snd measurable_fst measurable_snd).mpr hall
  exact congrArg ProbabilityMeasure.toMeasure hprob_eq

private lemma tendsto_probabilityMeasure_map_prod_seq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure X} {Y : (n : ℕ) → Ω n → ℝ}
    {ξ' : Ω' → LocallyFiniteMeasure X} {Y' : Ω' → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hY : ∀ n, Measurable (Y n))
    (hξ' : Measurable ξ') (hY' : Measurable Y')
    (hmarg : ∀ f : C_c(X, ℝ), (∀ z, 0 ≤ f z) →
      Tendsto (fun n ↦ ∫ ω, Real.exp (- ∫ z, f z ∂(ξ n ω : Measure X)) ∂(P n))
        atTop (𝓝 (∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) ∂P')))
    (hjoint : ∀ f : C_c(X, ℝ), (∀ z, 0 ≤ f z) → ∀ x : ℝ, P' {ω | Y' ω = x} = 0 →
      Tendsto (fun n ↦ ∫ ω, Real.exp (- ∫ z, f z ∂(ξ n ω : Measure X)) *
          (if x ≤ Y n ω then 1 else 0) ∂(P n))
        atTop (𝓝 (∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) *
          (if x ≤ Y' ω then 1 else 0) ∂P'))) :
    Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ (ξ n ω, Y n ω)) :
        ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)))
      atTop (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ (fun ω ↦ (ξ' ω, Y' ω)))) := by
  have hξ_lim :
      Tendsto (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) :
          ProbabilityMeasure (LocallyFiniteMeasure X)))
        atTop (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ ξ')) :=
    (tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported hξ hξ').mpr hmarg
  have hY_lim :
      Tendsto (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (Y n) :
          ProbabilityMeasure ℝ))
        atTop (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ Y')) :=
    tendsto_snd_probabilityMeasure_of_laplace_Ici_seq hY hY' hjoint
  exact ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto
    (isTightMeasureSet_prod_of_marginal_tendsto hξ hY hξ_lim hY_lim)
    fun φ ν hφ hν ↦ eq_of_tendsto_subseq_prod hξ hY hξ' hY' hY_lim hjoint hφ hν

/-- **Joint weak convergence on `LocallyFiniteMeasure X × ℝ` via Laplace-tail functionals**:
on an LCSC Hausdorff Borel space `X`, along any countably generated filter `l` on `ι`, the joint
laws of `(ξ i, Y i)` converge weakly in `ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)` to
that of `(ξ', Y')` provided:
1. the marginal Laplace functionals `∫ ω, Real.exp (- ∫ z, f z ∂ξ_i ω) ∂P_i` converge along `l`
   to `∫ ω, Real.exp (- ∫ z, f z ∂ξ' ω) ∂P'` for all nonnegative `f : C_c(X, ℝ)`; and
2. the Laplace-tail functionals `∫ ω, Real.exp (- ∫ z, f z ∂ξ_i ω) * (if x ≤ Y_i ω then 1 else 0)`
   converge along `l` for all nonnegative `f : C_c(X, ℝ)` and all continuity points `x : ℝ` of `Y'`
   (i.e. `P' {ω | Y' ω = x} = 0`). -/
theorem tendsto_probabilityMeasure_map_prod_of_forall_laplace_Ici
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (i : ι) → Ω i → LocallyFiniteMeasure X} {Y : (i : ι) → Ω i → ℝ}
    {ξ' : Ω' → LocallyFiniteMeasure X} {Y' : Ω' → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hY : ∀ i, Measurable (Y i))
    (hξ' : Measurable ξ') (hY' : Measurable Y')
    (hmarg : ∀ f : C_c(X, ℝ), (∀ z, 0 ≤ f z) →
      Tendsto (fun i ↦ ∫ ω, Real.exp (- ∫ z, f z ∂(ξ i ω : Measure X)) ∂(P i))
        l (𝓝 (∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) ∂P')))
    (hjoint : ∀ f : C_c(X, ℝ), (∀ z, 0 ≤ f z) → ∀ x : ℝ, P' {ω | Y' ω = x} = 0 →
      Tendsto (fun i ↦ ∫ ω, Real.exp (- ∫ z, f z ∂(ξ i ω : Measure X)) *
          (if x ≤ Y i ω then 1 else 0) ∂(P i))
        l (𝓝 (∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) *
          (if x ≤ Y' ω then 1 else 0) ∂P'))) :
    Tendsto
      (fun i ↦ (ProbabilityMeasure.map ⟨P i, inferInstance⟩ (fun ω ↦ (ξ i ω, Y i ω)) :
        ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)))
      l (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ (fun ω ↦ (ξ' ω, Y' ω)))) := by
  refine Filter.tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
  exact tendsto_probabilityMeasure_map_prod_seq
    (fun n ↦ hξ (u n)) (fun n ↦ hY (u n)) hξ' hY'
    (fun f hf ↦ (hmarg f hf).comp hu)
    (fun f hf x hx ↦ (hjoint f hf x hx).comp hu)

/-- **Nonnegative-threshold joint weak convergence on `LocallyFiniteMeasure X × ℝ`**: when
`Y i ≥ 0` a.s., `Y' ≥ 0` a.s., and `P' {ω | Y' ω = 0} = 0`, convergence of Laplace-tail
functionals at all nonnegative `f : C_c(X, ℝ)` and all continuity points `x ≥ 0` of `Y'` implies
joint weak convergence in `ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)` along any countably
generated filter `l`. -/
theorem tendsto_probabilityMeasure_map_prod_of_nonneg_of_forall_laplace_Ici
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (i : ι) → Ω i → LocallyFiniteMeasure X} {Y : (i : ι) → Ω i → ℝ}
    {ξ' : Ω' → LocallyFiniteMeasure X} {Y' : Ω' → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hY : ∀ i, Measurable (Y i))
    (hξ' : Measurable ξ') (hY' : Measurable Y')
    (hY_nn : ∀ i, ∀ᵐ ω ∂(P i), 0 ≤ Y i ω) (hY'_nn : ∀ᵐ ω ∂P', 0 ≤ Y' ω)
    (hY'0 : P' {ω | Y' ω = 0} = 0)
    (hjoint : ∀ f : C_c(X, ℝ), (∀ z, 0 ≤ f z) → ∀ x : ℝ, 0 ≤ x → P' {ω | Y' ω = x} = 0 →
      Tendsto (fun i ↦ ∫ ω, Real.exp (- ∫ z, f z ∂(ξ i ω : Measure X)) *
          (if x ≤ Y i ω then 1 else 0) ∂(P i))
        l (𝓝 (∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) *
          (if x ≤ Y' ω then 1 else 0) ∂P'))) :
    Tendsto
      (fun i ↦ (ProbabilityMeasure.map ⟨P i, inferInstance⟩ (fun ω ↦ (ξ i ω, Y i ω)) :
        ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)))
      l (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ (fun ω ↦ (ξ' ω, Y' ω)))) := by
  have hmarg : ∀ f : C_c(X, ℝ), (∀ z, 0 ≤ f z) →
      Tendsto (fun i ↦ ∫ ω, Real.exp (- ∫ z, f z ∂(ξ i ω : Measure X)) ∂(P i))
        l (𝓝 (∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) ∂P')) := by
    intro f hf
    have h0 := hjoint f hf 0 le_rfl hY'0
    have hrew_i (i : ι) :
        ∫ ω, Real.exp (- ∫ z, f z ∂(ξ i ω : Measure X)) *
            (if (0 : ℝ) ≤ Y i ω then 1 else 0) ∂(P i) =
          ∫ ω, Real.exp (- ∫ z, f z ∂(ξ i ω : Measure X)) ∂(P i) :=
      integral_congr_ae ((hY_nn i).mono fun ω hω ↦ by simp [hω])
    have hrew' :
        ∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) *
            (if (0 : ℝ) ≤ Y' ω then 1 else 0) ∂P' =
          ∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) ∂P' :=
      integral_congr_ae (hY'_nn.mono fun ω hω ↦ by simp [hω])
    simpa only [hrew_i, hrew'] using h0
  refine tendsto_probabilityMeasure_map_prod_of_forall_laplace_Ici hξ hY hξ' hY' hmarg ?_
  intro f hf x hx
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · exact hjoint f hf x hx_nn hx
  · have hrew_i (i : ι) :
        ∫ ω, Real.exp (- ∫ z, f z ∂(ξ i ω : Measure X)) *
            (if x ≤ Y i ω then 1 else 0) ∂(P i) =
          ∫ ω, Real.exp (- ∫ z, f z ∂(ξ i ω : Measure X)) ∂(P i) :=
      integral_congr_ae ((hY_nn i).mono fun ω hω ↦ by
        have hxω : x ≤ Y i ω := hx_neg.le.trans hω
        simp [hxω])
    have hrew' :
        ∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) *
            (if x ≤ Y' ω then 1 else 0) ∂P' =
          ∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) ∂P' :=
      integral_congr_ae (hY'_nn.mono fun ω hω ↦ by
        have hxω : x ≤ Y' ω := hx_neg.le.trans hω
        simp [hxω])
    simpa only [hrew_i, hrew'] using hmarg f hf

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
private lemma measureReal_Ici_expMeasure {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (expMeasure r).real (Set.Ici x) = Real.exp (-(r * x)) := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hdiff : Set.Ici x = {x} ∪ Set.Ioi x := by ext y; simp [le_iff_eq_or_lt]
  rw [hdiff, measureReal_union (Set.disjoint_singleton_left.mpr (Set.notMem_Ioi.mpr le_rfl))
    measurableSet_Ioi (measure_ne_top _ _) (measure_ne_top _ _),
    show (expMeasure r).real {x} = 0 by simp [Measure.real], zero_add,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr x, ite_eq_left hx]

/-- **Independent exponential joint weak convergence on `LocallyFiniteMeasure X × ℝ`**: if `θ > 0`,
`Y i ≥ 0` a.s. for each `i`, and for every nonnegative `f : C_c(X, ℝ)` and `x ≥ 0` the joint
Laplace-tail expectations converge along a countably generated filter `l` to
`Real.exp (-θ * x) * ∫ ω, Real.exp (- ∫ z, f z ∂ξ' ω) ∂P'`, then the joint laws of `(ξ i, Y i)`
converge weakly in `ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)` to the independent product
law `(ProbabilityMeasure.map ⟨P', inferInstance⟩ ξ').prod ⟨expMeasure θ, ...⟩`. -/
theorem tendsto_probabilityMeasure_map_prod_exp_of_forall_laplace_Ici
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (i : ι) → Ω i → LocallyFiniteMeasure X} {Y : (i : ι) → Ω i → ℝ}
    {ξ' : Ω' → LocallyFiniteMeasure X} {θ : ℝ} (hθ : 0 < θ)
    (hξ : ∀ i, Measurable (ξ i)) (hY : ∀ i, Measurable (Y i)) (hξ' : Measurable ξ')
    (hY_nn : ∀ i, ∀ᵐ ω ∂(P i), 0 ≤ Y i ω)
    (hjoint : ∀ f : C_c(X, ℝ), (∀ z, 0 ≤ f z) → ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun i ↦ ∫ ω, Real.exp (- ∫ z, f z ∂(ξ i ω : Measure X)) *
          (if x ≤ Y i ω then 1 else 0) ∂(P i))
        l (𝓝 (Real.exp (-θ * x) * ∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) ∂P'))) :
    Tendsto
      (fun i ↦ (ProbabilityMeasure.map ⟨P i, inferInstance⟩ (fun ω ↦ (ξ i ω, Y i ω)) :
        ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)))
      l (𝓝 ((ProbabilityMeasure.map ⟨P', inferInstance⟩ ξ').prod
        ⟨expMeasure θ, isProbabilityMeasure_expMeasure hθ⟩)) := by
  have hexp_prob : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  let Q' : Measure (LocallyFiniteMeasure X × ℝ) := (P'.map ξ').prod (expMeasure θ)
  have hQ'_prob : IsProbabilityMeasure Q' := inferInstance
  have hprod_eq :
      (ProbabilityMeasure.map ⟨Q', hQ'_prob⟩ (fun p ↦ (p.1, p.2)) :
          ProbabilityMeasure (LocallyFiniteMeasure X × ℝ)) =
        (ProbabilityMeasure.map ⟨P', inferInstance⟩ ξ').prod ⟨expMeasure θ, hexp_prob⟩ := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    change Q'.map id = (P'.map ξ').prod (expMeasure θ)
    rw [Measure.map_id]
  rw [← hprod_eq]
  refine tendsto_probabilityMeasure_map_prod_of_nonneg_of_forall_laplace_Ici
    hξ hY measurable_fst measurable_snd hY_nn ?_ ?_ ?_
  · have hae : (expMeasure θ) (Set.Iio 0) = 0 := by
      have hsub : Set.Iio (0 : ℝ) = {y : ℝ | ¬ 0 ≤ y} := by ext; simp
      rw [hsub, ← ae_iff]
      exact (TauCeti.Probability.ae_pos_expMeasure θ).mono fun _ hy ↦ hy.le
    rw [ae_iff, show {p : LocallyFiniteMeasure X × ℝ | ¬ 0 ≤ p.2} = Set.univ ×ˢ Set.Iio 0 by
      ext ⟨_, _⟩; simp, Measure.prod_prod, hae, mul_zero]
  · have hnull : (expMeasure θ) {0} = 0 := measure_singleton 0
    have hpre : (Prod.snd : LocallyFiniteMeasure X × ℝ → ℝ) ⁻¹' {0} = Set.univ ×ˢ {0} := by
      ext ⟨_, _⟩; simp
    change Q' (Prod.snd ⁻¹' {0}) = 0
    rw [hpre, Measure.prod_prod, hnull, mul_zero]
  · intro f hf x hx _
    have hint_prod :
        ∫ p : LocallyFiniteMeasure X × ℝ,
            Real.exp (- ∫ z, f z ∂(p.1 : Measure X)) * (if x ≤ p.2 then 1 else 0) ∂Q' =
          Real.exp (-θ * x) * ∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) ∂P' := by
      have hm1 : Measurable (fun η : LocallyFiniteMeasure X ↦
          Real.exp (- ∫ z, f z ∂(η : Measure X))) :=
        (LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable
      have hm2 : Measurable (fun y : ℝ ↦ if x ≤ y then (1 : ℝ) else 0) := by
        rw [show (fun y : ℝ ↦ if x ≤ y then (1 : ℝ) else 0) =
            (Set.Ici x).indicator (fun _ ↦ (1 : ℝ)) by
          ext y; by_cases hy : x ≤ y <;> simp [hy]]
        exact measurable_const.indicator measurableSet_Ici
      rw [integral_prod_mul (μ := P'.map ξ') (ν := expMeasure θ)
          (fun η ↦ Real.exp (- ∫ z, f z ∂(η : Measure X)))
          (fun y ↦ if x ≤ y then (1 : ℝ) else 0),
        integral_map hξ'.aemeasurable hm1.aestronglyMeasurable,
        show ∫ y : ℝ, (if x ≤ y then (1 : ℝ) else 0) ∂expMeasure θ =
          (expMeasure θ).real {y | x ≤ y} from
            integral_ite_Ici_eq_measureReal (Y := id) measurable_id x]
      change (∫ ω, Real.exp (- ∫ z, f z ∂(ξ' ω : Measure X)) ∂P') *
          (expMeasure θ).real (Set.Ici x) = _
      rw [measureReal_Ici_expMeasure hθ hx, mul_comm, show -(θ * x) = -θ * x by ring]
    rw [hint_prod]
    exact hjoint f hf x hx

end JointAndFilter

/-! ### Non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

/-- **Positive joint convergence witness on `ℝ`**: the deterministic Dirac sequence
`ξ n = δ_{1/(n+1)}` paired with `Y n ~ expMeasure (1 + 1/(n+1))` forms a sequence of joint laws
all distinct from `(δ_0, expMeasure 1)` that converges weakly in
`ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)` to the product `(δ_0) × expMeasure 1`. -/
theorem tendsto_probabilityMeasure_map_prod_dirac_inv_expMeasure :
    let target : ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ) :=
      (ProbabilityMeasure.map (Measure.dirac ()).toProbabilityMeasure
        (fun _ ↦ LocallyFiniteMeasure.dirac (0 : ℝ))).prod
        (@Measure.toProbabilityMeasure ℝ _ (expMeasure 1) (isProbabilityMeasure_expMeasure one_pos))
    let laws : ℕ → ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ) :=
      fun n ↦ ProbabilityMeasure.map
        (@Measure.toProbabilityMeasure ℝ _ (expMeasure (1 + 1 / (n + 1 : ℝ)))
          (isProbabilityMeasure_expMeasure (by positivity)))
        (fun y ↦ (LocallyFiniteMeasure.dirac (1 / (n + 1 : ℝ)), y))
    (∀ n, laws n ≠ target) ∧ Tendsto laws atTop (𝓝 target) := by
  intro target laws
  refine ⟨fun n heq ↦ ?_, ?_⟩
  · have hval := congrArg
        (fun ν : ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ) ↦
          (ν : Measure (LocallyFiniteMeasure ℝ × ℝ))
            ({LocallyFiniteMeasure.dirac (0 : ℝ)} ×ˢ Set.univ)) heq
    have hmeas_sing : MeasurableSet ({LocallyFiniteMeasure.dirac (0 : ℝ)} :
        Set (LocallyFiniteMeasure ℝ)) := measurableSet_singleton _
    have hpre : (fun y : ℝ ↦ (LocallyFiniteMeasure.dirac (1 / (n + 1 : ℝ)), y)) ⁻¹'
        ({LocallyFiniteMeasure.dirac (0 : ℝ)} ×ˢ Set.univ) = ∅ := by
      ext y
      simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true,
        mem_empty_iff_false, iff_false]
      intro hdir
      have h0 := congrArg (fun μ : LocallyFiniteMeasure ℝ ↦ (μ : Measure ℝ) {0}) hdir
      rw [LocallyFiniteMeasure.toMeasure_dirac, LocallyFiniteMeasure.toMeasure_dirac,
        Measure.dirac_apply' _ (measurableSet_singleton 0),
        Measure.dirac_apply' _ (measurableSet_singleton 0)] at h0
      have hne : (1 / (n + 1 : ℝ)) ∉ ({0} : Set ℝ) := by
        rw [mem_singleton_iff]
        exact ne_of_gt (by positivity)
      rw [Set.indicator_of_notMem hne, Set.indicator_of_mem (Set.mem_singleton 0),
        Pi.one_apply] at h0
      exact zero_ne_one h0
    have hlhs : ((laws n : ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)) :
        Measure (LocallyFiniteMeasure ℝ × ℝ))
        ({LocallyFiniteMeasure.dirac (0 : ℝ)} ×ˢ Set.univ) = 0 := by
      dsimp only [laws]
      rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
        Measure.map_apply
          (by fun_prop : Measurable fun y : ℝ ↦ (LocallyFiniteMeasure.dirac (1 / (n + 1 : ℝ)), y))
          (hmeas_sing.prod MeasurableSet.univ),
        hpre, measure_empty]
    have hrhs : ((target : ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)) :
        Measure (LocallyFiniteMeasure ℝ × ℝ))
        ({LocallyFiniteMeasure.dirac (0 : ℝ)} ×ˢ Set.univ) = 1 := by
      have hexp1_prob : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
        isProbabilityMeasure_expMeasure one_pos
      dsimp only [target]
      rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map,
        Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, Measure.prod_prod]
      have hdir : ((Measure.dirac ()).map (fun _ ↦ LocallyFiniteMeasure.dirac (0 : ℝ)))
          {LocallyFiniteMeasure.dirac (0 : ℝ)} = 1 := by
        rw [Measure.map_apply measurable_const hmeas_sing]
        simp
      have hexp1 : (expMeasure (1 : ℝ)) Set.univ = 1 := hexp1_prob.measure_univ
      rw [hdir, hexp1, mul_one]
    rw [hlhs, hrhs] at hval
    exact zero_ne_one hval
  · have hprob (n : ℕ) : IsProbabilityMeasure (expMeasure (1 + 1 / (n + 1 : ℝ))) :=
      isProbabilityMeasure_expMeasure (by positivity)
    refine tendsto_probabilityMeasure_map_prod_exp_of_forall_laplace_Ici
      (P := fun n : ℕ ↦ expMeasure (1 + 1 / (n + 1 : ℝ)))
      (ξ := fun (n : ℕ) (_ : ℝ) ↦ LocallyFiniteMeasure.dirac (1 / (n + 1 : ℝ)))
      (Y := fun (_ : ℕ) (y : ℝ) ↦ y) (P' := Measure.dirac ())
      (ξ' := fun _ ↦ LocallyFiniteMeasure.dirac (0 : ℝ)) one_pos
      (fun _ ↦ measurable_const) (fun _ ↦ measurable_id) measurable_const
      (fun n ↦ (TauCeti.Probability.ae_pos_expMeasure _).mono fun _ hy ↦ hy.le) ?_
    intro f _ x hx
    have hr_pos (n : ℕ) : (0 : ℝ) < 1 + 1 / (n + 1 : ℝ) := by positivity
    have hint_n (n : ℕ) :
        ∫ y, Real.exp (- ∫ z, f z ∂(LocallyFiniteMeasure.dirac (1 / (n + 1 : ℝ)) : Measure ℝ)) *
            (if x ≤ y then 1 else 0) ∂(expMeasure (1 + 1 / (n + 1 : ℝ))) =
          Real.exp (-f (1 / (n + 1 : ℝ))) * Real.exp (-((1 + 1 / (n + 1 : ℝ)) * x)) := by
      rw [LocallyFiniteMeasure.toMeasure_dirac,
        integral_dirac' (f : ℝ → ℝ) _ f.continuous.stronglyMeasurable, integral_const_mul,
        show ∫ y : ℝ, (if x ≤ y then (1 : ℝ) else 0) ∂(expMeasure (1 + 1 / (n + 1 : ℝ))) =
          (expMeasure (1 + 1 / (n + 1 : ℝ))).real {y | x ≤ y} from
            integral_ite_Ici_eq_measureReal (Y := id) measurable_id x]
      change Real.exp (-f (1 / (n + 1 : ℝ))) *
          (expMeasure (1 + 1 / (n + 1 : ℝ))).real (Set.Ici x) = _
      rw [measureReal_Ici_expMeasure (hr_pos n) hx]
    have hint_lim :
        Real.exp (-(1 : ℝ) * x) *
            ∫ _ : Unit, Real.exp (- ∫ z, f z ∂(LocallyFiniteMeasure.dirac (0 : ℝ) : Measure ℝ))
              ∂(Measure.dirac ()) =
          Real.exp (-f 0) * Real.exp (-((1 : ℝ) * x)) := by
      rw [LocallyFiniteMeasure.toMeasure_dirac,
        integral_dirac' (f : ℝ → ℝ) 0 f.continuous.stronglyMeasurable, integral_const]
      simp [mul_comm]
    simp_rw [hint_n, hint_lim]
    have hinv : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hf_lim :
        Tendsto (fun n : ℕ ↦ Real.exp (-f (1 / (n + 1 : ℝ)))) atTop (𝓝 (Real.exp (-f 0))) :=
      (Real.continuous_exp.tendsto _).comp ((f.continuous.tendsto 0).comp hinv).neg
    have hexp_lim :
        Tendsto (fun n : ℕ ↦ Real.exp (-((1 + 1 / (n + 1 : ℝ)) * x))) atTop
          (𝓝 (Real.exp (-((1 : ℝ) * x)))) := by
      refine (Real.continuous_exp.tendsto _).comp ?_
      exact (((tendsto_const_nhds.add hinv).mul_const x).neg).trans_eq (by simp)
    exact hf_lim.mul hexp_lim

/-- **Negative joint-convergence witness on `ℝ`**: pairing the fixed measure `δ_0` with `Y_n = 0`
versus `Y' = 1` preserves the marginal random-measure law (`δ_{δ_0}`) yet fails joint weak
convergence in `ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)`. -/
theorem not_tendsto_probabilityMeasure_map_prod_dirac_zero_one :
    let law0 : ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ) :=
      ProbabilityMeasure.map (Measure.dirac ()).toProbabilityMeasure
        (fun _ ↦ (LocallyFiniteMeasure.dirac (0 : ℝ), (0 : ℝ)))
    let law1 : ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ) :=
      ProbabilityMeasure.map (Measure.dirac ()).toProbabilityMeasure
        (fun _ ↦ (LocallyFiniteMeasure.dirac (0 : ℝ), (1 : ℝ)))
    law0.map Prod.fst = law1.map Prod.fst ∧
      ¬ Tendsto (fun _ : ℕ ↦ law0) atTop (𝓝 law1) := by
  intro law0 law1
  refine ⟨ProbabilityMeasure.toMeasure_injective ?_, fun hlim ↦ ?_⟩
  · dsimp only [law0, law1]
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst measurable_const,
      Measure.map_map measurable_fst measurable_const]
    rfl
  · have heq : law0 = law1 := tendsto_nhds_unique tendsto_const_nhds hlim
    have hval := congrArg
      (fun ν : ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ) ↦
        (ν : Measure (LocallyFiniteMeasure ℝ × ℝ)) (Set.univ ×ˢ Set.Ici (1 / 2 : ℝ))) heq
    have hmeas : MeasurableSet (Set.univ ×ˢ Set.Ici (1 / 2 : ℝ) :
        Set (LocallyFiniteMeasure ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ici
    have hlhs : ((law0 : ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)) :
        Measure (LocallyFiniteMeasure ℝ × ℝ)) (Set.univ ×ˢ Set.Ici (1 / 2 : ℝ)) = 0 := by
      dsimp only [law0]
      rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
        Measure.map_apply measurable_const hmeas]
      have hpre : (fun _ : Unit ↦ (LocallyFiniteMeasure.dirac (0 : ℝ), (0 : ℝ))) ⁻¹'
          (Set.univ ×ˢ Set.Ici (1 / 2 : ℝ)) = ∅ := by
        ext ⟨⟩; norm_num
      rw [hpre, measure_empty]
    have hrhs : ((law1 : ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)) :
        Measure (LocallyFiniteMeasure ℝ × ℝ)) (Set.univ ×ˢ Set.Ici (1 / 2 : ℝ)) = 1 := by
      dsimp only [law1]
      rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
        Measure.map_apply measurable_const hmeas]
      have hpre : (fun _ : Unit ↦ (LocallyFiniteMeasure.dirac (0 : ℝ), (1 : ℝ))) ⁻¹'
          (Set.univ ×ˢ Set.Ici (1 / 2 : ℝ)) = Set.univ := by
        ext ⟨⟩; norm_num
      rw [hpre, measure_univ]
    rw [hlhs, hrhs] at hval
    exact zero_ne_one hval

end Witnesses

end ProbabilityTheory
