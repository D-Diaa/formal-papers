module

public import PaperLib.Probability.MarkovProcess.ErgodicAveraging

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Arbitrary-Interval Ergodic Averaging and Product Markov Processes

This module develops continuous-time $L^2$ ergodic averaging on arbitrary bounded intervals
`[a, b]`, total-variation non-expansiveness and finite-product subadditivity, finite-product
Markov kernels and semigroups, product invariant measures, and delay-shifted finite-product
Markov two-time processes.

## Main declarations

* `ProbabilityTheory.IsMarkovTwoTimeProcess.shift`,
  `ProbabilityTheory.integral_sq_timeAvg_Icc_le_of_tvDist_exp_decay`,
  `ProbabilityTheory.tendsto_integral_sq_timeAvg_Icc_zero_of_tvDist_exp_decay`: time-shift
  stability and arbitrary-interval continuous-time $L^2$ ergodic averaging.
* `ProbabilityTheory.tvDist_map_le`, `ProbabilityTheory.tvDist_map_measurableEquiv`,
  `ProbabilityTheory.tvDist_prod_le_add`, `ProbabilityTheory.tvDist_pi_le_sum`: total-variation
  pushforward and finite-product subadditivity bounds.
* `ProbabilityTheory.piFamilyKernel`, `ProbabilityTheory.isMarkovSemigroup_piFamilyKernel`,
  `ProbabilityTheory.invariant_piFamilyKernel`, `ProbabilityTheory.tvDist_piFamilyKernel_le_sum`,
  `ProbabilityTheory.isMarkovTwoTimeProcess_pi_shift`: independent finite-product Markov kernels,
  semigroups, invariant products, and delay-shifted product Markov processes.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Arbitrary-Interval Continuous-Time $L^2$ Ergodic Averaging -/

section IntervalAveraging

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- Time-shifting a Markov two-time process by a nonnegative constant `t₀ ≥ 0` preserves
`ProbabilityTheory.IsMarkovTwoTimeProcess` for the same Markov semigroup `P`. -/
theorem IsMarkovTwoTimeProcess.shift
    {μ : Measure Ω} {P : ℝ → Kernel S S} {Z : ℝ → Ω → S}
    (hZ : IsMarkovTwoTimeProcess μ P Z) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsMarkovTwoTimeProcess μ P (fun t ω ↦ Z (t + t₀) ω) := by
  refine ⟨hZ.isProbabilityMeasure, ?_, fun u v hu huv F G hF hFbdd hG hGbdd ↦ ?_⟩
  · exact hZ.measurable_uncurry.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  · have heq : (v + t₀) - (u + t₀) = v - u := by ring
    simpa only [heq] using
      hZ.two_time_integral (add_nonneg hu ht₀) (add_le_add huv le_rfl) hF hFbdd hG hGbdd

/-- **Arbitrary-interval continuous-time $L^2$ ergodic averaging bound**: extending
`ProbabilityTheory.integral_sq_timeAvg_le_of_tvDist_exp_decay` to `[a, b]` for `0 ≤ a ≤ b` and
`c > 0`. -/
theorem integral_sq_timeAvg_Icc_le_of_tvDist_exp_decay
    {μ : Measure Ω} {P : ℝ → Kernel S S} {π : Measure S} {Z : ℝ → Ω → S}
    (hP : IsMarkovSemigroup P) [IsProbabilityMeasure π]
    {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ)
    (hdecay : ∀ t ≥ 0, ∀ x : S, tvDist (P t x) π ≤ Γ * Real.exp (-γ * t))
    (hZ : IsMarkovTwoTimeProcess μ P Z)
    {F : S → ℝ} (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M) (hFbdd : ∀ x, |F x| ≤ M)
    (hFmean : ∫ x, F x ∂π = 0)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) :
    ∫ ω, (∫ s in Icc a b, F (Z (c * s) ω)) ^ 2 ∂μ ≤
      2 * Γ * M ^ 2 * (b - a) / (γ * c) := by
  let Zshift : ℝ → Ω → S := fun t ω ↦ Z (t + c * a) ω
  have hZshift : IsMarkovTwoTimeProcess μ P Zshift :=
    hZ.shift (mul_nonneg hc.le ha)
  have hrew (ω : Ω) :
      ∫ s in Icc a b, F (Z (c * s) ω) = ∫ u in Icc (0 : ℝ) (b - a), F (Zshift (c * u) ω) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hab)]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun u ↦ F (Z (c * u) ω)) a (a := 0) (b := b - a)
    rw [zero_add, sub_add_cancel] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [Zshift, mul_add]
  simp_rw [hrew]
  exact integral_sq_timeAvg_le_of_tvDist_exp_decay hP hΓ hγ hdecay hZshift hF hM hFbdd hFmean
    (sub_nonneg.mpr hab) hc

/-- **$L^2$ convergence to zero on `[a, b]`**: as `c → ∞`, the mean-square time average of a
mean-zero bounded observable over `[a, b]` tends to `0`. -/
theorem tendsto_integral_sq_timeAvg_Icc_zero_of_tvDist_exp_decay
    {μ : Measure Ω} {P : ℝ → Kernel S S} {π : Measure S} {Z : ℝ → Ω → S}
    (hP : IsMarkovSemigroup P) [IsProbabilityMeasure π]
    {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ)
    (hdecay : ∀ t ≥ 0, ∀ x : S, tvDist (P t x) π ≤ Γ * Real.exp (-γ * t))
    (hZ : IsMarkovTwoTimeProcess μ P Z)
    {F : S → ℝ} (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M) (hFbdd : ∀ x, |F x| ≤ M)
    (hFmean : ∫ x, F x ∂π = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun c : ℝ ↦ ∫ ω, (∫ s in Icc a b, F (Z (c * s) ω)) ^ 2 ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun c hc ↦
      integral_sq_timeAvg_Icc_le_of_tvDist_exp_decay
        hP hΓ hγ hdecay hZ hF hM hFbdd hFmean ha hab hc)
    ?_
  have hlim : Tendsto (fun c : ℝ ↦ (2 * Γ * M ^ 2 * (b - a) / γ) * c⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine hlim.congr fun c ↦ ?_
  ring

end IntervalAveraging

/-! ### 2. Product Measures, Total Variation, and Product Markov Processes -/

section ProductTotalVariation

/-- Total variation distance is non-expansive under measurable pushforwards of finite measures. -/
theorem tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → β} (hf : Measurable f) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  have : IsFiniteMeasure (ν.map f) := Measure.isFiniteMeasure_map ν f
  rw [← weightedTVDist_one (μ.map f) (ν.map f), ← weightedTVDist_one μ ν]
  rw [weightedTVDist_le_iff (integrable_const 1) (integrable_const 1)
    (weightedTVDist_nonneg (W := fun _ ↦ (1 : ℝ)) (μ := μ) (ν := ν))]
  intro h hh_meas hh_bdd
  have hcomp_meas : Measurable (fun x ↦ h (f x)) := hh_meas.comp hf
  have hcomp_bdd : ∀ x, |h (f x)| ≤ (1 : ℝ) := fun x ↦ hh_bdd (f x)
  rw [integral_map hf.aemeasurable hh_meas.aestronglyMeasurable,
    integral_map hf.aemeasurable hh_meas.aestronglyMeasurable]
  exact (abs_integral_sub_le_weightedTVDist (integrable_const 1) (integrable_const 1)
    hcomp_meas hcomp_bdd).trans_eq (by simp)

/-- Measurable equivalences preserve total variation distance between finite measures. -/
theorem tvDist_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    tvDist (μ.map e) (ν.map e) = tvDist μ ν := by
  refine le_antisymm (tvDist_map_le e.measurable) ?_
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  have : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  have h1 := tvDist_map_le (μ := μ.map e) (ν := ν.map e) e.symm.measurable
  simpa [Measure.map_map e.symm.measurable e.measurable] using h1

/-- **Product-measure total variation subadditivity**: for probability measures `μ, μ'` on `S₁`
and `ν, ν'` on `S₂`, `tvDist (μ.prod ν) (μ'.prod ν') ≤ tvDist μ μ' + tvDist ν ν'`. -/
theorem tvDist_prod_le_add {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    {μ μ' : Measure S₁} {ν ν' : Measure S₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    tvDist (μ.prod ν) (μ'.prod ν') ≤ tvDist μ μ' + tvDist ν ν' := by
  rw [← weightedTVDist_one (μ.prod ν) (μ'.prod ν')]
  rw [weightedTVDist_le_iff (integrable_const 1) (integrable_const 1)
    (add_nonneg tvDist_nonneg tvDist_nonneg)]
  intro h hh_meas hh_bdd
  have hint (ρ₁ : Measure S₁) (ρ₂ : Measure S₂)
      [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
      Integrable h (ρ₁.prod ρ₂) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ hh_bdd p)
  have htri :
      |∫ p, h p ∂(μ.prod ν) - ∫ p, h p ∂(μ'.prod ν')| ≤
        |∫ p, h p ∂(μ.prod ν) - ∫ p, h p ∂(μ'.prod ν)| +
        |∫ p, h p ∂(μ'.prod ν) - ∫ p, h p ∂(μ'.prod ν')| := by
    calc |∫ p, h p ∂(μ.prod ν) - ∫ p, h p ∂(μ'.prod ν')|
        = |(∫ p, h p ∂(μ.prod ν) - ∫ p, h p ∂(μ'.prod ν)) +
            (∫ p, h p ∂(μ'.prod ν) - ∫ p, h p ∂(μ'.prod ν'))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h1 : |∫ p, h p ∂(μ.prod ν) - ∫ p, h p ∂(μ'.prod ν)| ≤ tvDist μ μ' := by
    rw [integral_prod h (hint μ ν), integral_prod h (hint μ' ν)]
    let g₁ : S₁ → ℝ := fun x ↦ ∫ y, h (x, y) ∂ν
    have hg₁_meas : Measurable g₁ := hh_meas.stronglyMeasurable.integral_prod_right'.measurable
    have hg₁_bdd : ∀ x, |g₁ x| ≤ 1 := fun x ↦ by
      have hn := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y ↦ h (x, y))
        (C := 1) (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hh_bdd (x, y))
      simpa [g₁, Measure.real, Real.norm_eq_abs] using hn
    simpa [g₁] using abs_integral_sub_le_mul_tvDist zero_le_one hg₁_meas hg₁_bdd
  have h2 : |∫ p, h p ∂(μ'.prod ν) - ∫ p, h p ∂(μ'.prod ν')| ≤ tvDist ν ν' := by
    rw [integral_prod_symm h (hint μ' ν), integral_prod_symm h (hint μ' ν')]
    let g₂ : S₂ → ℝ := fun y ↦ ∫ x, h (x, y) ∂μ'
    have hg₂_meas : Measurable g₂ := hh_meas.stronglyMeasurable.integral_prod_left'.measurable
    have hg₂_bdd : ∀ y, |g₂ y| ≤ 1 := fun y ↦ by
      have hn := norm_integral_le_of_norm_le_const (μ := μ') (f := fun x ↦ h (x, y))
        (C := 1) (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hh_bdd (x, y))
      simpa [g₂, Measure.real, Real.norm_eq_abs] using hn
    simpa [g₂] using abs_integral_sub_le_mul_tvDist zero_le_one hg₂_meas hg₂_bdd
  exact htri.trans (add_le_add h1 h2)

private theorem tvDist_pi_le_sum_fin :
    ∀ {n : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
      (μ ν : (i : Fin n) → Measure (S i))
      [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
      tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i : Fin n, tvDist (μ i) (ν i)
  | 0, _, _, μ, ν, _, _ => by
      rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν, tvDist_self]
      simp
  | n + 1, S, _, μ, ν, _, _ => by
      let e := MeasurableEquiv.piFinSuccAbove S 0
      have hmpμ := measurePreserving_piFinSuccAbove μ 0
      have hmpν := measurePreserving_piFinSuccAbove ν 0
      have heq : tvDist (Measure.pi μ) (Measure.pi ν) =
          tvDist ((μ 0).prod (Measure.pi fun j : Fin n ↦ μ (Fin.succAbove 0 j)))
            ((ν 0).prod (Measure.pi fun j : Fin n ↦ ν (Fin.succAbove 0 j))) := by
        calc tvDist (Measure.pi μ) (Measure.pi ν)
            = tvDist ((Measure.pi μ).map e) ((Measure.pi ν).map e) :=
                (tvDist_map_measurableEquiv e).symm
          _ = _ := by rw [hmpμ.map_eq, hmpν.map_eq]
      rw [heq]
      have hprod := tvDist_prod_le_add (μ := μ 0) (μ' := ν 0)
        (ν := Measure.pi fun j : Fin n ↦ μ (Fin.succAbove 0 j))
        (ν' := Measure.pi fun j : Fin n ↦ ν (Fin.succAbove 0 j))
      have hih := tvDist_pi_le_sum_fin (S := fun j : Fin n ↦ S (Fin.succAbove 0 j))
        (fun j ↦ μ (Fin.succAbove 0 j)) (fun j ↦ ν (Fin.succAbove 0 j))
      rw [Fin.sum_univ_succAbove _ 0]
      linarith

/-- **Finite-product total variation subadditivity**: for a finite index type `ι` and families of
probability measures `μ, ν`, `tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i)`. -/
theorem tvDist_pi_le_sum {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    {μ ν : (i : ι) → Measure (S i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i : ι, tvDist (μ i) (ν i) := by
  let e := (Fintype.equivFin ι).symm
  have hmpμ := measurePreserving_piCongrLeft μ e
  have hmpν := measurePreserving_piCongrLeft ν e
  rw [← hmpμ.map_eq, ← hmpν.map_eq, tvDist_map_measurableEquiv (MeasurableEquiv.piCongrLeft S e)]
  have hfin := tvDist_pi_le_sum_fin (fun k ↦ μ (e k)) (fun k ↦ ν (e k))
  rwa [e.sum_comp (fun i ↦ tvDist (μ i) (ν i))] at hfin

end ProductTotalVariation

section ProductMarkovSemigroup

variable {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, MeasurableSpace (S i)]

/-- **Finite-product Markov kernel**: given Markov kernels `κ i` on `S i`, `piFamilyKernel κ hκ`
maps `x : (i : ι) → S i` to the product measure `Measure.pi (fun i ↦ κ i (x i))`. -/
def piFamilyKernel (κ : (i : ι) → Kernel (S i) (S i)) (hκ : ∀ i, IsMarkovKernel (κ i)) :
    Kernel ((i : ι) → S i) ((i : ι) → S i) where
  toFun x := Measure.pi (fun i ↦ κ i (x i))
  measurable' := by
    have (i : ι) (x : (j : ι) → S j) : IsProbabilityMeasure (κ i (x i)) :=
      (hκ i).isProbabilityMeasure (x i)
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨A, hA, rfl⟩
    simp only [mem_univ_pi, mem_ofPred_eq] at hA
    have hfun : (fun x : (i : ι) → S i ↦ Measure.pi (fun i ↦ κ i (x i)) (Set.univ.pi A)) =
        fun x ↦ ∏ i : ι, κ i (x i) (A i) := by
      ext x
      rw [Measure.pi_pi]
    rw [hfun]
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    exact (Kernel.measurable_coe (κ i) (hA i)).comp (measurable_pi_apply i)

/-- Definitional unfolding of `ProbabilityTheory.piFamilyKernel`. -/
theorem piFamilyKernel_def (κ : (i : ι) → Kernel (S i) (S i)) (hκ : ∀ i, IsMarkovKernel (κ i)) :
    ⇑(piFamilyKernel κ hκ) = fun x ↦ Measure.pi (fun i ↦ κ i (x i)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.piFamilyKernel`. -/
@[simp, grind =]
theorem piFamilyKernel_apply (κ : (i : ι) → Kernel (S i) (S i)) (hκ : ∀ i, IsMarkovKernel (κ i))
    (x : (i : ι) → S i) :
    piFamilyKernel κ hκ x = Measure.pi (fun i ↦ κ i (x i)) := rfl

instance instIsMarkovKernelPiFamilyKernel (κ : (i : ι) → Kernel (S i) (S i))
    (hκ : ∀ i, IsMarkovKernel (κ i)) : IsMarkovKernel (piFamilyKernel κ hκ) :=
  ⟨fun x ↦ by
    have (i : ι) : IsProbabilityMeasure (κ i (x i)) := (hκ i).isProbabilityMeasure (x i)
    rw [piFamilyKernel_apply]
    infer_instance⟩

/-- Composition of two finite-product Markov kernels is the finite-product kernel of the
coordinatewise compositions. -/
theorem piFamilyKernel_comp (κ₁ κ₂ : (i : ι) → Kernel (S i) (S i))
    (hκ₁ : ∀ i, IsMarkovKernel (κ₁ i)) (hκ₂ : ∀ i, IsMarkovKernel (κ₂ i)) :
    (piFamilyKernel κ₁ hκ₁) ∘ₖ (piFamilyKernel κ₂ hκ₂) =
      piFamilyKernel (fun i ↦ κ₁ i ∘ₖ κ₂ i) (fun i ↦ by
        have := hκ₁ i
        have := hκ₂ i
        infer_instance) := by
  ext x : 1
  have (i : ι) : IsMarkovKernel (κ₁ i) := hκ₁ i
  have (i : ι) : IsMarkovKernel (κ₂ i) := hκ₂ i
  have (i : ι) : IsProbabilityMeasure ((κ₁ i ∘ₖ κ₂ i) (x i)) := inferInstance
  refine (Measure.pi_eq fun A hA ↦ ?_).symm
  rw [Kernel.comp_apply' _ _ _ (MeasurableSet.univ_pi hA)]
  simp only [piFamilyKernel_apply, Measure.pi_pi]
  have hmeas : ∀ i : ι, Measurable (fun y : S i ↦ κ₁ i y (A i)) :=
    fun i ↦ Kernel.measurable_coe (κ₁ i) (hA i)
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ hmeas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Kernel.comp_apply' _ _ _ (hA i)]

/-- The finite-product kernel of identity kernels is `ProbabilityTheory.Kernel.id`. -/
theorem piFamilyKernel_id :
    piFamilyKernel (fun i ↦ (Kernel.id : Kernel (S i) (S i))) (fun _ ↦ inferInstance) =
      Kernel.id := by
  ext x : 1
  refine Measure.pi_eq (μ := fun i ↦ (Kernel.id : Kernel (S i) (S i)) (x i)) fun A hA ↦ ?_
  rw [Kernel.id_apply, Measure.dirac_apply' _ (MeasurableSet.univ_pi hA)]
  by_cases hx : x ∈ Set.univ.pi A
  · simp only [Set.indicator_of_mem hx, Pi.one_apply]
    rw [Set.mem_univ_pi] at hx
    refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
    rw [Kernel.id_apply, Measure.dirac_apply_of_mem (hx i)]
  · simp only [Set.indicator_of_notMem hx]
    rw [Set.mem_univ_pi] at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [Kernel.id_apply, Measure.dirac_apply' _ (hA i), Set.indicator_of_notMem hi]

/-- **Semigroup preservation for finite products**: if each `P i` is a Markov semigroup, then the
truncated product kernel family `t ↦ if 0 ≤ t then piFamilyKernel (fun i ↦ P i t) ... else 0` is a
Markov semigroup. -/
theorem isMarkovSemigroup_piFamilyKernel
    {P : (i : ι) → ℝ → Kernel (S i) (S i)} (hP : ∀ i, IsMarkovSemigroup (P i)) :
    IsMarkovSemigroup (fun t ↦ if ht : 0 ≤ t then
      piFamilyKernel (fun i ↦ P i t) (fun i ↦ (hP i).isMarkovKernel ht) else 0) := by
  refine ⟨fun t ht ↦ ?_, ?_, fun s hs t ht ↦ ?_⟩
  · dsimp only; rw [dite_eq_left ht]; infer_instance
  · dsimp only; rw [dite_eq_left le_rfl]
    have heq : (fun i ↦ P i 0) = fun i ↦ (Kernel.id : Kernel (S i) (S i)) :=
      funext fun i ↦ (hP i).zero_eq_id
    have hkern : piFamilyKernel (fun i ↦ P i 0) (fun i ↦ (hP i).isMarkovKernel le_rfl) =
        piFamilyKernel (fun i ↦ (Kernel.id : Kernel (S i) (S i))) (fun _ ↦ inferInstance) := by
      congr 1
    rw [hkern, piFamilyKernel_id]
  · dsimp only
    rw [dite_eq_left (add_nonneg hs ht), dite_eq_left ht, dite_eq_left hs, piFamilyKernel_comp]
    have heq : (fun i ↦ P i (s + t)) = fun i ↦ P i t ∘ₖ P i s :=
      funext fun i ↦ (hP i).add_eq_comp hs ht
    congr 1

/-- Any kernel family `Q : ℝ → Kernel ((i : ι) → S i) ((i : ι) → S i)` agreeing with
`piFamilyKernel` on `[0, ∞)` is a Markov semigroup. -/
theorem isMarkovSemigroup_piFamilyKernel_of_eqOn
    {P : (i : ι) → ℝ → Kernel (S i) (S i)} (hP : ∀ i, IsMarkovSemigroup (P i))
    {Q : ℝ → Kernel ((i : ι) → S i) ((i : ι) → S i)}
    (hQ : ∀ t (ht : 0 ≤ t),
      Q t = piFamilyKernel (fun i ↦ P i t) (fun i ↦ (hP i).isMarkovKernel ht)) :
    IsMarkovSemigroup Q := by
  have hbase := isMarkovSemigroup_piFamilyKernel hP
  refine ⟨fun t ht ↦ ?_, ?_, fun s hs t ht ↦ ?_⟩
  · rw [hQ t ht]; infer_instance
  · rw [hQ 0 le_rfl]
    have hz := hbase.zero_eq_id
    simpa only [dite_eq_left le_rfl] using hz
  · rw [hQ (s + t) (add_nonneg hs ht), hQ t ht, hQ s hs]
    have ha := hbase.add_eq_comp hs ht
    simpa only [dite_eq_left (add_nonneg hs ht), dite_eq_left ht, dite_eq_left hs] using ha

/-- **Product invariance**: if each probability measure `π i` is invariant for `κ i`, then
`Measure.pi π` is invariant for `piFamilyKernel κ hκ`. -/
theorem invariant_piFamilyKernel
    {κ : (i : ι) → Kernel (S i) (S i)} (hκ : ∀ i, IsMarkovKernel (κ i))
    {π : (i : ι) → Measure (S i)} [∀ i, IsProbabilityMeasure (π i)]
    (hinv : ∀ i, (κ i).Invariant (π i)) :
    (piFamilyKernel κ hκ).Invariant (Measure.pi π) := by
  have (i : ι) : IsMarkovKernel (κ i) := hκ i
  change (piFamilyKernel κ hκ) ∘ₘ (Measure.pi π) = Measure.pi π
  refine (Measure.pi_eq fun A hA ↦ ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hA) (piFamilyKernel κ hκ).aemeasurable]
  simp only [piFamilyKernel_apply, Measure.pi_pi]
  have hmeas : ∀ i : ι, Measurable (fun x : S i ↦ κ i x (A i)) :=
    fun i ↦ Kernel.measurable_coe (κ i) (hA i)
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ hmeas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.bind_apply (hA i) (κ i).aemeasurable]
  exact congrArg (fun μ : Measure (S i) ↦ μ (A i)) (hinv i).def

/-- Product total-variation bound for `piFamilyKernel`. -/
theorem tvDist_piFamilyKernel_le_sum
    {κ : (i : ι) → Kernel (S i) (S i)} (hκ : ∀ i, IsMarkovKernel (κ i))
    {π : (i : ι) → Measure (S i)} [∀ i, IsProbabilityMeasure (π i)]
    (x : (i : ι) → S i) :
    tvDist (piFamilyKernel κ hκ x) (Measure.pi π) ≤ ∑ i : ι, tvDist (κ i (x i)) (π i) := by
  have (i : ι) : IsProbabilityMeasure (κ i (x i)) := (hκ i).isProbabilityMeasure (x i)
  rw [piFamilyKernel_apply]
  exact tvDist_pi_le_sum

/-- **Delay-shifted product Markov two-time process**: given independent Markov two-time processes
`Z i` with nonnegative shifts `τ i ≥ 0`, the shifted product process
`Zshift t ω i := Z i (t + τ i) (ω i)` is a Markov two-time process for the product semigroup on
`Measure.pi μ`. -/
theorem isMarkovTwoTimeProcess_pi_shift
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} {P : (i : ι) → ℝ → Kernel (S i) (S i)}
    {Z : (i : ι) → ℝ → Ω i → S i} {τ : ι → ℝ}
    (hτ : ∀ i, 0 ≤ τ i) (hP : ∀ i, IsMarkovSemigroup (P i))
    (hZ : ∀ i, IsMarkovTwoTimeProcess (μ i) (P i) (Z i)) :
    IsMarkovTwoTimeProcess (Measure.pi μ)
      (fun t ↦ if ht : 0 ≤ t then
        piFamilyKernel (fun i ↦ P i t) (fun i ↦ (hP i).isMarkovKernel ht) else 0)
      (fun t ω i ↦ Z i (t + τ i) (ω i)) := by
  have (i : ι) : IsProbabilityMeasure (μ i) := (hZ i).isProbabilityMeasure
  let Z' : (i : ι) → ℝ → Ω i → S i := fun i t ω ↦ Z i (t + τ i) ω
  have hZ' : ∀ i, IsMarkovTwoTimeProcess (μ i) (P i) (Z' i) := fun i ↦ (hZ i).shift (hτ i)
  let Zprod : ℝ → ((i : ι) → Ω i) → ((i : ι) → S i) := fun t ω i ↦ Z' i t (ω i)
  have hZprod_meas : Measurable (Function.uncurry Zprod) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact (hZ' i).measurable_uncurry.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨inferInstance, hZprod_meas, fun u v hu huv F G hF hFbdd hG hGbdd ↦ ?_⟩
  have hdiff : 0 ≤ v - u := sub_nonneg.mpr huv
  dsimp only
  rw [dite_eq_left hdiff]
  let κ : Kernel ((i : ι) → S i) ((i : ι) → S i) :=
    piFamilyKernel (fun i ↦ P i (v - u)) (fun i ↦ (hP i).isMarkovKernel hdiff)
  have hZu_meas : Measurable (Zprod u) := hZprod_meas.comp (measurable_const.prodMk measurable_id)
  have hZv_meas : Measurable (Zprod v) := hZprod_meas.comp (measurable_const.prodMk measurable_id)
  let μ_joint : Measure (((i : ι) → S i) × ((i : ι) → S i)) :=
    (Measure.pi μ).map (fun ω ↦ (Zprod u ω, Zprod v ω))
  let ν_joint : Measure (((i : ι) → S i) × ((i : ι) → S i)) :=
    ((Measure.pi μ).map (Zprod u)) ⊗ₘ κ
  have : IsProbabilityMeasure μ_joint :=
    ⟨by dsimp only [μ_joint]; rw [Measure.map_apply (hZu_meas.prodMk hZv_meas) .univ,
      preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((Measure.pi μ).map (Zprod u)) :=
    ⟨by rw [Measure.map_apply hZu_meas .univ, preimage_univ, measure_univ]⟩
  have hjoint_eq : μ_joint = ν_joint := by
    let C : Set (Set (((i : ι) → S i) × ((i : ι) → S i))) :=
      image2 (· ×ˢ ·) (Set.pi univ '' Set.pi univ fun _ ↦ {s | MeasurableSet s})
        (Set.pi univ '' Set.pi univ fun _ ↦ {s | MeasurableSet s})
    have hgen : (inferInstance : MeasurableSpace (((i : ι) → S i) × ((i : ι) → S i))) =
        MeasurableSpace.generateFrom C := by
      refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm <;>
        exact IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet
    have hpi : IsPiSystem C := isPiSystem_pi.prod isPiSystem_pi
    refine ext_of_generate_finite C hgen hpi (fun s hs ↦ ?_) (by simp)
    rcases hs with ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
    simp only [mem_univ_pi, mem_ofPred_eq] at hA hB
    have hA_meas : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
    have hB_meas : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hB
    have hAB_meas : MeasurableSet ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) := hA_meas.prod hB_meas
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ_joint _),
      ← ENNReal.ofReal_toReal (measure_ne_top ν_joint _)]
    change ENNReal.ofReal (μ_joint.real _) = ENNReal.ofReal (ν_joint.real _)
    congr 1
    have hind_prod (x y : (i : ι) → S i) :
        ((Set.univ.pi A) ×ˢ (Set.univ.pi B)).indicator (fun _ ↦ (1 : ℝ)) (x, y) =
          ∏ i : ι, ((A i).indicator (fun _ ↦ (1 : ℝ)) (x i) *
            (B i).indicator (fun _ ↦ (1 : ℝ)) (y i)) := by
      by_cases hx : x ∈ Set.univ.pi A <;> by_cases hy : y ∈ Set.univ.pi B
      · have hx' : ∀ i, x i ∈ A i := fun i ↦ hx i (mem_univ i)
        have hy' : ∀ i, y i ∈ B i := fun i ↦ hy i (mem_univ i)
        simp [hx, hy, hx', hy']
      · have hxy : (x, y) ∉ Set.univ.pi A ×ˢ Set.univ.pi B := fun h ↦ hy h.2
        rw [Set.indicator_of_notMem hxy]
        rw [Set.mem_univ_pi] at hy; push Not at hy; obtain ⟨i, hi⟩ := hy
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
      · have hxy : (x, y) ∉ Set.univ.pi A ×ˢ Set.univ.pi B := fun h ↦ hx h.1
        rw [Set.indicator_of_notMem hxy]
        rw [Set.mem_univ_pi] at hx; push Not at hx; obtain ⟨i, hi⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
      · have hxy : (x, y) ∉ Set.univ.pi A ×ˢ Set.univ.pi B := fun h ↦ hx h.1
        rw [Set.indicator_of_notMem hxy]
        rw [Set.mem_univ_pi] at hx; push Not at hx; obtain ⟨i, hi⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    have hind_one (C_set : ∀ i, Set (S i)) (y : (i : ι) → S i) :
        (Set.univ.pi C_set).indicator (fun _ ↦ (1 : ℝ)) y =
          ∏ i : ι, (C_set i).indicator (fun _ ↦ (1 : ℝ)) (y i) := by
      by_cases hy : y ∈ Set.univ.pi C_set
      · have hy' : ∀ i, y i ∈ C_set i := fun i ↦ hy i (mem_univ i)
        simp [hy, hy']
      · rw [Set.indicator_of_notMem hy]
        rw [Set.mem_univ_pi] at hy; push Not at hy; obtain ⟨i, hi⟩ := hy
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    have hμ_real :
        μ_joint.real ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) =
          ∏ i : ι, ∫ ωi, (A i).indicator (fun _ ↦ (1 : ℝ)) (Z' i u ωi) *
            (B i).indicator (fun _ ↦ (1 : ℝ)) (Z' i v ωi) ∂(μ i) := by
      dsimp only [μ_joint]
      rw [Measure.real, Measure.map_apply (hZu_meas.prodMk hZv_meas) hAB_meas]
      have hpre := integral_indicator_one
        ((hZu_meas.prodMk hZv_meas) hAB_meas) (μ := Measure.pi μ)
      rw [Measure.real] at hpre
      have hpre' :
          ((Measure.pi μ) ((fun ω ↦ (Zprod u ω, Zprod v ω)) ⁻¹'
            ((Set.univ.pi A) ×ˢ (Set.univ.pi B)))).toReal =
            ∫ ω, ((Set.univ.pi A) ×ˢ (Set.univ.pi B)).indicator (fun _ ↦ (1 : ℝ))
              (Zprod u ω, Zprod v ω) ∂(Measure.pi μ) := by
        rw [← hpre]
        rfl
      rw [hpre']
      simp_rw [hind_prod]
      exact integral_fintype_prod_eq_prod (fun i ωi ↦
        (A i).indicator (fun _ ↦ (1 : ℝ)) (Z' i u ωi) *
        (B i).indicator (fun _ ↦ (1 : ℝ)) (Z' i v ωi))
    have hν_real :
        ν_joint.real ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) =
          ∏ i : ι, ∫ ωi, (A i).indicator (fun _ ↦ (1 : ℝ)) (Z' i u ωi) *
            (∫ y, (B i).indicator (fun _ ↦ (1 : ℝ)) y ∂(P i (v - u) (Z' i u ωi))) ∂(μ i) := by
      have hmeas_ind :
          Measurable ((Set.univ.pi A ×ˢ Set.univ.pi B).indicator (fun _ ↦ (1 : ℝ))) :=
        measurable_const.indicator hAB_meas
      have hint_cp : Integrable ((Set.univ.pi A ×ˢ Set.univ.pi B).indicator (fun _ ↦ (1 : ℝ)))
          ν_joint :=
        Integrable.of_bound hmeas_ind.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
          by_cases hp : p ∈ Set.univ.pi A ×ˢ Set.univ.pi B <;> simp [hp])
      have hpre := integral_indicator_one hAB_meas (μ := ν_joint)
      rw [Measure.real] at hpre
      rw [Measure.real, ← hpre]
      change ∫ p, ((Set.univ.pi A) ×ˢ (Set.univ.pi B)).indicator (fun _ ↦ (1 : ℝ)) p ∂ν_joint = _
      dsimp only [ν_joint]
      rw [Measure.integral_compProd hint_cp]
      have hind_split (x y : (i : ι) → S i) :
          ((Set.univ.pi A) ×ˢ (Set.univ.pi B)).indicator (fun _ ↦ (1 : ℝ)) (x, y) =
            (Set.univ.pi A).indicator (fun _ ↦ (1 : ℝ)) x *
            (Set.univ.pi B).indicator (fun _ ↦ (1 : ℝ)) y := by
        by_cases hx : x ∈ Set.univ.pi A <;> by_cases hy : y ∈ Set.univ.pi B <;>
          simp [hx, hy]
      simp_rw [hind_split, integral_const_mul]
      have houter_meas : AEStronglyMeasurable
          (fun x : (i : ι) → S i ↦ (Set.univ.pi A).indicator (fun _ ↦ (1 : ℝ)) x *
            ∫ y, (Set.univ.pi B).indicator (fun _ ↦ (1 : ℝ)) y ∂(κ x))
          ((Measure.pi μ).map (Zprod u)) := by
        have h1 : Measurable ((Set.univ.pi A).indicator (fun _ ↦ (1 : ℝ))) :=
          measurable_const.indicator hA_meas
        have h2 : StronglyMeasurable
            (fun x : (i : ι) → S i ↦
              ∫ y, (Set.univ.pi B).indicator (fun _ ↦ (1 : ℝ)) y ∂(κ x)) :=
          (measurable_const.indicator hB_meas).stronglyMeasurable.integral_kernel
        exact (h1.mul h2.measurable).aestronglyMeasurable
      rw [integral_map hZu_meas.aemeasurable houter_meas]
      have hrew (ω : (i : ι) → Ω i) :
          (Set.univ.pi A).indicator (fun _ ↦ (1 : ℝ)) (Zprod u ω) *
            (∫ y, (Set.univ.pi B).indicator (fun _ ↦ (1 : ℝ)) y ∂(κ (Zprod u ω))) =
            ∏ i : ι, ((A i).indicator (fun _ ↦ (1 : ℝ)) (Z' i u (ω i)) *
              ∫ yi, (B i).indicator (fun _ ↦ (1 : ℝ)) yi ∂(P i (v - u) (Z' i u (ω i)))) := by
        rw [hind_one A (Zprod u ω)]
        simp_rw [hind_one B]
        have hκ_eq : κ (Zprod u ω) = Measure.pi (fun i ↦ P i (v - u) (Z' i u (ω i))) := rfl
        have (i : ι) : IsProbabilityMeasure (P i (v - u) (Z' i u (ω i))) :=
          ((hP i).isMarkovKernel hdiff).isProbabilityMeasure _
        rw [hκ_eq, integral_fintype_prod_eq_prod (fun i yi ↦
          (B i).indicator (fun _ ↦ (1 : ℝ)) yi), ← Finset.prod_mul_distrib]
      simp_rw [hrew]
      exact integral_fintype_prod_eq_prod (fun i ωi ↦
        (A i).indicator (fun _ ↦ (1 : ℝ)) (Z' i u ωi) *
        ∫ yi, (B i).indicator (fun _ ↦ (1 : ℝ)) yi ∂(P i (v - u) (Z' i u ωi)))
    rw [hμ_real, hν_real]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (hZ' i).two_time_integral hu huv
      (measurable_const.indicator (hA i)) ⟨1, fun x ↦ by by_cases hx : x ∈ A i <;> simp [hx]⟩
      (measurable_const.indicator (hB i)) ⟨1, fun x ↦ by by_cases hx : x ∈ B i <;> simp [hx]⟩
  obtain ⟨MF, hMF⟩ := hFbdd
  obtain ⟨MG, hMG⟩ := hGbdd
  have hFG_meas : Measurable (fun p : ((i : ι) → S i) × ((i : ι) → S i) ↦ F p.1 * G p.2) :=
    (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  have hFG_int : Integrable (fun p : ((i : ι) → S i) × ((i : ι) → S i) ↦ F p.1 * G p.2)
      ν_joint := by
    refine Integrable.of_bound hFG_meas.aestronglyMeasurable (MF * MG) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMF p.1) (hMG p.2) (abs_nonneg _) ((abs_nonneg _).trans (hMF p.1))
  have hL : ∫ ω, F (Zprod u ω) * G (Zprod v ω) ∂(Measure.pi μ) =
      ∫ p, F p.1 * G p.2 ∂μ_joint :=
    (integral_map (hZu_meas.prodMk hZv_meas).aemeasurable hFG_meas.aestronglyMeasurable).symm
  have hR_meas : AEStronglyMeasurable
      (fun x : (i : ι) → S i ↦ F x * ∫ y, G y ∂(κ x))
      ((Measure.pi μ).map (Zprod u)) :=
    (hF.mul hG.stronglyMeasurable.integral_kernel.measurable).aestronglyMeasurable
  rw [hL, hjoint_eq, Measure.integral_compProd hFG_int]
  simp_rw [integral_const_mul]
  change ∫ x, F x * ∫ y, G y ∂(κ x) ∂((Measure.pi μ).map (Zprod u)) =
    ∫ ω, F (Zprod u ω) * ∫ y, G y ∂(κ (Zprod u ω)) ∂(Measure.pi μ)
  exact integral_map hZu_meas.aemeasurable hR_meas

end ProductMarkovSemigroup

end ProbabilityTheory
