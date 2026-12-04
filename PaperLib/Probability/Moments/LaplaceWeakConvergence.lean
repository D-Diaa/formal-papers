/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Multivariate Laplace-Transform Continuity and Weak Convergence

This module establishes Feller's continuity theorem for multivariate Laplace transforms of
almost surely nonnegative random vectors on coordinate spaces `κ → ℝ` (for finite `κ`) along
arbitrary filters under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with its univariate specialization on `ℝ` and exponential-law convergence and
non-tightness sharpness witnesses.

## Main results

- `PaperLib.ProbabilityTheory.tendstoInDistribution_of_tendsto_laplaceTransform`: if almost surely
  nonnegative random vectors `X i : Ω i → κ → ℝ` (with `κ` finite) have Laplace transforms
  `∫ ω, Real.exp (-∑ k, t k * X i ω k) ∂(μ i)` converging along a filter `l` for every integer
  vector `t : κ → ℕ` to the Laplace transform of an almost surely nonnegative random vector
  `Z : Ω' → κ → ℝ`, then `X` converges in distribution to `Z` along `l`.
- `PaperLib.ProbabilityTheory.tendstoInDistribution_of_tendsto_laplaceTransform_real`: convenience
  form taking nonnegative real parameter vectors `t : κ → ℝ`.
- `PaperLib.ProbabilityTheory.tendstoInDistribution_of_tendsto_real_laplaceTransform`: univariate
  specialization for almost surely nonnegative real random variables.
- `PaperLib.ProbabilityTheory.tendstoInDistribution_expMeasure_of_tendsto_rate`: convergence in
  distribution `expMeasure (r i) → expMeasure r₀` whenever positive rates satisfy `r i → r₀ > 0`.
- `PaperLib.ProbabilityTheory.not_tendstoInDistribution_expMeasure_tendsto_zero`: sharpness witness
  showing that when positive rates satisfy `r n → 0`, the exponential laws `expMeasure (r n)` fail
  to converge in distribution to any real-valued random variable.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, 1999,
  doi:10.1002/9780470316962, ISBN 0471197459.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer Nature Switzerland, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 9783030618711.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer,
  1996, doi:10.1007/978-1-4757-2545-2, ISBN 9781475725476.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section MultivariateLaplaceWeakConvergence

private abbrev UnitCube (κ : Type*) := κ → Set.Icc (0 : ℝ) 1

private noncomputable def expNegClamp {κ : Type*} (x : κ → ℝ) : UnitCube κ :=
  fun k ↦
    ⟨Real.exp (-max 0 (x k)),
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left 0 (x k)))⟩⟩

private lemma continuous_expNegClamp {κ : Type*} : Continuous (@expNegClamp κ) := by
  refine continuous_pi fun k ↦ Continuous.subtype_mk ?_ _
  exact Real.continuous_exp.comp ((continuous_const.max (continuous_apply k)).neg)

private lemma expNegClamp_apply_of_nonneg {κ : Type*} {x : κ → ℝ} (hx : ∀ k, 0 ≤ x k) (k : κ) :
    ((expNegClamp x k : Set.Icc (0 : ℝ) 1) : ℝ) = Real.exp (-x k) := by
  simp [expNegClamp, max_eq_right (hx k)]

private noncomputable def unitCubeMonomial {κ : Type*} [Fintype κ] (m : κ → ℕ) :
    C(UnitCube κ, ℝ) :=
  ⟨fun y ↦ ∏ k : κ, ((y k : Set.Icc (0 : ℝ) 1) : ℝ) ^ m k, by fun_prop⟩

private lemma unitCubeMonomial_apply {κ : Type*} [Fintype κ] (m : κ → ℕ) (y : UnitCube κ) :
    unitCubeMonomial m y = ∏ k : κ, ((y k : Set.Icc (0 : ℝ) 1) : ℝ) ^ m k := rfl

private lemma unitCubeMonomial_zero {κ : Type*} [Fintype κ] :
    unitCubeMonomial (0 : κ → ℕ) = 1 := by
  ext y
  simp [unitCubeMonomial_apply]

private lemma unitCubeMonomial_add {κ : Type*} [Fintype κ] (m₁ m₂ : κ → ℕ) :
    unitCubeMonomial (m₁ + m₂) = unitCubeMonomial m₁ * unitCubeMonomial m₂ := by
  ext y
  simp [unitCubeMonomial_apply, pow_add, Finset.prod_mul_distrib]

private noncomputable def unitCubePolySubalgebra (κ : Type*) [Fintype κ] :
    Subalgebra ℝ C(UnitCube κ, ℝ) where
  carrier := (Submodule.span ℝ (Set.range (@unitCubeMonomial κ _)) : Set C(UnitCube κ, ℝ))
  mul_mem' := by
    intro f g hf hg
    refine Submodule.span_induction
      (p := fun a _ ↦ a * g ∈ Submodule.span ℝ (Set.range (@unitCubeMonomial κ _)))
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨m₁, rfl⟩
      refine Submodule.span_induction
        (p := fun b _ ↦
          unitCubeMonomial m₁ * b ∈ Submodule.span ℝ (Set.range (@unitCubeMonomial κ _)))
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨m₂, rfl⟩
        rw [← unitCubeMonomial_add]
        exact Submodule.subset_span ⟨m₁ + m₂, rfl⟩
      · simp
      · intro a b _ _ ha hb
        rw [mul_add]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c ha
    · simp
    · intro a b _ _ ha hb
      rw [add_mul]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c ha
  one_mem' := by
    rw [← unitCubeMonomial_zero]
    exact Submodule.subset_span ⟨0, rfl⟩
  add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := fun r ↦ by
    rw [Algebra.algebraMap_eq_smul_one, ← unitCubeMonomial_zero]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)

private lemma unitCubePolySubalgebra_separatesPoints (κ : Type*) [Fintype κ] :
    (unitCubePolySubalgebra κ).SeparatesPoints := by
  intro y₁ y₂ hne
  have hcoord : ∃ k : κ, y₁ k ≠ y₂ k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨k, hk⟩ := hcoord
  classical
  refine ⟨unitCubeMonomial (Pi.single k 1), ?_, ?_⟩
  · exact ⟨unitCubeMonomial (Pi.single k 1), Submodule.subset_span ⟨Pi.single k 1, rfl⟩, rfl⟩
  · simp only [unitCubeMonomial_apply, Pi.single_apply]
    have hprod : ∀ y : UnitCube κ,
        (∏ j : κ, ((y j : Set.Icc (0 : ℝ) 1) : ℝ) ^ (if j = k then 1 else 0)) =
          ((y k : Set.Icc (0 : ℝ) 1) : ℝ) := by
      intro y
      rw [Finset.prod_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hk_mem
        exact False.elim (hk_mem (Finset.mem_univ k))
    rw [hprod y₁, hprod y₂]
    exact fun h ↦ hk (Subtype.ext h)

private lemma unitCubeMonomial_expNegClamp {κ : Type*} [Fintype κ] (m : κ → ℕ)
    {x : κ → ℝ} (hx : ∀ k, 0 ≤ x k) :
    unitCubeMonomial m (expNegClamp x) = Real.exp (-∑ k : κ, (m k : ℝ) * x k) := by
  rw [unitCubeMonomial_apply, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [expNegClamp_apply_of_nonneg hx k, ← Real.exp_nat_mul]
  ring_nf

private lemma integrable_unitCube_comp {Ω κ : Type*} [Countable κ]
    {_mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → κ → ℝ} (hX : AEMeasurable X μ) (g : C(UnitCube κ, ℝ)) :
    Integrable (fun ω ↦ g (expNegClamp (X ω))) μ :=
  Integrable.of_bound
    ((g.continuous.comp continuous_expNegClamp).aemeasurable.comp_aemeasurable hX
      |>.aestronglyMeasurable)
    ‖g‖ (ae_of_all _ fun _ ↦ g.norm_coe_le_norm _)

private lemma integrable_bcf_comp {Ω E : Type*} {_mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X : Ω → E} (hX : AEMeasurable X μ) (f : E →ᵇ ℝ) :
    Integrable (fun ω ↦ f (X ω)) μ :=
  Integrable.of_bound
    ((f.continuous.aemeasurable.comp_aemeasurable hX).aestronglyMeasurable)
    ‖f‖ (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)

private lemma abs_integral_sub_le_of_forall_abs_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u v : Ω → ℝ} {c : ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) (huv : ∀ ω, |u ω - v ω| ≤ c) :
    |∫ ω, u ω ∂μ - ∫ ω, v ω ∂μ| ≤ c := by
  rw [← integral_sub hu hv, ← Real.norm_eq_abs]
  calc ‖∫ ω, (u ω - v ω) ∂μ‖
      ≤ ∫ ω, ‖u ω - v ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, c ∂μ := integral_mono (hu.sub hv).norm (integrable_const c) fun ω ↦ huv ω
    _ = c := by simp

private lemma tendsto_integral_poly_expNegClamp {ι κ : Type*} [Fintype κ]
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} {X : (i : ι) → Ω i → κ → ℝ} {Z : Ω' → κ → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) (μ i)) (hZ_meas : AEMeasurable Z μ')
    (hX_nonneg : ∀ i, ∀ᵐ ω ∂(μ i), ∀ k, 0 ≤ X i ω k)
    (hZ_nonneg : ∀ᵐ ω ∂μ', ∀ k, 0 ≤ Z ω k)
    (ht : ∀ t : κ → ℕ,
      Tendsto (fun i ↦ ∫ ω, Real.exp (-∑ k, (t k : ℝ) * X i ω k) ∂(μ i)) l
        (𝓝 (∫ ω, Real.exp (-∑ k, (t k : ℝ) * Z ω k) ∂μ')))
    {p : C(UnitCube κ, ℝ)} (hp : p ∈ unitCubePolySubalgebra κ) :
    Tendsto (fun i ↦ ∫ ω, p (expNegClamp (X i ω)) ∂(μ i)) l
      (𝓝 (∫ ω, p (expNegClamp (Z ω)) ∂μ')) := by
  have hmono : ∀ t : κ → ℕ,
      Tendsto (fun i ↦ ∫ ω, unitCubeMonomial t (expNegClamp (X i ω)) ∂(μ i)) l
        (𝓝 (∫ ω, unitCubeMonomial t (expNegClamp (Z ω)) ∂μ')) := by
    intro t
    have hZ_eq : (∫ ω, unitCubeMonomial t (expNegClamp (Z ω)) ∂μ') =
        ∫ ω, Real.exp (-∑ k, (t k : ℝ) * Z ω k) ∂μ' := by
      refine integral_congr_ae ?_
      filter_upwards [hZ_nonneg] with ω hω
      exact unitCubeMonomial_expNegClamp t hω
    have hX_eq : ∀ i, (∫ ω, unitCubeMonomial t (expNegClamp (X i ω)) ∂(μ i)) =
        ∫ ω, Real.exp (-∑ k, (t k : ℝ) * X i ω k) ∂(μ i) := by
      intro i
      refine integral_congr_ae ?_
      filter_upwards [hX_nonneg i] with ω hω
      exact unitCubeMonomial_expNegClamp t hω
    simp_rw [hX_eq, hZ_eq]
    exact ht t
  change p ∈ Submodule.span ℝ (Set.range (@unitCubeMonomial κ _)) at hp
  refine Submodule.span_induction
    (p := fun q _ ↦ Tendsto (fun i ↦ ∫ ω, q (expNegClamp (X i ω)) ∂(μ i)) l
      (𝓝 (∫ ω, q (expNegClamp (Z ω)) ∂μ'))) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨t, rfl⟩
    exact hmono t
  · simpa using tendsto_const_nhds
  · intro a b _ _ ha hb
    have hadd_Z : (∫ ω, (a + b) (expNegClamp (Z ω)) ∂μ') =
        (∫ ω, a (expNegClamp (Z ω)) ∂μ') + (∫ ω, b (expNegClamp (Z ω)) ∂μ') := by
      simpa using integral_add
        (integrable_unitCube_comp hZ_meas a) (integrable_unitCube_comp hZ_meas b)
    have hadd_X : ∀ i, (∫ ω, (a + b) (expNegClamp (X i ω)) ∂(μ i)) =
        (∫ ω, a (expNegClamp (X i ω)) ∂(μ i)) + (∫ ω, b (expNegClamp (X i ω)) ∂(μ i)) := by
      intro i
      simpa using integral_add
        (integrable_unitCube_comp (hX_meas i) a) (integrable_unitCube_comp (hX_meas i) b)
    simp_rw [hadd_X, hadd_Z]
    exact ha.add hb
  · intro c a _ ha
    have hsmul_Z : (∫ ω, (c • a) (expNegClamp (Z ω)) ∂μ') =
        c * ∫ ω, a (expNegClamp (Z ω)) ∂μ' := by
      simpa [smul_eq_mul] using integral_const_mul c (fun ω ↦ a (expNegClamp (Z ω)))
    have hsmul_X : ∀ i, (∫ ω, (c • a) (expNegClamp (X i ω)) ∂(μ i)) =
        c * ∫ ω, a (expNegClamp (X i ω)) ∂(μ i) := by
      intro i
      simpa [smul_eq_mul] using integral_const_mul c (fun ω ↦ a (expNegClamp (X i ω)))
    simp_rw [hsmul_X, hsmul_Z]
    exact ha.const_mul c

private lemma tendsto_integral_continuous_expNegClamp {ι κ : Type*} [Fintype κ]
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} {X : (i : ι) → Ω i → κ → ℝ} {Z : Ω' → κ → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) (μ i)) (hZ_meas : AEMeasurable Z μ')
    (hX_nonneg : ∀ i, ∀ᵐ ω ∂(μ i), ∀ k, 0 ≤ X i ω k)
    (hZ_nonneg : ∀ᵐ ω ∂μ', ∀ k, 0 ≤ Z ω k)
    (ht : ∀ t : κ → ℕ,
      Tendsto (fun i ↦ ∫ ω, Real.exp (-∑ k, (t k : ℝ) * X i ω k) ∂(μ i)) l
        (𝓝 (∫ ω, Real.exp (-∑ k, (t k : ℝ) * Z ω k) ∂μ')))
    (g : C(UnitCube κ, ℝ)) :
    Tendsto (fun i ↦ ∫ ω, g (expNegClamp (X i ω)) ∂(μ i)) l
      (𝓝 (∫ ω, g (expNegClamp (Z ω)) ∂μ')) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (unitCubePolySubalgebra κ) (unitCubePolySubalgebra_separatesPoints κ) g g.continuous
    (ε / 3) (by positivity)
  have hpoly := tendsto_integral_poly_expNegClamp hX_meas hZ_meas hX_nonneg hZ_nonneg ht p.2
  filter_upwards [Metric.tendsto_nhds.1 hpoly (ε / 3) (by positivity)] with i hi
  have h1 := abs_integral_sub_le_of_forall_abs_sub_le
    (integrable_unitCube_comp (hX_meas i) g)
    (integrable_unitCube_comp (hX_meas i) (p : C(UnitCube κ, ℝ)))
    fun ω ↦ by rw [abs_sub_comm]; exact (hp (expNegClamp (X i ω))).le
  have h2 := abs_integral_sub_le_of_forall_abs_sub_le
    (integrable_unitCube_comp hZ_meas (p : C(UnitCube κ, ℝ)))
    (integrable_unitCube_comp hZ_meas g)
    fun ω ↦ (hp (expNegClamp (Z ω))).le
  rw [Real.dist_eq] at hi ⊢
  linarith [abs_sub_le (∫ ω, g (expNegClamp (X i ω)) ∂(μ i))
    (∫ ω, (p : C(UnitCube κ, ℝ)) (expNegClamp (X i ω)) ∂(μ i))
    (∫ ω, g (expNegClamp (Z ω)) ∂μ'),
    abs_sub_le (∫ ω, (p : C(UnitCube κ, ℝ)) (expNegClamp (X i ω)) ∂(μ i))
    (∫ ω, (p : C(UnitCube κ, ℝ)) (expNegClamp (Z ω)) ∂μ')
    (∫ ω, g (expNegClamp (Z ω)) ∂μ')]

private noncomputable def cutoffScalar (δ u : ℝ) : ℝ :=
  max 0 (min 1 (2 * u / δ - 1))

private lemma continuous_cutoffScalar (δ : ℝ) : Continuous (cutoffScalar δ) :=
  continuous_const.max (continuous_const.min (((continuous_const.mul continuous_id).div_const δ).sub
    continuous_const))

private lemma cutoffScalar_nonneg (δ u : ℝ) : 0 ≤ cutoffScalar δ u := le_max_left _ _

private lemma cutoffScalar_le_one (δ u : ℝ) : cutoffScalar δ u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma cutoffScalar_eq_zero_of_le {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ δ / 2) :
    cutoffScalar δ u = 0 := by
  have hlin : 2 * u / δ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hδ]
    linarith
  simp [cutoffScalar, min_eq_right (hlin.trans zero_le_one), hlin]

private lemma cutoffScalar_eq_one_of_le {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) :
    cutoffScalar δ u = 1 := by
  have hlin : 1 ≤ 2 * u / δ - 1 := by
    rw [le_sub_iff_add_le, show (1 + 1 : ℝ) = 2 by ring, le_div_iff₀ hδ]
    linarith
  simp [cutoffScalar, min_eq_left hlin]

private noncomputable def unitCubeCutoff {κ : Type*} [Fintype κ] (δ : ℝ) : C(UnitCube κ, ℝ) :=
  ⟨fun y ↦ ∏ k : κ, cutoffScalar δ ((y k : Set.Icc (0 : ℝ) 1) : ℝ), by
    have hcont : ∀ k : κ, Continuous (fun y : UnitCube κ ↦
        cutoffScalar δ ((y k : Set.Icc (0 : ℝ) 1) : ℝ)) := fun k ↦
      (continuous_cutoffScalar δ).comp (continuous_subtype_val.comp (continuous_apply k))
    fun_prop⟩

private lemma unitCubeCutoff_nonneg {κ : Type*} [Fintype κ] (δ : ℝ) (y : UnitCube κ) :
    0 ≤ unitCubeCutoff δ y :=
  Finset.prod_nonneg fun _ _ ↦ cutoffScalar_nonneg δ _

private lemma unitCubeCutoff_le_one {κ : Type*} [Fintype κ] (δ : ℝ) (y : UnitCube κ) :
    unitCubeCutoff δ y ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ cutoffScalar_nonneg δ _) (fun _ _ ↦ cutoffScalar_le_one δ _)

private lemma unitCubeCutoff_eq_one_of_forall_le {κ : Type*} [Fintype κ] {δ : ℝ} (hδ : 0 < δ)
    {y : UnitCube κ} (hy : ∀ k, δ ≤ ((y k : Set.Icc (0 : ℝ) 1) : ℝ)) :
    unitCubeCutoff δ y = 1 := by
  change (∏ k : κ, cutoffScalar δ ((y k : Set.Icc (0 : ℝ) 1) : ℝ)) = 1
  refine Finset.prod_eq_one fun k _ ↦ cutoffScalar_eq_one_of_le hδ (hy k)

private lemma unitCubeCutoff_eq_zero_of_exists_le {κ : Type*} [Fintype κ] {δ : ℝ} (hδ : 0 < δ)
    {y : UnitCube κ} (hy : ∃ k, ((y k : Set.Icc (0 : ℝ) 1) : ℝ) ≤ δ / 2) :
    unitCubeCutoff δ y = 0 := by
  obtain ⟨k, hk⟩ := hy
  change (∏ j : κ, cutoffScalar δ ((y j : Set.Icc (0 : ℝ) 1) : ℝ)) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ k) (cutoffScalar_eq_zero_of_le hδ hk)

private noncomputable def unitCubeLift {κ : Type*} [Fintype κ] {δ : ℝ} (hδ : 0 < δ)
    (f : (κ → ℝ) →ᵇ ℝ) : C(UnitCube κ, ℝ) :=
  ⟨fun y ↦ unitCubeCutoff δ y * f (fun k ↦ -Real.log (max ((y k : Set.Icc (0 : ℝ) 1) : ℝ) (δ / 2))),
    by
      refine (unitCubeCutoff δ).continuous.mul (f.continuous.comp ?_)
      refine continuous_pi fun k ↦ Continuous.neg ?_
      refine Real.continuousOn_log.comp_continuous ?_ fun y ↦ ?_
      · exact (continuous_subtype_val.comp (continuous_apply k)).max continuous_const
      · exact (lt_max_of_lt_right (half_pos hδ)).ne'⟩

private lemma abs_sub_unitCubeLift_le {κ : Type*} [Fintype κ] {δ : ℝ} (hδ : 0 < δ)
    (f : (κ → ℝ) →ᵇ ℝ) {x : κ → ℝ} (hx : ∀ k, 0 ≤ x k) :
    |f x - unitCubeLift hδ f (expNegClamp x)| ≤
      2 * ‖f‖ * (1 - unitCubeCutoff (2 * δ) (expNegClamp x)) := by
  by_cases hgood : ∀ k, δ ≤ Real.exp (-x k)
  · have hcut : unitCubeCutoff δ (expNegClamp x) = 1 :=
      unitCubeCutoff_eq_one_of_forall_le hδ fun k ↦ by
        rw [expNegClamp_apply_of_nonneg hx k]
        exact hgood k
    have harg : (fun k ↦ -Real.log (max ((expNegClamp x k : Set.Icc (0 : ℝ) 1) : ℝ) (δ / 2))) =
        x := by
      ext k
      rw [expNegClamp_apply_of_nonneg hx k,
        max_eq_left ((half_le_self hδ.le).trans (hgood k)), Real.log_exp, neg_neg]
    have hlift : unitCubeLift hδ f (expNegClamp x) = f x := by
      change unitCubeCutoff δ (expNegClamp x) * f _ = f x
      rw [hcut, one_mul, harg]
    rw [hlift, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg two_pos.le (norm_nonneg f))
      (sub_nonneg.mpr (unitCubeCutoff_le_one (2 * δ) _))
  · push Not at hgood
    have hzero : unitCubeCutoff (2 * δ) (expNegClamp x) = 0 := by
      refine unitCubeCutoff_eq_zero_of_exists_le (by positivity) ?_
      obtain ⟨k, hk⟩ := hgood
      refine ⟨k, ?_⟩
      rw [expNegClamp_apply_of_nonneg hx k]
      linarith
    rw [hzero, sub_zero, mul_one]
    have hfx : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
    have hcut_nonneg : 0 ≤ unitCubeCutoff δ (expNegClamp x) := unitCubeCutoff_nonneg δ _
    have hcut_le : unitCubeCutoff δ (expNegClamp x) ≤ 1 := unitCubeCutoff_le_one δ _
    have hflift : |unitCubeLift hδ f (expNegClamp x)| ≤ ‖f‖ := by
      change |unitCubeCutoff δ (expNegClamp x) * f _| ≤ ‖f‖
      rw [abs_mul, abs_of_nonneg hcut_nonneg]
      calc unitCubeCutoff δ (expNegClamp x) * |f _|
          ≤ 1 * ‖f‖ := mul_le_mul hcut_le (f.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _
    calc |f x - unitCubeLift hδ f (expNegClamp x)|
        ≤ |f x| + |unitCubeLift hδ f (expNegClamp x)| := abs_sub _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add hfx hflift
      _ = 2 * ‖f‖ := by ring

private lemma abs_integral_sub_unitCubeLift_le {Ω κ : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (f : (κ → ℝ) →ᵇ ℝ) {Y : Ω → κ → ℝ}
    (hY_meas : AEMeasurable Y μ) (hY_nonneg : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ Y ω k) :
    |∫ ω, f (Y ω) ∂μ - ∫ ω, unitCubeLift hδ f (expNegClamp (Y ω)) ∂μ| ≤
      (2 * ‖f‖ + 1) * ∫ ω, (1 - unitCubeCutoff (2 * δ)) (expNegClamp (Y ω)) ∂μ := by
  let M : ℝ := 2 * ‖f‖ + 1
  let χ : C(UnitCube κ, ℝ) := 1 - unitCubeCutoff (2 * δ)
  let g : C(UnitCube κ, ℝ) := unitCubeLift hδ f
  have hint_f := integrable_bcf_comp hY_meas f
  have hint_g := integrable_unitCube_comp hY_meas g
  have hint_χ := integrable_unitCube_comp hY_meas χ
  rw [← integral_sub hint_f hint_g, ← integral_const_mul, ← Real.norm_eq_abs]
  calc ‖∫ ω, (f (Y ω) - g (expNegClamp (Y ω))) ∂μ‖
      ≤ ∫ ω, ‖f (Y ω) - g (expNegClamp (Y ω))‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, M * χ (expNegClamp (Y ω)) ∂μ := by
        refine integral_mono_ae (hint_f.sub hint_g).norm (hint_χ.const_mul M) ?_
        filter_upwards [hY_nonneg] with ω hω
        rw [Real.norm_eq_abs]
        have h1 := abs_sub_unitCubeLift_le hδ f hω
        have hχ0 : 0 ≤ χ (expNegClamp (Y ω)) := sub_nonneg.mpr (unitCubeCutoff_le_one (2 * δ) _)
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hχ0)

private lemma tendsto_integral_one_sub_unitCubeCutoff {κ Ω' : Type*} [Fintype κ]
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → κ → ℝ} (hZ_meas : AEMeasurable Z μ')
    (hZ_nonneg : ∀ᵐ ω ∂μ', ∀ k, 0 ≤ Z ω k) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, (1 - unitCubeCutoff (2 * (1 / ((n : ℝ) + 2))) (expNegClamp (Z ω))) ∂μ')
      atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let F : ℕ → Ω' → ℝ := fun n ω ↦
    (1 - unitCubeCutoff (2 * δ n)) (expNegClamp (Z ω))
  suffices Tendsto (fun n ↦ ∫ ω, F n ω ∂μ') atTop (𝓝 (∫ _ : Ω', (0 : ℝ) ∂μ')) by
    simpa [F, δ] using this
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (integrable_unitCube_comp hZ_meas (1 - unitCubeCutoff (2 * δ n))).aestronglyMeasurable)
    (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact sub_le_self 1 (unitCubeCutoff_nonneg _ _)
    · exact sub_nonneg.mpr (unitCubeCutoff_le_one _ _)
  · filter_upwards [hZ_nonneg] with ω hω
    have hpos : ∀ k : κ, 0 < Real.exp (-Z ω k) := fun k ↦ Real.exp_pos _
    have hev : ∀ k : κ, ∀ᶠ n : ℕ in atTop, 2 * δ n ≤ Real.exp (-Z ω k) := by
      intro k
      have htend : Tendsto (fun n : ℕ ↦ 2 * δ n) atTop (𝓝 0) := by
        simpa [δ, div_eq_mul_inv] using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (tendsto_order.1 htend).2 _ (hpos k) |>.mono fun n hn ↦ hn.le
    rw [← eventually_all] at hev
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    change 0 = (1 - unitCubeCutoff (2 * δ n) (expNegClamp (Z ω)))
    rw [unitCubeCutoff_eq_one_of_forall_le (by positivity) fun k ↦ by
      rw [expNegClamp_apply_of_nonneg hω k]; exact hn k, sub_self]

/-- **Multivariate Feller Laplace continuity theorem**: if almost surely nonnegative random
vectors `X i : Ω i → κ → ℝ` (with `κ` finite) have Laplace transforms
`∫ ω, Real.exp (-∑ k, (t k : ℝ) * X i ω k) ∂(μ i)` converging along a filter `l` for every
integer vector `t : κ → ℕ` to the Laplace transform of an almost surely nonnegative random vector
`Z : Ω' → κ → ℝ`, then `X` converges in distribution to `Z` along `l`. -/
theorem tendstoInDistribution_of_tendsto_laplaceTransform {ι κ : Type*} [Fintype κ]
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} {X : (i : ι) → Ω i → κ → ℝ} {Z : Ω' → κ → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) (μ i)) (hZ_meas : AEMeasurable Z μ')
    (hX_nonneg : ∀ i, ∀ᵐ ω ∂(μ i), ∀ k, 0 ≤ X i ω k)
    (hZ_nonneg : ∀ᵐ ω ∂μ', ∀ k, 0 ≤ Z ω k)
    (ht : ∀ t : κ → ℕ,
      Tendsto (fun i ↦ ∫ ω, Real.exp (-∑ k, (t k : ℝ) * X i ω k) ∂(μ i)) l
        (𝓝 (∫ ω, Real.exp (-∑ k, (t k : ℝ) * Z ω k) ∂μ'))) :
    TendstoInDistribution X l Z μ μ' := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX_meas hZ_meas]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Step 1: pick a boundary cutoff `δ` so the `Z`-tail integral is below `ε / (5 * M)`.
  let M : ℝ := 2 * ‖f‖ + 1
  have hM : 0 < M := by positivity
  have htend_tail := tendsto_integral_one_sub_unitCubeCutoff hZ_meas hZ_nonneg
  have htail_ev := (Metric.tendsto_nhds.1 htend_tail (ε / (5 * M)) (by positivity)).and
    (eventually_ge_atTop 0)
  obtain ⟨n, htail_n, _⟩ := htail_ev.exists
  let δ : ℝ := 1 / ((n : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  let χ : C(UnitCube κ, ℝ) := 1 - unitCubeCutoff (2 * δ)
  let g : C(UnitCube κ, ℝ) := unitCubeLift hδ f
  have hχ_nonneg : ∀ y, 0 ≤ χ y := fun y ↦ sub_nonneg.mpr (unitCubeCutoff_le_one (2 * δ) y)
  have hχZ_small : ∫ ω, χ (expNegClamp (Z ω)) ∂μ' < ε / (5 * M) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω ↦ hχ_nonneg _)] at htail_n
    exact htail_n
  -- Step 2: pass the continuous lift `g` and cutoff `χ` through Stone–Weierstrass convergence.
  have hlim_g := tendsto_integral_continuous_expNegClamp hX_meas hZ_meas hX_nonneg hZ_nonneg ht g
  have hlim_χ := tendsto_integral_continuous_expNegClamp hX_meas hZ_meas hX_nonneg hZ_nonneg ht χ
  have h_g_ev := Metric.tendsto_nhds.1 hlim_g (ε / 5) (by positivity)
  have h_χ_ev := Metric.tendsto_nhds.1 hlim_χ (ε / (5 * M)) (by positivity)
  -- Step 3: combine the cutoff approximation error on `X i` and `Z` with the `g`-limit.
  filter_upwards [h_g_ev, h_χ_ev] with i hgi hχi
  have hbound_X := abs_integral_sub_unitCubeLift_le hδ f (hX_meas i) (hX_nonneg i)
  have hbound_Z : |∫ ω, g (expNegClamp (Z ω)) ∂μ' - ∫ ω, f (Z ω) ∂μ'| ≤
      M * ∫ ω, χ (expNegClamp (Z ω)) ∂μ' := by
    rw [abs_sub_comm]
    exact abs_integral_sub_unitCubeLift_le hδ f hZ_meas hZ_nonneg
  have hχi_abs : ∫ ω, χ (expNegClamp (X i ω)) ∂(μ i) <
      ∫ ω, χ (expNegClamp (Z ω)) ∂μ' + ε / (5 * M) := by
    rw [Real.dist_eq] at hχi
    linarith [le_abs_self (∫ ω, χ (expNegClamp (X i ω)) ∂(μ i) -
      ∫ ω, χ (expNegClamp (Z ω)) ∂μ')]
  have hM_X : M * ∫ ω, χ (expNegClamp (X i ω)) ∂(μ i) < 2 * (ε / 5) := by
    have hlt : ∫ ω, χ (expNegClamp (X i ω)) ∂(μ i) < 2 * (ε / (5 * M)) := by linarith
    calc M * ∫ ω, χ (expNegClamp (X i ω)) ∂(μ i)
        < M * (2 * (ε / (5 * M))) := mul_lt_mul_of_pos_left hlt hM
      _ = 2 * (ε / 5) := by field_simp
  have hM_Z : M * ∫ ω, χ (expNegClamp (Z ω)) ∂μ' < ε / 5 := by
    calc M * ∫ ω, χ (expNegClamp (Z ω)) ∂μ'
        < M * (ε / (5 * M)) := mul_lt_mul_of_pos_left hχZ_small hM
      _ = ε / 5 := by field_simp
  rw [Real.dist_eq] at hgi ⊢
  linarith [abs_sub_le (∫ ω, f (X i ω) ∂(μ i)) (∫ ω, g (expNegClamp (X i ω)) ∂(μ i))
    (∫ ω, f (Z ω) ∂μ'),
    abs_sub_le (∫ ω, g (expNegClamp (X i ω)) ∂(μ i)) (∫ ω, g (expNegClamp (Z ω)) ∂μ')
    (∫ ω, f (Z ω) ∂μ')]

/-- **Multivariate Feller Laplace continuity theorem (real parameters)**: convenience form taking
convergence of `∫ ω, Real.exp (-∑ k, t k * X i ω k) ∂(μ i)` for all nonnegative real parameter
vectors `t : κ → ℝ`. -/
theorem tendstoInDistribution_of_tendsto_laplaceTransform_real {ι κ : Type*} [Fintype κ]
    {Ω : ι → Type*} {_m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} {_m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} {X : (i : ι) → Ω i → κ → ℝ} {Z : Ω' → κ → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) (μ i)) (hZ_meas : AEMeasurable Z μ')
    (hX_nonneg : ∀ i, ∀ᵐ ω ∂(μ i), ∀ k, 0 ≤ X i ω k)
    (hZ_nonneg : ∀ᵐ ω ∂μ', ∀ k, 0 ≤ Z ω k)
    (ht : ∀ t : κ → ℝ, (∀ k, 0 ≤ t k) →
      Tendsto (fun i ↦ ∫ ω, Real.exp (-∑ k, t k * X i ω k) ∂(μ i)) l
        (𝓝 (∫ ω, Real.exp (-∑ k, t k * Z ω k) ∂μ'))) :
    TendstoInDistribution X l Z μ μ' :=
  tendstoInDistribution_of_tendsto_laplaceTransform hX_meas hZ_meas hX_nonneg hZ_nonneg
    fun t ↦ ht (fun k ↦ (t k : ℝ)) fun k ↦ Nat.cast_nonneg (t k)

/-- **Univariate Feller Laplace continuity theorem**: if almost surely nonnegative real random
variables `X i : Ω i → ℝ` satisfy
`∫ ω, Real.exp (-(t * X i ω)) ∂(μ i) → ∫ ω, Real.exp (-(t * Z ω)) ∂μ'`
for all `t ≥ 0` where `Z` is almost surely nonnegative, then `X` converges in distribution to `Z`.
-/
theorem tendstoInDistribution_of_tendsto_real_laplaceTransform {ι : Type*}
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) (μ i)) (hZ_meas : AEMeasurable Z μ')
    (hX_nonneg : ∀ i, ∀ᵐ ω ∂(μ i), 0 ≤ X i ω)
    (hZ_nonneg : ∀ᵐ ω ∂μ', 0 ≤ Z ω)
    (ht : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i ↦ ∫ ω, Real.exp (-(t * X i ω)) ∂(μ i)) l
        (𝓝 (∫ ω, Real.exp (-(t * Z ω)) ∂μ'))) :
    TendstoInDistribution X l Z μ μ' := by
  let e := Homeomorph.funUnique (Fin 1) ℝ
  let X₁ : (i : ι) → Ω i → (Fin 1 → ℝ) := fun i ω ↦ e.symm (X i ω)
  let Z₁ : Ω' → (Fin 1 → ℝ) := fun ω ↦ e.symm (Z ω)
  have hX₁_meas : ∀ i, AEMeasurable (X₁ i) (μ i) := fun i ↦
    e.symm.continuous.aemeasurable.comp_aemeasurable (hX_meas i)
  have hZ₁_meas : AEMeasurable Z₁ μ' :=
    e.symm.continuous.aemeasurable.comp_aemeasurable hZ_meas
  have hX₁_nonneg : ∀ i, ∀ᵐ ω ∂(μ i), ∀ k, 0 ≤ X₁ i ω k := fun i ↦
    (hX_nonneg i).mono fun ω hω _ ↦ hω
  have hZ₁_nonneg : ∀ᵐ ω ∂μ', ∀ k, 0 ≤ Z₁ ω k :=
    hZ_nonneg.mono fun ω hω _ ↦ hω
  have ht₁ : ∀ t : Fin 1 → ℝ, (∀ k, 0 ≤ t k) →
      Tendsto (fun i ↦ ∫ ω, Real.exp (-∑ k, t k * X₁ i ω k) ∂(μ i)) l
        (𝓝 (∫ ω, Real.exp (-∑ k, t k * Z₁ ω k) ∂μ')) := by
    intro t ht_nonneg
    simpa [X₁, Z₁, e] using ht (t 0) (ht_nonneg 0)
  have hcomp := (tendstoInDistribution_of_tendsto_laplaceTransform_real hX₁_meas hZ₁_meas
    hX₁_nonneg hZ₁_nonneg ht₁).continuous_comp e.continuous
  have hX_id : (fun i ↦ (e : (Fin 1 → ℝ) → ℝ) ∘ X₁ i) = X := by
    ext i ω; simp [X₁]
  have hZ_id : (e : (Fin 1 → ℝ) → ℝ) ∘ Z₁ = Z := by
    ext ω; simp [Z₁]
  simpa [hX_id, hZ_id] using hcomp

/-- Convergence in distribution of exponential laws with positive rates converging to a positive
limit rate: `expMeasure (r i) → expMeasure r₀`. -/
theorem tendstoInDistribution_expMeasure_of_tendsto_rate {ι : Type*} {l : Filter ι}
    {r : ι → ℝ} {r₀ : ℝ} (hr_pos : ∀ i, 0 < r i) (hr₀ : 0 < r₀)
    (hr : Tendsto r l (𝓝 r₀)) :
    @TendstoInDistribution ι ℝ ℝ (fun _ ↦ ℝ) _ _ _ _ _
      (fun _ ↦ (id : ℝ → ℝ)) l (id : ℝ → ℝ)
      (fun i ↦ expMeasure (r i)) (fun i ↦ isProbabilityMeasure_expMeasure (hr_pos i))
      (expMeasure r₀) (isProbabilityMeasure_expMeasure hr₀) := by
  let _ : ∀ i, IsProbabilityMeasure (expMeasure (r i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hr_pos i)
  let _ : IsProbabilityMeasure (expMeasure r₀) := isProbabilityMeasure_expMeasure hr₀
  refine tendstoInDistribution_of_tendsto_real_laplaceTransform
    (fun _ ↦ aemeasurable_id) aemeasurable_id
    (fun i ↦ (TauCeti.Probability.ae_pos_expMeasure (r i)).mono fun _ hx ↦ hx.le)
    ((TauCeti.Probability.ae_pos_expMeasure r₀).mono fun _ hx ↦ hx.le)
    fun t ht ↦ ?_
  have h_eq : ∀ {s : ℝ}, 0 < s →
      ∫ ω, Real.exp (-(t * ω)) ∂(expMeasure s) = s / (s + t) := by
    intro s hs
    have hmgf := TauCeti.Probability.mgf_id_expMeasure (t := -t) hs (by linarith)
    simpa [mgf, neg_mul, sub_neg_eq_add] using hmgf
  have hfun : (fun i ↦ ∫ ω, Real.exp (-(t * ω)) ∂(expMeasure (r i))) =
      fun i ↦ r i / (r i + t) := funext fun i ↦ h_eq (hr_pos i)
  dsimp only [id]
  rw [hfun, h_eq hr₀]
  have hdiv := hr.div (hr.add (tendsto_const_nhds (x := t))) (by linarith)
  simpa only [Pi.div_def] using hdiv

/-- Sharpness witness for non-tight exponential families: if positive rates `r n → 0`, then
`expMeasure (r n)` fails to converge in distribution to any real-valued random variable `Z` on any
probability space. -/
theorem not_tendstoInDistribution_expMeasure_tendsto_zero
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0)) (Z : Ω' → ℝ) :
    ¬ @TendstoInDistribution ℕ ℝ Ω' (fun _ ↦ ℝ) _ _ _ _ _
      (fun _ ↦ (id : ℝ → ℝ)) atTop Z
      (fun n ↦ expMeasure (r n)) (fun n ↦ isProbabilityMeasure_expMeasure (hr_pos n))
      μ' _ := by
  let _ : ∀ n, IsProbabilityMeasure (expMeasure (r n)) := fun n ↦
    isProbabilityMeasure_expMeasure (hr_pos n)
  intro htend
  let φ : ℝ →ᵇ ℝ :=
    ⟨⟨fun x ↦ Real.exp (-max 0 x),
      Real.continuous_exp.comp (continuous_const.max continuous_id).neg⟩,
      1, fun x y ↦ by
        rw [Real.dist_eq]
        have hx0 : 0 ≤ Real.exp (-max 0 x) := (Real.exp_pos _).le
        have hx1 : Real.exp (-max 0 x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left 0 x))
        have hy0 : 0 ≤ Real.exp (-max 0 y) := (Real.exp_pos _).le
        have hy1 : Real.exp (-max 0 y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left 0 y))
        rw [abs_le]
        constructor <;> linarith⟩
  have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    htend.forall_aemeasurable htend.aemeasurable_limit).mp htend φ
  have hval : ∀ n, ∫ x : ℝ, φ x ∂(expMeasure (r n)) = r n / (r n + 1) := by
    intro n
    have h1 : (∫ x : ℝ, φ x ∂(expMeasure (r n))) =
        ∫ x : ℝ, Real.exp ((-1) * x) ∂(expMeasure (r n)) := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure (r n)] with x hx
      simp [φ, max_eq_right hx.le]
    have hmgf := TauCeti.Probability.mgf_id_expMeasure (t := -1) (hr_pos n) (by linarith [hr_pos n])
    rw [h1]
    simpa [mgf, sub_neg_eq_add] using hmgf
  have hzero_lim : Tendsto (fun n ↦ ∫ x : ℝ, φ x ∂(expMeasure (r n))) atTop (𝓝 0) := by
    have hfun : (fun n ↦ ∫ x : ℝ, φ x ∂(expMeasure (r n))) = fun n ↦ r n / (r n + 1) :=
      funext hval
    rw [hfun]
    have hdiv := hr₀.div (hr₀.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    simpa [Pi.div_def] using hdiv
  have hint_zero : ∫ ω, φ (Z ω) ∂μ' = 0 := tendsto_nhds_unique hlim hzero_lim
  have hφ_int : Integrable (fun ω ↦ φ (Z ω)) μ' :=
    integrable_bcf_comp htend.aemeasurable_limit φ
  have hae : (fun ω ↦ φ (Z ω)) =ᵐ[μ'] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ (Real.exp_pos _).le) hφ_int).mp hint_zero
  obtain ⟨ω, hω⟩ := hae.exists
  exact (Real.exp_pos _).ne' hω

end MultivariateLaplaceWeakConvergence

end PaperLib.ProbabilityTheory
