module

public import PaperLib.Probability.Concentration.BoundedDifferences

import PaperLib.Probability.Moments.SubGaussianMoments
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Subset Coordinate-Expectation Operators on Finite Product Probability Spaces

This module defines the subset coordinate-expectation operator `ProbabilityTheory.subsetCoordExp`
on finite product spaces `Fin N → α` and establishes its algebraic, measurability,
integrability, Fubini-composition, coordinate-independence, bounded-differences preservation, and
sub-Gaussian $L^q$ ($q > 0$) fluctuation bounds.

## Main declarations

* `ProbabilityTheory.subsetCoordExp`, `ProbabilityTheory.subsetCoordExp_def`,
  `ProbabilityTheory.subsetCoordExp_empty`, `ProbabilityTheory.subsetCoordExp_const`,
  `ProbabilityTheory.subsetCoordExp_mono`, `ProbabilityTheory.subsetCoordExp_mono_abs_le`,
  `ProbabilityTheory.abs_subsetCoordExp_le_const`, `ProbabilityTheory.subsetCoordExp_add`,
  `ProbabilityTheory.subsetCoordExp_sub`, `ProbabilityTheory.subsetCoordExp_const_mul`,
  `ProbabilityTheory.stronglyMeasurable_subsetCoordExp`,
  `ProbabilityTheory.measurable_subsetCoordExp`, `ProbabilityTheory.integrable_subsetCoordExp`,
  `ProbabilityTheory.integral_subsetCoordExp`, `ProbabilityTheory.subsetCoordExp_union`,
  `ProbabilityTheory.subsetCoordExp_eq_of_agrees_outside`,
  `ProbabilityTheory.subsetCoordExp_update_mem`,
  `ProbabilityTheory.subsetCoordExp_eq_self_of_indep`,
  `ProbabilityTheory.subsetCoordExp_indep_of_indep`,
  `ProbabilityTheory.subsetCoordExp_integral_update_eq_zero`,
  `ProbabilityTheory.HasBoundedDifferences.subsetCoordExp`,
  `ProbabilityTheory.subsetCoordExp_sub_le_subgaussian_lp`,
  `ProbabilityTheory.rpow_integral_abs_sub_subsetCoordExp_le`.
* `ProbabilityTheory.exists_nontrivial_subsetCoordExp_witness`: non-vacuity witness on
  `Fin 3 → Bool`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Set Real
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Splice Helpers and Measure Preservation -/

section SubsetCoordExp

private def subsetSplice {N : ℕ} {α : Type*} (S : Finset (Fin N)) (y : S → α)
    (x : Fin N → α) : Fin N → α :=
  fun j ↦ if hj : j ∈ S then y ⟨j, hj⟩ else x j

private lemma subsetSplice_apply_mem {N : ℕ} {α : Type*} {S : Finset (Fin N)} (y : S → α)
    (x : Fin N → α) {j : Fin N} (hj : j ∈ S) :
    subsetSplice S y x j = y ⟨j, hj⟩ := by
  simp [subsetSplice, hj]

private lemma subsetSplice_apply_notMem {N : ℕ} {α : Type*} {S : Finset (Fin N)} (y : S → α)
    (x : Fin N → α) {j : Fin N} (hj : j ∉ S) :
    subsetSplice S y x j = x j := by
  simp [subsetSplice, hj]

private lemma measurable_subsetSplice {N : ℕ} {α : Type*} [MeasurableSpace α]
    (S : Finset (Fin N)) :
    Measurable (fun p : (S → α) × (Fin N → α) ↦ subsetSplice S p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j ∈ S
  · simpa [subsetSplice, hj, Function.comp_def] using
      (measurable_pi_apply (⟨j, hj⟩ : S)).comp measurable_fst
  · simpa [subsetSplice, hj, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_snd

private lemma measurable_subsetSplice_left {N : ℕ} {α : Type*} [MeasurableSpace α]
    (S : Finset (Fin N)) (x : Fin N → α) :
    Measurable (fun y : S → α ↦ subsetSplice S y x) :=
  (measurable_subsetSplice S).comp (measurable_id.prodMk measurable_const)

private lemma integrable_comp_subsetSplice {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f : (Fin N → α) → ℝ}
    {M : ℝ} (hf : Measurable f) (hfM : ∀ z, |f z| ≤ M) (x : Fin N → α) :
    Integrable (fun y : S → α ↦ f (subsetSplice S y x)) (Measure.pi fun _ : S ↦ μ) :=
  (integrable_const M).mono' (hf.comp (measurable_subsetSplice_left S x)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hfM (subsetSplice S y x))

private lemma measurePreserving_subsetSplice {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (S : Finset (Fin N)) :
    MeasurePreserving (fun p : (S → α) × (Fin N → α) ↦ subsetSplice S p.1 p.2)
      ((Measure.pi fun _ : S ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ))
      (Measure.pi fun _ : Fin N ↦ μ) := by
  refine ⟨measurable_subsetSplice S, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_subsetSplice S) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (S → α) × (Fin N → α) ↦ subsetSplice S p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j : S ↦ s j.1) ×ˢ
        Set.univ.pi (fun j : Fin N ↦ if j ∈ S then Set.univ else s j) := by
    ext ⟨y, x⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hy, hx⟩ j ↦ ?_⟩
    · simpa [subsetSplice_apply_mem y x j.2] using h j.1
    · by_cases hj : j ∈ S
      · simp [hj]
      · simpa [hj, subsetSplice_apply_notMem y x hj] using h j
    · by_cases hj : j ∈ S
      · simpa [subsetSplice_apply_mem y x hj] using hy ⟨j, hj⟩
      · simpa [hj, subsetSplice_apply_notMem y x hj] using hx j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hprodS : (∏ j : S, μ (s j.1)) = ∏ j ∈ S, μ (s j) := by
    rw [← Finset.prod_coe_sort S (fun j ↦ μ (s j))]
  have hprodC : (∏ j : Fin N, μ (if j ∈ S then Set.univ else s j)) =
      ∏ j ∈ Finset.univ \ S, μ (s j) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have h1 : (∏ j ∈ S, μ (if j ∈ S then Set.univ else s j)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [hj]
    have h2 : (∏ j ∈ Finset.univ \ S, μ (if j ∈ S then Set.univ else s j)) =
        ∏ j ∈ Finset.univ \ S, μ (s j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [(Finset.mem_sdiff.mp hj).2]
    rw [h2, h1, mul_one]
  rw [hprodS, hprodC, mul_comm, Finset.prod_sdiff (Finset.subset_univ S)]

/-! ### 2. Definition and Basic API of `subsetCoordExp` -/

/-- Subset coordinate-expectation operator on `Fin N → α`: integrates `f` over the coordinates
in `S : Finset (Fin N)` against the product law `Measure.pi (fun _ : S ↦ μ)`, holding all
coordinates outside `S` fixed at `x`. -/
def subsetCoordExp {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Finset (Fin N)) (f : (Fin N → α) → ℝ) (x : Fin N → α) : ℝ :=
  ∫ y : S → α, f (fun j ↦ if hj : j ∈ S then y ⟨j, hj⟩ else x j)
    ∂(Measure.pi fun _ : S ↦ μ)

/-- Definitional unfolding of `ProbabilityTheory.subsetCoordExp`. -/
theorem subsetCoordExp_def {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Finset (Fin N)) (f : (Fin N → α) → ℝ) (x : Fin N → α) :
    subsetCoordExp μ S f x =
      ∫ y : S → α, f (fun j ↦ if hj : j ∈ S then y ⟨j, hj⟩ else x j)
        ∂(Measure.pi fun _ : S ↦ μ) :=
  rfl

private lemma subsetCoordExp_eq_integral_splice {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset (Fin N)) (f : (Fin N → α) → ℝ) (x : Fin N → α) :
    subsetCoordExp μ S f x =
      ∫ y : S → α, f (subsetSplice S y x) ∂(Measure.pi fun _ : S ↦ μ) :=
  rfl

/-- Integrating over the empty coordinate set `∅` leaves `f` unchanged under any probability
measure `μ`. -/
@[simp, grind =]
theorem subsetCoordExp_empty {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : (Fin N → α) → ℝ) (x : Fin N → α) :
    subsetCoordExp μ ∅ f x = f x := by
  have heq : (fun y : (∅ : Finset (Fin N)) → α ↦
      f (fun j ↦ if hj : j ∈ (∅ : Finset (Fin N)) then y ⟨j, hj⟩ else x j)) =
      fun _ ↦ f x := by
    ext y
    simp
  rw [subsetCoordExp_def, heq, integral_const, probReal_univ, one_smul]

/-- `subsetCoordExp` fixes constant functions under any probability measure `μ`. -/
@[simp]
theorem subsetCoordExp_const {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) (c : ℝ) (x : Fin N → α) :
    subsetCoordExp μ S (fun _ ↦ c) x = c := by
  simp [subsetCoordExp_def]

/-- Pointwise monotonicity of `subsetCoordExp` for bounded measurable functions. -/
theorem subsetCoordExp_mono {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f g : (Fin N → α) → ℝ}
    {M : ℝ} (hf : Measurable f) (hg : Measurable g) (hfM : ∀ z, |f z| ≤ M)
    (hgM : ∀ z, |g z| ≤ M) (hfg : ∀ z, f z ≤ g z) (x : Fin N → α) :
    subsetCoordExp μ S f x ≤ subsetCoordExp μ S g x :=
  integral_mono (integrable_comp_subsetSplice μ S hf hfM x)
    (integrable_comp_subsetSplice μ S hg hgM x) fun y ↦ hfg (subsetSplice S y x)

/-- Absolute-value domination for `subsetCoordExp`: if `|f z| ≤ g z` everywhere and `g` is
bounded measurable, then `|subsetCoordExp μ S f x| ≤ subsetCoordExp μ S g x`. -/
theorem subsetCoordExp_mono_abs_le {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f g : (Fin N → α) → ℝ}
    {M : ℝ} (hg : Measurable g) (hgM : ∀ z, |g z| ≤ M)
    (hfg : ∀ z, |f z| ≤ g z) (x : Fin N → α) :
    |subsetCoordExp μ S f x| ≤ subsetCoordExp μ S g x := by
  have hg_int := integrable_comp_subsetSplice μ S hg hgM x
  rw [subsetCoordExp_eq_integral_splice, subsetCoordExp_eq_integral_splice]
  calc
    |∫ y : S → α, f (subsetSplice S y x) ∂(Measure.pi fun _ : S ↦ μ)|
      ≤ ∫ y : S → α, |f (subsetSplice S y x)| ∂(Measure.pi fun _ : S ↦ μ) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y : S → α ↦ f (subsetSplice S y x))
    _ ≤ ∫ y : S → α, g (subsetSplice S y x) ∂(Measure.pi fun _ : S ↦ μ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hg_int
            (ae_of_all _ fun y ↦ hfg (subsetSplice S y x))

/-- Uniform bound preservation for `subsetCoordExp`: if `|f z| ≤ M` everywhere, then
`|subsetCoordExp μ S f x| ≤ M`. -/
theorem abs_subsetCoordExp_le_const {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f : (Fin N → α) → ℝ}
    {M : ℝ} (hfM : ∀ z, |f z| ≤ M) (x : Fin N → α) :
    |subsetCoordExp μ S f x| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hfM x)
  have h := subsetCoordExp_mono_abs_le μ S measurable_const
    (fun _ ↦ by simpa only [abs_of_nonneg hM] using le_rfl) hfM x
  simpa only [subsetCoordExp_const] using h

/-- Linearity (addition) of `subsetCoordExp` for bounded measurable functions. -/
theorem subsetCoordExp_add {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f g : (Fin N → α) → ℝ}
    {M : ℝ} (hf : Measurable f) (hg : Measurable g) (hfM : ∀ z, |f z| ≤ M)
    (hgM : ∀ z, |g z| ≤ M) (x : Fin N → α) :
    subsetCoordExp μ S (fun z ↦ f z + g z) x =
      subsetCoordExp μ S f x + subsetCoordExp μ S g x :=
  integral_add (integrable_comp_subsetSplice μ S hf hfM x)
    (integrable_comp_subsetSplice μ S hg hgM x)

/-- Linearity (subtraction) of `subsetCoordExp` for bounded measurable functions. -/
theorem subsetCoordExp_sub {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f g : (Fin N → α) → ℝ}
    {M : ℝ} (hf : Measurable f) (hg : Measurable g) (hfM : ∀ z, |f z| ≤ M)
    (hgM : ∀ z, |g z| ≤ M) (x : Fin N → α) :
    subsetCoordExp μ S (fun z ↦ f z - g z) x =
      subsetCoordExp μ S f x - subsetCoordExp μ S g x :=
  integral_sub (integrable_comp_subsetSplice μ S hf hfM x)
    (integrable_comp_subsetSplice μ S hg hgM x)

/-- Scalar multiplication commutes with `subsetCoordExp`. -/
@[simp]
theorem subsetCoordExp_const_mul {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Finset (Fin N)) (c : ℝ) (f : (Fin N → α) → ℝ) (x : Fin N → α) :
    subsetCoordExp μ S (fun z ↦ c * f z) x = c * subsetCoordExp μ S f x :=
  integral_const_mul c _

/-- Strong measurability of `subsetCoordExp μ S f` when `f` is strongly measurable. -/
theorem stronglyMeasurable_subsetCoordExp {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f : (Fin N → α) → ℝ}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable (subsetCoordExp μ S f) := by
  have hsm : StronglyMeasurable (Function.uncurry fun y x ↦ f (subsetSplice S y x)) :=
    hf.comp_measurable (measurable_subsetSplice S)
  exact hsm.integral_prod_left

/-- Measurability of `subsetCoordExp μ S f` when `f` is measurable. -/
theorem measurable_subsetCoordExp {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f : (Fin N → α) → ℝ} (hf : Measurable f) :
    Measurable (subsetCoordExp μ S f) :=
  (stronglyMeasurable_subsetCoordExp μ S hf.stronglyMeasurable).measurable

/-- Integrability of `subsetCoordExp μ S f` under `Measure.pi (fun _ ↦ μ)` for bounded
measurable `f`. -/
theorem integrable_subsetCoordExp {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f : (Fin N → α) → ℝ}
    {M : ℝ} (hf : Measurable f) (hfM : ∀ z, |f z| ≤ M) :
    Integrable (subsetCoordExp μ S f) (Measure.pi fun _ : Fin N ↦ μ) :=
  (integrable_const M).mono' (measurable_subsetCoordExp μ S hf).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_subsetCoordExp_le_const μ S hfM x)

/-- Expectation invariance of `subsetCoordExp` under `Measure.pi (fun _ ↦ μ)` for bounded
measurable `f`. -/
theorem integral_subsetCoordExp {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f : (Fin N → α) → ℝ}
    {M : ℝ} (hf : Measurable f) (hfM : ∀ z, |f z| ≤ M) :
    ∫ x, subsetCoordExp μ S f x ∂(Measure.pi fun _ : Fin N ↦ μ) =
      ∫ x, f x ∂(Measure.pi fun _ : Fin N ↦ μ) := by
  have hmp := measurePreserving_subsetSplice μ S
  have hf_int : Integrable f (Measure.pi fun _ : Fin N ↦ μ) :=
    (integrable_const M).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hfM x)
  have hcomp : Integrable (fun p : (S → α) × (Fin N → α) ↦ f (subsetSplice S p.1 p.2))
      ((Measure.pi fun _ : S ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)) :=
    hmp.integrable_comp_of_integrable hf_int
  calc
    ∫ x, subsetCoordExp μ S f x ∂(Measure.pi fun _ : Fin N ↦ μ)
      = ∫ x, ∫ y, f (subsetSplice S y x) ∂(Measure.pi fun _ : S ↦ μ)
          ∂(Measure.pi fun _ : Fin N ↦ μ) := rfl
    _ = ∫ p : (S → α) × (Fin N → α), f (subsetSplice S p.1 p.2)
          ∂((Measure.pi fun _ : S ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)) :=
        (integral_prod_symm _ hcomp).symm
    _ = ∫ x, f x ∂(Measure.pi fun _ : Fin N ↦ μ) := by
        conv_rhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)]

/-! ### 3. Fubini Composition, Coordinate Independence, and Sub-Gaussian $L^q$ Bounds -/

private def unionSplitEquiv {N : ℕ} {α : Type*} {S T : Finset (Fin N)}
    (hST : Disjoint S T) :
    (S → α) × (T → α) ≃ ((S ∪ T : Finset (Fin N)) → α) where
  toFun p j :=
    if hjS : j.1 ∈ S then p.1 ⟨j.1, hjS⟩
    else p.2 ⟨j.1, (Finset.mem_union.mp j.2).resolve_left hjS⟩
  invFun w :=
    (fun j ↦ w ⟨j.1, Finset.mem_union_left T j.2⟩,
      fun j ↦ w ⟨j.1, Finset.mem_union_right S j.2⟩)
  left_inv p := by
    ext j
    · simp [j.2]
    · have hjS : j.1 ∉ S := Finset.disjoint_right.mp hST j.2
      simp [hjS]
  right_inv w := by
    ext j
    by_cases hjS : j.1 ∈ S
    · simp [hjS]
    · simp [hjS]

private lemma measurable_unionSplitEquiv {N : ℕ} {α : Type*} [MeasurableSpace α]
    {S T : Finset (Fin N)} (hST : Disjoint S T) :
    Measurable (unionSplitEquiv (α := α) hST) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hjS : j.1 ∈ S
  · have : (fun p : (S → α) × (T → α) ↦ unionSplitEquiv hST p j) =
        fun p ↦ p.1 ⟨j.1, hjS⟩ := by
      ext p
      simp [unionSplitEquiv, hjS]
    rw [this]
    exact (measurable_pi_apply (⟨j.1, hjS⟩ : S)).comp measurable_fst
  · have : (fun p : (S → α) × (T → α) ↦ unionSplitEquiv hST p j) =
        fun p ↦ p.2 ⟨j.1, (Finset.mem_union.mp j.2).resolve_left hjS⟩ := by
      ext p
      simp [unionSplitEquiv, hjS]
    rw [this]
    exact (measurable_pi_apply _).comp measurable_snd

private lemma measurePreserving_unionSplitEquiv {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S T : Finset (Fin N)} (hST : Disjoint S T) :
    MeasurePreserving (unionSplitEquiv (α := α) hST)
      ((Measure.pi fun _ : S ↦ μ).prod (Measure.pi fun _ : T ↦ μ))
      (Measure.pi fun _ : (S ∪ T : Finset (Fin N)) ↦ μ) := by
  refine ⟨measurable_unionSplitEquiv hST, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_unionSplitEquiv hST) (MeasurableSet.univ_pi hs)]
  have hpre : unionSplitEquiv (α := α) hST ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j : S ↦ s ⟨j.1, Finset.mem_union_left T j.2⟩) ×ˢ
        Set.univ.pi (fun j : T ↦ s ⟨j.1, Finset.mem_union_right S j.2⟩) := by
    ext ⟨yS, yT⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hS, hT⟩ j ↦ ?_⟩
    · simpa [unionSplitEquiv, j.2] using h ⟨j.1, Finset.mem_union_left T j.2⟩
    · have hjS : j.1 ∉ S := Finset.disjoint_right.mp hST j.2
      simpa [unionSplitEquiv, hjS] using h ⟨j.1, Finset.mem_union_right S j.2⟩
    · by_cases hjS : j.1 ∈ S
      · simpa [unionSplitEquiv, hjS] using hS ⟨j.1, hjS⟩
      · simpa [unionSplitEquiv, hjS] using hT ⟨j.1, (Finset.mem_union.mp j.2).resolve_left hjS⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hST' : (∏ j : (S ∪ T : Finset (Fin N)), μ (s j)) =
      (∏ j : S, μ (s ⟨j.1, Finset.mem_union_left T j.2⟩)) *
        (∏ j : T, μ (s ⟨j.1, Finset.mem_union_right S j.2⟩)) := by
    let g : Fin N → ℝ≥0∞ := fun j ↦ if hj : j ∈ S ∪ T then μ (s ⟨j, hj⟩) else 1
    have hU : (∏ j : (S ∪ T : Finset (Fin N)), μ (s j)) = ∏ j ∈ S ∪ T, g j := by
      rw [← Finset.prod_coe_sort (S ∪ T) g]
      exact Finset.prod_congr rfl fun j _ ↦ by
        dsimp only [g]
        split_ifs with h
        · rfl
        · exact absurd j.2 h
    have hS : (∏ j : S, μ (s ⟨j.1, Finset.mem_union_left T j.2⟩)) = ∏ j ∈ S, g j := by
      rw [← Finset.prod_coe_sort S g]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [g]
    have hT : (∏ j : T, μ (s ⟨j.1, Finset.mem_union_right S j.2⟩)) = ∏ j ∈ T, g j := by
      rw [← Finset.prod_coe_sort T g]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [g]
    rw [hU, hS, hT, Finset.prod_union hST]
  exact hST'.symm

/-- Fubini composition for `subsetCoordExp`: for disjoint coordinate subsets `S` and `T` and any
bounded measurable `f`,
`subsetCoordExp μ S (subsetCoordExp μ T f) x = subsetCoordExp μ (S ∪ T) f x`. -/
theorem subsetCoordExp_union {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S T : Finset (Fin N)} (hST : Disjoint S T)
    {f : (Fin N → α) → ℝ} {M : ℝ} (hf : Measurable f) (hfM : ∀ z, |f z| ≤ M)
    (x : Fin N → α) :
    subsetCoordExp μ S (subsetCoordExp μ T f) x = subsetCoordExp μ (S ∪ T) f x := by
  have hsplice : ∀ (yS : S → α) (yT : T → α),
      subsetSplice T yT (subsetSplice S yS x) =
        subsetSplice (S ∪ T) (unionSplitEquiv hST (yS, yT)) x := by
    intro yS yT
    ext j
    by_cases hjT : j ∈ T
    · have hjS : j ∉ S := Finset.disjoint_right.mp hST hjT
      have hjST : j ∈ S ∪ T := Finset.mem_union_right S hjT
      simp [subsetSplice, hjT, hjS, hjST, unionSplitEquiv]
    · by_cases hjS : j ∈ S
      · have hjST : j ∈ S ∪ T := Finset.mem_union_left T hjS
        simp [subsetSplice, hjT, hjS, hjST, unionSplitEquiv]
      · have hjST : j ∉ S ∪ T := by simp [hjS, hjT]
        simp [subsetSplice, hjT, hjS, hjST]
  have hmp := measurePreserving_unionSplitEquiv μ hST
  have hf_meas_comp : Measurable
      (fun w : (S ∪ T : Finset (Fin N)) → α ↦ f (subsetSplice (S ∪ T) w x)) :=
    hf.comp (measurable_subsetSplice_left (S ∪ T) x)
  have hcomp_meas : Measurable
      (fun p : (S → α) × (T → α) ↦ f (subsetSplice T p.2 (subsetSplice S p.1 x))) := by
    simp_rw [hsplice]
    exact hf_meas_comp.comp (measurable_unionSplitEquiv hST)
  have hcomp_int : Integrable
      (fun p : (S → α) × (T → α) ↦ f (subsetSplice T p.2 (subsetSplice S p.1 x)))
      ((Measure.pi fun _ : S ↦ μ).prod (Measure.pi fun _ : T ↦ μ)) :=
    (integrable_const M).mono' hcomp_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        simpa only [Real.norm_eq_abs] using hfM (subsetSplice T p.2 (subsetSplice S p.1 x)))
  calc
    subsetCoordExp μ S (subsetCoordExp μ T f) x
      = ∫ yS : S → α, (∫ yT : T → α, f (subsetSplice T yT (subsetSplice S yS x))
          ∂(Measure.pi fun _ : T ↦ μ)) ∂(Measure.pi fun _ : S ↦ μ) := rfl
    _ = ∫ p : (S → α) × (T → α), f (subsetSplice T p.2 (subsetSplice S p.1 x))
          ∂((Measure.pi fun _ : S ↦ μ).prod (Measure.pi fun _ : T ↦ μ)) :=
        (integral_prod _ hcomp_int).symm
    _ = ∫ p : (S → α) × (T → α), f (subsetSplice (S ∪ T) (unionSplitEquiv hST p) x)
          ∂((Measure.pi fun _ : S ↦ μ).prod (Measure.pi fun _ : T ↦ μ)) := by
        simp_rw [hsplice]
    _ = ∫ w : (S ∪ T : Finset (Fin N)) → α, f (subsetSplice (S ∪ T) w x)
          ∂(Measure.pi fun _ : (S ∪ T : Finset (Fin N)) ↦ μ) := by
        conv_rhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hf_meas_comp.aestronglyMeasurable)]
    _ = subsetCoordExp μ (S ∪ T) f x := rfl

/-- If `x` and `x'` agree on all coordinates outside `S`, then `subsetCoordExp μ S f x` equals
`subsetCoordExp μ S f x'`. -/
theorem subsetCoordExp_eq_of_agrees_outside {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset (Fin N)) (f : (Fin N → α) → ℝ) {x x' : Fin N → α}
    (hxx' : ∀ j ∉ S, x j = x' j) :
    subsetCoordExp μ S f x = subsetCoordExp μ S f x' := by
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  congr 1
  funext j
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj, hxx' j hj]

/-- Updating a coordinate `j ∈ S` does not change `subsetCoordExp μ S f`. -/
@[simp, grind =]
theorem subsetCoordExp_update_mem {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Finset (Fin N)) (f : (Fin N → α) → ℝ) (x : Fin N → α) {j : Fin N} (hj : j ∈ S)
    (a : α) :
    subsetCoordExp μ S f (Function.update x j a) = subsetCoordExp μ S f x :=
  subsetCoordExp_eq_of_agrees_outside μ S f fun k hk ↦
    Function.update_of_ne (fun h ↦ by subst h; exact hk hj) a x

/-- If `f` ignores all coordinates in `S`, then `subsetCoordExp μ S f x = f x`. -/
theorem subsetCoordExp_eq_self_of_indep {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset (Fin N)) (f : (Fin N → α) → ℝ)
    (hindep : ∀ x x', (∀ j ∉ S, x j = x' j) → f x = f x') (x : Fin N → α) :
    subsetCoordExp μ S f x = f x := by
  have heq : ∀ y : S → α, f (subsetSplice S y x) = f x := fun y ↦
    hindep (subsetSplice S y x) x fun j hj ↦ subsetSplice_apply_notMem y x hj
  simp_rw [subsetCoordExp_eq_integral_splice, heq, integral_const, probReal_univ, one_smul]

/-- Preservation of coordinate independence: if `f` ignores coordinates in `T`, then
`subsetCoordExp μ S f` also ignores coordinates in `T`. -/
theorem subsetCoordExp_indep_of_indep {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S T : Finset (Fin N)) (f : (Fin N → α) → ℝ)
    (hindep : ∀ x x', (∀ j ∉ T, x j = x' j) → f x = f x') :
    ∀ x x', (∀ j ∉ T, x j = x' j) → subsetCoordExp μ S f x = subsetCoordExp μ S f x' := by
  intro x x' hxx'
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  refine hindep _ _ fun j hjT ↦ ?_
  by_cases hjS : j ∈ S
  · simp [hjS]
  · simp [hjS, hxx' j hjT]

/-- If `i ∉ S` and `f` has zero conditional expectation in coordinate `i` everywhere, then
`subsetCoordExp μ S f` also has zero conditional expectation in coordinate `i` everywhere. -/
theorem subsetCoordExp_integral_update_eq_zero {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f : (Fin N → α) → ℝ}
    {M : ℝ} (hf : Measurable f) (hfM : ∀ z, |f z| ≤ M) {i : Fin N} (hi : i ∉ S)
    (hmean : ∀ x, ∫ a, f (Function.update x i a) ∂μ = 0) (x : Fin N → α) :
    ∫ a, subsetCoordExp μ S f (Function.update x i a) ∂μ = 0 := by
  have hcomm : ∀ (y : S → α) (a : α),
      subsetSplice S y (Function.update x i a) = Function.update (subsetSplice S y x) i a := by
    intro y a
    ext j
    by_cases hji : j = i
    · subst hji
      simp [subsetSplice_apply_notMem y (Function.update x j a) hi]
    · rw [Function.update_of_ne hji]
      by_cases hjS : j ∈ S
      · simp [subsetSplice_apply_mem, hjS]
      · simp [subsetSplice_apply_notMem, hjS, Function.update_of_ne hji]
  have hprod_meas : Measurable
      (fun p : α × (S → α) ↦ f (subsetSplice S p.2 (Function.update x i p.1))) := by
    have hs : Measurable (fun p : α × (S → α) ↦ subsetSplice S p.2 (Function.update x i p.1)) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hjS : j ∈ S
      · simpa [subsetSplice, hjS, Function.comp_def] using
          (measurable_pi_apply (⟨j, hjS⟩ : S)).comp measurable_snd
      · by_cases hji : j = i
        · subst hji
          simpa [subsetSplice, hjS] using measurable_fst
        · simp only [subsetSplice, hjS, ↓reduceDIte, Function.update_of_ne hji]
          exact measurable_const
    exact hf.comp hs
  have hprod_int : Integrable
      (fun p : α × (S → α) ↦ f (subsetSplice S p.2 (Function.update x i p.1)))
      (μ.prod (Measure.pi fun _ : S ↦ μ)) :=
    (integrable_const M).mono' hprod_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        simpa only [Real.norm_eq_abs] using hfM (subsetSplice S p.2 (Function.update x i p.1)))
  calc
    ∫ a, subsetCoordExp μ S f (Function.update x i a) ∂μ
      = ∫ a, (∫ y : S → α, f (subsetSplice S y (Function.update x i a))
          ∂(Measure.pi fun _ : S ↦ μ)) ∂μ := rfl
    _ = ∫ y : S → α, (∫ a, f (subsetSplice S y (Function.update x i a)) ∂μ)
          ∂(Measure.pi fun _ : S ↦ μ) :=
        integral_integral_swap hprod_int
    _ = ∫ y : S → α, (∫ a, f (Function.update (subsetSplice S y x) i a) ∂μ)
          ∂(Measure.pi fun _ : S ↦ μ) := by
        simp_rw [hcomm]
    _ = ∫ _ : S → α, (0 : ℝ) ∂(Measure.pi fun _ : S ↦ μ) := by
        simp_rw [hmean]
    _ = 0 := integral_zero _ _

/-- `subsetCoordExp` preserves `HasBoundedDifferences` with the exact same coordinate constants
`c : Fin N → ℝ`. -/
theorem HasBoundedDifferences.subsetCoordExp {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f : (Fin N → α) → ℝ}
    {c : Fin N → ℝ} (hf : Measurable f) (hbd : HasBoundedDifferences f c) :
    HasBoundedDifferences (subsetCoordExp μ S f) c := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  let x₀ : Fin N → α := fun _ ↦ Classical.arbitrary α
  let M : ℝ := (∑ j, c j) + |f x₀|
  have hfM : ∀ z, |f z| ≤ M := fun z ↦ hbd.abs_le_sum_add_abs x₀ z
  rw [hasBoundedDifferences_iff]
  intro i x x' hxx'
  by_cases hiS : i ∈ S
  · have heq : ProbabilityTheory.subsetCoordExp μ S f x =
        ProbabilityTheory.subsetCoordExp μ S f x' :=
      subsetCoordExp_eq_of_agrees_outside μ S f fun j hjS ↦
        hxx' j (fun hji ↦ hjS (hji ▸ hiS))
    rw [heq, sub_self, abs_zero]
    exact hbd.nonneg i
  · rw [subsetCoordExp_eq_integral_splice, subsetCoordExp_eq_integral_splice,
      ← integral_sub (integrable_comp_subsetSplice μ S hf hfM x)
        (integrable_comp_subsetSplice μ S hf hfM x')]
    have hpt : ∀ y : S → α, |f (subsetSplice S y x) - f (subsetSplice S y x')| ≤ c i := by
      intro y
      refine hasBoundedDifferences_iff.mp hbd i (subsetSplice S y x) (subsetSplice S y x')
        fun j hj ↦ ?_
      by_cases hjS : j ∈ S
      · simp [subsetSplice_apply_mem, hjS]
      · simp [subsetSplice_apply_notMem, hjS, hxx' j hj]
    have hnorm := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : S ↦ μ)
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hpt y))
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm

/-- Slicewise sub-Gaussian $L^q$ ($q > 0$) bound for the centered fluctuation
`y ↦ f (subsetSplice S y x) - subsetCoordExp μ S f x` when `f` has bounded differences `γ` on `S`.
-/
theorem subsetCoordExp_sub_le_subgaussian_lp {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f : (Fin N → α) → ℝ}
    (hf : Measurable f) {γ : ℝ} (hγ : 0 ≤ γ)
    (hbd : ∀ j ∈ S, ∀ x y, |f x - f (Function.update x j y)| ≤ γ)
    {q : ℝ} (hq : 0 < q) (x : Fin N → α) :
    (∫ y : S → α, |f (fun j ↦ if hj : j ∈ S then y ⟨j, hj⟩ else x j) -
        subsetCoordExp μ S f x| ^ q ∂(Measure.pi fun _ : S ↦ μ)) ^ (1 / q) ≤
      (2 * Real.Gamma (q / 2 + 1)) ^ (1 / q) * Real.sqrt ((S.card : ℝ) * γ ^ 2 / 2) := by
  let g : (S → α) → ℝ := fun y ↦ f (subsetSplice S y x)
  have hg_meas : Measurable g := hf.comp (measurable_subsetSplice_left S x)
  have hg_bd : HasBoundedDifferences g (fun _ : S ↦ γ) := by
    rw [hasBoundedDifferences_iff]
    intro k y y' hyy'
    have hs : subsetSplice S y' x = Function.update (subsetSplice S y x) k.1 (y' k) := by
      ext j
      by_cases hjk : j = k.1
      · subst hjk
        simp [subsetSplice_apply_mem, k.2]
      · rw [Function.update_of_ne hjk]
        by_cases hjS : j ∈ S
        · have hne : (⟨j, hjS⟩ : S) ≠ k := fun h ↦ hjk (congrArg Subtype.val h)
          simp [subsetSplice_apply_mem, hjS, hyy' ⟨j, hjS⟩ hne]
        · simp [subsetSplice_apply_notMem, hjS]
    change |f (subsetSplice S y x) - f (subsetSplice S y' x)| ≤ γ
    rw [hs]
    exact hbd k.1 k.2 (subsetSplice S y x) (y' k)
  have hsubG := hg_bd.hasSubgaussianMGF_sub_integral (fun _ : S ↦ μ) hg_meas
  have hmom := hsubG.rpow_integral_abs_rpow_le hq
  have hvar : 2 * ((∑ _ : S, γ.toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) = (S.card : ℝ) * γ ^ 2 / 2 := by
    push_cast [Real.coe_toNNReal γ hγ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  rw [hvar] at hmom
  exact hmom

/-- Global $L^q$ ($q > 0$) bound on `|f - subsetCoordExp μ S f|` under `Measure.pi (fun _ ↦ μ)`
when `f` is bounded measurable with bounded differences `γ` on `S`. -/
theorem rpow_integral_abs_sub_subsetCoordExp_le {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (S : Finset (Fin N)) {f : (Fin N → α) → ℝ}
    {M : ℝ} (hf : Measurable f) (hfM : ∀ z, |f z| ≤ M) {γ : ℝ} (hγ : 0 ≤ γ)
    (hbd : ∀ j ∈ S, ∀ x y, |f x - f (Function.update x j y)| ≤ γ)
    {q : ℝ} (hq : 0 < q) :
    (∫ x, |f x - subsetCoordExp μ S f x| ^ q ∂(Measure.pi fun _ : Fin N ↦ μ)) ^ (1 / q) ≤
      (2 * Real.Gamma (q / 2 + 1)) ^ (1 / q) * Real.sqrt ((S.card : ℝ) * γ ^ 2 / 2) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  let x₀ : Fin N → α := fun _ ↦ Classical.arbitrary α
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM x₀)
  let F : (Fin N → α) → ℝ := fun z ↦ |f z - subsetCoordExp μ S f z| ^ q
  have hF_meas : Measurable F :=
    (continuous_abs.measurable.comp (hf.sub (measurable_subsetCoordExp μ S hf))).pow_const q
  have hF_bdd : ∀ z, |F z| ≤ (2 * M) ^ q := fun z ↦ by
    have hdiff : |f z - subsetCoordExp μ S f z| ≤ 2 * M := by
      have h1 := hfM z
      have h2 := abs_subsetCoordExp_le_const μ S hfM z
      linarith [abs_sub (f z) (subsetCoordExp μ S f z)]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _) hdiff hq.le
  have hF_int : Integrable F (Measure.pi fun _ : Fin N ↦ μ) :=
    (integrable_const ((2 * M) ^ q)).mono' hF_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs] using hF_bdd z)
  have hmp := measurePreserving_subsetSplice μ S
  have hcomp_int : Integrable (fun p : (S → α) × (Fin N → α) ↦ F (subsetSplice S p.1 p.2))
      ((Measure.pi fun _ : S ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)) :=
    hmp.integrable_comp_of_integrable hF_int
  let B : ℝ := (2 * Real.Gamma (q / 2 + 1)) ^ (1 / q) * Real.sqrt ((S.card : ℝ) * γ ^ 2 / 2)
  have hB : 0 ≤ B := by positivity
  have hslice_le : ∀ x : Fin N → α,
      ∫ y : S → α, F (subsetSplice S y x) ∂(Measure.pi fun _ : S ↦ μ) ≤ B ^ q := fun x ↦ by
    have hs_eq : ∀ y : S → α,
        subsetCoordExp μ S f (subsetSplice S y x) = subsetCoordExp μ S f x := fun y ↦
      subsetCoordExp_eq_of_agrees_outside μ S f fun j hj ↦ subsetSplice_apply_notMem y x hj
    have hsub := subsetCoordExp_sub_le_subgaussian_lp μ S hf hγ hbd hq x
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) _)
      hsub hq.le
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q),
      one_div_mul_cancel hq.ne', Real.rpow_one] at hpow
    have heq_int : (∫ y : S → α, F (subsetSplice S y x) ∂(Measure.pi fun _ : S ↦ μ)) =
        ∫ y : S → α, |f (fun j ↦ if hj : j ∈ S then y ⟨j, hj⟩ else x j) -
          subsetCoordExp μ S f x| ^ q ∂(Measure.pi fun _ : S ↦ μ) := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [F, hs_eq y]
      rfl
    exact heq_int ▸ hpow
  have hint_outer : Integrable
      (fun x : Fin N → α ↦ ∫ y : S → α, F (subsetSplice S y x) ∂(Measure.pi fun _ : S ↦ μ))
      (Measure.pi fun _ : Fin N ↦ μ) :=
    hcomp_int.integral_prod_right
  have hint_le : ∫ x, F x ∂(Measure.pi fun _ : Fin N ↦ μ) ≤ B ^ q := by
    calc
      ∫ x, F x ∂(Measure.pi fun _ : Fin N ↦ μ)
        = ∫ p : (S → α) × (Fin N → α), F (subsetSplice S p.1 p.2)
            ∂((Measure.pi fun _ : S ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)) := by
          conv_lhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
            (by rw [hmp.map_eq]; exact hF_meas.aestronglyMeasurable)]
      _ = ∫ x, (∫ y : S → α, F (subsetSplice S y x) ∂(Measure.pi fun _ : S ↦ μ))
            ∂(Measure.pi fun _ : Fin N ↦ μ) :=
          integral_prod_symm _ hcomp_int
      _ ≤ ∫ _ : Fin N → α, B ^ q ∂(Measure.pi fun _ : Fin N ↦ μ) :=
          integral_mono hint_outer (integrable_const _) hslice_le
      _ = B ^ q := by simp
  have hres := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
    hint_le (by positivity : 0 ≤ 1 / q)
  rw [← Real.rpow_mul hB, mul_one_div_cancel hq.ne', Real.rpow_one] at hres
  exact hres

end SubsetCoordExp

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance instIsProbabilityMeasureFairBoolMeasure :
    IsProbabilityMeasure fairBoolMeasure :=
  inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false _))

private lemma integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [fairBoolMeasure, integral_bernoulliMeasure]
  norm_num

/-- Non-vacuity witness on `Fin 3 → Bool` with fair Bernoulli coordinates: for `S = {0, 1}`,
`T = {2}`, and `f x = ind (x 0) * ind (x 1) + ind (x 2)`, the Fubini identity
`subsetCoordExp μ S (subsetCoordExp μ T f) x = subsetCoordExp μ (S ∪ T) f x = 3 / 4` holds while
`f` depends nontrivially on all coordinates. -/
theorem exists_nontrivial_subsetCoordExp_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (f : (Fin 3 → Bool) → ℝ)
      (S T : Finset (Fin 3)), Disjoint S T ∧ Measurable f ∧
        (∃ x x', f x ≠ f x') ∧
        ∀ x, subsetCoordExp μ S (subsetCoordExp μ T f) x = subsetCoordExp μ (S ∪ T) f x ∧
          subsetCoordExp μ (S ∪ T) f x = 3 / 4 := by
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  let f : (Fin 3 → Bool) → ℝ := fun x ↦ ind (x 0) * ind (x 1) + ind (x 2)
  let S : Finset (Fin 3) := {0, 1}
  let T : Finset (Fin 3) := {2}
  have hST : Disjoint S T := by decide
  have hf : Measurable f := measurable_of_finite f
  have hbdd : ∀ z, |f z| ≤ 2 := fun z ↦ by
    cases h0 : z 0 <;> cases h1 : z 1 <;> cases h2 : z 2 <;>
      norm_num [f, ind, h0, h1, h2]
  have hne : ∃ x x' : Fin 3 → Bool, f x ≠ f x' :=
    ⟨fun _ ↦ true, fun _ ↦ false, by simp [f, ind]⟩
  refine ⟨fairBoolMeasure, inferInstance, f, S, T, hST, hf, hne, fun x ↦ ?_⟩
  have hfunion := subsetCoordExp_union fairBoolMeasure hST hf hbdd x
  have huniv : S ∪ T = Finset.univ := by decide
  have hval : subsetCoordExp fairBoolMeasure (S ∪ T) f x = 3 / 4 := by
    rw [huniv]
    let μPi : Measure (Fin 3 → Bool) := Measure.pi fun _ : Fin 3 ↦ fairBoolMeasure
    have heq : subsetCoordExp fairBoolMeasure Finset.univ f x =
        ∫ z : Fin 3 → Bool, f z ∂μPi := by
      let U : Finset (Fin 3) := Finset.univ
      let e : Fin 3 ≃ U :=
        ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, fun j ↦ j.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let φ := MeasurableEquiv.piCongrLeft (fun _ : U ↦ Bool) e
      have hmp : MeasurePreserving φ μPi (Measure.pi fun _ : U ↦ fairBoolMeasure) :=
        measurePreserving_piCongrLeft (fun _ : U ↦ fairBoolMeasure) e
      change (∫ y : U → Bool, f (fun j ↦ if hj : j ∈ U then y ⟨j, hj⟩ else x j)
          ∂(Measure.pi fun _ : U ↦ fairBoolMeasure)) = ∫ z : Fin 3 → Bool, f z ∂μPi
      conv_lhs =>
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact (measurable_of_finite _).aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      congr 1
    have hprod : ∫ z : Fin 3 → Bool, f z ∂μPi = 3 / 4 := by
      have hindep : ∀ i : Fin 3, ∫ z : Fin 3 → Bool, ind (z i) ∂μPi = 1 / 2 := fun i ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin 3 ↦ fairBoolMeasure) i
        have heq_eval : ∫ z : Fin 3 → Bool, ind (Function.eval i z) ∂μPi =
            ∫ b : Bool, ind b ∂fairBoolMeasure := by
          conv_rhs =>
            rw [← hmp.map_eq]
          exact (integral_map hmp.measurable.aemeasurable
            (by rw [hmp.map_eq]; exact (measurable_of_finite _).aestronglyMeasurable)).symm
        rw [heq_eval, integral_fairBoolMeasure]
        norm_num [ind]
      have h01 : ∫ z : Fin 3 → Bool, ind (z 0) * ind (z 1) ∂μPi = 1 / 4 := by
        have hpi := (iIndepFun_pi (μ := fun _ : Fin 3 ↦ fairBoolMeasure)
          (X := fun _ b ↦ b) (fun _ ↦ aemeasurable_id)).comp
          (fun _ b ↦ ind b) (fun _ ↦ measurable_of_finite _)
        have hmul := IndepFun.integral_fun_mul_eq_mul_integral
          (hpi.indepFun (by decide : (0 : Fin 3) ≠ 1))
          (measurable_of_finite _).aestronglyMeasurable
          (measurable_of_finite _).aestronglyMeasurable
        change ∫ z : Fin 3 → Bool, ind (z 0) * ind (z 1) ∂μPi =
          (∫ z : Fin 3 → Bool, ind (z 0) ∂μPi) * (∫ z : Fin 3 → Bool, ind (z 1) ∂μPi) at hmul
        rw [hmul, hindep 0, hindep 1]
        norm_num
      rw [show f = fun z ↦ ind (z 0) * ind (z 1) + ind (z 2) from rfl,
        integral_add Integrable.of_finite Integrable.of_finite, h01, hindep 2]
      norm_num
    exact heq.trans hprod
  exact ⟨hfunion, hval⟩

end Witnesses

end ProbabilityTheory
