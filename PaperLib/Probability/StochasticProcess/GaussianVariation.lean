module

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Cambanis–Rajput Zero–One Law, Extended-Seminorm Fernique Integrability, and Gaussian Variation

This module develops rotation-invariance, integrability, variation, and weak convergence theory
for centered Gaussian stochastic processes:

1. **Product Rotation and the Cambanis–Rajput Zero–One Law**:
   `ProbabilityTheory.prodRotation` on any real vector space `E × E`, measurability
   (`ProbabilityTheory.measurable_prodRotation`), rotation invariance of the path law of any
   countable-index centered Gaussian process
   (`ProbabilityTheory.IsGaussianProcess.map_prodRotation_map_eq_self`), and the Cambanis–Rajput
   zero–one law (`ProbabilityTheory.cambanis_rajput_zero_one_law`) asserting `μ S = 0 ∨ μ S = 1`
   for every measurable linear subspace `S : Submodule ℝ E`.
2. **Extended-Seminorm Fernique Integrability**:
   for any measurable extended-real seminorm `N : E → ℝ≥0∞` (possibly taking the value `⊤`), the
   rotation band inequality
   (`ProbabilityTheory.measure_le_mul_measure_gt_le_of_map_prodRotation_eq_self`),
   exponential-square integrability under `N < ⊤` almost surely
   (`ProbabilityTheory.exists_lintegral_exp_sq_lt_top_of_map_prodRotation_eq_self`), and finite
   first-moment integrability (`ProbabilityTheory.lintegral_lt_top_of_map_prodRotation_eq_self`).
3. **Infinite Total Variation Criterion on `[0, 1]`**:
   without any path-continuity hypothesis, if the expected variation along discrete grids on
   `[0, 1]` diverges—either in `L¹` increment norm
   (`ProbabilityTheory.ae_eVariationOn_ratIcc_eq_top_of_isGaussianProcess`,
   `ProbabilityTheory.ae_eVariationOn_eq_top_of_isGaussianProcess`) or in `L²` standard-deviation
   form (`ProbabilityTheory.ae_eVariationOn_ratIcc_eq_top_of_isGaussianProcess_variance`,
   `ProbabilityTheory.ae_eVariationOn_eq_top_of_isGaussianProcess_variance`)—then almost every
   sample path has infinite total variation on `[0, 1] ∩ ℚ` and on `[0, 1]`.
4. **Weak Convergence of Finite-Dimensional Gaussian Marginals**:
   `ProbabilityTheory.tendsto_gaussianProjectiveFamily` proves convergence in `ProbabilityMeasure`
   along an arbitrary filter `l : Filter ι` from pointwise convergence of mean and covariance
   kernels via `L²`-moment tightness and characteristic functions.
5. **Applications to Brownian Motion and Bounded-Variation Processes**:
   infinite total variation on `[0, 1]` for canonical pre-Brownian motion on `ℝ≥0 → ℝ`
   (`ProbabilityTheory.ae_eVariationOn_eq_top_brownian_canonicalLaw`), contrasted with a centered
   continuous Gaussian process having bounded variation on `[0, 1]`
   (`ProbabilityTheory.exists_nontrivial_gaussian_boundedVariationOn`).

## Main declarations

* `ProbabilityTheory.prodRotation`, `ProbabilityTheory.prodRotation_def`,
  `ProbabilityTheory.prodRotation_apply`, `ProbabilityTheory.measurable_prodRotation`,
  `ProbabilityTheory.IsGaussianProcess.map_prodRotation_map_eq_self`,
  `ProbabilityTheory.cambanis_rajput_zero_one_law`.
* `ProbabilityTheory.measure_le_mul_measure_gt_le_of_map_prodRotation_eq_self`,
  `ProbabilityTheory.exists_lintegral_exp_sq_lt_top_of_map_prodRotation_eq_self`,
  `ProbabilityTheory.lintegral_lt_top_of_map_prodRotation_eq_self`.
* `ProbabilityTheory.ae_eVariationOn_ratIcc_eq_top_of_isGaussianProcess`,
  `ProbabilityTheory.ae_eVariationOn_eq_top_of_isGaussianProcess`,
  `ProbabilityTheory.ae_eVariationOn_ratIcc_eq_top_of_isGaussianProcess_variance`,
  `ProbabilityTheory.ae_eVariationOn_eq_top_of_isGaussianProcess_variance`.
* `ProbabilityTheory.tendsto_gaussianProjectiveFamily`.
* `ProbabilityTheory.ae_eVariationOn_eq_top_brownian_canonicalLaw`,
  `ProbabilityTheory.exists_nontrivial_gaussian_boundedVariationOn`.
-/

public section

open BoundedContinuousFunction Filter Finset Function Matrix MeasureTheory ProbabilityTheory Set
open WithLp
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Product Rotation and Cambanis–Rajput Zero–One Law -/

section ProductRotation

/-- Planar rotation by angle `θ` on `E × E` for any real vector space `E`:
`prodRotation E θ (x, y) = (cos θ • x + sin θ • y, -sin θ • x + cos θ • y)`. -/
@[expose]
noncomputable def prodRotation (E : Type*) [AddCommGroup E] [Module ℝ E] (θ : ℝ) (p : E × E) :
    E × E :=
  (Real.cos θ • p.1 + Real.sin θ • p.2, -Real.sin θ • p.1 + Real.cos θ • p.2)

/-- Definitional expansion of `prodRotation`. -/
theorem prodRotation_def (E : Type*) [AddCommGroup E] [Module ℝ E] (θ : ℝ) :
    prodRotation E θ = fun p : E × E ↦
      (Real.cos θ • p.1 + Real.sin θ • p.2, -Real.sin θ • p.1 + Real.cos θ • p.2) := rfl

/-- Evaluation of `prodRotation` on a pair `p : E × E`. -/
@[simp, grind =]
theorem prodRotation_apply (E : Type*) [AddCommGroup E] [Module ℝ E] (θ : ℝ) (p : E × E) :
    prodRotation E θ p =
      (Real.cos θ • p.1 + Real.sin θ • p.2, -Real.sin θ • p.1 + Real.cos θ • p.2) := rfl

/-- Measurability of `prodRotation E θ` under measurable vector addition and scalar
multiplication. -/
theorem measurable_prodRotation (E : Type*) [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSMul ℝ E] (θ : ℝ) :
    Measurable (prodRotation E θ) := by
  have h1 : Measurable fun p : E × E ↦ Real.cos θ • p.1 + Real.sin θ • p.2 :=
    ((measurable_const_smul (Real.cos θ)).comp measurable_fst).add
      ((measurable_const_smul (Real.sin θ)).comp measurable_snd)
  have h2 : Measurable fun p : E × E ↦ -Real.sin θ • p.1 + Real.cos θ • p.2 :=
    ((measurable_const_smul (-Real.sin θ)).comp measurable_fst).add
      ((measurable_const_smul (Real.cos θ)).comp measurable_snd)
  exact h1.prodMk h2

/-- **Path-law rotation invariance for countable-index centered Gaussian processes**: if
`X : D → Ω → ℝ` (`[Countable D]`) is a centered Gaussian process on `(Ω, P)`, then the product
of its path-space law `μ := P.map (fun ω d ↦ X d ω)` with itself is invariant under
`prodRotation (D → ℝ) θ` for every angle `θ : ℝ`. -/
theorem IsGaussianProcess.map_prodRotation_map_eq_self
    {D Ω : Type*} [Countable D] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : D → Ω → ℝ} (hX : IsGaussianProcess X P) (hm : ∀ d, ∫ ω, X d ω ∂P = 0)
    (θ : ℝ) :
    ((P.map (fun ω d ↦ X d ω)).prod (P.map (fun ω d ↦ X d ω))).map
        (prodRotation (D → ℝ) θ) =
      (P.map (fun ω d ↦ X d ω)).prod (P.map (fun ω d ↦ X d ω)) := by
  classical
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Φ : Ω → D → ℝ := fun ω d ↦ X d ω
  have hΦ_ae : AEMeasurable Φ P := AEMeasurable.of_eval hX.aemeasurable
  let μ : Measure (D → ℝ) := P.map Φ
  have h_gen :
      MeasurableSpace.generateFrom
          (image2 (· ×ˢ ·) (measurableCylinders (fun _ : D ↦ ℝ))
            (measurableCylinders (fun _ : D ↦ ℝ))) =
        (inferInstance : MeasurableSpace ((D → ℝ) × (D → ℝ))) :=
    generateFrom_eq_prod generateFrom_measurableCylinders generateFrom_measurableCylinders
      ⟨fun _ ↦ Set.univ, fun _ ↦ univ_mem_measurableCylinders _, iUnion_const _⟩
      ⟨fun _ ↦ Set.univ, fun _ ↦ univ_mem_measurableCylinders _, iUnion_const _⟩
  have h_pi :
      IsPiSystem (image2 (· ×ˢ ·) (measurableCylinders (fun _ : D ↦ ℝ))
        (measurableCylinders (fun _ : D ↦ ℝ))) :=
    isPiSystem_measurableCylinders.prod isPiSystem_measurableCylinders
  refine ext_of_generate_finite _ h_gen.symm h_pi (fun s hs ↦ ?_) ?_
  · rcases hs with ⟨A, hA, B, hB, rfl⟩
    obtain ⟨I₁, S₁, hS₁, rfl⟩ := (mem_measurableCylinders A).mp hA
    obtain ⟨I₂, S₂, hS₂, rfl⟩ := (mem_measurableCylinders B).mp hB
    let I : Finset D := I₁ ∪ I₂
    let S₁' : Set (I → ℝ) :=
      @Finset.restrict₂ D (fun _ ↦ ℝ) I₁ I Finset.subset_union_left ⁻¹' S₁
    let S₂' : Set (I → ℝ) :=
      @Finset.restrict₂ D (fun _ ↦ ℝ) I₂ I Finset.subset_union_right ⁻¹' S₂
    have hS₁' : MeasurableSet S₁' := hS₁.preimage (Finset.measurable_restrict₂ _)
    have hS₂' : MeasurableSet S₂' := hS₂.preimage (Finset.measurable_restrict₂ _)
    have hA_eq : cylinder (α := fun _ : D ↦ ℝ) I₁ S₁ = cylinder (α := fun _ : D ↦ ℝ) I S₁' :=
      cylinder_eq_cylinder_union (α := fun _ : D ↦ ℝ) I₁ S₁ I₂
    have hB_eq : cylinder (α := fun _ : D ↦ ℝ) I₂ S₂ = cylinder (α := fun _ : D ↦ ℝ) I S₂' := by
      ext p
      simp only [cylinder, Set.mem_preimage, S₂']
      rfl
    rw [hA_eq, hB_eq]
    let proj : (D → ℝ) × (D → ℝ) → (I → ℝ) × (I → ℝ) := Prod.map I.restrict I.restrict
    have hproj_meas : Measurable proj :=
      (Finset.measurable_restrict I).prodMap (Finset.measurable_restrict I)
    have h_pre : cylinder (α := fun _ : D ↦ ℝ) I S₁' ×ˢ cylinder (α := fun _ : D ↦ ℝ) I S₂' =
        proj ⁻¹' (S₁' ×ˢ S₂') := by
      ext p; simp [proj, cylinder]
    let ν : Measure (I → ℝ) := μ.map I.restrict
    have hν_eq : ν = P.map (fun ω ↦ I.restrict (X · ω)) :=
      AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable hΦ_ae
    have hν_gauss : IsGaussian ν := by
      rw [hν_eq]; exact (hX.hasGaussianLaw I).isGaussian_map
    have h_mean_dual : ∀ L : StrongDual ℝ (I → ℝ), ν[L] = 0 := fun L ↦ by
      rw [hν_eq, integral_map]
      · have hL_eq : (fun ω ↦ L (I.restrict (X · ω))) =
            fun ω ↦ ∑ i : I, X i.1 ω * L (Pi.single i 1) := by
          ext ω
          have hx : I.restrict (X · ω) = ∑ i : I, X i.1 ω • Pi.single i (1 : ℝ) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          rw [hx, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul]
        rw [hL_eq, integral_finsetSum]
        · refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [integral_mul_const, hm i.1, zero_mul]
        · intro i _
          exact ((hX.hasGaussianLaw_eval i.1).integrable).mul_const _
      · exact (Finset.measurable_restrict I).aemeasurable.comp_aemeasurable hΦ_ae
      · exact L.continuous.aestronglyMeasurable
    have hν_rot : (ν.prod ν).map (ContinuousLinearMap.rotation θ) = ν.prod ν :=
      IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero h_mean_dual θ
    have h_comm : proj ∘ prodRotation (D → ℝ) θ =
        (ContinuousLinearMap.rotation (E := I → ℝ) θ) ∘ proj := by
      ext p i <;>
        simp [proj, prodRotation_apply, ContinuousLinearMap.rotation_apply, Finset.restrict_def]
    have h_map_prod : (μ.prod μ).map proj = ν.prod ν :=
      (Measure.map_prod_map μ μ (Finset.measurable_restrict I)
        (Finset.measurable_restrict I)).symm
    dsimp only
    rw [h_pre, ← Measure.map_apply hproj_meas (hS₁'.prod hS₂'),
      ← Measure.map_apply hproj_meas (hS₁'.prod hS₂'),
      Measure.map_map hproj_meas (measurable_prodRotation (D → ℝ) θ),
      h_comm, ← Measure.map_map (ContinuousLinearMap.rotation θ).continuous.measurable hproj_meas,
      h_map_prod, hν_rot]
  · simp [Measure.map_apply (measurable_prodRotation (D → ℝ) θ) MeasurableSet.univ]

/-- **Cambanis–Rajput Zero–One Law**: if `μ` is a probability measure on `(E, +)` whose product
`μ.prod μ` is invariant under every planar rotation `prodRotation E θ`, then every measurable
linear subspace `S : Submodule ℝ E` satisfies `μ S = 0 ∨ μ S = 1`. -/
theorem cambanis_rajput_zero_one_law
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSMul ℝ E] {μ : Measure E} [IsProbabilityMeasure μ]
    (h_rot : ∀ θ : ℝ, (μ.prod μ).map (prodRotation E θ) = μ.prod μ)
    (S : Submodule ℝ E) (hS : MeasurableSet (S : Set E)) :
    μ (S : Set E) = 0 ∨ μ (S : Set E) = 1 := by
  let θ : ℕ → ℝ := fun k ↦ Real.pi / ((k : ℝ) + 2)
  let A : ℕ → Set (E × E) := fun k ↦
    {p : E × E | Real.cos (θ k) • p.1 + Real.sin (θ k) • p.2 ∈ S}
  let B : ℕ → Set (E × E) := fun k ↦ A k \ ((S : Set E) ×ˢ (S : Set E))
  have hA_eq (k : ℕ) : A k = prodRotation E (θ k) ⁻¹' ((S : Set E) ×ˢ Set.univ) := by
    ext p; simp [A, prodRotation_apply]
  have hA_meas (k : ℕ) : MeasurableSet (A k) := by
    rw [hA_eq k]
    exact (measurable_prodRotation E (θ k)) (hS.prod MeasurableSet.univ)
  have hB_meas (k : ℕ) : MeasurableSet (B k) :=
    (hA_meas k).diff (hS.prod hS)
  have hSS_sub (k : ℕ) : (S : Set E) ×ˢ (S : Set E) ⊆ A k := fun p hp ↦
    S.add_mem (S.smul_mem _ hp.1) (S.smul_mem _ hp.2)
  have hB_disj : Pairwise (Disjoint on B) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun p hpj hpk ↦ ?_
    have hj_mem : Real.cos (θ j) • p.1 + Real.sin (θ j) • p.2 ∈ S := hpj.1
    have hk_mem : Real.cos (θ k) • p.1 + Real.sin (θ k) • p.2 ∈ S := hpk.1
    have hdiff_ne : θ k - θ j ≠ 0 := by
      intro h0
      have hjk_eq : θ k = θ j := sub_eq_zero.mp h0
      have hden : (k : ℝ) + 2 = (j : ℝ) + 2 := by
        have hk0 : (k : ℝ) + 2 ≠ 0 := by positivity
        have hj0 : (j : ℝ) + 2 ≠ 0 := by positivity
        dsimp only [θ] at hjk_eq
        rw [div_eq_div_iff hk0 hj0] at hjk_eq
        exact mul_left_cancel₀ Real.pi_ne_zero hjk_eq.symm
      exact hjk (Nat.cast_injective (by linarith : (j : ℝ) = (k : ℝ)))
    have h_abs_lt : |θ k - θ j| < Real.pi := by
      have hj_pos : 0 < θ j := div_pos Real.pi_pos (by positivity)
      have hk_pos : 0 < θ k := div_pos Real.pi_pos (by positivity)
      have hj_le : θ j ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      have hk_le : θ k ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      rw [abs_lt]
      constructor <;> linarith [Real.pi_pos]
    have hsin_ne : Real.sin (θ k - θ j) ≠ 0 := by
      rcases lt_trichotomy (θ k - θ j) 0 with hlt | heq | hgt
      · have hpos : 0 < -(θ k - θ j) := neg_pos.mpr hlt
        have hlt_pi : -(θ k - θ j) < Real.pi := by
          rw [abs_of_neg hlt] at h_abs_lt; exact h_abs_lt
        have hs := Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
        rw [Real.sin_neg] at hs
        linarith
      · exact absurd heq hdiff_ne
      · have hlt_pi : θ k - θ j < Real.pi := by
          rw [abs_of_pos hgt] at h_abs_lt; exact h_abs_lt
        exact (Real.sin_pos_of_pos_of_lt_pi hgt hlt_pi).ne'
    have h1_eq : Real.sin (θ k - θ j) • p.1 =
        Real.sin (θ k) • (Real.cos (θ j) • p.1 + Real.sin (θ j) • p.2) -
          Real.sin (θ j) • (Real.cos (θ k) • p.1 + Real.sin (θ k) • p.2) := by
      rw [Real.sin_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, sub_smul]
      abel_nf
      simp [mul_comm]
    have h2_eq : Real.sin (θ k - θ j) • p.2 =
        Real.cos (θ j) • (Real.cos (θ k) • p.1 + Real.sin (θ k) • p.2) -
          Real.cos (θ k) • (Real.cos (θ j) • p.1 + Real.sin (θ j) • p.2) := by
      rw [Real.sin_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, sub_smul]
      abel_nf
      simp [mul_comm]
      abel
    have hp1S : p.1 ∈ S := by
      have hs1 : Real.sin (θ k - θ j) • p.1 ∈ S :=
        h1_eq ▸ S.sub_mem (S.smul_mem _ hj_mem) (S.smul_mem _ hk_mem)
      simpa [smul_smul, inv_mul_cancel₀ hsin_ne] using S.smul_mem (Real.sin (θ k - θ j))⁻¹ hs1
    have hp2S : p.2 ∈ S := by
      have hs2 : Real.sin (θ k - θ j) • p.2 ∈ S :=
        h2_eq ▸ S.sub_mem (S.smul_mem _ hk_mem) (S.smul_mem _ hj_mem)
      simpa [smul_smul, inv_mul_cancel₀ hsin_ne] using S.smul_mem (Real.sin (θ k - θ j))⁻¹ hs2
    exact hpj.2 ⟨hp1S, hp2S⟩
  have hB_meas_eq (k : ℕ) : (μ.prod μ) (B k) = μ (S : Set E) - μ (S : Set E) * μ (S : Set E) := by
    have hA_val : (μ.prod μ) (A k) = μ (S : Set E) := by
      rw [hA_eq k, ← Measure.map_apply (measurable_prodRotation E (θ k))
        (hS.prod MeasurableSet.univ), h_rot (θ k), Measure.prod_prod, measure_univ, mul_one]
    rw [measure_sdiff (hSS_sub k) (hS.prod hS).nullMeasurableSet (measure_ne_top _ _),
      hA_val, Measure.prod_prod]
  let c : ℝ := (μ (S : Set E)).toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hc1 : c ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have h_mul_le (n : ℕ) : (n : ℝ) * (c - c * c) ≤ 1 := by
    have h_sum_le : ∑ k ∈ Finset.range n, (μ.prod μ) (B k) ≤ 1 := by
      rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hB_disj hij) (fun i _ ↦ hB_meas i)]
      exact prob_le_one
    have h_eq_sum : ∑ k ∈ Finset.range n, (μ.prod μ) (B k) =
        (n : ℝ≥0∞) * (μ (S : Set E) - μ (S : Set E) * μ (S : Set E)) := by
      simp [hB_meas_eq]
    rw [h_eq_sum] at h_sum_le
    have h_toReal := ENNReal.toReal_mono ENNReal.one_ne_top h_sum_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_sub_of_le (mul_le_of_le_one_right zero_le prob_le_one) (measure_ne_top _ _),
      ENNReal.toReal_mul, ENNReal.toReal_one] at h_toReal
    exact h_toReal
  have h_prod_zero : c * (1 - c) = 0 := by
    have h_nn : 0 ≤ c * (1 - c) := mul_nonneg hc0 (sub_nonneg.mpr hc1)
    have h_le0 : c * (1 - c) ≤ 0 := by
      by_contra! h_pos
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (c * (1 - c)))
      have hn_mul : 1 < (n : ℝ) * (c * (1 - c)) := (div_lt_iff₀ h_pos).mp hn
      have hle := h_mul_le n
      linarith
    exact le_antisymm h_le0 h_nn
  rcases mul_eq_zero.mp h_prod_zero with hc_eq | h1c_eq
  · left
    exact (ENNReal.toReal_eq_zero_iff _).mp hc_eq |>.resolve_right (measure_ne_top μ _)
  · right
    have hc_one : c = 1 := by linarith
    exact (ENNReal.toReal_eq_one_iff _).mp hc_one

end ProductRotation

/-! ### 2. Extended-Seminorm Fernique Integrability -/

section ExtendedSeminormFernique

/-- **Extended-seminorm rotation band inequality**: if `μ.prod μ` is invariant under
`prodRotation E (-(π / 4))` and `N : E → ℝ≥0∞` is a measurable extended-real seminorm, then for
all real thresholds `0 ≤ a ≤ b`,
`μ {N ≤ a} * μ {b < N} ≤ μ {(b - a) / √2 < N} ^ 2`. -/
theorem measure_le_mul_measure_gt_le_of_map_prodRotation_eq_self
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSMul ℝ E] {μ : Measure E} [SFinite μ]
    (h_rot : (μ.prod μ).map (prodRotation E (-(Real.pi / 4))) = μ.prod μ)
    {N : E → ℝ≥0∞} (hN_meas : Measurable N)
    (hN_smul : ∀ (c : ℝ) (x : E), N (c • x) = ENNReal.ofReal |c| * N x)
    (hN_add : ∀ x y : E, N (x + y) ≤ N x + N y)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    μ {x | N x ≤ ENNReal.ofReal a} * μ {x | ENNReal.ofReal b < N x} ≤
      μ {x | ENNReal.ofReal ((b - a) / √2) < N x} ^ 2 := by
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hb : 0 ≤ b := ha.trans hab
  have h_inv_sqrt2 : Real.cos (-(Real.pi / 4)) = (√2)⁻¹ ∧
      Real.sin (-(Real.pi / 4)) = -(√2)⁻¹ := by
    have h2 : √2 / 2 = (√2)⁻¹ := by
      rw [div_eq_iff (two_ne_zero' ℝ), inv_mul_eq_div, eq_div_iff hsqrt2_pos.ne',
        Real.mul_self_sqrt zero_le_two]
    simp [h2]
  have hN_neg (y : E) : N (-y) = N y := by
    simpa [abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using hN_smul (-1 : ℝ) y
  have h_meas_le (r : ℝ) : MeasurableSet {x | N x ≤ ENNReal.ofReal r} :=
    hN_meas measurableSet_Iic
  have h_meas_gt (r : ℝ) : MeasurableSet {x | ENNReal.ofReal r < N x} :=
    hN_meas measurableSet_Ioi
  calc
    μ {x | N x ≤ ENNReal.ofReal a} * μ {x | ENNReal.ofReal b < N x}
        = (μ.prod μ) ({x | N x ≤ ENNReal.ofReal a} ×ˢ {y | ENNReal.ofReal b < N y}) := by
          rw [Measure.prod_prod]
    _ = ((μ.prod μ).map (prodRotation E (-(Real.pi / 4))))
          ({x | N x ≤ ENNReal.ofReal a} ×ˢ {y | ENNReal.ofReal b < N y}) := by rw [h_rot]
    _ = (μ.prod μ) (prodRotation E (-(Real.pi / 4)) ⁻¹'
          ({x | N x ≤ ENNReal.ofReal a} ×ˢ {y | ENNReal.ofReal b < N y})) := by
          rw [Measure.map_apply (measurable_prodRotation E (-(Real.pi / 4)))
            ((h_meas_le a).prod (h_meas_gt b))]
    _ ≤ (μ.prod μ)
          ({x | ENNReal.ofReal ((b - a) / √2) < N x} ×ˢ
            {y | ENNReal.ofReal ((b - a) / √2) < N y}) := by
          refine measure_mono fun p hp ↦ ?_
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq,
            prodRotation_apply] at hp ⊢
          have hp1_eq : Real.cos (-(Real.pi / 4)) • p.1 + Real.sin (-(Real.pi / 4)) • p.2 =
              (√2)⁻¹ • (p.1 - p.2) := by
            rw [h_inv_sqrt2.1, h_inv_sqrt2.2, smul_sub, sub_eq_add_neg, neg_smul]
          have hp2_eq : -Real.sin (-(Real.pi / 4)) • p.1 + Real.cos (-(Real.pi / 4)) • p.2 =
              (√2)⁻¹ • (p.1 + p.2) := by
            rw [h_inv_sqrt2.1, h_inv_sqrt2.2, neg_neg, smul_add]
          have h_sub_le : N (p.1 - p.2) ≤ ENNReal.ofReal (√2 * a) := by
            have hp1 := hp.1
            rw [hp1_eq, hN_smul, abs_of_pos (inv_pos.mpr hsqrt2_pos),
              ENNReal.ofReal_inv_of_pos hsqrt2_pos] at hp1
            have hmul := mul_le_mul_right hp1 (ENNReal.ofReal √2)
            rw [← mul_assoc,
              ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hsqrt2_pos).ne'
                ENNReal.ofReal_ne_top, one_mul,
              ← ENNReal.ofReal_mul hsqrt2_pos.le] at hmul
            exact hmul
          have h_add_gt : ENNReal.ofReal (√2 * b) < N (p.1 + p.2) := by
            have hp2 := hp.2
            rw [hp2_eq, hN_smul, abs_of_pos (inv_pos.mpr hsqrt2_pos),
              ENNReal.ofReal_inv_of_pos hsqrt2_pos] at hp2
            by_contra! hle
            have hmul := mul_le_mul_right hle (ENNReal.ofReal √2)⁻¹
            rw [ENNReal.ofReal_mul hsqrt2_pos.le, ← mul_assoc,
              ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hsqrt2_pos).ne'
                ENNReal.ofReal_ne_top, one_mul] at hmul
            exact absurd (hp2.trans_le hmul) (lt_irrefl _)
          have h_id_bound : ENNReal.ofReal (√2 * b) =
              2 * ENNReal.ofReal ((b - a) / √2) + ENNReal.ofReal (√2 * a) := by
            have h_alg : √2 * b = 2 * ((b - a) / √2) + √2 * a := by
              field_simp [hsqrt2_pos.ne']
              rw [Real.sq_sqrt zero_le_two]
              ring
            rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_add (mul_nonneg zero_le_two
                (div_nonneg (sub_nonneg.mpr hab) hsqrt2_pos.le))
                (mul_nonneg hsqrt2_pos.le ha),
              ← h_alg]
          have h_step (u v : E) (huv : N (u - v) ≤ ENNReal.ofReal (√2 * a))
              (h_sum : ENNReal.ofReal (√2 * b) < N (u + v)) :
              ENNReal.ofReal ((b - a) / √2) < N u := by
            have h2u : u + v = (2 : ℝ) • u + -(u - v) := by
              rw [two_smul]; abel
            have h_tri : N (u + v) ≤ 2 * N u + N (u - v) := by
              calc
                N (u + v) = N ((2 : ℝ) • u + -(u - v)) := by rw [h2u]
                _ ≤ N ((2 : ℝ) • u) + N (-(u - v)) := hN_add _ _
                _ = 2 * N u + N (u - v) := by
                  rw [hN_smul 2 u, hN_neg, abs_of_pos zero_lt_two]; simp
            have h_lt : ENNReal.ofReal (√2 * b) < 2 * N u + ENNReal.ofReal (√2 * a) :=
              h_sum.trans_le (h_tri.trans (by gcongr))
            by_contra! hle
            have h_contra : 2 * N u + ENNReal.ofReal (√2 * a) ≤ ENNReal.ofReal (√2 * b) := by
              calc
                2 * N u + ENNReal.ofReal (√2 * a)
                    ≤ 2 * ENNReal.ofReal ((b - a) / √2) + ENNReal.ofReal (√2 * a) := by gcongr
                _ = ENNReal.ofReal (√2 * b) := h_id_bound.symm
            exact absurd (h_lt.trans_le h_contra) (lt_irrefl _)
          have h_sub_rev : N (p.2 - p.1) ≤ ENNReal.ofReal (√2 * a) := by
            have : p.2 - p.1 = -(p.1 - p.2) := by abel
            rw [this, hN_neg]; exact h_sub_le
          refine ⟨h_step p.1 p.2 h_sub_le h_add_gt, ?_⟩
          rw [add_comm p.1 p.2] at h_add_gt
          exact h_step p.2 p.1 h_sub_rev h_add_gt
    _ = μ {x | ENNReal.ofReal ((b - a) / √2) < N x} ^ 2 := by
          rw [Measure.prod_prod, pow_two]

private lemma exists_lintegral_exp_sq_lt_top_of_prob
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSMul ℝ E] {μ : Measure E} [IsProbabilityMeasure μ]
    (h_rot : (μ.prod μ).map (prodRotation E (-(Real.pi / 4))) = μ.prod μ)
    {N : E → ℝ≥0∞} (hN_meas : Measurable N)
    (hN_smul : ∀ (c : ℝ) (x : E), N (c • x) = ENNReal.ofReal |c| * N x)
    (hN_add : ∀ x y : E, N (x + y) ≤ N x + N y)
    (hN_lt_top : ∀ᵐ x ∂μ, N x < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∫⁻ x, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ < ⊤ := by
  have h_tendsto :
      Tendsto (fun n : ℕ ↦ μ {x | N x ≤ ENNReal.ofReal (n : ℝ)}) atTop (𝓝 1) := by
    have h_mono : Monotone fun n : ℕ ↦ {x | N x ≤ ENNReal.ofReal (n : ℝ)} := fun m n hmn x hx ↦
      hx.trans (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hmn))
    have h_union : μ (⋃ n : ℕ, {x | N x ≤ ENNReal.ofReal (n : ℝ)}) = 1 := by
      have h_sub : {x | N x < ⊤} ⊆ ⋃ n : ℕ, {x | N x ≤ ENNReal.ofReal (n : ℝ)} := fun x hx ↦ by
        obtain ⟨n, hn⟩ := exists_nat_ge (N x).toReal
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        change N x ≤ ENNReal.ofReal (n : ℝ)
        rw [← ENNReal.ofReal_toReal hx.ne]
        exact ENNReal.ofReal_le_ofReal hn
      have h_eq1 : μ {x | N x < ⊤} = 1 :=
        (prob_compl_eq_zero_iff (hN_meas measurableSet_Iio)).mp (ae_iff.mp hN_lt_top)
      exact le_antisymm prob_le_one (h_eq1 ▸ measure_mono h_sub)
    rw [← h_union]
    exact tendsto_measure_iUnion_atTop h_mono
  obtain ⟨N₀, hN₀⟩ := ((tendsto_order.1 h_tendsto).1 (2⁻¹ : ℝ≥0∞) (by norm_num)).exists
  set a : ℝ := ((N₀ + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have ha_gt : 2⁻¹ < μ {x | N x ≤ ENNReal.ofReal a} :=
    hN₀.trans_le (measure_mono fun x hx ↦ hx.trans
      (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr (Nat.le_succ N₀))))
  by_cases ha_one : μ {x | N x ≤ ENNReal.ofReal a} = 1
  · have h_ae : ∀ᵐ x ∂μ, N x ≤ ENNReal.ofReal a :=
      ae_iff.mpr ((prob_compl_eq_zero_iff (hN_meas measurableSet_Iic)).mpr ha_one)
    refine ⟨1, zero_lt_one, ?_⟩
    have h_le : ∫⁻ x, ENNReal.ofReal (Real.exp (1 * (N x).toReal ^ 2)) ∂μ ≤
        ENNReal.ofReal (Real.exp (a ^ 2)) := by
      calc
        ∫⁻ x, ENNReal.ofReal (Real.exp (1 * (N x).toReal ^ 2)) ∂μ
            ≤ ∫⁻ _ : E, ENNReal.ofReal (Real.exp (a ^ 2)) ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [h_ae] with x hx
              have hx_toReal : (N x).toReal ≤ a := by
                have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
                rwa [ENNReal.toReal_ofReal ha_pos.le] at this
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
                rw [one_mul]
                exact sq_le_sq' (by linarith [ENNReal.toReal_nonneg (a := N x)]) hx_toReal))
        _ = ENNReal.ofReal (Real.exp (a ^ 2)) := by simp
    exact h_le.trans_lt ENNReal.ofReal_lt_top
  · set c : ℝ≥0∞ := μ {x | N x ≤ ENNReal.ofReal a}
    have hc_lt : c < 1 := lt_of_le_of_ne prob_le_one ha_one
    have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) ha_gt.le
    have hc_lt_top : c < ⊤ := measure_lt_top _ _
    have hc_one_sub_lt_top : 1 - c < ⊤ :=
      lt_top_of_lt (b := 2) (tsub_le_self.trans_lt (by norm_num))
    let t : ℕ → ℝ := Fernique.normThreshold a
    have ht_nonneg (n : ℕ) : 0 ≤ t n :=
      ha_pos.le.trans ((Fernique.normThreshold_strictMono ha_pos).monotone (Nat.zero_le n))
    have ht_rpow (n : ℕ) :
        μ {x | ENNReal.ofReal (t n) < N x} ≤ c * ((1 - c) / c) ^ (2 ^ n) := by
      induction n with
      | zero =>
        simp only [t, Fernique.normThreshold_zero, pow_zero, pow_one]
        rw [ENNReal.mul_div_cancel hc_pos.ne' hc_lt_top.ne]
        refine le_of_eq ?_
        have h_compl : {x | ENNReal.ofReal a < N x} = {x | N x ≤ ENNReal.ofReal a}ᶜ := by
          ext x; simp
        have h_meas_le : MeasurableSet {x | N x ≤ ENNReal.ofReal a} := hN_meas measurableSet_Iic
        rw [h_compl, prob_compl_eq_one_sub h_meas_le]
      | succ n ih =>
        have h_band : c * μ {x | ENNReal.ofReal (t (n + 1)) < N x} ≤
            μ {x | ENNReal.ofReal (t n) < N x} ^ 2 := by
          have hab : a ≤ t (n + 1) := by
            have := (Fernique.normThreshold_strictMono ha_pos).monotone (Nat.zero_le (n + 1))
            simpa [t, Fernique.normThreshold_zero] using this
          have h_step := measure_le_mul_measure_gt_le_of_map_prodRotation_eq_self
            h_rot hN_meas hN_smul hN_add a (t (n + 1)) ha_pos.le hab
          have h_sub_eq : (t (n + 1) - a) / √2 = t n := by
            simp only [t, Fernique.normThreshold_add_one]
            field_simp [(Real.sqrt_pos.mpr two_pos).ne']
            ring
          rwa [h_sub_eq] at h_step
        calc
          μ {x | ENNReal.ofReal (t (n + 1)) < N x}
              = c⁻¹ * (c * μ {x | ENNReal.ofReal (t (n + 1)) < N x}) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hc_lt_top.ne, one_mul]
          _ ≤ c⁻¹ * μ {x | ENNReal.ofReal (t n) < N x} ^ 2 := by gcongr
          _ ≤ c⁻¹ * (c * ((1 - c) / c) ^ 2 ^ n) ^ 2 := by gcongr
          _ = c * ((1 - c) / c) ^ 2 ^ (n + 1) := by
                rw [mul_pow, ← pow_mul, ← mul_assoc, pow_two, ← mul_assoc,
                  ENNReal.inv_mul_cancel hc_pos.ne' hc_lt_top.ne, one_mul, pow_add, pow_one]
    have ht_exp (n : ℕ) :
        μ {x | ENNReal.ofReal (t n) < N x} ≤
          c * ENNReal.ofReal (Real.exp (-Real.log (c / (1 - c)).toReal * 2 ^ n)) := by
      have hc_ratio_pos : 0 < (c / (1 - c)).toReal := by
        rw [ENNReal.toReal_div, div_pos_iff_of_pos_right]
        · simp [ENNReal.toReal_pos_iff, hc_pos, hc_lt_top]
        · simp [ENNReal.toReal_pos_iff, tsub_pos_iff_lt, hc_lt, hc_one_sub_lt_top]
      refine (ht_rpow n).trans_eq ?_
      congr
      rw [← Real.log_inv, mul_comm (Real.log _), ← Real.log_rpow (by positivity),
        Real.exp_log (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ENNReal.toReal_div, inv_div, ← ENNReal.toReal_div, ENNReal.ofReal_toReal]
      · norm_cast
      · exact ENNReal.div_ne_top hc_one_sub_lt_top.ne hc_pos.ne'
    let C : ℝ := Fernique.logRatio c * a⁻¹ ^ 2
    have hC_pos : 0 < C :=
      mul_pos (Fernique.logRatio_pos ha_gt hc_lt) (by positivity)
    refine ⟨C, hC_pos, ?_⟩
    let B₀ : Set E := {x | N x ≤ ENNReal.ofReal a}
    let Aₙ : ℕ → Set E := fun n ↦
      {x | N x ≤ ENNReal.ofReal (t (n + 1))} \ {x | N x ≤ ENNReal.ofReal (t n)}
    have h_cover : {x : E | N x < ⊤} ⊆ B₀ ∪ ⋃ n : ℕ, Aₙ n := fun x hx ↦ by
      rcases le_or_gt (N x) (ENNReal.ofReal a) with hle | hgt
      · exact Or.inl hle
      · refine Or.inr ?_
        have h_real_gt : t 0 < (N x).toReal := by
          change a < (N x).toReal
          rw [← ENNReal.ofReal_toReal hx.ne] at hgt
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha_pos.le).mp hgt
        obtain ⟨n, hn1, hn2⟩ :=
          (Fernique.normThreshold_strictMono ha_pos).exists_between_of_tendsto_atTop
            (Fernique.tendsto_normThreshold_atTop ha_pos) h_real_gt
        refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
        · simp only [Set.mem_ofPred_eq]
          rw [← ENNReal.ofReal_toReal hx.ne]
          exact ENNReal.ofReal_le_ofReal hn2
        · simp only [Set.mem_ofPred_eq, not_le]
          rw [← ENNReal.ofReal_toReal hx.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ht_nonneg n)).mpr hn1
    have h_int_eq :
        ∫⁻ x, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ =
          ∫⁻ x in {x : E | N x < ⊤}, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ := by
      rw [← setLIntegral_univ]
      refine (setLIntegral_congr ?_).symm
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun _ hx ↦ absurd (Set.mem_univ _) hx.2) measure_empty,
        measure_mono_null (fun x hx ↦ hx.2) (ae_iff.mp hN_lt_top)⟩
    have h_int_B₀ :
        ∫⁻ x in B₀, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ ≤
          c * ENNReal.ofReal (Real.exp (Fernique.logRatio c)) := by
      calc
        ∫⁻ x in B₀, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ
            ≤ ∫⁻ _ in B₀, ENNReal.ofReal (Real.exp (C * a ^ 2)) ∂μ := by
              refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
              have hx_toReal : (N x).toReal ≤ a := by
                have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
                rwa [ENNReal.toReal_ofReal ha_pos.le] at this
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [ENNReal.toReal_nonneg (a := N x)]) hx_toReal)
                hC_pos.le))
        _ = c * ENNReal.ofReal (Real.exp (Fernique.logRatio c)) := by
              simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
                Set.univ_inter]
              rw [mul_comm, show C * a ^ 2 = Fernique.logRatio c by
                simp only [C]; field_simp [ha_pos.ne']]
    have h_int_A (n : ℕ) :
        ∫⁻ x in Aₙ n, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ ≤
          c * ENNReal.ofReal (Real.exp (-2⁻¹ * Real.log (c / (1 - c)).toReal * 2 ^ n)) := by
      calc
        ∫⁻ x in Aₙ n, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ
            ≤ ∫⁻ _ in Aₙ n, ENNReal.ofReal (Real.exp (C * t (n + 1) ^ 2)) ∂μ := by
              refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
              have hx_toReal : (N x).toReal ≤ t (n + 1) := by
                have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx.1
                rwa [ENNReal.toReal_ofReal (ht_nonneg (n + 1))] at this
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [ENNReal.toReal_nonneg (a := N x)]) hx_toReal)
                hC_pos.le))
        _ = ENNReal.ofReal (Real.exp (C * t (n + 1) ^ 2)) * μ (Aₙ n) := by
              simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
                Set.univ_inter]
        _ ≤ ENNReal.ofReal (Real.exp (C * t (n + 1) ^ 2)) *
              μ {x | ENNReal.ofReal (t n) < N x} := by
              gcongr
              intro x hx
              exact not_le.mp (show ¬ N x ≤ ENNReal.ofReal (t n) from hx.2)
        _ ≤ ENNReal.ofReal (Real.exp (C * t (n + 1) ^ 2)) *
              (c * ENNReal.ofReal (Real.exp (-Real.log (c / (1 - c)).toReal * 2 ^ n))) := by
              gcongr; exact ht_exp n
        _ ≤ ENNReal.ofReal (Real.exp (2⁻¹ * Real.log (c.toReal / (1 - c).toReal) * 2 ^ n)) *
              (c * ENNReal.ofReal (Real.exp (-Real.log (c / (1 - c)).toReal * 2 ^ n))) := by
              refine mul_le_mul_of_nonneg_right
                (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (zero_le)
              rw [show C * t (n + 1) ^ 2 =
                Fernique.logRatio c * Fernique.normThreshold a (n + 1) ^ 2 * a⁻¹ ^ 2 by
                simp only [C, t]; ring]
              exact Fernique.logRatio_mul_normThreshold_add_one_le ha_gt hc_lt n
        _ = c * ENNReal.ofReal (Real.exp (-2⁻¹ * Real.log (c / (1 - c)).toReal * 2 ^ n)) := by
              rw [← mul_assoc, mul_comm _ c, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← Real.exp_add]
              congr 3
              simp only [ENNReal.toReal_div]
              ring
    have h_total_le :
        ∫⁻ x, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ ≤
          c * ENNReal.ofReal (Real.exp (Fernique.logRatio c)) +
            ∑' n : ℕ, c * ENNReal.ofReal
              (Real.exp (-2⁻¹ * Real.log (c / (1 - c)).toReal * 2 ^ n)) := by
      rw [h_int_eq]
      calc
        ∫⁻ x in {x : E | N x < ⊤}, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ
            ≤ ∫⁻ x in B₀ ∪ ⋃ n : ℕ, Aₙ n,
                ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ :=
              lintegral_mono_set h_cover
        _ ≤ (∫⁻ x in B₀, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ) +
              ∫⁻ x in ⋃ n : ℕ, Aₙ n, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ :=
              lintegral_union_le _ _ _
        _ ≤ (∫⁻ x in B₀, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ) +
              ∑' n : ℕ, ∫⁻ x in Aₙ n, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ :=
              add_le_add le_rfl (lintegral_iUnion_le _ _)
        _ ≤ c * ENNReal.ofReal (Real.exp (Fernique.logRatio c)) +
              ∑' n : ℕ, c * ENNReal.ofReal
                (Real.exp (-2⁻¹ * Real.log (c / (1 - c)).toReal * 2 ^ n)) := by
              gcongr with n
              exact h_int_A n
    refine h_total_le.trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hc_lt_top ENNReal.ofReal_lt_top, ?_⟩)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top hc_lt_top ?_
    refine Summable.tsum_ofReal_lt_top <|
      Real.summable_exp_nat_mul_of_ge ?_ (fun i ↦ mod_cast (Nat.lt_pow_self (by norm_num)).le)
    refine mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos ?_)
    have h_one_sub_lt_self : 1 - c < c := by
      refine ENNReal.sub_lt_of_lt_add hc_lt.le ?_
      rw [← two_mul]
      rwa [inv_eq_one_div, ENNReal.div_lt_iff (by norm_num) (by norm_num), mul_comm] at ha_gt
    simp only [ENNReal.toReal_div, one_lt_div_iff, ENNReal.toReal_pos_iff, tsub_pos_iff_lt,
      hc_lt, hc_one_sub_lt_top, and_self, true_and]
    rw [ENNReal.toReal_lt_toReal hc_one_sub_lt_top.ne hc_lt_top.ne]
    exact Or.inl h_one_sub_lt_self

/-- **Extended-seminorm Fernique exponential-square integrability**: if `μ` is a finite measure on
`E` with `μ.prod μ` invariant under `prodRotation E (-(π / 4))`, and `N : E → ℝ≥0∞` is a
measurable extended-real seminorm that is `μ`-almost everywhere finite, then there exists `C > 0`
such that `∫⁻ x, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ < ⊤`. -/
theorem exists_lintegral_exp_sq_lt_top_of_map_prodRotation_eq_self
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSMul ℝ E] {μ : Measure E} [IsFiniteMeasure μ]
    (h_rot : (μ.prod μ).map (prodRotation E (-(Real.pi / 4))) = μ.prod μ)
    {N : E → ℝ≥0∞} (hN_meas : Measurable N)
    (hN_smul : ∀ (c : ℝ) (x : E), N (c • x) = ENNReal.ofReal |c| * N x)
    (hN_add : ∀ x y : E, N (x + y) ≤ N x + N y)
    (hN_lt_top : ∀ᵐ x ∂μ, N x < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∫⁻ x, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ < ⊤ := by
  by_cases hμ0 : μ = 0
  · exact ⟨1, zero_lt_one, by simp [hμ0]⟩
  let μ' : Measure E := (μ Set.univ)⁻¹ • μ
  have hμ'_prob : IsProbabilityMeasure μ' :=
    ⟨by simp [μ', ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hμ0)
      (measure_ne_top μ _)]⟩
  have h_rot' : (μ'.prod μ').map (prodRotation E (-(Real.pi / 4))) = μ'.prod μ' := by
    have h_prod : μ'.prod μ' = ((μ Set.univ)⁻¹ * (μ Set.univ)⁻¹) • (μ.prod μ) := by
      simp [μ', Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    rw [h_prod, Measure.map_smul _ (measurable_prodRotation E _).aemeasurable, h_rot]
  have hN_lt_top' : ∀ᵐ x ∂μ', N x < ⊤ := by
    simp only [ae_iff, μ', smul_apply, smul_eq_mul, mul_eq_zero,
      ENNReal.inv_eq_zero, measure_ne_top μ _, false_or]
    exact ae_iff.mp hN_lt_top
  obtain ⟨C, hC_pos, hC_lt⟩ :=
    exists_lintegral_exp_sq_lt_top_of_prob h_rot' hN_meas hN_smul hN_add hN_lt_top'
  refine ⟨C, hC_pos, ?_⟩
  rw [show μ' = (μ Set.univ)⁻¹ • μ from rfl, lintegral_smul_measure] at hC_lt
  have h_inv_ne : (μ Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ _)
  exact (ENNReal.mul_lt_top_iff.mp hC_lt).elim
    (fun h ↦ h.2)
    (fun h ↦ h.elim (fun h0 ↦ absurd h0 h_inv_ne) (fun h0 ↦ by simp [h0]))

/-- **Extended-seminorm Fernique first-moment integrability**: under the hypotheses of
`exists_lintegral_exp_sq_lt_top_of_map_prodRotation_eq_self`, `∫⁻ x, N x ∂μ < ⊤`. -/
theorem lintegral_lt_top_of_map_prodRotation_eq_self
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSMul ℝ E] {μ : Measure E} [IsFiniteMeasure μ]
    (h_rot : (μ.prod μ).map (prodRotation E (-(Real.pi / 4))) = μ.prod μ)
    {N : E → ℝ≥0∞} (hN_meas : Measurable N)
    (hN_smul : ∀ (c : ℝ) (x : E), N (c • x) = ENNReal.ofReal |c| * N x)
    (hN_add : ∀ x y : E, N (x + y) ≤ N x + N y)
    (hN_lt_top : ∀ᵐ x ∂μ, N x < ⊤) :
    ∫⁻ x, N x ∂μ < ⊤ := by
  obtain ⟨C, hC_pos, hC_lt⟩ :=
    exists_lintegral_exp_sq_lt_top_of_map_prodRotation_eq_self
      h_rot hN_meas hN_smul hN_add hN_lt_top
  have h_bound :
      ∫⁻ x, N x ∂μ ≤
        ENNReal.ofReal (1 + C⁻¹) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (C * (N x).toReal ^ 2)) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hN_lt_top] with x hx
    have hr : 0 ≤ (N x).toReal := ENNReal.toReal_nonneg
    have h_real_le : (N x).toReal ≤ (1 + C⁻¹) * Real.exp (C * (N x).toReal ^ 2) := by
      have h1 : (N x).toReal ≤ 1 + (N x).toReal ^ 2 := by nlinarith
      have h2 : 1 + (N x).toReal ^ 2 ≤ (1 + C⁻¹) * (1 + C * (N x).toReal ^ 2) := by
        have hmul : (1 + C⁻¹) * (1 + C * (N x).toReal ^ 2) =
            1 + C⁻¹ + C * (N x).toReal ^ 2 + (N x).toReal ^ 2 := by
          field_simp [hC_pos.ne']
          ring
        rw [hmul]
        have hC_inv : 0 ≤ C⁻¹ := inv_nonneg.mpr hC_pos.le
        have hC_sq : 0 ≤ C * (N x).toReal ^ 2 := mul_nonneg hC_pos.le (sq_nonneg _)
        linarith
      have h3 : (1 + C⁻¹) * (1 + C * (N x).toReal ^ 2) ≤
          (1 + C⁻¹) * Real.exp (C * (N x).toReal ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (C * (N x).toReal ^ 2)])
          (by positivity)
      exact h1.trans (h2.trans h3)
    nth_rw 1 [← ENNReal.ofReal_toReal hx.ne]
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h_real_le
  exact h_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_lt)

end ExtendedSeminormFernique

/-! ### 3. Infinite Total Variation Criterion on `[0, 1]` -/

section InfiniteVariation

private lemma ratIccToNNReal_coe (q : Set.Icc (0 : ℚ) 1) :
    (((q : ℚ) : ℝ).toNNReal : ℝ) = (q : ℚ) :=
  Real.coe_toNNReal _ (Rat.cast_nonneg.mpr q.2.1)

private lemma ratIccToNNReal_strictMono :
    StrictMono (fun q : Set.Icc (0 : ℚ) 1 ↦ ((q : ℚ) : ℝ).toNNReal) := fun q₁ q₂ hq ↦ by
  rw [← NNReal.coe_lt_coe, ratIccToNNReal_coe, ratIccToNNReal_coe]
  exact Rat.cast_lt.mpr hq

private lemma ratIccToNNReal_mem_Icc (q : Set.Icc (0 : ℚ) 1) :
    ((q : ℚ) : ℝ).toNNReal ∈ Set.Icc (0 : ℝ≥0) 1 := by
  refine ⟨zero_le, ?_⟩
  rw [← NNReal.coe_le_coe, ratIccToNNReal_coe, NNReal.coe_one]
  exact (Rat.cast_le (K := ℝ)).mpr q.2.2 |>.trans_eq Rat.cast_one

private lemma eVariationOn_ratIcc_eq_iSup_finset
    (x : Set.Icc (0 : ℚ) 1 → ℝ) :
    eVariationOn x Set.univ =
      ⨆ p : (n : ℕ) × {v : Fin (n + 1) → Set.Icc (0 : ℚ) 1 // Monotone v},
        ∑ i : Fin p.1, edist (x (p.2.1 i.succ)) (x (p.2.1 i.castSucc)) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
    let v : Fin (n + 1) → Set.Icc (0 : ℚ) 1 := fun i ↦ u i
    have hv_mono : Monotone v := fun i j hij ↦ hu (Fin.val_le_of_le hij)
    refine le_iSup_of_le ⟨n, v, hv_mono⟩ (le_of_eq ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ edist (x (u (i + 1))) (x (u i)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, Fin.val_succ, Fin.val_castSucc]
  · refine iSup_le fun ⟨n, v, hv_mono⟩ ↦ ?_
    let u : ℕ → Set.Icc (0 : ℚ) 1 := fun k ↦ v ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩
    have hu_mono : Monotone u := fun i j hij ↦
      hv_mono (Fin.mk_le_mk.mpr (min_le_min hij le_rfl))
    refine (le_trans (le_of_eq ?_) (eVariationOn.sum_le (f := x) (s := Set.univ) (n := n)
      hu_mono (fun _ ↦ Set.mem_univ _)))
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ edist (x (u (i + 1))) (x (u i)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : min (i.1 + 1) n = i.1 + 1 := min_eq_left i.2
    have h2 : min i.1 n = i.1 := min_eq_left i.2.le
    simp only [u, h1, h2]
    rfl

private lemma measurable_eVariationOn_univ_ratIcc :
    Measurable (fun x : Set.Icc (0 : ℚ) 1 → ℝ ↦ eVariationOn x Set.univ) := by
  have h_eq : (fun x : Set.Icc (0 : ℚ) 1 → ℝ ↦ eVariationOn x Set.univ) =
      fun x ↦ ⨆ p : (n : ℕ) × {v : Fin (n + 1) → Set.Icc (0 : ℚ) 1 // Monotone v},
        ∑ i : Fin p.1, edist (x (p.2.1 i.succ)) (x (p.2.1 i.castSucc)) :=
    funext eVariationOn_ratIcc_eq_iSup_finset
  rw [h_eq]
  refine Measurable.iSup fun ⟨n, v, _⟩ ↦ Finset.measurable_sum _ fun i _ ↦ ?_
  exact (measurable_pi_apply _).edist (measurable_pi_apply _)

/-- **Infinite total-variation criterion on `[0, 1] ∩ ℚ`** (`L¹` increment-sum divergence, no path
continuity assumed): if `ζ : ℝ≥0 → Ω → ℝ` is a centered Gaussian process on `(Ω, P)` whose
expected discrete grid variation diverges on `[0, 1]`, then `P`-almost every path has infinite total
variation on `[0, 1] ∩ ℚ`. -/
theorem ae_eVariationOn_ratIcc_eq_top_of_isGaussianProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ζ : ℝ≥0 → Ω → ℝ}
    (hζ : IsGaussianProcess ζ P) (hm : ∀ t : ℝ≥0, ∫ ω, ζ t ω ∂P = 0)
    (hdiv : ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧
      M ≤ ∑ k ∈ Finset.range n,
        ∫ ω, |ζ ((k + 1 : ℕ) / (n : ℝ≥0)) ω - ζ ((k : ℕ) / (n : ℝ≥0)) ω| ∂P) :
    ∀ᵐ ω ∂P,
      eVariationOn (fun t ↦ ζ t ω)
        (Set.range (fun q : Set.Icc (0 : ℚ) 1 ↦ ((q : ℚ) : ℝ).toNNReal)) = ⊤ := by
  have : IsProbabilityMeasure P := hζ.isProbabilityMeasure
  let D := Set.Icc (0 : ℚ) 1
  let ι : D → ℝ≥0 := fun q ↦ ((q : ℚ) : ℝ).toNNReal
  let X : D → Ω → ℝ := fun q ω ↦ ζ (ι q) ω
  have hX_gp : IsGaussianProcess X P := hζ.comp_right ι
  have hX_mean : ∀ q : D, ∫ ω, X q ω ∂P = 0 := fun q ↦ hm (ι q)
  have hX_ae : AEMeasurable (fun ω q ↦ X q ω) P := AEMeasurable.of_eval hX_gp.aemeasurable
  let μ : Measure (D → ℝ) := P.map (fun ω q ↦ X q ω)
  have h_rot : ∀ θ : ℝ, (μ.prod μ).map (prodRotation (D → ℝ) θ) = μ.prod μ :=
    hX_gp.map_prodRotation_map_eq_self hX_mean
  let N : (D → ℝ) → ℝ≥0∞ := fun x ↦ eVariationOn x Set.univ
  have hN_meas : Measurable N := measurable_eVariationOn_univ_ratIcc
  have hN_smul : ∀ (c : ℝ) (x : D → ℝ), N (c • x) = ENNReal.ofReal |c| * N x := fun c x ↦ by
    simp only [N, eVariationOn]
    have h_ne : Nonempty (ℕ × {u : ℕ → D // Monotone u ∧ ∀ i, u i ∈ Set.univ}) :=
      ⟨0, fun _ ↦ ⟨0, le_rfl, zero_le_one⟩, fun _ _ _ ↦ le_rfl, fun _ ↦ Set.mem_univ _⟩
    rw [ENNReal.mul_iSup]
    congr 1 with ⟨n, u, hu, _⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, edist_dist, Real.dist_eq, ← mul_sub, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg c)]
  have hN_add : ∀ x y : D → ℝ, N (x + y) ≤ N x + N y := fun x y ↦ by
    refine iSup_le fun ⟨n, u, hu, hu_mem⟩ ↦ ?_
    calc
      ∑ i ∈ Finset.range n, edist ((x + y) (u (i + 1))) ((x + y) (u i))
          ≤ ∑ i ∈ Finset.range n,
              (edist (x (u (i + 1))) (x (u i)) + edist (y (u (i + 1))) (y (u i))) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simp only [Pi.add_apply, edist_dist, Real.dist_eq]
            rw [show x (u (i + 1)) + y (u (i + 1)) - (x (u i) + y (u i)) =
              (x (u (i + 1)) - x (u i)) + (y (u (i + 1)) - y (u i)) by ring,
              ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
        _ = (∑ i ∈ Finset.range n, edist (x (u (i + 1))) (x (u i))) +
              ∑ i ∈ Finset.range n, edist (y (u (i + 1))) (y (u i)) := Finset.sum_add_distrib
        _ ≤ N x + N y := add_le_add (eVariationOn.sum_le hu hu_mem) (eVariationOn.sum_le hu hu_mem)
  let S : Submodule ℝ (D → ℝ) :=
    { carrier := {x | N x < ⊤}
      add_mem' := fun {x y} hx hy ↦ (hN_add x y).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)
      zero_mem' := by simp [N, eVariationOn.constant_on]
      smul_mem' := fun c {x} hx ↦ by
        change N (c • x) < ⊤
        rw [hN_smul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx }
  have hS_meas : MeasurableSet (S : Set (D → ℝ)) := hN_meas measurableSet_Iio
  have hS_zero : μ (S : Set (D → ℝ)) = 0 := by
    rcases cambanis_rajput_zero_one_law h_rot S hS_meas with h0 | h1
    · exact h0
    · exfalso
      have h_ae_lt : ∀ᵐ x ∂μ, N x < ⊤ := by
        rw [← prob_compl_eq_zero_iff hS_meas] at h1
        exact ae_iff.mpr h1
      have h_lint_lt : ∫⁻ x, N x ∂μ < ⊤ :=
        lintegral_lt_top_of_map_prodRotation_eq_self (h_rot (-(Real.pi / 4)))
          hN_meas hN_smul hN_add h_ae_lt
      let M₀ : ℝ := (∫⁻ x, N x ∂μ).toReal
      obtain ⟨n, hn1, hM⟩ := hdiv (M₀ + 1)
      have hn0 : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn1
      let q : ℕ → D := fun k ↦
        if hk : k ≤ n then ⟨(k : ℚ) / (n : ℚ), div_nonneg (Nat.cast_nonneg _) hn0.le,
          (div_le_one hn0).mpr (Nat.cast_le.mpr hk)⟩
        else ⟨1, zero_le_one, le_rfl⟩
      have hq_mono : Monotone q := fun i j hij ↦ by
        dsimp only [q]
        split_ifs with hi hj hj
        · exact Subtype.mk_le_mk.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hn0.le)
        · exact Subtype.mk_le_mk.mpr ((div_le_one hn0).mpr (Nat.cast_le.mpr hi))
        · exfalso; exact hi (hij.trans hj)
        · exact le_rfl
      have hq_val {k : ℕ} (hk : k ≤ n) : ι (q k) = (k : ℝ≥0) / (n : ℝ≥0) := by
        rw [← NNReal.coe_inj]
        simp only [ι, ratIccToNNReal_coe]
        simp [q, hk]
      have h_sum_le (x : D → ℝ) :
          ∑ k ∈ Finset.range n, ENNReal.ofReal |x (q (k + 1)) - x (q k)| ≤ N x := by
        have h_ed := eVariationOn.sum_le (f := x) (s := Set.univ) (n := n)
          hq_mono (fun _ ↦ Set.mem_univ _)
        simpa only [edist_dist, Real.dist_eq] using h_ed
      have h_int_eq (k : ℕ) (hk : k < n) :
          ∫⁻ x, ENNReal.ofReal |x (q (k + 1)) - x (q k)| ∂μ =
            ENNReal.ofReal (∫ ω, |ζ ((k + 1 : ℕ) / (n : ℝ≥0)) ω -
              ζ ((k : ℕ) / (n : ℝ≥0)) ω| ∂P) := by
        have hm_sub : Measurable (fun x : D → ℝ ↦ ENNReal.ofReal |x (q (k + 1)) - x (q k)|) := by
          fun_prop
        rw [lintegral_map' hm_sub.aemeasurable hX_ae]
        have h_comp : (fun ω ↦ ENNReal.ofReal |X (q (k + 1)) ω - X (q k) ω|) =
            fun ω ↦ ENNReal.ofReal
              |ζ ((k + 1 : ℕ) / (n : ℝ≥0)) ω - ζ ((k : ℕ) / (n : ℝ≥0)) ω| := by
          ext ω
          simp only [X, hq_val hk.le, hq_val (Nat.succ_le_of_lt hk), Nat.cast_succ]
        rw [h_comp]
        have hint_abs : Integrable
            (fun ω ↦ |ζ ((k + 1 : ℕ) / (n : ℝ≥0)) ω - ζ ((k : ℕ) / (n : ℝ≥0)) ω|) P :=
          ((hζ.hasGaussianLaw_eval _).integrable.sub
            (hζ.hasGaussianLaw_eval _).integrable).abs
        exact (ofReal_integral_eq_lintegral_ofReal hint_abs
          (ae_of_all P fun _ ↦ abs_nonneg _)).symm
      have h_lhs : ENNReal.ofReal (M₀ + 1) ≤ ∫⁻ x, N x ∂μ := by
        calc
          ENNReal.ofReal (M₀ + 1)
              ≤ ENNReal.ofReal (∑ k ∈ Finset.range n,
                  ∫ ω, |ζ ((k + 1 : ℕ) / (n : ℝ≥0)) ω - ζ ((k : ℕ) / (n : ℝ≥0)) ω| ∂P) :=
                ENNReal.ofReal_le_ofReal hM
          _ = ∑ k ∈ Finset.range n,
                ENNReal.ofReal (∫ ω, |ζ ((k + 1 : ℕ) / (n : ℝ≥0)) ω -
                  ζ ((k : ℕ) / (n : ℝ≥0)) ω| ∂P) :=
                ENNReal.ofReal_sum_of_nonneg fun k _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
          _ = ∑ k ∈ Finset.range n, ∫⁻ x, ENNReal.ofReal |x (q (k + 1)) - x (q k)| ∂μ :=
                Finset.sum_congr rfl fun k hk ↦ (h_int_eq k (Finset.mem_range.mp hk)).symm
          _ = ∫⁻ x, ∑ k ∈ Finset.range n, ENNReal.ofReal |x (q (k + 1)) - x (q k)| ∂μ :=
                (lintegral_finsetSum _ fun k _ ↦ by fun_prop).symm
          _ ≤ ∫⁻ x, N x ∂μ := lintegral_mono h_sum_le
      have h_lt_self : ENNReal.ofReal (M₀ + 1) ≤ ENNReal.ofReal M₀ := by
        rwa [ENNReal.ofReal_toReal h_lint_lt.ne]
      have h_M0_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_le_ofReal_iff h_M0_nn] at h_lt_self
      linarith
  have h_ae_eq_top : ∀ᵐ x ∂μ, N x = ⊤ := by
    have h_not_mem : ∀ᵐ x ∂μ, x ∉ (S : Set (D → ℝ)) := ae_iff.mpr (by simpa using hS_zero)
    exact h_not_mem.mono fun x hx ↦ top_le_iff.mp (not_lt.mp hx)
  filter_upwards [ae_of_ae_map hX_ae h_ae_eq_top] with ω hω
  have h_comp : eVariationOn (fun t ↦ ζ t ω) (Set.range ι) =
      eVariationOn (fun q : D ↦ ζ (ι q) ω) Set.univ := by
    rw [← Set.image_univ]
    exact (eVariationOn.comp_eq_of_monotoneOn (fun t ↦ ζ t ω) ι
      (ratIccToNNReal_strictMono.monotone.monotoneOn Set.univ)).symm
  rw [h_comp]
  exact hω

/-- **Infinite total-variation criterion on `[0, 1]`** (`L¹` increment-sum divergence, no path
continuity assumed): if `ζ : ℝ≥0 → Ω → ℝ` is a centered Gaussian process on `(Ω, P)` whose
expected discrete grid variation diverges on `[0, 1]`, then `P`-almost every path has infinite total
variation on `Set.Icc 0 1`. -/
theorem ae_eVariationOn_eq_top_of_isGaussianProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ζ : ℝ≥0 → Ω → ℝ}
    (hζ : IsGaussianProcess ζ P) (hm : ∀ t : ℝ≥0, ∫ ω, ζ t ω ∂P = 0)
    (hdiv : ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧
      M ≤ ∑ k ∈ Finset.range n,
        ∫ ω, |ζ ((k + 1 : ℕ) / (n : ℝ≥0)) ω - ζ ((k : ℕ) / (n : ℝ≥0)) ω| ∂P) :
    ∀ᵐ ω ∂P, eVariationOn (fun t ↦ ζ t ω) (Set.Icc 0 1) = ⊤ := by
  filter_upwards [ae_eVariationOn_ratIcc_eq_top_of_isGaussianProcess hζ hm hdiv] with ω hω
  refine top_le_iff.mp (hω.symm.trans_le (eVariationOn.mono _ ?_))
  rintro _ ⟨q, rfl⟩
  exact ratIccToNNReal_mem_Icc q

private lemma integral_abs_sub_eq_sqrt_two_div_pi_mul_sqrt_integral_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ζ : ℝ≥0 → Ω → ℝ}
    (hζ : IsGaussianProcess ζ P) (hm : ∀ t : ℝ≥0, ∫ ω, ζ t ω ∂P = 0) (s t : ℝ≥0) :
    ∫ ω, |ζ s ω - ζ t ω| ∂P =
      √(2 / Real.pi) * √(∫ ω, (ζ s ω - ζ t ω) ^ 2 ∂P) := by
  have : IsProbabilityMeasure P := hζ.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ ζ s ω - ζ t ω
  have hZ : HasGaussianLaw Z P := hζ.hasGaussianLaw_fun_sub
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    change ∫ ω, (ζ s ω - ζ t ω) ∂P = 0
    rw [integral_sub (hζ.hasGaussianLaw_eval s).integrable (hζ.hasGaussianLaw_eval t).integrable,
      hm s, hm t, sub_self]
  let v : ℝ≥0 := Var[Z; P].toNNReal
  have hZ_law : P.map Z = gaussianReal 0 v := by
    rw [hZ.map_eq_gaussianReal, hZ_mean]
  have h_abs : ∫ ω, |Z ω| ∂P = √(2 * (v : ℝ) / Real.pi) := by
    rw [← integral_map hZ.aemeasurable (by fun_prop), hZ_law]
    exact TauCeti.Probability.integral_abs_gaussianReal v
  have h_sq : ∫ ω, Z ω ^ 2 ∂P = (v : ℝ) := by
    change ∫ ω, (fun x : ℝ ↦ x ^ 2) (Z ω) ∂P = (v : ℝ)
    rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) hZ.aemeasurable (by fun_prop), hZ_law,
      TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
  rw [h_abs, h_sq, show 2 * (v : ℝ) / Real.pi = (2 / Real.pi) * (v : ℝ) by ring,
    Real.sqrt_mul (by positivity)]

/-- **Infinite total-variation criterion on `[0, 1] ∩ ℚ`** (`L²` standard-deviation divergence, no
path continuity assumed): if `ζ : ℝ≥0 → Ω → ℝ` is a centered Gaussian process on `(Ω, P)` whose
sum of increment standard deviations `√(∫ (ζ ((k+1)/n) - ζ (k/n)) ^ 2 ∂P)` diverges on `[0, 1]`,
then `P`-almost every path has infinite total variation on `[0, 1] ∩ ℚ`. -/
theorem ae_eVariationOn_ratIcc_eq_top_of_isGaussianProcess_variance
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ζ : ℝ≥0 → Ω → ℝ}
    (hζ : IsGaussianProcess ζ P) (hm : ∀ t : ℝ≥0, ∫ ω, ζ t ω ∂P = 0)
    (hdiv : ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧
      M ≤ ∑ k ∈ Finset.range n,
        √(∫ ω, (ζ ((k + 1 : ℕ) / (n : ℝ≥0)) ω - ζ ((k : ℕ) / (n : ℝ≥0)) ω) ^ 2 ∂P)) :
    ∀ᵐ ω ∂P,
      eVariationOn (fun t ↦ ζ t ω)
        (Set.range (fun q : Set.Icc (0 : ℚ) 1 ↦ ((q : ℚ) : ℝ).toNNReal)) = ⊤ := by
  refine ae_eVariationOn_ratIcc_eq_top_of_isGaussianProcess hζ hm fun M ↦ ?_
  have hc_pos : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  obtain ⟨n, hn1, hMn⟩ := hdiv (M / √(2 / Real.pi))
  refine ⟨n, hn1, ?_⟩
  calc
    M = √(2 / Real.pi) * (M / √(2 / Real.pi)) := (mul_div_cancel₀ M hc_pos.ne').symm
    _ ≤ √(2 / Real.pi) * ∑ k ∈ Finset.range n,
          √(∫ ω, (ζ ((k + 1 : ℕ) / (n : ℝ≥0)) ω - ζ ((k : ℕ) / (n : ℝ≥0)) ω) ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left hMn hc_pos.le
    _ = ∑ k ∈ Finset.range n,
          ∫ ω, |ζ ((k + 1 : ℕ) / (n : ℝ≥0)) ω - ζ ((k : ℕ) / (n : ℝ≥0)) ω| ∂P := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (integral_abs_sub_eq_sqrt_two_div_pi_mul_sqrt_integral_sq hζ hm _ _).symm

/-- **Infinite total-variation criterion on `[0, 1]`** (`L²` standard-deviation divergence, no path
continuity assumed): if `ζ : ℝ≥0 → Ω → ℝ` is a centered Gaussian process on `(Ω, P)` whose sum of
increment standard deviations diverges on `[0, 1]`, then `P`-almost every path has infinite total
variation on `Set.Icc 0 1`. -/
theorem ae_eVariationOn_eq_top_of_isGaussianProcess_variance
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ζ : ℝ≥0 → Ω → ℝ}
    (hζ : IsGaussianProcess ζ P) (hm : ∀ t : ℝ≥0, ∫ ω, ζ t ω ∂P = 0)
    (hdiv : ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧
      M ≤ ∑ k ∈ Finset.range n,
        √(∫ ω, (ζ ((k + 1 : ℕ) / (n : ℝ≥0)) ω - ζ ((k : ℕ) / (n : ℝ≥0)) ω) ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, eVariationOn (fun t ↦ ζ t ω) (Set.Icc 0 1) = ⊤ := by
  filter_upwards [ae_eVariationOn_ratIcc_eq_top_of_isGaussianProcess_variance hζ hm hdiv] with ω hω
  refine top_le_iff.mp (hω.symm.trans_le (eVariationOn.mono _ ?_))
  rintro _ ⟨q, rfl⟩
  exact ratIccToNNReal_mem_Icc q

end InfiniteVariation

/-! ### 4. Weak Convergence of Gaussian Projective Families -/

section WeakConvergence

/-- **Weak convergence of finite-dimensional Gaussian marginals along an arbitrary filter**: if the
finite Gram matrices `(K a i j)_{i, j ∈ I}` are eventually positive semidefinite and the mean vector
and covariance entries converge pointwise on `I` along `l : Filter ι` to `(m₀, K₀)` with `K₀`
positive semidefinite on `I`, then `gaussianProjectiveFamily (m a) (K a) I` converges weakly in
`ProbabilityMeasure (I → ℝ)` along `l` to `gaussianProjectiveFamily m₀ K₀ I`. -/
theorem tendsto_gaussianProjectiveFamily
    {T ι : Type*} {l : Filter ι} {m : ι → T → ℝ} {K : ι → T → T → ℝ}
    {m₀ : T → ℝ} {K₀ : T → T → ℝ} (I : Finset T)
    (hK_psd : ∀ᶠ a in l, (Matrix.of fun i j : I ↦ K a i j).PosSemidef)
    (hK₀_psd : (Matrix.of fun i j : I ↦ K₀ i j).PosSemidef)
    (hm_lim : ∀ i ∈ I, Tendsto (fun a ↦ m a i) l (𝓝 (m₀ i)))
    (hK_lim : ∀ i ∈ I, ∀ j ∈ I, Tendsto (fun a ↦ K a i j) l (𝓝 (K₀ i j))) :
    Tendsto (β := ProbabilityMeasure (I → ℝ))
      (fun a ↦ (⟨gaussianProjectiveFamily (m a) (K a) I, inferInstance⟩ :
        ProbabilityMeasure (I → ℝ)))
      l (𝓝 (⟨gaussianProjectiveFamily m₀ K₀ I, inferInstance⟩ : ProbabilityMeasure (I → ℝ))) := by
  classical
  let E := EuclideanSpace ℝ I
  let S₀ : Matrix I I ℝ := Matrix.of fun i j : I ↦ K₀ i j
  let ν₀ : ProbabilityMeasure E :=
    (multivariateGaussian (toLp 2 (I.restrict m₀)) S₀).toProbabilityMeasure
  have hm_bd : ∀ᶠ a in l, ∀ i : I, |m a i| ≤ |m₀ i| + 1 := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [(Metric.tendsto_nhds.mp (hm_lim i.1 i.2)) 1 zero_lt_one] with a ha
    rw [Real.dist_eq] at ha
    linarith [abs_sub_abs_le_abs_sub (m a i.1) (m₀ i.1)]
  have hK_bd : ∀ᶠ a in l, ∀ i : I, K a i i ≤ K₀ i i + 1 := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [(Metric.tendsto_nhds.mp (hK_lim i.1 i.2 i.1 i.2)) 1 zero_lt_one] with a ha
    rw [Real.dist_eq] at ha
    linarith [le_abs_self (K a i.1 i.1 - K₀ i.1 i.1)]
  let U : Set ι := {a | (Matrix.of fun i j : I ↦ K a i j).PosSemidef ∧
    (∀ i : I, |m a i| ≤ |m₀ i| + 1) ∧ (∀ i : I, K a i i ≤ K₀ i i + 1)}
  have hU : U ∈ l := hK_psd.and (hm_bd.and hK_bd)
  let ν : ι → ProbabilityMeasure E := fun a ↦
    if a ∈ U then
      (multivariateGaussian (toLp 2 (I.restrict (m a)))
        (Matrix.of fun i j : I ↦ K a i j)).toProbabilityMeasure
    else ν₀
  have h_l2_bound (μ_vec : EuclideanSpace ℝ I) (S : Matrix I I ℝ) (hS : S.PosSemidef) :
      ∫ x, ‖x‖ ^ 2 ∂multivariateGaussian μ_vec S = ∑ i : I, ((S i i : ℝ) + (μ_vec i) ^ 2) := by
    have h_norm_sq : (fun x : EuclideanSpace ℝ I ↦ ‖x‖ ^ 2) = fun x ↦ ∑ i : I, (x i) ^ 2 := by
      ext x; rw [EuclideanSpace.real_norm_sq_eq]
    rw [h_norm_sq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmp := measurePreserving_eval_multivariateGaussian (μ := μ_vec) hS (i := i)
      change ∫ x : EuclideanSpace ℝ I, (fun r : ℝ ↦ r ^ 2) (x.ofLp i)
        ∂multivariateGaussian μ_vec S = _
      rw [← integral_map hmp.aemeasurable
          (by fun_prop : Continuous fun r : ℝ ↦ r ^ 2).aestronglyMeasurable,
        hmp.map_eq, TauCeti.Probability.integral_sq_gaussianReal,
        Real.coe_toNNReal _ (hS.diag_nonneg (i := i))]
    · intro i _
      have hmp := measurePreserving_eval_multivariateGaussian (μ := μ_vec) hS (i := i)
      change Integrable ((fun r : ℝ ↦ r ^ 2) ∘ fun x : EuclideanSpace ℝ I ↦ x.ofLp i)
        (multivariateGaussian μ_vec S)
      exact (hmp.integrable_comp
        (by fun_prop : Continuous fun r : ℝ ↦ r ^ 2).aestronglyMeasurable).mpr
        (memLp_id_gaussianReal 2).integrable_sq
  let M : ℝ := ∑ i : I, ((K₀ i i + 1) + (|m₀ i| + 1) ^ 2)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ by
    have hdiag : 0 ≤ K₀ i.1 i.1 := by simpa [S₀] using hK₀_psd.diag_nonneg (i := i)
    positivity
  have h_tight : IsTightMeasureSet {((ν a : ProbabilityMeasure E) : Measure E) | a} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨Metric.closedBall (0 : E) 1, isCompact_closedBall 0 1, fun _ _ ↦ le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      let R : ℝ := √(M / ε.toReal) + 1
      have hR_pos : 0 < R := by positivity
      refine ⟨Metric.closedBall (0 : E) R, isCompact_closedBall 0 R, ?_⟩
      rintro _ ⟨a, rfl⟩
      have h_int_le : ∫ x, ‖x‖ ^ 2 ∂((ν a : ProbabilityMeasure E) : Measure E) ≤ M := by
        by_cases ha : a ∈ U
        · have hν_eq : ((ν a : ProbabilityMeasure E) : Measure E) =
              multivariateGaussian (toLp 2 (I.restrict (m a)))
                (Matrix.of fun i j : I ↦ K a i j) := by
            simp [ν, ha]
          rw [hν_eq, h_l2_bound _ _ ha.1]
          refine Finset.sum_le_sum fun i _ ↦ add_le_add (ha.2.2 i) ?_
          have h_abs := abs_le.mp (ha.2.1 i)
          exact sq_le_sq' h_abs.1 h_abs.2
        · have hν_eq : ((ν a : ProbabilityMeasure E) : Measure E) =
              multivariateGaussian (toLp 2 (I.restrict m₀)) S₀ := by
            simp [ν, ha, ν₀]
          rw [hν_eq, h_l2_bound _ _ hK₀_psd]
          refine Finset.sum_le_sum fun i _ ↦ add_le_add (by simp) ?_
          have h_sq : (m₀ i.1) ^ 2 ≤ (|m₀ i.1| + 1) ^ 2 := by
            rw [← sq_abs (m₀ i.1)]
            exact sq_le_sq' (by linarith [abs_nonneg (m₀ i.1)]) (by linarith)
          exact h_sq
      have h_int_sq :
          Integrable (fun x : E ↦ ‖x‖ ^ 2) ((ν a : ProbabilityMeasure E) : Measure E) := by
        by_cases ha : a ∈ U
        · have hν_eq : ((ν a : ProbabilityMeasure E) : Measure E) =
              multivariateGaussian (toLp 2 (I.restrict (m a)))
                (Matrix.of fun i j : I ↦ K a i j) := by simp [ν, ha]
          rw [hν_eq]
          exact IsGaussian.memLp_two_id.norm.integrable_sq
        · have hν_eq : ((ν a : ProbabilityMeasure E) : Measure E) =
              multivariateGaussian (toLp 2 (I.restrict m₀)) S₀ := by simp [ν, ha, ν₀]
          rw [hν_eq]
          exact IsGaussian.memLp_two_id.norm.integrable_sq
      have h_markov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun x : E ↦ sq_nonneg ‖x‖) h_int_sq (R ^ 2)
      have h_compl_sub : (Metric.closedBall (0 : E) R)ᶜ ⊆ {x : E | R ^ 2 ≤ ‖x‖ ^ 2} := by
        intro x hx
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
          Set.mem_ofPred_eq] at hx ⊢
        exact pow_le_pow_left₀ hR_pos.le hx.le 2
      have h_real_le : ((ν a : ProbabilityMeasure E) : Measure E).real
          (Metric.closedBall (0 : E) R)ᶜ ≤ ε.toReal := by
        calc
          ((ν a : ProbabilityMeasure E) : Measure E).real (Metric.closedBall (0 : E) R)ᶜ
              ≤ ((ν a : ProbabilityMeasure E) : Measure E).real {x : E | R ^ 2 ≤ ‖x‖ ^ 2} :=
                measureReal_mono h_compl_sub (measure_ne_top _ _)
          _ ≤ (∫ x, ‖x‖ ^ 2 ∂((ν a : ProbabilityMeasure E) : Measure E)) / R ^ 2 :=
                (le_div_iff₀' (sq_pos_of_pos hR_pos)).mpr h_markov
          _ ≤ M / R ^ 2 := div_le_div_of_nonneg_right h_int_le (sq_nonneg R)
          _ ≤ ε.toReal := by
                rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
                have h_sqrt_sq : M / ε.toReal ≤ R ^ 2 := by
                  have h1 : √(M / ε.toReal) ≤ R := by linarith
                  calc
                    M / ε.toReal = (√(M / ε.toReal)) ^ 2 :=
                      (Real.sq_sqrt (div_nonneg hM_nn hε_pos.le)).symm
                    _ ≤ R ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (M / ε.toReal)]) h1
                nlinarith [(div_le_iff₀ hε_pos).mp h_sqrt_sq]
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_toReal hε_top]
      exact ENNReal.ofReal_le_ofReal h_real_le
  have h_char (t : E) :
      Tendsto (fun a ↦ charFun ((ν a : ProbabilityMeasure E) : Measure E) t) l
        (𝓝 (charFun ((ν₀ : ProbabilityMeasure E) : Measure E) t)) := by
    have h_ev : ∀ᶠ a in l,
        charFun ((ν a : ProbabilityMeasure E) : Measure E) t =
          Complex.exp (⟪t, toLp 2 (I.restrict (m a))⟫ * Complex.I -
            t.ofLp ⬝ᵥ (Matrix.of fun i j : I ↦ K a i j) *ᵥ t.ofLp / 2) := by
      filter_upwards [hU] with a ha
      have hν_eq : ((ν a : ProbabilityMeasure E) : Measure E) =
          multivariateGaussian (toLp 2 (I.restrict (m a))) (Matrix.of fun i j : I ↦ K a i j) := by
        simp [ν, ha]
      rw [hν_eq]
      exact charFun_multivariateGaussian ha.1 t
    rw [show charFun ((ν₀ : ProbabilityMeasure E) : Measure E) t =
        Complex.exp (⟪t, toLp 2 (I.restrict m₀)⟫ * Complex.I -
          t.ofLp ⬝ᵥ S₀ *ᵥ t.ofLp / 2) from by
      simpa [ν₀] using charFun_multivariateGaussian hK₀_psd t]
    refine Tendsto.congr' (EventuallyEq.symm h_ev) ?_
    have h_inner_lim :
        Tendsto (fun a ↦ ⟪t, toLp 2 (I.restrict (m a))⟫) l
          (𝓝 ⟪t, toLp 2 (I.restrict m₀)⟫) := by
      have h_eq (f : T → ℝ) :
          ⟪t, toLp 2 (I.restrict f)⟫ = ∑ i : I, f i.1 * t.ofLp i := by
        rw [PiLp.inner_apply]
        simp [RCLike.inner_apply, conj_trivial]
      simp_rw [h_eq]
      exact tendsto_finsetSum _ fun i _ ↦ (hm_lim i.1 i.2).mul tendsto_const_nhds
    have h_quad_lim :
        Tendsto (fun a ↦ t.ofLp ⬝ᵥ (Matrix.of fun i j : I ↦ K a i j) *ᵥ t.ofLp) l
          (𝓝 (t.ofLp ⬝ᵥ S₀ *ᵥ t.ofLp)) := by
      simp_rw [dotProduct, Matrix.mulVec, Matrix.of_apply]
      refine tendsto_finsetSum _ fun i _ ↦ Tendsto.mul tendsto_const_nhds ?_
      exact tendsto_finsetSum _ fun j _ ↦ (hK_lim i.1 i.2 j.1 j.2).mul tendsto_const_nhds
    exact ((Complex.continuous_ofReal.tendsto _).comp h_inner_lim |>.mul tendsto_const_nhds |>.sub
      (((Complex.continuous_ofReal.tendsto _).comp h_quad_lim).div_const 2)).cexp
  have hν_lim : Tendsto ν l (𝓝 ν₀) := by
    refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints h_tight (𝕜 := ℂ)
      (A := charPoly Real.continuous_probChar (L := innerₗ E) continuous_inner) ?_ ?_
    · refine separatesPoints_charPoly Real.continuous_probChar Real.probChar_ne_one _ ?_
      exact fun v hv ↦ DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩
    · exact fun g hg ↦ ProbabilityMeasure.tendsto_charPoly_of_tendsto_charFun h_char hg
  let f : E → (I → ℝ) := ⇑(MeasurableEquiv.toLp 2 (I → ℝ)).symm
  have hf_cont : Continuous f := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).continuous
  have hf_lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν ν₀ hν_lim hf_cont
  have h_eq_ev :
      (fun a ↦ (ν a).map f) =ᶠ[l]
        fun a ↦ (⟨gaussianProjectiveFamily (m a) (K a) I, inferInstance⟩ :
          ProbabilityMeasure (I → ℝ)) := by
    filter_upwards [hU] with a ha
    ext1
    simp only [ProbabilityMeasure.toMeasure_map, ν, ite_eq_left ha,
      Measure.coe_toProbabilityMeasure, ProbabilityMeasure.coe_mk, gaussianProjectiveFamily_def]
    rfl
  have h_eq_0 :
      ν₀.map f = (⟨gaussianProjectiveFamily m₀ K₀ I, inferInstance⟩ :
        ProbabilityMeasure (I → ℝ)) := by
    ext1
    simp only [ProbabilityMeasure.toMeasure_map, ν₀, Measure.coe_toProbabilityMeasure,
      ProbabilityMeasure.coe_mk, gaussianProjectiveFamily_def]
    rfl
  rw [h_eq_0] at hf_lim
  exact hf_lim.congr' h_eq_ev

end WeakConvergence

/-! ### 5. Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- **Positive infinite-variation witness**: on the `[Nontrivial]` canonical path space `ℝ≥0 → ℝ`,
almost every sample path of canonical pre-Brownian motion `BrownianReal.canonicalLaw` has
infinite total variation on `[0, 1]`. -/
theorem ae_eVariationOn_eq_top_brownian_canonicalLaw :
    ∀ᵐ ω ∂BrownianReal.canonicalLaw, eVariationOn (fun t ↦ ω t) (Set.Icc 0 1) = ⊤ := by
  have h_pre : IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) BrownianReal.canonicalLaw :=
    BrownianReal.isPreBrownianReal_eval
  refine ae_eVariationOn_eq_top_of_isGaussianProcess_variance
    h_pre.isGaussianProcess h_pre.integral_eval fun M ↦ ?_
  let n : ℕ := Nat.ceil (max M 0) ^ 2 + 1
  have hn1 : 1 ≤ n := Nat.le_add_left 1 _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  refine ⟨n, hn1, ?_⟩
  have h_term (k : ℕ) :
      √(∫ ω, (ω ((k + 1 : ℕ) / (n : ℝ≥0)) - ω ((k : ℕ) / (n : ℝ≥0))) ^ 2
        ∂BrownianReal.canonicalLaw) = 1 / √(n : ℝ) := by
    have hlaw := h_pre.hasLaw_sub ((k + 1 : ℕ) / (n : ℝ≥0)) ((k : ℕ) / (n : ℝ≥0))
    have h_sq : ∫ ω, (ω ((k + 1 : ℕ) / (n : ℝ≥0)) - ω ((k : ℕ) / (n : ℝ≥0))) ^ 2
        ∂BrownianReal.canonicalLaw =
        nndist (((k + 1 : ℕ) / (n : ℝ≥0) : ℝ≥0) : ℝ) (((k : ℕ) / (n : ℝ≥0) : ℝ≥0) : ℝ) := by
      change ∫ ω, ((fun z : ℝ ↦ z ^ 2) ∘
        ((fun ω : ℝ≥0 → ℝ ↦ ω ((k + 1 : ℕ) / (n : ℝ≥0))) -
          fun ω : ℝ≥0 → ℝ ↦ ω ((k : ℕ) / (n : ℝ≥0)))) ω ∂BrownianReal.canonicalLaw = _
      rw [hlaw.integral_comp (f := fun z : ℝ ↦ z ^ 2) (by fun_prop),
        TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
      simp [coe_nndist]
    have h_nndist :
        (nndist (((k + 1 : ℕ) / (n : ℝ≥0) : ℝ≥0) : ℝ) (((k : ℕ) / (n : ℝ≥0) : ℝ≥0) : ℝ) : ℝ) =
          1 / (n : ℝ) := by
      rw [coe_nndist, Real.dist_eq]
      simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
        Nat.cast_add, Nat.cast_one]
      have h_sub : ((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by ring
      rw [h_sub, abs_of_pos (div_pos one_pos hn_pos)]
    rw [h_sq, h_nndist, Real.sqrt_div zero_le_one, Real.sqrt_one]
  simp_rw [h_term, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
  have h_div_sqrt : (n : ℝ) / √(n : ℝ) = √(n : ℝ) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne', Real.mul_self_sqrt hn_pos.le]
  rw [h_div_sqrt]
  have h_le_ceil : M ≤ Nat.ceil (max M 0) := (le_max_left M 0).trans (Nat.le_ceil _)
  have h_sq_le : (Nat.ceil (max M 0) : ℝ) ^ 2 ≤ (n : ℝ) := by
    simp only [n, Nat.cast_add, Nat.cast_pow, Nat.cast_one]; linarith
  exact h_le_ceil.trans (Real.le_sqrt_of_sq_le h_sq_le)

/-- **Negative bounded-variation witness**: on the `[Nontrivial]` standard Gaussian probability
space `(ℝ, gaussianReal 0 1)`, the linear process `X t ω := ω * (t : ℝ)` is a centered Gaussian
process with everywhere-continuous paths, `Var[X 1; P] = 1`, and almost-surely bounded variation
on `[0, 1]`. -/
theorem exists_nontrivial_gaussian_boundedVariationOn :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : ℝ≥0 → Ω → ℝ),
      (∀ t, Measurable (X t)) ∧ IsGaussianProcess X P ∧
      (∀ t, ∫ ω, X t ω ∂P = 0) ∧ (∀ ω, Continuous (X · ω)) ∧
      Var[X 1; P] = 1 ∧
      ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ X t ω) (Set.Icc 0 1) := by
  let P : Measure ℝ := gaussianReal 0 1
  let X : ℝ≥0 → ℝ → ℝ := fun t ω ↦ ω * (t : ℝ)
  refine ⟨ℝ, inferInstance, inferInstance, P, inferInstance, X,
    fun t ↦ measurable_id.mul_const (t : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun I ↦ ?_⟩
    let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i : I ↦
      (ContinuousLinearMap.id ℝ ℝ).smulRight (i.1 : ℝ)
    have hcomp : (fun ω : ℝ ↦ I.restrict (X · ω)) = L ∘ id := by
      ext ω i; simp [L, X]
    rw [hcomp]
    exact IsGaussian.hasGaussianLaw_id.map L
  · intro t
    simp only [X, P, integral_mul_const, integral_id_gaussianReal, zero_mul]
  · intro ω
    exact continuous_const.mul continuous_subtype_val
  · simp only [X, P, NNReal.coe_one, mul_one, variance_fun_id_gaussianReal]
  · refine ae_of_all P fun ω ↦ ne_of_lt ?_
    have h_le : eVariationOn (fun t : ℝ≥0 ↦ ω * (t : ℝ)) (Set.Icc 0 1) ≤ ENNReal.ofReal |ω| := by
      refine iSup_le fun ⟨n, u, hu, hu_mem⟩ ↦ ?_
      have h_step (i : ℕ) : edist (ω * (u (i + 1) : ℝ)) (ω * (u i : ℝ)) =
          ENNReal.ofReal (|ω| * ((u (i + 1) : ℝ) - (u i : ℝ))) := by
        rw [edist_dist, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hu (Nat.le_succ i))))]
      simp_rw [h_step]
      have h_nn (i : ℕ) : 0 ≤ |ω| * ((u (i + 1) : ℝ) - (u i : ℝ)) :=
        mul_nonneg (abs_nonneg ω) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hu (Nat.le_succ i))))
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ h_nn i), ← Finset.mul_sum]
      have h_tel : ∑ i ∈ Finset.range n, ((u (i + 1) : ℝ) - (u i : ℝ)) =
          (u n : ℝ) - (u 0 : ℝ) := Finset.sum_range_sub (fun i ↦ (u i : ℝ)) n
      rw [h_tel]
      have hu0 : 0 ≤ (u 0 : ℝ) := (u 0).coe_nonneg
      have hun : (u n : ℝ) ≤ 1 := NNReal.coe_le_one.mpr (hu_mem n).2
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (abs_nonneg ω) (by linarith))
    exact h_le.trans_lt ENNReal.ofReal_lt_top

end Witnesses

end ProbabilityTheory
