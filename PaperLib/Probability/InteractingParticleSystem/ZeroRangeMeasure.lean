module

public import PaperLib.Probability.InteractingParticleSystem.ZeroRangeFugacity
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero-Range Product Equilibrium Measures, Change of Variables, and Witnesses

This module constructs the single-site and infinite-product invariant measures of the zero-range
process on $\mathbb{Z}^d$ and establishes their moment, change-of-variables, and exponential
integrability properties under standard Lean axioms:

1. Single-site and infinite-product invariant measures $\bar{\nu}_\rho$ and $\nu_\rho$ on
   $(\mathrm{Fin}\, d \to \mathbb{Z}) \to \mathbb{N}$, their single-site marginals, mean density,
   mean jump rate, and the single-site change-of-variables identity (both Lebesgue and Bochner).
2. Existence of a superlinear convex function $w : \mathbb{R} \to \mathbb{R}$ with
   exponentially integrable $w(\eta(0))$ under every $\nu_\rho$ ($\rho \ge 0$).
3. Positive and negative witnesses for the jump-rate hypotheses (independent random walks
   $\lambda(k) = k$ and the bounded indicator rate $\lambda(k) = \mathbf{1}_{k > 0}$).
-/

open Filter MeasureTheory Topology
open scoped ENNReal BigOperators

namespace ProbabilityTheory.ZeroRange

public section

/-! ### Section 5: Single-Site and Product Equilibrium Measures -/

/-- Single-site equilibrium probability mass $\bar{\nu}_\rho(\{k\}) = Z(\varphi(\rho))^{-1}
\varphi(\rho)^k / \lambda(k)!$ in $\mathbb{R}_{\ge 0}^\infty$. -/
@[expose] noncomputable def singleSiteMass (lam : ℕ → ℝ) (ρ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (partitionTerm lam (fugacity lam ρ) k / partitionFunction lam (fugacity lam ρ))

theorem singleSiteMass_def :
    singleSiteMass = fun lam ρ k ↦
      ENNReal.ofReal (partitionTerm lam (fugacity lam ρ) k /
        partitionFunction lam (fugacity lam ρ)) :=
  rfl

@[simp]
theorem singleSiteMass_apply (lam : ℕ → ℝ) (ρ : ℝ) (k : ℕ) :
    singleSiteMass lam ρ k =
      ENNReal.ofReal (partitionTerm lam (fugacity lam ρ) k /
        partitionFunction lam (fugacity lam ρ)) :=
  rfl

theorem tsum_singleSiteMass {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (ρ : ℝ) :
    ∑' k : ℕ, singleSiteMass lam ρ k = 1 := by
  have hφ_nn : 0 ≤ fugacity lam ρ := fugacity_nonneg hpos hinf ρ
  have hZ_pos : 0 < partitionFunction lam (fugacity lam ρ) :=
    partitionFunction_pos hpos hinf hφ_nn
  have hsum : Summable (fun k : ℕ ↦
      partitionTerm lam (fugacity lam ρ) k / partitionFunction lam (fugacity lam ρ)) :=
    (summable_partitionTerm hpos hinf (fugacity lam ρ)).div_const _
  have hnn : ∀ k : ℕ, 0 ≤ partitionTerm lam (fugacity lam ρ) k /
      partitionFunction lam (fugacity lam ρ) :=
    fun k ↦ div_nonneg (partitionTerm_nonneg hpos hφ_nn k) hZ_pos.le
  simp only [singleSiteMass_apply]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_div_const, ← partitionFunction_apply,
    div_self hZ_pos.ne', ENNReal.ofReal_one]

/-- Single-site equilibrium measure $\bar{\nu}_\rho$ on $\mathbb{N}$. -/
@[expose] noncomputable def singleSiteEquilibrium (lam : ℕ → ℝ) (ρ : ℝ) : Measure ℕ :=
  Measure.count.withDensity (singleSiteMass lam ρ)

theorem singleSiteEquilibrium_def :
    singleSiteEquilibrium = fun lam ρ ↦ Measure.count.withDensity (singleSiteMass lam ρ) :=
  rfl

@[simp]
theorem singleSiteEquilibrium_singleton (lam : ℕ → ℝ) (ρ : ℝ) (k : ℕ) :
    singleSiteEquilibrium lam ρ {k} = singleSiteMass lam ρ k := by
  rw [singleSiteEquilibrium, withDensity_apply _ (measurableSet_singleton k),
    lintegral_singleton, Measure.count_singleton, mul_one]

theorem isProbabilityMeasure_singleSiteEquilibrium {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (ρ : ℝ) :
    IsProbabilityMeasure (singleSiteEquilibrium lam ρ) := by
  constructor
  rw [singleSiteEquilibrium, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, tsum_singleSiteMass hpos hinf ρ]

theorem lintegral_singleSiteEquilibrium (lam : ℕ → ℝ) (ρ : ℝ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ k, f k ∂(singleSiteEquilibrium lam ρ) = ∑' k : ℕ, f k * singleSiteMass lam ρ k := by
  rw [singleSiteEquilibrium,
    lintegral_withDensity_eq_lintegral_mul Measure.count (measurable_of_countable _)
      (measurable_of_countable _),
    lintegral_count]
  congr 1; ext k
  exact mul_comm _ _

theorem integral_singleSiteEquilibrium {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (ρ : ℝ)
    {f : ℕ → ℝ} (hf : Summable (fun k : ℕ ↦
      ‖f k‖ * (partitionTerm lam (fugacity lam ρ) k / partitionFunction lam (fugacity lam ρ)))) :
    ∫ k, f k ∂(singleSiteEquilibrium lam ρ) =
      ∑' k : ℕ, f k * (partitionTerm lam (fugacity lam ρ) k /
        partitionFunction lam (fugacity lam ρ)) := by
  have hφ_nn : 0 ≤ fugacity lam ρ := fugacity_nonneg hpos hinf ρ
  have hZ_pos : 0 < partitionFunction lam (fugacity lam ρ) :=
    partitionFunction_pos hpos hinf hφ_nn
  have hp_nn : ∀ k : ℕ, 0 ≤ partitionTerm lam (fugacity lam ρ) k /
      partitionFunction lam (fugacity lam ρ) :=
    fun k ↦ div_nonneg (partitionTerm_nonneg hpos hφ_nn k) hZ_pos.le
  have hsm_lt : ∀ k : ℕ, singleSiteMass lam ρ k < ⊤ :=
    fun k ↦ by rw [singleSiteMass_apply]; exact ENNReal.ofReal_lt_top
  rw [singleSiteEquilibrium, integral_withDensity_eq_integral_toReal_smul
    (measurable_of_countable _) (ae_of_all _ hsm_lt)]
  have htoReal : ∀ k : ℕ, (singleSiteMass lam ρ k).toReal • f k =
      f k * (partitionTerm lam (fugacity lam ρ) k / partitionFunction lam (fugacity lam ρ)) := by
    intro k
    rw [singleSiteMass_apply, ENNReal.toReal_ofReal (hp_nn k), smul_eq_mul, mul_comm]
  simp_rw [htoReal]
  have hint : Integrable (fun k : ℕ ↦
      f k * (partitionTerm lam (fugacity lam ρ) k / partitionFunction lam (fugacity lam ρ)))
      Measure.count := by
    rw [integrable_count_iff]
    have hnorm : (fun k : ℕ ↦ ‖f k * (partitionTerm lam (fugacity lam ρ) k /
        partitionFunction lam (fugacity lam ρ))‖) =
        fun k : ℕ ↦ ‖f k‖ * (partitionTerm lam (fugacity lam ρ) k /
          partitionFunction lam (fugacity lam ρ)) := by
      ext k
      rw [norm_mul, Real.norm_of_nonneg (hp_nn k)]
    rw [hnorm]
    exact hf
  rw [integral_countable hint]
  simp [measureReal_def]

/-- Product equilibrium measure $\nu_\rho = \bigotimes_{x \in \mathbb{Z}^d} \bar{\nu}_\rho$ on
the configuration space $(\mathrm{Fin}\, d \to \mathbb{Z}) \to \mathbb{N}$. -/
@[expose] noncomputable def productEquilibrium (d : ℕ) (lam : ℕ → ℝ) (ρ : ℝ) :
    Measure ((Fin d → ℤ) → ℕ) :=
  Measure.infinitePi (fun _ : Fin d → ℤ ↦ singleSiteEquilibrium lam ρ)

theorem productEquilibrium_def :
    productEquilibrium = fun d lam ρ ↦
      Measure.infinitePi (fun _ : Fin d → ℤ ↦ singleSiteEquilibrium lam ρ) :=
  rfl

theorem isProbabilityMeasure_productEquilibrium (d : ℕ) {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (ρ : ℝ) :
    IsProbabilityMeasure (productEquilibrium d lam ρ) := by
  have inst : IsProbabilityMeasure (singleSiteEquilibrium lam ρ) :=
    isProbabilityMeasure_singleSiteEquilibrium hpos hinf ρ
  have _ : ∀ _ : Fin d → ℤ, IsProbabilityMeasure (singleSiteEquilibrium lam ρ) := fun _ ↦ inst
  rw [productEquilibrium]
  infer_instance

@[simp]
theorem productEquilibrium_eval_eq (d : ℕ) {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    (ρ : ℝ) (x : Fin d → ℤ) (k : ℕ) :
    productEquilibrium d lam ρ {η | η x = k} = singleSiteMass lam ρ k := by
  have inst : IsProbabilityMeasure (singleSiteEquilibrium lam ρ) :=
    isProbabilityMeasure_singleSiteEquilibrium hpos hinf ρ
  have hmap : (productEquilibrium d lam ρ).map (fun η ↦ η x) = singleSiteEquilibrium lam ρ :=
    @Measure.infinitePi_map_eval _ _ _ (fun _ : Fin d → ℤ ↦ singleSiteEquilibrium lam ρ)
      (fun _ ↦ inst) x
  rw [← singleSiteEquilibrium_singleton lam ρ k, ← hmap,
    Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton k)]
  rfl

theorem integral_eval_productEquilibrium (d : ℕ) {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : Fin d → ℤ) :
    ∫ η, (η x : ℝ) ∂(productEquilibrium d lam ρ) = ρ := by
  have inst : IsProbabilityMeasure (singleSiteEquilibrium lam ρ) :=
    isProbabilityMeasure_singleSiteEquilibrium hpos hinf ρ
  have hmap : (productEquilibrium d lam ρ).map (fun η ↦ η x) = singleSiteEquilibrium lam ρ :=
    @Measure.infinitePi_map_eval _ _ _ (fun _ : Fin d → ℤ ↦ singleSiteEquilibrium lam ρ)
      (fun _ ↦ inst) x
  have hcomp : ∫ η, (η x : ℝ) ∂(productEquilibrium d lam ρ) =
      ∫ k : ℕ, (k : ℝ) ∂(singleSiteEquilibrium lam ρ) := by
    rw [← hmap, integral_map (measurable_pi_apply x).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [hcomp, integral_singleSiteEquilibrium hpos hinf ρ]
  · simp_rw [mul_div_assoc', tsum_div_const, ← meanDensity_apply]
    exact meanDensity_fugacity hpos hinf hρ
  · have h := (summable_mul_partitionTerm hpos hinf (fugacity lam ρ)).div_const
      (partitionFunction lam (fugacity lam ρ))
    convert h using 1
    ext k
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k), mul_div_assoc]

private lemma tsum_lam_mul_partitionTerm {lam : ℕ → ℝ}
    (h0 : lam 0 = 0) (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    (φ : ℝ) :
    ∑' k : ℕ, lam k * partitionTerm lam φ k = φ * partitionFunction lam φ := by
  have hshift : Summable (fun k : ℕ ↦ lam (k + 1) * partitionTerm lam φ (k + 1)) := by
    have h := (summable_partitionTerm hpos hinf φ).mul_left φ
    convert h using 1
    ext k
    exact mul_lam_partitionTerm_succ hpos φ k
  have hsum : Summable (fun k : ℕ ↦ lam k * partitionTerm lam φ k) :=
    (summable_nat_add_iff 1).mp hshift
  rw [hsum.tsum_eq_zero_add, h0, zero_mul, zero_add]
  have heq : (fun k : ℕ ↦ lam (k + 1) * partitionTerm lam φ (k + 1)) =
      fun k : ℕ ↦ φ * partitionTerm lam φ k := by
    ext k
    exact mul_lam_partitionTerm_succ hpos φ k
  rw [heq, tsum_mul_left, partitionFunction_apply]

theorem integral_jumpRate_productEquilibrium (d : ℕ) {lam : ℕ → ℝ}
    (h0 : lam 0 = 0) (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    (ρ : ℝ) (x : Fin d → ℤ) :
    ∫ η, lam (η x) ∂(productEquilibrium d lam ρ) = fugacity lam ρ := by
  have inst : IsProbabilityMeasure (singleSiteEquilibrium lam ρ) :=
    isProbabilityMeasure_singleSiteEquilibrium hpos hinf ρ
  have hφ_nn : 0 ≤ fugacity lam ρ := fugacity_nonneg hpos hinf ρ
  have hZ_pos : 0 < partitionFunction lam (fugacity lam ρ) :=
    partitionFunction_pos hpos hinf hφ_nn
  have hlam_nn : ∀ k : ℕ, 0 ≤ lam k := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [h0]
    · exact (hpos k hk).le
  have hmap : (productEquilibrium d lam ρ).map (fun η ↦ η x) = singleSiteEquilibrium lam ρ :=
    @Measure.infinitePi_map_eval _ _ _ (fun _ : Fin d → ℤ ↦ singleSiteEquilibrium lam ρ)
      (fun _ ↦ inst) x
  have hcomp : ∫ η, lam (η x) ∂(productEquilibrium d lam ρ) =
      ∫ k : ℕ, lam k ∂(singleSiteEquilibrium lam ρ) := by
    rw [← hmap, integral_map (measurable_pi_apply x).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  have hsum_lam : Summable (fun k : ℕ ↦ lam k * partitionTerm lam (fugacity lam ρ) k) := by
    refine (summable_nat_add_iff 1).mp ?_
    convert ((summable_partitionTerm hpos hinf (fugacity lam ρ)).mul_left (fugacity lam ρ)) using 1
    ext k; exact mul_lam_partitionTerm_succ hpos (fugacity lam ρ) k
  rw [hcomp, integral_singleSiteEquilibrium hpos hinf ρ]
  · simp_rw [mul_div_assoc', tsum_div_const,
      tsum_lam_mul_partitionTerm h0 hpos hinf (fugacity lam ρ), mul_div_cancel_right₀ _ hZ_pos.ne']
  · convert hsum_lam.div_const (partitionFunction lam (fugacity lam ρ)) using 1
    ext k
    rw [Real.norm_of_nonneg (hlam_nn k), mul_div_assoc]

private def piSplitAtMeasEquiv {ι : Type*} [DecidableEq ι] (x : ι) :
    (ι → ℕ) ≃ᵐ ℕ × ({y : ι // y ≠ x} → ℕ) where
  toEquiv := Equiv.piSplitAt x (fun _ ↦ ℕ)
  measurable_toFun :=
    (measurable_pi_apply x).prodMk (Measurable.of_eval fun y ↦ measurable_pi_apply y.1)
  measurable_invFun := by
    refine Measurable.of_eval fun y ↦ ?_
    by_cases hy : y = x
    · subst hy
      simpa [Equiv.piSplitAt] using measurable_fst
    · have heq : (fun p : ℕ × ({z : ι // z ≠ x} → ℕ) ↦
          (Equiv.piSplitAt x (fun _ ↦ ℕ)).symm p y) = fun p ↦ p.2 ⟨y, hy⟩ := by
        ext p
        simp [Equiv.piSplitAt, hy]
      rw [heq]
      exact (@measurable_pi_apply {z : ι // z ≠ x} (fun _ ↦ ℕ) _ ⟨y, hy⟩).comp measurable_snd

private lemma measurePreserving_piSplitAt_infinitePi {ι : Type*} [DecidableEq ι]
    (μ : Measure ℕ) [inst : IsProbabilityMeasure μ] (x : ι) :
    MeasurePreserving (piSplitAtMeasEquiv x) (Measure.infinitePi (fun _ : ι ↦ μ))
      (μ.prod (Measure.infinitePi (fun _ : {y : ι // y ≠ x} ↦ μ))) := by
  refine ⟨(piSplitAtMeasEquiv x).measurable, ?_⟩
  have hsymm : (μ.prod (Measure.infinitePi (fun _ : {y : ι // y ≠ x} ↦ μ))).map
      (piSplitAtMeasEquiv x).symm = Measure.infinitePi (fun _ : ι ↦ μ) := by
    refine @Measure.eq_infinitePi _ _ _ (fun _ : ι ↦ μ) (fun _ ↦ inst) _ fun s t ht ↦ ?_
    rw [Measure.map_apply (piSplitAtMeasEquiv x).symm.measurable
      (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    let s' : Finset {y : ι // y ≠ x} := s.subtype (· ≠ x)
    have hpre : (piSplitAtMeasEquiv x).symm ⁻¹' Set.pi (↑s) t =
        (if x ∈ s then t x else Set.univ) ×ˢ
          Set.pi (↑s') (fun y : {y : ι // y ≠ x} ↦ t y.1) := by
      ext ⟨k, η'⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s',
        Finset.mem_subtype]
      constructor
      · intro h
        refine ⟨?_, fun y hy ↦ ?_⟩
        · split_ifs with hx
          · simpa [piSplitAtMeasEquiv, Equiv.piSplitAt] using h x hx
          · trivial
        · have hy' := h y.1 hy
          simpa [piSplitAtMeasEquiv, Equiv.piSplitAt, Function.update, y.2] using hy'
      · rintro ⟨hx, hrest⟩ y hy
        by_cases hyx : y = x
        · subst hyx
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h] at hx
          simpa [piSplitAtMeasEquiv, Equiv.piSplitAt] using hx
        · have := hrest ⟨y, hyx⟩ hy
          simpa [piSplitAtMeasEquiv, Equiv.piSplitAt, Function.update, hyx] using this
    rw [hpre, Measure.prod_prod,
      @Measure.infinitePi_pi _ _ _ (fun _ : {y : ι // y ≠ x} ↦ μ) (fun _ ↦ inst)
        s' (fun y : {y : ι // y ≠ x} ↦ t y.1) (fun y _ ↦ ht y.1)]
    have hprod_eq : (∏ y ∈ s', μ (t y.1)) = ∏ y ∈ s.erase x, μ (t y) := by
      refine Finset.prod_bij (fun y _ ↦ y.1) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_erase]
        exact ⟨y.2, Finset.mem_subtype.mp hy⟩
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro y hy
        rw [Finset.mem_erase] at hy
        exact ⟨⟨y, hy.1⟩, Finset.mem_subtype.mpr hy.2, rfl⟩
      · intro _ _; rfl
    rw [hprod_eq]
    by_cases hx : x ∈ s
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Finset.mul_prod_erase s (fun y ↦ μ (t y)) hx]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, measure_univ, one_mul,
        Finset.erase_eq_of_notMem hx]
  calc
    (Measure.infinitePi (fun _ : ι ↦ μ)).map (piSplitAtMeasEquiv x)
        = ((μ.prod (Measure.infinitePi (fun _ : {y : ι // y ≠ x} ↦ μ))).map
            (piSplitAtMeasEquiv x).symm).map (piSplitAtMeasEquiv x) := by rw [hsymm]
    _ = (μ.prod (Measure.infinitePi (fun _ : {y : ι // y ≠ x} ↦ μ))).map
          ((piSplitAtMeasEquiv x) ∘ (piSplitAtMeasEquiv x).symm) := by
        rw [Measure.map_map (piSplitAtMeasEquiv x).measurable
          (piSplitAtMeasEquiv x).symm.measurable]
    _ = μ.prod (Measure.infinitePi (fun _ : {y : ι // y ≠ x} ↦ μ)) := by simp

/-- Single-site change-of-variables identity (Lebesgue integral form) for the product equilibrium
measure $\nu_\rho$:
$\varphi(\rho) \int F(\eta + \delta_x)\,d\nu_\rho = \int \lambda(\eta(x)) F(\eta)\,d\nu_\rho$. -/
theorem lintegral_changeOfVariables_productEquilibrium (d : ℕ) {lam : ℕ → ℝ}
    (h0 : lam 0 = 0) (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    (ρ : ℝ) (x : Fin d → ℤ)
    {F : ((Fin d → ℤ) → ℕ) → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (fugacity lam ρ) *
        ∫⁻ η, F (Function.update η x (η x + 1)) ∂(productEquilibrium d lam ρ) =
      ∫⁻ η, ENNReal.ofReal (lam (η x)) * F η ∂(productEquilibrium d lam ρ) := by
  have inst : IsProbabilityMeasure (singleSiteEquilibrium lam ρ) :=
    isProbabilityMeasure_singleSiteEquilibrium hpos hinf ρ
  set μ := singleSiteEquilibrium lam ρ
  set ν_rest := Measure.infinitePi (fun _ : {y : Fin d → ℤ // y ≠ x} ↦ μ)
  have hmp := measurePreserving_piSplitAt_infinitePi (ι := Fin d → ℤ) μ x
  have hmp_symm : MeasurePreserving (piSplitAtMeasEquiv x).symm (μ.prod ν_rest)
      (productEquilibrium d lam ρ) := by
    rw [productEquilibrium_def]
    exact hmp.symm (piSplitAtMeasEquiv x)
  have hupd_meas : Measurable (fun η : (Fin d → ℤ) → ℕ ↦ Function.update η x (η x + 1)) := by
    refine Measurable.of_eval fun y ↦ ?_
    by_cases hy : y = x
    · subst hy
      simpa using (@measurable_pi_apply (Fin d → ℤ) (fun _ ↦ ℕ) _ y).add_const 1
    · simpa [Function.update, hy] using @measurable_pi_apply (Fin d → ℤ) (fun _ ↦ ℕ) _ y
  have hlhs_eq : ∫⁻ η, F (Function.update η x (η x + 1)) ∂(productEquilibrium d lam ρ) =
      ∫⁻ p, F ((piSplitAtMeasEquiv x).symm (p.1 + 1, p.2)) ∂(μ.prod ν_rest) := by
    rw [← hmp_symm.lintegral_comp_emb (piSplitAtMeasEquiv x).symm.measurableEmbedding
      (f := fun η ↦ F (Function.update η x (η x + 1)))]
    congr 1; ext ⟨k, η'⟩
    congr 1; ext y
    by_cases hy : y = x
    · subst hy; simp [piSplitAtMeasEquiv, Equiv.piSplitAt]
    · simp [piSplitAtMeasEquiv, Equiv.piSplitAt, Function.update, hy]
  have hrhs_eq : ∫⁻ η, ENNReal.ofReal (lam (η x)) * F η ∂(productEquilibrium d lam ρ) =
      ∫⁻ p, ENNReal.ofReal (lam p.1) * F ((piSplitAtMeasEquiv x).symm p) ∂(μ.prod ν_rest) := by
    rw [← hmp_symm.lintegral_comp_emb (piSplitAtMeasEquiv x).symm.measurableEmbedding
      (f := fun η ↦ ENNReal.ofReal (lam (η x)) * F η)]
    congr 1; ext ⟨k, η'⟩
    simp [piSplitAtMeasEquiv, Equiv.piSplitAt]
  have hmeas_lhs : Measurable (fun p : ℕ × ({y : Fin d → ℤ // y ≠ x} → ℕ) ↦
      F ((piSplitAtMeasEquiv x).symm (p.1 + 1, p.2))) :=
    hF.comp ((piSplitAtMeasEquiv x).symm.measurable.comp
      ((measurable_fst.add_const 1).prodMk measurable_snd))
  have hmeas_rhs : Measurable (fun p : ℕ × ({y : Fin d → ℤ // y ≠ x} → ℕ) ↦
      ENNReal.ofReal (lam p.1) * F ((piSplitAtMeasEquiv x).symm p)) :=
    ((measurable_of_countable (fun k : ℕ ↦ ENNReal.ofReal (lam k))).comp measurable_fst).mul
      (hF.comp (piSplitAtMeasEquiv x).symm.measurable)
  rw [hlhs_eq, hrhs_eq, lintegral_prod_symm _ hmeas_lhs.aemeasurable,
    lintegral_prod_symm _ hmeas_rhs.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext η'
  rw [lintegral_singleSiteEquilibrium, lintegral_singleSiteEquilibrium, ← ENNReal.tsum_mul_left]
  conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [h0, ENNReal.ofReal_zero, zero_mul, zero_add]
  congr 1; ext k
  have hφ_nn : 0 ≤ fugacity lam ρ := fugacity_nonneg hpos hinf ρ
  have hZ_pos : 0 < partitionFunction lam (fugacity lam ρ) :=
    partitionFunction_pos hpos hinf hφ_nn
  have hshift_mass : ENNReal.ofReal (fugacity lam ρ) * singleSiteMass lam ρ k =
      ENNReal.ofReal (lam (k + 1)) * singleSiteMass lam ρ (k + 1) := by
    simp only [singleSiteMass_apply]
    rw [← ENNReal.ofReal_mul hφ_nn, ← ENNReal.ofReal_mul (hpos (k + 1) (Nat.succ_pos k)).le]
    congr 1
    rw [mul_div_assoc', mul_div_assoc', mul_lam_partitionTerm_succ hpos (fugacity lam ρ) k]
  calc
    ENNReal.ofReal (fugacity lam ρ) *
        (F ((piSplitAtMeasEquiv x).symm (k + 1, η')) * singleSiteMass lam ρ k)
        = F ((piSplitAtMeasEquiv x).symm (k + 1, η')) *
            (ENNReal.ofReal (fugacity lam ρ) * singleSiteMass lam ρ k) := by ring
    _ = F ((piSplitAtMeasEquiv x).symm (k + 1, η')) *
          (ENNReal.ofReal (lam (k + 1)) * singleSiteMass lam ρ (k + 1)) := by rw [hshift_mass]
    _ = ENNReal.ofReal (lam (k + 1)) * F ((piSplitAtMeasEquiv x).symm (k + 1, η')) *
          singleSiteMass lam ρ (k + 1) := by ring

/-- Single-site change-of-variables identity (Bochner integral form) for the product equilibrium
measure $\nu_\rho$. -/
theorem integral_changeOfVariables_productEquilibrium (d : ℕ) {lam : ℕ → ℝ}
    (h0 : lam 0 = 0) (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    (ρ : ℝ) (x : Fin d → ℤ)
    {F : ((Fin d → ℤ) → ℕ) → ℝ} (hF : Measurable F)
    (hInt : Integrable (fun η ↦ lam (η x) * F η) (productEquilibrium d lam ρ)) :
    fugacity lam ρ *
        ∫ η, F (Function.update η x (η x + 1)) ∂(productEquilibrium d lam ρ) =
      ∫ η, lam (η x) * F η ∂(productEquilibrium d lam ρ) := by
  have hφ_nn : 0 ≤ fugacity lam ρ := fugacity_nonneg hpos hinf ρ
  rcases eq_or_lt_of_le hφ_nn with hφ0 | hφ_pos
  · rw [← hφ0, zero_mul]
    symm
    have hzero : productEquilibrium d lam ρ {η | η x ≠ 0} = 0 := by
      have inst : IsProbabilityMeasure (productEquilibrium d lam ρ) :=
        isProbabilityMeasure_productEquilibrium d hpos hinf ρ
      have huniv : productEquilibrium d lam ρ Set.univ = 1 :=
        @measure_univ _ _ (productEquilibrium d lam ρ) inst
      have hpart : productEquilibrium d lam ρ {η | η x = 0} +
          productEquilibrium d lam ρ {η | η x ≠ 0} = 1 := by
        have hdisj : Disjoint {η : (Fin d → ℤ) → ℕ | η x = 0} {η | η x ≠ 0} := by
          rw [Set.disjoint_iff]
          intro η ⟨h1, h2⟩
          exact h2 h1
        have hm2 : MeasurableSet {η : (Fin d → ℤ) → ℕ | η x ≠ 0} :=
          ((measurable_pi_apply x) (measurableSet_singleton 0)).compl
        rw [← measure_union hdisj hm2]
        convert huniv using 2
        ext η
        simp [em]
      have h0eq : productEquilibrium d lam ρ {η | η x = 0} = 1 := by
        rw [productEquilibrium_eval_eq d hpos hinf ρ x 0, singleSiteMass_apply, ← hφ0,
          partitionTerm_zero, partitionFunction_zero, div_one, ENNReal.ofReal_one]
      rw [h0eq] at hpart
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hpart.trans (add_zero 1).symm)
    have hae : ∀ᵐ η ∂(productEquilibrium d lam ρ), lam (η x) * F η = 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun η hη ↦ ?_) hzero
      intro hx0
      exact hη (by simp [hx0, h0])
    exact integral_eq_zero_of_ae hae
  · have hlam_nn : ∀ k : ℕ, 0 ≤ lam k := fun k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [h0]
      · exact (hpos k hk).le
    have hpos_cov := lintegral_changeOfVariables_productEquilibrium d h0 hpos hinf ρ x
      (F := fun η ↦ ENNReal.ofReal (F η)) (ENNReal.measurable_ofReal.comp hF)
    have hneg_cov := lintegral_changeOfVariables_productEquilibrium d h0 hpos hinf ρ x
      (F := fun η ↦ ENNReal.ofReal (-F η)) (ENNReal.measurable_ofReal.comp hF.neg)
    have hmul_pos : (fun η ↦ ENNReal.ofReal (lam (η x)) * ENNReal.ofReal (F η)) =
        fun η ↦ ENNReal.ofReal (lam (η x) * F η) := by
      ext η; exact (ENNReal.ofReal_mul (hlam_nn (η x))).symm
    have hmul_neg : (fun η ↦ ENNReal.ofReal (lam (η x)) * ENNReal.ofReal (-F η)) =
        fun η ↦ ENNReal.ofReal (-(lam (η x) * F η)) := by
      ext η; rw [← ENNReal.ofReal_mul (hlam_nn (η x)), mul_neg]
    rw [hmul_pos] at hpos_cov
    rw [hmul_neg] at hneg_cov
    have hfin_pos_rhs : ∫⁻ η, ENNReal.ofReal (lam (η x) * F η) ∂(productEquilibrium d lam ρ) < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun η ↦ Real.ofReal_le_eNorm _) hInt.hasFiniteIntegral
    have hfin_neg_rhs :
        ∫⁻ η, ENNReal.ofReal (-(lam (η x) * F η)) ∂(productEquilibrium d lam ρ) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun η ↦ ?_) hInt.hasFiniteIntegral
      simpa [eNorm_neg] using Real.ofReal_le_eNorm (-(lam (η x) * F η))
    have hφ_ne_zero : ENNReal.ofReal (fugacity lam ρ) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hφ_pos).ne'
    have hfin_pos_lhs :
        ∫⁻ η, ENNReal.ofReal (F (Function.update η x (η x + 1)))
          ∂(productEquilibrium d lam ρ) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hφ_ne_zero] at hpos_cov
      exact hfin_pos_rhs.ne hpos_cov.symm
    have hfin_neg_lhs :
        ∫⁻ η, ENNReal.ofReal (-F (Function.update η x (η x + 1)))
          ∂(productEquilibrium d lam ρ) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hφ_ne_zero] at hneg_cov
      exact hfin_neg_rhs.ne hneg_cov.symm
    have hupd_meas : Measurable (fun η : (Fin d → ℤ) → ℕ ↦ Function.update η x (η x + 1)) := by
      refine Measurable.of_eval fun y ↦ ?_
      by_cases hy : y = x
      · subst hy; simpa using (@measurable_pi_apply (Fin d → ℤ) (fun _ ↦ ℕ) _ y).add_const 1
      · simpa [Function.update, hy] using @measurable_pi_apply (Fin d → ℤ) (fun _ ↦ ℕ) _ y
    have hInt_lhs : Integrable (fun η ↦ F (Function.update η x (η x + 1)))
        (productEquilibrium d lam ρ) := by
      refine ⟨(hF.comp hupd_meas).aestronglyMeasurable, ?_⟩
      have hle : ∀ η, ‖F (Function.update η x (η x + 1))‖ₑ ≤
          ENNReal.ofReal (F (Function.update η x (η x + 1))) +
          ENNReal.ofReal (-F (Function.update η x (η x + 1))) := by
        intro η
        rcases le_total 0 (F (Function.update η x (η x + 1))) with h | h
        · rw [Real.eNorm_eq_ofReal h]; exact le_self_add
        · rw [← eNorm_neg, Real.eNorm_eq_ofReal (neg_nonneg.mpr h)]; exact le_add_self
      exact lt_of_le_of_lt (lintegral_mono hle)
        (by rw [lintegral_add_left (f := fun η ↦ ENNReal.ofReal (F (Function.update η x (η x + 1))))
              (ENNReal.measurable_ofReal.comp (hF.comp hupd_meas))
              (fun η ↦ ENNReal.ofReal (-F (Function.update η x (η x + 1))))]
            exact ENNReal.add_lt_top.mpr ⟨hfin_pos_lhs, hfin_neg_lhs⟩)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt_lhs,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt]
    have h1 := congrArg ENNReal.toReal hpos_cov
    have h2 := congrArg ENNReal.toReal hneg_cov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ_nn] at h1 h2
    linarith

/-! ### Section 6: Superlinear Convex Exponential Integrability -/

/-- For any zero-range jump rate $\lambda$ with $\lambda(k) > 0$ ($k > 0$) and
$\lambda(k) \to \infty$, there exists a superlinear nonnegative convex function
$w : \mathbb{R} \to \mathbb{R}$ with $w(0) = 0$ such that $\exp(\theta w(\eta(0)))$ is
$\nu_\rho$-integrable for every $\rho \ge 0$ and some $\theta > 0$ (in fact $\theta = 1$). -/
theorem exists_convex_superlinear_expIntegrable (d : ℕ) {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) :
    ∃ w : ℝ → ℝ,
      ConvexOn ℝ (Set.Ici 0) w ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ w x) ∧
      w 0 = 0 ∧
      Tendsto (fun x : ℝ ↦ w x / x) atTop atTop ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ∃ θ : ℝ, 0 < θ ∧
        Integrable (fun η : (Fin d → ℤ) → ℕ ↦ Real.exp (θ * w (η 0)))
          (productEquilibrium d lam ρ) := by
  let b : ℕ → ℝ := fun l ↦ max 1 (sInf (lam '' Set.Ici (l + 1)))
  have hbdd : ∀ l : ℕ, BddBelow (lam '' Set.Ici (l + 1)) := by
    intro l
    refine ⟨0, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact (hpos k (Nat.lt_of_lt_of_le (Nat.succ_pos l) hk)).le
  have hne : ∀ l : ℕ, (lam '' Set.Ici (l + 1)).Nonempty :=
    fun l ↦ ⟨lam (l + 1), l + 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hb_ge1 : ∀ l : ℕ, 1 ≤ b l := fun l ↦ le_max_left _ _
  have hb_mono : Monotone b := by
    intro l₁ l₂ h12
    refine max_le_max_left 1 (csInf_le_csInf (hbdd l₁) (hne l₂) ?_)
    exact Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.add_le_add_right h12 1))
  have hb_inf : Tendsto b atTop atTop := by
    rw [tendsto_atTop_atTop] at hinf ⊢
    intro M
    obtain ⟨N, hN⟩ := hinf M
    refine ⟨N, fun l hl ↦ le_trans ?_ (le_max_right 1 _)⟩
    refine le_csInf (hne l) ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hN k (le_trans hl (le_trans (Nat.le_succ l) hk))
  have hb_le_lam : ∀ᶠ l : ℕ in atTop, b l ≤ lam (l + 1) := by
    rw [tendsto_atTop_atTop] at hinf
    obtain ⟨N, hN⟩ := hinf 1
    rw [Filter.eventually_atTop]
    refine ⟨N, fun l hl ↦ max_le (hN (l + 1) (by omega)) ?_⟩
    exact csInf_le (hbdd l) ⟨l + 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  let u : ℕ → ℝ := fun l ↦ (1 / 2 : ℝ) * Real.log (b l)
  have hu_nn : ∀ l : ℕ, 0 ≤ u l := fun l ↦
    mul_nonneg (by positivity) (Real.log_nonneg (hb_ge1 l))
  have hu_mono : Monotone u := fun l₁ l₂ h12 ↦
    mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_lt_of_le zero_lt_one (hb_ge1 l₁))
      (hb_mono h12)) (by positivity)
  have hu_inf : Tendsto u atTop atTop := by
    have hlog : Tendsto (fun l : ℕ ↦ Real.log (b l)) atTop atTop :=
      Real.tendsto_log_atTop.comp hb_inf
    simpa [u] using hlog.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2)
  let W : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, u i
  let L : ℕ → ℝ → ℝ := fun k x ↦ W k + (x - (k : ℝ)) * u k
  let w : ℝ → ℝ := fun x ↦ L ⌊max x 0⌋₊ (max x 0)
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := fun k ↦ Finset.sum_nonneg fun i _ ↦ hu_nn i
  have hL_le_w : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → L k x ≤ w x := by
    intro k x hx
    have hmx : max x 0 = x := max_eq_left hx
    set n := ⌊x⌋₊
    have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx
    have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    dsimp only [w]
    rw [hmx]
    change L k x ≤ L n x
    simp only [L, W]
    rcases le_total k n with hkn | hnk
    · have hsum_split : ∑ i ∈ Finset.range n, u i =
          (∑ i ∈ Finset.range k, u i) + ∑ i ∈ Finset.Ico k n, u i := by
        rw [Finset.sum_range_add_sum_Ico u hkn]
      have h1 : (n - k : ℕ) * u k ≤ ∑ i ∈ Finset.Ico k n, u i := by
        calc
          ((n - k : ℕ) : ℝ) * u k = ∑ _i ∈ Finset.Ico k n, u k := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.Ico k n, u i :=
            Finset.sum_le_sum fun i hi ↦ hu_mono (Finset.mem_Ico.mp hi).1
      have h2 : (x - (n : ℝ)) * u k ≤ (x - (n : ℝ)) * u n :=
        mul_le_mul_of_nonneg_left (hu_mono hkn) (sub_nonneg.mpr hn_le)
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
      rw [hcast] at h1
      linarith
    · have hsum_split : ∑ i ∈ Finset.range k, u i =
          (∑ i ∈ Finset.range n, u i) + ∑ i ∈ Finset.Ico n k, u i := by
        rw [Finset.sum_range_add_sum_Ico u hnk]
      rcases eq_or_lt_of_le hnk with rfl | hnk_lt
      · exact le_rfl
      · have hn1_le : n + 1 ≤ k := hnk_lt
        have hIco : ∑ i ∈ Finset.Ico n k, u i = u n + ∑ i ∈ Finset.Ico (n + 1) k, u i := by
          rw [← Finset.sum_eq_sum_Ico_succ_bot hnk_lt]
        have h1 : ∑ i ∈ Finset.Ico (n + 1) k, u i ≤ ((k - (n + 1) : ℕ) : ℝ) * u k := by
          calc
            ∑ i ∈ Finset.Ico (n + 1) k, u i ≤ ∑ _i ∈ Finset.Ico (n + 1) k, u k :=
              Finset.sum_le_sum fun i hi ↦ hu_mono (Finset.mem_Ico.mp hi).2.le
            _ = ((k - (n + 1) : ℕ) : ℝ) * u k := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have h2 : ((n : ℝ) + 1 - x) * u n ≤ ((n : ℝ) + 1 - x) * u k :=
          mul_le_mul_of_nonneg_left (hu_mono hnk) (by linarith)
        have hcast : ((k - (n + 1) : ℕ) : ℝ) = (k : ℝ) - ((n : ℝ) + 1) := by
          rw [Nat.cast_sub hn1_le]; push_cast; ring
        rw [hcast] at h1
        linarith
  have hw_conv : ConvexOn ℝ (Set.Ici 0) w := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hz : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    set n := ⌊a * x + b * y⌋₊
    have hwz : w (a * x + b * y) = L n (a * x + b * y) := by
      simp only [w, max_eq_left hz, n]
    have haff : L n (a * x + b * y) = a * L n x + b * L n y := by
      simp only [L]
      calc
        W n + (a * x + b * y - (n : ℝ)) * u n
            = (a + b) * W n + (a * x + b * y - (a + b) * (n : ℝ)) * u n := by rw [hab]; ring
        _ = a * (W n + (x - (n : ℝ)) * u n) + b * (W n + (y - (n : ℝ)) * u n) := by ring
    calc
      w (a • x + b • y) = L n (a * x + b * y) := by simpa [smul_eq_mul] using hwz
      _ = a * L n x + b * L n y := haff
      _ ≤ a * w x + b * w y :=
        add_le_add (mul_le_mul_of_nonneg_left (hL_le_w n x hx) ha)
          (mul_le_mul_of_nonneg_left (hL_le_w n y hy) hb)
      _ = a • w x + b • w y := by simp [smul_eq_mul]
  have hw_nat : ∀ k : ℕ, w (k : ℝ) = W k := by
    intro k
    have hmax : max (k : ℝ) 0 = (k : ℝ) := max_eq_left (Nat.cast_nonneg k)
    simp only [w, hmax, Nat.floor_natCast, L, sub_self, zero_mul, add_zero]
  have hw_zero : w 0 = 0 := by
    simpa [W] using hw_nat 0
  have hw_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ w x := by
    intro x hx
    simp only [w, max_eq_left hx, L]
    exact add_nonneg (hW_nn _) (mul_nonneg (sub_nonneg.mpr (Nat.floor_le hx)) (hu_nn _))
  have hw_super : Tendsto (fun x : ℝ ↦ w x / x) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    let M' : ℝ := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right M 0
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hu_inf (2 * M')
    refine ⟨max 1 (2 * (K : ℝ)), fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hx)
    have hx_ge : 2 * (K : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have hle := hL_le_w K x hx_pos.le
    have h1 : M' * x ≤ L K x := by
      simp only [L]
      have hxK : x / 2 ≤ x - (K : ℝ) := by linarith
      have huK : 2 * M' ≤ u K := hK K le_rfl
      have hmul : (x / 2) * (2 * M') ≤ (x - (K : ℝ)) * u K :=
        mul_le_mul hxK huK (by positivity) (by linarith)
      linarith [hW_nn K]
    rw [le_div_iff₀ hx_pos]
    exact le_trans (mul_le_mul_of_nonneg_right (le_max_left M 0) hx_pos.le) (le_trans h1 hle)
  refine ⟨w, hw_conv, hw_nn, hw_zero, hw_super, fun ρ hρ ↦ ⟨1, zero_lt_one, ?_⟩⟩
  have inst : IsProbabilityMeasure (singleSiteEquilibrium lam ρ) :=
    isProbabilityMeasure_singleSiteEquilibrium hpos hinf ρ
  set φ := fugacity lam ρ
  have hφ_nn : 0 ≤ φ := fugacity_nonneg hpos hinf ρ
  have hZ_pos : 0 < partitionFunction lam φ := partitionFunction_pos hpos hinf hφ_nn
  -- Prove summability of exp(W k) * partitionTerm lam φ k via ratio test
  have hsum_exp : Summable (fun k : ℕ ↦ Real.exp (W k) * partitionTerm lam φ k) := by
    rw [Filter.eventually_atTop] at hb_le_lam
    obtain ⟨N₁, hN₁⟩ := hb_le_lam
    have hexp_inf : Tendsto (fun k : ℕ ↦ Real.exp (u k)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hu_inf
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp hexp_inf (2 * φ)
    let K : ℕ := max N₁ N₂
    have hle : ∀ j : ℕ,
        Real.exp (W (K + j)) * partitionTerm lam φ (K + j) ≤
          (Real.exp (W K) * partitionTerm lam φ K) * (1 / 2 : ℝ) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← Nat.add_assoc, pow_succ, ← mul_assoc]
        set n := K + j
        have hW_succ : W (n + 1) = W n + u n := Finset.sum_range_succ u n
        have hlam_ge : b n ≤ lam (n + 1) :=
          hN₁ n (le_trans (le_max_left _ _) (Nat.le_add_right K j))
        have hexp_ge : 2 * φ ≤ Real.exp (u n) :=
          hN₂ n (le_trans (le_max_right _ _) (Nat.le_add_right K j))
        have hexp_sq : Real.exp (u n) * Real.exp (u n) = b n := by
          rw [← Real.exp_add]
          have h2u : u n + u n = Real.log (b n) := by simp only [u]; ring
          rw [h2u, Real.exp_log (lt_of_lt_of_le zero_lt_one (hb_ge1 n))]
        have hratio : Real.exp (u n) * φ / lam (n + 1) ≤ 1 / 2 := by
          have hlam_pos : 0 < lam (n + 1) := hpos (n + 1) (Nat.succ_pos n)
          rw [div_le_div_iff₀ hlam_pos (by positivity : (0 : ℝ) < 2)]
          have h1 : Real.exp (u n) * (2 * φ) ≤ Real.exp (u n) * Real.exp (u n) :=
            mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le
          linarith
        have hstep_eq : Real.exp (W (n + 1)) * partitionTerm lam φ (n + 1) =
            (Real.exp (W n) * partitionTerm lam φ n) * (Real.exp (u n) * φ / lam (n + 1)) := by
          rw [hW_succ, Real.exp_add, partitionTerm_succ]
          ring
        rw [hstep_eq]
        exact mul_le_mul ih hratio
          (div_nonneg (mul_nonneg (Real.exp_pos _).le hφ_nn) (hpos (n + 1) (Nat.succ_pos n)).le)
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (partitionTerm_nonneg hpos hφ_nn K))
            (by positivity))
    have hgeom : Summable (fun j : ℕ ↦
        (Real.exp (W K) * partitionTerm lam φ K) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hshift : Summable (fun j : ℕ ↦ Real.exp (W (j + K)) * partitionTerm lam φ (j + K)) := by
      have h0 := Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (Real.exp_pos _).le (partitionTerm_nonneg hpos hφ_nn _)) hle hgeom
      simpa [Nat.add_comm] using h0
    exact (summable_nat_add_iff K).mp hshift
  -- Pull back integrability along coordinate evaluation at 0 : Fin d → ℤ
  have hmp := @measurePreserving_eval_infinitePi _ _ _
    (fun _ : Fin d → ℤ ↦ singleSiteEquilibrium lam ρ) (fun _ ↦ inst) (0 : Fin d → ℤ)
  have hInt1 : Integrable (fun k : ℕ ↦ Real.exp (1 * w (k : ℝ))) (singleSiteEquilibrium lam ρ) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hl : ∫⁻ k, ‖Real.exp (1 * w (k : ℝ))‖ₑ ∂(singleSiteEquilibrium lam ρ) =
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (W k) *
          (partitionTerm lam φ k / partitionFunction lam φ)) := by
      rw [lintegral_singleSiteEquilibrium]
      congr 1; ext k
      rw [one_mul, hw_nat k, Real.eNorm_eq_ofReal (Real.exp_pos _).le, singleSiteMass_apply,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [hl, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (Real.exp_pos _).le
        (div_nonneg (partitionTerm_nonneg hpos hφ_nn k) hZ_pos.le))
      (by convert hsum_exp.div_const (partitionFunction lam φ) using 1; ext k; ring)]
    exact ENNReal.ofReal_lt_top
  exact hmp.integrable_comp_of_integrable hInt1

/-! ### Section 7: Positive and Negative Witnesses -/

/-- Positive witness: independent random walks ($\lambda(k) = k$) satisfy `JumpRateSublinear`. -/
theorem jumpRateSublinear_natCast : JumpRateSublinear (fun k : ℕ ↦ (k : ℝ)) := by
  refine ⟨by simp, fun k hk ↦ Nat.cast_pos.mpr hk, 1, zero_le_one, fun k k' _ ↦ by linarith⟩

/-- Positive witness: independent random walks ($\lambda(k) = k$) satisfy `JumpRateSpectralGap`. -/
theorem jumpRateSpectralGap_natCast : JumpRateSpectralGap (fun k : ℕ ↦ (k : ℝ)) := by
  refine ⟨fun k₁ k₂ h ↦ Nat.cast_le.mpr h, 1, 1, zero_lt_one, fun n ↦ by push_cast; linarith⟩

/-- For $\lambda(k) = k$, the generalized factorial equals $k!$. -/
theorem factorialRate_natCast (k : ℕ) :
    factorialRate (fun n : ℕ ↦ (n : ℝ)) k = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [factorialRate_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- For $\lambda(k) = k$, the partition function is $Z(\varphi) = e^\varphi$. -/
theorem partitionFunction_natCast (φ : ℝ) :
    partitionFunction (fun n : ℕ ↦ (n : ℝ)) φ = Real.exp φ := by
  rw [partitionFunction_apply, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  congr 1; ext k
  rw [partitionTerm_apply, factorialRate_natCast]

/-- For $\lambda(k) = k$, the mean density is the identity $R(\varphi) = \varphi$. -/
theorem meanDensity_natCast (φ : ℝ) :
    meanDensity (fun n : ℕ ↦ (n : ℝ)) φ = φ := by
  have hpos : ∀ k : ℕ, 0 < k → 0 < (k : ℝ) := fun _ hk ↦ Nat.cast_pos.mpr hk
  have hinf : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rw [meanDensity_apply, tsum_lam_mul_partitionTerm (by simp) hpos hinf φ,
    partitionFunction_natCast, mul_div_cancel_right₀ _ (Real.exp_pos φ).ne']

/-- For $\lambda(k) = k$, the inverse fugacity is $\varphi(\rho) = \rho$ for all $\rho \ge 0$. -/
theorem fugacity_natCast {ρ : ℝ} (hρ : 0 ≤ ρ) :
    fugacity (fun n : ℕ ↦ (n : ℝ)) ρ = ρ := by
  have hpos : ∀ k : ℕ, 0 < k → 0 < (k : ℝ) := fun _ hk ↦ Nat.cast_pos.mpr hk
  have hinf : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa [meanDensity_natCast] using fugacity_meanDensity hpos hinf hρ

/-- Negative witness: the constant nonzero jump rate $\lambda(k) = \mathbf{1}_{k > 0}$ satisfies
`JumpRateSublinear`. -/
theorem jumpRateSublinear_indicator :
    JumpRateSublinear (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else 1) := by
  refine ⟨by simp, fun k hk ↦ by simp [hk.ne'], 1, zero_le_one, fun k k' hkk' ↦ ?_⟩
  by_cases hk : k = 0 <;> by_cases hk' : k' = 0
  · simp [hk, hk']
  · simp only [hk, ↓reduceIte, hk', sub_zero, Nat.cast_zero, one_mul]
    exact_mod_cast Nat.pos_of_ne_zero hk'
  · omega
  · simp only [hk, ↓reduceIte, hk', sub_self, one_mul]
    exact sub_nonneg.mpr (Nat.cast_le.mpr hkk')

/-- Negative witness: the bounded jump rate $\lambda(k) = \mathbf{1}_{k > 0}$ fails
`JumpRateSpectralGap`. -/
theorem not_jumpRateSpectralGap_indicator :
    ¬ JumpRateSpectralGap (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else 1) := by
  rintro ⟨_, k, δ, hδ, hstep⟩
  have h1 := hstep 1
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.add_eq_zero_iff, false_and] at h1
  linarith

end

end ProbabilityTheory.ZeroRange
