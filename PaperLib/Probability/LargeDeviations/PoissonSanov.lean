module

public import PaperLib.Probability.LargeDeviations.InverseContraction
public import PaperLib.Probability.LargeDeviations.PoissonMeasureEntropy
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Sanov's Theorem for Scaled Poisson Random Measures on Polish Borel Spaces

This module establishes Sanov's large deviation principle on `MeasureTheory.FiniteMeasure E` for a
Polish Borel space `E` equipped with the topology of weak convergence and the Giry subtype
measurable structure:

1. **Exponential tightness (`isExponentiallyTight_poissonEmpiricalLaw`)**: if `ε i → 0`,
   `ε i > 0` eventually, `ε i • Λ i → ν` in `FiniteMeasure E`, and `{ε i • Λ i | i ∈ S}` is
   uniformly tight on some `S ∈ l`, then `poissonEmpiricalLaw (ε i) (Λ i)` is exponentially tight
   at speed `ε`.
2. **Weak and full Poisson–Sanov LDPs (`hasWeakLDP_poissonEmpiricalLaw`,
   `hasLDP_poissonEmpiricalLaw`, `hasLDP_poissonEmpiricalLaw_smul`,
   `hasLDP_poissonEmpiricalLaw_nat`, `hasLDP_poissonEmpiricalLaw_real_of_continuousOn`)**: full
   large deviation principle with good rate function `ω ↦ klDiv ω ν` for general filter-indexed,
   proportional (`ε i • Λ i = ν`), sequential (`ℕ`), and continuous-parameter (`ℝ`) scaled
   Poisson random measures.
3. **Mass nonconservation and concrete examples (`not_hasLDP_poissonEmpiricalLaw_mass_one`,
   `hasLDP_poissonEmpiricalLaw_gaussianReal`,
   `not_hasLDP_poissonEmpiricalLaw_gaussianReal_mass_one`)**: explicit disproof showing that
   restricting the Kullback–Leibler rate function to total mass `1` fails whenever `ν ≠ 0`,
   together with concrete Gaussian examples on `ℝ`.

## Main declarations

- `ProbabilityTheory.isExponentiallyTight_poissonEmpiricalLaw`
- `ProbabilityTheory.hasWeakLDP_poissonEmpiricalLaw`,
  `ProbabilityTheory.hasLDP_poissonEmpiricalLaw`,
  `ProbabilityTheory.hasLDP_poissonEmpiricalLaw_smul`,
  `ProbabilityTheory.hasLDP_poissonEmpiricalLaw_nat`,
  `ProbabilityTheory.hasLDP_poissonEmpiricalLaw_real_of_continuousOn`
- `ProbabilityTheory.not_hasLDP_poissonEmpiricalLaw_mass_one`,
  `ProbabilityTheory.hasLDP_poissonEmpiricalLaw_gaussianReal`,
  `ProbabilityTheory.not_hasLDP_poissonEmpiricalLaw_gaussianReal_mass_one`
-/

public section

noncomputable section

open TauCeti.Probability MeasureTheory InformationTheory Filter Topology Set Function
  BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### 1. Sanov's Large Deviation Principle for Scaled Poisson Empirical Measures -/

section PoissonSanovPolish

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

omit [PolishSpace E] [MeasurableSpace E] [BorelSpace E] in
private def expBCF (f : E →ᵇ ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x ↦ Real.exp (f x),
    Real.continuous_exp.comp f.continuous⟩ (2 * Real.exp ‖f‖) fun x y ↦ by
    rw [Real.dist_eq]
    have hb : ∀ z, Real.exp (f z) ≤ Real.exp ‖f‖ := fun z ↦
      Real.exp_le_exp.2 ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm z))
    have h0x : (0 : ℝ) ≤ Real.exp (f x) := (Real.exp_pos _).le
    have h0y : (0 : ℝ) ≤ Real.exp (f y) := (Real.exp_pos _).le
    calc |Real.exp (f x) - Real.exp (f y)|
        ≤ |Real.exp (f x)| + |Real.exp (f y)| := abs_sub _ _
      _ = Real.exp (f x) + Real.exp (f y) := by rw [abs_of_nonneg h0x, abs_of_nonneg h0y]
      _ ≤ 2 * Real.exp ‖f‖ := by linarith [hb x, hb y]

omit [PolishSpace E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
private lemma expBCF_apply (f : E →ᵇ ℝ) (x : E) : expBCF f x = Real.exp (f x) := rfl

omit [PolishSpace E] [MeasurableSpace E] [BorelSpace E] in
private def expSubOneBCF (f : E →ᵇ ℝ) : E →ᵇ ℝ := expBCF f - BoundedContinuousFunction.const E 1

omit [PolishSpace E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
private lemma expSubOneBCF_apply (f : E →ᵇ ℝ) (x : E) :
    expSubOneBCF f x = Real.exp (f x) - 1 := rfl

omit [PolishSpace E] in
private lemma integral_withDensity_expBCF (τ : FiniteMeasure E) (f φ : E →ᵇ ℝ) :
    ∫ x, φ x ∂((τ : Measure E).withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) =
      ∫ x, (expBCF f * φ) x ∂(τ : Measure E) := by
  rw [integral_withDensity_eq_integral_toReal_smul f.continuous.measurable.exp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul])

private lemma tsum_inv_two_pow_add_two :
    (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)) = (2 : ℝ≥0∞)⁻¹ := by
  have hhalf : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by finiteness)
      (by rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])
  have hcongr : (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)) =
      fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ 2 * ((2 : ℝ≥0∞)⁻¹) ^ k :=
    funext fun k ↦ by rw [pow_add, mul_comm]
  rw [hcongr, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hhalf, sq, mul_assoc]
  have h20 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top
  have h2t : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 two_ne_zero
  rw [ENNReal.mul_inv_cancel h20 h2t, mul_one]

/-- **Exponential tightness of scaled Poisson empirical measure laws on Polish Borel spaces.**
Whenever `ε i → 0` (`∀ᶠ i in l, 0 < ε i`), `ε i • Λ i → ν` in `FiniteMeasure E`, and
`{ε i • Λ i | i ∈ S}` is uniformly tight on some `S ∈ l`, the laws `poissonEmpiricalLaw (ε i) (Λ i)`
are exponentially tight at speed `ε`. -/
theorem isExponentiallyTight_poissonEmpiricalLaw {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {Λ : ι → FiniteMeasure E}
    {ν : FiniteMeasure E} (hΛ : Tendsto (fun i ↦ ε i • Λ i) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet {((ε i • Λ i : FiniteMeasure E) : Measure E) | i ∈ S}) :
    IsExponentiallyTight l ε (fun i ↦ poissonEmpiricalLaw (ε i) (Λ i)) := by
  rw [isExponentiallyTight_def]; intro M
  obtain ⟨S, hSl, hStight⟩ := htight
  set L : ℝ := (M : ℝ) + 1
  let B : ℝ≥0 := ν.mass + 1
  have hmass_ev : ∀ᶠ i in l, (ε i • Λ i).mass ≤ B :=
    (FiniteMeasure.continuous_mass.continuousAt.tendsto.comp hΛ).eventually
      (Iic_mem_nhds (lt_add_of_pos_right ν.mass zero_lt_one))
  have hε_le_one : ∀ᶠ i in l, ε i ≤ 1 := hε.eventually (Iic_mem_nhds zero_lt_one)
  let t : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) * (L + 1 + (k + 2 : ℝ) * Real.log 2)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ mul_pos (by positivity) (add_pos_of_pos_of_nonneg
    (by dsimp [L]; positivity) (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))))
  have hexp_sub_pos : ∀ k, 0 < Real.exp (t k) - 1 :=
    fun k ↦ sub_pos.2 (Real.one_lt_exp_iff.2 (ht_pos k))
  choose C hC_comp hC_meas using fun k : ℕ ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hStight
      (ENNReal.ofReal (Real.exp (t k) - 1)⁻¹) (ENNReal.ofReal_pos.2 (inv_pos.2 (hexp_sub_pos k)))
  let B₀ : ℝ≥0 := Real.toNNReal ((Real.exp 1 - 1) * (B : ℝ) + L + Real.log 2)
  have hB₀_coe : (B₀ : ℝ) = (Real.exp 1 - 1) * (B : ℝ) + L + Real.log 2 := Real.coe_toNNReal _ (by
    have : 0 ≤ Real.exp 1 - 1 := sub_nonneg.2 (Real.one_le_exp zero_le_one)
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [L]; positivity)
  let S₀ : Set (FiniteMeasure E) :=
    {ω : FiniteMeasure E | ω.mass ≤ B₀ ∧ ∀ k : ℕ, (ω : Measure E) (C k)ᶜ ≤ ((k + 1 : ℝ≥0∞))⁻¹}
  have hS₀_tight : IsTightMeasureSet {(ω : Measure E) | ω ∈ S₀} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro η hη
    rcases eq_or_ne η ∞ with rfl | hη_top
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    have hη_real : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    obtain ⟨k, hk⟩ := exists_nat_gt η.toReal⁻¹
    refine ⟨C k, hC_comp k, fun _ ⟨ω, hω, hEq⟩ ↦ hEq ▸ (hω.2 k).trans ?_⟩
    rw [← ENNReal.ofReal_toReal hη_top,
      show ((k + 1 : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((k + 1 : ℝ))⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg k)
          zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]]
    exact ENNReal.ofReal_le_ofReal
      ((inv_le_comm₀ (by positivity) hη_real).2 (hk.le.trans (by linarith)))
  let K : Set (FiniteMeasure E) := closure S₀
  have hK_comp : IsCompact K :=
    TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le hS₀_tight fun _ hω ↦ hω.1
  refine ⟨K, hK_comp, ?_⟩
  have hev_bound : ∀ᶠ i in l, poissonEmpiricalLaw (ε i) (Λ i) Kᶜ ≤
      ENNReal.ofReal (Real.exp ((-L) / (ε i : ℝ))) := by
    filter_upwards [hSl, hε_pos, hε_le_one, hmass_ev] with i hiS hi_pos hi_le1 hi_mass
    have hs_pos : (0 : ℝ) < (ε i : ℝ) := mod_cast hi_pos
    have hs_inv_ge1 : (1 : ℝ) ≤ (ε i : ℝ)⁻¹ := (one_le_inv₀ hs_pos).2 (mod_cast hi_le1)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hdiv_eq : (-L) / (ε i : ℝ) = -(ε i : ℝ)⁻¹ * L := by ring
    have hsub_compl : Kᶜ ⊆ {ω : FiniteMeasure E | (B₀ : ℝ) < (ω : Measure E).real univ} ∪
        ⋃ k : ℕ, {ω : FiniteMeasure E | ((k + 1 : ℝ))⁻¹ < (ω : Measure E).real (C k)ᶜ} := by
      intro ω hωK
      have hωS₀ : ω ∉ S₀ := fun h ↦ hωK (subset_closure h)
      simp only [S₀, mem_ofPred_eq, not_and_or, not_forall, not_le] at hωS₀
      rcases hωS₀ with hB₀ | ⟨k, hk⟩
      · left; simp only [mem_ofPred_eq, Measure.real, ← ω.ennreal_mass, ENNReal.coe_toReal]
        exact_mod_cast hB₀
      · right; refine mem_iUnion.2 ⟨k, ?_⟩
        rw [mem_ofPred_eq, Measure.real]
        refine (ENNReal.ofReal_lt_iff_lt_toReal (inv_nonneg.2 (by positivity))
          (measure_ne_top _ _)).1 ?_
        rwa [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg k)
          zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    have h_univ : poissonEmpiricalLaw (ε i) (Λ i)
        {ω : FiniteMeasure E | (B₀ : ℝ) < (ω : Measure E).real univ} ≤
        ENNReal.ofReal (Real.exp ((-L) / (ε i : ℝ))) * (2 : ℝ≥0∞)⁻¹ := by
      refine (poissonEmpiricalLaw_measureReal_gt_le hi_pos (Λ i) MeasurableSet.univ zero_lt_one
        (B₀ : ℝ)).trans ?_
      have hreal_B : ((ε i • Λ i : FiniteMeasure E) : Measure E).real univ ≤ (B : ℝ) := by
        rw [Measure.real, ← (ε i • Λ i).ennreal_mass, ENNReal.coe_toReal]; exact_mod_cast hi_mass
      have hexp1_nn : 0 ≤ Real.exp 1 - 1 := sub_nonneg.2 (Real.one_le_exp zero_le_one)
      have hdiff : L + Real.log 2 ≤ 1 * (B₀ : ℝ) -
          (Real.exp 1 - 1) * ((ε i • Λ i : FiniteMeasure E) : Measure E).real univ := by
        rw [hB₀_coe]; nlinarith
      have hexp_le : -(ε i : ℝ)⁻¹ * (1 * (B₀ : ℝ) - (Real.exp 1 - 1) *
            ((ε i • Λ i : FiniteMeasure E) : Measure E).real univ) ≤
          (-L) / (ε i : ℝ) - Real.log 2 := by
        calc -(ε i : ℝ)⁻¹ * (1 * (B₀ : ℝ) - (Real.exp 1 - 1) *
                ((ε i • Λ i : FiniteMeasure E) : Measure E).real univ)
            ≤ -(ε i : ℝ)⁻¹ * (L + Real.log 2) :=
              mul_le_mul_of_nonpos_left hdiff (neg_nonpos.2 (inv_nonneg.2 hs_pos.le))
          _ ≤ (-L) / (ε i : ℝ) - Real.log 2 := by rw [hdiv_eq]; nlinarith
      refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp_le)).trans_eq ?_
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
        ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    have h_k : ∀ k : ℕ, poissonEmpiricalLaw (ε i) (Λ i)
        {ω : FiniteMeasure E | ((k + 1 : ℝ))⁻¹ < (ω : Measure E).real (C k)ᶜ} ≤
        ENNReal.ofReal (Real.exp ((-L) / (ε i : ℝ))) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := fun k ↦ by
      refine (poissonEmpiricalLaw_measureReal_gt_le hi_pos (Λ i)
        (hC_comp k).isClosed.measurableSet.compl (ht_pos k) ((k + 1 : ℝ))⁻¹).trans ?_
      have htail_k : ((ε i • Λ i : FiniteMeasure E) : Measure E).real (C k)ᶜ ≤
          (Real.exp (t k) - 1)⁻¹ :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC_meas k _ ⟨i, hiS, rfl⟩)).trans
          (ENNReal.toReal_ofReal (inv_nonneg.2 (hexp_sub_pos k).le)).le
      have htu : t k * ((k + 1 : ℝ))⁻¹ = L + 1 + (k + 2 : ℝ) * Real.log 2 := by
        dsimp [t]; field_simp [show (k + 1 : ℝ) ≠ 0 by positivity]
      have hprod_le : (Real.exp (t k) - 1) *
          ((ε i • Λ i : FiniteMeasure E) : Measure E).real (C k)ᶜ ≤ 1 :=
        (mul_le_mul_of_nonneg_left htail_k (hexp_sub_pos k).le).trans_eq
          (mul_inv_cancel₀ (hexp_sub_pos k).ne')
      have hdiff : L + (k + 2 : ℝ) * Real.log 2 ≤ t k * ((k + 1 : ℝ))⁻¹ -
          (Real.exp (t k) - 1) * ((ε i • Λ i : FiniteMeasure E) : Measure E).real (C k)ᶜ := by
        linarith
      have hexp_le : -(ε i : ℝ)⁻¹ * (t k * ((k + 1 : ℝ))⁻¹ -
          (Real.exp (t k) - 1) * ((ε i • Λ i : FiniteMeasure E) : Measure E).real (C k)ᶜ) ≤
          (-L) / (ε i : ℝ) - ((k + 2 : ℕ) : ℝ) * Real.log 2 := by
        have hknonneg : 0 ≤ (k + 2 : ℝ) * Real.log 2 := mul_nonneg (by positivity) hlog2
        calc -(ε i : ℝ)⁻¹ * (t k * ((k + 1 : ℝ))⁻¹ -
                (Real.exp (t k) - 1) * ((ε i • Λ i : FiniteMeasure E) : Measure E).real (C k)ᶜ)
            ≤ -(ε i : ℝ)⁻¹ * (L + (k + 2 : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonpos_left hdiff (neg_nonpos.2 (inv_nonneg.2 hs_pos.le))
          _ ≤ (-L) / (ε i : ℝ) - (k + 2 : ℝ) * Real.log 2 := by rw [hdiv_eq]; nlinarith
          _ = (-L) / (ε i : ℝ) - ((k + 2 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp_le)).trans_eq ?_
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log (by norm_num), ← inv_pow, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    calc poissonEmpiricalLaw (ε i) (Λ i) Kᶜ
        ≤ poissonEmpiricalLaw (ε i) (Λ i) {ω | (B₀ : ℝ) < (ω : Measure E).real univ} +
            ∑' k : ℕ, poissonEmpiricalLaw (ε i) (Λ i)
              {ω | ((k + 1 : ℝ))⁻¹ < (ω : Measure E).real (C k)ᶜ} :=
          (measure_mono hsub_compl).trans
            ((measure_union_le _ _).trans (add_le_add_right (measure_iUnion_le _) _))
      _ ≤ ENNReal.ofReal (Real.exp ((-L) / (ε i : ℝ))) * (2 : ℝ≥0∞)⁻¹ +
            ∑' k : ℕ, (ENNReal.ofReal (Real.exp ((-L) / (ε i : ℝ))) *
              ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)) :=
          add_le_add h_univ (tsum_le_tsum h_k)
      _ = ENNReal.ofReal (Real.exp ((-L) / (ε i : ℝ))) := by
          rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_add_two, ← mul_add, ← two_mul,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  refine (limsup_mul_ennrealLog_le_of_eventually_le_exp hε_pos hev_bound).trans_lt ?_
  rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; dsimp [L]; linarith

private lemma limsup_poissonEmpiricalLaw_isCompact_le {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {Λ : ι → FiniteMeasure E}
    {ν : FiniteMeasure E} (hΛ : Tendsto (fun i ↦ ε i • Λ i) l (𝓝 ν))
    {K : Set (FiniteMeasure E)} (hK : IsCompact K) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (poissonEmpiricalLaw (ε i) (Λ i) K)) l ≤
      -((⨅ ω ∈ K, klDiv (ω : Measure E) (ν : Measure E) : ℝ≥0∞) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzn
  · refine limsup_mul_ennrealLog_le_of_eventually_le_exp hε_pos ?_
    filter_upwards [hε_pos] with i hi_pos
    have hs_pos : (0 : ℝ) < (ε i : ℝ) := mod_cast hi_pos
    exact (prob_le_one (μ := poissonEmpiricalLaw (ε i) (Λ i))).trans
      (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (div_nonneg hz0 hs_pos.le)))
  · set α : ℝ := -z
    have hα_pos : 0 < α := neg_pos.2 hzn
    have hinf_gt : ENNReal.ofReal α < ⨅ ω ∈ K, klDiv (ω : Measure E) (ν : Measure E) := by
      by_contra hle; push Not at hle
      have h1 : (ENNReal.ofReal α : EReal) ≥
          ((⨅ ω ∈ K, klDiv (ω : Measure E) (ν : Measure E) : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 hle
      have h2 := EReal.neg_le_neg_iff.2 h1
      rw [EReal.coe_ennreal_ofReal, max_eq_left hα_pos.le, ← EReal.coe_neg, neg_neg] at h2
      exact hz.not_ge h2
    choose f hf using fun ω : K ↦ show ∃ f : E →ᵇ ℝ,
        α < ∫ x, f x ∂(ω.1 : Measure E) - ∫ x, (Real.exp (f x) - 1) ∂(ν : Measure E) by
      have hkl : ENNReal.ofReal α < klDiv (ω.1 : Measure E) (ν : Measure E) :=
        hinf_gt.trans_le
          (biInf_le (fun τ : FiniteMeasure E ↦ klDiv (τ : Measure E) (ν : Measure E)) ω.2)
      rw [TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_integral_exp_sub_one] at hkl
      obtain ⟨f, hf⟩ := lt_iSup_iff.1 hkl
      exact ⟨f, lt_of_not_ge fun hle ↦ hf.not_ge (ENNReal.ofReal_le_ofReal hle)⟩
    let δ : K → ℝ := fun ω ↦
      ((∫ x, f ω x ∂(ω.1 : Measure E) - ∫ x, (Real.exp (f ω x) - 1) ∂(ν : Measure E)) - α) / 2
    have hδ_pos : ∀ ω : K, 0 < δ ω := fun ω ↦ div_pos (sub_pos.2 (hf ω)) zero_lt_two
    let U : K → Set (FiniteMeasure E) := fun ω ↦
      {τ | α + δ ω + ∫ x, (Real.exp (f ω x) - 1) ∂(ν : Measure E) < ∫ x, f ω x ∂(τ : Measure E)}
    have hU_open : ∀ ω : K, IsOpen (U ω) := fun ω ↦
      isOpen_lt continuous_const (FiniteMeasure.continuous_integral_boundedContinuousFunction _)
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open fun ω hω ↦
      mem_iUnion.2 ⟨⟨ω, hω⟩, by dsimp [U, δ]; have := hf ⟨ω, hω⟩; linarith⟩
    refine (limsup_le_limsup (Filter.Eventually.of_forall fun i ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono ht))
        (EReal.coe_nonneg.2 (NNReal.coe_nonneg (ε i))))).trans ?_
    rw [limsup_mul_log_measure_biUnion_finset hε hε_pos
      (fun i ↦ poissonEmpiricalLaw (ε i) (Λ i)) t U]
    refine Finset.sup_le fun ω _ ↦ limsup_mul_ennrealLog_le_of_eventually_le_exp hε_pos ?_
    have htend_int : Tendsto (fun i ↦ ∫ x, expSubOneBCF (f ω) x
        ∂((ε i • Λ i : FiniteMeasure E) : Measure E)) l
        (𝓝 (∫ x, expSubOneBCF (f ω) x ∂(ν : Measure E))) :=
      (FiniteMeasure.continuous_integral_boundedContinuousFunction
        (expSubOneBCF (f ω))).continuousAt.tendsto.comp hΛ
    filter_upwards [hε_pos, htend_int.eventually
      (Iio_mem_nhds (lt_add_of_pos_right _ (hδ_pos ω)))] with i hi_pos hi_int
    have hs_pos : (0 : ℝ) < (ε i : ℝ) := mod_cast hi_pos
    dsimp only [mem_Iio, expSubOneBCF_apply] at hi_int
    refine (poissonEmpiricalLaw_integral_gt_le hi_pos (Λ i) (f ω).continuous.measurable
      (C := ‖f ω‖) (fun x ↦ Real.norm_eq_abs _ ▸ (f ω).norm_coe_le_norm x) _).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hdiff : α ≤ (α + δ ω + ∫ x, (Real.exp (f ω x) - 1) ∂(ν : Measure E)) -
        ∫ x, (Real.exp (f ω x) - 1) ∂((ε i • Λ i : FiniteMeasure E) : Measure E) := by linarith
    calc -(ε i : ℝ)⁻¹ * ((α + δ ω + ∫ x, (Real.exp (f ω x) - 1) ∂(ν : Measure E)) -
            ∫ x, (Real.exp (f ω x) - 1) ∂((ε i • Λ i : FiniteMeasure E) : Measure E))
        ≤ -(ε i : ℝ)⁻¹ * α :=
          mul_le_mul_of_nonpos_left hdiff (neg_nonpos.2 (inv_nonneg.2 hs_pos.le))
      _ = z / (ε i : ℝ) := by dsimp [α]; ring

private lemma exp_sub_one_le_add_sq_of_le_log_two {y : ℝ} (hy : y ≤ Real.log 2) :
    Real.exp y - 1 ≤ y + y ^ 2 := by
  let φ : ℝ → ℝ := fun x ↦ 1 + x + x ^ 2 - Real.exp x
  let φ' : ℝ → ℝ := fun x ↦ 1 + 2 * x - Real.exp x
  have hφ_deriv : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦ by
    have h1 := (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
      (hasDerivAt_pow 2 x)).sub (Real.hasDerivAt_exp x)
    exact h1.congr_deriv (by dsimp [φ']; ring)
  have hφ'_deriv : ∀ x, HasDerivAt φ' (2 - Real.exp x) x := fun x ↦ by
    have h1 : HasDerivAt (fun w ↦ 1 + 2 * w - Real.exp w) (0 + 2 * 1 - Real.exp x) x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul 2)).sub (Real.hasDerivAt_exp x)
    simpa using h1
  have hφ'_mono : MonotoneOn φ' (Iic (Real.log 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Iic _)
      (fun x _ ↦ (hφ'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hφ'_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hφ'_deriv x).deriv]
        have hx' : x ≤ Real.log 2 := interior_subset hx
        linarith [(Real.exp_le_exp.2 hx').trans_eq (Real.exp_log zero_lt_two)])
  have hφ'0 : φ' 0 = 0 := by simp [φ']
  have hφ0 : φ 0 = 0 := by simp [φ]
  suffices 0 ≤ φ y by
    change 0 ≤ 1 + y + y ^ 2 - Real.exp y at this; linarith
  rcases le_or_gt y 0 with hy0 | hy0
  · have hanti : AntitoneOn φ (Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x _ ↦ (hφ_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hφ_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hφ_deriv x).deriv, ← hφ'0]
          have hx0 : x ≤ 0 := interior_subset hx
          exact hφ'_mono (hx0.trans (Real.log_nonneg (by norm_num)))
            (Real.log_nonneg (by norm_num)) hx0)
    exact hφ0 ▸ hanti hy0 le_rfl hy0
  · have hmono : MonotoneOn φ (Icc 0 (Real.log 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.log 2))
        (fun x _ ↦ (hφ_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hφ_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hφ_deriv x).deriv, ← hφ'0]
          have hx' : x ∈ Icc 0 (Real.log 2) := interior_subset hx
          exact hφ'_mono (Real.log_nonneg (by norm_num)) hx'.2 hx'.1)
    exact hφ0 ▸ hmono ⟨le_rfl, Real.log_nonneg (by norm_num)⟩ ⟨hy0.le, hy⟩ hy0.le

omit [PolishSpace E] in
private lemma tendsto_poissonEmpiricalLaw_abs_integral_ge_zero {ι : Type*} {l : Filter ι}
    {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {Λ' : ι → FiniteMeasure E} {μ : FiniteMeasure E}
    (hΛ' : Tendsto (fun i ↦ ε i • Λ' i) l (𝓝 μ)) (g : E →ᵇ ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i ↦ poissonEmpiricalLaw (ε i) (Λ' i)
      {ω : FiniteMeasure E | η ≤ |∫ x, g x ∂(ω : Measure E) - ∫ x, g x ∂(μ : Measure E)|})
      l (𝓝 0) := by
  have hone_tail : ∀ h : E →ᵇ ℝ,
      Tendsto (fun i ↦ poissonEmpiricalLaw (ε i) (Λ' i)
        {ω : FiniteMeasure E | η ≤ ∫ x, h x ∂(ω : Measure E) - ∫ x, h x ∂(μ : Measure E)})
        l (𝓝 0) := fun h ↦ by
    let B : ℝ := (μ.mass : ℝ) + 1
    have hB_pos : 0 < B := by dsimp [B]; positivity
    set c : ℝ := min (Real.log 2 / (‖h‖ + 1)) (η / (4 * ((‖h‖ + 1) ^ 2 * B)))
    have hc_pos : 0 < c := lt_min (div_pos (Real.log_pos (by norm_num)) (by positivity))
      (div_pos hη (by positivity))
    have hc_log : ∀ x, c * h x ≤ Real.log 2 := fun x ↦ by
      have h1 : c ≤ Real.log 2 / (‖h‖ + 1) := min_le_left _ _
      have h2 : |h x| ≤ ‖h‖ := Real.norm_eq_abs _ ▸ h.norm_coe_le_norm x
      calc c * h x ≤ c * (‖h‖ + 1) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h2.trans (by linarith))) hc_pos.le
        _ ≤ (Real.log 2 / (‖h‖ + 1)) * (‖h‖ + 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Real.log 2 := div_mul_cancel₀ _ (by positivity)
    have hc_quad : c ^ 2 * ‖h‖ ^ 2 * B ≤ c * (η / 4) := by
      have h1 : c ≤ η / (4 * ((‖h‖ + 1) ^ 2 * B)) := min_le_right _ _
      have h2 : ‖h‖ ^ 2 ≤ (‖h‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg h) (by linarith) 2
      calc c ^ 2 * ‖h‖ ^ 2 * B = c * (c * (‖h‖ ^ 2 * B)) := by ring
        _ ≤ c * ((η / (4 * ((‖h‖ + 1) ^ 2 * B))) * ((‖h‖ + 1) ^ 2 * B)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hB_pos.le) (by positivity)
                (div_nonneg hη.le (by positivity))) hc_pos.le
        _ = c * (η / 4) := by
            congr 1; field_simp [show (‖h‖ + 1) ^ 2 * B ≠ 0 by positivity]
    have hmass_ev : ∀ᶠ i in l, ((ε i • Λ' i : FiniteMeasure E) : Measure E).real univ ≤ B := by
      filter_upwards [(FiniteMeasure.continuous_mass.continuousAt.tendsto.comp hΛ').eventually
        (Iio_mem_nhds (lt_add_of_pos_right μ.mass zero_lt_one))] with i hi
      rw [Measure.real, ← (ε i • Λ' i).ennreal_mass, ENNReal.coe_toReal]
      exact_mod_cast hi.le
    have hint_ev : ∀ᶠ i in l,
        |∫ x, h x ∂((ε i • Λ' i : FiniteMeasure E) : Measure E) - ∫ x, h x ∂(μ : Measure E)| <
          η / 4 := by
      have ht := (FiniteMeasure.continuous_integral_boundedContinuousFunction
        h).continuousAt.tendsto.comp hΛ'
      simpa only [Function.comp_def, Real.dist_eq] using
        (Metric.tendsto_nhds.1 ht) (η / 4) (by positivity)
    have hbound_ev : ∀ᶠ i in l, poissonEmpiricalLaw (ε i) (Λ' i)
        {ω : FiniteMeasure E | η ≤ ∫ x, h x ∂(ω : Measure E) - ∫ x, h x ∂(μ : Measure E)} ≤
        ENNReal.ofReal (Real.exp (-(ε i : ℝ)⁻¹ * (c * (η / 4)))) := by
      filter_upwards [hε_pos, hmass_ev, hint_ev] with i hi_pos hi_mass hi_int
      have hs_pos : (0 : ℝ) < (ε i : ℝ) := mod_cast hi_pos
      have hsub : {ω : FiniteMeasure E |
          η ≤ ∫ x, h x ∂(ω : Measure E) - ∫ x, h x ∂(μ : Measure E)} ⊆
          {ω : FiniteMeasure E | c * (∫ x, h x ∂((ε i • Λ' i : FiniteMeasure E) : Measure E) +
            η / 2) < ∫ x, (c * h x) ∂(ω : Measure E)} := fun ω hω ↦ by
        rw [mem_ofPred_eq] at hω ⊢
        rw [integral_const_mul]
        exact mul_lt_mul_of_pos_left (by linarith [(abs_lt.1 hi_int).2]) hc_pos
      refine (measure_mono hsub).trans ((poissonEmpiricalLaw_integral_gt_le hi_pos (Λ' i)
        (h.continuous.measurable.const_mul c) (C := c * ‖h‖)
        (fun x ↦ by
          rw [abs_mul, abs_of_pos hc_pos]
          exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ h.norm_coe_le_norm x) hc_pos.le)
        _).trans ?_)
      have hexp_int_le : ∫ x, (Real.exp (c * h x) - 1)
          ∂((ε i • Λ' i : FiniteMeasure E) : Measure E) ≤
          c * ∫ x, h x ∂((ε i • Λ' i : FiniteMeasure E) : Measure E) + c * (η / 4) := by
        have hint1 : Integrable (fun x ↦ Real.exp (c * h x) - 1)
            ((ε i • Λ' i : FiniteMeasure E) : Measure E) :=
          (expSubOneBCF (c • h)).integrable _
        have hint2 : Integrable (fun x ↦ c * h x + c ^ 2 * ‖h‖ ^ 2)
            ((ε i • Λ' i : FiniteMeasure E) : Measure E) :=
          ((h.integrable _).const_mul c).add (integrable_const _)
        calc ∫ x, (Real.exp (c * h x) - 1) ∂((ε i • Λ' i : FiniteMeasure E) : Measure E)
            ≤ ∫ x, (c * h x + c ^ 2 * ‖h‖ ^ 2) ∂((ε i • Λ' i : FiniteMeasure E) : Measure E) :=
              integral_mono hint1 hint2 fun x ↦ by
                dsimp only
                refine (exp_sub_one_le_add_sq_of_le_log_two (hc_log x)).trans ?_
                have hx : (h x) ^ 2 ≤ ‖h‖ ^ 2 := by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    (Real.norm_eq_abs (h x) ▸ h.norm_coe_le_norm x) 2
                nlinarith
          _ = c * ∫ x, h x ∂((ε i • Λ' i : FiniteMeasure E) : Measure E) +
                c ^ 2 * ‖h‖ ^ 2 * ((ε i • Λ' i : FiniteMeasure E) : Measure E).real univ := by
              rw [integral_add ((h.integrable _).const_mul c) (integrable_const _),
                integral_const_mul, integral_const, smul_eq_mul]; ring
          _ ≤ c * ∫ x, h x ∂((ε i • Λ' i : FiniteMeasure E) : Measure E) +
                c ^ 2 * ‖h‖ ^ 2 * B := by gcongr
          _ ≤ c * ∫ x, h x ∂((ε i • Λ' i : FiniteMeasure E) : Measure E) + c * (η / 4) := by
              linarith
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.2 (inv_nonneg.2 hs_pos.le))
    have htend_zero : Tendsto (fun i ↦ ENNReal.ofReal
        (Real.exp (-(ε i : ℝ)⁻¹ * (c * (η / 4))))) l (𝓝 0) := by
      have hε_real : Tendsto (fun i ↦ (ε i : ℝ)) l (𝓝 0) := by
        simpa only [Function.comp_def, NNReal.coe_zero] using
          NNReal.continuous_coe.continuousAt.tendsto.comp hε
      have hε_gt : Tendsto (fun i ↦ (ε i : ℝ)) l (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hε_real, by filter_upwards [hε_pos] with i hi; exact_mod_cast hi⟩
      have hinv_top : Tendsto (fun i ↦ (ε i : ℝ)⁻¹) l atTop :=
        tendsto_inv_nhdsGT_zero.comp hε_gt
      have hmul_top : Tendsto (fun i ↦ (ε i : ℝ)⁻¹ * (c * (η / 4))) l atTop :=
        hinv_top.atTop_mul_const (by positivity)
      have hexp_zero : Tendsto (fun i ↦ Real.exp (-(ε i : ℝ)⁻¹ * (c * (η / 4)))) l (𝓝 0) := by
        simpa only [Function.comp_def, neg_mul] using
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul_top)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hexp_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_zero
      (Filter.Eventually.of_forall fun _ ↦ bot_le) hbound_ev
  have hsub_union : ∀ i,
      poissonEmpiricalLaw (ε i) (Λ' i)
        {ω : FiniteMeasure E | η ≤ |∫ x, g x ∂(ω : Measure E) - ∫ x, g x ∂(μ : Measure E)|} ≤
      poissonEmpiricalLaw (ε i) (Λ' i)
        {ω : FiniteMeasure E | η ≤ ∫ x, g x ∂(ω : Measure E) - ∫ x, g x ∂(μ : Measure E)} +
      poissonEmpiricalLaw (ε i) (Λ' i)
        {ω : FiniteMeasure E |
          η ≤ ∫ x, (-g) x ∂(ω : Measure E) - ∫ x, (-g) x ∂(μ : Measure E)} := fun i ↦ by
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    rw [mem_ofPred_eq, le_abs] at hω
    rcases hω with h1 | h2
    · exact Or.inl h1
    · right
      rw [mem_ofPred_eq]
      change η ≤ (∫ x, -(g x) ∂(ω : Measure E)) - ∫ x, -(g x) ∂(μ : Measure E)
      rw [integral_neg, integral_neg]; linarith
  have hsum0 : Tendsto (fun i ↦
      poissonEmpiricalLaw (ε i) (Λ' i)
        {ω : FiniteMeasure E | η ≤ ∫ x, g x ∂(ω : Measure E) - ∫ x, g x ∂(μ : Measure E)} +
      poissonEmpiricalLaw (ε i) (Λ' i)
        {ω : FiniteMeasure E |
          η ≤ ∫ x, (-g) x ∂(ω : Measure E) - ∫ x, (-g) x ∂(μ : Measure E)}) l (𝓝 0) := by
    simpa only [add_zero] using (hone_tail g).add (hone_tail (-g))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
    (Filter.Eventually.of_forall fun _ ↦ bot_le) (Filter.Eventually.of_forall hsub_union)

omit [PolishSpace E] in
private lemma exists_finset_bcf_integral_nhds_subset (μ : FiniteMeasure E)
    {G : Set (FiniteMeasure E)} (hG : IsOpen G) (hμG : μ ∈ G) :
    ∃ (I : Finset (E →ᵇ ℝ)) (η : ℝ), 0 < η ∧
      {ω : FiniteMeasure E | ∀ g ∈ I,
        |∫ x, g x ∂(ω : Measure E) - ∫ x, g x ∂(μ : Measure E)| < η} ⊆ G := by
  let Φ : FiniteMeasure E → (E →ᵇ ℝ≥0) → ℝ≥0 := fun ω h ↦ ω.toWeakDualBCNN h
  have hΦ : Topology.IsInducing Φ :=
    (Topology.IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (E →ᵇ ℝ≥0) ↦
      (φ : (E →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp ⟨rfl⟩
  obtain ⟨W, hW, hGW⟩ := hΦ.isOpen_iff.1 hG
  obtain ⟨J, u, hu, hJu⟩ := isOpen_pi_iff.1 hW (Φ μ) (by rwa [← mem_preimage, hGW])
  choose r hr_pos hr_ball using fun h : J ↦
    Metric.isOpen_iff.1 (hu h.1 h.2).1 (Φ μ h.1) (hu h.1 h.2).2
  let toRealBCF : (E →ᵇ ℝ≥0) ↪ (E →ᵇ ℝ) :=
    ⟨fun h ↦ h.comp (fun x : ℝ≥0 ↦ (x : ℝ)) (LipschitzWith.mk_one fun _ _ ↦ le_rfl),
      fun _ _ hEq ↦ BoundedContinuousFunction.ext fun x ↦
        NNReal.coe_injective (DFunLike.congr_fun hEq x)⟩
  have hcoe_int : ∀ (ω : FiniteMeasure E) (h : E →ᵇ ℝ≥0),
      (Φ ω h : ℝ) = ∫ x, toRealBCF h x ∂(ω : Measure E) := fun ω h ↦ by
    change ((ω.testAgainstNN h : ℝ≥0) : ℝ) = ∫ x, (h x : ℝ) ∂(ω : Measure E)
    have hm : Measurable fun x : E ↦ (h x : ℝ) :=
      NNReal.continuous_coe.measurable.comp h.continuous.measurable
    rw [← ENNReal.coe_toReal, FiniteMeasure.testAgainstNN_coe_eq]
    have hint : ∫ x, (h x : ℝ) ∂(ω : Measure E) =
        (∫⁻ x, ENNReal.ofReal (h x : ℝ) ∂(ω : Measure E)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ (h x).2)
        hm.aestronglyMeasurable
    rw [hint]
    exact congrArg ENNReal.toReal (lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal.symm)
  by_cases hJ : J.Nonempty
  · let η : ℝ := J.attach.inf' (Finset.attach_nonempty_iff.2 hJ) r
    have hη_pos : 0 < η := (Finset.lt_inf'_iff _).2 fun h _ ↦ hr_pos h
    refine ⟨J.map toRealBCF, η, hη_pos, fun ω hω ↦ ?_⟩
    rw [← hGW]; refine hJu fun h hhJ ↦ hr_ball ⟨h, hhJ⟩ ?_
    rw [Metric.mem_ball, NNReal.dist_eq, hcoe_int ω h, hcoe_int μ h]
    exact (hω (toRealBCF h) (Finset.mem_map.2 ⟨h, hhJ, rfl⟩)).trans_le
      (Finset.inf'_le r (Finset.mem_attach J ⟨h, hhJ⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    refine ⟨∅, 1, zero_lt_one, fun ω _ ↦ ?_⟩
    rw [← hGW]; exact hJu (by simp [hJ])

private lemma le_liminf_poissonEmpiricalLaw_isOpen {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {Λ : ι → FiniteMeasure E}
    {ν : FiniteMeasure E} (hΛ : Tendsto (fun i ↦ ε i • Λ i) l (𝓝 ν))
    {G : Set (FiniteMeasure E)} (hG : IsOpen G) :
    -((⨅ ω ∈ G, klDiv (ω : Measure E) (ν : Measure E) : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (poissonEmpiricalLaw (ε i) (Λ i) G)) l := by
  suffices hpt : ∀ ω₀ ∈ G,
      -((klDiv (ω₀ : Measure E) (ν : Measure E) : ℝ≥0∞) : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (poissonEmpiricalLaw (ε i) (Λ i) G)) l by
    set L : EReal :=
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (poissonEmpiricalLaw (ε i) (Λ i) G)) l
    by_contra hlt; push Not at hlt
    obtain ⟨r, hrL, hrI⟩ := EReal.exists_between_coe_real hlt
    have hr_neg : (0 : ℝ) < -r := by
      have h0 : (0 : EReal) ≤ ((⨅ ω ∈ G, klDiv (ω : Measure E) (ν : Measure E) : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_nonneg _
      have hI :
          ((⨅ ω ∈ G, klDiv (ω : Measure E) (ν : Measure E) : ℝ≥0∞) : EReal) < ((-r : ℝ) : EReal) :=
        by rw [EReal.coe_neg]; exact EReal.lt_neg_of_lt_neg hrI
      exact EReal.coe_pos.1 (h0.trans_lt hI)
    have hI_lt : (⨅ ω ∈ G, klDiv (ω : Measure E) (ν : Measure E)) < ENNReal.ofReal (-r) := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr_neg.le,
        EReal.coe_neg]
      exact EReal.lt_neg_of_lt_neg hrI
    simp only [iInf_lt_iff, exists_prop] at hI_lt
    obtain ⟨ω₀, hω₀, hkl_lt⟩ := hI_lt
    have hneg_gt : (r : EReal) < -((klDiv (ω₀ : Measure E) (ν : Measure E) : ℝ≥0∞) : EReal) := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
        max_eq_left hr_neg.le, EReal.coe_neg] at hkl_lt
      exact EReal.lt_neg_of_lt_neg hkl_lt
    exact (hrL.trans hneg_gt).not_ge (hpt ω₀ hω₀)
  intro ω₀ hω₀G
  rcases eq_or_ne (klDiv (ω₀ : Measure E) (ν : Measure E)) ∞ with htop | hkl
  · simp [htop]
  · set c₀ : ℝ := (klDiv (ω₀ : Measure E) (ν : Measure E)).toReal
    have hc₀_ereal : -((klDiv (ω₀ : Measure E) (ν : Measure E) : ℝ≥0∞) : EReal) =
        ((-c₀ : ℝ) : EReal) := by
      rw [← ENNReal.ofReal_toReal hkl, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, EReal.coe_neg]
    rw [hc₀_ereal]
    suffices hstep : ∀ δ : ℝ, 0 < δ → ((-c₀ - δ : ℝ) : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (poissonEmpiricalLaw (ε i) (Λ i) G)) l by
      set L : EReal :=
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (poissonEmpiricalLaw (ε i) (Λ i) G)) l
      by_contra hlt; push Not at hlt
      rcases eq_or_ne L ⊥ with hbot | hbot
      · exact (EReal.bot_lt_coe (-c₀ - 1)).not_ge (hbot ▸ hstep 1 zero_lt_one)
      · have htopL : L ≠ ⊤ := (hlt.trans (EReal.coe_lt_top _)).ne
        let Lr : ℝ := L.toReal
        have hL_eq : L = (Lr : EReal) := (EReal.coe_toReal htopL hbot).symm
        rw [hL_eq, EReal.coe_lt_coe_iff] at hlt
        have h1 := hstep ((-c₀ - Lr) / 2) (by linarith)
        rw [hL_eq, EReal.coe_le_coe_iff] at h1
        linarith
    intro δ hδ
    obtain ⟨f, hμG, hkl_μ⟩ := exists_boundedContinuous_exp_withDensity_klDiv_lt ν ω₀ hkl hG hω₀G
      (show (0 : ℝ) < δ / 4 by positivity)
    set μ : FiniteMeasure E := ⟨(ν : Measure E).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (f x))), isFiniteMeasure_withDensity_ofReal_exp ν f⟩
    have hkl_val : ∫ x, f x ∂(μ : Measure E) - ∫ x, (Real.exp (f x) - 1) ∂(ν : Measure E) ≤
        c₀ + δ / 4 := by
      have hpt : ∀ x, klFun (Real.exp (f x)) = (expBCF f * f - expSubOneBCF f) x := fun x ↦ by
        simp [klFun_apply, Real.log_exp]; ring
      have hkl_eq : klDiv (μ : Measure E) (ν : Measure E) =
          ENNReal.ofReal (∫ x, f x ∂(μ : Measure E) -
            ∫ x, (Real.exp (f x) - 1) ∂(ν : Measure E)) := by
        change klDiv ((ν : Measure E).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))))
          (ν : Measure E) = _
        have hint_kl : Integrable (fun x ↦ klFun (Real.exp (f x))) (ν : Measure E) :=
          ((expBCF f * f - expSubOneBCF f).integrable (ν : Measure E)).congr
            (Filter.Eventually.of_forall fun x ↦ (hpt x).symm)
        rw [klDiv_withDensity_ofReal_eq_lintegral ν f.continuous.measurable.exp
          (fun _ ↦ (Real.exp_pos _).le) ((expBCF f).integrable _),
          ← ofReal_integral_eq_lintegral_ofReal hint_kl
            (Filter.Eventually.of_forall fun _ ↦ klFun_nonneg (Real.exp_pos _).le)]
        congr 1
        simp_rw [hpt]
        change ∫ x, ((expBCF f * f) x - expSubOneBCF f x) ∂(ν : Measure E) = _
        rw [integral_sub ((expBCF f * f).integrable _) ((expSubOneBCF f).integrable _),
          ← integral_withDensity_expBCF ν f f]
        rfl
      have hnn : 0 ≤ ∫ x, f x ∂(μ : Measure E) - ∫ x, (Real.exp (f x) - 1) ∂(ν : Measure E) := by
        change 0 ≤ ∫ x, f x ∂((ν : Measure E).withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp (f x)))) - ∫ x, (Real.exp (f x) - 1) ∂(ν : Measure E)
        rw [integral_withDensity_expBCF ν f f]
        change 0 ≤ ∫ x, (expBCF f * f) x ∂(ν : Measure E) -
          ∫ x, expSubOneBCF f x ∂(ν : Measure E)
        rw [← integral_sub ((expBCF f * f).integrable _) ((expSubOneBCF f).integrable _)]
        refine integral_nonneg fun x ↦ ?_
        change 0 ≤ (expBCF f * f - expSubOneBCF f) x
        rw [← hpt x]; exact klFun_nonneg (Real.exp_pos _).le
      have hle_real : (klDiv (μ : Measure E) (ν : Measure E)).toReal ≤
          (klDiv (ω₀ : Measure E) (ν : Measure E) + ENNReal.ofReal (δ / 4)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hkl, ENNReal.ofReal_ne_top⟩) hkl_μ
      rw [hkl_eq, ENNReal.toReal_ofReal hnn,
        ENNReal.toReal_add hkl ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at hle_real
      exact hle_real
    let Λ' : ι → FiniteMeasure E := fun i ↦ ⟨(Λ i : Measure E).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (f x))), isFiniteMeasure_withDensity_ofReal_exp (Λ i) f⟩
    have hΛ' : Tendsto (fun i ↦ ε i • Λ' i) l (𝓝 μ) := by
      rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro φ
      have heq_i : ∀ i, ∫ x, φ x ∂((ε i • Λ' i : FiniteMeasure E) : Measure E) =
          ∫ x, (expBCF f * φ) x ∂((ε i • Λ i : FiniteMeasure E) : Measure E) := fun i ↦ by
        rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
          show ((Λ' i : FiniteMeasure E) : Measure E) = (Λ i : Measure E).withDensity
            (fun x ↦ ENNReal.ofReal (Real.exp (f x))) from rfl,
          integral_withDensity_expBCF (Λ i) f φ, FiniteMeasure.toMeasure_smul,
          integral_smul_nnreal_measure]
      simp_rw [heq_i, show ∫ x, φ x ∂(μ : Measure E) =
          ∫ x, (expBCF f * φ) x ∂(ν : Measure E) from integral_withDensity_expBCF ν f φ]
      exact (FiniteMeasure.continuous_integral_boundedContinuousFunction
        (expBCF f * φ)).continuousAt.tendsto.comp hΛ
    let A : Set (FiniteMeasure E) :=
      G ∩ {ω | |∫ x, f x ∂(ω : Measure E) - ∫ x, f x ∂(μ : Measure E)| < δ / 4}
    have hA_open : IsOpen A := hG.inter (isOpen_lt
      (((FiniteMeasure.continuous_integral_boundedContinuousFunction f).sub continuous_const).abs)
      continuous_const)
    have hμA : μ ∈ A := ⟨hμG, by simp [show (0 : ℝ) < δ / 4 by positivity]⟩
    obtain ⟨I, η, hη, hIA⟩ := exists_finset_bcf_integral_nhds_subset μ hA_open hμA
    have hprob_A : ∀ᶠ i in l, (2 : ℝ≥0∞)⁻¹ ≤ poissonEmpiricalLaw (ε i) (Λ' i) A := by
      classical
      have hcompl_sub : Aᶜ ⊆ ⋃ g ∈ I,
          {ω : FiniteMeasure E | η ≤ |∫ x, g x ∂(ω : Measure E) - ∫ x, g x ∂(μ : Measure E)|} := by
        intro ω hωA
        have hnot : ¬ ∀ g ∈ I, |∫ x, g x ∂(ω : Measure E) - ∫ x, g x ∂(μ : Measure E)| < η :=
          fun h ↦ hωA (hIA h)
        push Not at hnot
        obtain ⟨g, hgI, hg_ge⟩ := hnot
        exact mem_biUnion hgI hg_ge
      have htend_sum : ∀ J : Finset (E →ᵇ ℝ), Tendsto (fun i ↦ ∑ g ∈ J,
          poissonEmpiricalLaw (ε i) (Λ' i)
            {ω : FiniteMeasure E | η ≤ |∫ x, g x ∂(ω : Measure E) - ∫ x, g x ∂(μ : Measure E)|})
          l (𝓝 0) := fun J ↦ by
        induction J using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert g J hg ih =>
          simp only [Finset.sum_insert hg]
          simpa only [zero_add] using
            (tendsto_poissonEmpiricalLaw_abs_integral_ge_zero hε hε_pos hΛ' g hη).add ih
      have hev_lt : ∀ᶠ i in l, poissonEmpiricalLaw (ε i) (Λ' i) Aᶜ < (2 : ℝ≥0∞)⁻¹ := by
        filter_upwards [(htend_sum I).eventually
          (Iio_mem_nhds (ENNReal.inv_pos.2 (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ∞)))] with i hi
        exact ((measure_mono hcompl_sub).trans (measure_biUnion_finset_le I _)).trans_lt hi
      filter_upwards [hev_lt] with i hi
      by_contra hlt; push Not at hlt
      have h1 := prob_add_prob_compl (μ := poissonEmpiricalLaw (ε i) (Λ' i)) hA_open.measurableSet
      have h2 : poissonEmpiricalLaw (ε i) (Λ' i) A + poissonEmpiricalLaw (ε i) (Λ' i) Aᶜ <
          (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := ENNReal.add_lt_add hlt hi
      rw [h1, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top] at h2
      exact lt_irrefl _ h2
    have hint_ν : ∀ᶠ i in l, ∫ x, expSubOneBCF f x ∂(ν : Measure E) - δ / 4 <
        ∫ x, expSubOneBCF f x ∂((ε i • Λ i : FiniteMeasure E) : Measure E) :=
      ((FiniteMeasure.continuous_integral_boundedContinuousFunction
        (expSubOneBCF f)).continuousAt.tendsto.comp hΛ).eventually
        (Ioi_mem_nhds (sub_lt_self _ (by positivity)))
    have hε_small : ∀ᶠ i in l, (ε i : ℝ) ≤ δ / (4 * (Real.log 2 + 1)) := by
      have hε_real : Tendsto (fun i ↦ (ε i : ℝ)) l (𝓝 0) := by
        simpa only [Function.comp_def, NNReal.coe_zero] using
          NNReal.continuous_coe.continuousAt.tendsto.comp hε
      have hlog_pos : 0 < Real.log 2 + 1 := add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num))
        zero_le_one
      exact hε_real.eventually (Iic_mem_nhds (div_pos hδ (by positivity)))
    refine coe_le_liminf_mul_ennrealLog_of_eventually_exp_le hε_pos ?_
    filter_upwards [hε_pos, hprob_A, hint_ν, hε_small] with i hi_pos hi_prob hi_int hi_eps
    have hs_pos : (0 : ℝ) < (ε i : ℝ) := mod_cast hi_pos
    dsimp only [mem_Ioi, expSubOneBCF_apply] at hi_int
    set M_i : ℝ := (ε i : ℝ)⁻¹ * (c₀ + 3 * δ / 4)
    have hA_tilt : poissonEmpiricalLaw (ε i) (Λ' i) A ≤
        ENNReal.ofReal (Real.exp M_i) * poissonEmpiricalLaw (ε i) (Λ i) G := by
      dsimp only [Λ']
      rw [poissonEmpiricalLaw_withDensity_exp hi_pos (Λ i) f,
        withDensity_apply _ hA_open.measurableSet]
      have hW_le : ∀ ω ∈ A, ENNReal.ofReal (Real.exp ((ε i : ℝ)⁻¹ * ∫ x, f x ∂(ω : Measure E) -
          ∫ x, (Real.exp (f x) - 1) ∂(Λ i : Measure E))) ≤ ENNReal.ofReal (Real.exp M_i) := by
        intro ω hω
        have hω2 : |∫ x, f x ∂(ω : Measure E) - ∫ x, f x ∂(μ : Measure E)| < δ / 4 := hω.2
        have hf_ω : ∫ x, f x ∂(ω : Measure E) < ∫ x, f x ∂(μ : Measure E) + δ / 4 := by
          linarith [(abs_lt.1 hω2).2]
        have hsmul_Λ : ∫ x, (Real.exp (f x) - 1) ∂((ε i • Λ i : FiniteMeasure E) : Measure E) =
            (ε i : ℝ) * ∫ x, (Real.exp (f x) - 1) ∂(Λ i : Measure E) := by
          rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, NNReal.smul_def,
            smul_eq_mul]
        have hexp_arg : (ε i : ℝ)⁻¹ * ∫ x, f x ∂(ω : Measure E) -
            ∫ x, (Real.exp (f x) - 1) ∂(Λ i : Measure E) ≤ M_i := by
          have h1 : (ε i : ℝ)⁻¹ * ∫ x, f x ∂(ω : Measure E) -
              ∫ x, (Real.exp (f x) - 1) ∂(Λ i : Measure E) =
              (ε i : ℝ)⁻¹ * (∫ x, f x ∂(ω : Measure E) -
                ∫ x, (Real.exp (f x) - 1) ∂((ε i • Λ i : FiniteMeasure E) : Measure E)) := by
            rw [hsmul_Λ, mul_sub, inv_mul_cancel_left₀ hs_pos.ne']
          rw [h1]; dsimp only [M_i]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hs_pos.le)
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp_arg)
      calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp ((ε i : ℝ)⁻¹ * ∫ x, f x ∂(ω : Measure E) -
              ∫ x, (Real.exp (f x) - 1) ∂(Λ i : Measure E))) ∂poissonEmpiricalLaw (ε i) (Λ i)
          ≤ ∫⁻ _ in A, ENNReal.ofReal (Real.exp M_i) ∂poissonEmpiricalLaw (ε i) (Λ i) :=
            setLIntegral_mono' hA_open.measurableSet hW_le
        _ = ENNReal.ofReal (Real.exp M_i) * poissonEmpiricalLaw (ε i) (Λ i) A :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (Real.exp M_i) * poissonEmpiricalLaw (ε i) (Λ i) G :=
            mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le
    have hmul_G : ENNReal.ofReal (Real.exp (-M_i)) * (2 : ℝ≥0∞)⁻¹ ≤
        poissonEmpiricalLaw (ε i) (Λ i) G := by
      have hcancel : ENNReal.ofReal (Real.exp (-M_i)) * ENNReal.ofReal (Real.exp M_i) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
      calc ENNReal.ofReal (Real.exp (-M_i)) * (2 : ℝ≥0∞)⁻¹
          ≤ ENNReal.ofReal (Real.exp (-M_i)) *
              (ENNReal.ofReal (Real.exp M_i) * poissonEmpiricalLaw (ε i) (Λ i) G) :=
            mul_le_mul_of_nonneg_left (hi_prob.trans hA_tilt) bot_le
        _ = poissonEmpiricalLaw (ε i) (Λ i) G := by rw [← mul_assoc, hcancel, one_mul]
    refine (?_ : ENNReal.ofReal (Real.exp ((-c₀ - δ) / (ε i : ℝ))) ≤
        ENNReal.ofReal (Real.exp (-M_i)) * (2 : ℝ≥0∞)⁻¹).trans hmul_G
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (Real.exp (-Real.log 2)) by
      rw [Real.exp_neg, Real.exp_log zero_lt_two, ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hlog_pos : 0 < Real.log 2 + 1 :=
      add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num)) zero_le_one
    have heps_log : (ε i : ℝ) * Real.log 2 ≤ δ / 4 := by
      calc (ε i : ℝ) * Real.log 2 ≤ (ε i : ℝ) * (Real.log 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
        _ ≤ (δ / (4 * (Real.log 2 + 1))) * (Real.log 2 + 1) :=
            mul_le_mul_of_nonneg_right hi_eps hlog_pos.le
        _ = δ / 4 := by field_simp [hlog_pos.ne']
    have hlog_le : Real.log 2 ≤ (ε i : ℝ)⁻¹ * (δ / 4) := by
      calc Real.log 2 = (ε i : ℝ)⁻¹ * ((ε i : ℝ) * Real.log 2) := by
            rw [inv_mul_cancel_left₀ hs_pos.ne']
        _ ≤ (ε i : ℝ)⁻¹ * (δ / 4) := mul_le_mul_of_nonneg_left heps_log (inv_nonneg.2 hs_pos.le)
    rw [show (-c₀ - δ) / (ε i : ℝ) = -(ε i : ℝ)⁻¹ * (c₀ + δ) by ring]
    dsimp only [M_i]; linarith

/-- **Weak Sanov large deviation principle for scaled Poisson empirical measures on Polish Borel
spaces.** Requires only weak convergence `ε i • Λ i → ν` in `FiniteMeasure E` (no tightness
assumption beyond `PolishSpace E`). -/
theorem hasWeakLDP_poissonEmpiricalLaw {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {Λ : ι → FiniteMeasure E}
    {ν : FiniteMeasure E} (hΛ : Tendsto (fun i ↦ ε i • Λ i) l (𝓝 ν)) :
    HasWeakLDP l ε (fun i ↦ poissonEmpiricalLaw (ε i) (Λ i))
      (fun ω : FiniteMeasure E ↦ klDiv (ω : Measure E) (ν : Measure E)) :=
  hasWeakLDP_iff_biInf.2 ⟨(isGoodRateFunction_klDiv_finiteMeasure ν).lowerSemicontinuous,
    fun _ hG ↦ le_liminf_poissonEmpiricalLaw_isOpen hε hε_pos hΛ hG,
    fun _ hK ↦ limsup_poissonEmpiricalLaw_isCompact_le hε hε_pos hΛ hK⟩

/-- **Sanov's large deviation principle for scaled Poisson empirical measures on Polish Borel
spaces.** Whenever `ε i → 0` (`∀ᶠ i in l, 0 < ε i`), `ε i • Λ i → ν` in `FiniteMeasure E`, and
`{ε i • Λ i | i ∈ S}` is uniformly tight on some `S ∈ l`, the scaled Poisson empirical laws
`poissonEmpiricalLaw (ε i) (Λ i)` satisfy the full LDP at speed `ε` with good rate function
`ω ↦ klDiv ω ν`. -/
theorem hasLDP_poissonEmpiricalLaw {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {Λ : ι → FiniteMeasure E}
    {ν : FiniteMeasure E} (hΛ : Tendsto (fun i ↦ ε i • Λ i) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet {((ε i • Λ i : FiniteMeasure E) : Measure E) | i ∈ S}) :
    HasLDP l ε (fun i ↦ poissonEmpiricalLaw (ε i) (Λ i))
      (fun ω : FiniteMeasure E ↦ klDiv (ω : Measure E) (ν : Measure E)) :=
  (hasWeakLDP_poissonEmpiricalLaw hε hε_pos hΛ).hasLDP_of_isExponentiallyTight hε
    (isExponentiallyTight_poissonEmpiricalLaw hε hε_pos hΛ htight)

/-- Specialization of `hasLDP_poissonEmpiricalLaw` when `ε i • Λ i = ν` eventually along `l`
(for example `Λ i = (ε i)⁻¹ • ν`), discharging intensity tightness automatically. -/
theorem hasLDP_poissonEmpiricalLaw_smul {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {Λ : ι → FiniteMeasure E}
    (ν : FiniteMeasure E) (hΛ : ∀ᶠ i in l, ε i • Λ i = ν) :
    HasLDP l ε (fun i ↦ poissonEmpiricalLaw (ε i) (Λ i))
      (fun ω : FiniteMeasure E ↦ klDiv (ω : Measure E) (ν : Measure E)) :=
  hasLDP_poissonEmpiricalLaw hε hε_pos (tendsto_const_nhds.congr' (hΛ.mono fun _ h ↦ h.symm))
    ⟨{i | ε i • Λ i = ν}, hΛ, isTightMeasureSet_singleton.subset fun _ ⟨i, hi, hEq⟩ ↦ by
      rw [← hEq, mem_singleton_iff, show ε i • Λ i = ν from hi]⟩

/-- Sequential (`ℕ`-indexed) Sanov large deviation principle for scaled Poisson empirical measures
on Polish Borel spaces: uniform tightness of `ε n • Λ n` holds automatically from convergence in
`FiniteMeasure E`. -/
theorem hasLDP_poissonEmpiricalLaw_nat {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {Λ : ℕ → FiniteMeasure E} {ν : FiniteMeasure E}
    (hΛ : Tendsto (fun n ↦ ε n • Λ n) atTop (𝓝 ν)) :
    HasLDP atTop ε (fun n ↦ poissonEmpiricalLaw (ε n) (Λ n))
      (fun ω : FiniteMeasure E ↦ klDiv (ω : Measure E) (ν : Measure E)) := by
  refine hasLDP_poissonEmpiricalLaw hε hε_pos hΛ ⟨univ, univ_mem, ?_⟩
  have hK : IsCompact (insert ν (range fun n ↦ ε n • Λ n)) := hΛ.isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure_finiteMeasure
    (S := insert ν (range fun n ↦ ε n • Λ n)) (by rwa [hK.isClosed.closure_eq])
  exact htight.subset fun _ ⟨n, _, hEq⟩ ↦ ⟨ε n • Λ n, Or.inr ⟨n, rfl⟩, hEq⟩

/-- Continuous-parameter (`ℝ`-indexed along `atTop`) Sanov large deviation principle for scaled
Poisson empirical measures when `v ↦ ε v • Λ v` is continuous on `[M, ∞)` and converges weakly to
`ν`: uniform tightness on `[M, ∞)` holds automatically by one-point compactification. -/
theorem hasLDP_poissonEmpiricalLaw_real_of_continuousOn {ε : ℝ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ v in atTop, 0 < ε v) {Λ : ℝ → FiniteMeasure E}
    {ν : FiniteMeasure E} (hΛ : Tendsto (fun v ↦ ε v • Λ v) atTop (𝓝 ν)) {M : ℝ}
    (hcont : ContinuousOn (fun v ↦ ε v • Λ v) (Ici M)) :
    HasLDP atTop ε (fun v ↦ poissonEmpiricalLaw (ε v) (Λ v))
      (fun ω : FiniteMeasure E ↦ klDiv (ω : Measure E) (ν : Measure E)) := by
  refine hasLDP_poissonEmpiricalLaw hε hε_pos hΛ ⟨Ici M, Ici_mem_atTop M, ?_⟩
  let σ : ℝ → FiniteMeasure E := fun v ↦ ε v • Λ v
  let γ : ℝ → FiniteMeasure E := fun t ↦ if t ≤ 0 then ν else σ (M + t⁻¹ - 1)
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [ContinuousWithinAt, show γ 0 = ν by simp [γ]]
      have htop : Tendsto (fun s : ℝ ↦ M + s⁻¹ - 1) (𝓝[>] 0) atTop :=
        tendsto_atTop_add_const_right (𝓝[>] (0 : ℝ)) (-1)
          (tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ)) M tendsto_inv_nhdsGT_zero)
      have hIoi : Tendsto γ (𝓝[>] 0) (𝓝 ν) := (hΛ.comp htop).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ by
          dsimp only [γ, Function.comp_apply]
          exact (ite_eq_right_iff.2 fun h ↦ absurd hs h.not_gt).symm)
      have h0 : Tendsto γ (pure 0) (𝓝 ν) := by
        simpa [γ] using (tendsto_pure_nhds γ 0)
      have hsup : Tendsto γ (pure 0 ⊔ 𝓝[>] 0) (𝓝 ν) := h0.sup hIoi
      have hsub_nhds : 𝓝[Icc 0 1] (0 : ℝ) ≤ pure 0 ⊔ 𝓝[>] (0 : ℝ) := by
        rw [← nhdsWithin_insert]
        exact nhdsWithin_mono 0 fun s hs ↦ hs.1.eq_or_lt.imp Eq.symm id
      exact hsup.mono_left hsub_nhds
    · have hIoc_nhds : Ioc 0 1 ∈ 𝓝[Icc 0 1] t := by
        rw [show Ioc (0 : ℝ) 1 = Ioi (0 : ℝ) ∩ Icc (0 : ℝ) 1 by
          ext s; simp only [mem_Ioc, mem_inter_iff, mem_Ioi, mem_Icc]
          exact ⟨fun h ↦ ⟨h.1, h.1.le, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩]
        exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht_pos)) self_mem_nhdsWithin
      have hmap : ContinuousWithinAt (fun s : ℝ ↦ M + s⁻¹ - 1) (Ioc 0 1) t :=
        ((continuousAt_const.add (continuousAt_inv₀ ht_pos.ne')).sub
          continuousAt_const).continuousWithinAt
      have hmem_Ici : MapsTo (fun s : ℝ ↦ M + s⁻¹ - 1) (Ioc 0 1) (Ici M) := fun s hs ↦ by
        have : (1 : ℝ) ≤ s⁻¹ := (one_le_inv₀ hs.1).2 hs.2
        exact mem_Ici.2 (by linarith)
      have hcongr : γ =ᶠ[𝓝[Ioc 0 1] t] (σ ∘ fun s ↦ M + s⁻¹ - 1) :=
        eventually_nhdsWithin_of_forall fun s hs ↦ by
          dsimp only [γ, Function.comp_apply]
          exact ite_eq_right_iff.2 fun h ↦ absurd hs.1 h.not_gt
      have hIoc : ContinuousWithinAt γ (Ioc 0 1) t :=
        (ContinuousWithinAt.comp (g := σ) (f := fun s : ℝ ↦ M + s⁻¹ - 1)
          (hcont _ (hmem_Ici ⟨ht_pos, ht.2⟩)) hmap hmem_Ici).congr_of_eventuallyEq
          hcongr (by simp [γ, not_le.2 ht_pos])
      exact hIoc.mono_of_mem_nhdsWithin hIoc_nhds
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγ_cont
  have hsub : σ '' Ici M ⊆ γ '' Icc 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : 1 ≤ v - M + 1 := by linarith [mem_Ici.1 hv]
    refine ⟨(v - M + 1)⁻¹, ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ hv1⟩, ?_⟩
    have hpos : ¬ (v - M + 1)⁻¹ ≤ 0 := not_le.2 (inv_pos.2 (by linarith))
    simp only [γ, hpos, ↓reduceIte, inv_inv]
    congr 1; ring
  have hcl_comp : IsCompact (closure (σ '' Ici M)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  have htight := isTightMeasureSet_of_isCompact_closure_finiteMeasure hcl_comp
  exact htight.subset fun _ ⟨v, hv, hEq⟩ ↦ ⟨σ v, ⟨v, hv, rfl⟩, hEq⟩

/-! ### 2. Concrete Positive and Mass-Nonconservation Sharpness Witnesses -/

/-- **Sharpness of the unnormalized `FiniteMeasure` rate function**: for any nonzero intensity limit
`ν ≠ 0` and nontrivial filter `[l.NeBot]`, restricting the Kullback–Leibler rate function to
probability measures (`ω univ = 1`) fails to govern `poissonEmpiricalLaw (ε i) (Λ i)`. -/
theorem not_hasLDP_poissonEmpiricalLaw_mass_one {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {Λ : ι → FiniteMeasure E} {ν : FiniteMeasure E} (hΛ : Tendsto (fun i ↦ ε i • Λ i) l (𝓝 ν))
    (hν : ν ≠ 0) :
    ¬ HasLDP l ε (fun i ↦ poissonEmpiricalLaw (ε i) (Λ i))
      (fun ω : FiniteMeasure E ↦
        if (ω : Measure E) univ = 1 then klDiv (ω : Measure E) (ν : Measure E) else ∞) := by
  intro hldp
  let F : Set (FiniteMeasure E) := {ω | (2 : ℝ≥0) ≤ ω.mass}
  have hF_closed : IsClosed F := isClosed_le continuous_const FiniteMeasure.continuous_mass
  have hup := hldp.upper_bound F hF_closed
  have hinf_top : (⨅ ω ∈ F, (if (ω : Measure E) univ = 1 then
      klDiv (ω : Measure E) (ν : Measure E) else ∞)) = ∞ :=
    eq_top_iff.2 (le_iInf₂ fun ω hω ↦ by
      have hne : (ω : Measure E) univ ≠ 1 := by
        rw [← ω.ennreal_mass]
        exact ne_of_gt (lt_of_lt_of_le (by norm_num) (ENNReal.coe_le_coe.2 hω))
      simp [hne])
  rw [hinf_top, EReal.coe_ennreal_top, EReal.neg_top] at hup
  let G : Set (FiniteMeasure E) := {ω | (2 : ℝ≥0) < ω.mass}
  have hG_open : IsOpen G := isOpen_lt continuous_const FiniteMeasure.continuous_mass
  have hm_ne : ν.mass ≠ 0 := ν.mass_ne_zero_iff.2 hν
  let ω₁ : FiniteMeasure E := (3 * ν.mass⁻¹) • ν
  have hω₁G : ω₁ ∈ G := by
    rw [mem_ofPred_eq]
    have hmass : ω₁.mass = 3 := by
      apply ENNReal.coe_injective
      rw [ω₁.ennreal_mass, FiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def,
        smul_eq_mul, ← ν.ennreal_mass, ← ENNReal.coe_mul, mul_assoc, inv_mul_cancel₀ hm_ne,
        mul_one, ENNReal.coe_ofNat]
    rw [hmass]; norm_num
  have hkl_lt_top : klDiv (ω₁ : Measure E) (ν : Measure E) < ∞ := by
    set c : ℝ≥0 := 3 * ν.mass⁻¹
    have hwd : (ω₁ : Measure E) = (ν : Measure E).withDensity (fun _ ↦ ENNReal.ofReal (c : ℝ)) := by
      ext B hB
      rw [FiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def, smul_eq_mul,
        withDensity_apply _ hB, setLIntegral_const]
      change ((c : ℝ≥0) : ℝ≥0∞) * (ν : Measure E) B = ENNReal.ofReal (c : ℝ) * (ν : Measure E) B
      rw [ENNReal.ofReal_coe_nnreal]
    have hwd' : klDiv ((ν : Measure E).withDensity (fun _ ↦ ENNReal.ofReal (c : ℝ)))
        (ν : Measure E) < ∞ := by
      rw [klDiv_withDensity_ofReal_eq_lintegral (g := fun _ ↦ (c : ℝ)) ν measurable_const
        (fun _ ↦ c.2) (integrable_const _), lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    rwa [hwd]
  have hlow := le_liminf_poissonEmpiricalLaw_isOpen hε hε_pos hΛ hG_open
  have hbot_lt : (⊥ : EReal) < -((⨅ ω ∈ G, klDiv (ω : Measure E) (ν : Measure E) : ℝ≥0∞) : EReal) :=
    lt_of_lt_of_le (by
      rw [← EReal.neg_top]
      exact EReal.neg_lt_neg_iff.2 (EReal.coe_ennreal_lt_coe_ennreal_iff.2 hkl_lt_top))
      (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
        (biInf_le (fun ω : FiniteMeasure E ↦ klDiv (ω : Measure E) (ν : Measure E)) hω₁G)))
  have hmono : liminf (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (poissonEmpiricalLaw (ε i) (Λ i) G)) l ≤
      limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (poissonEmpiricalLaw (ε i) (Λ i) F)) l :=
    (liminf_le_liminf (Filter.Eventually.of_forall fun i ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono fun _ h ↦
        (show (2 : ℝ≥0) < _ from h).le))
        (EReal.coe_nonneg.2 (NNReal.coe_nonneg (ε i))))).trans liminf_le_limsup
  exact lt_irrefl (⊥ : EReal) ((hbot_lt.trans_le (hlow.trans hmono)).trans_le hup)

end PoissonSanovPolish

section ConcreteRealWitnesses

/-- **Concrete continuous-parameter Sanov LDP on `ℝ`**: at speed `invSpeedReal` along
`atTop : Filter ℝ`, the scaled Poisson empirical measure with standard Gaussian intensity
`r • N(0, 1)` satisfies the full LDP on `FiniteMeasure ℝ` with rate function
`ω ↦ klDiv ω (gaussianReal 0 1)`. -/
theorem hasLDP_poissonEmpiricalLaw_gaussianReal :
    HasLDP atTop invSpeedReal
      (fun r : ℝ ↦ poissonEmpiricalLaw (invSpeedReal r)
        (Real.toNNReal r • (gaussianReal 0 1).toProbabilityMeasure.toFiniteMeasure))
      (fun ω : FiniteMeasure ℝ ↦ klDiv (ω : Measure ℝ) (gaussianReal 0 1)) := by
  let ν₀ : FiniteMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure.toFiniteMeasure
  have hν₀ : (ν₀ : Measure ℝ) = gaussianReal 0 1 := by simp [ν₀]
  simpa only [hν₀] using hasLDP_poissonEmpiricalLaw_smul tendsto_invSpeedReal_zero
    eventually_invSpeedReal_pos ν₀ (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [invSpeedReal_def, smul_smul, inv_mul_cancel₀ (Real.toNNReal_pos.2 hr).ne', one_smul])

/-- **Concrete sharpness witness on `ℝ`**: restricting the relative entropy rate to total-mass-`1`
measures fails `HasLDP` for the standard Gaussian scaled Poisson empirical measure along
`atTop : Filter ℝ`. -/
theorem not_hasLDP_poissonEmpiricalLaw_gaussianReal_mass_one :
    ¬ HasLDP atTop invSpeedReal
      (fun r : ℝ ↦ poissonEmpiricalLaw (invSpeedReal r)
        (Real.toNNReal r • (gaussianReal 0 1).toProbabilityMeasure.toFiniteMeasure))
      (fun ω : FiniteMeasure ℝ ↦
        if (ω : Measure ℝ) univ = 1 then klDiv (ω : Measure ℝ) (gaussianReal 0 1) else ∞) := by
  let ν₀ : FiniteMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure.toFiniteMeasure
  have hν₀ : (ν₀ : Measure ℝ) = gaussianReal 0 1 := by simp [ν₀]
  have hne : ν₀ ≠ 0 := fun h ↦ by
    have h1 : (ν₀ : Measure ℝ) univ = 1 := by rw [hν₀]; exact measure_univ
    simp [h] at h1
  have hsmul : ∀ᶠ r : ℝ in atTop,
      invSpeedReal r • Real.toNNReal r • ν₀ = ν₀ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [invSpeedReal_def, smul_smul, inv_mul_cancel₀ (Real.toNNReal_pos.2 hr).ne', one_smul]
  simpa only [hν₀] using not_hasLDP_poissonEmpiricalLaw_mass_one tendsto_invSpeedReal_zero
    eventually_invSpeedReal_pos
    (tendsto_const_nhds.congr' (hsmul.mono fun _ hEq ↦ hEq.symm)) hne

end ConcreteRealWitnesses

end ProbabilityTheory
