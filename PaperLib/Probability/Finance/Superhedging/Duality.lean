module

public import PaperLib.Probability.Finance.Superhedging.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Probability.Finance.Defs.MartingaleGains
import PaperLib.Probability.Finance.FundamentalTheorem

/-!
# Strong Superhedging Duality, Primal Attainment, and Replicability

This module proves strong Farkas superhedging and subhedging duality on finite discrete-time
markets with full-support physical measure `P`, primal attainment (`IsLeast` and `IsGreatest`) of
the superhedging and subhedging prices, the three-way replicability `List.TFAE` equating
predictable replication, equality of subhedging and superhedging prices, and constancy of
risk-neutral expectation across all equivalent martingale measures, and a nontrivial incomplete-
market separation witness on `Fin 3`.

## Main declarations

* `ProbabilityTheory.superhedgingPrice_eq_sSup_emm`,
  `ProbabilityTheory.subhedgingPrice_eq_sInf_emm`.
* `ProbabilityTheory.superhedgingPrice_mem_superhedgingCosts`,
  `ProbabilityTheory.isLeast_superhedgingCosts`,
  `ProbabilityTheory.subhedgingPrice_mem_subhedgingCosts`,
  `ProbabilityTheory.isGreatest_subhedgingCosts`.
* `ProbabilityTheory.tfae_replicable_discounted_claim`,
  `ProbabilityTheory.exists_predictable_eq_iff_subhedgingPrice_eq_superhedgingPrice`.
* `ProbabilityTheory.exists_nontrivial_subhedgingPrice_lt_superhedgingPrice`.
-/

public section

open Set MeasureTheory Finset
open scoped Matrix

namespace ProbabilityTheory

/-! ### Elementary predictable trades and strong Farkas duality -/

section ElemTrades
private abbrev ElemTradeIdx {Ω : Type*} (ι : Type*) {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (N : ℕ) :=
  Σ k : Fin N, ι × {A : Finset Ω // MeasurableSet[ℱ k.1] (A : Set Ω)}

private noncomputable def elemStrategy {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N : ℕ} (j : ElemTradeIdx ι ℱ N) : ι → ℕ → Ω → ℝ :=
  singleStepStrategy j.2.1 j.1.1 ((j.2.2.1 : Set Ω).indicator fun _ ↦ 1)

private noncomputable def elemGain {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N : ℕ} (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (j : ElemTradeIdx ι ℱ N) (ω : Ω) : ℝ :=
  multiAssetGains (discountedAssetPrice S₀ S) (elemStrategy j) N ω

private lemma elemGain_apply {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N : ℕ} (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (j : ElemTradeIdx ι ℱ N) (ω : Ω) :
    elemGain S₀ S j ω = ((j.2.2.1 : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) *
      (discountedAssetPrice S₀ S j.2.1 (j.1.1 + 1) ω - discountedAssetPrice S₀ S j.2.1 j.1.1 ω) :=
  multiAssetGains_singleStepStrategy (discountedAssetPrice S₀ S) j.2.1 j.1.2 _ ω

private lemma isPredictableStrategy_sum_elemStrategy {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N : ℕ}
    (s : Finset (ElemTradeIdx ι ℱ N)) (α : ElemTradeIdx ι ℱ N → ℝ) :
    IsPredictableStrategy ℱ N (∑ j ∈ s, α j • elemStrategy j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPredictableStrategy_zero ℱ N
  | @insert j₀ s hj₀ ih =>
    rw [Finset.sum_insert hj₀]
    exact (isPredictableStrategy_single_indicator ℱ N j₀.2.1 j₀.1.1 j₀.2.2.2 1 |>.smul (α j₀)).add
      ih

private lemma multiAssetGains_sum_elemStrategy {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N : ℕ} (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (s : Finset (ElemTradeIdx ι ℱ N)) (α : ElemTradeIdx ι ℱ N → ℝ) (ω : Ω) :
    multiAssetGains (discountedAssetPrice S₀ S) (∑ j ∈ s, α j • elemStrategy j) N ω =
      ∑ j ∈ s, α j * elemGain S₀ S j ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j₀ s hj₀ ih =>
    rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, multiAssetGains_add, multiAssetGains_smul, ih,
      elemGain]

private lemma multiAssetGains_eq_sum_fin {Ω ι : Type*} [Fintype ι]
    (X : ι → ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    multiAssetGains X ϑ N ω =
      ∑ k : Fin N, ∑ i : ι, ϑ i k.1 ω * (X i (k.1 + 1) ω - X i k.1 ω) := by
  induction N with
  | zero => simp
  | succ m ih => rw [multiAssetGains_succ, ih, Fin.sum_univ_castSucc]; rfl

private noncomputable def superhedgeMatrix {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N : ℕ} (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) :
    Matrix Ω (Unit ⊕ ElemTradeIdx ι ℱ N) ℝ :=
  Matrix.of fun ω col ↦ match col with | Sum.inl () => -1 | Sum.inr j => -elemGain S₀ S j ω

private lemma superhedgeMatrix_mulVec_apply {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N : ℕ} (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (c : ℝ)
    (α : ElemTradeIdx ι ℱ N → ℝ) [Fintype (ElemTradeIdx ι ℱ N)] (ω : Ω) :
    (superhedgeMatrix S₀ S *ᵥ Sum.elim (fun _ ↦ c) α) ω =
      -c - ∑ j : ElemTradeIdx ι ℱ N, α j * elemGain S₀ S j ω := by
  simp only [superhedgeMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_unique, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have hsum : (∑ j : ElemTradeIdx ι ℱ N, -elemGain S₀ S j ω * α j) =
      -(∑ j : ElemTradeIdx ι ℱ N, α j * elemGain S₀ S j ω) :=
    by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith
end ElemTrades

section ElemSpan
variable {Ω ι : Type*} [Finite Ω] [Fintype ι] {mΩ : MeasurableSpace Ω}
private lemma exists_elemGain_eq_of_isPredictableStrategy {ℱ : Filtration ℕ mΩ} {N : ℕ}
    (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) {ϑ : ι → ℕ → Ω → ℝ}
    (hϑ : IsPredictableStrategy ℱ N ϑ) [instFT : Fintype (ElemTradeIdx ι ℱ N)] :
    ∃ α : ElemTradeIdx ι ℱ N → ℝ, ∀ ω,
      multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω =
        ∑ j : ElemTradeIdx ι ℱ N, α j * elemGain S₀ S j ω := by
  classical
  let _ := Fintype.ofFinite Ω
  let fiber (k : ℕ) (i : ι) (r : ℝ) : Finset Ω := Finset.univ.filter fun ω' ↦ ϑ i k ω' = r
  let α : ElemTradeIdx ι ℱ N → ℝ := fun ⟨k, i, ⟨A, _⟩⟩ ↦
    if h : A.Nonempty ∧ ∃ r : ℝ, A = fiber k.1 i r then h.2.choose else 0
  refine ⟨α, fun ω ↦ ?_⟩
  rw [multiAssetGains_eq_sum_fin]
  have hsigma : (∑ j : ElemTradeIdx ι ℱ N, α j * elemGain S₀ S j ω) =
      ∑ k : Fin N, ∑ i : ι, ∑ A : {A : Finset Ω // MeasurableSet[ℱ k.1] (A : Set Ω)},
        α ⟨k, i, A⟩ * elemGain S₀ S ⟨k, i, A⟩ ω := by
    rw [Subsingleton.elim instFT (@Sigma.instFintype _ _ _ _)]
    exact (Fintype.sum_sigma (f := fun j : ElemTradeIdx ι ℱ N ↦
        α j * elemGain S₀ S j ω)).trans
      (Finset.sum_congr rfl fun k _ ↦ Fintype.sum_prod_type _)
  rw [hsigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hmeas_fiber : MeasurableSet[ℱ k.1] ((fiber k.1 i (ϑ i k.1 ω) : Finset Ω) : Set Ω) := by
    have hset : ((fiber k.1 i (ϑ i k.1 ω) : Finset Ω) : Set Ω) = ϑ i k.1 ⁻¹' {ϑ i k.1 ω} := by
      ext ω'; simp [fiber]
    rw [hset]
    let : MeasurableSpace Ω := ℱ k.1
    exact (isPredictableStrategy_iff.mp hϑ i k.1 k.2).measurable (measurableSet_singleton _)
  let A₀ : {A : Finset Ω // MeasurableSet[ℱ k.1] (A : Set Ω)} :=
    ⟨fiber k.1 i (ϑ i k.1 ω), hmeas_fiber⟩
  have hmem₀ : ω ∈ A₀.1 := Finset.mem_filter.mpr ⟨mem_univ ω, rfl⟩
  rw [Finset.sum_eq_single A₀]
  · rw [elemGain_apply]
    have hind : ((A₀.1 : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) = 1 :=
      Set.indicator_of_mem (Finset.mem_coe.mpr hmem₀) _
    have hα : α ⟨k, i, A₀⟩ = ϑ i k.1 ω := by
      have hex : A₀.1.Nonempty ∧ ∃ r : ℝ, A₀.1 = fiber k.1 i r := ⟨⟨ω, hmem₀⟩, ϑ i k.1 ω, rfl⟩
      change (if h : A₀.1.Nonempty ∧ ∃ r : ℝ, A₀.1 = fiber k.1 i r then h.2.choose else 0) =
        ϑ i k.1 ω
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact (Finset.mem_filter.mp (hex.2.choose_spec ▸ hmem₀)).2.symm
    rw [hα, hind, one_mul]
  · intro A _ hne
    rw [elemGain_apply]
    by_cases hωA : ω ∈ (A.1 : Set Ω)
    · have hα0 : α ⟨k, i, A⟩ = 0 := by
        simp only [α]
        split_ifs with h
        · exfalso
          rcases h.2 with ⟨r, hr⟩
          have hmem_fib : ω ∈ fiber k.1 i r := hr ▸ Finset.mem_coe.mp hωA
          have hr_eq : ϑ i k.1 ω = r := (Finset.mem_filter.mp hmem_fib).2
          exact hne (Subtype.ext (hr.trans (congrArg (fiber k.1 i) hr_eq.symm)))
        · rfl
      rw [hα0, zero_mul]
    · rw [Set.indicator_of_notMem hωA, zero_mul, mul_zero]
  · exact fun hA₀ ↦ False.elim (hA₀ (mem_univ A₀))

private lemma mem_superhedgingCosts_iff_exists_mulVec_le {ℱ : Filtration ℕ mΩ} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {H : Ω → ℝ} {c : ℝ}
    [Fintype (ElemTradeIdx ι ℱ N)] :
    c ∈ superhedgingCosts ℱ N S₀ S H ↔
      ∃ α : ElemTradeIdx ι ℱ N → ℝ,
        superhedgeMatrix S₀ S *ᵥ Sum.elim (fun _ ↦ c) α ≤ -H := by
  rw [mem_superhedgingCosts_iff]
  refine ⟨fun ⟨ϑ, hϑ, hdom⟩ ↦ ?_, fun ⟨α, hle⟩ ↦ ?_⟩
  · obtain ⟨α, hα⟩ := exists_elemGain_eq_of_isPredictableStrategy S₀ S hϑ
    exact ⟨α, fun ω ↦ by
      rw [superhedgeMatrix_mulVec_apply, Pi.neg_apply, ← hα ω]; linarith [hdom ω]⟩
  · refine ⟨∑ j, α j • elemStrategy j, isPredictableStrategy_sum_elemStrategy Finset.univ α,
      fun ω ↦ ?_⟩
    have hω := hle ω
    rw [superhedgeMatrix_mulVec_apply, Pi.neg_apply] at hω
    rw [multiAssetGains_sum_elemStrategy]; linarith
end ElemSpan

section StrongDuality
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
private lemma isEquivalentMartingaleMeasure_finiteWeightMeasure_of_elemGain
    [mΩ : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hP : ∀ ω, P {ω} ≠ 0)
    (hXm : ∀ i, ∀ k ≤ N, StronglyMeasurable[ℱ k] (discountedAssetPrice S₀ S i k))
    {u : Ω → ℝ} (hu_pos : ∀ ω, 0 < u ω) (hsum : ∑ ω : Ω, u ω = 1)
    (horth : ∀ j : ElemTradeIdx ι ℱ N, ∑ ω : Ω, u ω * elemGain S₀ S j ω = 0) :
    IsEquivalentMartingaleMeasure ℱ P (finiteWeightMeasure u) N S₀ S := by
  classical
  refine (isEquivalentMartingaleMeasure_finiteWeightMeasure_iff_ortho hP hXm hu_pos hsum).mpr ?_
  intro g hg
  obtain ⟨ϑ, hϑ, rfl⟩ := mem_discountedGainSubmodule_iff.mp hg
  obtain ⟨α, hα⟩ := exists_elemGain_eq_of_isPredictableStrategy S₀ S hϑ
  calc u ⬝ᵥ multiAssetGains (discountedAssetPrice S₀ S) ϑ N
      = ∑ ω : Ω, u ω * ∑ j : ElemTradeIdx ι ℱ N, α j * elemGain S₀ S j ω :=
        Finset.sum_congr rfl fun ω _ ↦ by rw [hα ω]
    _ = ∑ j : ElemTradeIdx ι ℱ N, α j * ∑ ω : Ω, u ω * elemGain S₀ S j ω := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [horth j, mul_zero]

private lemma dotProduct_le_sSup_emm_of_martingale_weights
    {mΩ : MeasurableSpace Ω} [DiscreteMeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hP : ∀ ω, P {ω} ≠ 0) (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S)
    {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω) (hsum : ∑ ω : Ω, u ω = 1)
    (horth : ∀ j : ElemTradeIdx ι ℱ N, ∑ ω : Ω, u ω * elemGain S₀ S j ω = 0) (H : Ω → ℝ) :
    ∑ ω : Ω, u ω * H ω ≤ sSup ((fun Q : Measure Ω ↦ ∫ ω, H ω ∂Q) ''
      {Q | IsEquivalentMartingaleMeasure ℱ P Q N S₀ S}) := by
  let : MeasurableSpace Ω := mΩ
  let S_emm : Set ℝ :=
    (fun Q : Measure Ω ↦ ∫ ω, H ω ∂Q) '' {Q | IsEquivalentMartingaleMeasure ℱ P Q N S₀ S}
  rcases hEMM with ⟨Q₀, hQ₀⟩
  let : IsProbabilityMeasure Q₀ := hQ₀.isProbabilityMeasure
  have hbdd : BddAbove S_emm := ⟨superhedgingPrice ℱ N S₀ S H, by
    rintro _ ⟨Q, hQ, rfl⟩; exact hQ.integral_le_superhedgingPrice H⟩
  let q₀ : Ω → ℝ := fun ω ↦ Q₀.real {ω}
  obtain ⟨hq₀_pos, hq₀_sum, hq₀_ortho_sub⟩ := hQ₀.real_singleton_pos_and_ortho hP
  have hQ₀_int : ∀ f : Ω → ℝ, ∫ ω, f ω ∂Q₀ = ∑ ω : Ω, q₀ ω * f ω := fun f ↦ by
    rw [eq_finiteWeightMeasure_real Q₀, integral_finiteWeightMeasure (fun ω ↦ (hq₀_pos ω).le),
      dotProduct]
  have hq₀_orth : ∀ j : ElemTradeIdx ι ℱ N, ∑ ω : Ω, q₀ ω * elemGain S₀ S j ω = 0 := fun j ↦
    hq₀_ortho_sub (elemGain S₀ S j) (multiAssetGains_mem_discountedGainSubmodule
      (isPredictableStrategy_single_indicator ℱ N j.2.1 j.1.1 j.2.2.2 1))
  by_contra hlt
  push Not at hlt
  set M := sSup S_emm
  set U := ∑ ω : Ω, u ω * H ω
  set V := ∑ ω : Ω, q₀ ω * H ω
  have hVM : V ≤ M := (hQ₀_int H).symm.trans_le (le_csSup hbdd ⟨Q₀, hQ₀, rfl⟩)
  have hUV_pos : 0 < U - V := by linarith
  have hUM_pos : 0 < U - M := by linarith
  let t : ℝ := min (1 / 2) ((U - M) / (2 * (U - V)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hUM_pos (by linarith))
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_bound : t * (U - V) ≤ (U - M) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ((U - M) / (2 * (U - V))))
      hUV_pos.le
    have hne : U - V ≠ 0 := hUV_pos.ne'
    exact hmul.trans_eq (by field_simp)
  let u_t : Ω → ℝ := fun ω ↦ (1 - t) * u ω + t * q₀ ω
  have hut_pos : ∀ ω, 0 < u_t ω := fun ω ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht_lt_one.le) (hu ω))
      (mul_pos ht_pos (hq₀_pos ω))
  have hut_sum : ∑ ω : Ω, u_t ω = 1 := by
    simp only [u_t, q₀, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hq₀_sum]; ring
  have hut_orth : ∀ j : ElemTradeIdx ι ℱ N, ∑ ω : Ω, u_t ω * elemGain S₀ S j ω = 0 := fun j ↦ by
    have hlin : (∑ ω : Ω, u_t ω * elemGain S₀ S j ω) =
        (1 - t) * (∑ ω : Ω, u ω * elemGain S₀ S j ω) +
          t * (∑ ω : Ω, q₀ ω * elemGain S₀ S j ω) := by
      simp only [u_t, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlin, horth j, hq₀_orth j, mul_zero, mul_zero, add_zero]
  have hemm_t : IsEquivalentMartingaleMeasure ℱ P (finiteWeightMeasure u_t) N S₀ S :=
    isEquivalentMartingaleMeasure_finiteWeightMeasure_of_elemGain hP
      hQ₀.stronglyMeasurable_discountedAssetPrice hut_pos hut_sum hut_orth
  have hint_t : ∫ ω, H ω ∂(finiteWeightMeasure u_t) = (1 - t) * U + t * V := by
    rw [integral_finiteWeightMeasure (fun ω ↦ (hut_pos ω).le), dotProduct]
    simp only [u_t, U, V, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hle_M : (1 - t) * U + t * V ≤ M :=
    hint_t ▸ le_csSup hbdd ⟨finiteWeightMeasure u_t, hemm_t, rfl⟩
  have hexpand : (1 - t) * U + t * V = U - t * (U - V) := by ring
  linarith [ht_bound, hexpand, hle_M, hUM_pos]
end StrongDuality

section StrongDualityPublic
variable {Ω ι : Type*} [Finite Ω] [Fintype ι] {mΩ : MeasurableSpace Ω} [DiscreteMeasurableSpace Ω]

/-- **Strong superhedging duality on finite spaces:** when every elementary outcome carries nonzero
physical mass and at least one equivalent martingale measure exists, the discounted superhedging
price equals the supremum of risk-neutral expectations across all equivalent martingale measures. -/
theorem superhedgingPrice_eq_sSup_emm {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} (hP : ∀ ω, P {ω} ≠ 0)
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    superhedgingPrice ℱ N S₀ S H =
      sSup ((fun Q : Measure Ω ↦ ∫ ω, H ω ∂Q) ''
        {Q | IsEquivalentMartingaleMeasure ℱ P Q N S₀ S}) := by
  classical
  let _ := Fintype.ofFinite Ω
  refine le_antisymm ?_ ?_
  · let A := superhedgeMatrix (ℱ := ℱ) (N := N) S₀ S
    let δ := superhedgingPrice ℱ N S₀ S H
    have hfeas : ∃ x : Unit ⊕ ElemTradeIdx ι ℱ N → ℝ, A *ᵥ x ≤ -H := by
      obtain ⟨c₀, hc₀⟩ := superhedgingCosts_nonempty ℱ N S₀ S H
      obtain ⟨α₀, hα₀⟩ := mem_superhedgingCosts_iff_exists_mulVec_le.mp hc₀
      exact ⟨Sum.elim (fun _ ↦ c₀) α₀, hα₀⟩
    have hvalid : ∀ x : Unit ⊕ ElemTradeIdx ι ℱ N → ℝ, A *ᵥ x ≤ -H →
        (Sum.elim (fun _ ↦ (-1 : ℝ)) 0) ⬝ᵥ x ≤ -δ := by
      intro x hx
      have hx_eq : x = Sum.elim (fun _ ↦ x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) := by
        ext col; rcases col with ⟨⟩ | j <;> rfl
      have hc_mem : x (Sum.inl ()) ∈ superhedgingCosts ℱ N S₀ S H :=
        mem_superhedgingCosts_iff_exists_mulVec_le.mpr ⟨fun j ↦ x (Sum.inr j), hx_eq ▸ hx⟩
      have hδ_le : δ ≤ x (Sum.inl ()) := by
        rw [show δ = superhedgingPrice ℱ N S₀ S H from rfl, superhedgingPrice_def]
        exact csInf_le (bddBelow_superhedgingCosts hEMM H) hc_mem
      have hdot : (Sum.elim (fun _ ↦ (-1 : ℝ)) (0 : ElemTradeIdx ι ℱ N → ℝ)) ⬝ᵥ x =
          -x (Sum.inl ()) := by simp [dotProduct, Fintype.sum_sum_type]
      linarith
    obtain ⟨u, hu, hAu, hub⟩ :=
      (A.farkas_affine hfeas (Sum.elim (fun _ ↦ (-1 : ℝ)) 0) (-δ)).mp hvalid
    have husum : ∑ ω : Ω, u ω = 1 := by
      have h0 := congrFun hAu (Sum.inl ())
      simp only [A, superhedgeMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Sum.elim_inl, neg_mul, one_mul, Finset.sum_neg_distrib] at h0; linarith
    have huorth : ∀ j : ElemTradeIdx ι ℱ N, ∑ ω : Ω, u ω * elemGain S₀ S j ω = 0 := fun j ↦ by
      have hj := congrFun hAu (Sum.inr j)
      simp only [A, superhedgeMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, neg_mul, Finset.sum_neg_distrib] at hj
      have hcomm : (∑ ω : Ω, elemGain S₀ S j ω * u ω) = ∑ ω : Ω, u ω * elemGain S₀ S j ω :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    have hδ_le_uH : δ ≤ ∑ ω : Ω, u ω * H ω := by
      have hneg : u ⬝ᵥ (-H) = -(∑ ω : Ω, u ω * H ω) := by
        simp [dotProduct, mul_neg, Finset.sum_neg_distrib]
      linarith
    exact hδ_le_uH.trans
      (dotProduct_le_sSup_emm_of_martingale_weights hP hEMM hu husum huorth H)
  · rcases hEMM with ⟨Q₀, hQ₀⟩
    refine csSup_le ⟨∫ ω, H ω ∂Q₀, Q₀, hQ₀, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩; exact hQ.integral_le_superhedgingPrice H

/-- **Strong subhedging duality on finite spaces:** when every elementary outcome carries nonzero
physical mass and at least one equivalent martingale measure exists, the discounted subhedging price
equals the infimum of risk-neutral expectations across all equivalent martingale measures. -/
theorem subhedgingPrice_eq_sInf_emm {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} (hP : ∀ ω, P {ω} ≠ 0)
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    subhedgingPrice ℱ N S₀ S H =
      sInf ((fun Q : Measure Ω ↦ ∫ ω, H ω ∂Q) ''
        {Q | IsEquivalentMartingaleMeasure ℱ P Q N S₀ S}) := by
  rw [subhedgingPrice_eq_neg_superhedgingPrice_neg, superhedgingPrice_eq_sSup_emm hP hEMM (-H),
    Real.sInf_def, neg_inj]
  congr 1
  ext r; simp only [Set.mem_neg, Set.mem_image]
  refine exists_congr fun Q ↦ and_congr_right fun _ ↦ ?_
  have hneg : ∫ ω, (-H) ω ∂Q = -∫ ω, H ω ∂Q := integral_neg H
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Primal attainment of the superhedging price:** on an arbitrage-free finite market with
full-support physical measure `P`, `superhedgingPrice ℱ N S₀ S H` belongs to
`superhedgingCosts ℱ N S₀ S H`. -/
theorem superhedgingPrice_mem_superhedgingCosts {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} (hP : ∀ ω, P {ω} ≠ 0)
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    superhedgingPrice ℱ N S₀ S H ∈ superhedgingCosts ℱ N S₀ S H := by
  classical
  let _ := Fintype.ofFinite Ω; let A := superhedgeMatrix (ℱ := ℱ) (N := N) S₀ S
  let δ := superhedgingPrice ℱ N S₀ S H
  let D : Matrix (Ω ⊕ Unit) (Unit ⊕ ElemTradeIdx ι ℱ N) ℝ := Matrix.of fun row col ↦
    match row, col with
    | Sum.inl ω, col => A ω col
    | Sum.inr (), Sum.inl () => 1
    | Sum.inr (), Sum.inr _ => 0
  let d : Ω ⊕ Unit → ℝ := Sum.elim (-H) (fun _ ↦ δ)
  suffices hfeas : ∃ x : Unit ⊕ ElemTradeIdx ι ℱ N → ℝ, D *ᵥ x ≤ d by
    rcases hfeas with ⟨x, hx⟩
    have hc_le : x (Sum.inl ()) ≤ δ := by
      simpa [D, d, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hx (Sum.inr ())
    have hAx : A *ᵥ Sum.elim (fun _ ↦ x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) ≤ -H := fun ω ↦ by
      have hω : (A *ᵥ x) ω ≤ (-H) ω := hx (Sum.inl ω)
      have hx_eq : Sum.elim (fun _ ↦ x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) = x := by
        ext col; rcases col with ⟨⟩ | j <;> rfl
      rwa [hx_eq]
    exact mem_superhedgingCosts_of_le (mem_superhedgingCosts_iff_exists_mulVec_le.mpr ⟨_, hAx⟩)
      hc_le
  rw [D.exists_mulVec_le_iff_not_exists_dual d]
  rintro ⟨w, hw, hDw, hwd⟩
  let u : Ω → ℝ := fun ω ↦ w (Sum.inl ω)
  let lam : ℝ := w (Sum.inr ())
  have hu : ∀ ω, 0 ≤ u ω := fun ω ↦ hw (Sum.inl ω)
  have hlam_nn : 0 ≤ lam := hw (Sum.inr ())
  have hlam_eq : ∑ ω : Ω, u ω = lam := by
    have h0 := congrFun hDw (Sum.inl ())
    simp only [D, A, superhedgeMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Matrix.of_apply, neg_mul, one_mul,
      Finset.sum_neg_distrib] at h0
    have h0' : -(∑ ω : Ω, u ω) + lam = 0 := h0; linarith
  have huorth : ∀ j : ElemTradeIdx ι ℱ N, ∑ ω : Ω, u ω * elemGain S₀ S j ω = 0 := fun j ↦ by
    have hj := congrFun hDw (Sum.inr j)
    simp only [D, A, superhedgeMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Matrix.of_apply, Pi.zero_apply, neg_mul,
      zero_mul, add_zero, Finset.sum_neg_distrib] at hj
    have hj' : -(∑ ω : Ω, elemGain S₀ S j ω * u ω) = 0 := hj
    have hcomm : (∑ ω : Ω, elemGain S₀ S j ω * u ω) = ∑ ω : Ω, u ω * elemGain S₀ S j ω :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hstrict : lam * δ < ∑ ω : Ω, u ω * H ω := by
    simp only [d, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
      Sum.elim_inr, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hwd
    have hwd' : -(∑ ω : Ω, u ω * H ω) + lam * δ < 0 := hwd; linarith
  rcases hlam_nn.eq_or_lt with hlam0 | hlam_pos
  · have hu0 : ∀ ω, u ω = 0 := fun ω ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦ hu ω').mp (hlam_eq.trans hlam0.symm) ω
        (mem_univ ω)
    have hsum0 : ∑ ω : Ω, u ω * H ω = 0 := Finset.sum_eq_zero fun ω _ ↦ by rw [hu0 ω, zero_mul]
    have hlam_mul0 : lam * δ = 0 := by rw [← hlam0, zero_mul]
    linarith
  · let u' : Ω → ℝ := fun ω ↦ lam⁻¹ * u ω
    have hu'_nn : ∀ ω, 0 ≤ u' ω := fun ω ↦ mul_nonneg (inv_nonneg.mpr hlam_pos.le) (hu ω)
    have hu'_sum : ∑ ω : Ω, u' ω = 1 := by
      simp only [u', ← Finset.mul_sum, hlam_eq, inv_mul_cancel₀ hlam_pos.ne']
    have hu'_orth : ∀ j : ElemTradeIdx ι ℱ N, ∑ ω : Ω, u' ω * elemGain S₀ S j ω = 0 := fun j ↦ by
      have hmul : (∑ ω : Ω, u' ω * elemGain S₀ S j ω) =
          lam⁻¹ * ∑ ω : Ω, u ω * elemGain S₀ S j ω := by
        simp only [u', mul_assoc, ← Finset.mul_sum]
      rw [hmul, huorth j, mul_zero]
    have hu'_le : ∑ ω : Ω, u' ω * H ω ≤ δ := by
      rw [show δ = superhedgingPrice ℱ N S₀ S H from rfl, superhedgingPrice_eq_sSup_emm hP hEMM H]
      exact dotProduct_le_sSup_emm_of_martingale_weights hP hEMM hu'_nn hu'_sum hu'_orth H
    have hmul_le := mul_le_mul_of_nonneg_left hu'_le hlam_pos.le
    have hlhs : lam * ∑ ω : Ω, u' ω * H ω = ∑ ω : Ω, u ω * H ω := by
      simp only [u', mul_assoc, ← Finset.mul_sum, mul_inv_cancel_left₀ hlam_pos.ne']
    linarith

/-- `superhedgingPrice ℱ N S₀ S H` is the least element of `superhedgingCosts ℱ N S₀ S H`. -/
theorem isLeast_superhedgingCosts {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} (hP : ∀ ω, P {ω} ≠ 0)
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    IsLeast (superhedgingCosts ℱ N S₀ S H) (superhedgingPrice ℱ N S₀ S H) :=
  ⟨superhedgingPrice_mem_superhedgingCosts hP hEMM H,
    fun _ hc ↦ by rw [superhedgingPrice_def]; exact csInf_le (bddBelow_superhedgingCosts hEMM H) hc⟩

/-- **Primal attainment of the subhedging price:** on an arbitrage-free finite market with
full-support physical measure `P`, `subhedgingPrice ℱ N S₀ S H` belongs to
`subhedgingCosts ℱ N S₀ S H`. -/
theorem subhedgingPrice_mem_subhedgingCosts {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} (hP : ∀ ω, P {ω} ≠ 0)
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    subhedgingPrice ℱ N S₀ S H ∈ subhedgingCosts ℱ N S₀ S H := by
  rw [mem_subhedgingCosts_iff_neg_mem_superhedgingCosts,
    subhedgingPrice_eq_neg_superhedgingPrice_neg, neg_neg]
  exact superhedgingPrice_mem_superhedgingCosts hP hEMM (-H)

/-- `subhedgingPrice ℱ N S₀ S H` is the greatest element of `subhedgingCosts ℱ N S₀ S H`. -/
theorem isGreatest_subhedgingCosts {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} (hP : ∀ ω, P {ω} ≠ 0)
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    IsGreatest (subhedgingCosts ℱ N S₀ S H) (subhedgingPrice ℱ N S₀ S H) :=
  ⟨subhedgingPrice_mem_subhedgingCosts hP hEMM H,
    fun _ hc ↦ by rw [subhedgingPrice_def]; exact le_csSup (bddAbove_subhedgingCosts hEMM H) hc⟩

/-- **Three-way replicability criterion (`List.TFAE`):** in an arbitrage-free finite market with
full-support physical measure `P`, a discounted claim `H : Ω → ℝ` is attainable by a predictable
strategy if and only if its subhedging and superhedging prices coincide, if and only if its
risk-neutral expectation is constant across all equivalent martingale measures. -/
theorem tfae_replicable_discounted_claim {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} (hP : ∀ ω, P {ω} ≠ 0)
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    List.TFAE
      [∃ (c : ℝ) (ϑ : ι → ℕ → Ω → ℝ), IsPredictableStrategy ℱ N ϑ ∧
          ∀ ω, H ω = c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω,
       subhedgingPrice ℱ N S₀ S H = superhedgingPrice ℱ N S₀ S H,
       ∀ Q₁ Q₂, IsEquivalentMartingaleMeasure ℱ P Q₁ N S₀ S →
          IsEquivalentMartingaleMeasure ℱ P Q₂ N S₀ S →
          ∫ ω, H ω ∂Q₁ = ∫ ω, H ω ∂Q₂] := by
  tfae_have 1 → 3 := by
    rintro ⟨c, ϑ, hϑ, hrep⟩ Q₁ Q₂ hQ₁ hQ₂
    have hint : ∀ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S → ∫ ω, H ω ∂Q = c := fun Q hQ ↦
      le_antisymm
        (hQ.integral_le_of_mem_superhedgingCosts
          (mem_superhedgingCosts_iff.mpr ⟨ϑ, hϑ, fun ω ↦ (hrep ω).le⟩))
        (hQ.le_integral_of_mem_subhedgingCosts
          (mem_subhedgingCosts_iff.mpr ⟨ϑ, hϑ, fun ω ↦ (hrep ω).ge⟩))
    rw [hint Q₁ hQ₁, hint Q₂ hQ₂]
  tfae_have 3 → 2 := by
    intro hconst
    rcases hEMM with ⟨Q₀, hQ₀⟩
    have hset : ((fun Q : Measure Ω ↦ ∫ ω, H ω ∂Q) ''
        {Q | IsEquivalentMartingaleMeasure ℱ P Q N S₀ S}) = {∫ ω, H ω ∂Q₀} := by
      ext r; exact ⟨fun ⟨Q, hQ, hr⟩ ↦ hr ▸ Set.mem_singleton_iff.mpr (hconst Q Q₀ hQ hQ₀),
        fun hr ↦ Set.mem_singleton_iff.mp hr ▸ ⟨Q₀, hQ₀, rfl⟩⟩
    rw [subhedgingPrice_eq_sInf_emm hP ⟨Q₀, hQ₀⟩ H,
      superhedgingPrice_eq_sSup_emm hP ⟨Q₀, hQ₀⟩ H, hset, csInf_singleton, csSup_singleton]
  tfae_have 2 → 1 := by
    let _ := Fintype.ofFinite Ω; let : MeasurableSpace Ω := mΩ; intro heq
    set c := superhedgingPrice ℱ N S₀ S H
    obtain ⟨ϑ, hϑ, hdom⟩ :=
      mem_superhedgingCosts_iff.mp (superhedgingPrice_mem_superhedgingCosts hP hEMM H)
    rcases hEMM with ⟨Q₀, hQ₀⟩
    let : IsProbabilityMeasure Q₀ := hQ₀.isProbabilityMeasure
    refine ⟨c, ϑ, hϑ, fun ω₀ ↦ ?_⟩
    have hc_eq : ∫ ω, H ω ∂Q₀ = c :=
      le_antisymm (hQ₀.integral_le_superhedgingPrice H) (heq ▸ hQ₀.subhedgingPrice_le_integral H)
    let u : Ω → ℝ := fun ω ↦ c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω - H ω
    have hu_nn : ∀ ω, 0 ≤ u ω := fun ω ↦ sub_nonneg.mpr (hdom ω)
    have hu_int0 : ∫ ω, u ω ∂Q₀ = 0 := by
      have hintG : Integrable (multiAssetGains (discountedAssetPrice S₀ S) ϑ N) Q₀ :=
        Integrable.of_finite
      have h1 : Integrable (fun ω ↦ c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω) Q₀ :=
        Integrable.of_finite
      rw [show u = fun ω ↦ (c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω) - H ω from rfl,
        integral_sub h1 Integrable.of_finite, integral_add (integrable_const c) hintG,
        integral_const, probReal_univ, one_smul,
        integral_multiAssetGains hQ₀.stronglyMeasurable_discountedAssetPrice
          hQ₀.integrable_discountedAssetPrice hQ₀.condExp_discountedAssetPrice hϑ
          (fun _ _ _ ↦ Integrable.of_finite) le_rfl,
        add_zero, hc_eq, sub_self]
    rw [integral_fintype (Integrable.of_finite (f := u))] at hu_int0
    have hterm0 : Q₀.real {ω₀} • u ω₀ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦
        smul_nonneg ENNReal.toReal_nonneg (hu_nn ω)).mp hu_int0 ω₀ (mem_univ ω₀)
    have hu0 : u ω₀ = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left ((hQ₀.real_singleton_pos_and_ortho hP).1 ω₀).ne'
    linarith [show u ω₀ = c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω₀ - H ω₀ from rfl]
  tfae_finish

/-- Equivalence between predictable replicability of a discounted claim `H` and equality of its
subhedging and superhedging prices. -/
theorem exists_predictable_eq_iff_subhedgingPrice_eq_superhedgingPrice
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hP : ∀ ω, P {ω} ≠ 0) (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    (∃ (c : ℝ) (ϑ : ι → ℕ → Ω → ℝ), IsPredictableStrategy ℱ N ϑ ∧
      ∀ ω, H ω = c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω) ↔
      subhedgingPrice ℱ N S₀ S H = superhedgingPrice ℱ N S₀ S H :=
  (tfae_replicable_discounted_claim hP hEMM H).out 1 2

/-- Nontrivial incomplete-market superhedging separation witness on `Fin 3`: from the
arbitrage-free incomplete trinomial market (`exists_nontrivial_incomplete_trinomial_market`), an
equivalent martingale measure exists, a constant claim satisfies
`subhedgingPrice = superhedgingPrice`, and the discounted non-attainable claim satisfies
`subhedgingPrice < superhedgingPrice`. -/
theorem exists_nontrivial_subhedgingPrice_lt_superhedgingPrice :
    ∃ (P : Measure (Fin 3)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 3)))
      (S₀ : ℕ → Fin 3 → ℝ) (S : Unit → ℕ → Fin 3 → ℝ) (H_att H_inc : Fin 3 → ℝ),
      IsProbabilityMeasure P ∧ (∀ ω, P {ω} ≠ 0) ∧
      (∃ Q, IsEquivalentMartingaleMeasure ℱ P Q 1 S₀ S) ∧
      subhedgingPrice ℱ 1 S₀ S H_att = superhedgingPrice ℱ 1 S₀ S H_att ∧
      subhedgingPrice ℱ 1 S₀ S H_inc < superhedgingPrice ℱ 1 S₀ S H_inc := by
  obtain ⟨P, Q₁, _, ℱ, S₀, S, H, hP_prob, hP_supp, _, _, hemm₁, _, _, hnotAtt, _⟩ :=
    exists_nontrivial_incomplete_trinomial_market
  let H_att : Fin 3 → ℝ := fun _ ↦ 1
  let H_inc : Fin 3 → ℝ := fun ω ↦ H ω / S₀ 1 ω
  refine ⟨P, ℱ, S₀, S, H_att, H_inc, hP_prob, hP_supp, ⟨Q₁, hemm₁⟩, ?_, ?_⟩
  · exact (exists_predictable_eq_iff_subhedgingPrice_eq_superhedgingPrice hP_supp ⟨Q₁, hemm₁⟩
      H_att).mp ⟨1, 0, isPredictableStrategy_zero ℱ 1, fun ω ↦ by simp [H_att]⟩
  · refine lt_of_le_of_ne (subhedgingPrice_le_superhedgingPrice ⟨Q₁, hemm₁⟩ H_inc) fun heq ↦ ?_
    exact hnotAtt (isAttainableClaim_iff.mpr
      ((exists_predictable_eq_iff_subhedgingPrice_eq_superhedgingPrice hP_supp
        ⟨Q₁, hemm₁⟩ H_inc).mpr heq))
end StrongDualityPublic

end ProbabilityTheory
