module

public import PaperLib.Probability.Combinatorics.InfiniteUrn.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Data.Set.FiniteExhaustion
import TauCeti.Probability.Moments.Variance

/-!
# Continuous-Time / Poissonized Infinite Urn Central Limit Theorems

This module proves measurability of countable occupancy counts without summability assumptions,
the discrete-versus-continuous variance divergence equivalence `poissonUrnVariance`, and the
continuous-time / Poissonized infinite urn central limit theorem for arbitrary countably generated
filters, real arrival times (including `expMeasure`), and extended-nonnegative arrival times.

## Main declarations

* `PaperLib.ProbabilityTheory.measurable_ncard_setOf_mem`: measurability of countable occupancy
  counts `ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ)` without summability assumptions.
* `PaperLib.ProbabilityTheory.tendsto_poissonUrnVariance_nat_iff`: equivalence between divergence
  of `poissonUrnVariance r` along `ℕ` and along `ℝ`.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_ncard_setOf_mem`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_ncard_setOf_mem_gaussianReal`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_ncard_expMeasure_le`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_ncard_expMeasure_le_sub_integral`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_ncard_hasLaw_expMeasure_le`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_ncard_ennreal_le`: continuous-time /
  Poissonized infinite urn central limit theorems.

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Exhaustions, Measurability, and Filtering Helpers -/

section Helpers

private noncomputable def countableFinsetExhaustion (ι : Type*) [Countable ι] : ℕ → Finset ι :=
  fun n ↦ (((Set.countable_univ : (Set.univ : Set ι).Countable).finiteExhaustion).finite n).toFinset

private lemma countableFinsetExhaustion_mono (ι : Type*) [Countable ι] :
    Monotone (countableFinsetExhaustion ι) := by
  classical
  intro m n hmn i hi
  let K := (Set.countable_univ : (Set.univ : Set ι).Countable).finiteExhaustion
  exact (K.finite n).mem_toFinset.mpr (K.mono hmn ((K.finite m).mem_toFinset.mp hi))

private lemma exists_mem_countableFinsetExhaustion {ι : Type*} [Countable ι] (i : ι) :
    ∃ n : ℕ, i ∈ countableFinsetExhaustion ι n := by
  classical
  let K := (Set.countable_univ : (Set.univ : Set ι).Countable).finiteExhaustion
  have hi : i ∈ ⋃ n, K n := by rw [K.iUnion_eq]; exact Set.mem_univ i
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
  exact ⟨n, (K.finite n).mem_toFinset.mpr hn⟩

private lemma tendsto_countableFinsetExhaustion {ι : Type*} [Countable ι] :
    Tendsto (countableFinsetExhaustion ι) atTop atTop := by
  classical
  refine tendsto_atTop_atTop.mpr fun t ↦ ?_
  let f : {i // i ∈ t} → ℕ := fun i ↦ (exists_mem_countableFinsetExhaustion i.1).choose
  refine ⟨t.attach.sup f, fun n hn i hi ↦ countableFinsetExhaustion_mono ι
    ((Finset.le_sup (Finset.mem_attach _ ⟨i, hi⟩)).trans hn)
    (exists_mem_countableFinsetExhaustion i).choose_spec⟩

private lemma exists_subset_countableFinsetExhaustion {ι : Type*} [Countable ι] {s : Set ι}
    (hs : s.Finite) : ∃ N : ℕ, s ⊆ (countableFinsetExhaustion ι N : Set ι) := by
  classical
  let f : {i // i ∈ hs.toFinset} → ℕ := fun i ↦ (exists_mem_countableFinsetExhaustion i.1).choose
  refine ⟨hs.toFinset.attach.sup f, fun i hi ↦ Finset.mem_coe.mpr <|
    countableFinsetExhaustion_mono ι
      (Finset.le_sup (Finset.mem_attach _ ⟨i, hs.mem_toFinset.mpr hi⟩))
      (exists_mem_countableFinsetExhaustion i).choose_spec⟩

private lemma tendsto_exhaustion_sum_indicator_ncard {ι Ω : Type*} [Countable ι]
    {A : ι → Set Ω} {ω : Ω} (hfin : {i : ι | ω ∈ A i}.Finite) :
    Tendsto (fun n ↦ ∑ i ∈ countableFinsetExhaustion ι n, (A i).indicator (1 : Ω → ℝ) ω)
      atTop (𝓝 ({i : ι | ω ∈ A i}.ncard : ℝ)) := by
  classical
  obtain ⟨N, hN⟩ := exists_subset_countableFinsetExhaustion hfin
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hsub := hN.trans (Finset.coe_subset.mpr (countableFinsetExhaustion_mono ι hn))
  have heq : ∑ i ∈ countableFinsetExhaustion ι n, (A i).indicator (1 : Ω → ℝ) ω =
      ∑ i ∈ hfin.toFinset, (A i).indicator (1 : Ω → ℝ) ω := by
    symm
    exact Finset.sum_subset (fun i hi ↦ Finset.mem_coe.mp (hsub (hfin.mem_toFinset.mp hi)))
      fun i _ hni ↦ by
        rw [Set.indicator_of_notMem (s := A i) (fun hmem ↦ hni (hfin.mem_toFinset.mpr hmem))]
  have hones : ∑ i ∈ hfin.toFinset, (A i).indicator (1 : Ω → ℝ) ω =
      ∑ _i ∈ hfin.toFinset, (1 : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Set.indicator_of_mem (s := A i) (hfin.mem_toFinset.mp hi), Pi.one_apply]
  rw [heq, hones, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext i
  rw [Finset.mem_coe, hfin.mem_toFinset]

/-- For any countable family of measurable sets `A : ι → Set Ω`, the occupancy count
`ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ)` is measurable (returning `0` when the active set is
infinite). -/
lemma measurable_ncard_setOf_mem {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable fun ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ) := by
  classical
  let s := countableFinsetExhaustion ι
  let E : Set Ω := ⋃ N : ℕ, ⋂ i : {i : ι // i ∉ s N}, (A i.1)ᶜ
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun i ↦ (hA i.1).compl
  have hE_iff : ∀ ω, ω ∈ E ↔ {i : ι | ω ∈ A i}.Finite := fun ω ↦ ⟨fun hω ↦ by
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hω
    exact (s N).finite_toSet.subset fun i hi ↦ by
      by_contra hni; exact (Set.mem_iInter.mp hN ⟨i, hni⟩) hi,
    fun hfin ↦ by
      obtain ⟨N, hN⟩ := exists_subset_countableFinsetExhaustion hfin
      exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter.mpr fun i hiA ↦
        i.2 (Finset.mem_coe.mp (hN hiA))⟩⟩
  let f : ℕ → Ω → ℝ :=
    fun n ω ↦ E.indicator (fun ω' ↦ ∑ i ∈ s n, (A i).indicator (1 : Ω → ℝ) ω') ω
  refine measurable_of_tendsto_metrizable (f := f) (fun n ↦
    (Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hA i)).indicator hE_meas)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ E
  · simpa only [f, Set.indicator_of_mem hω] using
      tendsto_exhaustion_sum_indicator_ncard ((hE_iff ω).mp hω)
  · have hinf : {i : ι | ω ∈ A i}.Infinite := by simpa only [Set.Infinite, hE_iff ω] using hω
    rw [show ({i : ι | ω ∈ A i}.ncard : ℝ) = 0 by simp [hinf.ncard]]
    simpa only [f, Set.indicator_of_notMem hω] using tendsto_const_nhds

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨(max b 0) ^ 2, fun _ hx ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩

private lemma iIndepSet_filter_compl {ι Ω : Type*} [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A P)
    (F : Finset ι) :
    iIndepSet (fun i ↦ if i ∈ F then (∅ : Set Ω) else A i) P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let B : ι → Set Ω := fun i ↦ if i ∈ F then ∅ else A i
  have hB : ∀ i, MeasurableSet (B i) := fun i ↦ by by_cases hi : i ∈ F <;> simp [B, hi, hA i]
  rw [iIndepSet_iff_meas_biInter hB]
  intro s
  by_cases hs : ∃ i ∈ s, i ∈ F
  · obtain ⟨i₀, hi₀s, hi₀F⟩ := hs
    have hL : P (⋂ i ∈ s, B i) = 0 :=
      measure_mono_null ((Set.biInter_subset_of_mem hi₀s).trans_eq (by simp [B, hi₀F]))
        measure_empty
    rw [hL, Finset.prod_eq_zero hi₀s (by simp [B, hi₀F])]
  · push Not at hs
    have heq : ∀ i ∈ s, B i = A i := fun i hi ↦ by simp [B, hs i hi]
    rw [Set.iInter₂_congr heq, Finset.prod_congr rfl fun i hi ↦ congrArg P (heq i hi)]
    exact (iIndepSet_iff_meas_biInter hA).mp hind s

end Helpers

/-! ### Continuous-Time / Poissonized Infinite Urn CLT -/

section PoissonizedCLT

/-- Divergence of `poissonUrnVariance r` along `ℕ` is equivalent to divergence along `ℝ`. -/
theorem tendsto_poissonUrnVariance_nat_iff {ι : Type*} {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r) :
    Tendsto (fun n : ℕ ↦ poissonUrnVariance r n) atTop atTop ↔
      Tendsto (poissonUrnVariance r) atTop atTop := by
  refine ⟨fun hnat ↦ tendsto_atTop_atTop.mpr fun M ↦ ?_,
    fun hreal ↦ hreal.comp tendsto_natCast_atTop_atTop⟩
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hnat (M + ∑' i, r i)
  refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht
  let n : ℕ := ⌊t⌋₊
  have hdiff : |t - (n : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht0))]; linarith [Nat.lt_floor_add_one t]
  have hbound := (abs_poissonUrnVariance_sub_le hr₀ hr (Nat.cast_nonneg n) ht0).trans
    (mul_le_of_le_one_right (tsum_nonneg hr₀) hdiff)
  linarith [(abs_le.mp hbound).1, hN n (Nat.le_floor ht)]

private lemma tendstoInDistribution_ncard_setOf_mem_nat {ι Ω' : Type*} {Ω : ℕ → Type*}
    [Countable ι] [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {A : (n : ℕ) → ι → Set (Ω n)}
    (hA_meas : ∀ n i, MeasurableSet (A n i))
    (hA_indep : ∀ n, iIndepSet (A n) (P n))
    (hA_prob : ∀ n i, (P n).real (A n i) = 1 - Real.exp (-r i * u n))
    (hvar_ge : ∀ n, 2 ≤ poissonUrnVariance r (u n))
    (hvar : Tendsto (fun n ↦ poissonUrnVariance r (u n)) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ (({i : ι | ω ∈ A n i}.ncard : ℝ) - poissonUrnMean r (u n)) /
        √(poissonUrnVariance r (u n)))
      atTop Z P P' := by
  classical
  let sEx := countableFinsetExhaustion ι
  have hsum_p : ∀ n, Summable fun i ↦ (P n).real (A n i) := fun n ↦ by
    simp_rw [hA_prob n]; exact summable_one_sub_exp_neg_mul hr₀ hr (hu n)
  let v : ℕ → ι → ℝ := fun n i ↦ (P n).real (A n i) * (1 - (P n).real (A n i))
  have hv_eq : ∀ n i, v n i = Real.exp (-r i * u n) * (1 - Real.exp (-r i * u n)) := fun n i ↦ by
    dsimp [v]; rw [hA_prob n i]; ring
  have hv_nn : ∀ n i, 0 ≤ v n i := fun n i ↦ by
    rw [hv_eq n i]
    exact mul_nonneg (Real.exp_pos _).le (by
      rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg (hr₀ i) (hu n)))
  have hv_sum : ∀ n, Summable (v n) := fun n ↦ by
    rw [show v n = fun i ↦ Real.exp (-r i * u n) * (1 - Real.exp (-r i * u n)) from
      funext (hv_eq n)]
    simpa only [neg_mul] using summable_exp_neg_mul_one_sub_exp_neg_mul hr₀ hr (hu n)
  have hv_tsum : ∀ n, ∑' i, v n i = poissonUrnVariance r (u n) := fun n ↦ by
    rw [poissonUrnVariance_def]; exact tsum_congr (hv_eq n)
  have hM_exists : ∀ n : ℕ, ∃ M : ℕ, poissonUrnVariance r (u n) - ∑ i ∈ sEx M, v n i ≤ 1 :=
    fun n ↦ by
      have ht : Tendsto (fun m ↦ ∑ i ∈ sEx m, v n i) atTop (𝓝 (poissonUrnVariance r (u n))) := by
        rw [← hv_tsum n]; exact (hv_sum n).hasSum.comp tendsto_countableFinsetExhaustion
      exact (ht.eventually (lt_mem_nhds (by linarith :
        poissonUrnVariance r (u n) - 1 < poissonUrnVariance r (u n)))).exists.imp
        fun _ hm ↦ by linarith
  let F : ℕ → Finset ι := fun n ↦ sEx (hM_exists n).choose
  let B : (n : ℕ) → ι → Set (Ω n) := fun n i ↦ if i ∈ F n then ∅ else A n i
  have hB_meas : ∀ n i, MeasurableSet (B n i) := fun n i ↦ by
    by_cases hi : i ∈ F n <;> simp [B, hi, hA_meas n i]
  have hB_prob : ∀ n i, (P n).real (B n i) = if i ∈ F n then 0 else (P n).real (A n i) :=
    fun n i ↦ by by_cases hi : i ∈ F n <;> simp [B, hi]
  have hB_sum : ∀ n, Summable fun i ↦ (P n).real (B n i) := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun i ↦ by rw [hB_prob n i]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl])
      (hsum_p n)
  let r_tail : ℕ → ℝ := fun n ↦ ∑' i, (P n).real (B n i) * (1 - (P n).real (B n i))
  have hr_tail_eq : ∀ n, r_tail n = poissonUrnVariance r (u n) - ∑ i ∈ F n, v n i := fun n ↦ by
    have hterm : ∀ i, (P n).real (B n i) * (1 - (P n).real (B n i)) =
        if i ∈ F n then 0 else v n i := fun i ↦ by rw [hB_prob n i]; split_ifs <;> [ring; rfl]
    have hsplit : (∑' i, v n i) - (∑' i, if i ∈ F n then 0 else v n i) =
        ∑' i, (if i ∈ F n then v n i else 0) := by
      rw [← (hv_sum n).tsum_sub (Summable.of_nonneg_of_le
        (fun i ↦ by split_ifs <;> [exact le_rfl; exact hv_nn n i])
        (fun i ↦ by split_ifs <;> [exact hv_nn n i; exact le_rfl]) (hv_sum n))]
      exact tsum_congr fun i ↦ by by_cases hi : i ∈ F n <;> simp [hi]
    have hfin : (∑' i, if i ∈ F n then v n i else 0) = ∑ i ∈ F n, v n i := by
      rw [tsum_eq_sum (s := F n) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    dsimp [r_tail]; simp_rw [hterm]; linarith [hv_tsum n, hsplit, hfin]
  have hr_tail_nn : ∀ n, 0 ≤ r_tail n := fun n ↦
    tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (sub_nonneg.mpr measureReal_le_one)
  have hr_tail_le : ∀ n, r_tail n ≤ 1 := fun n ↦ by
    rw [hr_tail_eq n]; exact (hM_exists n).choose_spec
  let s_sq : ℕ → ℝ := fun n ↦ ∑ i ∈ F n, v n i
  let s : ℕ → ℝ := fun n ↦ √(s_sq n)
  have hs_sq_eq : ∀ n, s_sq n = poissonUrnVariance r (u n) - r_tail n := fun n ↦ by
    dsimp [s_sq]; linarith [hr_tail_eq n]
  have hs_sq_ge : ∀ n, 1 ≤ s_sq n := fun n ↦ by linarith [hs_sq_eq n, hvar_ge n, hr_tail_le n]
  have hs_ge : ∀ n, 1 ≤ s n := fun n ↦ Real.le_sqrt_of_sq_le (by linarith [hs_sq_ge n])
  have hs_pos : ∀ n, 0 < s n := fun n ↦ lt_of_lt_of_le zero_lt_one (hs_ge n)
  have hs_tendsto : Tendsto s atTop atTop :=
    tendsto_sqrt_atTop.comp <| tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hvar (M + 1)
      exact ⟨N, fun n hn ↦ by linarith [hN n hn, hs_sq_eq n, hr_tail_le n]⟩
  let k : ℕ → ℕ := fun n ↦ (F n).card
  let e : ∀ n, F n ≃ Fin (k n) := fun n ↦ (F n).equivFin
  let X : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    if hj : j < k n then
      ((A n ((e n).symm ⟨j, hj⟩).1).indicator (1 : Ω n → ℝ) ω -
        (P n).real (A n ((e n).symm ⟨j, hj⟩).1)) / s n
    else 0
  have hX_meas : ∀ n, ∀ j < k n, AEStronglyMeasurable (X n j) (P n) := fun n j hj ↦ by
    rw [show X n j = fun ω ↦ ((A n ((e n).symm ⟨j, hj⟩).1).indicator (1 : Ω n → ℝ) ω -
        (P n).real (A n ((e n).symm ⟨j, hj⟩).1)) / s n from funext fun _ ↦ by simp [X, hj]]
    exact (((measurable_const.indicator (hA_meas n _)).sub_const _).div_const
      _).aestronglyMeasurable
  have hX_abs_inv : ∀ n j, j < k n → ∀ ω, |X n j ω| ≤ 1 / s n := fun n j hj ω ↦ by
    let i := ((e n).symm ⟨j, hj⟩).1
    rw [show X n j ω = ((A n i).indicator (1 : Ω n → ℝ) ω - (P n).real (A n i)) / s n by
        simp [X, hj, i],
      abs_div, abs_of_pos (hs_pos n), div_eq_mul_inv, one_div]
    refine mul_le_of_le_one_left (inv_nonneg.mpr (hs_pos n).le) ?_
    by_cases hmem : ω ∈ A n i
    · rw [Set.indicator_of_mem hmem, Pi.one_apply, abs_le]
      exact ⟨by linarith [measureReal_le_one (μ := P n) (s := A n i)],
        by linarith [measureReal_nonneg (μ := P n) (s := A n i)]⟩
    · rw [Set.indicator_of_notMem hmem, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hX_abs_one : ∀ n j, j < k n → ∀ ω, |X n j ω| ≤ 1 := fun n j hj ω ↦
    (hX_abs_inv n j hj ω).trans ((div_le_one (hs_pos n)).mpr (hs_ge n))
  have hX_int : ∀ n, ∀ j < k n, Integrable (fun ω ↦ |X n j ω| ^ (2 + (1 : ℝ))) (P n) :=
    fun n j hj ↦ Integrable.of_bound
      ((hX_meas n j hj).aemeasurable.norm.pow_const _).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_one₀ (abs_nonneg _) (hX_abs_one n j hj ω))
  have hX_mean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂(P n) = 0 := fun n j hj ↦ by
    let i := ((e n).symm ⟨j, hj⟩).1
    rw [show X n j = fun ω ↦ ((A n i).indicator (1 : Ω n → ℝ) ω - (P n).real (A n i)) / s n from
        funext fun _ ↦ by simp [X, hj, i],
      integral_div, integral_sub ((integrable_const (1 : ℝ)).indicator (hA_meas n i))
        (integrable_const _) (f := (A n i).indicator (1 : Ω n → ℝ))
        (g := fun _ ↦ (P n).real (A n i)),
      integral_indicator_one (hA_meas n i), integral_const, probReal_univ, smul_eq_mul, one_mul,
      sub_self, zero_div]
  have hX_sq : ∀ n j (hj : j < k n),
      ∫ ω, X n j ω ^ 2 ∂(P n) = v n ((e n).symm ⟨j, hj⟩).1 / s_sq n := fun n j hj ↦ by
    let i := ((e n).symm ⟨j, hj⟩).1
    rw [show (fun ω ↦ X n j ω ^ 2) = fun ω ↦
        ((A n i).indicator (1 : Ω n → ℝ) ω - (P n).real (A n i)) ^ 2 / s_sq n from
        funext fun ω ↦ by
          rw [show X n j ω = ((A n i).indicator (1 : Ω n → ℝ) ω - (P n).real (A n i)) / s n by
              simp [X, hj, i],
            div_pow, Real.sq_sqrt (by linarith [hs_sq_ge n])],
      integral_div]
    have hv1 : Var[(A n i).indicator (1 : Ω n → ℝ); P n] =
        ∫ ω, ((A n i).indicator (1 : Ω n → ℝ) ω -
          ∫ ω', (A n i).indicator (1 : Ω n → ℝ) ω' ∂(P n)) ^ 2 ∂(P n) :=
      variance_eq_integral (measurable_const.indicator (hA_meas n i)).aemeasurable
    have hv2 := variance_eq_sub
      ((memLp_const (1 : ℝ) (μ := P n)).indicator (hA_meas n i).nullMeasurableSet)
    have hind_int : ∫ ω, (A n i).indicator (1 : Ω n → ℝ) ω ∂(P n) = (P n).real (A n i) :=
      integral_indicator_one (hA_meas n i)
    have hsq : (fun ω ↦ ((A n i).indicator (1 : Ω n → ℝ) ω) ^ 2) =
        (A n i).indicator (1 : Ω n → ℝ) := funext fun ω ↦ by by_cases hω : ω ∈ A n i <;> simp [hω]
    change Var[(A n i).indicator (1 : Ω n → ℝ); P n] =
      ∫ ω, ((A n i).indicator (1 : Ω n → ℝ) ω) ^ 2 ∂(P n) -
        (∫ ω, (A n i).indicator (1 : Ω n → ℝ) ω ∂(P n)) ^ 2 at hv2
    rw [hsq, hind_int] at hv2; rw [hind_int] at hv1
    have hvar_eq_vi :
        ∫ a : Ω n, ((A n i).indicator (1 : Ω n → ℝ) a - (P n).real (A n i)) ^ 2 ∂(P n) =
        v n i := by
      rw [← hv1, hv2]; dsimp [v]; ring
    exact congrArg (· / s_sq n) hvar_eq_vi
  have hsum_range_eq : ∀ (n : ℕ) (g : ι → ℝ),
      ∑ j ∈ Finset.range (k n), (if hj : j < k n then g ((e n).symm ⟨j, hj⟩).1 else 0) =
        ∑ i ∈ F n, g i := fun n g ↦ by
    rw [show ∑ j ∈ Finset.range (k n), (if hj : j < k n then g ((e n).symm ⟨j, hj⟩).1 else 0) =
        ∑ j : Fin (k n), g ((e n).symm j).1 by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]]
    rw [Fintype.sum_equiv (e n).symm _ (fun i : F n ↦ g i.1) (fun _ ↦ rfl),
      Finset.univ_eq_attach, Finset.sum_attach (F n) g]
  have hX_var_eq : ∀ n, ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂(P n) = 1 := fun n ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj
        change _ = (if hj : j < k n then v n ((e n).symm ⟨j, hj⟩).1 / s_sq n else 0)
        simp only [hj', ↓reduceDIte, hX_sq n j hj'],
      hsum_range_eq n (fun i ↦ v n i / s_sq n), ← Finset.sum_div,
      div_self (by linarith [hs_sq_ge n])]
  have hX_lyap : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n),
      ∫ ω, |X n j ω| ^ (2 + (1 : ℝ)) ∂(P n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hs_tendsto)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      fun n ↦ ?_
    calc ∑ j ∈ Finset.range (k n), ∫ ω, |X n j ω| ^ (2 + (1 : ℝ)) ∂(P n)
        ≤ ∑ j ∈ Finset.range (k n), (1 / s n) * ∫ ω, X n j ω ^ 2 ∂(P n) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hjk := Finset.mem_range.mp hj
            rw [← integral_const_mul]
            refine integral_mono (hX_int n j hjk) ((Integrable.of_bound ((hX_meas n j hjk).pow 2)
              1 (.of_forall fun ω ↦ by
                rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_one₀ (abs_nonneg _) (hX_abs_one n j hjk ω))).const_mul _) fun ω ↦ ?_
            rw [show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              show |X n j ω| ^ 3 = |X n j ω| * X n j ω ^ 2 by rw [← sq_abs]; ring]
            exact mul_le_mul_of_nonneg_right (hX_abs_inv n j hjk ω) (sq_nonneg _)
      _ = 1 / s n := by rw [← Finset.mul_sum, hX_var_eq n, mul_one]
  have hX_indep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n) := fun n ↦ by
    let idx : (Finset.range (k n)) → ι := fun j ↦ ((e n).symm ⟨j.1, Finset.mem_range.mp j.2⟩).1
    have hidx_inj : Function.Injective idx := fun a b hab ↦
      Subtype.ext (congrArg Fin.val ((e n).symm.injective (Subtype.ext hab)))
    have hcomp := (((hA_indep n).iIndepFun_indicator).precomp hidx_inj).comp
      (fun (j : Finset.range (k n)) (y : ℝ) ↦ (y - (P n).real (A n (idx j))) / s n)
      (fun _ ↦ by fun_prop)
    simp only [Function.comp_def] at hcomp
    refine hcomp.congr fun j ↦ .of_forall fun ω ↦ ?_
    change _ = X n j.1 ω
    dsimp only [X]
    split_ifs
    · rfl
    · exact absurd (Finset.mem_range.mp j.2) ‹_›
  have hS_dist :=
    (isLindebergArray_of_lyapunov zero_lt_one hX_meas hX_int hX_lyap).tendstoInDistribution_sum
      hX_indep hX_mean
      (by simpa only [NNReal.coe_one] using funext hX_var_eq ▸ tendsto_const_nhds) hZ
  let c : ℕ → ℝ := fun n ↦ √(poissonUrnVariance r (u n)) / s n
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hratio : Tendsto (fun n ↦ r_tail n / poissonUrnVariance r (u n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_nhds.div_atTop hvar)
        (fun n ↦ div_nonneg (hr_tail_nn n) (by linarith [hvar_ge n]))
        (fun n ↦ div_le_div_of_nonneg_right (hr_tail_le n) (by linarith [hvar_ge n]))
    have hsq := (tendsto_const_nhds.sub hratio).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, inv_one] at hsq
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq
    rw [Function.comp_def, Real.sqrt_one] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    have hvp : 0 < poissonUrnVariance r (u n) := by linarith [hvar_ge n]
    rw [← show poissonUrnVariance r (u n) / s_sq n =
        (1 - r_tail n / poissonUrnVariance r (u n))⁻¹ by rw [hs_sq_eq n]; field_simp [hvp.ne'],
      Real.sqrt_div hvp.le]
  let S_norm : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    (∑ i ∈ F n, ((A n i).indicator (1 : Ω n → ℝ) ω - (P n).real (A n i))) /
      √(poissonUrnVariance r (u n))
  have hS_norm_dist : TendstoInDistribution S_norm atTop Z P P' := by
    have hdiv := hS_dist.div_of_tendsto_measure_abs_sub_ge (c := 1) (s := fun n _ ↦ c n) one_ne_zero
      (fun _ ↦ aemeasurable_const) fun ε hε ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [(Metric.tendsto_nhds.mp hc_lim) ε hε] with n hn
        rw [Real.dist_eq] at hn
        have h_empty : {_ω : Ω n | ε ≤ |c n - 1|} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun _ hmem ↦ ?_
          simp only [Set.mem_ofPred_eq] at hmem
          exact not_le_of_gt hn hmem
        rw [eq_comm, h_empty, measureReal_empty]
    have hrew : (fun n ω ↦ (∑ j ∈ Finset.range (k n), X n j ω) / c n) = S_norm := by
      ext n ω
      have hsum_X : ∑ j ∈ Finset.range (k n), X n j ω =
          (∑ i ∈ F n, ((A n i).indicator (1 : Ω n → ℝ) ω - (P n).real (A n i))) / s n := by
        calc ∑ j ∈ Finset.range (k n), X n j ω
            = ∑ j ∈ Finset.range (k n), if hj : j < k n then
                ((A n ((e n).symm ⟨j, hj⟩).1).indicator (1 : Ω n → ℝ) ω -
                  (P n).real (A n ((e n).symm ⟨j, hj⟩).1)) / s n else 0 :=
              Finset.sum_congr rfl fun j hj ↦ by simp [X, Finset.mem_range.mp hj]
          _ = ∑ i ∈ F n, ((A n i).indicator (1 : Ω n → ℝ) ω - (P n).real (A n i)) / s n :=
              hsum_range_eq n (fun i ↦
                ((A n i).indicator (1 : Ω n → ℝ) ω - (P n).real (A n i)) / s n)
          _ = (∑ i ∈ F n, ((A n i).indicator (1 : Ω n → ℝ) ω - (P n).real (A n i))) / s n :=
              (Finset.sum_div _ _ _).symm
      rw [hsum_X]; dsimp [c, S_norm]
      have hvp_ne : √(poissonUrnVariance r (u n)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith [hvar_ge n])).ne'
      field_simp [(hs_pos n).ne', hvp_ne]
    simpa only [hrew, div_one] using hdiv
  let K_norm : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    (({i : ι | ω ∈ A n i}.ncard : ℝ) - poissonUrnMean r (u n)) / √(poissonUrnVariance r (u n))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hS_norm_dist
    (fun n ↦ (((measurable_ncard_setOf_mem (hA_meas n)).sub_const _).div_const _).aemeasurable)
    fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hvar.const_mul_atTop (sq_pos_of_pos hε)))
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  let K_B : Ω n → ℝ := fun ω ↦ ({i : ι | ω ∈ B n i}.ncard : ℝ)
  have hB_indep := iIndepSet_filter_compl (hA_meas n) (hA_indep n) (F n)
  have hK_B_mem := memLp_ncard_setOf_mem (hB_meas n) hB_indep (hB_sum n)
  have hK_B_int := integral_ncard_setOf_mem (hB_meas n) (hB_sum n)
  have hK_B_var := variance_ncard_setOf_mem (hB_meas n) hB_indep (hB_sum n)
  have hae_diff : ∀ᵐ ω ∂(P n), K_norm n ω - S_norm n ω =
      (K_B ω - ∫ ω', K_B ω' ∂(P n)) / √(poissonUrnVariance r (u n)) := by
    filter_upwards [ae_finite_setOf_mem_of_summable (hA_meas n) (hsum_p n)] with ω hfin
    have hsplit_ncard : ({i : ι | ω ∈ A n i}.ncard : ℝ) =
        (∑ i ∈ F n, (A n i).indicator (1 : Ω n → ℝ) ω) + K_B ω := by
      have hdisj : Disjoint {i : ι | ω ∈ A n i ∧ i ∈ F n} {i : ι | ω ∈ B n i} :=
        Set.disjoint_left.mpr fun i hiA hiB ↦ by
          simp only [Set.mem_ofPred_eq, B] at hiB
          split_ifs at hiB with hmem <;> [exact hiB; exact hmem hiA.2]
      have hunion : {i : ι | ω ∈ A n i} = {i : ι | ω ∈ A n i ∧ i ∈ F n} ∪ {i : ι | ω ∈ B n i} := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_union, B]
        by_cases hmem : i ∈ F n <;> simp [hmem]
      have hnc := Set.ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1)
        (hfin.subset fun i hi ↦ by
          simp only [Set.mem_ofPred_eq, B] at hi
          split_ifs at hi <;> [exact False.elim hi; exact hi])
      rw [← hunion] at hnc
      have hsum_F : (∑ i ∈ F n, (A n i).indicator (1 : Ω n → ℝ) ω) =
          ({i : ι | ω ∈ A n i ∧ i ∈ F n}.ncard : ℝ) := by
        have hfilt : ∑ i ∈ F n, (A n i).indicator (1 : Ω n → ℝ) ω =
            ∑ _i ∈ (F n).filter (fun i ↦ ω ∈ A n i), (1 : ℝ) := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : ω ∈ A n i <;> simp [hi]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]; norm_cast
        rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [and_comm]
      dsimp [K_B]; rw [hnc, Nat.cast_add, hsum_F]
    have hsplit_mean : poissonUrnMean r (u n) =
        (∑ i ∈ F n, (P n).real (A n i)) + ∑' i, (P n).real (B n i) := by
      have hmean_eq : poissonUrnMean r (u n) = ∑' i, (P n).real (A n i) := by
        rw [poissonUrnMean_def]; exact tsum_congr fun i ↦ (hA_prob n i).symm
      have hsub : (∑' i, (P n).real (A n i)) - (∑' i, (P n).real (B n i)) =
          ∑' i, if i ∈ F n then (P n).real (A n i) else 0 := by
        rw [← (hsum_p n).tsum_sub (hB_sum n)]
        exact tsum_congr fun i ↦ by rw [hB_prob n i]; split_ifs <;> ring
      have hfin_mean : (∑' i, if i ∈ F n then (P n).real (A n i) else 0) =
          ∑ i ∈ F n, (P n).real (A n i) := by
        rw [tsum_eq_sum (s := F n) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
      rw [hfin_mean] at hsub; linarith
    dsimp [K_norm, S_norm]
    rw [hsplit_ncard, hsplit_mean, hK_B_int, Finset.sum_sub_distrib]; ring
  have hsqrt_pos : 0 < √(poissonUrnVariance r (u n)) := Real.sqrt_pos.mpr (by linarith [hvar_ge n])
  have hmeas_eq : (P n).real {ω | ε ≤ dist (K_norm n ω) (S_norm n ω)} =
      (P n).real {ω | ε * √(poissonUrnVariance r (u n)) ≤ |K_B ω - ∫ ω', K_B ω' ∂(P n)|} := by
    refine measureReal_congr ?_
    filter_upwards [hae_diff] with ω hω
    simp only [Real.dist_eq, hω, abs_div, abs_of_pos hsqrt_pos]
    exact le_div_iff₀ hsqrt_pos
  rw [hmeas_eq]
  have hcheb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hK_B_mem (mul_pos hε hsqrt_pos))
  rw [← measureReal_def, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
    at hcheb
  refine hcheb.trans ?_
  change Var[K_B; P n] / (ε * √(poissonUrnVariance r (u n))) ^ 2 ≤ _
  rw [hK_B_var, mul_pow, Real.sq_sqrt (by linarith [hvar_ge n])]
  exact div_le_div_of_nonneg_right (hr_tail_le n)
    (mul_nonneg (sq_nonneg ε) (by linarith [hvar_ge n]))

/-- **Continuous-time / Poissonized Infinite Urn Central Limit Theorem (general filter form)**:
along any countably generated filter `l`, if `(A a i)_{i ∈ ι}` are eventually independent events
with probabilities `1 - exp (-r i * u a)`, `u a ≥ 0` eventually, and
`poissonUrnVariance r (u a) → ∞`, then the standardized occupancy counts converge in distribution
to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_ncard_setOf_mem {α ι Ω' : Type*} {Ω : α → Type*}
    [Countable ι] [∀ a, MeasurableSpace (Ω a)] {P : (a : α) → Measure (Ω a)}
    [∀ a, IsProbabilityMeasure (P a)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter α} [l.IsCountablyGenerated]
    {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r) {u : α → ℝ}
    (hu : ∀ᶠ a in l, 0 ≤ u a) {A : (a : α) → ι → Set (Ω a)}
    (hA_meas : ∀ a i, MeasurableSet (A a i))
    (hA_indep : ∀ᶠ a in l, iIndepSet (A a) (P a))
    (hA_prob : ∀ᶠ a in l, ∀ i, (P a).real (A a i) = 1 - Real.exp (-r i * u a))
    (hvar : Tendsto (fun a ↦ poissonUrnVariance r (u a)) l atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun a ω ↦ (({i : ι | ω ∈ A a i}.ncard : ℝ) - poissonUrnMean r (u a)) /
        √(poissonUrnVariance r (u a)))
      l Z P P' := by
  refine ⟨fun a ↦ (((measurable_ncard_setOf_mem (hA_meas a)).sub_const _).div_const _).aemeasurable,
    hZ.aemeasurable, Filter.tendsto_iff_seq_tendsto.mpr fun a ha ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((ha.eventually hu).and <| (ha.eventually hA_indep).and <|
    (ha.eventually hA_prob).and ((hvar.comp ha).eventually (eventually_ge_atTop 2)))
  rw [← tendsto_add_atTop_iff_nat N₀]
  exact (tendstoInDistribution_ncard_setOf_mem_nat hr₀ hr
    (fun n ↦ (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1)
    (fun n i ↦ hA_meas (a (n + N₀)) i)
    (fun n ↦ (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.1)
    (fun n i ↦ (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.2.1 i)
    (fun n ↦ (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.2.2)
    ((hvar.comp ha).comp (tendsto_add_atTop_nat N₀)) hZ).tendsto

/-- Specialization of `PaperLib.ProbabilityTheory.tendstoInDistribution_ncard_setOf_mem` to
`Z = id` and `P' = gaussianReal 0 1`. -/
theorem tendstoInDistribution_ncard_setOf_mem_gaussianReal {α ι : Type*} {Ω : α → Type*}
    [Countable ι] [∀ a, MeasurableSpace (Ω a)] {P : (a : α) → Measure (Ω a)}
    [∀ a, IsProbabilityMeasure (P a)] {l : Filter α} [l.IsCountablyGenerated]
    {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r) {u : α → ℝ}
    (hu : ∀ᶠ a in l, 0 ≤ u a) {A : (a : α) → ι → Set (Ω a)}
    (hA_meas : ∀ a i, MeasurableSet (A a i))
    (hA_indep : ∀ᶠ a in l, iIndepSet (A a) (P a))
    (hA_prob : ∀ᶠ a in l, ∀ i, (P a).real (A a i) = 1 - Real.exp (-r i * u a))
    (hvar : Tendsto (fun a ↦ poissonUrnVariance r (u a)) l atTop) :
    TendstoInDistribution
      (fun a ω ↦ (({i : ι | ω ∈ A a i}.ncard : ℝ) - poissonUrnMean r (u a)) /
        √(poissonUrnVariance r (u a)))
      l (id : ℝ → ℝ) P (gaussianReal 0 1) :=
  tendstoInDistribution_ncard_setOf_mem hr₀ hr hu hA_meas hA_indep hA_prob hvar HasLaw.id

/-- **Continuous-time arrival-time infinite urn central limit theorem**: for mutually independent
arrival times `τ : ι → Ω → ℝ` satisfying `P.real {ω | τ i ω ≤ t} = 1 - Real.exp (-r i * t)` for
`0 ≤ t`, if `poissonUrnVariance r t → ∞` as `t → ∞`, then the standardized occupied urn count
converges in distribution to `Z ~ gaussianReal 0 1`. -/
theorem tendstoInDistribution_ncard_expMeasure_le {ι Ω Ω' : Type*}
    [Countable ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {τ : ι → Ω → ℝ} (hτ_meas : ∀ i, Measurable (τ i)) (hindep : iIndepFun τ P)
    (hτ_prob : ∀ i {t : ℝ}, 0 ≤ t → P.real {ω | τ i ω ≤ t} = 1 - Real.exp (-r i * t))
    (hvar : Tendsto (poissonUrnVariance r) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (t : ℝ) ω ↦ (({i : ι | τ i ω ≤ t}.ncard : ℝ) - poissonUrnMean r t) /
        √(poissonUrnVariance r t))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_ncard_setOf_mem hr₀ hr (eventually_ge_atTop (0 : ℝ))
    (fun _ i ↦ (hτ_meas i) measurableSet_Iic)
    (.of_forall fun _ ↦ (iIndepSet_iff_meas_biInter (fun i ↦ (hτ_meas i) measurableSet_Iic)).mpr
      fun s ↦ hindep.measure_inter_preimage_eq_mul s (fun _ _ ↦ measurableSet_Iic))
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht i ↦ hτ_prob i ht) hvar hZ

/-- Intrinsic mean/variance normalized version of
`PaperLib.ProbabilityTheory.tendstoInDistribution_ncard_expMeasure_le`. -/
theorem tendstoInDistribution_ncard_expMeasure_le_sub_integral {ι Ω Ω' : Type*}
    [Countable ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {τ : ι → Ω → ℝ} (hτ_meas : ∀ i, Measurable (τ i)) (hindep : iIndepFun τ P)
    (hτ_prob : ∀ i {t : ℝ}, 0 ≤ t → P.real {ω | τ i ω ≤ t} = 1 - Real.exp (-r i * t))
    (hvar : Tendsto (poissonUrnVariance r) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (t : ℝ) ω ↦ (({i : ι | τ i ω ≤ t}.ncard : ℝ) -
          ∫ ω', ({i : ι | τ i ω' ≤ t}.ncard : ℝ) ∂P) /
        √(Var[fun ω' ↦ ({i : ι | τ i ω' ≤ t}.ncard : ℝ); P]))
      atTop Z (fun _ ↦ P) P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_ncard_expMeasure_le hr₀ hr hτ_meas hindep hτ_prob hvar hZ)
    (fun t ↦ (((measurable_ncard_setOf_mem fun i ↦
      (hτ_meas i) measurableSet_Iic).sub_const _).div_const _).aemeasurable)
    fun ε hε ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hint_eq := integral_ncard_setOf_expMeasure_le hr₀ hr hτ_meas hτ_prob ht
  have hvar_eq := variance_ncard_setOf_expMeasure_le hr₀ hr hτ_meas hindep hτ_prob ht
  have hset : {ω | ε ≤ dist ((({i : ι | τ i ω ≤ t}.ncard : ℝ) -
        ∫ ω', ({i : ι | τ i ω' ≤ t}.ncard : ℝ) ∂P) /
      √(Var[fun ω' ↦ ({i : ι | τ i ω' ≤ t}.ncard : ℝ); P]))
      ((({i : ι | τ i ω ≤ t}.ncard : ℝ) - poissonUrnMean r t) / √(poissonUrnVariance r t))} =
      ∅ := by ext ω; simp [hint_eq, hvar_eq, hε.not_ge]
  rw [hset, measureReal_empty]

/-- Continuous-time arrival-time CLT for strictly positive intensities `r i > 0` with
`HasLaw (τ i) (expMeasure (r i)) P`. -/
theorem tendstoInDistribution_ncard_hasLaw_expMeasure_le {ι Ω Ω' : Type*}
    [Countable ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr : Summable r)
    {τ : ι → Ω → ℝ} (hτ_meas : ∀ i, Measurable (τ i)) (hindep : iIndepFun τ P)
    (hτ_law : ∀ i, HasLaw (τ i) (expMeasure (r i)) P)
    (hvar : Tendsto (poissonUrnVariance r) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (t : ℝ) ω ↦ (({i : ι | τ i ω ≤ t}.ncard : ℝ) - poissonUrnMean r t) /
        √(poissonUrnVariance r t))
      atTop Z (fun _ ↦ P) P' := by
  refine tendstoInDistribution_ncard_expMeasure_le (fun i ↦ (hr_pos i).le) hr hτ_meas hindep
    (fun i t ht ↦ ?_) hvar hZ
  have : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr_pos i)
  have hmap : P.real {ω | τ i ω ≤ t} = (expMeasure (r i)).real (Set.Iic t) := by
    rw [← (hτ_law i).map_eq, map_measureReal_apply (hτ_meas i) measurableSet_Iic]; rfl
  rw [hmap, ← cdf_eq_real, cdf_expMeasure_eq (hr_pos i) t]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, neg_mul]

/-- Extended-nonnegative (`ℝ≥0∞`) arrival-time infinite urn CLT allowing zero-rate urns (`r i = 0`
with `τ i = ∞` almost surely). -/
theorem tendstoInDistribution_ncard_ennreal_le {ι Ω Ω' : Type*}
    [Countable ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {τ : ι → Ω → ℝ≥0∞} (hτ_meas : ∀ i, Measurable (τ i)) (hindep : iIndepFun τ P)
    (hτ_prob : ∀ i {t : ℝ}, 0 ≤ t →
      P.real {ω | τ i ω ≤ ENNReal.ofReal t} = 1 - Real.exp (-r i * t))
    (hvar : Tendsto (poissonUrnVariance r) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (t : ℝ) ω ↦ (({i : ι | τ i ω ≤ ENNReal.ofReal t}.ncard : ℝ) - poissonUrnMean r t) /
        √(poissonUrnVariance r t))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_ncard_setOf_mem hr₀ hr (eventually_ge_atTop (0 : ℝ))
    (fun _ i ↦ (hτ_meas i) measurableSet_Iic)
    (.of_forall fun _ ↦ (iIndepSet_iff_meas_biInter (fun i ↦ (hτ_meas i) measurableSet_Iic)).mpr
      fun s ↦ hindep.measure_inter_preimage_eq_mul s (fun _ _ ↦ measurableSet_Iic))
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht i ↦ hτ_prob i ht) hvar hZ

end PoissonizedCLT

end PaperLib.ProbabilityTheory
