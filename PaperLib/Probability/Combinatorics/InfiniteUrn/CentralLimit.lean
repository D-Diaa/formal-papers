module

public import PaperLib.Probability.Combinatorics.InfiniteUrn.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Combinatorics.InfiniteUrn.DePoissonization
import PaperLib.Probability.Combinatorics.InfiniteUrn.DiscretePoissonization
import PaperLib.Probability.Combinatorics.InfiniteUrn.PoissonizedCLT
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.Probability.HasLawExists
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Dutko's Discrete-Time Infinite Urn Central Limit Theorems

This module proves Dutko's discrete-time infinite urn central limit theorem together with the
exact `L²` variance-ratio asymptotic `Var[occupiedCount n] / poissonUrnVariance p n → 1` and
variance-divergence equivalence, building on `PoissonizedCLT` and `DePoissonization`, together with
an internal non-vacuity witness on `ℕ`.

## Main declarations

* `PaperLib.ProbabilityTheory.integral_occupiedCount_sub_sq_le`: second-moment increment bound for
  discrete i.i.d. occupancy counts via negative association of increment indicators.
* `PaperLib.ProbabilityTheory.poissonMeasure_abs_sub_ge_rpow_le`: Chernoff tail bound for
  `poissonMeasure n` at deviation `n^(2/3)`.
* `PaperLib.ProbabilityTheory.tendsto_integral_occupiedCount_poisson_sub_sq_div`: `L²` closeness of
  `occupiedCount N` and `occupiedCount n` relative to `poissonUrnVariance p n`.
* `PaperLib.ProbabilityTheory.tendsto_variance_occupiedCount_div_poissonUrnVariance`,
  `PaperLib.ProbabilityTheory.tendsto_variance_occupiedCount_iff`: asymptotic variance ratio `→ 1`
  and exact variance divergence equivalence.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_occupiedCount_sub_poissonUrnMean`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_occupiedCount_sub_integral_div_poissonUrnStd`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_occupiedCount_sub_integral`,
  `PaperLib.ProbabilityTheory.dutko_infinite_urn_clt`: Dutko's discrete-time infinite urn central
  limit theorems.

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Exhaustions, Coupling, and Hilbert-Space Variance Helpers -/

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


private lemma hasSum_prob_preimage_eq_one {ι Ω : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ι} (hY : Measurable Y) :
    HasSum (fun i : ι ↦ P.real (Y ⁻¹' {i})) 1 := by
  let ν := P.map Y
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have heq : (1 : ℝ≥0∞) = ∑' i : ι, ν {i} := by
    rw [← measure_iUnion (fun _ _ h ↦ disjoint_singleton.mpr h) (fun _ ↦ measurableSet_singleton _),
      iUnion_singleton_eq_range]; simp
  have hsumm : Summable fun i : ι ↦ ν.real {i} :=
    ENNReal.summable_toReal (by rw [← heq]; exact ENNReal.one_ne_top)
  have htsum : ∑' i : ι, ν.real {i} = 1 := by
    have h1 : ENNReal.ofReal (∑' i : ι, ν.real {i}) = 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm]
      convert heq.symm using 1
      exact tsum_congr fun i ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simpa [ENNReal.ofReal_eq_one] using h1
  have hlaw : HasSum (fun i : ι ↦ ν.real {i}) 1 := htsum ▸ hsumm.hasSum
  exact hlaw.congr_fun fun i ↦ by rw [map_measureReal_apply hY (measurableSet_singleton i)]


private lemma exp_sub_one_sub_le_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x - 1 - x ≤ x ^ 2 := by
  have hbd := Complex.exp_bound_sq 0 (x : ℂ)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hx)
  have hL : Complex.exp ((0 : ℂ) + (x : ℂ)) - Complex.exp (0 : ℂ) -
      (x : ℂ) • Complex.exp (0 : ℂ) = ((Real.exp x - 1 - x : ℝ) : ℂ) := by simp [Complex.ofReal_exp]
  rw [hL, Complex.norm_real, Real.norm_eq_abs, Complex.exp_zero, norm_one, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at hbd
  exact (le_abs_self _).trans hbd

private lemma rpow_half_sub_two_thirds_ge {n : ℕ} (hn : 8 ≤ n) :
    (n : ℝ) / 2 ≤ (n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h13 : 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hn : (2 : ℝ) ^ (3 : ℝ) ≤ n) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_mul (by positivity)] at hp; norm_num at hp; exact hp
  have hfac : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  nlinarith [Real.rpow_nonneg hn_pos.le (2 / 3 : ℝ)]

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨(max b 0) ^ 2, fun _ hx ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩

private lemma tendsto_rpow_one_div_atTop {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (k : ℝ))) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ((max M 0) ^ k)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h2 := Real.rpow_le_rpow (by positivity) (le_trans hN.le (Nat.cast_le.mpr hn))
      (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_natCast (max M 0) k, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one] at h2
    exact (le_max_left M 0).trans h2


private lemma iIndepFun_comp_fst_prod {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
    {mβ : MeasurableSpace β} {P : Measure Ω} {ν : Measure β}
    [IsProbabilityMeasure ν] {γ : ι → Type*} {mγ : ∀ i, MeasurableSpace (γ i)}
    {X : ∀ i, Ω → γ i} (hX_meas : ∀ i, Measurable (X i)) (hX : iIndepFun X P) :
    iIndepFun (fun i (p : Ω × β) ↦ X i p.1) (P.prod ν) := by
  rw [iIndepFun_iff]
  intro s f hf
  have hpre : ∀ i : ι, ∃ g : Set Ω,
      i ∈ s → MeasurableSet[(mγ i).comap (X i)] g ∧ f i = Prod.fst ⁻¹' g := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨U, hU, hUeq⟩ := hf i hi
      exact ⟨X i ⁻¹' U, fun _ ↦ ⟨⟨U, hU, rfl⟩, by rw [← hUeq]; rfl⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hi⟩
  choose g hg using hpre
  have hmeas_g : ∀ i ∈ s, MeasurableSet (g i) := fun i hi ↦ by
    obtain ⟨U, hU, hUeq⟩ := (hg i hi).1
    rw [← hUeq]; exact (hX_meas i) hU
  have heq : (⋂ i ∈ s, f i) = Prod.fst ⁻¹' (⋂ i ∈ s, g i) := by
    ext p; simp only [Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h i hi ↦ by have hp := h i hi; rwa [(hg i hi).2] at hp,
      fun h i hi ↦ by rw [(hg i hi).2]; exact h i hi⟩
  have hL : (P.prod ν) (⋂ i ∈ s, f i) = P (⋂ i ∈ s, g i) := by
    rw [heq]; exact measurePreserving_fst.measure_preimage
      (Finset.measurableSet_biInter s hmeas_g).nullMeasurableSet
  have hR : ∏ i ∈ s, (P.prod ν) (f i) = ∏ i ∈ s, P (g i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [(hg i hi).2]
      exact measurePreserving_fst.measure_preimage (hmeas_g i hi).nullMeasurableSet
  rw [hL, hR]
  exact (iIndepFun_iff _ _ P).mp hX s (fun i hi ↦ (hg i hi).1)

private lemma identDistrib_fst_prod {Ω β γ : Type*} {mΩ : MeasurableSpace Ω}
    {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ} {P : Measure Ω}
    {ν : Measure β} [IsProbabilityMeasure ν] {f : Ω → γ} (hf : Measurable f) :
    IdentDistrib (fun p : Ω × β ↦ f p.1) f (P.prod ν) P :=
  ⟨(hf.comp measurable_fst).aemeasurable, hf.aemeasurable, by
    rw [show (fun p : Ω × β ↦ f p.1) = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf measurable_fst, measurePreserving_fst.map_eq]⟩

private lemma measurable_occupiedCount_prod {ι Ω : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) :
    Measurable fun q : Ω × ℕ ↦ (occupiedCount (fun k ↦ X k q.1) q.2 : ℝ) := fun S hS ↦ by
  have heq : (fun q : Ω × ℕ ↦ (occupiedCount (fun k ↦ X k q.1) q.2 : ℝ)) ⁻¹' S =
      ⋃ k : ℕ, ((fun ω ↦ (occupiedCount (fun m ↦ X m ω) k : ℝ)) ⁻¹' S) ×ˢ {k} := by
    ext q; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨q.2, h, rfl⟩, fun ⟨_, hk, hqk⟩ ↦ hqk ▸ hk⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    ((Measurable.comp measurable_from_top (measurable_occupiedCount hX_meas k)) hS).prod
      (measurableSet_singleton k)

private lemma abs_sqrt_variance_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U V : Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    |√(Var[U; μ]) - √(Var[V; μ])| ≤ √(∫ ω, (U ω - V ω) ^ 2 ∂μ) := by
  have hvar (f : Ω → ℝ) (hf : MemLp f 2 μ) :
      √(Var[f; μ]) = ‖hf.toLp f - Lp.const 2 μ (∫ ω, f ω ∂μ)‖ := by
    have hv : Var[f; μ] = ‖hf.toLp f - Lp.const 2 μ (∫ ω, f ω ∂μ)‖ ^ 2 := by
      rw [variance_eq_integral hf.aemeasurable, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hf.toLp f) (Lp.const 2 μ (∫ ω, f ω ∂μ)),
        hf.coeFn_toLp, Lp.coeFn_const 2 μ (∫ ω, f ω ∂μ)] with ω hsub hcoe hcon
      simp only [hsub, Pi.sub_apply, hcoe, hcon, Function.const_apply, Real.norm_eq_abs, sq_abs]
    rw [hv, Real.sqrt_sq (norm_nonneg _)]
  rw [hvar U hU, hvar V hV]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have hsub_lp : (hU.toLp U - Lp.const 2 μ (∫ ω, U ω ∂μ)) -
      (hV.toLp V - Lp.const 2 μ (∫ ω, V ω ∂μ)) =
      (hU.sub hV).toLp (U - V) - Lp.const 2 μ (∫ ω, (U - V) ω ∂μ) := by
    ext1
    have hint := integral_sub (hU.integrable one_le_two) (hV.integrable one_le_two)
    filter_upwards [Lp.coeFn_sub (hU.toLp U - Lp.const 2 μ (∫ ω, U ω ∂μ))
        (hV.toLp V - Lp.const 2 μ (∫ ω, V ω ∂μ)),
      Lp.coeFn_sub (hU.toLp U) (Lp.const 2 μ (∫ ω, U ω ∂μ)),
      Lp.coeFn_sub (hV.toLp V) (Lp.const 2 μ (∫ ω, V ω ∂μ)),
      Lp.coeFn_sub ((hU.sub hV).toLp (U - V)) (Lp.const 2 μ (∫ ω, (U - V) ω ∂μ)),
      hU.coeFn_toLp, hV.coeFn_toLp, (hU.sub hV).coeFn_toLp,
      Lp.coeFn_const 2 μ (∫ ω, U ω ∂μ), Lp.coeFn_const 2 μ (∫ ω, V ω ∂μ),
      Lp.coeFn_const 2 μ (∫ ω, (U - V) ω ∂μ)]
      with ω h1 h2 h3 h4 hcu hcv hcuv hmu hmv hmuv
    change _ = _ at h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, Pi.sub_apply, hcu, hcv, hmu, hmv,
      Function.const_apply, Function.const_apply, h4, Pi.sub_apply, hcuv, hmuv,
      Function.const_apply, Pi.sub_apply]
    change U ω - ∫ ω', U ω' ∂μ - (V ω - ∫ ω', V ω' ∂μ) =
      U ω - V ω - ∫ ω', U ω' - V ω' ∂μ
    rw [hint]; ring
  rw [hsub_lp, ← hvar (U - V) (hU.sub hV)]
  refine Real.sqrt_le_sqrt ?_
  rw [variance_eq_sub (hU.sub hV)]
  have hsq := sq_nonneg (∫ ω, (U - V) ω ∂μ)
  change ∫ ω, (U ω - V ω) ^ 2 ∂μ - (∫ ω, (U - V) ω ∂μ) ^ 2 ≤ ∫ ω, (U ω - V ω) ^ 2 ∂μ
  linarith

end Helpers

/-! ### Dutko's Discrete-Time Infinite Urn CLT & Variance Equivalence -/

section DiscreteUrnCLT

private lemma integral_occupiedCount_sub_sq_le_of_le {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ℕ → Ω → ι} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {n k : ℕ} (hnk : n ≤ k) :
    ∫ ω, ((occupiedCount (fun m ↦ X m ω) k : ℝ) -
        (occupiedCount (fun m ↦ X m ω) n : ℝ)) ^ 2 ∂P ≤
      (∫ ω, (occupiedCount (fun m ↦ X m ω) k : ℝ) ∂P -
        ∫ ω, (occupiedCount (fun m ↦ X m ω) n : ℝ) ∂P) +
      (∫ ω, (occupiedCount (fun m ↦ X m ω) k : ℝ) ∂P -
        ∫ ω, (occupiedCount (fun m ↦ X m ω) n : ℝ) ∂P) ^ 2 := by
  classical
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp₀ : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hp₁ : ∀ i, p i ≤ 1 := fun _ ↦ measureReal_le_one
  have hp_pair_le : ∀ {i j : ι}, i ≠ j → p i + p j ≤ 1 := fun {i j} hij ↦ by
    have hdisj : Disjoint (X 0 ⁻¹' {i}) (X 0 ⁻¹' {j}) :=
      Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)
    have hu := measureReal_union (μ := P) hdisj ((hX_meas 0) (measurableSet_singleton j))
    rw [show (X 0 ⁻¹' {i}) ∪ (X 0 ⁻¹' {j}) = X 0 ⁻¹' {i, j} by ext ω; simp] at hu
    change P.real (X 0 ⁻¹' {i, j}) = p i + p j at hu
    linarith [measureReal_le_one (μ := P) (s := X 0 ⁻¹' {i, j})]
  let A : ι → Set Ω := fun i ↦
    {ω | i ∈ occupiedSet (fun m ↦ X m ω) k ∧ i ∉ occupiedSet (fun m ↦ X m ω) n}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    (measurableSet_mem_occupiedSet hX_meas k i).inter
      (measurableSet_mem_occupiedSet hX_meas n i).compl
  have hcov_nonpos : ∀ {i j : ι}, i ≠ j → P.real (A i ∩ A j) ≤ P.real (A i) * P.real (A j) := by
    intro i j hij
    have hm_pair : MeasurableSet ({i, j}ᶜ : Set ι) :=
      ((measurableSet_singleton j).insert i).compl
    let E0 : Set Ω := ⋂ m ∈ Finset.range n, X m ⁻¹' ({i, j}ᶜ)
    let E1 : Set Ω := ⋂ m ∈ Finset.range k, X m ⁻¹' (if m < n then ({i, j}ᶜ) else ({i}ᶜ))
    let E2 : Set Ω := ⋂ m ∈ Finset.range k, X m ⁻¹' (if m < n then ({i, j}ᶜ) else ({j}ᶜ))
    let E12 : Set Ω := ⋂ m ∈ Finset.range k, X m ⁻¹' ({i, j}ᶜ)
    have hE1_m : MeasurableSet E1 := Finset.measurableSet_biInter _ fun m _ ↦
      (hX_meas m) (by split_ifs <;> [exact hm_pair; exact (measurableSet_singleton i).compl])
    have hE2_m : MeasurableSet E2 := Finset.measurableSet_biInter _ fun m _ ↦
      (hX_meas m) (by split_ifs <;> [exact hm_pair; exact (measurableSet_singleton j).compl])
    have hE1_sub : E1 ⊆ E0 := fun ω hω ↦ Set.mem_iInter₂.mpr fun m hm ↦ by
      have hm_lt : m < n := Finset.mem_range.mp hm
      simpa [hm_lt] using Set.mem_iInter₂.mp hω m (Finset.mem_range.mpr (hm_lt.trans_le hnk))
    have hE2_sub : E2 ⊆ E0 := fun ω hω ↦ Set.mem_iInter₂.mpr fun m hm ↦ by
      have hm_lt : m < n := Finset.mem_range.mp hm
      simpa [hm_lt] using Set.mem_iInter₂.mp hω m (Finset.mem_range.mpr (hm_lt.trans_le hnk))
    have hE12_eq : E1 ∩ E2 = E12 := by
      ext ω; simp only [E1, E2, E12, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
        Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ m hm ↦ ?_, fun h ↦ ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩⟩
      · have h1m := h1 m hm; have h2m := h2 m hm
        split_ifs at h1m h2m <;> [exact h1m; exact fun hmem ↦ hmem.elim h1m h2m]
      · split_ifs <;> [exact h m hm; exact fun hi ↦ h m hm (Or.inl hi)]
      · split_ifs <;> [exact h m hm; exact fun hj ↦ h m hm (Or.inr hj)]
    have hA_inter_eq : A i ∩ A j = E0 \ (E1 ∪ E2) := by
      ext ω
      simp only [A, E0, E1, E2, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_occupiedSet_iff,
        Set.mem_sdiff, Set.mem_union, Set.mem_iInter, Finset.mem_range, Set.mem_preimage,
        Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_exists, not_and]
      refine ⟨fun ⟨⟨⟨mi, hmi, hxi⟩, hni⟩, ⟨⟨mj, hmj, hxj⟩, hnj⟩⟩ ↦
          ⟨fun m hm ↦ not_or.mpr ⟨hni m hm, hnj m hm⟩, not_or.mpr ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩,
        fun ⟨h0, hnot⟩ ↦ ?_⟩
      · have h1m := h1 mi hmi; split_ifs at h1m <;> [exact h1m (Or.inl hxi); exact h1m hxi]
      · have h2m := h2 mj hmj; split_ifs at h2m <;> [exact h2m (Or.inr hxj); exact h2m hxj]
      · rw [not_or] at hnot
        have hni : ∀ m < n, X m ω ≠ i := fun m hm hxi ↦ h0 m hm (Or.inl hxi)
        have hnj : ∀ m < n, X m ω ≠ j := fun m hm hxj ↦ h0 m hm (Or.inr hxj)
        refine ⟨⟨?_, hni⟩, ⟨?_, hnj⟩⟩
        · by_contra! hki; apply hnot.1; intro m hm
          split_ifs with hlt <;> [exact not_or.mpr ⟨hni m hlt, hnj m hlt⟩; exact hki m hm]
        · by_contra! hkj; apply hnot.2; intro m hm
          split_ifs with hlt <;> [exact not_or.mpr ⟨hni m hlt, hnj m hlt⟩; exact hkj m hm]
    have hprob_pair : ∀ m, P.real (X m ⁻¹' ({i, j}ᶜ)) = 1 - p i - p j := fun m ↦ by
      have hm_eq : P (X m ⁻¹' ({i, j}ᶜ)) = P (X 0 ⁻¹' ({i, j}ᶜ)) :=
        (hident m).measure_mem_eq hm_pair
      have hcomp : P.real (X 0 ⁻¹' ({i, j}ᶜ)) = 1 - P.real (X 0 ⁻¹' {i, j}) := by
        rw [Set.preimage_compl, measureReal_compl ((hX_meas 0) hm_pair.of_compl), probReal_univ]
      have hunion : P.real (X 0 ⁻¹' {i, j}) = p i + p j := by
        rw [show X 0 ⁻¹' {i, j} = (X 0 ⁻¹' {i}) ∪ (X 0 ⁻¹' {j}) by ext ω; simp]
        exact measureReal_union (Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj))
          ((hX_meas 0) (measurableSet_singleton j))
      change (P (X m ⁻¹' ({i, j}ᶜ))).toReal = _
      rw [hm_eq, ← measureReal_def, hcomp, hunion]; ring
    have hprob_single : ∀ (u : ι) (m : ℕ), P.real (X m ⁻¹' ({u}ᶜ)) = 1 - p u := fun u m ↦ by
      have hm_eq : P (X m ⁻¹' ({u}ᶜ)) = P (X 0 ⁻¹' ({u}ᶜ)) :=
        (hident m).measure_mem_eq (measurableSet_singleton u).compl
      change (P (X m ⁻¹' ({u}ᶜ))).toReal = _
      rw [hm_eq, ← measureReal_def, Set.preimage_compl,
        measureReal_compl ((hX_meas 0) (measurableSet_singleton u)), probReal_univ]
    have hE0_val : P.real E0 = (1 - p i - p j) ^ n := by
      rw [measureReal_def, hindep.measure_inter_preimage_eq_mul (Finset.range n)
          (fun _ _ ↦ hm_pair), ENNReal.toReal_prod]
      simp_rw [← measureReal_def, hprob_pair, Finset.prod_const, Finset.card_range]
    have hE12_val : P.real E12 = (1 - p i - p j) ^ k := by
      rw [measureReal_def, hindep.measure_inter_preimage_eq_mul (Finset.range k)
          (fun _ _ ↦ hm_pair), ENNReal.toReal_prod]
      simp_rw [← measureReal_def, hprob_pair, Finset.prod_const, Finset.card_range]
    have hE_half : ∀ u : ι,
        P.real (⋂ m ∈ Finset.range k, X m ⁻¹' (if m < n then ({i, j}ᶜ) else ({u}ᶜ))) =
          (1 - p i - p j) ^ n * (1 - p u) ^ (k - n) := fun u ↦ by
      have hm_set : ∀ m ∈ Finset.range k,
          MeasurableSet (if m < n then ({i, j}ᶜ : Set ι) else ({u}ᶜ)) :=
        fun m _ ↦ by split_ifs <;> [exact hm_pair; exact (measurableSet_singleton u).compl]
      rw [measureReal_def, hindep.measure_inter_preimage_eq_mul (Finset.range k) hm_set,
        ENNReal.toReal_prod]
      have hsplit : ∏ m ∈ Finset.range k, P.real (X m ⁻¹' if m < n then ({i, j}ᶜ) else ({u}ᶜ)) =
          (∏ m ∈ Finset.range n, P.real (X m ⁻¹' ({i, j}ᶜ))) *
          (∏ m ∈ Finset.range (k - n), P.real (X (n + m) ⁻¹' ({u}ᶜ))) := by
        nth_rw 1 [show k = n + (k - n) by omega]
        rw [Finset.prod_range_add]
        congr 1
        · exact Finset.prod_congr rfl fun m hm ↦ by
            simp only [Finset.mem_range.mp hm, ↓reduceIte]
        · exact Finset.prod_congr rfl fun m _ ↦ by
            simp only [show ¬ n + m < n by omega, ↓reduceIte]
      simp_rw [← measureReal_def]; rw [hsplit]
      simp_rw [hprob_pair, hprob_single, Finset.prod_const, Finset.card_range]
    have hP_inter : P.real (A i ∩ A j) =
        (1 - p i - p j) ^ n * (1 - (1 - p i) ^ (k - n) - (1 - p j) ^ (k - n) +
          (1 - p i - p j) ^ (k - n)) := by
      have hU := measureReal_union_add_inter (μ := P) hE2_m (s := E1)
      rw [hE12_eq] at hU
      rw [hA_inter_eq, measureReal_sdiff (Set.union_subset hE1_sub hE2_sub) (hE1_m.union hE2_m),
        show P.real (E1 ∪ E2) = P.real E1 + P.real E2 - P.real E12 by linarith,
        hE0_val, hE_half i, hE_half j, hE12_val,
        show (1 - p i - p j) ^ k = (1 - p i - p j) ^ n * (1 - p i - p j) ^ (k - n) by
          rw [← pow_add, Nat.add_sub_cancel' hnk]]
      ring
    have hP_single : ∀ u : ι, P.real (A u) = (1 - p u) ^ n * (1 - (1 - p u) ^ (k - n)) := fun u ↦ by
      let Un : Set Ω := {ω | u ∉ occupiedSet (fun m ↦ X m ω) n}
      let Uk : Set Ω := {ω | u ∉ occupiedSet (fun m ↦ X m ω) k}
      have hUk_sub : Uk ⊆ Un := fun ω hω hu_n ↦ hω (occupiedSet_mono _ hnk hu_n)
      rw [show A u = Un \ Uk by ext ω; simp [A, Un, Uk, and_comm],
        measureReal_sdiff hUk_sub (measurableSet_mem_occupiedSet hX_meas k u).compl,
        measureReal_notMem_occupiedSet hX_meas hindep hident n u,
        measureReal_notMem_occupiedSet hX_meas hindep hident k u,
        show (1 - p u) ^ k = (1 - p u) ^ n * (1 - p u) ^ (k - n) by
          rw [← pow_add, Nat.add_sub_cancel' hnk]]
      ring
    have h_nn12 : 0 ≤ 1 - p i - p j := by linarith [hp_pair_le hij]
    have h_le12 : 1 - p i - p j ≤ (1 - p i) * (1 - p j) := by
      have : (1 - p i) * (1 - p j) - (1 - p i - p j) = p i * p j := by ring
      linarith [mul_nonneg (hp₀ i) (hp₀ j)]
    have hpow_n : (1 - p i - p j) ^ n ≤ (1 - p i) ^ n * (1 - p j) ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ h_nn12 h_le12 n
    have hpow_kn : (1 - p i - p j) ^ (k - n) ≤ (1 - p i) ^ (k - n) * (1 - p j) ^ (k - n) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ h_nn12 h_le12 (k - n)
    have hfac2_nn : 0 ≤ (1 - (1 - p i) ^ (k - n)) * (1 - (1 - p j) ^ (k - n)) :=
      mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hp₁ i)) (by linarith [hp₀ i])))
        (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hp₁ j)) (by linarith [hp₀ j])))
    rw [hP_inter, hP_single i, hP_single j]
    calc (1 - p i - p j) ^ n *
          (1 - (1 - p i) ^ (k - n) - (1 - p j) ^ (k - n) + (1 - p i - p j) ^ (k - n))
        ≤ (1 - p i - p j) ^ n * ((1 - (1 - p i) ^ (k - n)) * (1 - (1 - p j) ^ (k - n))) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h_nn12 n)
      _ ≤ ((1 - p i) ^ n * (1 - p j) ^ n) *
            ((1 - (1 - p i) ^ (k - n)) * (1 - (1 - p j) ^ (k - n))) :=
          mul_le_mul_of_nonneg_right hpow_n hfac2_nn
      _ = ((1 - p i) ^ n * (1 - (1 - p i) ^ (k - n))) *
            ((1 - p j) ^ n * (1 - (1 - p j) ^ (k - n))) := by ring
  let s := countableFinsetExhaustion ι
  let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ i ∈ s m, (A i).indicator (1 : Ω → ℝ) ω
  let D : Ω → ℝ := fun ω ↦
    (occupiedCount (fun m ↦ X m ω) k : ℝ) - (occupiedCount (fun m ↦ X m ω) n : ℝ)
  have hD_eq : ∀ ω, D ω = ({i : ι | ω ∈ A i}.ncard : ℝ) := fun ω ↦ by
    have hsub := occupiedSet_mono (fun m ↦ X m ω) hnk
    have hnc := Set.ncard_sdiff hsub (finite_occupiedSet _ n)
    have hsub_cast : (occupiedCount (fun m ↦ X m ω) k : ℝ) -
        (occupiedCount (fun m ↦ X m ω) n : ℝ) =
        ((occupiedCount (fun m ↦ X m ω) k - occupiedCount (fun m ↦ X m ω) n : ℕ) : ℝ) :=
      (Nat.cast_sub (occupiedCount_mono _ hnk)).symm
    dsimp [D]
    rw [hsub_cast, show {i : ι | ω ∈ A i} = occupiedSet (fun m ↦ X m ω) k \
      occupiedSet (fun m ↦ X m ω) n from rfl, hnc, occupiedCount_def, occupiedCount_def]
  have hS_le_D : ∀ m ω, 0 ≤ S m ω ∧ S m ω ≤ D ω := fun m ω ↦ by
    refine ⟨Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω, ?_⟩
    rw [hD_eq ω]
    have hfilt : S m ω = ∑ _i ∈ (s m).filter (fun i ↦ ω ∈ A i), (1 : ℝ) := by
      dsimp [S]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : ω ∈ A i <;> simp [h]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]; norm_cast; rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun _ hi ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2)
      ((finite_occupiedSet _ k).subset fun _ h ↦ h.1)
  have hD_le_k : ∀ ω, D ω ≤ k := fun ω ↦ by
    have h0 : 0 ≤ (occupiedCount (fun m ↦ X m ω) n : ℝ) := Nat.cast_nonneg _
    have hk : (occupiedCount (fun m ↦ X m ω) k : ℝ) ≤ k := by exact_mod_cast occupiedCount_le _ k
    dsimp [D]; linarith [h0, hk]
  have hD_int : Integrable D P := Integrable.of_bound
    ((Measurable.comp measurable_from_top (measurable_occupiedCount hX_meas k)).sub
      (Measurable.comp measurable_from_top
        (measurable_occupiedCount hX_meas n))).aestronglyMeasurable
    k (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg ((hS_le_D 0 ω).1.trans (hS_le_D 0 ω).2)]; exact hD_le_k ω)
  have hS_sq_tendsto : Tendsto (fun m ↦ ∫ ω, S m ω ^ 2 ∂P) atTop (𝓝 (∫ ω, D ω ^ 2 ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (k : ℝ) ^ 2)
      (fun m ↦ ((Finset.measurable_sum _ fun i _ ↦
        measurable_const.indicator (hA_meas i)).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ .of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hS_le_D m ω).1 ((hS_le_D m ω).2.trans (hD_le_k ω)) 2)
      (.of_forall fun ω ↦ by
        have hS_lim : Tendsto (fun m ↦ S m ω) atTop (𝓝 (D ω)) := by
          rw [hD_eq ω]
          exact tendsto_exhaustion_sum_indicator_ncard
            ((finite_occupiedSet _ k).subset fun _ h ↦ h.1)
        exact hS_lim.pow 2)
  have hS_sq_bound : ∀ m, ∫ ω, S m ω ^ 2 ∂P ≤ (∫ ω, D ω ∂P) + (∫ ω, D ω ∂P) ^ 2 := fun m ↦ by
    have hind_mul : ∀ i j ω, (A i).indicator (1 : Ω → ℝ) ω * (A j).indicator (1 : Ω → ℝ) ω =
        (A i ∩ A j).indicator (1 : Ω → ℝ) ω := fun i j ω ↦ by
      by_cases hi : ω ∈ A i <;> by_cases hj : ω ∈ A j <;> simp [hi, hj]
    have hint_ind : ∀ i j, Integrable (fun ω ↦ (A i ∩ A j).indicator (1 : Ω → ℝ) ω) P :=
      fun i j ↦ (integrable_const (1 : ℝ)).indicator ((hA_meas i).inter (hA_meas j))
    have hexp : (fun ω ↦ S m ω ^ 2) = fun ω ↦
        ∑ i ∈ s m, ∑ j ∈ s m, (A i ∩ A j).indicator (1 : Ω → ℝ) ω := by
      ext ω; dsimp [S]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hind_mul i j ω
    rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ind i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hint_ind _ j,
      fun i j ↦ integral_indicator_one (μ := P) ((hA_meas i).inter (hA_meas j))]
    have hdiag : ∀ i ∈ s m, ∑ j ∈ s m, P.real (A i ∩ A j) =
        P.real (A i) + ∑ j ∈ (s m).erase i, P.real (A i ∩ A j) := fun i hi ↦ by
      rw [← Finset.add_sum_erase (s m) (fun j ↦ P.real (A i ∩ A j)) hi, Set.inter_self]
    have hsum_le1 : ∑ i ∈ s m, ∑ j ∈ s m, P.real (A i ∩ A j) ≤
        (∑ i ∈ s m, P.real (A i)) +
          ∑ i ∈ s m, ∑ j ∈ (s m).erase i, P.real (A i) * P.real (A j) := by
      rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]
      exact add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
        hcov_nonpos (Finset.ne_of_mem_erase hj).symm)
    have hsum_le2 : ∑ i ∈ s m, ∑ j ∈ (s m).erase i, P.real (A i) * P.real (A j) ≤
        (∑ i ∈ s m, P.real (A i)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ P.real (A i) * P.real (A j))
        (Finset.erase_subset i (s m)) fun _ _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg
    have hS_int_eq : ∫ ω, S m ω ∂P = ∑ i ∈ s m, P.real (A i) := by
      have hint_A : ∀ i, Integrable ((A i).indicator (1 : Ω → ℝ)) P :=
        fun i ↦ (integrable_const (1 : ℝ)).indicator (hA_meas i)
      dsimp [S]
      rw [integral_finsetSum (s m) fun i _ ↦ hint_A i]
      exact Finset.sum_congr rfl fun i _ ↦ integral_indicator_one (hA_meas i)
    have hS_le_D_int : ∫ ω, S m ω ∂P ≤ ∫ ω, D ω ∂P := integral_mono
      (Integrable.of_bound (Finset.measurable_sum _ fun i _ ↦
        measurable_const.indicator (hA_meas i)).aestronglyMeasurable k (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hS_le_D m ω).1]; exact (hS_le_D m ω).2.trans (hD_le_k ω)))
      hD_int fun ω ↦ (hS_le_D m ω).2
    have hS_int_nn : 0 ≤ ∫ ω, S m ω ∂P := integral_nonneg fun ω ↦ (hS_le_D m ω).1
    nlinarith [hsum_le1.trans (add_le_add le_rfl hsum_le2)]
  have hD_int_eq : ∫ ω, D ω ∂P = (∫ ω, (occupiedCount (fun m ↦ X m ω) k : ℝ) ∂P) -
      ∫ ω, (occupiedCount (fun m ↦ X m ω) n : ℝ) ∂P :=
    integral_sub
      (Integrable.of_bound (Measurable.comp measurable_from_top
        (measurable_occupiedCount hX_meas k)).aestronglyMeasurable k (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast occupiedCount_le _ k))
      (Integrable.of_bound (Measurable.comp measurable_from_top
        (measurable_occupiedCount hX_meas n)).aestronglyMeasurable n (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast occupiedCount_le _ n))
  rw [← hD_int_eq]
  exact le_of_tendsto hS_sq_tendsto (Eventually.of_forall hS_sq_bound)

/-- Second-moment increment bound for discrete i.i.d. occupancy counts via negative association
of increment indicators:
`∫ (K_k - K_n)^2 ∂P ≤ |∫ K_k - ∫ K_n| + (∫ K_k - ∫ K_n)^2`. -/
lemma integral_occupiedCount_sub_sq_le {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ℕ → Ω → ι} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (k n : ℕ) :
    ∫ ω, ((occupiedCount (fun m ↦ X m ω) k : ℝ) -
        (occupiedCount (fun m ↦ X m ω) n : ℝ)) ^ 2 ∂P ≤
      |∫ ω, (occupiedCount (fun m ↦ X m ω) k : ℝ) ∂P -
        ∫ ω, (occupiedCount (fun m ↦ X m ω) n : ℝ) ∂P| +
      (∫ ω, (occupiedCount (fun m ↦ X m ω) k : ℝ) ∂P -
        ∫ ω, (occupiedCount (fun m ↦ X m ω) n : ℝ) ∂P) ^ 2 := by
  rcases le_total n k with hnk | hkn
  · exact (integral_occupiedCount_sub_sq_le_of_le hX_meas hindep hident hnk).trans
      (add_le_add (le_abs_self _) le_rfl)
  · rw [show (fun ω ↦ ((occupiedCount (fun m ↦ X m ω) k : ℝ) -
          (occupiedCount (fun m ↦ X m ω) n : ℝ)) ^ 2) = fun ω ↦
        ((occupiedCount (fun m ↦ X m ω) n : ℝ) -
          (occupiedCount (fun m ↦ X m ω) k : ℝ)) ^ 2 from funext fun _ ↦ by ring]
    refine (integral_occupiedCount_sub_sq_le_of_le hX_meas hindep hident hkn).trans ?_
    rw [abs_sub_comm, sub_sq_comm]
    exact add_le_add (le_abs_self _) le_rfl

/-- Chernoff tail bound for `poissonMeasure n` at deviation `n^(2/3)` (`n ≥ 8`). -/
lemma poissonMeasure_abs_sub_ge_rpow_le {n : ℕ} (hn : 8 ≤ n) :
    (poissonMeasure (n : ℝ≥0)).real {k : ℕ | (n : ℝ) ^ (2 / 3 : ℝ) ≤ |(k : ℝ) - (n : ℝ)|} ≤
      2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  let a : ℝ := (n : ℝ) ^ (2 / 3 : ℝ)
  let θ : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 := by
    have h13 : 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hn : (2 : ℝ) ^ (3 : ℝ) ≤ n) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rw [← Real.rpow_mul (by positivity)] at hp; norm_num at hp; exact hp
    dsimp [θ]; rw [Real.rpow_neg hn_pos.le]
    nlinarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ))]
  have h_prod_id : θ * a = (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp [θ, a]; rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
  have h_sq_id : (n : ℝ) * θ ^ 2 = (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp [θ]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
    calc (n : ℝ) * ((1 / 2 : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ) * (2 : ℕ)))
        = (1 / 4 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) := by
          rw [Real.rpow_one]; norm_num; ring
      _ = (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
  have hmgf : ∀ t : ℝ, Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (poissonMeasure (n : ℝ≥0)) ∧
      mgf (Nat.cast : ℕ → ℝ) (poissonMeasure (n : ℝ≥0)) t =
        Real.exp ((n : ℝ) * (Real.exp t - 1)) := fun t ↦ by
    have hint_map := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure (n : ℝ≥0) t
    have hint : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (poissonMeasure (n : ℝ≥0)) :=
      (integrable_map_measure (μ := poissonMeasure (n : ℝ≥0)) (f := (Nat.cast : ℕ → ℝ))
        (g := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)
        measurable_from_top.aemeasurable).mp hint_map
    have hval : mgf (Nat.cast : ℕ → ℝ) (poissonMeasure (n : ℝ≥0)) t =
        Real.exp ((n : ℝ) * (Real.exp t - 1)) := by
      have h1 : mgf (Nat.cast : ℕ → ℝ) (poissonMeasure (n : ℝ≥0)) t =
          mgf (fun x : ℝ ↦ x) ((poissonMeasure (n : ℝ≥0)).map (Nat.cast : ℕ → ℝ)) t := by
        dsimp only [mgf]
        exact (integral_map measurable_from_top.aemeasurable
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
          (f := fun x : ℝ ↦ Real.exp (t * x))).symm
      rw [h1, TauCeti.Probability.mgf_id_map_cast_poissonMeasure]; simp
    exact ⟨hint, hval⟩
  have h_upper : (poissonMeasure (n : ℝ≥0)).real {k : ℕ | (n : ℝ) + a ≤ (k : ℝ)} ≤
      Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by
    refine (measure_ge_le_exp_mul_mgf ((n : ℝ) + a) hθ_pos.le (hmgf θ).1).trans ?_
    rw [(hmgf θ).2, ← Real.exp_add]
    have hexp := exp_sub_one_sub_le_sq (show |θ| ≤ 1 by rwa [abs_of_pos hθ_pos])
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h_lower : (poissonMeasure (n : ℝ≥0)).real {k : ℕ | (k : ℝ) ≤ (n : ℝ) - a} ≤
      Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by
    refine (measure_le_le_exp_mul_mgf ((n : ℝ) - a) (neg_nonpos.mpr hθ_pos.le)
      (hmgf (-θ)).1).trans ?_
    rw [(hmgf (-θ)).2, ← Real.exp_add]
    have hexp := exp_sub_one_sub_le_sq (show |-θ| ≤ 1 by rwa [abs_neg, abs_of_pos hθ_pos])
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsub_set : {k : ℕ | a ≤ |(k : ℝ) - (n : ℝ)|} ⊆
      {k : ℕ | (n : ℝ) + a ≤ (k : ℝ)} ∪ {k : ℕ | (k : ℝ) ≤ (n : ℝ) - a} := fun k hk ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hk ⊢
    rcases le_abs.mp hk with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  exact (measureReal_mono hsub_set).trans ((measureReal_union_le _ _).trans (by linarith))

/-- `L²` increment vanishing relative to `poissonUrnVariance p n`:
`∫ (K_N - K_n)^2 / poissonUrnVariance p n → 0` under `P.prod (poissonMeasure n)`. -/
theorem tendsto_integral_occupiedCount_poisson_sub_sq_div {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ℕ → Ω → ι} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hvar : Tendsto (poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i}))) atTop atTop) :
    Tendsto (fun n : ℕ ↦
        (∫ p : Ω × ℕ, ((occupiedCount (fun k ↦ X k p.1) p.2 : ℝ) -
          (occupiedCount (fun k ↦ X k p.1) n : ℝ)) ^ 2 ∂(P.prod (poissonMeasure (n : ℝ≥0)))) /
        poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i})) n)
      atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp₀ : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hp_sum : Summable p := (hasSum_prob_preimage_eq_one (hX_meas 0)).summable
  have hvar_nat := (tendsto_poissonUrnVariance_nat_iff hp₀ hp_sum).mpr hvar
  have hshift_div := tendsto_sqrt_mul_deriv_poissonUrnMean_shift_div hp₀ hp_sum hvar_nat
  have htail_exp2 : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
    have hbase := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp
      (Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 4 by norm_num) (by
        simpa using tendsto_rpow_one_div_atTop (by decide : 0 < 3)))).const_mul ((4 : ℝ) ^ 6)
    rw [mul_zero] at hbase
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hp : (n : ℝ) ^ 2 = ((n : ℝ) ^ (1 / (3 : ℕ) : ℝ)) ^ 6 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (3 : ℕ) : ℝ)) 6, ← Real.rpow_mul hn_pos.le]
      norm_num
    dsimp only [Function.comp_apply]
    rw [hp, mul_pow]; norm_num; ring
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      (√(8 * (n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))) +
        √(n : ℝ) * (∑' i, p i * Real.exp (-p i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))) +
        2 * (n : ℝ) * (∑' i, p i * Real.exp (-p i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))) ^ 2 +
        3) / poissonUrnVariance p n) atTop (𝓝 0) := by
    have hsplit : (fun n : ℕ ↦
        (√(8 * (n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))) +
          √(n : ℝ) * (∑' i, p i * Real.exp (-p i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))) +
          2 * (n : ℝ) * (∑' i, p i * Real.exp (-p i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))) ^ 2 +
          3) / poissonUrnVariance p n) = fun n : ℕ ↦
        √(8 * (n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))) /
          poissonUrnVariance p n +
        (√(n : ℝ) * (∑' i, p i * Real.exp (-p i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))) /
          √(poissonUrnVariance p n)) / √(poissonUrnVariance p n) +
        2 * (√(n : ℝ) * (∑' i, p i * Real.exp (-p i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))) /
          √(poissonUrnVariance p n)) ^ 2 +
        3 / poissonUrnVariance p n := by
      ext n
      let d := ∑' i, p i * Real.exp (-p i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))
      let e := √(8 * (n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)))
      change (e + √(n : ℝ) * d + 2 * (n : ℝ) * d ^ 2 + 3) / poissonUrnVariance p n =
        e / poissonUrnVariance p n + (√(n : ℝ) * d / √(poissonUrnVariance p n)) /
          √(poissonUrnVariance p n) +
          2 * (√(n : ℝ) * d / √(poissonUrnVariance p n)) ^ 2 + 3 / poissonUrnVariance p n
      by_cases hv : poissonUrnVariance p n = 0
      · simp [hv]
      · have hv_nn : 0 ≤ poissonUrnVariance p n := by
          rw [poissonUrnVariance_def]
          exact tsum_nonneg fun i ↦ mul_nonneg (Real.exp_pos _).le (by
            rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg (hp₀ i) (Nat.cast_nonneg n)))
        have hsq : √(poissonUrnVariance p n) ^ 2 = poissonUrnVariance p n := Real.sq_sqrt hv_nn
        have hsn : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have hsp_ne : √(poissonUrnVariance p n) ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_le_of_ne hv_nn (Ne.symm hv))).ne'
        field_simp [hv, hsp_ne]
        rw [hsq, hsn]; ring
    rw [hsplit]
    have h1 : Tendsto (fun n : ℕ ↦
        √(8 * (n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)))) atTop (𝓝 0) := by
      have h8 : Tendsto (fun n : ℕ ↦
          8 * ((n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)))) atTop (𝓝 0) := by
        simpa using htail_exp2.const_mul 8
      have hcomp : Tendsto (fun n : ℕ ↦
          √(8 * ((n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)))))
          atTop (𝓝 √0) := (Real.continuous_sqrt.tendsto 0).comp h8
      simpa [mul_assoc] using hcomp
    simpa using (((h1.div_atTop hvar_nat).add (hshift_div.div_atTop
      (tendsto_sqrt_atTop.comp hvar_nat))).add ((hshift_div.pow 2).const_mul 2)).add
      (tendsto_const_nhds.div_atTop hvar_nat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
    (hvar_nat.eventually (eventually_ge_atTop 0) |>.mono fun _ hvn ↦
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hvn) ?_
  filter_upwards [eventually_ge_atTop 8, hvar_nat.eventually (eventually_gt_atTop 0)] with n hn hvn
  refine div_le_div_of_nonneg_right ?_ hvn.le
  let Q := P.prod (poissonMeasure (n : ℝ≥0))
  have hK_prod_meas : Measurable (fun q : Ω × ℕ ↦
      ((occupiedCount (fun k ↦ X k q.1) q.2 : ℝ) -
        (occupiedCount (fun k ↦ X k q.1) n : ℝ)) ^ 2) :=
    ((measurable_occupiedCount_prod hX_meas).sub ((Measurable.comp measurable_from_top
      (measurable_occupiedCount hX_meas n)).comp measurable_fst)).pow_const 2
  have hint_prod : Integrable (fun q : Ω × ℕ ↦
      ((occupiedCount (fun k ↦ X k q.1) q.2 : ℝ) -
        (occupiedCount (fun k ↦ X k q.1) n : ℝ)) ^ 2) Q := by
    refine ((integrable_sub_natCast_pow_two_poissonMeasure (n : ℝ≥0)).comp_snd P).mono'
      hK_prod_meas.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    change |((occupiedCount (fun k ↦ X k q.1) q.2 : ℝ) -
        (occupiedCount (fun k ↦ X k q.1) n : ℝ))| ^ 2 ≤ ((q.2 : ℝ) - (n : ℝ)) ^ 2
    rw [← sq_abs ((q.2 : ℝ) - (n : ℝ))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_occupiedCount_sub_le _ q.2 n) 2
  rw [integral_prod_symm _ hint_prod]
  let a : ℝ := (n : ℝ) ^ (2 / 3 : ℝ)
  let E : Set ℕ := {k : ℕ | a ≤ |(k : ℝ) - (n : ℝ)|}
  let deriv_s : ℝ := ∑' i, p i * Real.exp (-p i * ((n : ℝ) - a))
  have hn_pos : (0 : ℝ) < n := by positivity
  have hshift_ge := rpow_half_sub_two_thirds_ge hn
  have hs0 : 0 ≤ (n : ℝ) - a := by dsimp [a]; linarith
  have h_inner_le : ∀ k : ℕ,
      ∫ ω, ((occupiedCount (fun m ↦ X m ω) k : ℝ) -
          (occupiedCount (fun m ↦ X m ω) n : ℝ)) ^ 2 ∂P ≤
        E.indicator (fun k ↦ ((k : ℝ) - (n : ℝ)) ^ 2) k +
          (deriv_s * |(k : ℝ) - (n : ℝ)| + 2 * deriv_s ^ 2 * ((k : ℝ) - (n : ℝ)) ^ 2 + 3) := by
    intro k
    by_cases hkE : k ∈ E
    · rw [Set.indicator_of_mem hkE]
      have hbd1 : ∫ ω, ((occupiedCount (fun m ↦ X m ω) k : ℝ) -
            (occupiedCount (fun m ↦ X m ω) n : ℝ)) ^ 2 ∂P ≤ ((k : ℝ) - (n : ℝ)) ^ 2 :=
        (integral_mono_ae (Integrable.of_bound (((Measurable.comp measurable_from_top
          (measurable_occupiedCount hX_meas k)).sub (Measurable.comp measurable_from_top
          (measurable_occupiedCount hX_meas n))).pow_const 2).aestronglyMeasurable
          (((k : ℝ) - (n : ℝ)) ^ 2) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            change |(occupiedCount (fun m ↦ X m ω) k : ℝ) -
              (occupiedCount (fun m ↦ X m ω) n : ℝ)| ^ 2 ≤ ((k : ℝ) - (n : ℝ)) ^ 2
            rw [← sq_abs ((k : ℝ) - (n : ℝ))]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_occupiedCount_sub_le _ k n) 2))
          (integrable_const (((k : ℝ) - (n : ℝ)) ^ 2)) (.of_forall fun ω ↦ by
            dsimp only; rw [← sq_abs, ← sq_abs ((k : ℝ) - (n : ℝ))]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_occupiedCount_sub_le _ k n) 2)).trans_eq
          (by simp [integral_const, probReal_univ])
      have hderiv_nn : 0 ≤ deriv_s := tsum_nonneg fun i ↦ mul_nonneg (hp₀ i) (Real.exp_pos _).le
      linarith [mul_nonneg hderiv_nn (abs_nonneg ((k : ℝ) - (n : ℝ))),
        mul_nonneg (mul_nonneg zero_le_two (sq_nonneg deriv_s)) (sq_nonneg ((k : ℝ) - (n : ℝ)))]
    · rw [Set.indicator_of_notMem hkE, zero_add]
      have hk_lt : |(k : ℝ) - (n : ℝ)| < a := lt_of_not_ge (by simpa [E] using hkE)
      have hmean_diff : |∫ ω, (occupiedCount (fun m ↦ X m ω) k : ℝ) ∂P -
          ∫ ω, (occupiedCount (fun m ↦ X m ω) n : ℝ) ∂P| ≤
          |poissonUrnMean p k - poissonUrnMean p n| + 1 := by
        have hk0 := poissonUrnMean_le_integral_occupiedCount hX_meas hindep hident k
        have hk1 := integral_occupiedCount_sub_poissonUrnMean_le_one hX_meas hindep hident k
        have hn0 := poissonUrnMean_le_integral_occupiedCount hX_meas hindep hident n
        have hn1 := integral_occupiedCount_sub_poissonUrnMean_le_one hX_meas hindep hident n
        rw [abs_le]
        exact ⟨by linarith [neg_le_abs (poissonUrnMean p k - poissonUrnMean p n)],
          by linarith [le_abs_self (poissonUrnMean p k - poissonUrnMean p n)]⟩
      have hmean_deriv :=
        abs_poissonUrnMean_sub_le_deriv hp₀ hp_sum hs0 (u := (k : ℝ)) (v := (n : ℝ))
          (by linarith [(abs_lt.mp hk_lt).1]) (sub_le_self _ (Real.rpow_nonneg hn_pos.le _))
      have h1 : |∫ ω, (occupiedCount (fun m ↦ X m ω) k : ℝ) ∂P -
          ∫ ω, (occupiedCount (fun m ↦ X m ω) n : ℝ) ∂P| ≤
          deriv_s * |(k : ℝ) - (n : ℝ)| + 1 := hmean_diff.trans (add_le_add hmean_deriv le_rfl)
      have hsq_bound : (∫ ω, (occupiedCount (fun m ↦ X m ω) k : ℝ) ∂P -
          ∫ ω, (occupiedCount (fun m ↦ X m ω) n : ℝ) ∂P) ^ 2 ≤
          2 * deriv_s ^ 2 * ((k : ℝ) - (n : ℝ)) ^ 2 + 2 := by
        have h2 : (∫ ω, (occupiedCount (fun m ↦ X m ω) k : ℝ) ∂P -
            ∫ ω, (occupiedCount (fun m ↦ X m ω) n : ℝ) ∂P) ^ 2 ≤
            (deriv_s * |(k : ℝ) - (n : ℝ)| + 1) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        nlinarith [sq_nonneg (deriv_s * |(k : ℝ) - (n : ℝ)| - 1), sq_abs ((k : ℝ) - (n : ℝ))]
      exact (integral_occupiedCount_sub_sq_le hX_meas hindep hident k n).trans (by linarith)
  have h_sq_int : Integrable (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ)) ^ 2) (poissonMeasure (n : ℝ≥0)) := by
    simpa only [NNReal.coe_natCast] using integrable_sub_natCast_pow_two_poissonMeasure (n : ℝ≥0)
  have hE_ind_int := h_sq_int.indicator (MeasurableSet.of_discrete (s := E))
  have h_abs_int : Integrable (fun k : ℕ ↦ |(k : ℝ) - (n : ℝ)|) (poissonMeasure (n : ℝ≥0)) :=
    ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (n : ℝ≥0) zero_le_one).congr
      (.of_forall fun k ↦ by simp)).sub (integrable_const _) |>.abs
  have h_poly_1 : Integrable (fun k : ℕ ↦
      deriv_s * |(k : ℝ) - (n : ℝ)| + 2 * deriv_s ^ 2 * ((k : ℝ) - (n : ℝ)) ^ 2)
      (poissonMeasure (n : ℝ≥0)) :=
    ((h_abs_int.const_mul deriv_s).add (h_sq_int.const_mul (2 * deriv_s ^ 2))).congr
      (.of_forall fun _ ↦ rfl)
  have h_poly_int : Integrable (fun k : ℕ ↦
      deriv_s * |(k : ℝ) - (n : ℝ)| + 2 * deriv_s ^ 2 * ((k : ℝ) - (n : ℝ)) ^ 2 + 3)
      (poissonMeasure (n : ℝ≥0)) :=
    (h_poly_1.add (integrable_const (3 : ℝ))).congr (.of_forall fun _ ↦ rfl)
  have h_int_mono :=
    integral_mono hint_prod.integral_prod_right (hE_ind_int.add h_poly_int) h_inner_le
  simp only [Pi.add_apply] at h_int_mono
  have h_split_int :
      ∫ k : ℕ, (E.indicator (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ)) ^ 2) k +
          (deriv_s * |(k : ℝ) - (n : ℝ)| +
            2 * deriv_s ^ 2 * ((k : ℝ) - (n : ℝ)) ^ 2 + 3))
          ∂(poissonMeasure (n : ℝ≥0)) =
      (∫ k : ℕ, E.indicator (fun k ↦ ((k : ℝ) - (n : ℝ)) ^ 2) k ∂(poissonMeasure (n : ℝ≥0))) +
        (deriv_s * (∫ k : ℕ, |(k : ℝ) - (n : ℝ)| ∂(poissonMeasure (n : ℝ≥0))) +
        2 * deriv_s ^ 2 * (∫ k : ℕ, ((k : ℝ) - (n : ℝ)) ^ 2 ∂(poissonMeasure (n : ℝ≥0))) + 3) := by
    rw [integral_add hE_ind_int h_poly_int, integral_add h_poly_1 (integrable_const (3 : ℝ)),
      integral_add (h_abs_int.const_mul _) (h_sq_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [h_split_int] at h_int_mono
  have hE_cs :
      ∫ k : ℕ, E.indicator (fun k ↦ ((k : ℝ) - (n : ℝ)) ^ 2) k ∂(poissonMeasure (n : ℝ≥0)) ≤
      √(8 * (n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))) := by
    rw [show (fun k : ℕ ↦ E.indicator (fun k ↦ ((k : ℝ) - (n : ℝ)) ^ 2) k) =
        fun k : ℕ ↦ ((k : ℝ) - (n : ℝ)) ^ 2 * E.indicator (1 : ℕ → ℝ) k from
      funext fun k ↦ by by_cases hk : k ∈ E <;> simp [hk]]
    have hmem2 : MemLp (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ)) ^ 2) 2 (poissonMeasure (n : ℝ≥0)) :=
      (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr <| by
        simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro; ring, NNReal.coe_natCast] using
          integrable_sub_natCast_pow_four_poissonMeasure (n : ℝ≥0)
    have hmemE : MemLp (E.indicator (1 : ℕ → ℝ)) 2 (poissonMeasure (n : ℝ≥0)) :=
      (memLp_const (1 : ℝ)).indicator MeasurableSet.of_discrete.nullMeasurableSet
    have hcs := integral_mul_norm_le_Lp_mul_Lq
      (by constructor <;> norm_num : (2 : ℝ).HolderConjugate 2)
      (by simpa using hmem2) (by simpa using hmemE)
    have hnorm_E : ∀ k : ℕ, ‖E.indicator (1 : ℕ → ℝ) k‖ = E.indicator (1 : ℕ → ℝ) k := fun k ↦
      Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) k)
    simp only [Real.norm_of_nonneg (sq_nonneg _)] at hcs
    simp_rw [hnorm_E] at hcs
    have hL1 : (∫ k : ℕ, (((k : ℝ) - (n : ℝ)) ^ 2) ^ (2 : ℝ) ∂(poissonMeasure (n : ℝ≥0))) ^
        (1 / 2 : ℝ) = √(3 * (n : ℝ) ^ 2 + (n : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      congr 1
      rw [show (fun k : ℕ ↦ (((k : ℝ) - (n : ℝ)) ^ 2) ^ (2 : ℝ)) =
          fun k : ℕ ↦ ((k : ℝ) - (n : ℝ)) ^ 4 from funext fun k ↦ by rw [Real.rpow_two]; ring,
        show (n : ℝ) = ((n : ℝ≥0) : ℝ) by rfl,
        integral_sub_natCast_pow_four_poissonMeasure (n : ℝ≥0)]
    have hL2 : (∫ k : ℕ, (E.indicator (1 : ℕ → ℝ) k) ^ (2 : ℝ) ∂(poissonMeasure (n : ℝ≥0))) ^
        (1 / 2 : ℝ) = √((poissonMeasure (n : ℝ≥0)).real E) := by
      rw [← Real.sqrt_eq_rpow]; congr 1
      rw [show (fun k : ℕ ↦ (E.indicator (1 : ℕ → ℝ) k) ^ (2 : ℝ)) = E.indicator (1 : ℕ → ℝ) from
          funext fun k ↦ by by_cases hk : k ∈ E <;> simp [hk],
        integral_indicator_one MeasurableSet.of_discrete]
    rw [hL1, hL2] at hcs
    refine hcs.trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (by omega : 0 < n)
    exact (mul_le_mul (by nlinarith : 3 * (n : ℝ) ^ 2 + (n : ℝ) ≤ 4 * (n : ℝ) ^ 2)
      (poissonMeasure_abs_sub_ge_rpow_le hn) measureReal_nonneg (by positivity)).trans_eq (by ring)
  have h_abs_le : ∫ k : ℕ, |(k : ℝ) - (n : ℝ)| ∂(poissonMeasure (n : ℝ≥0)) ≤ √(n : ℝ) := by
    simpa only [NNReal.coe_natCast] using integral_abs_sub_natCast_le_sqrt_poissonMeasure (n : ℝ≥0)
  have h_sq_val : ∫ k : ℕ, ((k : ℝ) - (n : ℝ)) ^ 2 ∂(poissonMeasure (n : ℝ≥0)) = (n : ℝ) := by
    simpa only [NNReal.coe_natCast] using integral_sub_natCast_pow_two_poissonMeasure (n : ℝ≥0)
  have hderiv_nn : 0 ≤ deriv_s := tsum_nonneg fun i ↦ mul_nonneg (hp₀ i) (Real.exp_pos _).le
  rw [h_sq_val] at h_int_mono
  nlinarith [sq_nonneg deriv_s]

private lemma occupiedCount_poissonized_clt {ι Ω Ω' : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hvar : Tendsto (poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i}))) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) (p : Ω × ℕ) ↦
        ((occupiedCount (fun k ↦ X k p.1) p.2 : ℝ) -
          poissonUrnMean (fun i ↦ P.real (X 0 ⁻¹' {i})) n) /
        √(poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i})) n))
      atTop Z (fun n ↦ P.prod (poissonMeasure (n : ℝ≥0))) P' := by
  let Q : ℕ → Measure (Ω × ℕ) := fun n ↦ P.prod (poissonMeasure (n : ℝ≥0))
  let r : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hr₀ : ∀ i, 0 ≤ r i := fun _ ↦ measureReal_nonneg
  have hr : Summable r := (hasSum_prob_preimage_eq_one (hX_meas 0)).summable
  let X' : ℕ → (Ω × ℕ) → ι := fun k p ↦ X k p.1
  let N' : (Ω × ℕ) → ℕ := Prod.snd
  let A : ℕ → ι → Set (Ω × ℕ) := fun _ i ↦ {p | i ∈ occupiedSet (fun k ↦ X' k p) (N' p)}
  have hX'_meas : ∀ k, Measurable (X' k) := fun k ↦ (hX_meas k).comp measurable_fst
  have hX'_ident : ∀ n k, IdentDistrib (X' k) (X' 0) (Q n) (Q n) := fun n k ↦
    (identDistrib_fst_prod (hX_meas k)).trans
      ((hident k).trans (identDistrib_fst_prod (hX_meas 0)).symm)
  have hX'N'_indep : ∀ n, IndepFun (fun p (k : ℕ) ↦ X' k p) N' (Q n) := fun _ ↦
    indepFun_prod (measurable_pi_iff.mpr hX_meas) measurable_id
  have hA_meas : ∀ n i, MeasurableSet (A n i) := fun _ i ↦ by
    have heq : A 0 i = ⋃ k : ℕ, (N' ⁻¹' {k}) ∩ {p | i ∈ occupiedSet (fun m ↦ X' m p) k} := by
      ext p; simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨N' p, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
    change MeasurableSet (A 0 i); rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (measurable_snd (measurableSet_singleton k)).inter
        (measurableSet_mem_occupiedSet hX'_meas k i)
  have hA_indep : ∀ n, iIndepSet (A n) (Q n) := fun n ↦
    iIndepSet_mem_occupiedSet_poisson hX'_meas measurable_snd
      (iIndepFun_comp_fst_prod hX_meas hindep) (hX'_ident n) (hX'N'_indep n)
      measurePreserving_snd.hasLaw
  have hA_prob : ∀ n i, (Q n).real (A n i) = 1 - Real.exp (-r i * (n : ℝ)) := fun n i ↦ by
    have hp := measureReal_mem_occupiedSet_poisson hX'_meas measurable_snd
      (iIndepFun_comp_fst_prod hX_meas hindep) (hX'_ident n) (hX'N'_indep n)
      measurePreserving_snd.hasLaw i
    have hpre : (Q n) (X' 0 ⁻¹' {i}) = P (X 0 ⁻¹' {i}) :=
      measurePreserving_fst.measure_preimage
        ((hX_meas 0) (measurableSet_singleton i)).nullMeasurableSet
    rw [show (Q n).real (X' 0 ⁻¹' {i}) = r i by simp only [measureReal_def, r, hpre]] at hp
    simpa only [show -((n : ℝ≥0) : ℝ) * r i = -r i * (n : ℝ) by norm_num; ring] using hp
  refine (tendstoInDistribution_ncard_setOf_mem hr₀ hr
    (eventually_atTop.mpr ⟨0, fun n _ ↦ Nat.cast_nonneg n⟩) hA_meas
    (.of_forall hA_indep) (.of_forall hA_prob) (hvar.comp tendsto_natCast_atTop_atTop) hZ).congr
    (fun _ ↦ .of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)

/-- **Ratio of discrete occupancy variance to Poissonized variance**: under
`poissonUrnVariance p → ∞`, `Var[occupiedCount (X · ω) n; P] / poissonUrnVariance p n → 1`. -/
theorem tendsto_variance_occupiedCount_div_poissonUrnVariance {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ℕ → Ω → ι} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hvar : Tendsto (poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i}))) atTop atTop) :
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P] /
          poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i})) n)
      atTop (𝓝 1) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp_sum : Summable p := (hasSum_prob_preimage_eq_one (hX_meas 0)).summable
  have hvar_nat := (tendsto_poissonUrnVariance_nat_iff (fun _ ↦ measureReal_nonneg) hp_sum).mpr hvar
  have h_inc := tendsto_integral_occupiedCount_poisson_sub_sq_div hX_meas hindep hident hvar
  have hsqrt_ratio : Tendsto (fun n : ℕ ↦
      √(Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P]) / √(poissonUrnVariance p n))
      atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsqrt_inc : Tendsto (fun n : ℕ ↦ √((∫ q : Ω × ℕ,
        ((occupiedCount (fun k ↦ X k q.1) q.2 : ℝ) -
          (occupiedCount (fun k ↦ X k q.1) n : ℝ)) ^ 2 ∂(P.prod (poissonMeasure (n : ℝ≥0)))) /
        poissonUrnVariance p n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h_inc
    filter_upwards [hvar_nat.eventually (eventually_gt_atTop 0),
      (Metric.tendsto_nhds.mp hsqrt_inc) ε hε] with n hvn hinc_n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hinc_n
    let Q := P.prod (poissonMeasure (n : ℝ≥0))
    let U : Ω × ℕ → ℝ := fun q ↦ (occupiedCount (fun k ↦ X k q.1) n : ℝ)
    let V : Ω × ℕ → ℝ := fun q ↦ (occupiedCount (fun k ↦ X k q.1) q.2 : ℝ)
    have hU_mem : MemLp U 2 Q := MemLp.of_bound ((Measurable.comp measurable_from_top
      (measurable_occupiedCount hX_meas n)).comp measurable_fst).aestronglyMeasurable n
      (.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast occupiedCount_le _ n)
    have hV_mem : MemLp V 2 Q :=
      (memLp_two_iff_integrable_sq
        (measurable_occupiedCount_prod hX_meas).aestronglyMeasurable).mpr <|
        ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (n : ℝ≥0)
          (by norm_num : (0 : ℝ) ≤ 2)).comp_snd P).mono'
          ((measurable_occupiedCount_prod hX_meas).pow_const 2).aestronglyMeasurable
          (.of_forall fun q ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (occupiedCount_le (fun k ↦ X k q.1) q.2)) 2)
    have hvarU : Var[U; Q] = Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P] :=
      (identDistrib_fst_prod (Measurable.comp measurable_from_top
        (measurable_occupiedCount hX_meas n))).variance_eq
    have hvarV : Var[V; Q] = poissonUrnVariance p n := by
      let X' : ℕ → (Ω × ℕ) → ι := fun k q ↦ X k q.1
      have hX'_ident : ∀ k, IdentDistrib (X' k) (X' 0) Q Q := fun k ↦
        (identDistrib_fst_prod (hX_meas k)).trans
          ((hident k).trans (identDistrib_fst_prod (hX_meas 0)).symm)
      have hvp := variance_occupiedCount_poisson (fun k ↦ (hX_meas k).comp measurable_fst)
        measurable_snd (iIndepFun_comp_fst_prod hX_meas hindep) hX'_ident
        (indepFun_prod (measurable_pi_iff.mpr hX_meas) measurable_id) measurePreserving_snd.hasLaw
      have hq_eq : (fun i ↦ Q.real (X' 0 ⁻¹' {i})) = p := funext fun i ↦ by
        have hpre := measurePreserving_fst (μ := P) (ν := poissonMeasure (n : ℝ≥0))
          |>.measure_preimage ((hX_meas 0) (measurableSet_singleton i)).nullMeasurableSet
        simp only [measureReal_def, p, X', ← hpre]; rfl
      exact hvp.trans (by
        rw [show (fun i ↦ Q.real (X 0 ∘ Prod.fst ⁻¹' {i})) = p from hq_eq]
        simp only [NNReal.coe_natCast])
    have htri := abs_sqrt_variance_sub_le hU_mem hV_mem
    rw [hvarU, hvarV, show ∫ q, (U q - V q) ^ 2 ∂Q = ∫ q, (V q - U q) ^ 2 ∂Q from
      integral_congr_ae (.of_forall fun _ ↦ by ring)] at htri
    have hsqrt_pos : 0 < √(poissonUrnVariance p n) := Real.sqrt_pos.mpr hvn
    rw [Real.dist_eq, show √(Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P]) /
        √(poissonUrnVariance p n) - 1 =
        (√(Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P]) - √(poissonUrnVariance p n)) /
        √(poissonUrnVariance p n) by field_simp [hsqrt_pos.ne'],
      abs_div, abs_of_pos hsqrt_pos]
    refine ((div_le_div_of_nonneg_right htri hsqrt_pos.le).trans_eq ?_).trans_lt hinc_n
    rw [← Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hsq := hsqrt_ratio.pow 2
  rw [one_pow] at hsq
  refine hsq.congr' ?_
  filter_upwards [hvar_nat.eventually (eventually_gt_atTop 0)] with n hvn
  rw [div_pow, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt hvn.le]

/-- Exact divergence equivalence: `Var[occupiedCount (X · ω) n; P] → ∞` if and only if
`poissonUrnVariance p t → ∞`. -/
theorem tendsto_variance_occupiedCount_iff {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ℕ → Ω → ι} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) :
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P]) atTop atTop ↔
      Tendsto (poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i}))) atTop atTop := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp_sum : Summable p := (hasSum_prob_preimage_eq_one (hX_meas 0)).summable
  constructor
  · intro hvar_occ
    exact (tendsto_poissonUrnVariance_nat_iff (fun _ ↦ measureReal_nonneg) hp_sum).mp <|
      tendsto_atTop_atTop.mpr fun M ↦ by
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hvar_occ (M + 1)
        exact ⟨N, fun n hn ↦ by
          linarith [hN n hn,
            variance_occupiedCount_le_poissonUrnVariance_add_one hX_meas hindep hident n]⟩
  · intro hvar
    have hnat := (tendsto_poissonUrnVariance_nat_iff (fun _ ↦ measureReal_nonneg) hp_sum).mpr hvar
    refine ((tendsto_variance_occupiedCount_div_poissonUrnVariance
        hX_meas hindep hident hvar).pos_mul_atTop zero_lt_one hnat).congr' ?_
    filter_upwards [hnat.eventually (eventually_gt_atTop 0)] with n hvn
    exact div_mul_cancel₀ _ hvn.ne'

private lemma occupiedCount_depoissonized_clt {ι Ω Ω' : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hvar : Tendsto (poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i}))) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((occupiedCount (fun k ↦ X k ω) n : ℝ) -
        poissonUrnMean (fun i ↦ P.real (X 0 ⁻¹' {i})) n) /
        √(poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i})) n))
      atTop Z (fun _ ↦ P) P' ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((occupiedCount (fun k ↦ X k ω) n : ℝ) -
        ∫ ω', (occupiedCount (fun k ↦ X k ω') n : ℝ) ∂P) /
        √(poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i})) n))
      atTop Z (fun _ ↦ P) P' := by
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp_sum : Summable p := (hasSum_prob_preimage_eq_one (hX_meas 0)).summable
  exact tendstoInDistribution_of_poissonized_monotone (fun _ ↦ measureReal_nonneg) hp_sum
    (W := fun k ω ↦ (occupiedCount (fun m ↦ X m ω) k : ℝ))
    (fun k ↦ Measurable.comp measurable_from_top (measurable_occupiedCount hX_meas k))
    zero_le_one zero_le_one (.of_forall fun ω ↦ by simp [occupiedCount_zero])
    (.of_forall fun ω _ _ h ↦ Nat.cast_le.mpr (occupiedCount_mono _ h))
    (fun k n ↦ .of_forall fun ω ↦ by simpa using abs_occupiedCount_sub_le _ k n)
    (fun k ↦ abs_le.mpr
      ⟨by linarith [poissonUrnMean_le_integral_occupiedCount hX_meas hindep hident k],
       integral_occupiedCount_sub_poissonUrnMean_le_one hX_meas hindep hident k⟩)
    ((tendsto_poissonUrnVariance_nat_iff (fun _ ↦ measureReal_nonneg) hp_sum).mpr hvar)
    (occupiedCount_poissonized_clt hX_meas hindep hident hvar hZ)

/-- **Dutko's discrete-time infinite urn central limit theorem** (centered by `poissonUrnMean p n`,
normalized by `√(poissonUrnVariance p n)`). -/
theorem tendstoInDistribution_occupiedCount_sub_poissonUrnMean {ι Ω Ω' : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hvar : Tendsto (poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i}))) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((occupiedCount (fun k ↦ X k ω) n : ℝ) -
        poissonUrnMean (fun i ↦ P.real (X 0 ⁻¹' {i})) n) /
        √(poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i})) n))
      atTop Z (fun _ ↦ P) P' :=
  (occupiedCount_depoissonized_clt hX_meas hindep hident hvar hZ).1

/-- **Dutko's discrete-time infinite urn central limit theorem** (centered by `∫ occupiedCount n`,
normalized by `√(poissonUrnVariance p n)`). -/
theorem tendstoInDistribution_occupiedCount_sub_integral_div_poissonUrnStd {ι Ω Ω' : Type*}
    [Countable ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hvar : Tendsto (poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i}))) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((occupiedCount (fun k ↦ X k ω) n : ℝ) -
        ∫ ω', (occupiedCount (fun k ↦ X k ω') n : ℝ) ∂P) /
        √(poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i})) n))
      atTop Z (fun _ ↦ P) P' :=
  (occupiedCount_depoissonized_clt hX_meas hindep hident hvar hZ).2

/-- **Dutko's self-normalized discrete-time infinite urn central limit theorem** (centered by
`∫ occupiedCount n` and normalized by the true discrete standard deviation
`√(Var[occupiedCount n; P])`). -/
theorem tendstoInDistribution_occupiedCount_sub_integral {ι Ω Ω' : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hvar : Tendsto (poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i}))) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((occupiedCount (fun k ↦ X k ω) n : ℝ) -
        ∫ ω', (occupiedCount (fun k ↦ X k ω') n : ℝ) ∂P) /
        √(Var[fun ω' ↦ (occupiedCount (fun k ↦ X k ω') n : ℝ); P]))
      atTop Z (fun _ ↦ P) P' := by
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp_sum : Summable p := (hasSum_prob_preimage_eq_one (hX_meas 0)).summable
  have hvar_nat := (tendsto_poissonUrnVariance_nat_iff (fun _ ↦ measureReal_nonneg) hp_sum).mpr hvar
  have hratio := tendsto_variance_occupiedCount_div_poissonUrnVariance hX_meas hindep hident hvar
  have hsqrt_ratio : Tendsto (fun n : ℕ ↦
      √(Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P]) / √(poissonUrnVariance p n))
      atTop (𝓝 1) := by
    have h1 := (Real.continuous_sqrt.tendsto 1).comp hratio
    rw [Function.comp_def, Real.sqrt_one] at h1
    refine h1.congr' ?_
    filter_upwards [hvar_nat.eventually (eventually_gt_atTop 0)] with n _
    exact Real.sqrt_div (variance_nonneg _ _) _
  have hdiv := (tendstoInDistribution_occupiedCount_sub_integral_div_poissonUrnStd
    hX_meas hindep hident hvar hZ).div_of_tendsto_measure_abs_sub_ge (c := 1)
    (s := fun n _ ↦ √(Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P]) /
      √(poissonUrnVariance p n)) one_ne_zero
    (fun _ ↦ aemeasurable_const) fun ε hε ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [(Metric.tendsto_nhds.mp hsqrt_ratio) ε hε] with n hn
      rw [Real.dist_eq] at hn
      have h_empty : {_ω : Ω | ε ≤ |√(Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P]) /
          √(poissonUrnVariance p n) - 1|} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun _ hmem ↦ ?_
        simp only [Set.mem_ofPred_eq] at hmem
        exact not_le_of_gt hn hmem
      rw [eq_comm, h_empty, measureReal_empty]
  rw [show (fun ω' ↦ Z ω' / 1) = Z from funext fun _ ↦ div_one _] at hdiv
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv
    (fun n ↦ (((Measurable.comp measurable_from_top
      (measurable_occupiedCount hX_meas n)).sub_const _).div_const _).aemeasurable)
    fun ε hε ↦ tendsto_const_nhds.congr' ?_
  have hvar_occ := (tendsto_variance_occupiedCount_iff hX_meas hindep hident).mpr hvar
  filter_upwards [hvar_nat.eventually (eventually_gt_atTop 0),
    hvar_occ.eventually (eventually_gt_atTop 0)] with n hvn hvo
  have hset : {ω : Ω | ε ≤ dist
      (((occupiedCount (fun k ↦ X k ω) n : ℝ) -
        ∫ ω', (occupiedCount (fun k ↦ X k ω') n : ℝ) ∂P) /
        √(Var[fun ω' ↦ (occupiedCount (fun k ↦ X k ω') n : ℝ); P]))
      ((((occupiedCount (fun k ↦ X k ω) n : ℝ) -
        ∫ ω', (occupiedCount (fun k ↦ X k ω') n : ℝ) ∂P) / √(poissonUrnVariance p n)) /
        (√(Var[fun ω' ↦ (occupiedCount (fun k ↦ X k ω') n : ℝ); P]) /
          √(poissonUrnVariance p n)))} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
    have hpt : ((occupiedCount (fun k ↦ X k ω) n : ℝ) -
          ∫ ω', (occupiedCount (fun k ↦ X k ω') n : ℝ) ∂P) /
          √(Var[fun ω' ↦ (occupiedCount (fun k ↦ X k ω') n : ℝ); P]) =
        (((occupiedCount (fun k ↦ X k ω) n : ℝ) -
          ∫ ω', (occupiedCount (fun k ↦ X k ω') n : ℝ) ∂P) / √(poissonUrnVariance p n)) /
          (√(Var[fun ω' ↦ (occupiedCount (fun k ↦ X k ω') n : ℝ); P]) /
            √(poissonUrnVariance p n)) := by
      field_simp [(Real.sqrt_pos.mpr hvn).ne', (Real.sqrt_pos.mpr hvo).ne']
      rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hvn).ne']
    rw [Set.mem_ofPred_eq, hpt, dist_self] at hω
    exact hε.not_ge hω
  rw [hset, measureReal_empty]

/-- **Dutko's discrete-time infinite urn central limit theorem and variance equivalence**:
combines the variance divergence equivalence, asymptotic variance ratio `Var[K_n] / σ²(n) → 1`,
and both standardized central limit theorems (using `√(poissonUrnVariance p n)` and `√Var[K_n]`). -/
theorem dutko_infinite_urn_clt {ι Ω Ω' : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    (Tendsto (fun n : ℕ ↦ Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P]) atTop atTop ↔
      Tendsto (poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i}))) atTop atTop) ∧
    (Tendsto (poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i}))) atTop atTop →
      Tendsto (fun n : ℕ ↦ Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P] /
        poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i})) n) atTop (𝓝 1) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ ((occupiedCount (fun k ↦ X k ω) n : ℝ) -
          poissonUrnMean (fun i ↦ P.real (X 0 ⁻¹' {i})) n) /
          √(poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i})) n))
        atTop Z (fun _ ↦ P) P' ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ ((occupiedCount (fun k ↦ X k ω) n : ℝ) -
          ∫ ω', (occupiedCount (fun k ↦ X k ω') n : ℝ) ∂P) /
          √(Var[fun ω' ↦ (occupiedCount (fun k ↦ X k ω') n : ℝ); P]))
        atTop Z (fun _ ↦ P) P') :=
  ⟨tendsto_variance_occupiedCount_iff hX_meas hindep hident, fun hvar ↦
    ⟨tendsto_variance_occupiedCount_div_poissonUrnVariance hX_meas hindep hident hvar,
      tendstoInDistribution_occupiedCount_sub_poissonUrnMean hX_meas hindep hident hvar hZ,
      tendstoInDistribution_occupiedCount_sub_integral hX_meas hindep hident hvar hZ⟩⟩

end DiscreteUrnCLT

/-! ### Active Non-Vacuity Witness (`p k = 1 / ((k + 1) * (k + 2))`) -/

section NonVacuity

private noncomputable def witnessProb (k : ℕ) : ℝ := 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))

private lemma witnessProb_pos (k : ℕ) : 0 < witnessProb k := by dsimp [witnessProb]; positivity

private lemma witnessProb_hasSum : HasSum witnessProb 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (witnessProb_pos k).le)]
  have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.range n, witnessProb k = 1 - 1 / ((n : ℝ) + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; dsimp [witnessProb]; push_cast; field_simp; ring
  simp_rw [hsum_eq]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma tendsto_poissonUrnVariance_witnessProb :
    Tendsto (poissonUrnVariance witnessProb) atTop atTop := by
  let c : ℝ := Real.exp (-4) * (1 - Real.exp (-1 / 6))
  have hc_pos : 0 < c :=
    mul_pos (Real.exp_pos _)
      (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 6 : ℝ) < 0)])
  have hfloor_sqrt : Tendsto (fun t : ℝ ↦ (⌊√t⌋₊ : ℝ) * c) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp tendsto_sqrt_atTop))).atTop_mul_const hc_pos
  refine tendsto_atTop_mono' atTop ?_ hfloor_sqrt
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with t ht
  let m : ℕ := ⌊√t⌋₊
  have hm_ge2 : 2 ≤ m := Nat.le_floor <| by
    calc ((2 : ℕ) : ℝ) = √4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
      _ ≤ √t := Real.sqrt_le_sqrt ht
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm2_le : (m : ℝ) ^ 2 ≤ t :=
    (pow_le_pow_left₀ hm_pos.le (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
      (Real.sq_sqrt (by linarith))
  have ht_le4m2 : t ≤ 4 * (m : ℝ) ^ 2 := by
    have h2 : t < ((m : ℝ) + 1) ^ 2 := by
      calc t = (√t) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ < ((m : ℝ) + 1) ^ 2 :=
          pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (Real.sqrt_nonneg _) (by norm_num)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_trans (by norm_num) hm_ge2
    nlinarith
  have hterm : ∀ k ∈ Finset.Ico m (2 * m),
      c ≤ Real.exp (-witnessProb k * t) * (1 - Real.exp (-witnessProb k * t)) := fun k hk ↦ by
    obtain ⟨hmk, hkm⟩ := Finset.mem_Ico.mp hk
    have hk1 : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ k + 1)
    have hk2 : (m : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : m ≤ k + 2)
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * m)
    have hk2_le : (k : ℝ) + 2 ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ 3 * m)
    have hpk_lo : 1 / 6 ≤ witnessProb k * t := by
      have h1 : 1 / (6 * (m : ℝ) ^ 2) ≤ witnessProb k :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      refine le_trans ?_ (mul_le_mul h1 hm2_le (by positivity) (witnessProb_pos k).le)
      field_simp [hm_pos.ne']; norm_num
    have hpk_hi : witnessProb k * t ≤ 4 := by
      have h1 : witnessProb k ≤ 1 / (m : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [hk1, hk2])
      refine (mul_le_mul h1 ht_le4m2 (by linarith) (by positivity)).trans ?_
      field_simp [hm_pos.ne']; norm_num
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
      (by linarith [Real.exp_le_exp.mpr (by linarith : -witnessProb k * t ≤ -1 / 6)])
      (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 6 : ℝ) < 0)]) (Real.exp_pos _).le
  have hsum_ico : (m : ℝ) * c ≤
      ∑ k ∈ Finset.Ico m (2 * m),
        Real.exp (-witnessProb k * t) * (1 - Real.exp (-witnessProb k * t)) := by
    calc (m : ℝ) * c = ∑ _k ∈ Finset.Ico m (2 * m), c := by
          rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Ico m (2 * m)).card = m by
            rw [Nat.card_Ico]; omega]
      _ ≤ _ := Finset.sum_le_sum hterm
  have ht0 : 0 ≤ t := by linarith
  have hsum_all := (summable_exp_neg_mul_one_sub_exp_neg_mul
    (fun k ↦ (witnessProb_pos k).le) witnessProb_hasSum.summable ht0).sum_le_tsum
    (Finset.Ico m (2 * m)) fun k _ ↦ by
      rw [neg_mul]; exact mul_nonneg (Real.exp_pos _).le
        (one_sub_exp_neg_nonneg (mul_nonneg (witnessProb_pos k).le ht0))
  rw [poissonUrnVariance_def]
  exact hsum_ico.trans hsum_all

/-- Intended-domain non-vacuity witness: on `ι = ℕ` with cell probabilities
`p k = 1 / ((k + 1) * (k + 2))` (`∑' k, p k = 1`), `poissonUrnVariance p t → ∞` as `t → ∞`,
and there exist genuine i.i.d. discrete-time and continuous-time probability spaces satisfying every
hypothesis and conclusion of both the discrete-time and Poissonized infinite urn CLTs. -/
private theorem exists_infinite_urn_clt_witness :
    ∃ (p : ℕ → ℝ), (∀ k, 0 < p k) ∧ HasSum p 1 ∧ Tendsto (poissonUrnVariance p) atTop atTop ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℕ),
        (∀ m, Measurable (X m)) ∧ iIndepFun X P ∧ (∀ m, IdentDistrib (X m) (X 0) P P) ∧
        (∀ k, P.real (X 0 ⁻¹' {k}) = p k) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ ((occupiedCount (fun m ↦ X m ω) n : ℝ) -
            ∫ ω', (occupiedCount (fun m ↦ X m ω') n : ℝ) ∂P) /
            √(Var[fun ω' ↦ (occupiedCount (fun m ↦ X m ω') n : ℝ); P]))
          atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) ∧
      (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
        (τ : ℕ → Ω' → ℝ),
        (∀ k, Measurable (τ k)) ∧ iIndepFun τ Q ∧ (∀ k, HasLaw (τ k) (expMeasure (p k)) Q) ∧
        TendstoInDistribution
          (fun (t : ℝ) ω ↦ (({k : ℕ | τ k ω ≤ t}.ncard : ℝ) - poissonUrnMean p t) /
            √(poissonUrnVariance p t))
          atTop (id : ℝ → ℝ) (fun _ ↦ Q) (gaussianReal 0 1)) := by
  refine ⟨witnessProb, witnessProb_pos, witnessProb_hasSum,
    tendsto_poissonUrnVariance_witnessProb, ?_, ?_⟩
  · let ν : Measure ℕ :=
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (witnessProb k) • Measure.dirac k
    have hν : IsProbabilityMeasure ν :=
      witnessProb_hasSum.isProbabilityMeasure_sum_dirac (fun k ↦ (witnessProb_pos k).le)
    obtain ⟨Ω, mΩ, P, X, hX_meas, hX_law, hX_indep, hP⟩ := exists_iid ℕ ν
    have hX_ident : ∀ m, IdentDistrib (X m) (X 0) P P := fun m ↦ (hX_law m).identDistrib (hX_law 0)
    have hX_prob : ∀ k, P.real (X 0 ⁻¹' {k}) = witnessProb k := fun k ↦ by
      rw [← map_measureReal_apply (hX_meas 0) (measurableSet_singleton k), (hX_law 0).map_eq,
        measureReal_def, Measure.sum_smul_dirac_singleton,
        ENNReal.toReal_ofReal (witnessProb_pos k).le]
    exact ⟨Ω, mΩ, P, hP, X, hX_meas, hX_indep, hX_ident, hX_prob,
      tendstoInDistribution_occupiedCount_sub_integral hX_meas hX_indep hX_ident
        (by simpa only [hX_prob] using tendsto_poissonUrnVariance_witnessProb) HasLaw.id⟩
  · have h_exp : ∀ k, IsProbabilityMeasure (expMeasure (witnessProb k)) :=
      fun k ↦ isProbabilityMeasure_expMeasure (witnessProb_pos k)
    obtain ⟨Ω', mΩ', Q, τ, hτ_meas, hτ_law, hτ_indep, hQ⟩ :=
      exists_hasLaw_indepFun (fun _ : ℕ ↦ ℝ) (fun k ↦ expMeasure (witnessProb k))
    exact ⟨Ω', mΩ', Q, hQ, τ, hτ_meas, hτ_indep, hτ_law,
      tendstoInDistribution_ncard_hasLaw_expMeasure_le witnessProb_pos witnessProb_hasSum.summable
        hτ_meas hτ_indep hτ_law tendsto_poissonUrnVariance_witnessProb HasLaw.id⟩

end NonVacuity

end PaperLib.ProbabilityTheory
