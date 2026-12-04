module

public import PaperLib.Probability.SteinMethod.ExchangeablePair.NormalBound
public import PaperLib.Statistics.SurveySampling.HorvitzThompson
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Finite-Population Central Limit Theorems via Stein's Exchangeable-Pair Method

Quantitative $1$-Wasserstein Berry–Esseen normal approximation bounds and Hájek–Erdős–Rényi–Li–Ding
finite-population central limit theorems for simple random sampling without replacement (SRSWOR)
under `ProbabilityTheory.uniformSubsetMeasure`, proved via Charles Stein's single-element swap
exchangeable pair.

## Main declarations

* `ProbabilityTheory.integral_sum_uniformSubsetMeasure`,
  `ProbabilityTheory.variance_sum_uniformSubsetMeasure`,
  `ProbabilityTheory.inv_card_le_div_variance_sum_uniformSubsetMeasure`: exact SRSWOR sample-sum
  expectation, finite-population variance, and population-size lower bound.
* `ProbabilityTheory.SRSWORSwap`, `ProbabilityTheory.SRSWORSwap.equivProd`,
  `ProbabilityTheory.SRSWORSwap.sampleMeasurableSpace`, `ProbabilityTheory.SRSWORSwap.swap`,
  `ProbabilityTheory.srsworSwapSet`, `ProbabilityTheory.srsworSwapMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_srsworSwapMeasure`,
  `ProbabilityTheory.map_sample_srsworSwapMeasure`, `ProbabilityTheory.map_swap_srsworSwapMeasure`,
  `ProbabilityTheory.srsworFiberAvg`,
  `ProbabilityTheory.condExp_sampleMeasurableSpace_srsworSwapMeasure`,
  `ProbabilityTheory.isExchangeablePair_srsworSwapMeasure`,
  `ProbabilityTheory.isLinearSteinPair_srsworSwapMeasure`: swap coupling space, involution
  invariance, fiber-average conditional expectation, and $\lambda = N / (n (N - n))$ Stein pair.
* `ProbabilityTheory.srsworQuadVar_eq`, `ProbabilityTheory.one_sub_srsworQuadVar_eq`,
  `ProbabilityTheory.wassersteinEDist_standardized_sum_uniformSubsetMeasure_le`,
  `ProbabilityTheory.wassersteinEDist_standardized_sum_uniformSubsetMeasure_le_of_ratio`,
  `ProbabilityTheory.wassersteinEDist_sum_uniformSubsetMeasure_le`: conditional quadratic-variation
  identity and $1$-Wasserstein bounds for standardized and unstandardized SRSWOR sums.
* `ProbabilityTheory.isProbabilityMeasure_map_uniformSubsetMeasure`,
  `ProbabilityTheory.tendsto_probabilityMeasure_of_tendsto_wassersteinEDist_one`,
  `ProbabilityTheory.tendsto_wassersteinEDist_standardized_sum_uniformSubsetMeasure`,
  `ProbabilityTheory.tendsto_probabilityMeasure_standardized_sum_uniformSubsetMeasure`,
  `ProbabilityTheory.tendstoInDistribution_standardized_sum_uniformSubsetMeasure`,
  `ProbabilityTheory.tendsto_wassersteinEDist_sum_uniformSubsetMeasure_of_variance_tendsto_one`,
  `ProbabilityTheory.tendsto_probabilityMeasure_sum_uniformSubsetMeasure_of_variance_tendsto_one`,
  `ProbabilityTheory.tendstoInDistribution_sum_uniformSubsetMeasure_of_variance_tendsto_one`,
  `ProbabilityTheory.tendsto_probabilityMeasure_sum_uniformSubsetMeasure_of_sum_eq_zero`,
  `ProbabilityTheory.tendstoInDistribution_sum_uniformSubsetMeasure_of_sum_eq_zero`,
  `ProbabilityTheory.exists_srswor_clt_witness`: standardized and unstandardized unit-variance
  SRSWOR CLTs and concrete balanced finite-population witness sequence.
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Exact Expectation and Variance of SRSWOR Sample Sums -/

section SRSWORMoments

private lemma sum_eq_div_mul_horvitzThompsonEst_uniformSubsetMeasure {U : Type*} [Fintype U]
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U) (f : U → ℝ) (S : Finset U) :
    ∑ i ∈ S, f i =
      ((n : ℝ) / (Fintype.card U : ℝ)) *
        horvitzThompsonEst (uniformSubsetMeasure U n) id f S := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [horvitzThompsonEst_def]
  dsimp only [id_eq]
  have hterm : ∀ i ∈ S, (inclusionProb (uniformSubsetMeasure U n) id i)⁻¹ * f i =
      ((Fintype.card U : ℝ) / (n : ℝ)) * f i := fun i _ ↦ by
    rw [inclusionProb_uniformSubsetMeasure hn1 hnN i, inv_div]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc]
  field_simp [hn_ne, hN_ne]

/-- Under uniform without-replacement `n`-subset sampling (`1 ≤ n ≤ Fintype.card U`), the sample
sum `∑ i ∈ S, f i` has expectation `(n / Fintype.card U) * ∑ u, f u`. -/
theorem integral_sum_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U) (f : U → ℝ) :
    ∫ S, (∑ i ∈ S, f i) ∂(uniformSubsetMeasure U n) =
      ((n : ℝ) / (Fintype.card U : ℝ)) * ∑ u : U, f u := by
  have _ : IsProbabilityMeasure (uniformSubsetMeasure U n) :=
    isProbabilityMeasure_uniformSubsetMeasure hnN
  have hS_meas : ∀ ℓ : U, MeasurableSet {S : Finset U | ℓ ∈ id S} := measurableSet_mem_finset
  have hπ : ∀ ℓ : U, f ℓ ≠ 0 → 0 < inclusionProb (uniformSubsetMeasure U n) id ℓ := fun ℓ _ ↦ by
    rw [inclusionProb_uniformSubsetMeasure hn1 hnN ℓ]
    exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hfun := funext (sum_eq_div_mul_horvitzThompsonEst_uniformSubsetMeasure hn1 hnN f)
  rw [hfun, integral_const_mul, integral_horvitzThompsonEst hS_meas hπ]

private lemma card_mul_sum_sub_mean_sq_eq {U : Type*} [Fintype U] (f : U → ℝ) :
    (Fintype.card U : ℝ) * ∑ u : U, (f u - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, f j) ^ 2 =
      (Fintype.card U : ℝ) * ∑ u : U, f u ^ 2 - (∑ u : U, f u) ^ 2 := by
  by_cases hN0 : Fintype.card U = 0
  · have : IsEmpty U := Fintype.card_eq_zero_iff.mp hN0; simp
  · have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    set μ_U : ℝ := (Fintype.card U : ℝ)⁻¹ * ∑ j : U, f j
    have hsum_f : ∑ u : U, f u = (Fintype.card U : ℝ) * μ_U := by
      dsimp only [μ_U]; field_simp [hN_ne]
    have hexp : ∑ u : U, (f u - μ_U) ^ 2 =
        (∑ u : U, f u ^ 2) - 2 * μ_U * (∑ u : U, f u) + (Fintype.card U : ℝ) * μ_U ^ 2 := by
      rw [Finset.sum_congr rfl fun u _ ↦
          (by ring : (f u - μ_U) ^ 2 = (f u ^ 2 - 2 * μ_U * f u) + μ_U ^ 2),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    rw [hexp, hsum_f]; ring

/-- **Exact finite-population variance of SRSWOR sample sums**: for `2 ≤ Fintype.card U` and
`1 ≤ n ≤ Fintype.card U`, the variance of `S ↦ ∑ i ∈ S, f i` under `uniformSubsetMeasure U n` is
`((n * (N - n)) / (N * (N - 1))) * ∑ u, (f u - μ_U) ^ 2` where `N = Fintype.card U` and
`μ_U = N⁻¹ * ∑ j, f j`. -/
theorem variance_sum_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U) (f : U → ℝ) :
    Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n] =
      ((n : ℝ) * ((Fintype.card U : ℝ) - n) /
        ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1))) *
        ∑ u : U, (f u - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, f j) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
    linarith
  rw [funext (sum_eq_div_mul_horvitzThompsonEst_uniformSubsetMeasure hn1 hnN f),
    variance_const_mul, variance_horvitzThompsonEst_uniformSubsetMeasure hU hn1 hnN f,
    ← card_mul_sum_sub_mean_sq_eq f]
  field_simp [hn_ne, hN_ne, hN1_ne]

/-- Under `1 ≤ n < Fintype.card U`, positive SRSWOR sum variance `0 < σ ^ 2`, and centered
supremum bound `∀ u, |f u - μ_U| ≤ M`, one has `0 < M` and `1 / N ≤ (M / σ) ^ 2`. -/
theorem inv_card_le_div_variance_sum_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    {f : U → ℝ} {M : ℝ} (hn1 : 1 ≤ n) (hnN : n < Fintype.card U)
    (hvar : 0 < Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n])
    (hM : ∀ u : U, |f u - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, f j| ≤ M) :
    0 < M ∧
      1 / (Fintype.card U : ℝ) ≤
        (M / Real.sqrt (Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n])) ^ 2 := by
  have hU2 : 2 ≤ Fintype.card U := by omega
  set N : ℕ := Fintype.card U
  set μ_U : ℝ := (N : ℝ)⁻¹ * ∑ j : U, f j
  set σ : ℝ := Real.sqrt (Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n])
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnN_real : (n : ℝ) ≤ (N : ℝ) - 1 := by
    have hr : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (hnN : n + 1 ≤ N)
    linarith
  have hcoef_le : (n : ℝ) * ((N : ℝ) - n) / ((N : ℝ) * ((N : ℝ) - 1)) ≤ 1 := by
    rw [div_le_one (by nlinarith)]; nlinarith
  obtain ⟨u₀⟩ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM u₀)
  have hsum_le : ∑ u : U, (f u - μ_U) ^ 2 ≤ (N : ℝ) * M ^ 2 := by
    calc ∑ u : U, (f u - μ_U) ^ 2
        ≤ ∑ _u : U, M ^ 2 := Finset.sum_le_sum fun u _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM u) 2
      _ = (N : ℝ) * M ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hvar_le : σ ^ 2 ≤ (N : ℝ) * M ^ 2 := by
    rw [Real.sq_sqrt hvar.le, variance_sum_uniformSubsetMeasure hU2 hn1 hnN.le f]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcoef_le).trans hsum_le
  have hM_pos : 0 < M := by
    by_contra hnot
    rw [le_antisymm (not_lt.mp hnot) hM_nn] at hvar_le
    nlinarith [sq_pos_of_pos hσ_pos]
  refine ⟨hM_pos, ?_⟩
  rw [div_pow, div_le_div_iff₀ hN_pos (sq_pos_of_pos hσ_pos), one_mul]
  linarith

end SRSWORMoments

/-! ### 2. Swap-Coupling Exchangeable Stein Pair -/

section SRSWORSteinPair

/-- Ordered swap configuration `(S, i, j)` for simple random sampling without replacement from a
universe `U`, consisting of a subset `sample : Finset U`, an outgoing unit `outUnit : U`, and an
incoming unit `inUnit : U`. -/
@[ext]
structure SRSWORSwap (U : Type*) where
  /-- Current sampled subset `S ⊆ U`. -/
  sample : Finset U
  /-- Outgoing sampled unit `i` to be removed from `sample`. -/
  outUnit : U
  /-- Incoming unsampled unit `j` to be inserted into `sample`. -/
  inUnit : U

/-- Discrete measurable space `⊤` on `ProbabilityTheory.SRSWORSwap U`, requiring no measurable
space structure on `U`. -/
instance SRSWORSwap.instMeasurableSpace (U : Type*) : MeasurableSpace (SRSWORSwap U) := ⊤

/-- Every subset of `ProbabilityTheory.SRSWORSwap U` is measurable under its discrete σ-algebra. -/
instance SRSWORSwap.instDiscreteMeasurableSpace (U : Type*) :
    DiscreteMeasurableSpace (SRSWORSwap U) := ⟨fun _ ↦ trivial⟩

/-- Canonical equivalence between `ProbabilityTheory.SRSWORSwap U` and `Finset U × U × U`. -/
def SRSWORSwap.equivProd (U : Type*) : SRSWORSwap U ≃ Finset U × U × U where
  toFun x := (x.sample, x.outUnit, x.inUnit)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem SRSWORSwap.equivProd_apply {U : Type*} (x : SRSWORSwap U) :
    SRSWORSwap.equivProd U x = (x.sample, x.outUnit, x.inUnit) := rfl

@[simp, grind =]
theorem SRSWORSwap.equivProd_symm_apply {U : Type*} (p : Finset U × U × U) :
    (SRSWORSwap.equivProd U).symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- Decidable equality on `ProbabilityTheory.SRSWORSwap U` inherited from `U`. -/
instance SRSWORSwap.instDecidableEq (U : Type*) [DecidableEq U] : DecidableEq (SRSWORSwap U) :=
  Equiv.decidableEq (SRSWORSwap.equivProd U)

/-- Finiteness of `ProbabilityTheory.SRSWORSwap U` over any finite universe `U`. -/
instance SRSWORSwap.instFinite (U : Type*) [Finite U] : Finite (SRSWORSwap U) :=
  Finite.of_equiv (Finset U × U × U) (SRSWORSwap.equivProd U).symm

/-- `Fintype` instance on `ProbabilityTheory.SRSWORSwap U` over a finite universe `U`. -/
noncomputable instance SRSWORSwap.instFintype (U : Type*) [Fintype U] : Fintype (SRSWORSwap U) :=
  Fintype.ofEquiv (Finset U × U × U) (SRSWORSwap.equivProd U).symm

/-- Sub-σ-algebra on `ProbabilityTheory.SRSWORSwap U` generated by `SRSWORSwap.sample`. -/
@[instance_reducible]
def SRSWORSwap.sampleMeasurableSpace (U : Type*) : MeasurableSpace (SRSWORSwap U) :=
  MeasurableSpace.comap SRSWORSwap.sample ⊤

/-- Definitional unfolding of `ProbabilityTheory.SRSWORSwap.sampleMeasurableSpace`. -/
theorem SRSWORSwap.sampleMeasurableSpace_def (U : Type*) :
    SRSWORSwap.sampleMeasurableSpace U = MeasurableSpace.comap SRSWORSwap.sample ⊤ := rfl

/-- `SRSWORSwap.sampleMeasurableSpace U` is a sub-σ-algebra of the ambient discrete σ-algebra. -/
theorem SRSWORSwap.sampleMeasurableSpace_le (U : Type*) :
    SRSWORSwap.sampleMeasurableSpace U ≤ SRSWORSwap.instMeasurableSpace U :=
  fun _ _ ↦ trivial

/-- Single-element swap map sending `(S, i, j)` to `(insert j (S.erase i), j, i)`. -/
noncomputable def SRSWORSwap.swap {U : Type*} (x : SRSWORSwap U) : SRSWORSwap U :=
  let _ := Classical.decEq U
  ⟨insert x.inUnit (x.sample.erase x.outUnit), x.inUnit, x.outUnit⟩

/-- Definitional unfolding of `ProbabilityTheory.SRSWORSwap.swap`. -/
theorem SRSWORSwap.swap_def {U : Type*} (x : SRSWORSwap U) :
    x.swap = (let _ := Classical.decEq U;
      ⟨insert x.inUnit (x.sample.erase x.outUnit), x.inUnit, x.outUnit⟩) := rfl

@[simp, grind =]
theorem SRSWORSwap.swap_outUnit {U : Type*} (x : SRSWORSwap U) :
    x.swap.outUnit = x.inUnit := rfl

@[simp, grind =]
theorem SRSWORSwap.swap_inUnit {U : Type*} (x : SRSWORSwap U) :
    x.swap.inUnit = x.outUnit := rfl

@[simp, grind =]
theorem SRSWORSwap.swap_sample {U : Type*} [DecidableEq U] (x : SRSWORSwap U) :
    x.swap.sample = insert x.inUnit (x.sample.erase x.outUnit) := by
  ext u; rw [swap_def]; simp

/-- Valid SRSWOR swap configurations of sample size `n`: triples `(S, i, j)` with
`S ∈ Finset.univ.powersetCard n`, `i ∈ S`, and `j ∉ S`. -/
def srsworSwapSet (U : Type*) [Fintype U] (n : ℕ) : Set (SRSWORSwap U) :=
  {x | x.sample ∈ (Finset.univ : Finset U).powersetCard n ∧ x.outUnit ∈ x.sample ∧
    x.inUnit ∉ x.sample}

/-- Definitional unfolding of `ProbabilityTheory.srsworSwapSet`. -/
theorem srsworSwapSet_def (U : Type*) [Fintype U] (n : ℕ) :
    srsworSwapSet U n =
      {x | x.sample ∈ (Finset.univ : Finset U).powersetCard n ∧ x.outUnit ∈ x.sample ∧
        x.inUnit ∉ x.sample} := rfl

@[simp, grind =]
theorem mem_srsworSwapSet {U : Type*} [Fintype U] {n : ℕ} {x : SRSWORSwap U} :
    x ∈ srsworSwapSet U n ↔
      x.sample ∈ (Finset.univ : Finset U).powersetCard n ∧ x.outUnit ∈ x.sample ∧
        x.inUnit ∉ x.sample := Iff.rfl

/-- Uniform probability measure on valid SRSWOR swap triples `srsworSwapSet U n`. -/
noncomputable def srsworSwapMeasure (U : Type*) [Fintype U] (n : ℕ) : Measure (SRSWORSwap U) :=
  uniformOn (srsworSwapSet U n)

/-- Definitional unfolding of `ProbabilityTheory.srsworSwapMeasure`. -/
theorem srsworSwapMeasure_def (U : Type*) [Fintype U] (n : ℕ) :
    srsworSwapMeasure U n = uniformOn (srsworSwapSet U n) := rfl

private lemma card_sdiff_univ_of_card {U : Type*} [Fintype U] [DecidableEq U] {S : Finset U}
    {n : ℕ} (hcard : #S = n) :
    #(Finset.univ \ S) = Fintype.card U - n := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]

private def srsworSwapFiber {U : Type*} [Fintype U] [DecidableEq U] (S : Finset U) :
    Finset (SRSWORSwap U) :=
  S.biUnion fun i ↦ (Finset.univ \ S).image fun j ↦ ⟨S, i, j⟩

private lemma disjoint_image_srsworSwap {U : Type*} [Fintype U] [DecidableEq U] (S : Finset U) :
    (S : Set U).PairwiseDisjoint
      fun i ↦ (Finset.univ \ S).image fun j ↦ (⟨S, i, j⟩ : SRSWORSwap U) := by
  intro i₁ _ i₂ _ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨_, _, h₂⟩ := Finset.mem_image.mp hx₂
  cases h₂; rfl

private lemma mem_srsworSwapFiber {U : Type*} [Fintype U] [DecidableEq U] {S : Finset U}
    {x : SRSWORSwap U} :
    x ∈ srsworSwapFiber S ↔ x.sample = S ∧ x.outUnit ∈ S ∧ x.inUnit ∉ S := by
  simp only [srsworSwapFiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hi, _, hj, h⟩ ↦ h ▸ ⟨rfl, hi, hj⟩,
    fun ⟨hS, hi, hj⟩ ↦ ⟨x.outUnit, hS ▸ hi, x.inUnit, hS ▸ hj, by cases x; cases hS; rfl⟩⟩

private lemma card_srsworSwapFiber {U : Type*} [Fintype U] [DecidableEq U] {S : Finset U}
    {n : ℕ} (hcard : #S = n) :
    #(srsworSwapFiber S) = n * (Fintype.card U - n) := by
  rw [srsworSwapFiber, Finset.card_biUnion (disjoint_image_srsworSwap S)]
  have himg : ∀ i ∈ S,
      #((Finset.univ \ S).image fun j ↦ (⟨S, i, j⟩ : SRSWORSwap U)) = Fintype.card U - n :=
    fun _ _ ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        card_sdiff_univ_of_card hcard]
  rw [Finset.sum_congr rfl himg, Finset.sum_const, hcard, smul_eq_mul]

private lemma sum_srsworSwapFiber {U : Type*} [Fintype U] [DecidableEq U] (S : Finset U)
    (g : SRSWORSwap U → ℝ) :
    ∑ x ∈ srsworSwapFiber S, g x = ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, g ⟨S, i, j⟩ := by
  rw [srsworSwapFiber, Finset.sum_biUnion (disjoint_image_srsworSwap S)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)

private def srsworSwapFinset (U : Type*) [Fintype U] [DecidableEq U] (n : ℕ) :
    Finset (SRSWORSwap U) :=
  ((Finset.univ : Finset U).powersetCard n).biUnion srsworSwapFiber

private lemma mem_srsworSwapFinset {U : Type*} [Fintype U] [DecidableEq U] {n : ℕ}
    {x : SRSWORSwap U} :
    x ∈ srsworSwapFinset U n ↔ x ∈ srsworSwapSet U n := by
  simp only [srsworSwapFinset, Finset.mem_biUnion, mem_srsworSwapFiber, mem_srsworSwapSet]
  exact ⟨fun ⟨_, hS, rfl, hi, hj⟩ ↦ ⟨hS, hi, hj⟩, fun ⟨hS, hi, hj⟩ ↦ ⟨x.sample, hS, rfl, hi, hj⟩⟩

private lemma coe_srsworSwapFinset (U : Type*) [Fintype U] [DecidableEq U] (n : ℕ) :
    (srsworSwapFinset U n : Set (SRSWORSwap U)) = srsworSwapSet U n := by
  ext x; exact mem_srsworSwapFinset

private lemma pairwiseDisjoint_srsworSwapFiber {U : Type*} [Fintype U] [DecidableEq U] (n : ℕ) :
    ((Finset.univ : Finset U).powersetCard n : Set (Finset U)).PairwiseDisjoint
      srsworSwapFiber := by
  intro S₁ _ S₂ _ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rw [← (mem_srsworSwapFiber.mp hx₁).1, (mem_srsworSwapFiber.mp hx₂).1]

private lemma card_srsworSwapFinset (U : Type*) [Fintype U] [DecidableEq U] (n : ℕ) :
    #(srsworSwapFinset U n) =
      Nat.choose (Fintype.card U) n * n * (Fintype.card U - n) := by
  rw [srsworSwapFinset, Finset.card_biUnion (pairwiseDisjoint_srsworSwapFiber n)]
  have hinner : ∀ S ∈ (Finset.univ : Finset U).powersetCard n,
      #(srsworSwapFiber S) = n * (Fintype.card U - n) :=
    fun S hS ↦ card_srsworSwapFiber (Finset.mem_powersetCard.mp hS).2
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    smul_eq_mul, Nat.mul_assoc]

/-- For `1 ≤ n < Fintype.card U`, `srsworSwapMeasure U n` is a probability measure. -/
theorem isProbabilityMeasure_srsworSwapMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < Fintype.card U) :
    IsProbabilityMeasure (srsworSwapMeasure U n) := by
  classical
  rw [srsworSwapMeasure_def, ← coe_srsworSwapFinset]
  refine isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
  rw [Finset.coe_nonempty, ← Finset.card_pos, card_srsworSwapFinset U n]
  have hch : 0 < Nat.choose (Fintype.card U) n := Nat.choose_pos hnN.le
  have hsub : 0 < Fintype.card U - n := Nat.sub_pos_of_lt hnN
  positivity

private lemma swap_mem_srsworSwapSet {U : Type*} [Fintype U] {n : ℕ} {x : SRSWORSwap U}
    (hx : x ∈ srsworSwapSet U n) : x.swap ∈ srsworSwapSet U n := by
  classical
  rcases mem_srsworSwapSet.mp hx with ⟨hS, hout, hin⟩
  have hcardS : #x.sample = n := (Finset.mem_powersetCard.mp hS).2
  have hne : x.inUnit ≠ x.outUnit := fun h ↦ hin (h ▸ hout)
  have hin_erase : x.inUnit ∉ x.sample.erase x.outUnit :=
    fun h ↦ hin (Finset.mem_of_mem_erase h)
  refine mem_srsworSwapSet.mpr ⟨?_, ?_, ?_⟩
  · rw [SRSWORSwap.swap_sample, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hin_erase, Finset.card_erase_of_mem hout,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x.outUnit, hout⟩), hcardS]
  · rw [SRSWORSwap.swap_sample, SRSWORSwap.swap_outUnit]
    exact Finset.mem_insert_self _ _
  · rw [SRSWORSwap.swap_sample, SRSWORSwap.swap_inUnit, Finset.mem_insert]
    push Not
    exact ⟨hne.symm, Finset.notMem_erase _ _⟩

private lemma swap_swap_of_mem_srsworSwapSet {U : Type*} [Fintype U] {n : ℕ} {x : SRSWORSwap U}
    (hx : x ∈ srsworSwapSet U n) : x.swap.swap = x := by
  classical
  rcases mem_srsworSwapSet.mp hx with ⟨_, hout, hin⟩
  have hin_erase : x.inUnit ∉ x.sample.erase x.outUnit :=
    fun h ↦ hin (Finset.mem_of_mem_erase h)
  ext u
  · simp only [SRSWORSwap.swap_sample, SRSWORSwap.swap_inUnit, SRSWORSwap.swap_outUnit]
    rw [Finset.erase_insert hin_erase, Finset.insert_erase hout]
  · rfl
  · rfl

private lemma ae_mem_srsworSwapSet {U : Type*} [Fintype U] (n : ℕ) :
    ∀ᵐ x ∂(srsworSwapMeasure U n), x ∈ srsworSwapSet U n := by
  rw [srsworSwapMeasure_def, ae_iff]
  exact (uniformOn_eq_zero_iff (Set.toFinite _)).mpr (by ext x; simp)

private lemma integral_srsworSwapMeasure {U : Type*} [Fintype U] [DecidableEq U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < Fintype.card U) (g : SRSWORSwap U → ℝ) :
    ∫ x, g x ∂(srsworSwapMeasure U n) =
      ((Nat.choose (Fintype.card U) n * n * (Fintype.card U - n) : ℕ) : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset U).powersetCard n,
          ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, g ⟨S, i, j⟩ := by
  have _ := isProbabilityMeasure_srsworSwapMeasure hn1 hnN
  rw [srsworSwapMeasure_def, ← coe_srsworSwapFinset, integral_fintype Integrable.of_finite]
  set M_card : ℕ := Nat.choose (Fintype.card U) n * n * (Fintype.card U - n)
  have hmass : ∀ x : SRSWORSwap U,
      (uniformOn (srsworSwapFinset U n : Set (SRSWORSwap U))).real {x} =
        if x ∈ srsworSwapFinset U n then (M_card : ℝ)⁻¹ else 0 := fun x ↦ by
    rw [Measure.real,
      show ({x} : Set (SRSWORSwap U)) = (({x} : Finset (SRSWORSwap U)) : Set (SRSWORSwap U))
        by simp,
      uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      card_srsworSwapFinset U n]
    by_cases hx : x ∈ srsworSwapFinset U n
    · rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hx)]
      simp [hx, div_eq_inv_mul, M_card]
    · simp [hx]
  calc ∑ x : SRSWORSwap U,
        (uniformOn (srsworSwapFinset U n : Set (SRSWORSwap U))).real {x} • g x
      = ∑ x : SRSWORSwap U, if x ∈ srsworSwapFinset U n then (M_card : ℝ)⁻¹ * g x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, hmass x]; split_ifs <;> simp
    _ = (M_card : ℝ)⁻¹ * ∑ x ∈ srsworSwapFinset U n, g x := by
        rw [← Finset.sum_filter, Finset.mul_sum]; congr 1; ext x; simp
    _ = (M_card : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset U).powersetCard n,
          ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, g ⟨S, i, j⟩ := by
        congr 1
        rw [srsworSwapFinset, Finset.sum_biUnion (pairwiseDisjoint_srsworSwapFiber n)]
        exact Finset.sum_congr rfl fun S _ ↦ sum_srsworSwapFiber S g

/-- Projecting `srsworSwapMeasure U n` onto `SRSWORSwap.sample` recovers
`uniformSubsetMeasure U n` whenever `1 ≤ n < Fintype.card U`. -/
theorem map_sample_srsworSwapMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < Fintype.card U) :
    (srsworSwapMeasure U n).map SRSWORSwap.sample = uniformSubsetMeasure U n := by
  classical
  refine Measure.ext_of_singleton fun S ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton S),
    srsworSwapMeasure_def, uniformSubsetMeasure_def, ← coe_srsworSwapFinset]
  have hpre : SRSWORSwap.sample ⁻¹' ({S} : Set (Finset U)) =
      (((Finset.univ : Finset (SRSWORSwap U)).filter (fun x ↦ x.sample = S)) :
        Set (SRSWORSwap U)) := by ext x; simp
  have hsing : ({S} : Set (Finset U)) = (({S} : Finset (Finset U)) : Set (Finset U)) := by simp
  rw [hpre, uniformOn_apply_finset, hsing, uniformOn_apply_finset,
    card_srsworSwapFinset U n, Finset.card_powersetCard, Finset.card_univ]
  have hfactor_ne : ((n * (Fintype.card U - n) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos hn1 (Nat.sub_pos_of_lt hnN)).ne'
  by_cases hS : S ∈ (Finset.univ : Finset U).powersetCard n
  · have hinter_T : srsworSwapFinset U n ∩
        (Finset.univ : Finset (SRSWORSwap U)).filter (fun x ↦ x.sample = S) =
        srsworSwapFiber S := by
      ext x
      simp only [Finset.mem_inter, mem_srsworSwapFinset, mem_srsworSwapSet, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_srsworSwapFiber]
      exact ⟨fun ⟨⟨_, hi, hj⟩, hxeq⟩ ↦ ⟨hxeq, hxeq ▸ hi, hxeq ▸ hj⟩,
        fun ⟨hxeq, hi, hj⟩ ↦ ⟨⟨hxeq.symm ▸ hS, hxeq.symm ▸ hi, hxeq.symm ▸ hj⟩, hxeq⟩⟩
    rw [hinter_T, Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hS),
      card_srsworSwapFiber (Finset.mem_powersetCard.mp hS).2, Finset.card_singleton, Nat.cast_one,
      Nat.mul_assoc, Nat.cast_mul ((Fintype.card U).choose n) (n * (Fintype.card U - n))]
    simpa only [one_mul] using
      ENNReal.mul_div_mul_right 1 (((Fintype.card U).choose n : ℕ) : ℝ≥0∞)
        hfactor_ne (ENNReal.natCast_ne_top _)
  · have hinter_T : srsworSwapFinset U n ∩
        (Finset.univ : Finset (SRSWORSwap U)).filter (fun x ↦ x.sample = S) = ∅ := by
      ext x
      simp only [Finset.mem_inter, mem_srsworSwapFinset, mem_srsworSwapSet, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hxS, _, _⟩, rfl⟩; exact hS hxS
    have hinter_S : (Finset.univ : Finset U).powersetCard n ∩ {S} = ∅ :=
      Finset.disjoint_singleton_right.mpr hS |>.eq_bot
    rw [hinter_T, hinter_S]; simp

/-- `SRSWORSwap.swap` preserves `srsworSwapMeasure U n` for every `n : ℕ`. -/
theorem map_swap_srsworSwapMeasure {U : Type*} [Fintype U] (n : ℕ) :
    (srsworSwapMeasure U n).map SRSWORSwap.swap = srsworSwapMeasure U n := by
  classical
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x),
    srsworSwapMeasure_def, ← coe_srsworSwapFinset]
  have hpre : SRSWORSwap.swap ⁻¹' ({x} : Set (SRSWORSwap U)) =
      (((Finset.univ : Finset (SRSWORSwap U)).filter (fun y ↦ y.swap = x)) :
        Set (SRSWORSwap U)) := by ext y; simp
  have hsing : ({x} : Set (SRSWORSwap U)) =
      (({x} : Finset (SRSWORSwap U)) : Set (SRSWORSwap U)) := by simp
  rw [hpre, uniformOn_apply_finset, hsing, uniformOn_apply_finset]
  by_cases hx : x ∈ srsworSwapFinset U n
  · have hx_set : x ∈ srsworSwapSet U n := mem_srsworSwapFinset.mp hx
    have hinter1 : srsworSwapFinset U n ∩
        (Finset.univ : Finset (SRSWORSwap U)).filter (fun y ↦ y.swap = x) = {x.swap} := by
      ext y
      simp only [Finset.mem_inter, mem_srsworSwapFinset, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hy, hyeq⟩ ↦ hyeq ▸ (swap_swap_of_mem_srsworSwapSet hy).symm,
        fun hyeq ↦ hyeq ▸ ⟨swap_mem_srsworSwapSet hx_set, swap_swap_of_mem_srsworSwapSet hx_set⟩⟩
    rw [hinter1, Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hx),
      Finset.card_singleton, Finset.card_singleton]
  · have hx_set : x ∉ srsworSwapSet U n := fun h ↦ hx (mem_srsworSwapFinset.mpr h)
    have hinter1 : srsworSwapFinset U n ∩
        (Finset.univ : Finset (SRSWORSwap U)).filter (fun y ↦ y.swap = x) = ∅ := by
      ext y
      simp only [Finset.mem_inter, mem_srsworSwapFinset, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hy, rfl⟩; exact hx_set (swap_mem_srsworSwapSet hy)
    have hinter2 : srsworSwapFinset U n ∩ {x} = ∅ :=
      Finset.disjoint_singleton_right.mpr hx |>.eq_bot
    rw [hinter1, hinter2]

/-- Fiber average of `g : SRSWORSwap U → ℝ` over outgoing units `i ∈ x.sample` and incoming units
`j ∈ Finset.univ \ x.sample`, normalized by `(n * (Fintype.card U - n))⁻¹`. -/
noncomputable def srsworFiberAvg {U : Type*} [Fintype U] (n : ℕ) (g : SRSWORSwap U → ℝ)
    (x : SRSWORSwap U) : ℝ :=
  let _ := Classical.decEq U
  ((n : ℝ) * ((Fintype.card U : ℝ) - n))⁻¹ *
    ∑ i ∈ x.sample, ∑ j ∈ Finset.univ \ x.sample, g ⟨x.sample, i, j⟩

/-- Definitional unfolding of `ProbabilityTheory.srsworFiberAvg`. -/
theorem srsworFiberAvg_def {U : Type*} [Fintype U] (n : ℕ) (g : SRSWORSwap U → ℝ)
    (x : SRSWORSwap U) :
    srsworFiberAvg n g x =
      (let _ := Classical.decEq U;
        ((n : ℝ) * ((Fintype.card U : ℝ) - n))⁻¹ *
          ∑ i ∈ x.sample, ∑ j ∈ Finset.univ \ x.sample, g ⟨x.sample, i, j⟩) := rfl

@[simp, grind =]
theorem srsworFiberAvg_apply {U : Type*} [Fintype U] [DecidableEq U] (n : ℕ)
    (g : SRSWORSwap U → ℝ) (x : SRSWORSwap U) :
    srsworFiberAvg n g x =
      ((n : ℝ) * ((Fintype.card U : ℝ) - n))⁻¹ *
        ∑ i ∈ x.sample, ∑ j ∈ Finset.univ \ x.sample, g ⟨x.sample, i, j⟩ := by
  rw [srsworFiberAvg_def]; dsimp only; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsdiff : @SDiff.sdiff (Finset U) (@Finset.instSDiff U (Classical.decEq U))
      Finset.univ x.sample = Finset.univ \ x.sample := by ext j; simp
  rw [hsdiff]

private lemma measurable_sampleMeasurableSpace_of_comp {U α : Type*} [MeasurableSpace α]
    (h : Finset U → α) :
    Measurable[SRSWORSwap.sampleMeasurableSpace U] (fun x : SRSWORSwap U ↦ h x.sample) :=
  @Measurable.comp (SRSWORSwap U) (Finset U) α (SRSWORSwap.sampleMeasurableSpace U) ⊤ _ h
    SRSWORSwap.sample (fun _ _ ↦ trivial) (comap_measurable SRSWORSwap.sample)

/-- **Explicit fiber-average conditional expectation**: under `srsworSwapMeasure U n`
(`1 ≤ n < Fintype.card U`), the conditional expectation given `SRSWORSwap.sampleMeasurableSpace U`
coincides almost everywhere with `srsworFiberAvg n g`. -/
theorem condExp_sampleMeasurableSpace_srsworSwapMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < Fintype.card U) (g : SRSWORSwap U → ℝ) :
    (srsworSwapMeasure U n)[g | SRSWORSwap.sampleMeasurableSpace U] =ᵐ[srsworSwapMeasure U n]
      srsworFiberAvg n g := by
  classical
  have _ : IsProbabilityMeasure (srsworSwapMeasure U n) :=
    isProbabilityMeasure_srsworSwapMeasure hn1 hnN
  have hm := SRSWORSwap.sampleMeasurableSpace_le U
  have hfib_meas : Measurable[SRSWORSwap.sampleMeasurableSpace U] (srsworFiberAvg n g) := by
    rw [funext (srsworFiberAvg_apply n g)]
    exact measurable_sampleMeasurableSpace_of_comp
      (fun S : Finset U ↦ ((n : ℝ) * ((Fintype.card U : ℝ) - n))⁻¹ *
        ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, g ⟨S, i, j⟩)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNn_ne : (Fintype.card U : ℝ) - n ≠ 0 := by
    have hr : (n : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hnN
    linarith
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hfib_meas.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨B, -, rfl⟩ := hs
  rw [← integral_indicator (hm _ ⟨B, trivial, rfl⟩),
    ← integral_indicator (hm _ ⟨B, trivial, rfl⟩),
    integral_srsworSwapMeasure hn1 hnN, integral_srsworSwapMeasure hn1 hnN]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  by_cases hSB : S ∈ B
  · have hcardS : #S = n := (Finset.mem_powersetCard.mp hS).2
    have hlhs : ∀ i ∈ S, ∀ j ∈ Finset.univ \ S,
        (SRSWORSwap.sample ⁻¹' B).indicator (srsworFiberAvg n g) ⟨S, i, j⟩ =
          ((n : ℝ) * ((Fintype.card U : ℝ) - n))⁻¹ *
            ∑ i' ∈ S, ∑ j' ∈ Finset.univ \ S, g ⟨S, i', j'⟩ :=
      fun _ _ _ _ ↦ by simp [Set.indicator_of_mem, hSB, srsworFiberAvg_apply]
    have hrhs : ∀ i ∈ S, ∀ j ∈ Finset.univ \ S,
        (SRSWORSwap.sample ⁻¹' B).indicator g ⟨S, i, j⟩ = g ⟨S, i, j⟩ :=
      fun _ _ _ _ ↦ by simp [Set.indicator_of_mem, hSB]
    rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hlhs i hi),
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hrhs i hi)]
    simp only [Finset.sum_const, card_sdiff_univ_of_card hcardS, hcardS, nsmul_eq_mul,
      Nat.cast_sub hnN.le]
    field_simp [hn_ne, hNn_ne]
  · have hlhs : ∀ i ∈ S, ∀ j ∈ Finset.univ \ S,
        (SRSWORSwap.sample ⁻¹' B).indicator (srsworFiberAvg n g) ⟨S, i, j⟩ = 0 :=
      fun _ _ _ _ ↦ by simp [Set.indicator_of_notMem, hSB]
    have hrhs : ∀ i ∈ S, ∀ j ∈ Finset.univ \ S,
        (SRSWORSwap.sample ⁻¹' B).indicator g ⟨S, i, j⟩ = 0 :=
      fun _ _ _ _ ↦ by simp [Set.indicator_of_notMem, hSB]
    rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hlhs i hi),
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hrhs i hi)]

private lemma sum_swap_sub_sum_of_mem_srsworSwapSet {U : Type*} [Fintype U] {n : ℕ}
    (z : U → ℝ) {x : SRSWORSwap U} (hx : x ∈ srsworSwapSet U n) :
    (∑ u ∈ x.swap.sample, z u) - (∑ u ∈ x.sample, z u) = z x.inUnit - z x.outUnit := by
  classical
  rcases mem_srsworSwapSet.mp hx with ⟨_, hout, hin⟩
  rw [SRSWORSwap.swap_sample,
    Finset.sum_insert (fun h ↦ hin (Finset.mem_of_mem_erase h)),
    Finset.sum_erase_eq_sub hout]
  ring

/-- For any function `g : Finset U → ℝ`, `(x ↦ g x.sample, x ↦ g x.swap.sample)` is an
exchangeable pair under `srsworSwapMeasure U n`. -/
theorem isExchangeablePair_srsworSwapMeasure {U : Type*} [Fintype U] (n : ℕ)
    (g : Finset U → ℝ) :
    IsExchangeablePair (srsworSwapMeasure U n)
      (fun x ↦ g x.sample) (fun x ↦ g x.swap.sample) := by
  rw [isExchangeablePair_iff]
  refine ⟨Measurable.of_discrete, Measurable.of_discrete, ?_⟩
  conv_lhs => rw [← map_swap_srsworSwapMeasure n]
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_srsworSwapSet (U := U) n] with x hx
  simp only [Function.comp_apply, swap_swap_of_mem_srsworSwapSet hx]

/-- **SRSWOR Swap Linear Stein Pair**: for `1 ≤ n < Fintype.card U`, any zero-sum function
`z : U → ℝ` (`∑ u, z u = 0`), and any scale `0 < σ`, the pair
`W x = (∑ u ∈ x.sample, z u) / σ` and `W' x = (∑ u ∈ x.swap.sample, z u) / σ` is a
`((Fintype.card U : ℝ) / (n * (Fintype.card U - n)))`-linear Stein exchangeable pair under
`srsworSwapMeasure U n` with respect to `SRSWORSwap.sampleMeasurableSpace U`. -/
theorem isLinearSteinPair_srsworSwapMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < Fintype.card U) {z : U → ℝ} (hz : ∑ u : U, z u = 0)
    {σ : ℝ} (hσ : 0 < σ) :
    IsLinearSteinPair (SRSWORSwap.sampleMeasurableSpace U) (srsworSwapMeasure U n)
      ((Fintype.card U : ℝ) / ((n : ℝ) * ((Fintype.card U : ℝ) - n)))
      (fun x ↦ (∑ u ∈ x.sample, z u) / σ)
      (fun x ↦ (∑ u ∈ x.swap.sample, z u) / σ) := by
  classical
  have _ := isProbabilityMeasure_srsworSwapMeasure hn1 hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNn_pos : (0 : ℝ) < (Fintype.card U : ℝ) - n := by
    have hr : (n : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hnN
    linarith
  have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [isLinearSteinPair_iff]
  refine ⟨SRSWORSwap.sampleMeasurableSpace_le U, by positivity,
    measurable_sampleMeasurableSpace_of_comp (fun S ↦ (∑ u ∈ S, z u) / σ),
    Integrable.of_finite, Integrable.of_finite,
    isExchangeablePair_srsworSwapMeasure n (fun S ↦ (∑ u ∈ S, z u) / σ), ?_⟩
  refine (condExp_sampleMeasurableSpace_srsworSwapMeasure hn1 hnN _).trans ?_
  filter_upwards [ae_mem_srsworSwapSet (U := U) n] with x hx
  rcases mem_srsworSwapSet.mp hx with ⟨hS, -, -⟩
  have hcardS : #x.sample = n := (Finset.mem_powersetCard.mp hS).2
  rw [srsworFiberAvg_apply]
  have hterm : ∀ i ∈ x.sample, ∀ j ∈ Finset.univ \ x.sample,
      ((∑ u ∈ (SRSWORSwap.mk x.sample i j).swap.sample, z u) / σ -
        (∑ u ∈ x.sample, z u) / σ) = (z j - z i) / σ := fun i hi j hj ↦ by
    have hmem : (⟨x.sample, i, j⟩ : SRSWORSwap U) ∈ srsworSwapSet U n :=
      mem_srsworSwapSet.mpr ⟨hS, hi, (Finset.mem_sdiff.mp hj).2⟩
    rw [← sub_div, sum_swap_sub_sum_of_mem_srsworSwapSet z hmem]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hterm i hi)]
  have hsdiff_sum : ∑ j ∈ Finset.univ \ x.sample, z j = -∑ i ∈ x.sample, z i := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ x.sample), hz, zero_sub]
  have hdbl : ∑ i ∈ x.sample, ∑ j ∈ Finset.univ \ x.sample, (z j - z i) / σ =
      (-(Fintype.card U : ℝ) * ∑ i ∈ x.sample, z i) / σ := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, hcardS, card_sdiff_univ_of_card hcardS,
      nsmul_eq_mul, Nat.cast_sub hnN.le, hsdiff_sum, ← Finset.mul_sum]
    ring
  rw [hdbl]
  field_simp [hn_pos.ne', hNn_pos.ne', hσ.ne']

end SRSWORSteinPair

/-! ### 3. Quantitative $1$-Wasserstein Berry–Esseen Bounds -/

section SRSWORWassersteinBounds

/-- **Exact conditional quadratic-variation identity for the SRSWOR swap Stein pair**: on
`srsworSwapSet U n` (`1 ≤ n < Fintype.card U`), for `∑ u, z u = 0` and `0 < σ`, the rescaled
fiber average `(1 / (2 * lam)) * srsworFiberAvg n (fun y ↦ (W' y - W y) ^ 2) x` decomposes into a
constant population sum, a linear sample sum of `z ^ 2`, and `(1 / N) * W x ^ 2`. -/
theorem srsworQuadVar_eq {U : Type*} [Fintype U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < Fintype.card U) {z : U → ℝ} (hz : ∑ u : U, z u = 0)
    {σ : ℝ} (hσ : 0 < σ) {x : SRSWORSwap U} (hx : x ∈ srsworSwapSet U n) :
    let N : ℝ := Fintype.card U
    let lam : ℝ := N / ((n : ℝ) * (N - n))
    let W : SRSWORSwap U → ℝ := fun y ↦ (∑ u ∈ y.sample, z u) / σ
    let W' : SRSWORSwap U → ℝ := fun y ↦ (∑ u ∈ y.swap.sample, z u) / σ
    (1 / (2 * lam)) * srsworFiberAvg n (fun y ↦ (W' y - W y) ^ 2) x =
      ((n : ℝ) / (2 * N * σ ^ 2)) * (∑ u : U, z u ^ 2) +
        ((N - 2 * (n : ℝ)) / (2 * N * σ ^ 2)) * (∑ i ∈ x.sample, z i ^ 2) +
        (1 / N) * (W x) ^ 2 := by
  classical
  intro N lam W W'
  dsimp only [N, lam, W, W']
  rcases mem_srsworSwapSet.mp hx with ⟨hS, -, -⟩
  have hcardS : #x.sample = n := (Finset.mem_powersetCard.mp hS).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNn_pos : (0 : ℝ) < (Fintype.card U : ℝ) - n := by
    have hr : (n : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hnN
    linarith
  have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [srsworFiberAvg_apply]
  have hterm : ∀ i ∈ x.sample, ∀ j ∈ Finset.univ \ x.sample,
      ((∑ u ∈ (SRSWORSwap.mk x.sample i j).swap.sample, z u) / σ -
        (∑ u ∈ x.sample, z u) / σ) ^ 2 = (z j - z i) ^ 2 / σ ^ 2 := fun i hi j hj ↦ by
    have hmem : (⟨x.sample, i, j⟩ : SRSWORSwap U) ∈ srsworSwapSet U n :=
      mem_srsworSwapSet.mpr ⟨hS, hi, (Finset.mem_sdiff.mp hj).2⟩
    rw [← sub_div, sum_swap_sub_sum_of_mem_srsworSwapSet z hmem, div_pow]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hterm i hi)]
  have hsdiff_z : ∑ j ∈ Finset.univ \ x.sample, z j = -∑ i ∈ x.sample, z i := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ x.sample), hz, zero_sub]
  have hsdiff_z2 : ∑ j ∈ Finset.univ \ x.sample, z j ^ 2 =
      (∑ u : U, z u ^ 2) - ∑ i ∈ x.sample, z i ^ 2 :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ x.sample)
  have hdbl : ∑ i ∈ x.sample, ∑ j ∈ Finset.univ \ x.sample, (z j - z i) ^ 2 =
      (n : ℝ) * (∑ u : U, z u ^ 2) +
        ((Fintype.card U : ℝ) - 2 * (n : ℝ)) * (∑ i ∈ x.sample, z i ^ 2) +
        2 * (∑ i ∈ x.sample, z i) ^ 2 := by
    have hexp : ∀ i ∈ x.sample, ∑ j ∈ Finset.univ \ x.sample, (z j - z i) ^ 2 =
        (∑ j ∈ Finset.univ \ x.sample, z j ^ 2) + ((Fintype.card U : ℝ) - n) * z i ^ 2 -
          2 * z i * (∑ j ∈ Finset.univ \ x.sample, z j) := fun i _ ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦
          (by ring : (z j - z i) ^ 2 = (z j ^ 2 + z i ^ 2) - 2 * z i * z j),
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        card_sdiff_univ_of_card hcardS, nsmul_eq_mul, Nat.cast_sub hnN.le, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, hcardS, nsmul_eq_mul, ← Finset.mul_sum, hsdiff_z2, hsdiff_z]
    have hmul_sum : ∑ i ∈ x.sample, 2 * z i * (-∑ k ∈ x.sample, z k) =
        -2 * (∑ i ∈ x.sample, z i) ^ 2 := by
      rw [show (∑ i ∈ x.sample, 2 * z i * (-∑ k ∈ x.sample, z k)) =
          (-2 * ∑ k ∈ x.sample, z k) * ∑ i ∈ x.sample, z i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      ring
    rw [hmul_sum]; ring
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hdbl]
  field_simp [hn_pos.ne', hNn_pos.ne', hN_pos.ne', hσ.ne']

/-- **Centered quadratic-variation defect identity**: when `σ ^ 2` equals the SRSWOR sum variance
`((n * (N - n)) / (N * (N - 1))) * ∑ u, z u ^ 2`, the defect `1 - V x` on `srsworSwapSet U n`
equals `-((N - 2 * n) / (2 * N * σ ^ 2)) * (∑ i ∈ x.sample, z i ^ 2 - (n / N) * ∑ u, z u ^ 2) +
(1 / N) * (1 - W x ^ 2)`. -/
theorem one_sub_srsworQuadVar_eq {U : Type*} [Fintype U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < Fintype.card U) {z : U → ℝ} (hz : ∑ u : U, z u = 0)
    {σ : ℝ} (hσ : 0 < σ)
    (hσ_sq : σ ^ 2 = ((n : ℝ) * ((Fintype.card U : ℝ) - n) /
      ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1))) * ∑ u : U, z u ^ 2)
    {x : SRSWORSwap U} (hx : x ∈ srsworSwapSet U n) :
    let N : ℝ := Fintype.card U
    let lam : ℝ := N / ((n : ℝ) * (N - n))
    let W : SRSWORSwap U → ℝ := fun y ↦ (∑ u ∈ y.sample, z u) / σ
    let W' : SRSWORSwap U → ℝ := fun y ↦ (∑ u ∈ y.swap.sample, z u) / σ
    1 - (1 / (2 * lam)) * srsworFiberAvg n (fun y ↦ (W' y - W y) ^ 2) x =
      -((N - 2 * (n : ℝ)) / (2 * N * σ ^ 2)) *
        ((∑ i ∈ x.sample, z i ^ 2) - ((n : ℝ) / N) * ∑ u : U, z u ^ 2) +
        (1 / N) * (1 - (W x) ^ 2) := by
  have hqv := srsworQuadVar_eq hn1 hnN hz hσ hx
  dsimp only at hqv
  intro N lam W W'
  dsimp only [N, lam, W, W']
  rw [hqv]
  have hU2 : 2 ≤ Fintype.card U := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNn_ne : (Fintype.card U : ℝ) - (n : ℝ) ≠ 0 := by
    have hr : (n : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hnN
    linarith
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have hr : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU2
    linarith
  have hsum_z2 : ∑ u : U, z u ^ 2 =
      ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) /
        ((n : ℝ) * ((Fintype.card U : ℝ) - n))) * σ ^ 2 := by
    rw [hσ_sq]; field_simp [hn_ne, hNn_ne, hN_ne, hN1_ne]
  rw [hsum_z2]
  field_simp [hn_ne, hNn_ne, hN_ne, hσ.ne']
  ring

private lemma integral_abs_sub_integral_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY2 : MemLp Y 2 μ) :
    ∫ ω, |Y ω - ∫ y, Y y ∂μ| ∂μ ≤ Real.sqrt (Var[Y; μ]) := by
  set m := ∫ y, Y y ∂μ
  set s := Real.sqrt (Var[Y; μ])
  have hint_abs : Integrable (fun ω ↦ |Y ω - m|) μ :=
    ((hY2.integrable one_le_two).sub (integrable_const m)).abs
  have hint_sq : Integrable (fun ω ↦ (Y ω - m) ^ 2) μ :=
    (hY2.sub (memLp_const m)).integrable_sq
  have hvar : Var[Y; μ] = ∫ ω, (Y ω - m) ^ 2 ∂μ := variance_eq_integral hY2.aemeasurable
  by_cases hs0 : s = 0
  · have hae := ae_eq_integral_of_variance_eq_zero hY2
      ((Real.sqrt_eq_zero (variance_nonneg Y μ)).mp hs0)
    have hzero : ∫ ω, |Y ω - m| ∂μ = 0 :=
      (integral_congr_ae
        (hae.mono fun ω hω ↦ by dsimp only [m]; rw [hω, sub_self, abs_zero])).trans
        (integral_zero Ω ℝ)
    linarith [Real.sqrt_nonneg (Var[Y; μ])]
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    have hs_sq : s ^ 2 = Var[Y; μ] := Real.sq_sqrt (variance_nonneg Y μ)
    have hpt (ω : Ω) : |Y ω - m| ≤ (s ^ 2 + (Y ω - m) ^ 2) / (2 * s) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_abs (Y ω - m), sq_nonneg (|Y ω - m| - s)]
    calc ∫ ω, |Y ω - m| ∂μ
        ≤ ∫ ω, (s ^ 2 + (Y ω - m) ^ 2) / (2 * s) ∂μ :=
          integral_mono hint_abs
            (((integrable_const (s ^ 2)).add hint_sq).div_const (2 * s)) hpt
      _ = (s ^ 2 + Var[Y; μ]) / (2 * s) := by
          rw [integral_div, integral_add (integrable_const _) hint_sq, integral_const, hvar]
          simp [probReal_univ]
      _ = s := by rw [← hs_sq]; field_simp [hs_pos.ne']; ring

private lemma integral_standardized_sq_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    {f : U → ℝ} (hn1 : 1 ≤ n) (hnN : n < Fintype.card U)
    (hvar : 0 < Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n]) :
    let μ_U := (Fintype.card U : ℝ)⁻¹ * ∑ u : U, f u
    let σ := Real.sqrt (Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n])
    ∫ S, (((∑ i ∈ S, f i) - (n : ℝ) * μ_U) / σ) ^ 2 ∂(uniformSubsetMeasure U n) = 1 := by
  intro μ_U σ
  have _ : IsProbabilityMeasure (uniformSubsetMeasure U n) :=
    isProbabilityMeasure_uniformSubsetMeasure hnN.le
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hmean : ∫ S, (∑ i ∈ S, f i) ∂(uniformSubsetMeasure U n) = (n : ℝ) * μ_U := by
    rw [integral_sum_uniformSubsetMeasure hn1 hnN.le f]; dsimp only [μ_U]; ring
  have hvar_eq : Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n] =
      ∫ S, ((∑ i ∈ S, f i) - (n : ℝ) * μ_U) ^ 2 ∂(uniformSubsetMeasure U n) := by
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hmean]
  simp_rw [div_pow]
  rw [integral_div, ← hvar_eq, ← Real.sq_sqrt hvar.le, div_self (sq_pos_of_pos hσ_pos).ne']

/-- **$1$-Wasserstein Berry–Esseen bound for standardized SRSWOR sums**: for
`1 ≤ n < Fintype.card U`, positive SRSWOR sum variance `0 < σ ^ 2`, and centered bound
`∀ u, |f u - μ_U| ≤ M`, the $1$-Wasserstein distance between the standardized sample sum
`((∑ i ∈ S, f i) - n * μ_U) / σ` under `uniformSubsetMeasure U n` and `gaussianReal 0 1` is at most
`(5 / 2) * (M / σ) + 2 / Fintype.card U`. -/
theorem wassersteinEDist_standardized_sum_uniformSubsetMeasure_le {U : Type*} [Fintype U] {n : ℕ}
    {f : U → ℝ} {M : ℝ} (hn1 : 1 ≤ n) (hnN : n < Fintype.card U)
    (hvar : 0 < Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n])
    (hM : ∀ u : U, |f u - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, f j| ≤ M) :
    let μ_U := (Fintype.card U : ℝ)⁻¹ * ∑ u : U, f u
    let σ := Real.sqrt (Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n])
    TauCeti.wassersteinEDist 1
        ((uniformSubsetMeasure U n).map (fun S ↦ ((∑ i ∈ S, f i) - (n : ℝ) * μ_U) / σ))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal ((5 / 2) * (M / σ) + 2 / (Fintype.card U : ℝ)) := by
  intro μ_U σ
  have hU2 : 2 ≤ Fintype.card U := by omega
  set N : ℕ := Fintype.card U
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hM_pos : 0 < M := (inv_card_le_div_variance_sum_uniformSubsetMeasure hn1 hnN hvar hM).1
  let z : U → ℝ := fun u ↦ f u - μ_U
  have hz_sum : ∑ u : U, z u = 0 := by
    dsimp only [z, μ_U]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, sub_self]
  have hσ_sq : σ ^ 2 =
      ((n : ℝ) * ((N : ℝ) - n) / ((N : ℝ) * ((N : ℝ) - 1))) * ∑ u : U, z u ^ 2 := by
    rw [Real.sq_sqrt hvar.le, variance_sum_uniformSubsetMeasure hU2 hn1 hnN.le f]
  set P := srsworSwapMeasure U n
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_srsworSwapMeasure hn1 hnN
  have _ : IsProbabilityMeasure (uniformSubsetMeasure U n) :=
    isProbabilityMeasure_uniformSubsetMeasure hnN.le
  set lam : ℝ := (N : ℝ) / ((n : ℝ) * ((N : ℝ) - n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNn_pos : (0 : ℝ) < (N : ℝ) - n := by
    have hr : (n : ℝ) < (N : ℝ) := by exact_mod_cast hnN
    linarith
  have hlam_pos : 0 < lam := by positivity
  set W : SRSWORSwap U → ℝ := fun x ↦ (∑ u ∈ x.sample, z u) / σ
  set W' : SRSWORSwap U → ℝ := fun x ↦ (∑ u ∈ x.swap.sample, z u) / σ
  have hstein : IsLinearSteinPair (SRSWORSwap.sampleMeasurableSpace U) P lam W W' :=
    isLinearSteinPair_srsworSwapMeasure hn1 hnN hz_sum hσ_pos
  have hmap_W : P.map W =
      (uniformSubsetMeasure U n).map (fun S ↦ ((∑ i ∈ S, f i) - (n : ℝ) * μ_U) / σ) := by
    have hcomp : P.map W = (P.map SRSWORSwap.sample).map (fun S ↦ (∑ u ∈ S, z u) / σ) :=
      (Measure.map_map (g := fun S : Finset U ↦ (∑ u ∈ S, z u) / σ) (f := SRSWORSwap.sample)
        Measurable.of_discrete Measurable.of_discrete).symm
    rw [hcomp, map_sample_srsworSwapMeasure hn1 hnN]
    refine Measure.map_congr ?_
    have hae_card : ∀ᵐ S ∂(uniformSubsetMeasure U n),
        S ∈ (Finset.univ : Finset U).powersetCard n := by
      rw [uniformSubsetMeasure_def, ae_iff]
      exact (uniformOn_eq_zero_iff (Finset.finite_toSet _)).mpr (by ext S; simp)
    filter_upwards [hae_card] with S hS
    dsimp only [z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
  have hW_sq_one : ∫ x, W x ^ 2 ∂P = 1 := by
    rw [← integral_map Measurable.of_discrete.aemeasurable
        (continuous_pow 2).aestronglyMeasurable,
      hmap_W, integral_map Measurable.of_discrete.aemeasurable
        (continuous_pow 2).aestronglyMeasurable]
    exact integral_standardized_sq_uniformSubsetMeasure hn1 hnN hvar
  have hquad_bound :
      ∫ x, |1 - (1 / (2 * lam)) *
          (P[fun y ↦ (W' y - W y) ^ 2 | SRSWORSwap.sampleMeasurableSpace U]) x| ∂P ≤
        M / (2 * σ) + 2 / (N : ℝ) := by
    have hcond := condExp_sampleMeasurableSpace_srsworSwapMeasure hn1 hnN
      (fun y ↦ (W' y - W y) ^ 2)
    have hint_eq :
        ∫ x, |1 - (1 / (2 * lam)) *
            (P[fun y ↦ (W' y - W y) ^ 2 | SRSWORSwap.sampleMeasurableSpace U]) x| ∂P =
          ∫ x, |1 - (1 / (2 * lam)) * srsworFiberAvg n (fun y ↦ (W' y - W y) ^ 2) x| ∂P :=
      integral_congr_ae (hcond.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [hint_eq]
    have hpt_ae : ∀ᵐ x ∂P,
        |1 - (1 / (2 * lam)) * srsworFiberAvg n (fun y ↦ (W' y - W y) ^ 2) x| ≤
          (1 / (2 * σ ^ 2)) * |(∑ i ∈ x.sample, z i ^ 2) - ((n : ℝ) / N) * ∑ u : U, z u ^ 2| +
            (1 / (N : ℝ)) * (1 + W x ^ 2) := by
      filter_upwards [ae_mem_srsworSwapSet (U := U) n] with x hx
      have hdef := one_sub_srsworQuadVar_eq hn1 hnN hz_sum hσ_pos hσ_sq hx
      dsimp only at hdef
      change |1 - (1 / (2 * lam)) * srsworFiberAvg n (fun y ↦ (W' y - W y) ^ 2) x| ≤ _
      rw [hdef]
      have hcoef_abs : |-(((N : ℝ) - 2 * (n : ℝ)) / (2 * (N : ℝ) * σ ^ 2))| ≤
          1 / (2 * σ ^ 2) := by
        rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) * σ ^ 2)]
        have habs_N : |(N : ℝ) - 2 * (n : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
        exact (div_le_div_of_nonneg_right habs_N (by positivity)).trans_eq
          (by field_simp [hN_ne, hσ_pos.ne'])
      have h1W : |(1 / (N : ℝ)) * (1 - W x ^ 2)| ≤ (1 / (N : ℝ)) * (1 + W x ^ 2) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (N : ℝ))]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (by rw [abs_one, abs_of_nonneg (sq_nonneg _)])) (by positivity)
      refine (abs_add_le _ _).trans (add_le_add ?_ h1W)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hcoef_abs (abs_nonneg _)
    have hint1 : ∫ x, |(∑ i ∈ x.sample, z i ^ 2) - ((n : ℝ) / N) * ∑ u : U, z u ^ 2| ∂P ≤
        M * σ := by
      rw [show ∫ x, |(∑ i ∈ x.sample, z i ^ 2) - ((n : ℝ) / N) * ∑ u : U, z u ^ 2| ∂P =
          ∫ S, |(∑ i ∈ S, z i ^ 2) -
            ∫ S', (∑ i ∈ S', z i ^ 2) ∂(uniformSubsetMeasure U n)|
            ∂(uniformSubsetMeasure U n) by
        rw [integral_sum_uniformSubsetMeasure hn1 hnN.le (fun u ↦ z u ^ 2),
          ← map_sample_srsworSwapMeasure hn1 hnN,
          integral_map Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable]]
      refine (integral_abs_sub_integral_le_sqrt_variance MemLp.of_discrete).trans ?_
      have hvar_z2 : Var[fun S : Finset U ↦ ∑ i ∈ S, z i ^ 2; uniformSubsetMeasure U n] ≤
          (M * σ) ^ 2 := by
        rw [variance_sum_uniformSubsetMeasure hU2 hn1 hnN.le (fun u ↦ z u ^ 2)]
        have hpar : ∑ u : U, (z u ^ 2 - (N : ℝ)⁻¹ * ∑ j : U, z j ^ 2) ^ 2 ≤
            M ^ 2 * ∑ u : U, z u ^ 2 := by
          have hid := card_mul_sum_sub_mean_sq_eq (fun u ↦ z u ^ 2)
          have hle1 : ∑ u : U, (z u ^ 2 - (N : ℝ)⁻¹ * ∑ j : U, z j ^ 2) ^ 2 ≤
              ∑ u : U, (z u ^ 2) ^ 2 :=
            le_of_mul_le_mul_left (by dsimp only [N]; linarith [hid, sq_nonneg (∑ u : U, z u ^ 2)])
              hN_pos
          refine hle1.trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hzu2 : z u ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM u) 2
          exact (sq (z u ^ 2)).trans_le (mul_le_mul_of_nonneg_right hzu2 (sq_nonneg _))
        have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hU2
          linarith
        calc ((n : ℝ) * ((N : ℝ) - n) / ((N : ℝ) * ((N : ℝ) - 1))) *
              ∑ u : U, (z u ^ 2 - (N : ℝ)⁻¹ * ∑ j : U, z j ^ 2) ^ 2
            ≤ ((n : ℝ) * ((N : ℝ) - n) / ((N : ℝ) * ((N : ℝ) - 1))) *
                (M ^ 2 * ∑ u : U, z u ^ 2) := mul_le_mul_of_nonneg_left hpar (by positivity)
          _ = (M * σ) ^ 2 := by rw [← mul_left_comm, ← hσ_sq]; ring
      exact (Real.sqrt_le_sqrt hvar_z2).trans_eq (Real.sqrt_sq (by positivity))
    calc ∫ x, |1 - (1 / (2 * lam)) * srsworFiberAvg n (fun y ↦ (W' y - W y) ^ 2) x| ∂P
        ≤ ∫ x, ((1 / (2 * σ ^ 2)) *
            |(∑ i ∈ x.sample, z i ^ 2) - ((n : ℝ) / N) * ∑ u : U, z u ^ 2| +
            (1 / (N : ℝ)) * (1 + W x ^ 2)) ∂P :=
          integral_mono_ae Integrable.of_finite Integrable.of_finite hpt_ae
      _ = (1 / (2 * σ ^ 2)) *
            (∫ x, |(∑ i ∈ x.sample, z i ^ 2) - ((n : ℝ) / N) * ∑ u : U, z u ^ 2| ∂P) +
            (1 / (N : ℝ)) * (1 + ∫ x, W x ^ 2 ∂P) := by
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
            integral_const_mul, integral_add (integrable_const 1) Integrable.of_finite,
            integral_const, probReal_univ, one_smul]
      _ ≤ (1 / (2 * σ ^ 2)) * (M * σ) + (1 / (N : ℝ)) * (1 + 1) := by
          rw [hW_sq_one]
          exact add_le_add (mul_le_mul_of_nonneg_left hint1 (by positivity)) le_rfl
      _ = M / (2 * σ) + 2 / (N : ℝ) := by field_simp [hσ_pos.ne', hN_ne]; ring
  have hcubic_bound : (1 / (2 * lam)) * ∫ x, |W' x - W x| ^ 3 ∂P ≤ 2 * M / σ := by
    have hpt_cube : ∀ᵐ x ∂P, |W' x - W x| ^ 3 ≤ (2 * M / σ) * (W' x - W x) ^ 2 := by
      filter_upwards [ae_mem_srsworSwapSet (U := U) n] with x hx
      have habs_le : |W' x - W x| ≤ 2 * M / σ := by
        dsimp only [W, W']
        rw [← sub_div, sum_swap_sub_sum_of_mem_srsworSwapSet z hx, abs_div, abs_of_pos hσ_pos]
        exact div_le_div_of_nonneg_right
          ((abs_sub _ _).trans (by linarith [hM x.inUnit, hM x.outUnit])) hσ_pos.le
      calc |W' x - W x| ^ 3 = |W' x - W x| * (W' x - W x) ^ 2 := by rw [← sq_abs]; ring
        _ ≤ (2 * M / σ) * (W' x - W x) ^ 2 := mul_le_mul_of_nonneg_right habs_le (sq_nonneg _)
    have hint_sq := hstein.integral_sub_sq_eq MemLp.of_discrete
    rw [hW_sq_one, mul_one] at hint_sq
    calc (1 / (2 * lam)) * ∫ x, |W' x - W x| ^ 3 ∂P
        ≤ (1 / (2 * lam)) * ∫ x, (2 * M / σ) * (W' x - W x) ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left
            (integral_mono_ae Integrable.of_finite Integrable.of_finite hpt_cube) (by positivity)
      _ = 2 * M / σ := by rw [integral_const_mul, hint_sq]; field_simp [hlam_pos.ne']
  have hsqrt_le : Real.sqrt (2 / Real.pi) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
  rw [← hmap_W]
  refine (hstein.wassersteinEDist_map_gaussianReal_le MemLp.of_discrete).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc Real.sqrt (2 / Real.pi) *
          (∫ x, |1 - (1 / (2 * lam)) *
            (P[fun y ↦ (W' y - W y) ^ 2 | SRSWORSwap.sampleMeasurableSpace U]) x| ∂P) +
          (1 / (2 * lam)) * ∫ x, |W' x - W x| ^ 3 ∂P
      ≤ 1 * (M / (2 * σ) + 2 / (N : ℝ)) + 2 * M / σ :=
        add_le_add (mul_le_mul hsqrt_le hquad_bound (integral_nonneg fun _ ↦ abs_nonneg _)
          zero_le_one) hcubic_bound
    _ = (5 / 2) * (M / σ) + 2 / (N : ℝ) := by ring

/-- Pure max-to-SD ratio corollary of
`wassersteinEDist_standardized_sum_uniformSubsetMeasure_le`: since `1 / N ≤ (M / σ) ^ 2`, the
standardized SRSWOR sample sum is within `(5 / 2) * (M / σ) + 2 * (M / σ) ^ 2` of
`gaussianReal 0 1` in $1$-Wasserstein distance. -/
theorem wassersteinEDist_standardized_sum_uniformSubsetMeasure_le_of_ratio {U : Type*} [Fintype U]
    {n : ℕ} {f : U → ℝ} {M : ℝ} (hn1 : 1 ≤ n) (hnN : n < Fintype.card U)
    (hvar : 0 < Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n])
    (hM : ∀ u : U, |f u - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, f j| ≤ M) :
    let μ_U := (Fintype.card U : ℝ)⁻¹ * ∑ u : U, f u
    let σ := Real.sqrt (Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n])
    TauCeti.wassersteinEDist 1
        ((uniformSubsetMeasure U n).map (fun S ↦ ((∑ i ∈ S, f i) - (n : ℝ) * μ_U) / σ))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal ((5 / 2) * (M / σ) + 2 * (M / σ) ^ 2) := by
  intro μ_U σ
  have hinv := (inv_card_le_div_variance_sum_uniformSubsetMeasure hn1 hnN hvar hM).2
  refine (wassersteinEDist_standardized_sum_uniformSubsetMeasure_le hn1 hnN hvar hM).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h2 : 2 / (Fintype.card U : ℝ) = 2 * (1 / (Fintype.card U : ℝ)) := by ring
  dsimp only [σ] at hinv ⊢
  linarith

/-- For `n ≤ Fintype.card U`, any pushforward `(uniformSubsetMeasure U n).map g` is a probability
measure. -/
theorem isProbabilityMeasure_map_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hn : n ≤ Fintype.card U) (g : Finset U → ℝ) :
    IsProbabilityMeasure ((uniformSubsetMeasure U n).map g) := by
  have _ := isProbabilityMeasure_uniformSubsetMeasure hn
  exact ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩

/-- **$1$-Wasserstein Berry–Esseen bound for unstandardized SRSWOR sums**: for
`1 ≤ n < Fintype.card U`, `0 < Var[...]`, and `∀ u, |f u - μ_U| ≤ M`, the unstandardized sample sum
`∑ i ∈ S, f i` under `uniformSubsetMeasure U n` satisfies
`W₁(Law(∑ i ∈ S, f i), N(0, 1)) ≤ |σ - 1| + |n * μ_U| + (5 / 2) * (M / σ) + 2 * (M / σ) ^ 2`. -/
theorem wassersteinEDist_sum_uniformSubsetMeasure_le {U : Type*} [Fintype U] {n : ℕ}
    {f : U → ℝ} {M : ℝ} (hn1 : 1 ≤ n) (hnN : n < Fintype.card U)
    (hvar : 0 < Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n])
    (hM : ∀ u : U, |f u - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, f j| ≤ M) :
    let μ_U := (Fintype.card U : ℝ)⁻¹ * ∑ u : U, f u
    let σ := Real.sqrt (Var[fun S : Finset U ↦ ∑ i ∈ S, f i; uniformSubsetMeasure U n])
    TauCeti.wassersteinEDist 1
        ((uniformSubsetMeasure U n).map (fun S ↦ ∑ i ∈ S, f i))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (|σ - 1| + |(n : ℝ) * μ_U| + (5 / 2) * (M / σ) + 2 * (M / σ) ^ 2) := by
  intro μ_U σ
  have _ : IsProbabilityMeasure (uniformSubsetMeasure U n) :=
    isProbabilityMeasure_uniformSubsetMeasure hnN.le
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hM_pos : 0 < M := (inv_card_le_div_variance_sum_uniformSubsetMeasure hn1 hnN hvar hM).1
  set T_fn : Finset U → ℝ := fun S ↦ ∑ i ∈ S, f i
  set W_fn : Finset U → ℝ := fun S ↦ (T_fn S - (n : ℝ) * μ_U) / σ
  have _ := isProbabilityMeasure_map_uniformSubsetMeasure hnN.le T_fn
  have _ := isProbabilityMeasure_map_uniformSubsetMeasure hnN.le W_fn
  have hmom_map (g : Finset U → ℝ) :
      TauCeti.HasFiniteMoment 1 ((uniformSubsetMeasure U n).map g) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist Measurable.of_discrete.aemeasurable (0 : ℝ)]
    exact (memLp_congr_eNorm (g := g) Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable
      (.of_forall fun S ↦ by simp [eDist_eq_eNorm_sub])).2 MemLp.of_discrete
  have hγ_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hmom_γ : TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
      hγ_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [edist_comm, eDist_eq_eNorm_sub])).2
      (memLp_one_iff_integrable.mpr hγ_int)
  have hW_sq : ∫ S, W_fn S ^ 2 ∂(uniformSubsetMeasure U n) = 1 :=
    integral_standardized_sq_uniformSubsetMeasure hn1 hnN hvar
  set B : ℝ := (5 / 2) * (M / σ) + 2 * (M / σ) ^ 2
  rw [TauCeti.wassersteinEDist_one_eq_iSup (hmom_map T_fn) hmom_γ]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  have hdiff_std : ∫ x, h x ∂((uniformSubsetMeasure U n).map W_fn) -
      ∫ z, h z ∂gaussianReal 0 1 ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ B)).mp <|
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hh
        ((hmom_map W_fn).integrable_of_lipschitzWith hh)
        (hmom_γ.integrable_of_lipschitzWith hh)).trans
        (wassersteinEDist_standardized_sum_uniformSubsetMeasure_le_of_ratio hn1 hnN hvar hM)
  rw [integral_map (φ := W_fn) Measurable.of_discrete.aemeasurable
    hh.continuous.aestronglyMeasurable] at hdiff_std
  rw [integral_map (φ := T_fn) Measurable.of_discrete.aemeasurable
    hh.continuous.aestronglyMeasurable]
  have hshift : ∫ S, h (T_fn S) ∂(uniformSubsetMeasure U n) -
      ∫ S, h (W_fn S) ∂(uniformSubsetMeasure U n) ≤ |σ - 1| + |(n : ℝ) * μ_U| := by
    rw [← integral_sub Integrable.of_finite Integrable.of_finite]
    have hpt (S : Finset U) :
        h (T_fn S) - h (W_fn S) ≤ |σ - 1| * ((1 + W_fn S ^ 2) / 2) + |(n : ℝ) * μ_U| := by
      have hlip := hh.dist_le_mul (T_fn S) (W_fn S)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        show T_fn S - W_fn S = (σ - 1) * W_fn S + (n : ℝ) * μ_U by
          dsimp only [W_fn]; field_simp [hσ_pos.ne']; ring] at hlip
      have hamgm : |W_fn S| ≤ (1 + W_fn S ^ 2) / 2 := by
        nlinarith [sq_abs (W_fn S), sq_nonneg (|W_fn S| - 1)]
      have htri : |(σ - 1) * W_fn S + (n : ℝ) * μ_U| ≤
          |σ - 1| * |W_fn S| + |(n : ℝ) * μ_U| := by rw [← abs_mul]; exact abs_add_le _ _
      exact (le_abs_self _).trans <| hlip.trans <| htri.trans <|
        add_le_add (mul_le_mul_of_nonneg_left hamgm (abs_nonneg _)) le_rfl
    calc ∫ S, (h (T_fn S) - h (W_fn S)) ∂(uniformSubsetMeasure U n)
        ≤ ∫ S, (|σ - 1| * ((1 + W_fn S ^ 2) / 2) + |(n : ℝ) * μ_U|)
            ∂(uniformSubsetMeasure U n) :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = |σ - 1| + |(n : ℝ) * μ_U| := by
          rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
            integral_div, integral_add (integrable_const 1) Integrable.of_finite, integral_const,
            integral_const, probReal_univ, one_smul, one_smul, hW_sq]; ring
  dsimp only [B] at hdiff_std
  linarith

end SRSWORWassersteinBounds

/-! ### 4. Finite-Population SRSWOR Central Limit Theorems and Witness -/

section SRSWORCentralLimit

/-- Convergence to `0` in $1$-Wasserstein extended distance on a separable Borel pseudometric space
implies weak convergence in `MeasureTheory.ProbabilityMeasure`. -/
theorem tendsto_probabilityMeasure_of_tendsto_wassersteinEDist_one {ι X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {l : Filter ι} {μs : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hW : Tendsto (fun k ↦ TauCeti.wassersteinEDist 1 (μs k : Measure X) (ν : Measure X))
      l (𝓝 0)) :
    Tendsto μs l (𝓝 ν) := by
  have hLP : Tendsto (fun k ↦ LevyProkhorov.ofMeasure (μs k)) l
      (𝓝 (LevyProkhorov.ofMeasure ν)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
        (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    filter_upwards [(tendsto_order.mp hW).2 _ hδ_pos] with k hk
    have hle := TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self
      (measurable_edist (α := X)) le_rfl hk
    rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_lt <| by
      simpa only [ENNReal.toReal_ofReal (half_pos hε).le] using half_lt_self hε
  exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp hLP

section SequenceCLT

variable {ι : Type*} {l : Filter ι} {U : ι → Type*} [∀ k, Fintype (U k)]
  {n : ι → ℕ} {f : (k : ι) → U k → ℝ} {M : ι → ℝ}

private lemma tendstoInDistribution_of_tendsto_probabilityMeasure_uniformSubsetMeasure
    (hnN : ∀ k, n k < Fintype.card (U k)) (X : (k : ι) → Finset (U k) → ℝ)
    (h : Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨(uniformSubsetMeasure (U k) (n k)).map (X k),
        isProbabilityMeasure_map_uniformSubsetMeasure (hnN k).le _⟩)
      l (𝓝 ⟨gaussianReal 0 1, inferInstance⟩)) :
    @TendstoInDistribution ι ℝ ℝ (fun k ↦ Finset (U k)) _ _ _ _ _
      X l (id : ℝ → ℝ) (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
      (gaussianReal 0 1) inferInstance := by
  let _ : ∀ k, IsProbabilityMeasure (uniformSubsetMeasure (U k) (n k)) :=
    fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  exact { forall_aemeasurable := fun _ ↦ Measurable.of_discrete.aemeasurable
          aemeasurable_limit := measurable_id.aemeasurable
          tendsto := by simpa only [Measure.map_id] using h }

/-- **$1$-Wasserstein SRSWOR Central Limit Theorem (standardized)**: when the centered max-to-SD
ratio `M k / σ k` tends to `0` along `l`, the $1$-Wasserstein distance between the standardized
SRSWOR sample sum and `gaussianReal 0 1` tends to `0`. -/
theorem tendsto_wassersteinEDist_standardized_sum_uniformSubsetMeasure
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hvar : ∀ k, 0 < Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)])
    (hM : ∀ k (u : U k), |f k u - (Fintype.card (U k) : ℝ)⁻¹ * ∑ j : U k, f k j| ≤ M k)
    (hM_tendsto : Tendsto (fun k ↦ M k /
      Real.sqrt (Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)]))
      l (𝓝 0)) :
    Tendsto (fun k ↦ TauCeti.wassersteinEDist 1
      ((uniformSubsetMeasure (U k) (n k)).map
        (fun S ↦ ((∑ i ∈ S, f k i) - (n k : ℝ) *
          ((Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, f k u)) /
          Real.sqrt (Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i;
            uniformSubsetMeasure (U k) (n k)])))
      (gaussianReal 0 1)) l (𝓝 0) := by
  set r : ι → ℝ := fun k ↦ M k /
    Real.sqrt (Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)])
  have hreal : Tendsto (fun k ↦ (5 / 2) * r k + 2 * r k ^ 2) l (𝓝 0) := by
    simpa using (hM_tendsto.const_mul (5 / 2)).add ((hM_tendsto.pow 2).const_mul 2)
  have hr_tendsto : Tendsto (fun k ↦ ENNReal.ofReal ((5 / 2) * r k + 2 * r k ^ 2)) l (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_tendsto
    (fun _ ↦ zero_le) fun k ↦
      wassersteinEDist_standardized_sum_uniformSubsetMeasure_le_of_ratio
        (hn1 k) (hnN k) (hvar k) (hM k)

/-- **Standardized Finite-Population SRSWOR Central Limit Theorem (`ProbabilityMeasure ℝ`)**: under
`1 ≤ n k < Fintype.card (U k)`, positive SRSWOR sum variance, and vanishing max-to-SD ratio
`M k / σ k → 0`, the laws of the standardized SRSWOR sample sums converge weakly to
`gaussianReal 0 1`. -/
theorem tendsto_probabilityMeasure_standardized_sum_uniformSubsetMeasure
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hvar : ∀ k, 0 < Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)])
    (hM : ∀ k (u : U k), |f k u - (Fintype.card (U k) : ℝ)⁻¹ * ∑ j : U k, f k j| ≤ M k)
    (hM_tendsto : Tendsto (fun k ↦ M k /
      Real.sqrt (Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)]))
      l (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨(uniformSubsetMeasure (U k) (n k)).map
        (fun S ↦ ((∑ i ∈ S, f k i) - (n k : ℝ) *
          ((Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, f k u)) /
          Real.sqrt (Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i;
            uniformSubsetMeasure (U k) (n k)])),
        isProbabilityMeasure_map_uniformSubsetMeasure (hnN k).le _⟩)
      l (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) :=
  tendsto_probabilityMeasure_of_tendsto_wassersteinEDist_one
    (tendsto_wassersteinEDist_standardized_sum_uniformSubsetMeasure hn1 hnN hvar hM hM_tendsto)

/-- **Standardized Finite-Population SRSWOR Central Limit Theorem (`TendstoInDistribution`)**: under
`1 ≤ n k < Fintype.card (U k)`, positive SRSWOR sum variance, and `M k / σ k → 0`, the standardized
SRSWOR sample sums converge in distribution to `id : ℝ → ℝ` under `gaussianReal 0 1`. -/
theorem tendstoInDistribution_standardized_sum_uniformSubsetMeasure
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hvar : ∀ k, 0 < Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)])
    (hM : ∀ k (u : U k), |f k u - (Fintype.card (U k) : ℝ)⁻¹ * ∑ j : U k, f k j| ≤ M k)
    (hM_tendsto : Tendsto (fun k ↦ M k /
      Real.sqrt (Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)]))
      l (𝓝 0)) :
    @TendstoInDistribution ι ℝ ℝ (fun k ↦ Finset (U k)) _ _ _ _ _
      (fun k S ↦ ((∑ i ∈ S, f k i) - (n k : ℝ) *
        ((Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, f k u)) /
        Real.sqrt (Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i;
          uniformSubsetMeasure (U k) (n k)]))
      l (id : ℝ → ℝ)
      (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
      (gaussianReal 0 1) inferInstance :=
  tendstoInDistribution_of_tendsto_probabilityMeasure_uniformSubsetMeasure hnN _
    (tendsto_probabilityMeasure_standardized_sum_uniformSubsetMeasure hn1 hnN hvar hM hM_tendsto)

/-- **$1$-Wasserstein Unstandardized Unit-Variance SRSWOR Central Limit Theorem**: when
`1 ≤ n k < Fintype.card (U k)`, `|f k u - μ_U k| ≤ M k` with `M k → 0`, `n k * μ_U k → 0`, and
the SRSWOR sum variance tends to `1`, the unstandardized sample sum laws converge to
`gaussianReal 0 1` in $1$-Wasserstein distance. -/
theorem tendsto_wassersteinEDist_sum_uniformSubsetMeasure_of_variance_tendsto_one
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hM : ∀ k (u : U k), |f k u - (Fintype.card (U k) : ℝ)⁻¹ * ∑ j : U k, f k j| ≤ M k)
    (hM_tendsto : Tendsto M l (𝓝 0))
    (hmean_tendsto : Tendsto
      (fun k ↦ (n k : ℝ) * ((Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, f k u)) l (𝓝 0))
    (hvar_tendsto : Tendsto
      (fun k ↦ Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)])
      l (𝓝 1)) :
    Tendsto (fun k ↦ TauCeti.wassersteinEDist 1
      ((uniformSubsetMeasure (U k) (n k)).map (fun S ↦ ∑ i ∈ S, f k i))
      (gaussianReal 0 1)) l (𝓝 0) := by
  set v : ι → ℝ := fun k ↦
    Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)]
  set σ : ι → ℝ := fun k ↦ Real.sqrt (v k)
  set m_k : ι → ℝ := fun k ↦ (n k : ℝ) * ((Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, f k u)
  have hσ_tendsto : Tendsto σ l (𝓝 1) := by
    simpa [Function.comp_def, σ] using (Real.continuous_sqrt.tendsto 1).comp hvar_tendsto
  have hσ_sub0 : Tendsto (fun k ↦ σ k - 1) l (𝓝 0) := by
    simpa using hσ_tendsto.sub_const (1 : ℝ)
  have hσ_sub : Tendsto (fun k ↦ |σ k - 1|) l (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hσ_sub0
  have hm_abs : Tendsto (fun k ↦ |m_k k|) l (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hmean_tendsto
  have hratio : Tendsto (fun k ↦ M k / σ k) l (𝓝 0) := by
    rw [← zero_div (1 : ℝ)]
    exact hM_tendsto.div hσ_tendsto one_ne_zero
  have hrhs_real : Tendsto (fun k ↦ |σ k - 1| + |m_k k| +
      (5 / 2) * (M k / σ k) + 2 * (M k / σ k) ^ 2) l (𝓝 0) := by
    simpa using ((hσ_sub.add hm_abs).add (hratio.const_mul (5 / 2))).add
      ((hratio.pow 2).const_mul 2)
  have hrhs : Tendsto (fun k ↦ ENNReal.ofReal (|σ k - 1| + |m_k k| +
      (5 / 2) * (M k / σ k) + 2 * (M k / σ k) ^ 2)) l (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hrhs_real
  have hev_pos : ∀ᶠ k in l, 0 < v k :=
    (tendsto_order.mp hvar_tendsto).1 (1 / 2) (by norm_num) |>.mono fun _ hk ↦ by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hev_pos] with k hk
  exact wassersteinEDist_sum_uniformSubsetMeasure_le (hn1 k) (hnN k) hk (hM k)

/-- **Unstandardized Unit-Variance SRSWOR Central Limit Theorem (`ProbabilityMeasure ℝ`)**: when
`1 ≤ n k < Fintype.card (U k)`, `|f k u - μ_U k| ≤ M k` with `M k → 0`, `n k * μ_U k → 0`, and
`Var(∑ i ∈ S, f k i) → 1`, the laws of `∑ i ∈ S, f k i` converge weakly to `gaussianReal 0 1`. -/
theorem tendsto_probabilityMeasure_sum_uniformSubsetMeasure_of_variance_tendsto_one
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hM : ∀ k (u : U k), |f k u - (Fintype.card (U k) : ℝ)⁻¹ * ∑ j : U k, f k j| ≤ M k)
    (hM_tendsto : Tendsto M l (𝓝 0))
    (hmean_tendsto : Tendsto
      (fun k ↦ (n k : ℝ) * ((Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, f k u)) l (𝓝 0))
    (hvar_tendsto : Tendsto
      (fun k ↦ Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)])
      l (𝓝 1)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨(uniformSubsetMeasure (U k) (n k)).map (fun S ↦ ∑ i ∈ S, f k i),
        isProbabilityMeasure_map_uniformSubsetMeasure (hnN k).le _⟩)
      l (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) :=
  tendsto_probabilityMeasure_of_tendsto_wassersteinEDist_one
    (tendsto_wassersteinEDist_sum_uniformSubsetMeasure_of_variance_tendsto_one
      hn1 hnN hM hM_tendsto hmean_tendsto hvar_tendsto)

/-- **Unstandardized Unit-Variance SRSWOR Central Limit Theorem (`TendstoInDistribution`)**: when
`1 ≤ n k < Fintype.card (U k)`, `|f k u - μ_U k| ≤ M k` with `M k → 0`, `n k * μ_U k → 0`, and
`Var(∑ i ∈ S, f k i) → 1`, the sample sums `∑ i ∈ S, f k i` converge in distribution to
`id : ℝ → ℝ` under `gaussianReal 0 1`. -/
theorem tendstoInDistribution_sum_uniformSubsetMeasure_of_variance_tendsto_one
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hM : ∀ k (u : U k), |f k u - (Fintype.card (U k) : ℝ)⁻¹ * ∑ j : U k, f k j| ≤ M k)
    (hM_tendsto : Tendsto M l (𝓝 0))
    (hmean_tendsto : Tendsto
      (fun k ↦ (n k : ℝ) * ((Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, f k u)) l (𝓝 0))
    (hvar_tendsto : Tendsto
      (fun k ↦ Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)])
      l (𝓝 1)) :
    @TendstoInDistribution ι ℝ ℝ (fun k ↦ Finset (U k)) _ _ _ _ _
      (fun k S ↦ ∑ i ∈ S, f k i) l (id : ℝ → ℝ)
      (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
      (gaussianReal 0 1) inferInstance :=
  tendstoInDistribution_of_tendsto_probabilityMeasure_uniformSubsetMeasure hnN _
    (tendsto_probabilityMeasure_sum_uniformSubsetMeasure_of_variance_tendsto_one
      hn1 hnN hM hM_tendsto hmean_tendsto hvar_tendsto)

/-- **Zero-Mean Unit-Variance SRSWOR Central Limit Theorem (`ProbabilityMeasure ℝ`)**: when
`∑ u, f k u = 0`, `|f k u| ≤ M k` with `M k → 0`, and `Var(∑ i ∈ S, f k i) → 1`, the laws of
`∑ i ∈ S, f k i` under `uniformSubsetMeasure (U k) (n k)` converge weakly to `gaussianReal 0 1`. -/
theorem tendsto_probabilityMeasure_sum_uniformSubsetMeasure_of_sum_eq_zero
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hsum : ∀ k, ∑ u : U k, f k u = 0)
    (hM : ∀ k (u : U k), |f k u| ≤ M k)
    (hM_tendsto : Tendsto M l (𝓝 0))
    (hvar_tendsto : Tendsto
      (fun k ↦ Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)])
      l (𝓝 1)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨(uniformSubsetMeasure (U k) (n k)).map (fun S ↦ ∑ i ∈ S, f k i),
        isProbabilityMeasure_map_uniformSubsetMeasure (hnN k).le _⟩)
      l (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine tendsto_probabilityMeasure_sum_uniformSubsetMeasure_of_variance_tendsto_one
    hn1 hnN (fun k u ↦ by simpa [hsum k] using hM k u) hM_tendsto ?_ hvar_tendsto
  simpa [hsum] using (tendsto_const_nhds (x := (0 : ℝ)))

/-- **Zero-Mean Unit-Variance SRSWOR Central Limit Theorem (`TendstoInDistribution`)**: when
`∑ u, f k u = 0`, `|f k u| ≤ M k` with `M k → 0`, and `Var(∑ i ∈ S, f k i) → 1`, the sample sums
`∑ i ∈ S, f k i` converge in distribution to `id : ℝ → ℝ` under `gaussianReal 0 1`. -/
theorem tendstoInDistribution_sum_uniformSubsetMeasure_of_sum_eq_zero
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hsum : ∀ k, ∑ u : U k, f k u = 0)
    (hM : ∀ k (u : U k), |f k u| ≤ M k)
    (hM_tendsto : Tendsto M l (𝓝 0))
    (hvar_tendsto : Tendsto
      (fun k ↦ Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; uniformSubsetMeasure (U k) (n k)])
      l (𝓝 1)) :
    @TendstoInDistribution ι ℝ ℝ (fun k ↦ Finset (U k)) _ _ _ _ _
      (fun k S ↦ ∑ i ∈ S, f k i) l (id : ℝ → ℝ)
      (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
      (gaussianReal 0 1) inferInstance :=
  tendstoInDistribution_of_tendsto_probabilityMeasure_uniformSubsetMeasure hnN _
    (tendsto_probabilityMeasure_sum_uniformSubsetMeasure_of_sum_eq_zero
      hn1 hnN hsum hM hM_tendsto hvar_tendsto)

end SequenceCLT

/-- Concrete non-vacuity witness sequence for the SRSWOR Central Limit Theorem on
`U k = Fin (2 * (k + 2))` with half-population sample size `n k = k + 2`: constructs balanced
`±M k` population values with exact zero total, exact unit SRSWOR sum variance, `M k → 0`, and
weak convergence in `ProbabilityMeasure ℝ` and `TendstoInDistribution` to `gaussianReal 0 1`. -/
theorem exists_srswor_clt_witness :
    ∃ (f : (k : ℕ) → Fin (2 * (k + 2)) → ℝ) (M : ℕ → ℝ)
      (hnN : ∀ k : ℕ, k + 2 < Fintype.card (Fin (2 * (k + 2)))),
      (∀ k, 1 ≤ k + 2) ∧
      (∀ k, ∑ u : Fin (2 * (k + 2)), f k u = 0) ∧
      (∀ k, Var[fun S : Finset (Fin (2 * (k + 2))) ↦ ∑ i ∈ S, f k i;
        uniformSubsetMeasure (Fin (2 * (k + 2))) (k + 2)] = 1) ∧
      (∀ k (u : Fin (2 * (k + 2))), |f k u| ≤ M k) ∧
      Tendsto M atTop (𝓝 0) ∧
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun k ↦ ⟨(uniformSubsetMeasure (Fin (2 * (k + 2))) (k + 2)).map
          (fun S ↦ ∑ i ∈ S, f k i),
        isProbabilityMeasure_map_uniformSubsetMeasure (hnN k).le _⟩)
        atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun k ↦ Finset (Fin (2 * (k + 2)))) _ _ _ _ _
        (fun k S ↦ ∑ i ∈ S, f k i) atTop (id : ℝ → ℝ)
        (fun k ↦ uniformSubsetMeasure (Fin (2 * (k + 2))) (k + 2))
        (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
        (gaussianReal 0 1) inferInstance := by
  let M : ℕ → ℝ := fun k ↦ Real.sqrt (2 * ((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ)
  let f : (k : ℕ) → Fin (2 * (k + 2)) → ℝ :=
    fun k i ↦ if (i : ℕ) < k + 2 then M k else -M k
  have hn1 : ∀ k : ℕ, 1 ≤ k + 2 := fun _ ↦ by omega
  have hnN : ∀ k : ℕ, k + 2 < Fintype.card (Fin (2 * (k + 2))) := fun k ↦ by
    rw [Fintype.card_fin]; omega
  have hM_nn : ∀ k, 0 ≤ M k := fun _ ↦ div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hsum : ∀ k, ∑ u : Fin (2 * (k + 2)), f k u = 0 := fun k ↦ by
    dsimp only [f]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < k + 2 then M k else -M k) (2 * (k + 2)),
      Nat.two_mul, Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range (k + 2), (if x < k + 2 then M k else -M k) =
        ((k + 2 : ℕ) : ℝ) * M k := by
      rw [Finset.sum_congr rfl fun x hx ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hx) h,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ x ∈ Finset.range (k + 2), (if k + 2 + x < k + 2 then M k else -M k) =
        ((k + 2 : ℕ) : ℝ) * (-M k) := by
      rw [Finset.sum_congr rfl fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, h2]; ring
  have hvar : ∀ k, Var[fun S : Finset (Fin (2 * (k + 2))) ↦ ∑ i ∈ S, f k i;
      uniformSubsetMeasure (Fin (2 * (k + 2))) (k + 2)] = 1 := fun k ↦ by
    have hU2 : 2 ≤ Fintype.card (Fin (2 * (k + 2))) := by rw [Fintype.card_fin]; omega
    rw [variance_sum_uniformSubsetMeasure hU2 (hn1 k) (hnN k).le (f k), hsum k, mul_zero]
    simp only [Fintype.card_fin, sub_zero]
    have hsq : ∀ u : Fin (2 * (k + 2)), (f k u) ^ 2 = (M k) ^ 2 := fun u ↦ by
      dsimp only [f]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun u _ ↦ hsq u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    set m : ℝ := ((k + 2 : ℕ) : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
    have hm_ge2 : (2 : ℝ) ≤ m := by
      change (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ); exact_mod_cast (by omega : 2 ≤ k + 2)
    have h2m1_pos : 0 < 2 * m - 1 := by linarith
    have h2m1_ne : m * 2 - 1 ≠ 0 := by linarith
    have hM_sq : (M k) ^ 2 = (2 * m - 1) / m ^ 2 := by
      dsimp only [M, m]; rw [div_pow, Real.sq_sqrt h2m1_pos.le]
    rw [show ((2 * (k + 2) : ℕ) : ℝ) = 2 * m by dsimp only [m]; push_cast; ring, hM_sq]
    field_simp [hm_pos.ne', h2m1_pos.ne', h2m1_ne]; ring
  have hM_bdd : ∀ k (u : Fin (2 * (k + 2))), |f k u| ≤ M k := fun k u ↦ by
    dsimp only [f]; split_ifs <;> simp [abs_of_nonneg (hM_nn k)]
  have hM_tendsto : Tendsto M atTop (𝓝 0) := by
    have hupper : ∀ k : ℕ, M k ≤ Real.sqrt (2 / ((k + 2 : ℕ) : ℝ)) := fun k ↦ by
      set m : ℝ := ((k + 2 : ℕ) : ℝ)
      have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
      have hm_ge2 : (2 : ℝ) ≤ m := by
        change (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ); exact_mod_cast (by omega : 2 ≤ k + 2)
      have hsq_le : (M k) ^ 2 ≤ 2 / m := by
        dsimp only [M, m]
        rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * m - 1),
          div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
        nlinarith
      exact (Real.sqrt_sq (hM_nn k)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
    have hlim : Tendsto (fun k : ℕ ↦ Real.sqrt (2 / ((k + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hM_nn hupper
  have hvar_tendsto : Tendsto (fun k ↦ Var[fun S : Finset (Fin (2 * (k + 2))) ↦ ∑ i ∈ S, f k i;
      uniformSubsetMeasure (Fin (2 * (k + 2))) (k + 2)]) atTop (𝓝 1) := by
    simp_rw [hvar]; exact tendsto_const_nhds
  exact ⟨f, M, hnN, hn1, hsum, hvar, hM_bdd, hM_tendsto,
    tendsto_probabilityMeasure_sum_uniformSubsetMeasure_of_sum_eq_zero
      hn1 hnN hsum hM_bdd hM_tendsto hvar_tendsto,
    tendstoInDistribution_sum_uniformSubsetMeasure_of_sum_eq_zero
      hn1 hnN hsum hM_bdd hM_tendsto hvar_tendsto⟩

end SRSWORCentralLimit

end ProbabilityTheory
