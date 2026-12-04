module

public import PaperLib.Computability.ProbabilisticPolynomial.SymmInterpolation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Probabilistic Polynomials for Threshold and Symmetric Functions

Establishes optimal-degree probabilistic polynomials for general real-threshold functions
$\mathrm{TH}_\theta$ (in particular $\mathrm{MAJORITY} = \mathrm{TH}_{1/2}$) and for all symmetric
Boolean functions on $n$ variables over arbitrary commutative rings:

- **Hoeffding binomial and uniform coordinate-subsampling concentration**:
  `Computability.hoeffding_binomial_upper_tail`, `Computability.hoeffding_binomial_lower_tail`,
  `Computability.subsample_lower_tail_card_le`, `Computability.subsample_upper_tail_card_le`,
  `Computability.subsample_abs_dev_card_le`, and `Computability.subsample_lower_tail_ten_le`.
- **Shared-chain recursive threshold polynomial construction**:
  `Computability.subsampleNextLen`, `Computability.ChainSpace`, `Computability.IsGoodChain`, and
  `Computability.chainIntPoly`, proving that a single subsampling chain $\omega$ succeeds with
  probability at least $1 - \varepsilon$ and, on every good chain, computes $\mathrm{TH}_\theta(x)$
  with zero error **simultaneously for every real threshold $\theta \in \mathbb{R}$** at total
  degree $O(\sqrt{n \log(1/\varepsilon)})$, together with recursion-tree multiplication bounds.
- **Symmetric transition decomposition and general symmetric functions**:
  `Computability.IsSymmetricBool`, `Computability.upwardWeightTransitions`,
  `Computability.downwardWeightTransitions`, the signed threshold decomposition
  `Computability.symmetric_eq_upward_sub_downward_thresholds`, and optimal
  $O(\sqrt{n \log(1/\varepsilon)})$-degree probabilistic polynomials over every commutative ring $R$
  for thresholds (`Computability.exists_probabilisticPoly_realThreshold`,
  `Computability.exists_probabilisticPoly_majority`) and arbitrary symmetric Boolean functions
  (`Computability.exists_probabilisticPoly_symmetric`).

## Main declarations

- `Computability.hoeffding_binomial_upper_tail`, `Computability.hoeffding_binomial_lower_tail`
- `Computability.subsample_lower_tail_card_le`, `Computability.subsample_upper_tail_card_le`,
  `Computability.subsample_abs_dev_card_le`, `Computability.subsample_lower_tail_ten_le`
- `Computability.ChainSpace`, `Computability.IsGoodChain`, `Computability.chainIntPoly`,
  `Computability.evalCube_chainIntPoly_of_isGoodChain`,
  `Computability.totalDegree_chainIntPoly_le`, `Computability.badChain_card_le`
- `Computability.IsSymmetricBool`, `Computability.upwardWeightTransitions`,
  `Computability.downwardWeightTransitions`,
  `Computability.symmetric_eq_upward_sub_downward_thresholds`
- `Computability.thresholdDegreeBound`, `Computability.exists_probabilisticPoly_realThreshold`,
  `Computability.exists_probabilisticPoly_majority`,
  `Computability.exists_probabilisticPoly_symmetric`
-/

public section

namespace Computability

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

section HoeffdingAndSubsampling

/-- Hoeffding's upper-tail inequality for `m` independent `[0, 1]`-valued random variables of
common expectation `p`: for `m * p ≤ k`,
`μ.real {ω | k ≤ ∑ i : Fin m, X i ω} ≤ Real.exp (-2 * (k - m * p) ^ 2 / m)`. -/
theorem hoeffding_binomial_upper_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ} {p k : ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hexp : ∀ i, ∫ ω, X i ω ∂μ = p) (hk : (m : ℝ) * p ≤ k) :
    μ.real {ω | k ≤ ∑ i : Fin m, X i ω} ≤ Real.exp (-2 * (k - (m : ℝ) * p) ^ 2 / (m : ℝ)) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.cast_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  let Y : Fin m → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) (fun _ ↦ measurable_id.sub measurable_const)
  have hquarter : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    ext; simp; norm_num
  have hY_subG : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasSubgaussianMGF (Y i) (1 / 4 : ℝ≥0) μ := by
    intro i _
    rw [← hquarter]
    exact ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbdd i)
  have hge := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hY_indep hY_subG (ε := k - (m : ℝ) * p) (by linarith)
  have hset : {ω | k ≤ ∑ i : Fin m, X i ω} = {ω | k - (m : ℝ) * p ≤ ∑ i : Fin m, Y i ω} := by
    ext ω
    change (k ≤ ∑ i : Fin m, X i ω) ↔ (k - (m : ℝ) * p ≤ ∑ i : Fin m, Y i ω)
    simp only [Y, hexp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine hge.trans (le_of_eq ?_)
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast]
  push_cast
  field_simp [hm_pos.ne']
  ring

/-- Hoeffding's lower-tail inequality for `m` independent `[0, 1]`-valued random variables of
common expectation `p`: for `k ≤ m * p`,
`μ.real {ω | ∑ i : Fin m, X i ω ≤ k} ≤ Real.exp (-2 * (m * p - k) ^ 2 / m)`. -/
theorem hoeffding_binomial_lower_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ} {p k : ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hexp : ∀ i, ∫ ω, X i ω ∂μ = p) (hk : k ≤ (m : ℝ) * p) :
    μ.real {ω | ∑ i : Fin m, X i ω ≤ k} ≤ Real.exp (-2 * ((m : ℝ) * p - k) ^ 2 / (m : ℝ)) := by
  let Z : Fin m → Ω → ℝ := fun i ω ↦ 1 - X i ω
  have hZ_indep : iIndepFun Z μ :=
    hindep.comp (fun _ x ↦ 1 - x) (fun _ ↦ measurable_const.sub measurable_id)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ aemeasurable_const.sub (hmeas i)
  have hZ_bdd : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    filter_upwards [hbdd i] with ω hω
    exact ⟨by linarith [hω.2], by linarith [hω.1]⟩
  have hZ_exp : ∀ i, ∫ ω, Z i ω ∂μ = 1 - p := by
    intro i
    have hint : Integrable (X i) μ := Integrable.of_mem_Icc 0 1 (hmeas i) (hbdd i)
    dsimp [Z]
    rw [integral_sub (integrable_const (1 : ℝ)) hint, hexp i]
    simp [Measure.real]
  have hup := hoeffding_binomial_upper_tail μ hZ_indep hZ_meas hZ_bdd hZ_exp
    (k := (m : ℝ) - k) (by linarith)
  have hset : {ω | ∑ i : Fin m, X i ω ≤ k} = {ω | (m : ℝ) - k ≤ ∑ i : Fin m, Z i ω} := by
    ext ω
    change (∑ i : Fin m, X i ω ≤ k) ↔ ((m : ℝ) - k ≤ ∑ i : Fin m, Z i ω)
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine hup.trans (le_of_eq ?_)
  congr 1
  ring

private lemma measure_finset_eq_sum_singletons {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (T : Finset α) :
    μ (T : Set α) = ∑ a ∈ T, μ {a} := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measure_union (Set.disjoint_singleton_left.mpr ha) (s.measurableSet),
      Finset.sum_insert ha, ih]

/-- Uniform coordinate subsampling lower-tail bound: drawing `π : Fin m → Fin n` (`0 < m`, `0 < n`)
uniformly at random from `x : Fin n → Bool`, the number of maps with empirical density
`|x ∘ π| / m ≤ |x| / n - δ` (`0 ≤ δ`) is at most `exp(-2 m δ^2) * n^m`. -/
theorem subsample_lower_tail_card_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Finset.univ.filter (fun π : Fin m → Fin n ↦
      (BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ) ≤
        (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ) - δ)).card : ℝ) ≤
      Real.exp (-2 * (m : ℝ) * δ ^ 2) * (Fintype.card (Fin m → Fin n) : ℝ) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ν : Measure (Fin n) := (uniformPMF (Fin n)).toMeasure
  let μ : Measure (Fin m → Fin n) := Measure.pi (fun _ : Fin m ↦ ν)
  have hν_sing : ∀ u : Fin n, ν {u} = (n : ℝ≥0∞)⁻¹ := by
    intro u
    rw [PMF.toMeasure_apply_singleton _ u (measurableSet_singleton u), uniformPMF_apply,
      Fintype.card_fin]
  have hμ_sing : ∀ π : Fin m → Fin n, μ {π} = (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ := by
    intro π
    have hpi : ({π} : Set (Fin m → Fin n)) = Set.univ.pi (fun j : Fin m ↦ {π j}) := by
      ext π'; simp [funext_iff]
    rw [hpi, Measure.pi_pi]
    simp only [hν_sing, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi]
    rw [← ENNReal.inv_pow, Nat.cast_pow]
  let f : Fin n → ℝ := fun u ↦ boolBit ℝ (x u)
  let X : Fin m → (Fin m → Fin n) → ℝ := fun j π ↦ f (π j)
  have hindep : iIndepFun X μ := iIndepFun_pi (fun _ ↦ (measurable_of_finite f).aemeasurable)
  have hX_meas : ∀ j, AEMeasurable (X j) μ := fun j ↦ (measurable_of_finite (X j)).aemeasurable
  have hX_bdd : ∀ j, ∀ᵐ π ∂μ, X j π ∈ Set.Icc (0 : ℝ) 1 :=
    fun j ↦ Filter.Eventually.of_forall fun π ↦ by dsimp [X, f]; cases x (π j) <;> simp
  let p : ℝ := (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hX_exp : ∀ j, ∫ π, X j π ∂μ = p := by
    intro j
    rw [integral_fintype Integrable.of_finite]
    have hμ_real : ∀ π : Fin m → Fin n, μ.real {π} = (Fintype.card (Fin m → Fin n) : ℝ)⁻¹ := by
      intro π
      rw [measureReal_def, hμ_sing π, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp only [hμ_real, smul_eq_mul, ← Finset.mul_sum]
    have hsplit : ∑ π : Fin m → Fin n, X j π =
        (n ^ (m - 1) : ℝ) * ∑ u : Fin n, f u := by
      let e := Equiv.piSplitAt j (fun _ : Fin m ↦ Fin n)
      rw [← Equiv.sum_comp e.symm]
      dsimp [X]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ u : Fin n,
          (∑ g : ({k : Fin m // k ≠ j} → Fin n), f (e.symm (u, g) j)) =
            (n ^ (m - 1) : ℝ) * f u := by
        intro u
        have heval : ∀ g : ({k : Fin m // k ≠ j} → Fin n), e.symm (u, g) j = u :=
          fun g ↦ by simp [e]
        have hcard_sub : Fintype.card {k : Fin m // k ≠ j} = m - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, hcard_sub, nsmul_eq_mul, Nat.cast_pow]
      simp [hinner, ← Finset.mul_sum]
    have hsum_f : ∑ u : Fin n, f u = (BooleanCircuit.hammingWeight x : ℝ) := by
      simpa only [f, boolPoint_apply] using sum_boolPoint_eq_hammingWeight ℝ x
    have hcard_tot : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) * (n ^ (m - 1) : ℝ) := by
      simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
      have hpow : n ^ m = n * n ^ (m - 1) := by
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨k, rfl⟩
        simp [pow_succ']
      exact_mod_cast hpow
    have hpow_ne : (n ^ (m - 1) : ℝ) ≠ 0 := pow_ne_zero _ hn_pos.ne'
    rw [hsplit, hsum_f, hcard_tot]
    dsimp [p]
    field_simp [hn_pos.ne', hpow_ne]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have htail := hoeffding_binomial_lower_tail μ hindep hX_meas hX_bdd hX_exp
    (k := (m : ℝ) * (p - δ)) (by nlinarith)
  let S : Finset (Fin m → Fin n) := Finset.univ.filter fun π : Fin m → Fin n ↦
    (BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ) ≤ p - δ
  have hset_eq : {π : Fin m → Fin n | ∑ j : Fin m, X j π ≤ (m : ℝ) * (p - δ)} = (S : Set _) := by
    ext π
    change (∑ j : Fin m, X j π ≤ (m : ℝ) * (p - δ)) ↔ π ∈ S
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum_X : ∑ j : Fin m, X j π = (BooleanCircuit.hammingWeight (x ∘ π) : ℝ) := by
      simpa only [X, f, boolPoint_apply, Function.comp_apply] using
        sum_boolPoint_eq_hammingWeight ℝ (x ∘ π)
    rw [hsum_X, div_le_iff₀ hm_pos, mul_comm]
  rw [hset_eq] at htail
  have hμ_S : μ.real (S : Set (Fin m → Fin n)) =
      (S.card : ℝ) / (Fintype.card (Fin m → Fin n) : ℝ) := by
    rw [measureReal_def, measure_finset_eq_sum_singletons μ S]
    simp only [hμ_sing, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
  rw [hμ_S] at htail
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin m → Fin n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard_pos] at htail
  refine htail.trans (le_of_eq ?_)
  congr 2
  field_simp [hm_pos.ne']
  ring

private lemma hammingWeight_not {ι : Type*} [Fintype ι] (x : ι → Bool) :
    (BooleanCircuit.hammingWeight (fun i ↦ !(x i)) : ℝ) =
      (Fintype.card ι : ℝ) - (BooleanCircuit.hammingWeight x : ℝ) := by
  have hsum : ∑ i : ι, (boolBit ℝ (x i) + boolBit ℝ (!(x i))) = (Fintype.card ι : ℝ) := by
    have h1 : ∀ i : ι, boolBit ℝ (x i) + boolBit ℝ (!(x i)) = 1 := fun i ↦ by cases x i <;> simp
    simp [h1]
  rw [Finset.sum_add_distrib] at hsum
  have hw₁ := sum_boolPoint_eq_hammingWeight ℝ x
  have hw₂ := sum_boolPoint_eq_hammingWeight ℝ (fun i ↦ !(x i))
  simp only [boolPoint_apply] at hw₁ hw₂
  linarith

/-- Uniform coordinate subsampling upper-tail bound: the number of maps `π : Fin m → Fin n` with
`|x ∘ π| / m ≥ |x| / n + δ` (`0 ≤ δ`) is at most `exp(-2 m δ^2) * n^m`. -/
theorem subsample_upper_tail_card_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Finset.univ.filter (fun π : Fin m → Fin n ↦
      (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ) + δ ≤
        (BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ))).card : ℝ) ≤
      Real.exp (-2 * (m : ℝ) * δ ^ 2) * (Fintype.card (Fin m → Fin n) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let y : Fin n → Bool := fun i ↦ !(x i)
  have hlow := subsample_lower_tail_card_le hn hm y hδ
  have hfilt : Finset.univ.filter (fun π : Fin m → Fin n ↦
      (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ) + δ ≤
        (BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ)) =
      Finset.univ.filter (fun π : Fin m → Fin n ↦
        (BooleanCircuit.hammingWeight (y ∘ π) : ℝ) / (m : ℝ) ≤
          (BooleanCircuit.hammingWeight y : ℝ) / (n : ℝ) - δ) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hy : (BooleanCircuit.hammingWeight y : ℝ) =
        (n : ℝ) - (BooleanCircuit.hammingWeight x : ℝ) := by
      simpa [y] using hammingWeight_not x
    have hyπ : (BooleanCircuit.hammingWeight (y ∘ π) : ℝ) =
        (m : ℝ) - (BooleanCircuit.hammingWeight (x ∘ π) : ℝ) := by
      simpa [y, Function.comp_def] using hammingWeight_not (x ∘ π)
    rw [hy, hyπ, sub_div, sub_div, div_self hn_pos.ne', div_self hm_pos.ne']
    constructor <;> intro h <;> linarith
  rw [hfilt]
  exact hlow

/-- Two-sided uniform coordinate subsampling concentration: the number of maps `π : Fin m → Fin n`
with `δ ≤ ||x ∘ π| / m - |x| / n|` (`0 ≤ δ`) is at most `2 * exp(-2 m δ^2) * n^m`. -/
theorem subsample_abs_dev_card_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Finset.univ.filter (fun π : Fin m → Fin n ↦
      δ ≤ |(BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ) -
        (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ)|)).card : ℝ) ≤
      2 * Real.exp (-2 * (m : ℝ) * δ ^ 2) * (Fintype.card (Fin m → Fin n) : ℝ) := by
  let S_lo := Finset.univ.filter fun π : Fin m → Fin n ↦
    (BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ) ≤
      (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ) - δ
  let S_hi := Finset.univ.filter fun π : Fin m → Fin n ↦
    (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ) + δ ≤
      (BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ)
  have hsub : Finset.univ.filter (fun π : Fin m → Fin n ↦
      δ ≤ |(BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ) -
        (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ)|) ⊆ S_lo ∪ S_hi := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_abs] at hπ
    simp only [Finset.mem_union, S_lo, S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hπ with h1 | h2
    · right; linarith
    · left; linarith
  have hcard_nat : (Finset.univ.filter (fun π : Fin m → Fin n ↦
      δ ≤ |(BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ) -
        (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ)|)).card ≤ S_lo.card + S_hi.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le S_lo S_hi)
  have hcard_real : ((Finset.univ.filter (fun π : Fin m → Fin n ↦
      δ ≤ |(BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ) -
        (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ)|)).card : ℝ) ≤
      (S_lo.card : ℝ) + (S_hi.card : ℝ) := by exact_mod_cast hcard_nat
  linarith [subsample_lower_tail_card_le hn hm x hδ, subsample_upper_tail_card_le hn hm x hδ]

/-- Subsampling one-tenth of the coordinates (`m = (n + 9) / 10 ≥ n / 10`): for `0 < ε ≤ 1 / 4` and
`a = √10 * √(log(1 / ε))`, the fraction of `π : Fin m → Fin n` with `|x ∘ π| / m ≤ |x| / n - a / √n`
is at most `ε / 4`. -/
theorem subsample_lower_tail_ten_le {n : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    let m := (n + 9) / 10
    let a := Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))
    ((Finset.univ.filter (fun π : Fin m → Fin n ↦
      (BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ) ≤
        (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ) - a / Real.sqrt (n : ℝ))).card : ℝ) ≤
      (ε / 4) * (Fintype.card (Fin m → Fin n) : ℝ) := by
  intro m a
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hm_ten : (n : ℝ) ≤ 10 * (m : ℝ) := by
    have hnat : n ≤ 10 * m := by dsimp [m]; omega
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_ge : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hlog_nonneg : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by linarith)
  have ha_nonneg : 0 ≤ a / Real.sqrt (n : ℝ) := by positivity
  have hlow := subsample_lower_tail_card_le hn hm_pos x ha_nonneg
  refine hlow.trans ?_
  gcongr
  have hsq : (a / Real.sqrt (n : ℝ)) ^ 2 = 10 * Real.log (1 / ε) / (n : ℝ) := by
    dsimp [a]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hlog_nonneg,
      Real.sq_sqrt hn_pos.le]
  have hexp_le : -2 * (m : ℝ) * (a / Real.sqrt (n : ℝ)) ^ 2 ≤ -2 * Real.log (1 / ε) := by
    rw [hsq]
    have h1 : 2 * Real.log (1 / ε) ≤ 2 * (m : ℝ) * (10 * Real.log (1 / ε) / (n : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hn_pos]
      have h2 : 2 * Real.log (1 / ε) * (n : ℝ) ≤ 2 * Real.log (1 / ε) * (10 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hm_ten (by positivity)
      linarith
    linarith
  calc Real.exp (-2 * (m : ℝ) * (a / Real.sqrt (n : ℝ)) ^ 2)
      ≤ Real.exp (-2 * Real.log (1 / ε)) := Real.exp_le_exp.mpr hexp_le
    _ = ε ^ 2 := by
        have hpos_inv : 0 < 1 / ε := by positivity
        rw [show -2 * Real.log (1 / ε) = -(Real.log (1 / ε) + Real.log (1 / ε)) by ring,
          Real.exp_neg, Real.exp_add, Real.exp_log hpos_inv]
        field_simp [hε0.ne']
    _ ≤ ε / 4 := by nlinarith

end HoeffdingAndSubsampling

section RecursiveSubsamplingChain

/-- Next coordinate count `⌈n / 10⌉ = (n + 9) / 10` in the recursive subsampling tower. -/
def subsampleNextLen (n : ℕ) : ℕ := (n + 9) / 10

/-- Definitional unfolding of `Computability.subsampleNextLen`. -/
lemma subsampleNextLen_def (n : ℕ) : subsampleNextLen n = (n + 9) / 10 := by rfl

/-- `subsampleNextLen 0 = 0`. -/
@[simp] lemma subsampleNextLen_zero : subsampleNextLen 0 = 0 := by rfl

private lemma subsampleNextLen_lt {n : ℕ} (hn : 200 < n) : subsampleNextLen n < n := by
  rw [subsampleNextLen_def]; omega

private lemma subsampleNextLen_pos {n : ℕ} (hn : 200 < n) : 0 < subsampleNextLen n := by
  rw [subsampleNextLen_def]; omega

/-- Iterated subsampling dimension after `L` steps. -/
def iterSubsampleLen : ℕ → ℕ → ℕ
  | 0, n => n
  | L + 1, n => iterSubsampleLen L (subsampleNextLen n)

/-- Recursion depth required to shrink `n` variables to at most `200`. -/
def subsampleDepth (n : ℕ) : ℕ :=
  if h : n ≤ 200 then 0
  else
    have hlt : subsampleNextLen n < n := subsampleNextLen_lt (Nat.lt_of_not_ge h)
    subsampleDepth (subsampleNextLen n) + 1
termination_by n

/-- At depth `subsampleDepth n`, `iterSubsampleLen` is at most $200$. -/
lemma iterSubsampleLen_subsampleDepth_le (n : ℕ) :
    iterSubsampleLen (subsampleDepth n) n ≤ 200 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold subsampleDepth
    split_ifs with hle
    · exact hle
    · exact ih (subsampleNextLen n) (subsampleNextLen_lt (Nat.lt_of_not_ge hle))

/-- Finite product space of `L`-step coordinate subsampling chains starting from `n` variables. -/
abbrev ChainSpace : ℕ → ℕ → Type
  | 0, _ => Unit
  | L + 1, n => (Fin (subsampleNextLen n) → Fin n) × ChainSpace L (subsampleNextLen n)

/-- `ChainSpace L n` has decidable equality for all `L, n`. -/
instance instDecidableEqChainSpace (L n : ℕ) : DecidableEq (ChainSpace L n) := by
  induction L generalizing n with
  | zero => exact inferInstance
  | succ L ih =>
    let _ := ih (subsampleNextLen n)
    exact inferInstance

/-- `ChainSpace L n` is finite for all `L, n`. -/
instance instFintypeChainSpace (L n : ℕ) : Fintype (ChainSpace L n) := by
  induction L generalizing n with
  | zero => exact Unit.fintype
  | succ L ih =>
    let _ := ih (subsampleNextLen n)
    exact instFintypeProd (Fin (subsampleNextLen n) → Fin n) (ChainSpace L (subsampleNextLen n))

/-- `ChainSpace 0 n` has cardinality $1$. -/
lemma card_chainSpace_zero_depth (n : ℕ) : Fintype.card (ChainSpace 0 n) = 1 := by rfl

/-- `ChainSpace L n` is nonempty whenever `L = 0` or `0 < n`. -/
lemma chainSpace_nonempty : ∀ (L n : ℕ), (L = 0 ∨ 0 < n) → Nonempty (ChainSpace L n)
  | 0, _, _ => ⟨()⟩
  | L + 1, n, h => by
    rcases h with h0 | hn
    · exact absurd h0 (Nat.succ_ne_zero L)
    · have hm : 0 < subsampleNextLen n := by rw [subsampleNextLen_def]; omega
      rcases chainSpace_nonempty L (subsampleNextLen n) (Or.inr hm) with ⟨rest⟩
      exact ⟨(fun _ ↦ ⟨0, hn⟩, rest)⟩

/-- Per-level sampling accuracy radius `√(10 log(8 / δ)) / √n`. -/
noncomputable def chainStepRadius (δ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (10 * Real.log (8 / δ)) / Real.sqrt (n : ℝ)

/-- Per-level integer interpolation half-width `⌈2 √(10 log(8 / δ)) √n⌉₊`. -/
noncomputable def chainLocalWindow (δ : ℝ) (n : ℕ) : ℕ :=
  ⌈2 * Real.sqrt (10 * Real.log (8 / δ)) * Real.sqrt (n : ℝ)⌉₊

/-- Threshold-independent deterministic goodness predicate on a subsampling chain `ω`: at every
recursive step, the empirical weight of `x ∘ π` deviates from `|x| / n` by strictly less than
`chainStepRadius δ n`. -/
def IsGoodChain : (L n : ℕ) → ℝ → (Fin n → Bool) → ChainSpace L n → Prop
  | 0, n, _, _, _ => n ≤ 200
  | L + 1, n, δ, x, ω =>
    200 < n ∧
      |(BooleanCircuit.hammingWeight (x ∘ ω.1) : ℝ) / (subsampleNextLen n : ℝ) -
        (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ)| < chainStepRadius δ n ∧
      IsGoodChain L (subsampleNextLen n) (δ / 4) (x ∘ ω.1) ω.2

/-- Classical decidability instance for `IsGoodChain`. -/
noncomputable instance instDecidableIsGoodChain (L n : ℕ) (δ : ℝ) (x : Fin n → Bool)
    (ω : ChainSpace L n) : Decidable (IsGoodChain L n δ x ω) := by
  classical exact inferInstance

/-- Shared-chain recursive integer polynomial computing `realThresholdBool θ` on `Fin n → Bool`. -/
noncomputable def chainIntPoly :
    (L n : ℕ) → ℝ → ℝ → ChainSpace L n → MvPolynomial (Fin n) ℤ
  | 0, n, θ, _, _ =>
    weightIntervalPoly ℤ (Fin n) (-1) (n + 1)
      (fun z ↦ if θ * (n : ℝ) ≤ (z : ℝ) then 1 else 0)
  | L + 1, n, θ, δ, ω =>
    let m := subsampleNextLen n
    let s := chainStepRadius δ n
    let M_mid := MvPolynomial.rename ω.1 (chainIntPoly L m θ (δ / 4) ω.2)
    let M_hi := MvPolynomial.rename ω.1 (chainIntPoly L m (θ + s) (δ / 4) ω.2)
    let M_lo := MvPolynomial.rename ω.1 (chainIntPoly L m (θ - s) (δ / 4) ω.2)
    let S := (1 - M_hi) * M_lo
    let A := localThresholdPoly n θ (chainLocalWindow δ n)
    A * S + M_mid * (1 - S)

/-- Base-case unfolding of `chainIntPoly` at recursion level `0`. -/
lemma chainIntPoly_zero (n : ℕ) (θ δ : ℝ) (ω : ChainSpace 0 n) :
    chainIntPoly 0 n θ δ ω =
      weightIntervalPoly ℤ (Fin n) (-1) (n + 1)
        (fun z ↦ if θ * (n : ℝ) ≤ (z : ℝ) then 1 else 0) := by
  rfl

/-- Inductive-step unfolding of `chainIntPoly` at recursion level `L + 1`. -/
lemma chainIntPoly_succ (L n : ℕ) (θ δ : ℝ) (ω : ChainSpace (L + 1) n) :
    chainIntPoly (L + 1) n θ δ ω =
      let m := subsampleNextLen n
      let s := chainStepRadius δ n
      let M_mid := MvPolynomial.rename ω.1 (chainIntPoly L m θ (δ / 4) ω.2)
      let M_hi := MvPolynomial.rename ω.1 (chainIntPoly L m (θ + s) (δ / 4) ω.2)
      let M_lo := MvPolynomial.rename ω.1 (chainIntPoly L m (θ - s) (δ / 4) ω.2)
      let S := (1 - M_hi) * M_lo
      let A := localThresholdPoly n θ (chainLocalWindow δ n)
      A * S + M_mid * (1 - S) := by
  rfl

/-- Simultaneous exactness across ALL thresholds `θ : ℝ`: whenever `IsGoodChain L n δ x ω` holds,
`chainIntPoly L n θ δ ω` evaluates at `x` to `boolBit ℤ (realThresholdBool θ x)` for **every**
real threshold `θ : ℝ`. -/
theorem evalCube_chainIntPoly_of_isGoodChain :
    ∀ {L n : ℕ} {δ : ℝ} {x : Fin n → Bool} {ω : ChainSpace L n},
      IsGoodChain L n δ x ω →
      ∀ θ : ℝ, evalCube (chainIntPoly L n θ δ ω) x = boolBit ℤ (realThresholdBool θ x)
  | 0, n, _, x, _, _, θ => by
    dsimp [chainIntPoly]
    have hlo : (-1 : ℤ) + 1 ≤ (BooleanCircuit.hammingWeight x : ℤ) := by simp
    have hhi : (BooleanCircuit.hammingWeight x : ℤ) ≤ (-1 : ℤ) + (n + 1 : ℕ) := by
      have hw := BooleanCircuit.hammingWeight_le_card x
      rw [Fintype.card_fin] at hw
      push_cast; omega
    rw [evalCube_weightIntervalPoly ℤ (-1) (n + 1) _ hlo hhi]
    simp only [Int.cast_natCast]
    by_cases hθ : θ * (n : ℝ) ≤ (BooleanCircuit.hammingWeight x : ℝ)
    · have hb : realThresholdBool θ x = true :=
        (realThresholdBool_eq_true_iff θ x).mpr (by simpa using hθ)
      rw [hb, boolBit_true, ite_eq_left_iff.mpr fun hn ↦ absurd hθ hn]
    · have hb : realThresholdBool θ x = false :=
        (realThresholdBool_eq_false_iff θ x).mpr (by simpa using lt_of_not_ge hθ)
      rw [hb, boolBit_false, ite_eq_right_iff.mpr fun hy ↦ absurd hy hθ]
  | L + 1, n, δ, x, (π, rest), hgood, θ => by
    rcases hgood with ⟨hn200, hdev, hrest⟩
    have ih := fun τ : ℝ ↦ evalCube_chainIntPoly_of_isGoodChain hrest τ
    let m := subsampleNextLen n
    let s := chainStepRadius δ n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (subsampleNextLen_pos hn200)
    let w : ℝ := (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ)
    let v : ℝ := (BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ)
    rcases abs_lt.mp hdev with ⟨hvw_lo, hvw_hi⟩
    dsimp [chainIntPoly]
    have ih_mid := ih θ
    have ih_hi := ih (θ + chainStepRadius δ n)
    have ih_lo := ih (θ - chainStepRadius δ n)
    simp only [evalCube_add, evalCube_mul, evalCube_sub, evalCube_one, evalCube_rename,
      ih_mid, ih_hi, ih_lo]
    have hhi_iff : realThresholdBool (θ + s) (x ∘ π) = true ↔ θ + s ≤ v := by
      rw [realThresholdBool_eq_true_iff, Fintype.card_fin]
      exact ⟨fun h ↦ (le_div_iff₀ hm_pos).mpr h, fun h ↦ (le_div_iff₀ hm_pos).mp h⟩
    have hlo_iff : realThresholdBool (θ - s) (x ∘ π) = true ↔ θ - s ≤ v := by
      rw [realThresholdBool_eq_true_iff, Fintype.card_fin]
      exact ⟨fun h ↦ (le_div_iff₀ hm_pos).mpr h, fun h ↦ (le_div_iff₀ hm_pos).mp h⟩
    have hmid_iff : realThresholdBool θ (x ∘ π) = true ↔ θ ≤ v := by
      rw [realThresholdBool_eq_true_iff, Fintype.card_fin]
      exact ⟨fun h ↦ (le_div_iff₀ hm_pos).mpr h, fun h ↦ (le_div_iff₀ hm_pos).mp h⟩
    have hx_iff : realThresholdBool θ x = true ↔ θ ≤ w := by
      rw [realThresholdBool_eq_true_iff, Fintype.card_fin]
      exact ⟨fun h ↦ (le_div_iff₀ hn_pos).mpr h, fun h ↦ (le_div_iff₀ hn_pos).mp h⟩
    by_cases bhi : realThresholdBool (θ + s) (x ∘ π) = true
    · have hv_hi : θ + s ≤ v := hhi_iff.mp bhi
      have bmid : realThresholdBool θ (x ∘ π) = true := hmid_iff.mpr (by linarith)
      have bx : realThresholdBool θ x = true := hx_iff.mpr (by linarith)
      dsimp only [m, s] at bhi bmid ⊢
      rw [bhi, bmid, bx]; simp
    · simp only [Bool.not_eq_true] at bhi
      have hv_lt_hi : v < θ + s := lt_of_not_ge (mt hhi_iff.mpr (by simp [bhi]))
      by_cases blo : realThresholdBool (θ - s) (x ∘ π) = true
      · have hv_lo : θ - s ≤ v := hlo_iff.mp blo
        have hclose_w : |w - θ| ≤ 2 * s := abs_le.mpr ⟨by linarith, by linarith⟩
        have hclose_wt :
            |(BooleanCircuit.hammingWeight x : ℝ) - θ * (n : ℝ)| ≤
              (chainLocalWindow δ n : ℝ) := by
          have h1 : |(BooleanCircuit.hammingWeight x : ℝ) - θ * (n : ℝ)| = |w - θ| * (n : ℝ) := by
            have heq : (BooleanCircuit.hammingWeight x : ℝ) - θ * (n : ℝ) =
                (w - θ) * (n : ℝ) := by dsimp [w]; field_simp [hn_pos.ne']
            rw [heq, abs_mul, abs_of_pos hn_pos]
          have h2 : |w - θ| * (n : ℝ) ≤ 2 * s * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hclose_w hn_pos.le
          have h3 : 2 * s * (n : ℝ) =
              2 * Real.sqrt (10 * Real.log (8 / δ)) * Real.sqrt (n : ℝ) := by
            have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            refine mul_left_cancel₀ hsn_ne ?_
            dsimp [s, chainStepRadius]
            field_simp [hsn_ne]
            rw [Real.sq_sqrt hn_pos.le]
            ring
          have h4 : 2 * Real.sqrt (10 * Real.log (8 / δ)) * Real.sqrt (n : ℝ) ≤
              (chainLocalWindow δ n : ℝ) := Nat.le_ceil _
          linarith
        have hA := evalCube_localThresholdPoly θ (chainLocalWindow δ n) hclose_wt
        dsimp only [m, s] at bhi blo ⊢
        rw [bhi, blo, hA]; simp
      · simp only [Bool.not_eq_true] at blo
        have hv_lt_lo : v < θ - s := lt_of_not_ge (mt hlo_iff.mpr (by simp [blo]))
        have bmid : realThresholdBool θ (x ∘ π) = false :=
          Bool.eq_false_iff.mpr (mt hmid_iff.mp (not_le_of_gt (by linarith)))
        have bx : realThresholdBool θ x = false :=
          Bool.eq_false_iff.mpr (mt hx_iff.mp (not_le_of_gt (by linarith)))
        dsimp only [m, s] at bhi blo bmid ⊢
        rw [bhi, blo, bmid, bx]; simp

/-- Failure count bound for `IsGoodChain`: if `L` shrinks `n` to at most `200` and `0 < δ ≤ 1`,
at most `(δ / 3) * |ChainSpace L n|` chains fail `IsGoodChain L n δ x`. -/
theorem badChain_card_le :
    ∀ (L n : ℕ) {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ (x : Fin n → Bool),
      iterSubsampleLen L n ≤ 200 →
      (∀ t < L, 200 < iterSubsampleLen t n) →
      ((Finset.univ.filter (fun ω : ChainSpace L n ↦ ¬ IsGoodChain L n δ x ω)).card : ℝ) ≤
        (δ / 3) * (Fintype.card (ChainSpace L n) : ℝ) := by
  intro L
  induction L with
  | zero =>
    intro n δ hδ0 _ x hiter _
    have hgood : ∀ ω : ChainSpace 0 n, IsGoodChain 0 n δ x ω := fun _ ↦ hiter
    have hempty :
        Finset.univ.filter (fun ω : ChainSpace 0 n ↦ ¬ IsGoodChain 0 n δ x ω) = ∅ := by
      ext ω; simp [hgood ω]
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  | succ L ih =>
    intro n δ hδ0 hδ1 x hiter hgt
    have hn200 : 200 < n := hgt 0 (Nat.zero_lt_succ L)
    have hn_pos : 0 < n := by omega
    let m := subsampleNextLen n
    have hm_pos : 0 < m := subsampleNextLen_pos hn200
    let s := chainStepRadius δ n
    have h8 : (8 : ℝ) ≤ 8 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hlog8_pos : 0 < Real.log (8 / δ) := Real.log_pos (by linarith)
    have hs_nonneg : 0 ≤ s := by dsimp [s, chainStepRadius]; positivity
    let BadStep : Finset (Fin m → Fin n) := Finset.univ.filter fun π : Fin m → Fin n ↦
      s ≤ |(BooleanCircuit.hammingWeight (x ∘ π) : ℝ) / (m : ℝ) -
        (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ)|
    have hstep_card : (BadStep.card : ℝ) ≤ (δ / 4) * (Fintype.card (Fin m → Fin n) : ℝ) := by
      have hdev := subsample_abs_dev_card_le hn_pos hm_pos x hs_nonneg
      refine hdev.trans ?_
      gcongr
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hm_ten : (n : ℝ) ≤ 10 * (m : ℝ) := by
        have hnat : n ≤ 10 * m := by dsimp [m]; rw [subsampleNextLen_def]; omega
        exact_mod_cast hnat
      have hsq : s ^ 2 = 10 * Real.log (8 / δ) / (n : ℝ) := by
        dsimp [s, chainStepRadius]
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_r.le]
      have hexp_le : -2 * (m : ℝ) * s ^ 2 ≤ -Real.log (8 / δ) := by
        rw [hsq]
        have h1 : Real.log (8 / δ) ≤ 2 * (m : ℝ) * (10 * Real.log (8 / δ) / (n : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hn_r]
          have h2 : Real.log (8 / δ) * (n : ℝ) ≤ 2 * (m : ℝ) * (10 * Real.log (8 / δ)) := by
            nlinarith
          linarith
        linarith
      calc 2 * Real.exp (-2 * (m : ℝ) * s ^ 2)
          ≤ 2 * Real.exp (-Real.log (8 / δ)) := by gcongr
        _ = 2 * (δ / 8) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        _ = δ / 4 := by ring
    let BadRec : (Fin m → Fin n) → Finset (ChainSpace L m) := fun π ↦
      Finset.univ.filter fun rest : ChainSpace L m ↦ ¬ IsGoodChain L m (δ / 4) (x ∘ π) rest
    have hrec_card : ∀ π : Fin m → Fin n,
        ((BadRec π).card : ℝ) ≤ (δ / 12) * (Fintype.card (ChainSpace L m) : ℝ) := by
      intro π
      have hih := ih m (by positivity : 0 < δ / 4) (by linarith : δ / 4 ≤ 1) (x ∘ π)
        hiter (fun t ht ↦ hgt (t + 1) (Nat.succ_lt_succ ht))
      dsimp [BadRec]
      linarith
    have hcard_nat :
        (Finset.univ.filter (fun ω : ChainSpace (L + 1) n ↦ ¬ IsGoodChain (L + 1) n δ x ω)).card ≤
          BadStep.card * Fintype.card (ChainSpace L m) +
            ∑ π : Fin m → Fin n, (BadRec π).card := by
      let AllBad :=
        Finset.univ.filter (fun ω : ChainSpace (L + 1) n ↦ ¬ IsGoodChain (L + 1) n δ x ω)
      have hpart : AllBad.card ≤
          (AllBad.filter (fun ω ↦ ω.1 ∈ BadStep)).card +
            (AllBad.filter (fun ω ↦ ω.1 ∉ BadStep)).card := by
        classical
        have haux : ∀ T : Finset (ChainSpace (L + 1) n),
            T.card ≤ (T.filter (fun ω ↦ ω.1 ∈ BadStep)).card +
              (T.filter (fun ω ↦ ω.1 ∉ BadStep)).card := by
          intro T
          induction T using Finset.induction with
          | empty => simp
          | insert a u ha ihT =>
            rw [Finset.card_insert_of_notMem ha]
            by_cases hmem : a.1 ∈ BadStep <;>
              simp only [Finset.filter_insert, hmem, not_true_eq_false, not_false_eq_true,
                ↓reduceIte]
            · have ha1 : a ∉ u.filter (fun ω ↦ ω.1 ∈ BadStep) :=
                fun hm ↦ ha (Finset.mem_filter.mp hm).1
              rw [Finset.card_insert_of_notMem ha1]; omega
            · have ha2 : a ∉ u.filter (fun ω ↦ ω.1 ∉ BadStep) :=
                fun hm ↦ ha (Finset.mem_filter.mp hm).1
              rw [Finset.card_insert_of_notMem ha2]; omega
        exact haux AllBad
      refine hpart.trans (Nat.add_le_add ?_ ?_)
      · have hsub₁ : AllBad.filter (fun ω ↦ ω.1 ∈ BadStep) ⊆
            BadStep ×ˢ (Finset.univ : Finset (ChainSpace L m)) := by
          intro ω hω
          exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hω).2, Finset.mem_univ ω.2⟩
        have hle₁ := Finset.card_le_card hsub₁
        have hprod₁ : (BadStep ×ˢ (Finset.univ : Finset (ChainSpace L m))).card =
            BadStep.card * Fintype.card (ChainSpace L m) := by
          rw [Finset.card_product, Finset.card_univ]
        omega
      · let SigMap : Finset (ChainSpace (L + 1) n) :=
          ((Finset.univ : Finset (Fin m → Fin n)).sigma BadRec).map
            ⟨fun p ↦ (p.1, p.2), fun p₁ p₂ h ↦ by
              rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
              rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl⟩
        have hsub₂ : AllBad.filter (fun ω ↦ ω.1 ∉ BadStep) ⊆ SigMap := by
          intro ω hω
          rcases Finset.mem_filter.mp hω with ⟨hω_bad, hnot_step⟩
          have hω_bad' : ¬ IsGoodChain (L + 1) n δ x ω := by
            classical
            dsimp only [AllBad] at hω_bad
            exact (Finset.mem_filter.mp hω_bad).2
          have hlt_s : |(BooleanCircuit.hammingWeight (x ∘ ω.1) : ℝ) / (m : ℝ) -
              (BooleanCircuit.hammingWeight x : ℝ) / (n : ℝ)| < s := by
            simp only [BadStep, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_step
            exact hnot_step
          have hbad2 : ¬ IsGoodChain L m (δ / 4) (x ∘ ω.1) ω.2 := fun hg2 ↦
            hω_bad' ⟨hn200, hlt_s, hg2⟩
          refine Finset.mem_map.mpr ⟨⟨ω.1, ω.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩,
            Prod.eta ω⟩
          classical
          dsimp only [BadRec]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad2⟩
        exact (Finset.card_le_card hsub₂).trans_eq (by rw [Finset.card_map, Finset.card_sigma])
    have hcard_r :
        ((Finset.univ.filter (fun ω : ChainSpace (L + 1) n ↦
            ¬ IsGoodChain (L + 1) n δ x ω)).card : ℝ) ≤
          (BadStep.card : ℝ) * (Fintype.card (ChainSpace L m) : ℝ) +
            ∑ π : Fin m → Fin n, ((BadRec π).card : ℝ) := by exact_mod_cast hcard_nat
    have hsum_rec : (∑ π : Fin m → Fin n, ((BadRec π).card : ℝ)) ≤
        (Fintype.card (Fin m → Fin n) : ℝ) * ((δ / 12) * (Fintype.card (ChainSpace L m) : ℝ)) := by
      calc (∑ π : Fin m → Fin n, ((BadRec π).card : ℝ))
          ≤ ∑ _π : Fin m → Fin n, (δ / 12) * (Fintype.card (ChainSpace L m) : ℝ) :=
            Finset.sum_le_sum fun π _ ↦ hrec_card π
        _ = (Fintype.card (Fin m → Fin n) : ℝ) *
              ((δ / 12) * (Fintype.card (ChainSpace L m) : ℝ)) := by simp
    have hprod_card : (Fintype.card (ChainSpace (L + 1) n) : ℝ) =
        (Fintype.card (Fin m → Fin n) : ℝ) * (Fintype.card (ChainSpace L m) : ℝ) := by
      have hc : Fintype.card (ChainSpace (L + 1) n) =
          Fintype.card (Fin m → Fin n) * Fintype.card (ChainSpace L m) :=
        Fintype.card_prod _ _
      exact_mod_cast hc
    have hstep_mul : (BadStep.card : ℝ) * (Fintype.card (ChainSpace L m) : ℝ) ≤
        (δ / 4) * (Fintype.card (Fin m → Fin n) : ℝ) * (Fintype.card (ChainSpace L m) : ℝ) :=
      mul_le_mul_of_nonneg_right hstep_card (Nat.cast_nonneg _)
    rw [hprod_card]
    linarith

private lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

/-- Inductive total-degree bound for `chainIntPoly`: when `0 < n`, `0 < δ ≤ 1`, and `L` shrinks `n`
to at most `200`, `(chainIntPoly L n θ δ ω).totalDegree ≤ 200 * √(n * log(4^20 / δ))`. -/
theorem totalDegree_chainIntPoly_le :
    ∀ (L n : ℕ) {δ : ℝ}, 0 < n → 0 < δ → δ ≤ 1 →
      iterSubsampleLen L n ≤ 200 →
      (∀ t < L, 200 < iterSubsampleLen t n) →
      ∀ (θ : ℝ) (ω : ChainSpace L n),
      ((chainIntPoly L n θ δ ω).totalDegree : ℝ) ≤
        200 * Real.sqrt ((n : ℝ) * Real.log (4 ^ 20 / δ)) := by
  intro L
  induction L with
  | zero =>
    intro n δ hn hδ0 _ hiter _ θ ω
    dsimp [chainIntPoly]
    let g0 : ℤ → ℤ := fun z ↦ if θ * (n : ℝ) ≤ (z : ℝ) then 1 else 0
    have hdeg_nat : (weightIntervalPoly ℤ (Fin n) (-1) (n + 1) g0).totalDegree ≤ n :=
      (totalDegree_weightIntervalPoly_le ℤ (Fin n) (-1) (n + 1) g0).trans (by omega)
    have hdeg_r : ((weightIntervalPoly ℤ (Fin n) (-1) (n + 1) g0).totalDegree : ℝ) ≤ 200 := by
      exact_mod_cast hdeg_nat.trans hiter
    have hlog_ge : (20 : ℝ) ≤ Real.log (4 ^ 20 / δ) := by
      have h1 : (4 : ℝ) ^ 20 ≤ 4 ^ 20 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
      have h2 : Real.log ((4 : ℝ) ^ 20) ≤ Real.log (4 ^ 20 / δ) :=
        Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith [log_four_gt_one]
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hprod_ge : (1 : ℝ) ≤ (n : ℝ) * Real.log (4 ^ 20 / δ) := by nlinarith
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (4 ^ 20 / δ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hprod_ge
    linarith
  | succ L ih =>
    intro n δ _ hδ0 hδ1 hiter hgt θ ω
    have hn200 : 200 < n := hgt 0 (Nat.zero_lt_succ L)
    let m := subsampleNextLen n
    have hm_pos : 0 < m := subsampleNextLen_pos hn200
    let U := Real.log (4 ^ 20 / δ)
    let U' := Real.log (4 ^ 20 / (δ / 4))
    have hlog4 := log_four_gt_one
    have hU_ge : 20 * Real.log 4 ≤ U := by
      dsimp [U]
      have h1 : (4 ^ 20 : ℝ) ≤ 4 ^ 20 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      simpa using h2
    have hU'_eq : U' = Real.log 4 + U := by
      dsimp [U', U]
      rw [show (4 ^ 20 : ℝ) / (δ / 4) = 4 * (4 ^ 20 / δ) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    have hU'_le : 20 * U' ≤ 21 * U := by linarith
    have hm_le : 201 * (m : ℝ) ≤ 21 * (n : ℝ) := by
      have hnat : 201 * m ≤ 21 * n := by dsimp [m]; rw [subsampleNextLen_def]; omega
      exact_mod_cast hnat
    have hU_pos : 0 < U := by linarith
    have hprod_nine : 9 * ((m : ℝ) * U') ≤ (n : ℝ) * U := by
      have hmul := mul_le_mul hm_le hU'_le (by linarith) (by positivity)
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h4020 : 4020 * ((m : ℝ) * U') ≤ 441 * ((n : ℝ) * U) := by linarith
      have hnU_nn : 0 ≤ (n : ℝ) * U := mul_nonneg hn_nn hU_pos.le
      linarith
    have hsqrt_third : Real.sqrt ((m : ℝ) * U') ≤ Real.sqrt ((n : ℝ) * U) / 3 := by
      have h9 : 3 * Real.sqrt ((m : ℝ) * U') = Real.sqrt (9 * ((m : ℝ) * U')) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_mul (by norm_num)]
        ring_nf
      have hle := Real.sqrt_le_sqrt hprod_nine
      linarith
    dsimp only [U'] at hsqrt_third
    have hrec := fun τ : ℝ ↦
      ih m hm_pos (by positivity : 0 < δ / 4) (by linarith : δ / 4 ≤ 1)
        hiter (fun t ht ↦ hgt (t + 1) (Nat.succ_lt_succ ht)) τ ω.2
    let s := chainStepRadius δ n
    let M_mid := MvPolynomial.rename ω.1 (chainIntPoly L m θ (δ / 4) ω.2)
    let M_hi := MvPolynomial.rename ω.1 (chainIntPoly L m (θ + s) (δ / 4) ω.2)
    let M_lo := MvPolynomial.rename ω.1 (chainIntPoly L m (θ - s) (δ / 4) ω.2)
    let S := (1 - M_hi) * M_lo
    let A := localThresholdPoly n θ (chainLocalWindow δ n)
    have hd_mid : (M_mid.totalDegree : ℝ) ≤ 200 * Real.sqrt ((n : ℝ) * U) / 3 := by
      have h1r : (M_mid.totalDegree : ℝ) ≤
          ((chainIntPoly L m θ (δ / 4) ω.2).totalDegree : ℝ) :=
        Nat.cast_le.mpr (MvPolynomial.totalDegree_rename_le ω.1 _)
      linarith [hrec θ]
    have hd_hi : (M_hi.totalDegree : ℝ) ≤ 200 * Real.sqrt ((n : ℝ) * U) / 3 := by
      have h1r : (M_hi.totalDegree : ℝ) ≤
          ((chainIntPoly L m (θ + s) (δ / 4) ω.2).totalDegree : ℝ) :=
        Nat.cast_le.mpr (MvPolynomial.totalDegree_rename_le ω.1 _)
      linarith [hrec (θ + s)]
    have hd_lo : (M_lo.totalDegree : ℝ) ≤ 200 * Real.sqrt ((n : ℝ) * U) / 3 := by
      have h1r : (M_lo.totalDegree : ℝ) ≤
          ((chainIntPoly L m (θ - s) (δ / 4) ω.2).totalDegree : ℝ) :=
        Nat.cast_le.mpr (MvPolynomial.totalDegree_rename_le ω.1 _)
      linarith [hrec (θ - s)]
    have hd_1hi : ((1 - M_hi).totalDegree : ℝ) ≤ 200 * Real.sqrt ((n : ℝ) * U) / 3 := by
      have h1 : (1 - M_hi).totalDegree ≤ M_hi.totalDegree := by
        rw [sub_eq_add_neg]
        exact (MvPolynomial.totalDegree_add 1 (-M_hi)).trans (max_le (by simp) (by simp))
      have h1r : ((1 - M_hi).totalDegree : ℝ) ≤ (M_hi.totalDegree : ℝ) := Nat.cast_le.mpr h1
      linarith
    have hd_S : (S.totalDegree : ℝ) ≤ 400 * Real.sqrt ((n : ℝ) * U) / 3 := by
      have h1r : (S.totalDegree : ℝ) ≤
          (((1 - M_hi).totalDegree + M_lo.totalDegree : ℕ) : ℝ) :=
        Nat.cast_le.mpr (MvPolynomial.totalDegree_mul (1 - M_hi) M_lo)
      push_cast at h1r
      linarith
    have hd_1S : ((1 - S).totalDegree : ℝ) ≤ 400 * Real.sqrt ((n : ℝ) * U) / 3 := by
      have h1 : (1 - S).totalDegree ≤ S.totalDegree := by
        rw [sub_eq_add_neg]
        exact (MvPolynomial.totalDegree_add 1 (-S)).trans (max_le (by simp) (by simp))
      have h1r : ((1 - S).totalDegree : ℝ) ≤ (S.totalDegree : ℝ) := by exact_mod_cast h1
      linarith
    have h8pos : 0 < Real.log (8 / δ) := by
      refine Real.log_pos ?_
      rw [lt_div_iff₀ hδ0]; linarith
    have hd_A : (A.totalDegree : ℝ) ≤ 18 * Real.sqrt ((n : ℝ) * U) := by
      have hA_r : (A.totalDegree : ℝ) ≤ 2 * (chainLocalWindow δ n : ℝ) := by
        exact_mod_cast totalDegree_localThresholdPoly_le n θ (chainLocalWindow δ n)
      have hceil_lt : (chainLocalWindow δ n : ℝ) ≤
          2 * Real.sqrt (10 * Real.log (8 / δ)) * Real.sqrt (n : ℝ) + 1 := by
        dsimp [chainLocalWindow]
        exact (Nat.ceil_lt_add_one (by positivity)).le
      have hlog8_le_U : Real.log (8 / δ) ≤ U := by
        dsimp [U]
        exact Real.log_le_log (by positivity) (by rw [div_le_div_iff_of_pos_right hδ0]; norm_num)
      have hsqrt_10 : Real.sqrt (10 * Real.log (8 / δ)) * Real.sqrt (n : ℝ) ≤
          4 * Real.sqrt ((n : ℝ) * U) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hle16 : 10 * Real.log (8 / δ) * (n : ℝ) ≤ 16 * ((n : ℝ) * U) := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        calc Real.sqrt (10 * Real.log (8 / δ) * (n : ℝ))
            ≤ Real.sqrt (16 * ((n : ℝ) * U)) := Real.sqrt_le_sqrt hle16
          _ = 4 * Real.sqrt ((n : ℝ) * U) := by
              rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      have hnU_ge_4 : (4 : ℝ) ≤ (n : ℝ) * U := by
        have hn201 : (201 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200
        nlinarith
      have hsqrt_ge_2 : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) * U) := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
          show (2 : ℝ) ^ 2 = 4 by norm_num]
        exact Real.sqrt_le_sqrt hnU_ge_4
      linarith
    change ((A * S + M_mid * (1 - S)).totalDegree : ℝ) ≤ 200 * Real.sqrt ((n : ℝ) * U)
    have htot_nat : (A * S + M_mid * (1 - S)).totalDegree ≤
        max (A.totalDegree + S.totalDegree) (M_mid.totalDegree + (1 - S).totalDegree) :=
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le (le_max_of_le_left (MvPolynomial.totalDegree_mul _ _))
          (le_max_of_le_right (MvPolynomial.totalDegree_mul _ _)))
    have htot_r : ((A * S + M_mid * (1 - S)).totalDegree : ℝ) ≤
        max ((A.totalDegree : ℝ) + (S.totalDegree : ℝ))
          ((M_mid.totalDegree : ℝ) + ((1 - S).totalDegree : ℝ)) := by
      exact_mod_cast htot_nat
    refine htot_r.trans (max_le ?_ ?_) <;> linarith

/-- For every step $t < \mathrm{subsampleDepth}\, n$, `iterSubsampleLen t n` exceeds $200$. -/
lemma iterSubsampleLen_gt_before_subsampleDepth :
    ∀ (n t : ℕ), t < subsampleDepth n → 200 < iterSubsampleLen t n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht
    unfold subsampleDepth at ht
    split_ifs at ht with hle
    · exact absurd ht (Nat.not_lt_zero t)
    · cases t with
      | zero => exact Nat.lt_of_not_ge hle
      | succ t' =>
        exact ih (subsampleNextLen n) (subsampleNextLen_lt (Nat.lt_of_not_ge hle))
          t' (Nat.lt_of_succ_lt_succ ht)

/-- Number of polynomial multiplications executed across the `L`-level threshold recursion tree. -/
def chainMulCount : ℕ → ℕ
  | 0 => 0
  | L + 1 => 3 * chainMulCount L + 3

/-- Closed-form upper bound `2 * chainMulCount L + 3 ≤ 3 ^ (L + 1)` on recursive multiplications. -/
lemma chainMulCount_le_three_pow (L : ℕ) : chainMulCount L ≤ 3 ^ (L + 1) := by
  suffices h2 : 2 * chainMulCount L + 3 ≤ 3 ^ (L + 1) by omega
  induction L with
  | zero => simp [chainMulCount]
  | succ L ih =>
    simp only [chainMulCount]
    calc 2 * (3 * chainMulCount L + 3) + 3
        = 3 * (2 * chainMulCount L + 3) := by ring
      _ ≤ 3 * 3 ^ (L + 1) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (L + 2) := by ring

/-- Logarithmic upper bound `subsampleDepth n ≤ Nat.log 2 n` on the subsampling recursion depth. -/
lemma subsampleDepth_le_log_two (n : ℕ) : subsampleDepth n ≤ Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold subsampleDepth
    split_ifs with hle
    · exact Nat.zero_le _
    · have hn200 : 200 < n := Nat.lt_of_not_ge hle
      have hlt : subsampleNextLen n < n := subsampleNextLen_lt hn200
      have hhalf : 2 * subsampleNextLen n ≤ n := by rw [subsampleNextLen_def]; omega
      have hm_pos : 0 < subsampleNextLen n := subsampleNextLen_pos hn200
      have hlog : Nat.log 2 (subsampleNextLen n) + 1 ≤ Nat.log 2 n := by
        calc Nat.log 2 (subsampleNextLen n) + 1
            = Nat.log 2 (2 * subsampleNextLen n) := by
              rw [mul_comm, Nat.log_mul_base (by omega) (Nat.ne_of_gt hm_pos)]
          _ ≤ Nat.log 2 n := Nat.log_mono_right hhalf
      have hih := ih (subsampleNextLen n) hlt
      exact (Nat.add_le_add_right hih 1).trans hlog

end RecursiveSubsamplingChain

section SymmetricDecompositionAndMainTheorems

/-- A Boolean function `f : (ι → Bool) → Bool` is symmetric if its value depends solely on the
Hamming weight `BooleanCircuit.hammingWeight x`. -/
def IsSymmetricBool {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : Prop :=
  ∃ g : ℕ → Bool, ∀ x : ι → Bool, f x = g (BooleanCircuit.hammingWeight x)

/-- Definitional unfolding of `Computability.IsSymmetricBool`. -/
lemma isSymmetricBool_def {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    IsSymmetricBool f = ∃ g : ℕ → Bool, ∀ x : ι → Bool, f x = g (BooleanCircuit.hammingWeight x) :=
  by rfl

/-- Upward transition weights `A = {1 ≤ i ≤ n | g i = true ∧ g (i - 1) = false}`. -/
def upwardWeightTransitions (n : ℕ) (g : ℕ → Bool) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun i ↦ g i = true ∧ g (i - 1) = false

/-- Membership characterization for `upwardWeightTransitions`. -/
@[simp] lemma mem_upwardWeightTransitions_iff {n i : ℕ} {g : ℕ → Bool} :
    i ∈ upwardWeightTransitions n g ↔ (1 ≤ i ∧ i ≤ n) ∧ g i = true ∧ g (i - 1) = false := by
  simp [upwardWeightTransitions]

/-- Downward transition weights `B = {1 ≤ i ≤ n | g i = false ∧ g (i - 1) = true}`. -/
def downwardWeightTransitions (n : ℕ) (g : ℕ → Bool) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun i ↦ g i = false ∧ g (i - 1) = true

/-- Membership characterization for `downwardWeightTransitions`. -/
@[simp] lemma mem_downwardWeightTransitions_iff {n i : ℕ} {g : ℕ → Bool} :
    i ∈ downwardWeightTransitions n g ↔ (1 ≤ i ∧ i ≤ n) ∧ g i = false ∧ g (i - 1) = true := by
  simp [downwardWeightTransitions]

/-- Exact signed threshold decomposition of any Hamming-weight profile `g`:
`g(|x|) = g(0) + ∑_{i ∈ A} TH_i(x) - ∑_{j ∈ B} TH_j(x)` for every `x : Fin n → Bool`, where `A` is
the set of upward transitions (`0 → 1`) and `B` is the set of downward transitions (`1 → 0`). -/
theorem symmetric_eq_upward_sub_downward_thresholds (n : ℕ) (g : ℕ → Bool) (x : Fin n → Bool) :
    boolBit ℤ (g (BooleanCircuit.hammingWeight x)) =
      boolBit ℤ (g 0) +
        (∑ i ∈ upwardWeightTransitions n g, boolBit ℤ (BooleanCircuit.thresholdFunc i x)) -
        (∑ j ∈ downwardWeightTransitions n g, boolBit ℤ (BooleanCircuit.thresholdFunc j x)) := by
  have hw_le : BooleanCircuit.hammingWeight x ≤ n := by
    simpa using BooleanCircuit.hammingWeight_le_card x
  have hup : ∑ i ∈ upwardWeightTransitions n g, boolBit ℤ (BooleanCircuit.thresholdFunc i x) =
      ∑ i ∈ (Finset.Icc 1 (BooleanCircuit.hammingWeight x)).filter
        (fun i ↦ g i = true ∧ g (i - 1) = false), (1 : ℤ) := by
    rw [upwardWeightTransitions]
    have hterm : ∀ i ∈ (Finset.Icc 1 n).filter (fun i ↦ g i = true ∧ g (i - 1) = false),
        boolBit ℤ (BooleanCircuit.thresholdFunc i x) =
          if i ≤ BooleanCircuit.hammingWeight x then 1 else 0 := by
      intro i _
      rw [BooleanCircuit.thresholdFunc_def]
      by_cases hiw : i ≤ BooleanCircuit.hammingWeight x <;> simp [hiw]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨h1, _⟩, hp⟩, hiw⟩ ↦ ⟨⟨h1, hiw⟩, hp⟩,
      fun ⟨⟨h1, hiw⟩, hp⟩ ↦ ⟨⟨⟨h1, hiw.trans hw_le⟩, hp⟩, hiw⟩⟩
  have hdn : ∑ j ∈ downwardWeightTransitions n g, boolBit ℤ (BooleanCircuit.thresholdFunc j x) =
      ∑ j ∈ (Finset.Icc 1 (BooleanCircuit.hammingWeight x)).filter
        (fun j ↦ g j = false ∧ g (j - 1) = true), (1 : ℤ) := by
    rw [downwardWeightTransitions]
    have hterm : ∀ j ∈ (Finset.Icc 1 n).filter (fun j ↦ g j = false ∧ g (j - 1) = true),
        boolBit ℤ (BooleanCircuit.thresholdFunc j x) =
          if j ≤ BooleanCircuit.hammingWeight x then 1 else 0 := by
      intro j _
      rw [BooleanCircuit.thresholdFunc_def]
      by_cases hjw : j ≤ BooleanCircuit.hammingWeight x <;> simp [hjw]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨h1, _⟩, hp⟩, hjw⟩ ↦ ⟨⟨h1, hjw⟩, hp⟩,
      fun ⟨⟨h1, hjw⟩, hp⟩ ↦ ⟨⟨⟨h1, hjw.trans hw_le⟩, hp⟩, hjw⟩⟩
  rw [hup, hdn]
  generalize BooleanCircuit.hammingWeight x = w
  clear hw_le hup hdn x
  induction w with
  | zero =>
    have he₁ : (Finset.Icc 1 0).filter (fun i ↦ g i = true ∧ g (i - 1) = false) = ∅ := by
      ext i; simp
    have he₂ : (Finset.Icc 1 0).filter (fun j ↦ g j = false ∧ g (j - 1) = true) = ∅ := by
      ext j; simp
    rw [he₁, he₂]; simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.filter_insert, Finset.filter_insert]
    cases hgk : g k <;> cases hgk1 : g (k + 1)
    · simp only [hgk, Nat.add_sub_cancel, Bool.false_eq_true, and_false, false_and, ↓reduceIte]
      simpa [hgk] using ih
    · simp only [hgk, Nat.add_sub_cancel, and_self, Bool.true_eq_false, false_and, ↓reduceIte]
      have hn1 : k + 1 ∉ (Finset.Icc 1 k).filter (fun i ↦ g i = true ∧ g (i - 1) = false) :=
        fun hm ↦ hnotmem (Finset.mem_filter.mp hm).1
      rw [Finset.sum_insert hn1]
      simp only [hgk] at ih
      simp only [boolBit_true, boolBit_false] at ih ⊢
      linarith
    · simp only [hgk, Nat.add_sub_cancel, Bool.false_eq_true, false_and, and_self, ↓reduceIte]
      have hn2 : k + 1 ∉ (Finset.Icc 1 k).filter (fun j ↦ g j = false ∧ g (j - 1) = true) :=
        fun hm ↦ hnotmem (Finset.mem_filter.mp hm).1
      rw [Finset.sum_insert hn2]
      simp only [hgk] at ih
      simp only [boolBit_true, boolBit_false] at ih ⊢
      linarith
    · simp only [hgk, Nat.add_sub_cancel, Bool.true_eq_false, false_and, and_false, ↓reduceIte]
      simpa [hgk] using ih

/-- Explicit $O(\sqrt{n \log(1/\varepsilon)})$ degree bound `⌊1400 * √(n * log(1 / ε))⌋₊` for
`ε ≤ 1 / 2` (and `0` for `ε > 1 / 2`). -/
noncomputable def thresholdDegreeBound (n : ℕ) (ε : ℝ) : ℕ :=
  if ε ≤ 1 / 2 then ⌊1400 * Real.sqrt ((n : ℝ) * Real.log (1 / ε))⌋₊ else 0

/-- Real upper bound on `thresholdDegreeBound n ε` for `0 < ε`. -/
lemma thresholdDegreeBound_le_real (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (thresholdDegreeBound n ε : ℝ) ≤
      1400 * Real.sqrt ((n : ℝ) * max (Real.log (1 / ε)) 0) := by
  unfold thresholdDegreeBound
  classical
  split_ifs with hle
  · have hge2 : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by linarith)
    rw [max_eq_left hlog_nn]
    exact Nat.floor_le (by positivity)
  · rw [Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

private lemma chainIntPoly_top_totalDegree_le (n : ℕ) (θ : ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (ω : ChainSpace (subsampleDepth n) n) :
    (chainIntPoly (subsampleDepth n) n θ ε ω).totalDegree ≤ thresholdDegreeBound n ε := by
  unfold thresholdDegreeBound
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hε2 hn]
  by_cases hn0 : n = 0
  · subst hn0
    have hd0 : subsampleDepth 0 = 0 := by unfold subsampleDepth; simp
    revert ω
    rw [hd0]
    intro ω
    dsimp [chainIntPoly]
    exact (totalDegree_weightIntervalPoly_le ℤ (Fin 0) (-1) 1 _).trans (Nat.zero_le _)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hdeg_r := totalDegree_chainIntPoly_le (subsampleDepth n) n hn_pos hε0
    (by linarith : ε ≤ 1) (iterSubsampleLen_subsampleDepth_le n)
    (iterSubsampleLen_gt_before_subsampleDepth n) θ ω
  have hge2 : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) hge2
  have hU_le : Real.log (4 ^ 20 / ε) ≤ 49 * Real.log (1 / ε) := by
    have hrew : (4 ^ 20 : ℝ) / ε = (2 : ℝ) ^ 40 * (1 / ε) := by
      rw [div_eq_mul_one_div]; norm_num
    rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith
  have hprod_le : (n : ℝ) * Real.log (4 ^ 20 / ε) ≤ 49 * ((n : ℝ) * Real.log (1 / ε)) :=
    mul_le_mul_of_nonneg_left hU_le (Nat.cast_nonneg n) |>.trans_eq (by ring)
  have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log (4 ^ 20 / ε)) ≤
      7 * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) := by
    calc Real.sqrt ((n : ℝ) * Real.log (4 ^ 20 / ε))
        ≤ Real.sqrt (49 * ((n : ℝ) * Real.log (1 / ε))) := Real.sqrt_le_sqrt hprod_le
      _ = 7 * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) := by
          rw [Real.sqrt_mul (by norm_num), show (49 : ℝ) = 7 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have h1400 : ((chainIntPoly (subsampleDepth n) n θ ε ω).totalDegree : ℝ) ≤
      1400 * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) := by linarith
  exact Nat.le_floor h1400

private lemma chainSpace_top_nonempty (n : ℕ) : Nonempty (ChainSpace (subsampleDepth n) n) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hd0 : subsampleDepth 0 = 0 := by unfold subsampleDepth; simp
    exact chainSpace_nonempty _ _ (Or.inl hd0)
  · exact chainSpace_nonempty _ _ (Or.inr (Nat.pos_of_ne_zero hn0))

/-- Optimal-degree probabilistic polynomial for any real-threshold Boolean function
`realThresholdBool θ` on `n` variables over an arbitrary commutative ring `R`: for every `0 < ε`,
there exists a multilinear probabilistic polynomial over `R` of degree at most
`thresholdDegreeBound n ε = O(√(n log(1/ε)))`, error at most `ε`, and monomial count at most
`∑ k ∈ range (thresholdDegreeBound n ε + 1), n.choose k`. -/
theorem exists_probabilisticPoly_realThreshold (R : Type*) [CommRing R]
    (n : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : PMF (MvPolynomial (Fin n) R),
      IsProbabilisticPoly D (realThresholdBool θ) (thresholdDegreeBound n ε) ε ∧
        ∀ q ∈ D.support, HasMultilinearSupport q ∧
          q.support.card ≤ ∑ k ∈ Finset.range (thresholdDegreeBound n ε + 1), n.choose k := by
  by_cases hε2 : ε ≤ 1 / 2
  · have hne_cs : Nonempty (ChainSpace (subsampleDepth n) n) := chainSpace_top_nonempty n
    let Pℤ : ChainSpace (subsampleDepth n) n → MvPolynomial (Fin n) ℤ :=
      fun ω ↦ chainIntPoly (subsampleDepth n) n θ ε ω
    have hDℤ : IsProbabilisticPoly (uniformSamplePMF Pℤ) (realThresholdBool θ)
        (thresholdDegreeBound n ε) ε := by
      rw [isProbabilisticPoly_uniformSamplePMF_iff]
      refine ⟨fun ω ↦ chainIntPoly_top_totalDegree_le n θ hε hε2 ω, fun x ↦ ?_⟩
      have hbad := badChain_card_le (subsampleDepth n) n hε (by linarith : ε ≤ 1)
        x (iterSubsampleLen_subsampleDepth_le n) (iterSubsampleLen_gt_before_subsampleDepth n)
      have hcard_le : ((Finset.univ.filter (fun ω : ChainSpace (subsampleDepth n) n ↦
          evalCube (Pℤ ω) x ≠ boolBit ℤ (realThresholdBool θ x))).card : ℝ) ≤
          ((Finset.univ.filter
            (fun ω : ChainSpace (subsampleDepth n) n ↦
              ¬ IsGoodChain (subsampleDepth n) n ε x ω)).card : ℝ) := by
        classical
        refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact fun hg ↦ hω (evalCube_chainIntPoly_of_isGoodChain hg θ)
      have hcard_nn : (0 : ℝ) ≤ (Fintype.card (ChainSpace (subsampleDepth n) n) : ℝ) :=
        Nat.cast_nonneg _
      linarith [mul_le_mul_of_nonneg_right (show ε / 3 ≤ ε by linarith) hcard_nn]
    have hDR := (hDℤ.ofInt R).multilin
    refine ⟨_, hDR.1, fun q hq ↦ ⟨hDR.2 q hq, ?_⟩⟩
    have hdeg : q.totalDegree ≤ thresholdDegreeBound n ε :=
      (isProbabilisticPoly_def (R := R) _ _ _ _ ▸ hDR.1).1 q hq
    simpa [Fintype.card_fin] using
      card_support_le_sum_choose_of_hasMultilinearSupport (hDR.2 q hq) hdeg
  · push Not at hε2
    have hcoin := (isProbabilisticPoly_coinFlip (ι := Fin n) (R := R)
      (realThresholdBool θ) hε2.le).mono (Nat.zero_le (thresholdDegreeBound n ε)) le_rfl
    have hmult := hcoin.multilin
    refine ⟨_, hmult.1, fun q hq ↦ ⟨hmult.2 q hq, ?_⟩⟩
    have hdeg : q.totalDegree ≤ thresholdDegreeBound n ε :=
      (isProbabilisticPoly_def (R := R) _ _ _ _ ▸ hmult.1).1 q hq
    simpa [Fintype.card_fin] using
      card_support_le_sum_choose_of_hasMultilinearSupport (hmult.2 q hq) hdeg

/-- Optimal $O(\sqrt{n \log(1/\varepsilon)})$-degree probabilistic polynomial for the $n$-variable
`MAJORITY` function `BooleanCircuit.thresholdFunc ((n + 1) / 2)` over any commutative ring `R`. -/
theorem exists_probabilisticPoly_majority (R : Type*) [CommRing R]
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : PMF (MvPolynomial (Fin n) R),
      IsProbabilisticPoly D (BooleanCircuit.thresholdFunc ((n + 1) / 2))
        (thresholdDegreeBound n ε) ε ∧
        ∀ q ∈ D.support, HasMultilinearSupport q ∧
          q.support.card ≤ ∑ k ∈ Finset.range (thresholdDegreeBound n ε + 1), n.choose k := by
  by_cases hn0 : n = 0
  · subst hn0
    rcases exists_probabilisticPoly_realThreshold R 0 0 hε with ⟨D, hD, hsupp⟩
    have hfun : (BooleanCircuit.thresholdFunc 0 : (Fin 0 → Bool) → Bool) =
        realThresholdBool 0 := by
      ext x
      rw [BooleanCircuit.thresholdFunc_zero]
      exact ((realThresholdBool_eq_true_iff 0 x).mpr (by simp)).symm
    rw [Nat.zero_add, show 1 / 2 = 0 by omega, hfun]
    exact ⟨D, hD, hsupp⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    let θ : ℝ := (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ)
    rcases exists_probabilisticPoly_realThreshold R n θ hε with ⟨D, hD, hsupp⟩
    have hfun : (BooleanCircuit.thresholdFunc ((n + 1) / 2) : (Fin n → Bool) → Bool) =
        realThresholdBool θ := by
      ext x
      apply Bool.eq_iff_iff.mpr
      rw [BooleanCircuit.thresholdFunc_eq_true_iff, realThresholdBool_eq_true_iff, Fintype.card_fin,
        div_mul_cancel₀ _ hn_pos.ne']
      exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
    rw [hfun]
    exact ⟨D, hD, hsupp⟩

/-- Optimal $O(\sqrt{n \log(1/\varepsilon)})$-degree probabilistic polynomial for **every**
symmetric Boolean function `f : (Fin n → Bool) → Bool` over any commutative ring `R`: sharing a
single subsampling chain across all upward and downward weight transitions avoids any union-bound
loss in the number of transitions. -/
theorem exists_probabilisticPoly_symmetric (R : Type*) [CommRing R]
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hsym : IsSymmetricBool f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : PMF (MvPolynomial (Fin n) R),
      IsProbabilisticPoly D f (thresholdDegreeBound n ε) ε ∧
        ∀ q ∈ D.support, HasMultilinearSupport q ∧
          q.support.card ≤ ∑ k ∈ Finset.range (thresholdDegreeBound n ε + 1), n.choose k := by
  rcases hsym with ⟨g, hg⟩
  by_cases hn0 : n = 0
  · subst hn0
    let p₀ : MvPolynomial (Fin 0) R := MvPolynomial.C (boolBit R (g 0))
    have hp₀ : IsProbabilisticPoly (PMF.pure p₀) f (thresholdDegreeBound 0 ε) ε := by
      refine IsProbabilisticPoly.mono (d₁ := 0) (ε₁ := 0) ?_ (Nat.zero_le _) hε.le
      rw [isProbabilisticPoly_zero_iff]
      refine ⟨fun p hp ↦ ?_, fun p hp x ↦ ?_⟩
      · have heq : p = p₀ := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hp
        rw [heq]; dsimp [p₀]; cases g 0 <;> simp
      · have heq : p = p₀ := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hp
        have hx0 : BooleanCircuit.hammingWeight x = 0 := by
          have hle := BooleanCircuit.hammingWeight_le_card x
          rw [Fintype.card_fin] at hle; omega
        rw [heq, hg x, hx0]; dsimp [p₀]; cases g 0 <;> simp
    have hm := hp₀.multilin
    refine ⟨_, hm.1, fun q hq ↦ ⟨hm.2 q hq, ?_⟩⟩
    have hdeg : q.totalDegree ≤ thresholdDegreeBound 0 ε :=
      (isProbabilisticPoly_def (R := R) _ _ _ _ ▸ hm.1).1 q hq
    simpa [Fintype.card_fin] using
      card_support_le_sum_choose_of_hasMultilinearSupport (hm.2 q hq) hdeg
  by_cases hε2 : ε ≤ 1 / 2
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have _ : Nonempty (ChainSpace (subsampleDepth n) n) := chainSpace_top_nonempty n
    let A := upwardWeightTransitions n g
    let B := downwardWeightTransitions n g
    let Psym : ChainSpace (subsampleDepth n) n → MvPolynomial (Fin n) ℤ := fun ω ↦
      MvPolynomial.C (boolBit ℤ (g 0)) +
        (∑ i ∈ A, chainIntPoly (subsampleDepth n) n ((i : ℝ) / (n : ℝ)) ε ω) -
        (∑ j ∈ B, chainIntPoly (subsampleDepth n) n ((j : ℝ) / (n : ℝ)) ε ω)
    have hDsym : IsProbabilisticPoly (uniformSamplePMF Psym) f (thresholdDegreeBound n ε) ε := by
      rw [isProbabilisticPoly_uniformSamplePMF_iff]
      refine ⟨fun ω ↦ ?_, fun x ↦ ?_⟩
      · dsimp [Psym]
        rw [sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · cases g 0 <;> simp
          · exact MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
              chainIntPoly_top_totalDegree_le n ((i : ℝ) / (n : ℝ)) hε hε2 ω
        · have hneg : (-∑ j ∈ B,
              chainIntPoly (subsampleDepth n) n ((j : ℝ) / (n : ℝ)) ε ω).totalDegree ≤
              (∑ j ∈ B,
                chainIntPoly (subsampleDepth n) n ((j : ℝ) / (n : ℝ)) ε ω).totalDegree := by simp
          exact hneg.trans (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
            chainIntPoly_top_totalDegree_le n ((j : ℝ) / (n : ℝ)) hε hε2 ω)
      · have hgood_eval : ∀ ω : ChainSpace (subsampleDepth n) n,
            IsGoodChain (subsampleDepth n) n ε x ω → evalCube (Psym ω) x = boolBit ℤ (f x) := by
          intro ω hg_ω
          dsimp [Psym]
          rw [evalCube_sub, evalCube_add, evalCube_C, evalCube_finset_sum, evalCube_finset_sum]
          have hth_eq : ∀ k : ℕ,
              realThresholdBool ((k : ℝ) / (n : ℝ)) x = BooleanCircuit.thresholdFunc k x := by
            intro k
            apply Bool.eq_iff_iff.mpr
            rw [realThresholdBool_eq_true_iff, BooleanCircuit.thresholdFunc_eq_true_iff,
              Fintype.card_fin, div_mul_cancel₀ _ hn_r.ne']
            exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
          have hsumA : ∑ i ∈ A,
              evalCube (chainIntPoly (subsampleDepth n) n ((i : ℝ) / (n : ℝ)) ε ω) x =
              ∑ i ∈ A, boolBit ℤ (BooleanCircuit.thresholdFunc i x) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [evalCube_chainIntPoly_of_isGoodChain hg_ω, hth_eq i]
          have hsumB : ∑ j ∈ B,
              evalCube (chainIntPoly (subsampleDepth n) n ((j : ℝ) / (n : ℝ)) ε ω) x =
              ∑ j ∈ B, boolBit ℤ (BooleanCircuit.thresholdFunc j x) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [evalCube_chainIntPoly_of_isGoodChain hg_ω, hth_eq j]
          rw [hsumA, hsumB, hg x]
          exact (symmetric_eq_upward_sub_downward_thresholds n g x).symm
        have hbad := badChain_card_le (subsampleDepth n) n hε (by linarith : ε ≤ 1)
          x (iterSubsampleLen_subsampleDepth_le n) (iterSubsampleLen_gt_before_subsampleDepth n)
        have hcard_le : ((Finset.univ.filter (fun ω : ChainSpace (subsampleDepth n) n ↦
            evalCube (Psym ω) x ≠ boolBit ℤ (f x))).card : ℝ) ≤
            ((Finset.univ.filter
              (fun ω : ChainSpace (subsampleDepth n) n ↦
                ¬ IsGoodChain (subsampleDepth n) n ε x ω)).card : ℝ) := by
          classical
          refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
          exact fun hg_ω ↦ hω (hgood_eval ω hg_ω)
        have hcard_nn : (0 : ℝ) ≤ (Fintype.card (ChainSpace (subsampleDepth n) n) : ℝ) :=
          Nat.cast_nonneg _
        linarith [mul_le_mul_of_nonneg_right (show ε / 3 ≤ ε by linarith) hcard_nn]
    have hDR := (hDsym.ofInt R).multilin
    refine ⟨_, hDR.1, fun q hq ↦ ⟨hDR.2 q hq, ?_⟩⟩
    have hdeg : q.totalDegree ≤ thresholdDegreeBound n ε :=
      (isProbabilisticPoly_def (R := R) _ _ _ _ ▸ hDR.1).1 q hq
    simpa [Fintype.card_fin] using
      card_support_le_sum_choose_of_hasMultilinearSupport (hDR.2 q hq) hdeg
  · push Not at hε2
    have hcoin := (isProbabilisticPoly_coinFlip (ι := Fin n) (R := R) f hε2.le).mono
      (Nat.zero_le (thresholdDegreeBound n ε)) le_rfl
    have hm := hcoin.multilin
    refine ⟨_, hm.1, fun q hq ↦ ⟨hm.2 q hq, ?_⟩⟩
    have hdeg : q.totalDegree ≤ thresholdDegreeBound n ε :=
      (isProbabilisticPoly_def (R := R) _ _ _ _ ▸ hm.1).1 q hq
    simpa [Fintype.card_fin] using
      card_support_le_sum_choose_of_hasMultilinearSupport (hm.2 q hq) hdeg

end SymmetricDecompositionAndMainTheorems

end Computability
