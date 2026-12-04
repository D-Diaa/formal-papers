/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MixingCutoff.LazyCutoffComparison

import PaperLib.Probability.MixingCutoff.ContinuousChain
import PaperLib.Probability.MixingCutoff.PoissonTauberian

/-!
# Sharpness and Concrete Witnesses for Lazy Cutoff Comparison

Provides two concrete finite-state witnesses demonstrating the hypotheses and conclusions of
`PaperLib.Probability.MixingCutoff.LazyCutoffComparison`:

1. **Sharpness at $\delta = 0$** (`maxTvDist_swapMatrixFinTwo_uniform_and_ctmcMaxTvDist`): the
   periodic $2$-state swap chain `swapMatrixFinTwo` exhibits continuous-time convergence to $0$
   (with exact profile $\frac{1}{2} e^{-2t}$), while its discrete-time total variation distance
   remains constant at $1/2$ for all $k \in \mathbb{N}$ and fails discrete cutoff at every scale.
2. **Growing-state-space witness** (`transitChainFin`,
   `hasContCutoff_and_hasCutoff_deltaLazyMatrix_transitChainFin`): the deterministic progression
   chain on `Fin (n + 2)` with absorbing state $n + 1$, exhibiting both continuous-time cutoff at
   scale $n + 1$ and $\delta$-lazy discrete-time cutoff at scale $(n + 1) / (1 - \delta)$ for
   every $\delta \in (0, 1)$.

## Main declarations

* `ProbabilityTheory.maxTvDist_swapMatrixFinTwo_uniform_and_ctmcMaxTvDist`: sharpness witness
  showing necessity of $\delta > 0$ in discrete-time cutoff transfer.
* `ProbabilityTheory.transitChainFin`, `ProbabilityTheory.transitChainFin_def`,
  `ProbabilityTheory.transitChainFin_apply`,
  `ProbabilityTheory.isStochasticMatrix_transitChainFin`,
  `ProbabilityTheory.isStationaryMeasure_transitChainFin`,
  `ProbabilityTheory.hasContCutoff_and_hasCutoff_deltaLazyMatrix_transitChainFin`:
  explicit non-reversible growing-state-space cutoff witness.
-/

public section

noncomputable section

open MeasureTheory Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory

namespace ProbabilityTheory

section SharpnessAndWitness

open PaperLib.ProbabilityTheory

/-- **Sharpness at $\delta = 0$**: the periodic $2$-state swap chain `swapMatrixFinTwo` satisfies
`swapMatrixFinTwo.maxTvDist (fun _ ↦ 1/2) k = 1/2` for all $k \in \mathbb{N}$ (and therefore
exhibits no discrete-time cutoff at any scale), whereas its continuous-time semigroup satisfies
`(swapMatrixFinTwo - 1).ctmcMaxTvDist (fun _ ↦ 1/2) t = (1 / 2) * Real.exp (-2 * t) → 0`. -/
theorem maxTvDist_swapMatrixFinTwo_uniform_and_ctmcMaxTvDist :
    (∀ k : ℕ, swapMatrixFinTwo.maxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) k = 1 / 2) ∧
      (¬ ∃ t : ℕ → ℝ, HasCutoff (fun (_ : ℕ) k ↦
        swapMatrixFinTwo.maxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) k) t) ∧
      (∀ t : ℝ, (swapMatrixFinTwo - 1).ctmcMaxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t =
        (1 / 2 : ℝ) * Real.exp (-2 * t)) ∧
      Tendsto (fun t : ℝ ↦
        (swapMatrixFinTwo - 1).ctmcMaxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t)
        atTop (𝓝 0) := by
  have hsq : swapMatrixFinTwo ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, swapMatrixFinTwo_apply,
        Matrix.one_apply]
  have hpow : ∀ k : ℕ, swapMatrixFinTwo ^ k = if Even k then 1 else swapMatrixFinTwo := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [pow_succ, ih]; simp [hk, hk1]
      · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [pow_succ, ih]; simp [hk, hk1, ← pow_two, hsq]
  have hmax : ∀ k : ℕ, swapMatrixFinTwo.maxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) k = 1 / 2 := by
    intro k
    rw [Matrix.maxTvDist_eq_sup']
    have hrow : ∀ x : Fin 2, tvDistVec ((swapMatrixFinTwo ^ k) x) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
        1 / 2 := by
      intro x
      rw [hpow k, tvDistVec_apply, Fin.sum_univ_two]
      split_ifs <;> fin_cases x <;>
        norm_num [Matrix.one_apply, swapMatrixFinTwo_apply]
    simp only [hrow]
    exact Finset.sup'_const Finset.univ_nonempty (1 / 2 : ℝ)
  have hnocut : ¬ ∃ t : ℕ → ℝ, HasCutoff (fun (_ : ℕ) k ↦
      swapMatrixFinTwo.maxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) k) t := by
    rintro ⟨t, hc⟩
    have hlim := hc.tendsto_upper (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simp only [hmax] at hlim
    have hzero : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at hzero
  have hflip : swapMatrixFinTwo - (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.flipGeneratorFinTwo := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.flipGeneratorFinTwo_apply, swapMatrixFinTwo_apply, Matrix.one_apply]
  have hct : ∀ t : ℝ, (swapMatrixFinTwo - 1).ctmcMaxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t =
      (1 / 2 : ℝ) * Real.exp (-2 * t) := fun t ↦ by
    rw [hflip, Matrix.ctmcMaxTvDist_flipGeneratorFinTwo]
  have hct_tend : Tendsto (fun t : ℝ ↦
      (swapMatrixFinTwo - 1).ctmcMaxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t) atTop (𝓝 0) := by
    simp only [hct]
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
      simpa only [Function.comp_def, neg_mul, id_eq] using h
    simpa only [mul_zero] using hexp.const_mul (1 / 2 : ℝ)
  exact ⟨hmax, hnocut, hct, hct_tend⟩

/-- The deterministic progression chain on `Fin (n + 2)`: state $i < n + 1$ advances to $i + 1$
with probability $1$, and the absorbing terminal state $n + 1$ stays at $n + 1$. -/
@[expose] def transitChainFin (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun (i j : Fin (n + 2)) ↦
    if (⟨min ((i : ℕ) + 1) (n + 1), by omega⟩ : Fin (n + 2)) = j then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.transitChainFin`. -/
lemma transitChainFin_def (n : ℕ) :
    transitChainFin n =
      Matrix.of fun (i j : Fin (n + 2)) ↦
        if (⟨min ((i : ℕ) + 1) (n + 1), by omega⟩ : Fin (n + 2)) = j then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.transitChainFin`. -/
@[simp, grind =]
lemma transitChainFin_apply (n : ℕ) (i j : Fin (n + 2)) :
    transitChainFin n i j =
      if (⟨min ((i : ℕ) + 1) (n + 1), by omega⟩ : Fin (n + 2)) = j then 1 else 0 := by
  rw [transitChainFin_def, Matrix.of_apply]

/-- `ProbabilityTheory.transitChainFin n` is row-stochastic for every $n \in \mathbb{N}$. -/
theorem isStochasticMatrix_transitChainFin (n : ℕ) :
    IsStochasticMatrix (transitChainFin n) := by
  refine ⟨fun i j ↦ by rw [transitChainFin_apply]; split_ifs <;> positivity, fun i ↦ ?_⟩
  simp only [transitChainFin_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The point mass `Pi.single (Fin.last (n + 1)) (1 : ℝ)` is stationary for
`ProbabilityTheory.transitChainFin n`. -/
theorem isStationaryMeasure_transitChainFin (n : ℕ) :
    IsStationaryMeasure (transitChainFin n) (Pi.single (Fin.last (n + 1)) (1 : ℝ)) := by
  rw [isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
    transitChainFin_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmin : (⟨min ((Fin.last (n + 1) : ℕ) + 1) (n + 1), by omega⟩ : Fin (n + 2)) =
      Fin.last (n + 1) := by
    ext; simp [Fin.val_last]
  rw [hmin]
  simp only [eq_comm]

private lemma transitChainFin_pow_apply (n m : ℕ) (i j : Fin (n + 2)) :
    ((transitChainFin n) ^ m) i j =
      if (⟨min ((i : ℕ) + m) (n + 1), by omega⟩ : Fin (n + 2)) = j then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    have hi : min (i : ℕ) (n + 1) = (i : ℕ) := min_eq_left (by omega)
    have hfin : (⟨min (i : ℕ) (n + 1), by omega⟩ : Fin (n + 2)) = i := by
      ext; exact hi
    rw [hfin]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, transitChainFin_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hmin : min (min ((i : ℕ) + m) (n + 1) + 1) (n + 1) =
        min ((i : ℕ) + (m + 1)) (n + 1) := by omega
    congr 2
    ext
    exact hmin

/-- **Growing-state-space cutoff witness**: for the deterministic progression chain
`transitChainFin n` on `Fin (n + 2)` with stationary distribution `Pi.single (Fin.last (n + 1)) 1`,
the continuous-time semigroup `(transitChainFin n - 1)` exhibits continuous-time cutoff at scale
`t_c n = (n + 1 : ℝ)`, and for every $\delta \in (0, 1)$, its $\delta$-lazy chain
`deltaLazyMatrix δ (transitChainFin n)` exhibits discrete-time cutoff at scale
`(n + 1 : ℝ) / (1 - δ)`. -/
theorem hasContCutoff_and_hasCutoff_deltaLazyMatrix_transitChainFin
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    HasContCutoff (fun n t ↦ (transitChainFin n - 1).ctmcMaxTvDist
        (Pi.single (Fin.last (n + 1)) (1 : ℝ)) t) (fun n ↦ (n : ℝ) + 1) ∧
      HasCutoff (fun n k ↦ (deltaLazyMatrix δ (transitChainFin n)).maxTvDist
        (Pi.single (Fin.last (n + 1)) (1 : ℝ)) k) (fun n ↦ ((n : ℝ) + 1) / (1 - δ)) := by
  let π (n : ℕ) : Fin (n + 2) → ℝ := Pi.single (Fin.last (n + 1)) (1 : ℝ)
  have hQ : ∀ n, IsStochasticMatrix (transitChainFin n) := isStochasticMatrix_transitChainFin
  have hπ_prob : ∀ n, IsProbDist (π n) := fun n ↦ isProbDist_pi_single _
  have hπ_stat : ∀ n, IsStationaryMeasure (transitChainFin n) (π n) :=
    isStationaryMeasure_transitChainFin
  have ht_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hcont : HasContCutoff (fun n t ↦ (transitChainFin n - 1).ctmcMaxTvDist (π n) t)
      (fun n ↦ (n : ℝ) + 1) := by
    refine ⟨ht_top, fun ε hε₀ ↦ ?_, fun ε hε₀ hε₁ ↦ ?_⟩
    · refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
      have hbound : Tendsto (fun n : ℕ ↦ ((1 + ε) / ε ^ 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ht_top
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hbound.eventually (Iio_mem_nhds hη))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hη_n := hN n hn
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hu_pos : 0 ≤ (1 + ε) * ((n : ℝ) + 1) := by positivity
      have hmax0 : (transitChainFin n).maxTvDist (π n) (n + 1) = 0 := by
        refine le_antisymm (Matrix.maxTvDist_le_of_forall le_rfl fun ν hν ↦ ?_)
          (Matrix.maxTvDist_nonneg _ _ _)
        have heq : ν ᵥ* (transitChainFin n) ^ (n + 1) = π n := by
          ext j
          simp only [Matrix.vecMul, dotProduct, transitChainFin_pow_apply]
          have hlast : ∀ i : Fin (n + 2),
              (⟨min ((i : ℕ) + (n + 1)) (n + 1), by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
            intro i; ext; simp only [Fin.val_last]; omega
          simp only [hlast, eq_comm]
          by_cases hj : j = Fin.last (n + 1)
          · dsimp only [π]
            simp only [hj, ↓reduceIte, mul_one, Pi.single_eq_same, hν.sum_eq_one]
          · dsimp only [π]
            simp only [hj, ↓reduceIte, mul_zero, Finset.sum_const_zero, Pi.single_eq_of_ne hj]
        rw [heq, tvDistVec_self]
      have hsplit := ctmcMaxTvDist_sub_one_le_poisson_split (hQ n) (hπ_stat n) (hπ_prob n)
        hu_pos (n + 1)
      rw [hmax0, zero_add] at hsplit
      have hsum_eq : ∑ m ∈ Finset.range (n + 1),
          Real.exp (-((1 + ε) * ((n : ℝ) + 1))) *
            (((1 + ε) * ((n : ℝ) + 1)) ^ m / (m.factorial : ℝ)) =
          (poissonMeasure ⟨(1 + ε) * ((n : ℝ) + 1), hu_pos⟩).real {m : ℕ | m < n + 1} :=
        (poissonMeasure_Iio_real_eq_sum _ hu_pos _).symm
      have hcheb := poissonMeasure_Iio_real_le_chebyshev hu_pos
        (show ((n + 1 : ℕ) : ℝ) < (1 + ε) * ((n : ℝ) + 1) by push_cast; nlinarith)
      have hcheb_eq : ((1 + ε) * ((n : ℝ) + 1)) /
          ((1 + ε) * ((n : ℝ) + 1) - ((n + 1 : ℕ) : ℝ)) ^ 2 =
          ((1 + ε) / ε ^ 2) / ((n : ℝ) + 1) := by
        push_cast
        have : (1 + ε) * ((n : ℝ) + 1) - ((n : ℝ) + 1) = ε * ((n : ℝ) + 1) := by ring
        rw [this]
        field_simp [hn1_pos.ne', hε₀.ne']
      have hct_nn := Matrix.ctmcMaxTvDist_nonneg (transitChainFin n - 1) (π n)
        ((1 + ε) * ((n : ℝ) + 1))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hct_nn]
      linarith [hsplit, hsum_eq, hcheb, hcheb_eq]
    · refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
      have hbound : Tendsto (fun n : ℕ ↦ ((1 - ε) / ε ^ 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ht_top
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hbound.eventually (Iio_mem_nhds hη))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hη_n := hN n hn
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      let t : ℝ := (1 - ε) * ((n : ℝ) + 1)
      have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
      let r : ℝ≥0 := ⟨t, ht_nn⟩
      have hrow : NormedSpace.exp (t • (transitChainFin n - 1)) 0 =
          Pi.single (0 : Fin (n + 2)) (1 : ℝ) ᵥ* NormedSpace.exp (t • (transitChainFin n - 1)) := by
        ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      have htv_ge : 1 - NormedSpace.exp (t • (transitChainFin n - 1)) 0 (Fin.last (n + 1)) ≤
          (transitChainFin n - 1).ctmcMaxTvDist (π n) t := by
        have hprob_exp : IsProbDist (NormedSpace.exp (t • (transitChainFin n - 1)) 0) := by
          have hst := Matrix.isStochasticMatrix_exp_smul (hQ n).isMarkovGenerator_sub_one ht_nn
          exact ⟨fun y ↦ hst.nonneg 0 y, hst.row_sum 0⟩
        have heq_sum : ∑ y : Fin (n + 2), NormedSpace.exp (t • (transitChainFin n - 1)) 0 y =
            ∑ y : Fin (n + 2), π n y := by
          rw [hprob_exp.sum_eq_one, (hπ_prob n).sum_eq_one]
        have hle := abs_sum_sub_le_tvDistVec heq_sum {Fin.last (n + 1)}
        simp only [Finset.sum_singleton, π, Pi.single_eq_same] at hle
        have h1 : 1 - NormedSpace.exp (t • (transitChainFin n - 1)) 0 (Fin.last (n + 1)) ≤
            |NormedSpace.exp (t • (transitChainFin n - 1)) 0 (Fin.last (n + 1)) - 1| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        refine (h1.trans hle).trans ?_
        rw [hrow]
        exact Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (transitChainFin n - 1) (π n) t
          (isProbDist_pi_single 0)
      have hexp_sum :
          HasSum (fun m : ℕ ↦
              if n + 1 ≤ m then Real.exp (-t) * (t ^ m / (m.factorial : ℝ)) else 0)
            (NormedSpace.exp (t • (transitChainFin n - 1)) 0 (Fin.last (n + 1))) := by
        refine (Matrix.hasSum_exp_smul_uniformizedChain_apply (transitChainFin n - 1)
          (one_ne_zero : (1 : ℝ) ≠ 0) t 0 (Fin.last (n + 1))).congr_fun fun m ↦ ?_
        rw [Matrix.uniformizedChain_sub_one_one, one_mul, transitChainFin_pow_apply]
        simp only [Fin.val_zero, zero_add, Fin.ext_iff, Fin.val_last, min_eq_right_iff]
        split_ifs <;> simp
      have hfin_sum :
          HasSum (fun m : ℕ ↦
              if m < n + 1 then Real.exp (-t) * (t ^ m / (m.factorial : ℝ)) else 0)
            (∑ m ∈ Finset.range (n + 1), Real.exp (-t) * (t ^ m / (m.factorial : ℝ))) := by
        have h0 := (Finset.range (n + 1)).hasSum
          (fun m ↦ Real.exp (-t) * (t ^ m / (m.factorial : ℝ)))
        refine (hasSum_subtype_iff_indicator.mp h0).congr_fun fun m ↦ ?_
        simp [Set.indicator_apply]
      have hw_sum : HasSum (fun m : ℕ ↦ Real.exp (-t) * (t ^ m / (m.factorial : ℝ))) 1 := by
        have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t).mul_left (Real.exp (-t))
        rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
        exact h.congr_fun fun m ↦ by simp only [smul_eq_mul]; ring
      have hsplit_sum :
          NormedSpace.exp (t • (transitChainFin n - 1)) 0 (Fin.last (n + 1)) +
            ∑ m ∈ Finset.range (n + 1), Real.exp (-t) * (t ^ m / (m.factorial : ℝ)) = 1 := by
        have hadd := hexp_sum.add hfin_sum
        have heq_fn : (fun m : ℕ ↦
            (if n + 1 ≤ m then Real.exp (-t) * (t ^ m / (m.factorial : ℝ)) else 0) +
              (if m < n + 1 then Real.exp (-t) * (t ^ m / (m.factorial : ℝ)) else 0)) =
            fun m : ℕ ↦ Real.exp (-t) * (t ^ m / (m.factorial : ℝ)) := by
          ext m
          by_cases hm : n + 1 ≤ m
          · have hnot : ¬ m < n + 1 := by omega
            simp [hm, hnot]
          · have hlt : m < n + 1 := by omega
            simp [hm, hlt]
        rw [heq_fn] at hadd
        exact hadd.unique hw_sum
      have h1_sub :
          1 - NormedSpace.exp (t • (transitChainFin n - 1)) 0 (Fin.last (n + 1)) =
            1 - (poissonMeasure r).real {m : ℕ | n + 1 ≤ m} := by
        have hprob_all : (poissonMeasure r).real {m : ℕ | m < n + 1} +
            (poissonMeasure r).real {m : ℕ | n + 1 ≤ m} = 1 := by
          have hdisj : Disjoint {m : ℕ | m < n + 1} {m : ℕ | n + 1 ≤ m} :=
            Set.disjoint_left.mpr fun m (h1 : m < n + 1) (h2 : n + 1 ≤ m) ↦ by omega
          have hunion : {m : ℕ | m < n + 1} ∪ {m : ℕ | n + 1 ≤ m} = Set.univ := by
            ext m; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            exact lt_or_ge m (n + 1)
          rw [← measureReal_union hdisj .of_discrete, hunion, probReal_univ]
        rw [← poissonMeasure_Iio_real_eq_sum t ht_nn (n + 1)] at hsplit_sum
        change NormedSpace.exp (t • (transitChainFin n - 1)) 0 (Fin.last (n + 1)) +
            (poissonMeasure r).real {m : ℕ | m < n + 1} = 1 at hsplit_sum
        linarith
      have hcheb_ge : (poissonMeasure r).real {m : ℕ | n + 1 ≤ m} ≤
          ((1 - ε) / ε ^ 2) / ((n : ℝ) + 1) := by
        have hsub : {m : ℕ | n + 1 ≤ m} ⊆ {m : ℕ | ε * ((n : ℝ) + 1) ≤ |(m : ℝ) - t|} := by
          intro m hm
          rw [Set.mem_ofPred_eq] at hm ⊢
          have hmR : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
          have hpos : 0 ≤ (m : ℝ) - t := by dsimp only [t]; nlinarith
          rw [abs_of_nonneg hpos]
          dsimp only [t]; linarith
        refine (measureReal_mono hsub).trans ?_
        refine (poissonMeasure_abs_sub_ge_le ht_nn (mul_pos hε₀ hn1_pos)).trans_eq ?_
        dsimp only [t]
        field_simp [hn1_pos.ne', hε₀.ne']
      have hct_le1 : (transitChainFin n - 1).ctmcMaxTvDist (π n) t ≤ 1 :=
        Matrix.ctmcMaxTvDist_le_one (hQ n).isMarkovGenerator_sub_one (hπ_prob n) ht_nn
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  exact ⟨hcont, hasCutoff_deltaLazyMatrix_of_hasContCutoff hQ hπ_prob hπ_stat hδ₀ hδ₁ hcont⟩

end SharpnessAndWitness

end ProbabilityTheory

end
