module

public import PaperLib.Probability.MarkovChain.MixingMcDiarmid
public import PaperLib.Probability.MarkovChain.Unichain

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stationary Positivity and Exponential Total-Variation Mixing for Primitive Chains

For a finite nonempty state space `S` and a real row-stochastic matrix `P : Matrix S S ℝ`, this
module establishes two foundational quantitative results under standard Lean axioms:

1. **Strict positivity of the stationary distribution (`Matrix.IsIrreducible`)**: when `P` is
   irreducible, its unique closed communicating class is `Set.univ`, so the unique stationary
   distribution `(hIrr.isUnichain hP).stationary` assigns strictly positive probability to every
   state.
2. **Exponential total-variation mixing (`Matrix.IsPrimitive`)**: when `P` is primitive
   (equivalently, irreducible and aperiodic), some positive power `P ^ k` has all entries strictly
   positive, yielding Dobrushin pairwise contraction `pairwiseMixingDist P k < 1`.
   Submultiplicativity and monotonicity of `tvDistVec` then yield explicit constants `m > 0` and
   `κ ∈ Set.Ioo 0 1` such that `tvDistVec ((P ^ t) s) π ≤ m * κ ^ t` for every step `t : ℕ` and
   initial state `s`, as well as for every initial probability distribution `ν`.
3. **Sharpness and non-vacuity witnesses on `Fin 2`**: the lazy swap chain
   `swapMatrixFinTwo.lazyChain` witnesses exponential total-variation mixing, while the periodic
   irreducible chain `swapMatrixFinTwo` demonstrates that irreducibility without aperiodicity does
   not yield exponential (or even pointwise) total-variation convergence to equilibrium.

## Main declarations

* `Matrix.IsIrreducible.stationary_pos_of_isStochasticMatrix`,
  `Matrix.IsIrreducible.isProbDist_stationary`,
  `Matrix.IsIrreducible.isStationaryMeasure_stationary`,
  `Matrix.IsIrreducible.eq_stationary`.
* `Matrix.IsPrimitive.exists_pos_pow_pairwiseMixingDist_lt_one`,
  `Matrix.IsPrimitive.exists_exp_tvDistVec_pow_le`,
  `Matrix.IsPrimitive.exists_exp_tvDistVec_vecMul_pow_le`,
  `Matrix.IsIrreducible.exists_exp_tvDistVec_pow_le_of_isAperiodic`.
* `Matrix.exists_exp_tvDistVec_pow_le_lazyChain_swapMatrixFinTwo`,
  `Matrix.not_exists_exp_tvDistVec_pow_le_swapMatrixFinTwo`.
-/

public section

namespace Matrix

open ProbabilityTheory

/-! ### 1. Strict Positivity of Stationary Distributions for Irreducible Chains -/

section IrreducibleStationary

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Every state of a finite nonempty irreducible row-stochastic matrix has strictly positive
stationary probability under `(hIrr.isUnichain hP).stationary`. -/
theorem IsIrreducible.stationary_pos_of_isStochasticMatrix [Nonempty S] {P : Matrix S S ℝ}
    (hIrr : P.IsIrreducible) (hP : IsStochasticMatrix P) (s : S) :
    0 < (hIrr.isUnichain hP).stationary s := by
  have hU : P.IsUnichain := hIrr.isUnichain hP
  rw [hU.stationary_pos_iff_mem_uniqueClosedClass, hIrr.uniqueClosedClass_eq_univ hU]
  exact Set.mem_univ s

/-- The unique stationary distribution of a finite nonempty irreducible row-stochastic matrix is a
probability distribution. -/
theorem IsIrreducible.isProbDist_stationary [Nonempty S] {P : Matrix S S ℝ}
    (hIrr : P.IsIrreducible) (hP : IsStochasticMatrix P) :
    IsProbDist (hIrr.isUnichain hP).stationary :=
  (hIrr.isUnichain hP).isProbDist_stationary

/-- The unique stationary distribution of a finite nonempty irreducible row-stochastic matrix is
stationary for `P`. -/
theorem IsIrreducible.isStationaryMeasure_stationary [Nonempty S] {P : Matrix S S ℝ}
    (hIrr : P.IsIrreducible) (hP : IsStochasticMatrix P) :
    IsStationaryMeasure P (hIrr.isUnichain hP).stationary :=
  (hIrr.isUnichain hP).isStationaryMeasure_stationary

/-- Any stationary probability distribution of a finite nonempty irreducible row-stochastic matrix
coincides with `(hIrr.isUnichain hP).stationary`. -/
theorem IsIrreducible.eq_stationary [Nonempty S] {P : Matrix S S ℝ}
    (hIrr : P.IsIrreducible) (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) :
    π = (hIrr.isUnichain hP).stationary :=
  (hIrr.isUnichain hP).eq_stationary hπ_prob hπ_stat

end IrreducibleStationary

/-! ### 2. Quantitative Exponential Total-Variation Mixing for Primitive Chains -/

section PrimitiveExpMixing

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For a primitive row-stochastic matrix `P`, there exists a positive step `k > 0` at which the
pairwise total-variation mixing distance `pairwiseMixingDist P k` is strictly less than `1`. -/
theorem IsPrimitive.exists_pos_pow_pairwiseMixingDist_lt_one {P : Matrix S S ℝ}
    (hPrim : P.IsPrimitive) (hP : IsStochasticMatrix P) :
    ∃ k : ℕ, 0 < k ∧ pairwiseMixingDist P k < 1 := by
  by_cases hE : IsEmpty S
  · exact ⟨1, zero_lt_one, by rw [pairwiseMixingDist_of_isEmpty]; exact zero_lt_one⟩
  · have hne : Nonempty S := not_isEmpty_iff.mp hE
    obtain ⟨k, hk_pos, hk_entry⟩ := hPrim.exists_pos_pow
    refine ⟨k, hk_pos, ?_⟩
    have hPk : IsStochasticMatrix (P ^ k) := hP.pow k
    have hpair_lt (x y : S) :
        tvDistVec (fun z ↦ (P ^ k) x z) (fun z ↦ (P ^ k) y z) < 1 := by
      rw [tvDistVec_eq_one_sub_sum_min (hPk.row_sum x) (hPk.row_sum y)]
      have hsum_pos : 0 < ∑ z : S, min ((P ^ k) x z) ((P ^ k) y z) :=
        Finset.sum_pos (fun z _ ↦ lt_min (hk_entry x z) (hk_entry y z)) Finset.univ_nonempty
      linarith
    let f : S × S → ℝ := fun p ↦ tvDistVec (fun z ↦ (P ^ k) p.1 z) (fun z ↦ (P ^ k) p.2 z)
    let M : ℝ := (Finset.univ : Finset (S × S)).sup' Finset.univ_nonempty f
    have hM_lt : M < 1 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun p _ ↦ hpair_lt p.1 p.2
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨x₀⟩ := hne
      exact (tvDistVec_nonneg _ _).trans (Finset.le_sup' f (Finset.mem_univ (x₀, x₀)))
    have hle : pairwiseMixingDist P k ≤ M :=
      (pairwiseMixingDist_le_iff hM_nonneg).mpr fun x y ↦
        Finset.le_sup' f (Finset.mem_univ (x, y))
    exact hle.trans_lt hM_lt

/-- **Exponential total-variation mixing (pointwise initial states).** Every primitive
row-stochastic matrix on a nonempty finite state space admits constants `m > 0` and `κ ∈ (0, 1)`
such that `tvDistVec (fun s' ↦ (P ^ t) s s') π ≤ m * κ ^ t` for all `t : ℕ` and `s : S`. -/
theorem IsPrimitive.exists_exp_tvDistVec_pow_le [Nonempty S] {P : Matrix S S ℝ}
    (hPrim : P.IsPrimitive) (hP : IsStochasticMatrix P) :
    ∃ (m : ℝ) (κ : ℝ), 0 < m ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ (t : ℕ) (s : S),
        tvDistVec (fun s' ↦ (P ^ t) s s') (hPrim.isIrreducible.isUnichain hP).stationary ≤
          m * κ ^ t := by
  let hU : P.IsUnichain := hPrim.isIrreducible.isUnichain hP
  let π : S → ℝ := hU.stationary
  have hπ_prob : IsProbDist π := hU.isProbDist_stationary
  have hπ_stat : IsStationaryMeasure P π := hU.isStationaryMeasure_stationary
  obtain ⟨k, hk_pos, hk_lt⟩ := hPrim.exists_pos_pow_pairwiseMixingDist_lt_one hP
  set θ : ℝ := max (1 / 2 : ℝ) (pairwiseMixingDist P k)
  have hθ_half : (1 / 2 : ℝ) ≤ θ := le_max_left _ _
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ_half
  have hθ_lt : θ < 1 := max_lt (by norm_num) hk_lt
  have hdk_le : pairwiseMixingDist P k ≤ θ := le_max_right _ _
  set κ : ℝ := θ ^ ((k : ℝ)⁻¹)
  set m : ℝ := θ⁻¹
  have hm_pos : 0 < m := inv_pos.mpr hθ_pos
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos hθ_pos _
  have hκ_lt : κ < 1 :=
    Real.rpow_lt_one hθ_pos.le hθ_lt (inv_pos.mpr (Nat.cast_pos.mpr hk_pos))
  refine ⟨m, κ, hm_pos, ⟨hκ_pos, hκ_lt⟩, fun t s ↦ ?_⟩
  set q : ℕ := t / k
  have hsingle (n : ℕ) : Pi.single s (1 : ℝ) ᵥ* P ^ n = fun s' ↦ (P ^ n) s s' := by
    ext s'
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have h1 : tvDistVec (fun s' ↦ (P ^ t) s s') π ≤
      tvDistVec (fun s' ↦ (P ^ (q * k)) s s') π := by
    rw [← hsingle t, ← hsingle (q * k)]
    exact hP.tvDistVec_vecMul_pow_antitone hπ_stat (Pi.single s (1 : ℝ)) (Nat.div_mul_le_self t k)
  have h2 : tvDistVec (fun s' ↦ (P ^ (q * k)) s s') π ≤ mixingDist P π (q * k) :=
    tvDistVec_pow_le_mixingDist P π (q * k) s
  have h3 : mixingDist P π (q * k) ≤ pairwiseMixingDist P (q * k) :=
    mixingDist_le_pairwiseMixingDist hπ_prob.nonneg hπ_prob.sum_eq_one
      (fun v ↦ congrFun ((isStationaryMeasure_iff P π).mp hπ_stat) v) (q * k)
  have h4 : pairwiseMixingDist P (q * k) ≤ pairwiseMixingDist P k ^ q :=
    pairwiseMixingDist_mul_le_pow hP.nonneg hP.row_sum q k
  have h5 : pairwiseMixingDist P k ^ q ≤ θ ^ q :=
    pow_le_pow_left₀ (pairwiseMixingDist_nonneg P k) hdk_le q
  have h6 : θ ^ q ≤ m * κ ^ t := by
    have hq_eq : θ ^ q = m * θ ^ ((q + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, pow_succ', show m = θ⁻¹ from rfl, ← mul_assoc,
        inv_mul_cancel₀ hθ_pos.ne', one_mul]
    have hκ_eq : κ ^ t = θ ^ ((k : ℝ)⁻¹ * (t : ℝ)) := by
      rw [← Real.rpow_natCast κ t, show κ = θ ^ ((k : ℝ)⁻¹) from rfl, ← Real.rpow_mul hθ_pos.le]
    have ht_lt : t < (q + 1) * k := by
      have hmod : t % k < k := Nat.mod_lt t hk_pos
      have hdiv : k * q + t % k = t := Nat.div_add_mod t k
      rw [Nat.add_mul, one_mul, mul_comm q k]
      omega
    have hk_cast_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hexp : (k : ℝ)⁻¹ * (t : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      have ht_real : (t : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast ht_lt.le
      calc (k : ℝ)⁻¹ * (t : ℝ) ≤ (k : ℝ)⁻¹ * (((q + 1 : ℕ) : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left ht_real (inv_nonneg.mpr hk_cast_pos.le)
        _ = ((q + 1 : ℕ) : ℝ) := by
            rw [mul_comm, mul_assoc, mul_inv_cancel₀ hk_cast_pos.ne', mul_one]
    have hrpow : θ ^ ((q + 1 : ℕ) : ℝ) ≤ θ ^ ((k : ℝ)⁻¹ * (t : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_lt.le hexp
    rw [hq_eq, hκ_eq]
    exact mul_le_mul_of_nonneg_left hrpow hm_pos.le
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- **Exponential total-variation mixing (arbitrary initial distributions).** For a primitive
row-stochastic matrix `P`, the same constants `m > 0` and `κ ∈ (0, 1)` bound
`tvDistVec (ν ᵥ* P ^ t) π ≤ m * κ ^ t` uniformly over all initial probability distributions `ν`
and steps `t : ℕ`. -/
theorem IsPrimitive.exists_exp_tvDistVec_vecMul_pow_le [Nonempty S] {P : Matrix S S ℝ}
    (hPrim : P.IsPrimitive) (hP : IsStochasticMatrix P) :
    ∃ (m : ℝ) (κ : ℝ), 0 < m ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ (t : ℕ) {ν : S → ℝ}, IsProbDist ν →
        tvDistVec (ν ᵥ* P ^ t) (hPrim.isIrreducible.isUnichain hP).stationary ≤ m * κ ^ t := by
  obtain ⟨m, κ, hm, hκ, hbound⟩ := hPrim.exists_exp_tvDistVec_pow_le hP
  refine ⟨m, κ, hm, hκ, fun t ν hν ↦ ?_⟩
  calc tvDistVec (ν ᵥ* P ^ t) (hPrim.isIrreducible.isUnichain hP).stationary
      ≤ ∑ s : S, ν s *
          tvDistVec ((P ^ t) s) (hPrim.isIrreducible.isUnichain hP).stationary :=
        tvDistVec_vecMul_le_sum (P ^ t) _ hν
    _ ≤ ∑ s : S, ν s * (m * κ ^ t) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hbound t s) (hν.nonneg s)
    _ = m * κ ^ t := by rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]

/-- Convenience bridge deriving uniform exponential total-variation mixing directly from
irreducibility and aperiodicity of a row-stochastic matrix. -/
theorem IsIrreducible.exists_exp_tvDistVec_pow_le_of_isAperiodic [Nonempty S] {P : Matrix S S ℝ}
    (hIrr : P.IsIrreducible) (hP : IsStochasticMatrix P) (hAp : P.IsAperiodic) :
    ∃ (m : ℝ) (κ : ℝ), 0 < m ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ (t : ℕ) (s : S),
        tvDistVec (fun s' ↦ (P ^ t) s s') (hIrr.isUnichain hP).stationary ≤ m * κ ^ t :=
  ((isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩).exists_exp_tvDistVec_pow_le hP

end PrimitiveExpMixing

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2`: the primitive lazy swap chain `swapMatrixFinTwo.lazyChain`
exhibits exponential total-variation convergence to its stationary distribution. -/
theorem exists_exp_tvDistVec_pow_le_lazyChain_swapMatrixFinTwo :
    ∃ (m : ℝ) (κ : ℝ), 0 < m ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ (t : ℕ) (s : Fin 2),
        tvDistVec (fun s' ↦ (swapMatrixFinTwo.lazyChain ^ t) s s')
          (isPrimitive_lazyChain_swapMatrixFinTwo.isIrreducible.isUnichain
            (isStochasticMatrix_lazyChain isStochasticMatrix_swapMatrixFinTwo)).stationary ≤
          m * κ ^ t :=
  isPrimitive_lazyChain_swapMatrixFinTwo.exists_exp_tvDistVec_pow_le
    (isStochasticMatrix_lazyChain isStochasticMatrix_swapMatrixFinTwo)

private lemma swapMatrixFinTwo_sq : swapMatrixFinTwo ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, swapMatrixFinTwo_apply, one_apply]

/-- Negative sharpness witness on `Fin 2`: the irreducible periodic chain `swapMatrixFinTwo`
lacks aperiodicity and fails exponential total-variation convergence to its uniform stationary
distribution `(1/2, 1/2)`. -/
theorem not_exists_exp_tvDistVec_pow_le_swapMatrixFinTwo :
    ¬ ∃ (m : ℝ) (κ : ℝ), 0 < m ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ (t : ℕ) (s : Fin 2),
        tvDistVec (fun s' ↦ (swapMatrixFinTwo ^ t) s s')
          isUnichain_swapMatrixFinTwo.stationary ≤ m * κ ^ t := by
  rintro ⟨m, κ, hm, ⟨hκ0, hκ1⟩, hbound⟩
  have htv (n : ℕ) :
      tvDistVec (fun s' ↦ (swapMatrixFinTwo ^ (2 * n)) 0 s')
        isUnichain_swapMatrixFinTwo.stationary = (1 / 2 : ℝ) := by
    rw [pow_mul, swapMatrixFinTwo_sq, one_pow, stationary_swapMatrixFinTwo, tvDistVec_apply,
      Fin.sum_univ_two]
    norm_num [Matrix.one_apply]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hm) hκ1
  have hpow : κ ^ (2 * N) ≤ κ ^ N := pow_le_pow_of_le_one hκ0.le hκ1.le (by omega)
  have hle : (1 / 2 : ℝ) ≤ m * κ ^ (2 * N) := (htv N).symm.trans_le (hbound (2 * N) 0)
  have hlt : m * κ ^ (2 * N) < 1 / 2 := by
    calc m * κ ^ (2 * N) ≤ m * κ ^ N := mul_le_mul_of_nonneg_left hpow hm.le
      _ < m * ((1 / 2 : ℝ) / m) := mul_lt_mul_of_pos_left hN hm
      _ = 1 / 2 := mul_div_cancel₀ _ hm.ne'
  linarith

end Witnesses

end Matrix
