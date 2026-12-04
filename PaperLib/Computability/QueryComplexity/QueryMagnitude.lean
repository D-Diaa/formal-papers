/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Quantum.Measurement.Overlap

/-!
# Quantum Query Magnitude and Oracle Perturbation Bounds

This module formalizes the Bennett–Bernstein–Brassard–Vazirani (BBBV) Euclidean-to-total-variation
readout bounds and query-magnitude perturbation bounds for time-indexed quantum oracle algorithms
in `namespace PaperLib.Computability.QueryComplexity`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.QueryComplexity.queryMagnitude`: squared amplitude weight
  `∑_r ‖ψ(y, r)‖²` querying `y : Q`.
* `PaperLib.Computability.QueryComplexity.runTimedOracle`: `t`-step state of a quantum algorithm
  with time-indexed oracle unitaries.

## Main results

* `PaperLib.Computability.QueryComplexity.sum_abs_measure_sub_le_two_mul_norm_sub`,
  `PaperLib.Computability.QueryComplexity.dist_measure_le_norm_sub`,
  `PaperLib.Computability.QueryComplexity.dist_measure_le_four_mul_norm_sub`: Euclidean bounds on
  `ℓ₁` and total variation distance of computational-basis readouts.
* `PaperLib.Computability.QueryComplexity.queryMagnitude_nonneg`,
  `PaperLib.Computability.QueryComplexity.sum_queryMagnitude`,
  `PaperLib.Computability.QueryComplexity.norm_runTimedOracle`,
  `PaperLib.Computability.QueryComplexity.runTimedOracle_const_valueOracle`: basic structural
  properties of query magnitudes and time-indexed quantum oracle runs.
* `PaperLib.Computability.QueryComplexity.norm_runTimedOracle_sub_le_two_mul_sum_sqrt`,
  `PaperLib.Computability.QueryComplexity.norm_runTimedOracle_sub_le_two_mul_sqrt`,
  `PaperLib.Computability.QueryComplexity.norm_runTimedOracle_sub_le_of_sum_le_div_four`,
  `PaperLib.Computability.QueryComplexity.norm_runTimedOracle_sub_le_two_mul_of_sum_le_div`:
  telescoping and Cauchy–Schwarz query-magnitude oracle perturbation bounds.

## References

* C. H. Bennett, E. Bernstein, G. Brassard, and U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing* (1997), SIAM Journal on Computing 26(5), 1510–1523, doi:10.1137/S0097539796300933.

## Tags

quantum query complexity, hybrid method, query magnitude, total variation distance
-/

public section

open Finset Cslib.Quantum
open scoped Cslib.Probability.PMF

namespace PaperLib.Computability.QueryComplexity

/-- The `ℓ₁` distance between computational-basis outcome distributions of two unit states `ψ, φ`
is at most `2 ‖ψ - φ‖`. -/
theorem sum_abs_measure_sub_le_two_mul_norm_sub {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (∑ x : ι, |‖ψ.ofLp x‖ ^ 2 - ‖φ.ofLp x‖ ^ 2|) ≤ 2 * ‖ψ - φ‖ := by
  classical
  let d : ι → ℝ := fun x => ‖ψ.ofLp x‖ ^ 2 - ‖φ.ofLp x‖ ^ 2
  let S : Finset ι := univ.filter fun x => ‖φ.ofLp x‖ ^ 2 ≤ ‖ψ.ofLp x‖ ^ 2
  have hsum_zero : ∑ x : ι, d x = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← EuclideanSpace.norm_sq_eq, hψ, hφ, sub_self]
  have hsplit := Finset.sum_add_sum_compl S d
  rw [hsum_zero] at hsplit
  have hcompl : ∑ x ∈ Sᶜ, d x = -∑ x ∈ S, d x := eq_neg_of_add_eq_zero_right hsplit
  have habs_S : (∑ x ∈ S, |d x|) = ∑ x ∈ S, d x := by
    refine Finset.sum_congr rfl fun x hx => abs_of_nonneg ?_
    simp only [S, mem_filter, mem_univ, true_and] at hx
    dsimp only [d]
    linarith
  have habs_Sc : (∑ x ∈ Sᶜ, |d x|) = -(∑ x ∈ Sᶜ, d x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => abs_of_nonpos ?_
    simp only [S, mem_compl, mem_filter, mem_univ, true_and, not_le] at hx
    dsimp only [d]
    linarith
  have htot : (∑ x : ι, |d x|) = 2 * (measureProb ψ S - measureProb φ S) := by
    rw [← Finset.sum_add_sum_compl S (fun x => |d x|), habs_S, habs_Sc, hcompl, neg_neg]
    simp only [d, measureProb, Finset.sum_sub_distrib]
    ring
  have hov := abs_measureProb_sub_le_norm_sub hψ hφ S
  have hle := (le_abs_self _).trans hov
  dsimp only [d] at htot
  linarith

/-- **BBBV Euclidean-to-TVD bound** (sharp constant `1`): the statistical (total variation)
distance between computational-basis measurements of unit vectors `ψ` and `φ` is at most
`‖ψ - φ‖`. -/
theorem dist_measure_le_norm_sub {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    dist (measure ψ hψ) (measure φ hφ) ≤ ‖ψ - φ‖ := by
  rw [Cslib.Probability.PMF.dist_eq]
  have hrew : (∑ x : ι, |((measure ψ hψ x).toReal) - ((measure φ hφ x).toReal)|) =
      ∑ x : ι, |‖ψ.ofLp x‖ ^ 2 - ‖φ.ofLp x‖ ^ 2| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [measure_apply, measure_apply, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [hrew]
  have h := sum_abs_measure_sub_le_two_mul_norm_sub hψ hφ
  linarith

/-- Corollary of `dist_measure_le_norm_sub` with the textbook factor `4`:
`dist (measure ψ hψ) (measure φ hφ) ≤ 4 * ‖ψ - φ‖`. -/
theorem dist_measure_le_four_mul_norm_sub {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    dist (measure ψ hψ) (measure φ hφ) ≤ 4 * ‖ψ - φ‖ :=
  (dist_measure_le_norm_sub hψ hφ).trans (by linarith [norm_nonneg (ψ - φ)])

/-- The **query magnitude** `q_y(ψ) = ∑_{r : R} ‖ψ(y, r)‖²` of query string `y : Q` in a bipartite
state `ψ : EuclideanSpace ℂ (Q × R)`. -/
@[expose]
noncomputable def queryMagnitude {Q R : Type*} [Fintype R]
    (ψ : EuclideanSpace ℂ (Q × R)) (y : Q) : ℝ :=
  ∑ r : R, ‖ψ.ofLp (y, r)‖ ^ 2

/-- Query magnitudes are nonnegative. -/
theorem queryMagnitude_nonneg {Q R : Type*} [Fintype R]
    (ψ : EuclideanSpace ℂ (Q × R)) (y : Q) : 0 ≤ queryMagnitude ψ y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Summing `queryMagnitude ψ y` over all `y : Q` recovers `‖ψ‖²`. -/
theorem sum_queryMagnitude {Q R : Type*} [Fintype Q] [Fintype R]
    (ψ : EuclideanSpace ℂ (Q × R)) : ∑ y : Q, queryMagnitude ψ y = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- Time-indexed quantum oracle execution on `EuclideanSpace ℂ (Q × R)` starting from `ψ₀`:
`runTimedOracle U O ψ₀ 0 = U 0 ψ₀` and
`runTimedOracle U O ψ₀ (t + 1) = U (t + 1) (O t (runTimedOracle U O ψ₀ t))`. -/
noncomputable def runTimedOracle {Q R : Type*} [Fintype Q] [Fintype R]
    (U : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (O : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (ψ₀ : EuclideanSpace ℂ (Q × R)) : ℕ → EuclideanSpace ℂ (Q × R)
  | 0 => U 0 ψ₀
  | t + 1 => U (t + 1) (O t (runTimedOracle U O ψ₀ t))

/-- Initial state of a time-indexed quantum oracle execution. -/
@[simp]
theorem runTimedOracle_zero {Q R : Type*} [Fintype Q] [Fintype R]
    (U : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (O : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (ψ₀ : EuclideanSpace ℂ (Q × R)) :
    runTimedOracle U O ψ₀ 0 = U 0 ψ₀ := by
  rfl

/-- Step recurrence of a time-indexed quantum oracle execution. -/
@[simp]
theorem runTimedOracle_succ {Q R : Type*} [Fintype Q] [Fintype R]
    (U : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (O : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (ψ₀ : EuclideanSpace ℂ (Q × R)) (t : ℕ) :
    runTimedOracle U O ψ₀ (t + 1) = U (t + 1) (O t (runTimedOracle U O ψ₀ t)) := by
  rfl

/-- Time-indexed quantum oracle executions preserve Euclidean norms. -/
theorem norm_runTimedOracle {Q R : Type*} [Fintype Q] [Fintype R]
    (U : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (O : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (ψ₀ : EuclideanSpace ℂ (Q × R)) (t : ℕ) :
    ‖runTimedOracle U O ψ₀ t‖ = ‖ψ₀‖ := by
  induction t with
  | zero => exact (U 0).norm_map ψ₀
  | succ t ih => rw [runTimedOracle, LinearIsometry.norm_map, LinearIsometry.norm_map, ih]

/-- Specializing `runTimedOracle` on `ValueState ι V W = EuclideanSpace ℂ (ι × V × W)` to a
time-independent `valueOracle step x` recovers `Cslib.Quantum.runValue`. -/
theorem runTimedOracle_const_valueOracle {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (x : ι → α) (t : ℕ) :
    runTimedOracle (Q := ι) (R := V × W) U
        (fun _ => (valueOracle step x).toLinearIsometry) ψ₀ t =
      runValue step U ψ₀ x t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [runTimedOracle, runValue, ih, LinearIsometryEquiv.coe_toLinearIsometry]

/-- **Telescoping query-magnitude perturbation bound**: if at each step `t < T`, `O t` and `O' t`
agree on every vector vanishing on `F t × R`, then the `T`-step superpositions differ in Euclidean
norm by at most `2 ∑_{t < T} √(∑_{y ∈ F t} queryMagnitude (Φ_t) y)`. -/
theorem norm_runTimedOracle_sub_le_two_mul_sum_sqrt {Q R : Type*} [Fintype Q] [Fintype R]
    (U O O' : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (ψ₀ : EuclideanSpace ℂ (Q × R)) (F : ℕ → Finset Q) (T : ℕ)
    (hagree : ∀ t < T, ∀ φ : EuclideanSpace ℂ (Q × R),
      (∀ y ∈ F t, ∀ r : R, φ.ofLp (y, r) = 0) → O t φ = O' t φ) :
    ‖runTimedOracle U O ψ₀ T - runTimedOracle U O' ψ₀ T‖ ≤
      2 * ∑ t ∈ range T, Real.sqrt (∑ y ∈ F t, queryMagnitude (runTimedOracle U O ψ₀ t) y) := by
  classical
  induction T with
  | zero => simp [runTimedOracle]
  | succ t ih =>
    have ih' := ih fun s hs => hagree s (Nat.lt_succ_of_lt hs)
    set Φ := runTimedOracle U O ψ₀ t
    set Φ' := runTimedOracle U O' ψ₀ t
    let PΦ : EuclideanSpace ℂ (Q × R) :=
      WithLp.toLp 2 fun yr => if yr.1 ∈ F t then Φ.ofLp yr else 0
    let QΦ : EuclideanSpace ℂ (Q × R) :=
      WithLp.toLp 2 fun yr => if yr.1 ∈ F t then 0 else Φ.ofLp yr
    have hsplit : Φ = PΦ + QΦ := by
      ext ⟨y, r⟩
      simp only [PΦ, QΦ, WithLp.ofLp_add, Pi.add_apply]
      by_cases hy : y ∈ F t <;> simp [hy]
    have hQ_zero : ∀ y ∈ F t, ∀ r : R, QΦ.ofLp (y, r) = 0 := by
      intro y hy r
      simp [QΦ, hy]
    have hOQ : O t QΦ = O' t QΦ := hagree t (Nat.lt_succ_self t) QΦ hQ_zero
    have hdiff : O t Φ - O' t Φ = O t PΦ - O' t PΦ := by
      rw [hsplit, map_add, map_add, hOQ]
      abel
    have hPnorm : ‖PΦ‖ = Real.sqrt (∑ y ∈ F t, queryMagnitude Φ y) := by
      have hsq : ‖PΦ‖ ^ 2 = ∑ y ∈ F t, queryMagnitude Φ y := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        unfold queryMagnitude
        rw [← Finset.sum_subset (Finset.subset_univ (F t))]
        · refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun r _ => ?_
          simp [PΦ, hy]
        · intro y _ hy
          exact Finset.sum_eq_zero fun r _ => by simp [PΦ, hy]
      rw [← hsq, Real.sqrt_sq (norm_nonneg PΦ)]
    have hstep : ‖runTimedOracle U O ψ₀ (t + 1) - runTimedOracle U O' ψ₀ (t + 1)‖ ≤
        2 * Real.sqrt (∑ y ∈ F t, queryMagnitude Φ y) + ‖Φ - Φ'‖ := by
      rw [runTimedOracle, runTimedOracle, ← map_sub (U (t + 1)), LinearIsometry.norm_map]
      have htri : ‖O t Φ - O' t Φ'‖ ≤ ‖O t Φ - O' t Φ‖ + ‖O' t Φ - O' t Φ'‖ :=
        norm_sub_le_norm_sub_add_norm_sub (O t Φ) (O' t Φ) (O' t Φ')
      rw [hdiff, ← map_sub (O' t), LinearIsometry.norm_map] at htri
      have hOP : ‖O t PΦ - O' t PΦ‖ ≤ 2 * ‖PΦ‖ := by
        calc
          ‖O t PΦ - O' t PΦ‖ ≤ ‖O t PΦ‖ + ‖O' t PΦ‖ := norm_sub_le _ _
          _ = 2 * ‖PΦ‖ := by rw [LinearIsometry.norm_map, LinearIsometry.norm_map]; ring
      rw [hPnorm] at hOP
      linarith
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- **Cauchy–Schwarz query-magnitude perturbation bound**: under the hypotheses of
`norm_runTimedOracle_sub_le_two_mul_sum_sqrt`, the final superpositions satisfy
`‖Φ_T - Φ'_T‖ ≤ 2 √(T ∑_{t < T} ∑_{y ∈ F t} queryMagnitude Φ_t y)`. -/
theorem norm_runTimedOracle_sub_le_two_mul_sqrt {Q R : Type*} [Fintype Q] [Fintype R]
    (U O O' : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (ψ₀ : EuclideanSpace ℂ (Q × R)) (F : ℕ → Finset Q) (T : ℕ)
    (hagree : ∀ t < T, ∀ φ : EuclideanSpace ℂ (Q × R),
      (∀ y ∈ F t, ∀ r : R, φ.ofLp (y, r) = 0) → O t φ = O' t φ) :
    ‖runTimedOracle U O ψ₀ T - runTimedOracle U O' ψ₀ T‖ ≤
      2 * Real.sqrt ((T : ℝ) *
        ∑ t ∈ range T, ∑ y ∈ F t, queryMagnitude (runTimedOracle U O ψ₀ t) y) := by
  have htel := norm_runTimedOracle_sub_le_two_mul_sum_sqrt U O O' ψ₀ F T hagree
  have hcs : (∑ t ∈ range T,
      Real.sqrt (∑ y ∈ F t, queryMagnitude (runTimedOracle U O ψ₀ t) y)) ^ 2 ≤
      (T : ℝ) * ∑ t ∈ range T, ∑ y ∈ F t, queryMagnitude (runTimedOracle U O ψ₀ t) y := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1 : ℝ))
      (fun t => Real.sqrt (∑ y ∈ F t, queryMagnitude (runTimedOracle U O ψ₀ t) y))
    simp only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    refine h.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun t _ =>
      Real.sq_sqrt (Finset.sum_nonneg fun y _ => queryMagnitude_nonneg (runTimedOracle U O ψ₀ t) y)
  have hsum_nn : 0 ≤ ∑ t ∈ range T,
      Real.sqrt (∑ y ∈ F t, queryMagnitude (runTimedOracle U O ψ₀ t) y) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hle_sqrt := Real.le_sqrt_of_sq_le hcs
  linarith

/-- **BBBV Theorem 3.3 (sharp `ε² / (4 T)` form)**: if the total query magnitude on modified
time-string pairs is at most `ε² / (4 T)` (`0 ≤ ε`, `0 < T`), then `‖Φ_T - Φ'_T‖ ≤ ε`. -/
theorem norm_runTimedOracle_sub_le_of_sum_le_div_four {Q R : Type*} [Fintype Q] [Fintype R]
    (U O O' : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (ψ₀ : EuclideanSpace ℂ (Q × R)) (F : ℕ → Finset Q) {T : ℕ} (hT : 0 < T) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hagree : ∀ t < T, ∀ φ : EuclideanSpace ℂ (Q × R),
      (∀ y ∈ F t, ∀ r : R, φ.ofLp (y, r) = 0) → O t φ = O' t φ)
    (hmag : (∑ t ∈ range T, ∑ y ∈ F t, queryMagnitude (runTimedOracle U O ψ₀ t) y) ≤
      ε ^ 2 / (4 * (T : ℝ))) :
    ‖runTimedOracle U O ψ₀ T - runTimedOracle U O' ψ₀ T‖ ≤ ε := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine (norm_runTimedOracle_sub_le_two_mul_sqrt U O O' ψ₀ F T hagree).trans ?_
  have hmul : (T : ℝ) * ∑ t ∈ range T, ∑ y ∈ F t, queryMagnitude (runTimedOracle U O ψ₀ t) y ≤
      (ε / 2) ^ 2 := by
    calc
      (T : ℝ) * ∑ t ∈ range T, ∑ y ∈ F t, queryMagnitude (runTimedOracle U O ψ₀ t) y ≤
          (T : ℝ) * (ε ^ 2 / (4 * (T : ℝ))) := mul_le_mul_of_nonneg_left hmag hTR.le
      _ = (ε / 2) ^ 2 := by field_simp; ring
  have hsqrt : Real.sqrt ((T : ℝ) *
      ∑ t ∈ range T, ∑ y ∈ F t, queryMagnitude (runTimedOracle U O ψ₀ t) y) ≤ ε / 2 :=
    (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by linarith))
  linarith

/-- **Query-magnitude bound under `ε² / T`**: if the total query magnitude on modified time-string
pairs is at most `ε² / T` (`0 ≤ ε`, `0 < T`), then `‖Φ_T - Φ'_T‖ ≤ 2 * ε`. -/
theorem norm_runTimedOracle_sub_le_two_mul_of_sum_le_div {Q R : Type*} [Fintype Q] [Fintype R]
    (U O O' : ℕ → EuclideanSpace ℂ (Q × R) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × R))
    (ψ₀ : EuclideanSpace ℂ (Q × R)) (F : ℕ → Finset Q) {T : ℕ} (hT : 0 < T) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hagree : ∀ t < T, ∀ φ : EuclideanSpace ℂ (Q × R),
      (∀ y ∈ F t, ∀ r : R, φ.ofLp (y, r) = 0) → O t φ = O' t φ)
    (hmag : (∑ t ∈ range T, ∑ y ∈ F t, queryMagnitude (runTimedOracle U O ψ₀ t) y) ≤
      ε ^ 2 / (T : ℝ)) :
    ‖runTimedOracle U O ψ₀ T - runTimedOracle U O' ψ₀ T‖ ≤ 2 * ε := by
  simpa only [show (2 * ε) ^ 2 / (4 * (T : ℝ)) = ε ^ 2 / (T : ℝ) by ring] using
    norm_runTimedOracle_sub_le_of_sum_le_div_four U O O' ψ₀ F hT (by linarith : 0 ≤ 2 * ε)
      hagree (by
        simpa only [show (2 * ε) ^ 2 / (4 * (T : ℝ)) = ε ^ 2 / (T : ℝ) by ring] using hmag)

-- Non-vacuity check on `Bool × Bool`: empty modification set yields zero norm difference.
example : ‖runTimedOracle (Q := Bool) (R := Bool) (fun _ => LinearIsometry.id)
    (fun _ => LinearIsometry.id) (ket (false, false)) 1 -
    runTimedOracle (Q := Bool) (R := Bool) (fun _ => LinearIsometry.id)
      (fun _ => LinearIsometry.id) (ket (false, false)) 1‖ ≤ 0 := by
  have h := norm_runTimedOracle_sub_le_of_sum_le_div_four (Q := Bool) (R := Bool)
    (fun _ => LinearIsometry.id) (fun _ => LinearIsometry.id) (fun _ => LinearIsometry.id)
    (ket (false, false)) (fun _ => ∅) Nat.one_pos le_rfl (fun _ _ _ _ => rfl) (by simp)
  exact h

end PaperLib.Computability.QueryComplexity
