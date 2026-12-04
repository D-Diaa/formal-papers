/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedHardy.Basic
public import PaperLib.Analysis.Complex.WeightedHardy.WeightSequence
public import PaperLib.Analysis.OperatorIdeal.WeightedShiftTrace

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Unilateral Shift, Concave Weights, and Berger--Shaw Formula on Weighted Hardy Spaces

This module develops the unilateral shift operator `Complex.WeightedHardySpace.shiftCLM`,
monomial-weighted shifts `Complex.WeightedHardySpace.monomialWeightedShift`, ratio-limit and
discrete-concavity criteria (`Complex.isDiscWeight_of_tendsto_ratio`, `Complex.IsDiscreteConcave`),
and the Berger--Shaw commutator trace formula on `Complex.WeightedHardySpace β`.

## Main declarations

* `Complex.isDiscWeight_of_tendsto_ratio`:
  ratio-limit criterion `β (n + 1) / β n → 1` implying `Complex.IsDiscWeight β`.
* `Complex.IsDiscreteConcave`, `Complex.IsDiscreteConcave.le_succ`,
  `Complex.IsDiscreteConcave.ratio_antitone`, `Complex.IsDiscreteConcave.ratio_summable_abs_sub`,
  `Complex.IsDiscreteConcave.isDiscWeight`:
  discrete concavity `β (n + 2) + β n ≤ 2 * β (n + 1)`, monotonicity, ratio antitonicity, and
  bounded ratio variation.
* `Complex.WeightedHardySpace.HasBoundedShift`,
  `Complex.WeightedHardySpace.hasBoundedShift_of_tendsto_ratio`,
  `Complex.WeightedHardySpace.IsDiscreteConcave.isDiscWeight_and_hasBoundedShift`,
  `Complex.WeightedHardySpace.shiftCLM`, `Complex.WeightedHardySpace.coeff_shiftCLM_zero`,
  `Complex.WeightedHardySpace.coeff_shiftCLM_succ`, `Complex.WeightedHardySpace.shiftCLM_monomial`,
  `Complex.WeightedHardySpace.shiftCLM_apply_of_mem`,
  `Complex.WeightedHardySpace.norm_shiftCLM_sq_eq`,
  `Complex.WeightedHardySpace.adjoint_shiftCLM_coeff`:
  unilateral shift `S`, operator norm, and backward weighted shift adjoint `S†` on
  `Complex.WeightedHardySpace β`.
* `Complex.WeightedHardySpace.shiftCommutator_apply_basis_zero`,
  `Complex.WeightedHardySpace.shiftCommutator_apply_basis_succ`,
  `Complex.WeightedHardySpace.shiftCommutator_mem_traceClass_iff`,
  `Complex.WeightedHardySpace.polyShiftCommutator_mem_traceClass`,
  `Complex.WeightedHardySpace.operatorTrace_polyShiftCommutator`,
  `Complex.WeightedHardySpace.operatorTrace_polyShiftCommutator_of_concave`:
  diagonalization of `[S†, S]`, trace-class criterion, and Berger--Shaw commutator trace formula.
* `Complex.WeightedHardySpace.monomialWeightedShift`,
  `Complex.WeightedHardySpace.monomialWeightedShift_monomial`,
  `Complex.WeightedHardySpace.operatorTrace_polyMonomialWeightedShiftCommutator`:
  monomial-weighted shifts on `Complex.WeightedHardySpace β` and their Berger--Shaw trace formula.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal lp

namespace Complex

/-! ### Section 1: Ratio-Limit Criterion and Discrete-Concave Weight Sequences -/

section WeightCriteria

/-- Ratio-limit criterion for `Complex.IsDiscWeight`: if `0 < β n` for all `n` and
`β (n + 1) / β n → 1` as `n → ∞`, then `IsDiscWeight β`. -/
theorem isDiscWeight_of_tendsto_ratio {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hratio : Tendsto (fun n : ℕ ↦ β (n + 1) / β n) atTop (𝓝 1)) :
    IsDiscWeight β := by
  rw [isDiscWeight_iff_eventually_pow_le]
  refine ⟨hpos, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega : n ≠ 0)]
    exact (hpos n).le
  · set δ : ℝ := (1 - r) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith [hr.2]
    have h1m_pos : 0 < 1 - δ := by dsimp [δ]; linarith [hr.2]
    have hr_lt_1m : r < 1 - δ := by dsimp [δ]; linarith [hr.2]
    have hratio' := (Metric.tendsto_nhds.mp hratio) δ hδ_pos
    rw [Filter.eventually_atTop] at hratio'
    obtain ⟨N, hN⟩ := hratio'
    have hlow : ∀ n ≥ N, β N * (1 - δ) ^ (n - N) ≤ β n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hdist : |β (k + 1) / β k - 1| < δ := by
          simpa [Real.dist_eq] using hN k hk
        rw [abs_sub_lt_iff] at hdist
        have hstep : (1 - δ) * β k ≤ β (k + 1) :=
          ((lt_div_iff₀ (hpos k)).mp (by linarith [hdist.1])).le
        rw [show k + 1 - N = k - N + 1 by omega, pow_succ]
        calc
          β N * ((1 - δ) ^ (k - N) * (1 - δ))
              = (1 - δ) * (β N * (1 - δ) ^ (k - N)) := by ring
          _ ≤ (1 - δ) * β k := mul_le_mul_of_nonneg_left ih h1m_pos.le
          _ ≤ β (k + 1) := hstep
    set c : ℝ := β N / (1 - δ) ^ N
    have hc_pos : 0 < c := div_pos (hpos N) (pow_pos h1m_pos N)
    have hquot_lt : r / (1 - δ) < 1 := (div_lt_one h1m_pos).mpr hr_lt_1m
    have hquot_nn : 0 ≤ r / (1 - δ) := div_nonneg hr_pos.le h1m_pos.le
    have htend0 : Tendsto (fun n : ℕ ↦ (r / (1 - δ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hquot_nn hquot_lt
    have hev_c := htend0.eventually (gt_mem_nhds hc_pos)
    filter_upwards [eventually_ge_atTop N, hev_c] with n hn hcn
    have hr_le_1m : r ^ n ≤ c * (1 - δ) ^ n := by
      rw [div_pow] at hcn
      have hmul := (div_lt_iff₀ (pow_pos h1m_pos n)).mp hcn
      linarith
    have hc_eq : c * (1 - δ) ^ n = β N * (1 - δ) ^ (n - N) := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_eq_iff (pow_pos h1m_pos N).ne', mul_assoc, ← pow_add,
        Nat.sub_add_cancel hn]
    exact hr_le_1m.trans (hc_eq.le.trans (hlow n hn))

/-- Discrete concavity predicate `β (n + 2) + β n ≤ 2 * β (n + 1)` on weight sequences. -/
@[expose] def IsDiscreteConcave (β : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, β (n + 2) + β n ≤ 2 * β (n + 1)

/-- Definitional expansion of `Complex.IsDiscreteConcave`. -/
theorem isDiscreteConcave_def (β : ℕ → ℝ) :
    IsDiscreteConcave β = (∀ n : ℕ, β (n + 2) + β n ≤ 2 * β (n + 1)) :=
  rfl

/-- Characterization of `Complex.IsDiscreteConcave`. -/
theorem isDiscreteConcave_iff {β : ℕ → ℝ} :
    IsDiscreteConcave β ↔ ∀ n : ℕ, β (n + 2) + β n ≤ 2 * β (n + 1) :=
  Iff.rfl

/-- Every strictly positive discrete-concave sequence `β : ℕ → ℝ` is monotone nondecreasing:
`β n ≤ β (n + 1)`. -/
theorem IsDiscreteConcave.le_succ {β : ℕ → ℝ} (hconc : IsDiscreteConcave β)
    (hpos : ∀ n : ℕ, 0 < β n) (n : ℕ) :
    β n ≤ β (n + 1) := by
  by_contra hlt
  have hlt' : β (n + 1) < β n := not_le.mp hlt
  set δ : ℝ := β n - β (n + 1)
  have hδ : 0 < δ := sub_pos.mpr hlt'
  have hdiff : ∀ j : ℕ, δ ≤ β (n + j) - β (n + j + 1) := fun j ↦ by
    induction j with
    | zero => simp [δ]
    | succ j ih =>
      have hc := hconc (n + j)
      have h1 : n + j + 2 = n + (j + 1) + 1 := by omega
      have h2 : n + j + 1 = n + (j + 1) := by omega
      rw [h1, h2] at hc
      rw [h2] at ih
      linarith
  have hlin : ∀ j : ℕ, β (n + j) ≤ β n - (j : ℝ) * δ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hd := hdiff j
      have h1 : n + (j + 1) = n + j + 1 := by omega
      rw [h1]
      push_cast
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (β n / δ)
  have hjδ : β n < (j : ℝ) * δ := (div_lt_iff₀ hδ).mp hj
  have hle0 : β (n + j) ≤ 0 := (hlin j).trans (by linarith)
  exact absurd (hpos (n + j)) (not_lt.mpr hle0)

/-- For any strictly positive discrete-concave sequence `β : ℕ → ℝ`, the ratio sequence
`n ↦ β (n + 1) / β n` is monotone nonincreasing (`Antitone`). -/
theorem IsDiscreteConcave.ratio_antitone {β : ℕ → ℝ} (hconc : IsDiscreteConcave β)
    (hpos : ∀ n : ℕ, 0 < β n) :
    Antitone (fun n : ℕ ↦ β (n + 1) / β n) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [div_le_div_iff₀ (hpos (n + 1)) (hpos n)]
  nlinarith [hconc n, sq_nonneg (β (n + 2) - β n), hpos n, hpos (n + 2)]

/-- For any strictly positive discrete-concave sequence `β : ℕ → ℝ`, the ratio sequence has
bounded total variation: `Summable (fun n ↦ |β (n + 2) / β (n + 1) - β (n + 1) / β n|)`. -/
theorem IsDiscreteConcave.ratio_summable_abs_sub {β : ℕ → ℝ} (hconc : IsDiscreteConcave β)
    (hpos : ∀ n : ℕ, 0 < β n) :
    Summable (fun n : ℕ ↦ |β (n + 2) / β (n + 1) - β (n + 1) / β n|) := by
  set w : ℕ → ℝ := fun n ↦ β (n + 1) / β n
  have hanti : Antitone w := hconc.ratio_antitone hpos
  refine summable_of_sum_range_le (c := w 0) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
  have habs : ∀ n : ℕ, |w (n + 1) - w n| = w n - w (n + 1) := fun n ↦ by
    rw [abs_of_nonpos (sub_nonpos.mpr (hanti (Nat.le_succ n)))]
    ring
  change ∑ n ∈ Finset.range N, |w (n + 1) - w n| ≤ w 0
  simp_rw [habs]
  rw [Finset.sum_range_sub' w N]
  have hwN : 0 ≤ w N := div_nonneg (hpos (N + 1)).le (hpos N).le
  linarith

/-- Any strictly positive discrete-concave sequence `β : ℕ → ℝ` with `β (n + 1) / β n → 1` is
a disc weight (`Complex.IsDiscWeight β`). -/
theorem IsDiscreteConcave.isDiscWeight {β : ℕ → ℝ} (_hconc : IsDiscreteConcave β)
    (hpos : ∀ n : ℕ, 0 < β n)
    (hratio : Tendsto (fun n : ℕ ↦ β (n + 1) / β n) atTop (𝓝 1)) :
    IsDiscWeight β :=
  isDiscWeight_of_tendsto_ratio hpos hratio

end WeightCriteria

namespace WeightedHardySpace

/-! ### Section 2: Unilateral Shift Operator on `Complex.WeightedHardySpace β` -/

section UnilateralShift

/-- Boundedness predicate for the unilateral shift `f(z) ↦ z f(z)` on `WeightedHardySpace β`:
`sup_{n ≥ 0} β (n + 1) / β n < ∞`. -/
@[expose] def HasBoundedShift (β : ℕ → ℝ) : Prop :=
  BddAbove (Set.range fun n : ℕ ↦ β (n + 1) / β n)

/-- Definitional expansion of `Complex.WeightedHardySpace.HasBoundedShift`. -/
theorem hasBoundedShift_def (β : ℕ → ℝ) :
    HasBoundedShift β = BddAbove (Set.range fun n : ℕ ↦ β (n + 1) / β n) :=
  rfl

/-- Characterization of `Complex.WeightedHardySpace.HasBoundedShift`. -/
theorem hasBoundedShift_iff (β : ℕ → ℝ) :
    HasBoundedShift β ↔ BddAbove (Set.range fun n : ℕ ↦ β (n + 1) / β n) :=
  Iff.rfl

/-- Ratio-limit criterion for `HasBoundedShift`: if `β (n + 1) / β n → 1`, then
`HasBoundedShift β`. -/
theorem hasBoundedShift_of_tendsto_ratio {β : ℕ → ℝ}
    (hratio : Tendsto (fun n : ℕ ↦ β (n + 1) / β n) atTop (𝓝 1)) :
    HasBoundedShift β :=
  hratio.bddAbove_range

/-- Any strictly positive discrete-concave sequence `β : ℕ → ℝ` with `β (n + 1) / β n → 1`
satisfies both `IsDiscWeight β` and `HasBoundedShift β`. -/
theorem IsDiscreteConcave.isDiscWeight_and_hasBoundedShift {β : ℕ → ℝ}
    (hconc : IsDiscreteConcave β) (hpos : ∀ n : ℕ, 0 < β n)
    (hratio : Tendsto (fun n : ℕ ↦ β (n + 1) / β n) atTop (𝓝 1)) :
    IsDiscWeight β ∧ HasBoundedShift β :=
  ⟨hconc.isDiscWeight hpos hratio, hasBoundedShift_of_tendsto_ratio hratio⟩

private def shiftCoeffSeq (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => a n

private lemma summable_shiftCoeff {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β)
    (f : WeightedHardySpace β) :
    Summable fun m : ℕ ↦ ‖shiftCoeffSeq f.coeff m‖ ^ 2 * β m := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg (n + 1))) (fun n ↦ ?_)
    (f.summable_norm_sq_mul.mul_left (⨆ k : ℕ, β (k + 1) / β k))
  have hpos : 0 < β n := IsDiscWeight.pos n
  have hle := le_ciSup hS n
  dsimp only [shiftCoeffSeq]
  calc
    ‖f.coeff n‖ ^ 2 * β (n + 1)
      = (β (n + 1) / β n) * (‖f.coeff n‖ ^ 2 * β n) := by field_simp [hpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg _) hpos.le)

/-- Bounded unilateral shift operator `S` on `WeightedHardySpace β` under `hS : HasBoundedShift β`,
mapping `(a_0, a_1, ...)` to `(0, a_0, a_1, ...)`. -/
def shiftCLM {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β) :
    WeightedHardySpace β →L[ℂ] WeightedHardySpace β :=
  let F : WeightedHardySpace β →ₗ[ℂ] WeightedHardySpace β :=
    { toFun := fun f ↦ ofCoeff (shiftCoeffSeq f.coeff) (summable_shiftCoeff hS f)
      map_add' := fun f g ↦ ext_coeff fun m ↦ by cases m <;> simp [shiftCoeffSeq]
      map_smul' := fun c f ↦ ext_coeff fun m ↦ by cases m <;> simp [shiftCoeffSeq] }
  LinearMap.mkContinuous F
    (Real.sqrt (⨆ n : ℕ, β (n + 1) / β n))
    (fun f ↦ by
      set C : ℝ := ⨆ n : ℕ, β (n + 1) / β n
      have hC_nonneg : 0 ≤ C :=
        le_trans (div_nonneg (IsDiscWeight.nonneg 1) (IsDiscWeight.nonneg 0)) (le_ciSup hS 0)
      have hsq : ‖F f‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
        have hsum : Summable fun m : ℕ ↦ ‖(F f).coeff m‖ ^ 2 * β m :=
          (F f).summable_norm_sq_mul
        have hsum1 : Summable fun n : ℕ ↦ ‖f.coeff n‖ ^ 2 * β (n + 1) :=
          (summable_nat_add_iff 1).mpr hsum
        have htsum1 : (∑' m : ℕ, ‖(F f).coeff m‖ ^ 2 * β m) =
            ∑' n : ℕ, ‖f.coeff n‖ ^ 2 * β (n + 1) := by
          rw [← hsum.sum_add_tsum_nat_add 1]
          have h0 : (F f).coeff 0 = 0 := rfl
          simp only [Finset.sum_range_one, h0, norm_zero, sq, zero_mul, zero_add]
          rfl
        rw [norm_sq_eq_tsum, norm_sq_eq_tsum, htsum1, ← tsum_mul_left]
        refine hsum1.tsum_le_tsum (fun n ↦ ?_) (f.summable_norm_sq_mul.mul_left C)
        have hpos : 0 < β n := IsDiscWeight.pos n
        have hle := le_ciSup hS n
        calc
          ‖f.coeff n‖ ^ 2 * β (n + 1)
            = (β (n + 1) / β n) * (‖f.coeff n‖ ^ 2 * β n) := by field_simp [hpos.ne']
          _ ≤ C * (‖f.coeff n‖ ^ 2 * β n) :=
              mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg _) hpos.le)
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f),
        ← Real.sqrt_mul hC_nonneg]
      exact Real.sqrt_le_sqrt hsq)

@[simp]
theorem coeff_shiftCLM_zero {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β)
    (f : WeightedHardySpace β) :
    (shiftCLM hS f).coeff 0 = 0 := by
  rfl

@[simp]
theorem coeff_shiftCLM_succ {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β)
    (f : WeightedHardySpace β) (n : ℕ) :
    (shiftCLM hS f).coeff (n + 1) = f.coeff n := by
  rfl

/-- Action of `shiftCLM` on `monomial β n`: `shiftCLM hS (monomial β n) = monomial β (n + 1)`. -/
theorem shiftCLM_monomial {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β) (n : ℕ) :
    shiftCLM hS (monomial β n) = monomial β (n + 1) := by
  refine ext_coeff fun m ↦ ?_
  cases m with
  | zero => simp
  | succ m =>
    simp only [coeff_shiftCLM_succ, coeff_monomial]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn]

/-- Pointwise evaluation of `shiftCLM hS f` on `Metric.ball (0 : ℂ) 1`:
`shiftCLM hS f z = z * f z`. -/
theorem shiftCLM_apply_of_mem {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β)
    (f : WeightedHardySpace β) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    shiftCLM hS f z = z * f z := by
  rw [(shiftCLM hS f).apply_of_mem hz, f.apply_of_mem hz]
  have hsum : Summable fun n : ℕ ↦ (shiftCLM hS f).coeff n * z ^ n :=
    IsDiscWeight.summable_mul_pow (shiftCLM hS f).summable_norm_sq_mul hz
  rw [← hsum.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, coeff_shiftCLM_zero, zero_mul, zero_add, coeff_shiftCLM_succ]
  rw [← tsum_mul_left]
  congr 1; ext n
  rw [pow_succ']; ring

/-- `shiftCLM hS f` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
theorem shiftCLM_apply_of_notMem {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β)
    (f : WeightedHardySpace β) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    shiftCLM hS f z = 0 :=
  (shiftCLM hS f).eq_zero_of_notMem hz

/-- Upper bound for the squared operator norm of `shiftCLM hS`. -/
theorem norm_shiftCLM_sq_le {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β) :
    ‖shiftCLM hS‖ ^ 2 ≤ ⨆ n : ℕ, β (n + 1) / β n := by
  set C : ℝ := ⨆ n : ℕ, β (n + 1) / β n
  have hC_nonneg : 0 ≤ C :=
    le_trans (div_nonneg (IsDiscWeight.nonneg 1) (IsDiscWeight.nonneg 0)) (le_ciSup hS 0)
  have hop : ‖shiftCLM hS‖ ≤ Real.sqrt C := by
    dsimp only [shiftCLM]
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg C) _
  calc
    ‖shiftCLM hS‖ ^ 2 ≤ (Real.sqrt C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = C := Real.sq_sqrt hC_nonneg

/-- Exact squared operator norm of `shiftCLM hS`: `‖shiftCLM hS‖ ^ 2 = ⨆ n : ℕ, β (n + 1) / β n`.
-/
theorem norm_shiftCLM_sq_eq {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β) :
    ‖shiftCLM hS‖ ^ 2 = ⨆ n : ℕ, β (n + 1) / β n := by
  refine le_antisymm (norm_shiftCLM_sq_le hS) (ciSup_le fun n ↦ ?_)
  have hpos : 0 < β n := IsDiscWeight.pos n
  have hle : ‖shiftCLM hS (monomial β n)‖ ≤ ‖shiftCLM hS‖ * ‖monomial β n‖ :=
    (shiftCLM hS).le_opNorm (monomial β n)
  have hsq : ‖shiftCLM hS (monomial β n)‖ ^ 2 ≤ ‖shiftCLM hS‖ ^ 2 * ‖monomial β n‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [shiftCLM_monomial hS n, norm_monomial, norm_monomial,
    Real.sq_sqrt (IsDiscWeight.nonneg (n + 1)), Real.sq_sqrt hpos.le] at hsq
  exact (div_le_iff₀ hpos).mpr hsq

private lemma inner_monomial_left {β : ℕ → ℝ} (n : ℕ) (f : WeightedHardySpace β) :
    ⟪monomial β n, f⟫_ℂ = (β n : ℂ) * f.coeff n := by
  rw [inner_def, tsum_eq_single n]
  · simp [mul_comm]
  · intro m hmn; simp [hmn]

/-- Coefficient formula for the Hilbert-space adjoint `(shiftCLM hS)†`:
`(adjoint (shiftCLM hS) f).coeff n = (β (n + 1) / β n) * f.coeff (n + 1)`. -/
theorem adjoint_shiftCLM_coeff {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β)
    (f : WeightedHardySpace β) (n : ℕ) :
    (ContinuousLinearMap.adjoint (shiftCLM hS) f).coeff n =
      ((β (n + 1) / β n : ℝ) : ℂ) * f.coeff (n + 1) := by
  have hpos : 0 < β n := IsDiscWeight.pos n
  have hinner : (β n : ℂ) * (ContinuousLinearMap.adjoint (shiftCLM hS) f).coeff n =
      (β (n + 1) : ℂ) * f.coeff (n + 1) := by
    rw [← inner_monomial_left, ContinuousLinearMap.adjoint_inner_right,
      shiftCLM_monomial hS n, inner_monomial_left]
  have hne : (β n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  calc
    (ContinuousLinearMap.adjoint (shiftCLM hS) f).coeff n
      = (β n : ℂ)⁻¹ *
          ((β n : ℂ) * (ContinuousLinearMap.adjoint (shiftCLM hS) f).coeff n) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (β n : ℂ)⁻¹ * ((β (n + 1) : ℂ) * f.coeff (n + 1)) := by rw [hinner]
    _ = ((β (n + 1) / β n : ℝ) : ℂ) * f.coeff (n + 1) := by
          push_cast; rw [div_eq_inv_mul, mul_assoc]

/-- Action of `(shiftCLM hS)†` on `monomial β 0`: `adjoint (shiftCLM hS) (monomial β 0) = 0`. -/
theorem adjoint_shiftCLM_monomial_zero {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β) :
    ContinuousLinearMap.adjoint (shiftCLM hS) (monomial β 0) = 0 := by
  refine ext_coeff fun n ↦ ?_
  rw [adjoint_shiftCLM_coeff, coeff_zero, coeff_monomial]
  simp

/-- Action of `(shiftCLM hS)†` on `monomial β (n + 1)`:
`adjoint (shiftCLM hS) (monomial β (n + 1)) = ((β (n + 1) / β n : ℝ) : ℂ) • monomial β n`. -/
theorem adjoint_shiftCLM_monomial_succ {β : ℕ → ℝ} [IsDiscWeight β] (hS : HasBoundedShift β)
    (n : ℕ) :
    ContinuousLinearMap.adjoint (shiftCLM hS) (monomial β (n + 1)) =
      (((β (n + 1) / β n : ℝ) : ℂ) • monomial β n) := by
  refine ext_coeff fun m ↦ ?_
  rw [adjoint_shiftCLM_coeff, coeff_smul, coeff_monomial, coeff_monomial]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

end UnilateralShift

/-! ### Section 3: Commutator Diagonalization and Berger--Shaw Trace Formula -/

section ShiftCommutator

private lemma shiftCLM_apply_hilbertBasis {β : ℕ → ℝ} [IsDiscWeight β]
    (hS : HasBoundedShift β) (n : ℕ) :
    shiftCLM hS (hilbertBasis β n) =
      ((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ) • hilbertBasis β (n + 1) := by
  rw [hilbertBasis_apply β n, map_smul, shiftCLM_monomial hS n,
    hilbertBasis_apply β (n + 1), smul_smul]
  congr 1
  have hreal : (Real.sqrt (β n))⁻¹ =
      Real.sqrt (β (n + 1) / β n) * (Real.sqrt (β (n + 1)))⁻¹ := by
    rw [Real.sqrt_div (IsDiscWeight.nonneg (n + 1)), div_eq_mul_inv]
    field_simp [(Real.sqrt_pos.mpr (IsDiscWeight.pos n)).ne',
      (Real.sqrt_pos.mpr (IsDiscWeight.pos (n + 1))).ne']
  exact_mod_cast hreal

private lemma shiftCLM_eq_weightedShift {β : ℕ → ℝ} [IsDiscWeight β]
    (hS : HasBoundedShift β) :
    ∃ hr : BddAbove (Set.range fun n : ℕ ↦ ‖((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ)‖),
      shiftCLM hS = ContinuousLinearMap.weightedShift (hilbertBasis β)
        (fun n : ℕ ↦ ((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ)) hr := by
  have hM_ex : ∃ M, M ∈ upperBounds (Set.range fun n : ℕ ↦ β (n + 1) / β n) := hS
  obtain ⟨M, hM⟩ := hM_ex
  have hr : BddAbove (Set.range fun n : ℕ ↦ ‖((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ)‖) := by
    refine ⟨Real.sqrt M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hM ⟨n, rfl⟩)
  refine ⟨hr, ContinuousLinearMap.ext fun x ↦ ?_⟩
  refine (((hilbertBasis β).hasSum_repr x).mapL _).unique ?_
  have hx := ((hilbertBasis β).hasSum_repr x).mapL
    (ContinuousLinearMap.weightedShift (hilbertBasis β)
      (fun n : ℕ ↦ ((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ)) hr)
  refine hx.congr_fun fun n ↦ ?_
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    shiftCLM_apply_hilbertBasis hS n, ContinuousLinearMap.weightedShift_apply_basis]

/-- Action of `[S†, S]` on `hilbertBasis β 0` for `S = shiftCLM hS`. -/
theorem shiftCommutator_apply_basis_zero {β : ℕ → ℝ} [IsDiscWeight β]
    (hS : HasBoundedShift β) :
    (ContinuousLinearMap.adjoint (shiftCLM hS) ∘L shiftCLM hS -
      shiftCLM hS ∘L ContinuousLinearMap.adjoint (shiftCLM hS)) (hilbertBasis β 0) =
      ((β 1 / β 0 : ℝ) : ℂ) • hilbertBasis β 0 := by
  have hW_ex := shiftCLM_eq_weightedShift hS
  obtain ⟨hr, hW⟩ := hW_ex
  rw [hW]
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.weightedShift_apply_basis, map_smul,
    ContinuousLinearMap.adjoint_weightedShift_apply_basis_succ,
    ContinuousLinearMap.adjoint_weightedShift_apply_basis_zero, map_zero, sub_zero, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (IsDiscWeight.nonneg 1) (IsDiscWeight.nonneg 0))]

/-- Action of `[S†, S]` on `hilbertBasis β (n + 1)` for `S = shiftCLM hS`. -/
theorem shiftCommutator_apply_basis_succ {β : ℕ → ℝ} [IsDiscWeight β]
    (hS : HasBoundedShift β) (n : ℕ) :
    (ContinuousLinearMap.adjoint (shiftCLM hS) ∘L shiftCLM hS -
      shiftCLM hS ∘L ContinuousLinearMap.adjoint (shiftCLM hS)) (hilbertBasis β (n + 1)) =
      ((β (n + 2) / β (n + 1) - β (n + 1) / β n : ℝ) : ℂ) • hilbertBasis β (n + 1) := by
  have hW_ex := shiftCLM_eq_weightedShift hS
  obtain ⟨hr, hW⟩ := hW_ex
  rw [hW]
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.weightedShift_apply_basis, map_smul,
    ContinuousLinearMap.adjoint_weightedShift_apply_basis_succ, smul_smul, ← sub_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (IsDiscWeight.nonneg (n + 2)) (IsDiscWeight.nonneg (n + 1))),
    Real.mul_self_sqrt (div_nonneg (IsDiscWeight.nonneg (n + 1)) (IsDiscWeight.nonneg n)),
    Complex.ofReal_sub]

/-- Trace-class characterization of `[S†, S]` on `WeightedHardySpace β`:
`[S†, S]` is trace class iff `∑' n, |β (n + 2) / β (n + 1) - β (n + 1) / β n| < ∞`. -/
theorem shiftCommutator_mem_traceClass_iff {β : ℕ → ℝ} [IsDiscWeight β]
    (hS : HasBoundedShift β) :
    (ContinuousLinearMap.adjoint (shiftCLM hS) ∘L shiftCLM hS -
      shiftCLM hS ∘L ContinuousLinearMap.adjoint (shiftCLM hS)) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (WeightedHardySpace β) (WeightedHardySpace β)).finiteSubmodule ↔
      Summable (fun n : ℕ ↦ |β (n + 2) / β (n + 1) - β (n + 1) / β n|) := by
  obtain ⟨hr, hW⟩ := shiftCLM_eq_weightedShift hS
  rw [hW, ContinuousLinearMap.weightedShiftCommutator_mem_traceClass_iff]
  refine summable_congr fun n ↦ ?_
  rw [Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (div_nonneg (IsDiscWeight.nonneg (n + 2)) (IsDiscWeight.nonneg (n + 1))),
    Real.sq_sqrt (div_nonneg (IsDiscWeight.nonneg (n + 1)) (IsDiscWeight.nonneg n))]

private lemma clm_eq_of_inner_eq' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S T : E →L[ℂ] E} (h : ∀ y x : E, ⟪y, S x⟫_ℂ = ⟪y, T x⟫_ℂ) : S = T := by
  ext x
  apply sub_eq_zero.mp
  apply (@inner_self_eq_zero ℂ).mp
  rw [inner_sub_right, h (S x - T x) x, sub_self]

private lemma adjoint_aeval_shiftCLM {β : ℕ → ℝ} [IsDiscWeight β]
    (hS : HasBoundedShift β) (g : Polynomial ℂ) :
    ContinuousLinearMap.adjoint (Polynomial.aeval (shiftCLM hS) g) =
      Polynomial.aeval (ContinuousLinearMap.adjoint (shiftCLM hS)) (g.map (starRingEnd ℂ)) := by
  have hadj_one : ContinuousLinearMap.adjoint
      (1 : WeightedHardySpace β →L[ℂ] WeightedHardySpace β) = 1 :=
    clm_eq_of_inner_eq' fun y x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]
      rfl
  have hadj_smul : ∀ (a : ℂ) (T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β),
      ContinuousLinearMap.adjoint (a • T) = star a • ContinuousLinearMap.adjoint T :=
    fun a T ↦ clm_eq_of_inner_eq' fun y x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, _root_.smul_apply,
        inner_smul_left, _root_.smul_apply, inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right, Complex.star_def]
  have hadj_pow : ∀ n : ℕ, ContinuousLinearMap.adjoint (shiftCLM hS ^ n) =
      ContinuousLinearMap.adjoint (shiftCLM hS) ^ n := by
    intro n; induction n with
    | zero => exact hadj_one
    | succ n ih =>
      rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.adjoint_comp, ih]
  induction g using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.map_C, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      hadj_smul, hadj_one, starRingEnd_apply]
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a _ =>
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.mul_def, starRingEnd_apply]
    rw [ContinuousLinearMap.adjoint_comp, hadj_smul, hadj_one, hadj_pow]
    ext x; simp

/-- Polynomial commutator ideal membership for the unilateral shift on `WeightedHardySpace β`. -/
theorem polyShiftCommutator_mem_traceClass {β : ℕ → ℝ} [IsDiscWeight β]
    (hS : HasBoundedShift β)
    (hsum : Summable (fun n : ℕ ↦ |β (n + 2) / β (n + 1) - β (n + 1) / β n|))
    (f g : Polynomial ℂ) :
    ContinuousLinearMap.adjoint (Polynomial.aeval (shiftCLM hS) g) ∘L
        Polynomial.aeval (shiftCLM hS) f -
      Polynomial.aeval (shiftCLM hS) f ∘L
        ContinuousLinearMap.adjoint (Polynomial.aeval (shiftCLM hS) g) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (WeightedHardySpace β) (WeightedHardySpace β)).finiteSubmodule := by
  rw [adjoint_aeval_shiftCLM]
  exact ContinuousLinearMap.polyCommutator_mem_traceClass_of_mem_traceClass
    ((shiftCommutator_mem_traceClass_iff hS).2 hsum) f (g.map (starRingEnd ℂ))

/-- **Berger--Shaw commutator trace formula on `WeightedHardySpace β`.**
If `β` is a disc weight with `HasBoundedShift β`, bounded ratio variation
`Summable (fun n ↦ |β (n + 2) / β (n + 1) - β (n + 1) / β n|)`, and `β (n + 1) / β n → 1`,
then for all `f, g : Polynomial ℂ`,
`([g(S)†, f(S)]).operatorTrace = ∫ z, deriv f.eval z * star (deriv g.eval z) ∂diskAreaMeasure`.
-/
theorem operatorTrace_polyShiftCommutator {β : ℕ → ℝ} [IsDiscWeight β]
    (hS : HasBoundedShift β)
    (hsum : Summable (fun n : ℕ ↦ |β (n + 2) / β (n + 1) - β (n + 1) / β n|))
    (hlim : Tendsto (fun n : ℕ ↦ β (n + 1) / β n) atTop (𝓝 1))
    (f g : Polynomial ℂ) :
    (ContinuousLinearMap.adjoint (Polynomial.aeval (shiftCLM hS) g) ∘L
        Polynomial.aeval (shiftCLM hS) f -
      Polynomial.aeval (shiftCLM hS) f ∘L
        ContinuousLinearMap.adjoint (Polynomial.aeval (shiftCLM hS) g)).operatorTrace =
      ∫ z, deriv f.eval z * star (deriv g.eval z) ∂Complex.diskAreaMeasure := by
  obtain ⟨hr, hW⟩ := shiftCLM_eq_weightedShift hS
  rw [hW]
  have htend_r : Tendsto (fun n : ℕ ↦ ‖((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ)‖)
      atTop (𝓝 1) := by
    have hs : Tendsto (fun n : ℕ ↦ Real.sqrt (β (n + 1) / β n)) atTop (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp hlim
    rw [Real.sqrt_one] at hs
    refine hs.congr fun n ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsum_r : Summable (fun n : ℕ ↦
      |‖((Real.sqrt (β (n + 2) / β (n + 1)) : ℝ) : ℂ)‖ ^ 2 -
        ‖((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ)‖ ^ 2|) := by
    refine hsum.congr fun n ↦ ?_
    rw [Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (IsDiscWeight.nonneg (n + 2)) (IsDiscWeight.nonneg (n + 1))),
      Real.sq_sqrt (div_nonneg (IsDiscWeight.nonneg (n + 1)) (IsDiscWeight.nonneg n))]
  exact ContinuousLinearMap.operatorTrace_polyWeightedShiftCommutator (hilbertBasis β)
    (fun n : ℕ ↦ ((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ)) hr htend_r hsum_r f g

/-- **Berger--Shaw commutator trace formula for positive discrete-concave weight sequences.**
Specialization of `operatorTrace_polyShiftCommutator` assuming only positivity, discrete concavity
`IsDiscreteConcave β`, and `β (n + 1) / β n → 1`. -/
theorem operatorTrace_polyShiftCommutator_of_concave {β : ℕ → ℝ} [IsDiscWeight β]
    (hconc : IsDiscreteConcave β)
    (hlim : Tendsto (fun n : ℕ ↦ β (n + 1) / β n) atTop (𝓝 1))
    (f g : Polynomial ℂ) :
    (ContinuousLinearMap.adjoint
        (Polynomial.aeval (shiftCLM (hasBoundedShift_of_tendsto_ratio hlim)) g) ∘L
      Polynomial.aeval (shiftCLM (hasBoundedShift_of_tendsto_ratio hlim)) f -
      Polynomial.aeval (shiftCLM (hasBoundedShift_of_tendsto_ratio hlim)) f ∘L
      ContinuousLinearMap.adjoint
        (Polynomial.aeval (shiftCLM (hasBoundedShift_of_tendsto_ratio hlim)) g)).operatorTrace =
      ∫ z, deriv f.eval z * star (deriv g.eval z) ∂Complex.diskAreaMeasure :=
  operatorTrace_polyShiftCommutator
    (hasBoundedShift_of_tendsto_ratio hlim)
    (hconc.ratio_summable_abs_sub IsDiscWeight.pos) hlim f g

private lemma bddAbove_monomialWeightedShift {β : ℕ → ℝ} (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖ * Real.sqrt (β (n + 1) / β n))) :
    BddAbove (Set.range fun n : ℕ ↦ ‖r n * ((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ)‖) := by
  obtain ⟨M, hM⟩ := hr
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hM ⟨n, rfl⟩

/-- Monomial-weighted unilateral shift `S_{r,β}` on `WeightedHardySpace β`, mapping
`monomial β n ↦ r n • monomial β (n + 1)`. -/
def monomialWeightedShift {β : ℕ → ℝ} [IsDiscWeight β] (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖ * Real.sqrt (β (n + 1) / β n))) :
    WeightedHardySpace β →L[ℂ] WeightedHardySpace β :=
  ContinuousLinearMap.weightedShift (hilbertBasis β)
    (fun n : ℕ ↦ r n * ((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ))
    (bddAbove_monomialWeightedShift r hr)

/-- Action of `monomialWeightedShift r hr` on `monomial β n`:
`monomialWeightedShift r hr (monomial β n) = r n • monomial β (n + 1)`. -/
@[simp]
theorem monomialWeightedShift_monomial {β : ℕ → ℝ} [IsDiscWeight β] (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖ * Real.sqrt (β (n + 1) / β n))) (n : ℕ) :
    monomialWeightedShift r hr (monomial β n) = r n • monomial β (n + 1) := by
  have hm : monomial β n = ((Real.sqrt (β n) : ℝ) : ℂ) • hilbertBasis β n := by
    have hsq : (Real.sqrt (β n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos n)).ne'
    rw [hilbertBasis_apply β n, smul_smul, mul_inv_cancel₀ hsq, one_smul]
  rw [hm, ContinuousLinearMap.map_smul, monomialWeightedShift,
    ContinuousLinearMap.weightedShift_apply_basis,
    hilbertBasis_apply β (n + 1), smul_smul, smul_smul]
  congr 1
  have hreal : Real.sqrt (β n) * Real.sqrt (β (n + 1) / β n) = Real.sqrt (β (n + 1)) := by
    rw [Real.sqrt_div (IsDiscWeight.nonneg (n + 1)),
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (IsDiscWeight.pos n)).ne']
  have hsq1 : (Real.sqrt (β (n + 1)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos (n + 1))).ne'
  rw [mul_left_comm, ← Complex.ofReal_mul, hreal, mul_assoc, mul_inv_cancel₀ hsq1, mul_one]

/-- **Generalized Berger--Shaw commutator trace formula for monomial-weighted shifts**
`S_{r,β}` on `WeightedHardySpace β`. -/
theorem operatorTrace_polyMonomialWeightedShiftCommutator {β : ℕ → ℝ} [IsDiscWeight β]
    (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖ * Real.sqrt (β (n + 1) / β n)))
    (htend : Tendsto (fun n : ℕ ↦ ‖r n‖ * Real.sqrt (β (n + 1) / β n)) atTop (𝓝 1))
    (hsum : Summable fun n : ℕ ↦
      |‖r (n + 1)‖ ^ 2 * (β (n + 2) / β (n + 1)) - ‖r n‖ ^ 2 * (β (n + 1) / β n)|)
    (f g : Polynomial ℂ) :
    (ContinuousLinearMap.adjoint (Polynomial.aeval (monomialWeightedShift r hr) g) ∘L
        Polynomial.aeval (monomialWeightedShift r hr) f -
      Polynomial.aeval (monomialWeightedShift r hr) f ∘L
        ContinuousLinearMap.adjoint
          (Polynomial.aeval (monomialWeightedShift r hr) g)).operatorTrace =
      ∫ z, deriv f.eval z * star (deriv g.eval z) ∂Complex.diskAreaMeasure := by
  have htend' : Tendsto (fun n : ℕ ↦ ‖r n * ((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ)‖)
      atTop (𝓝 1) :=
    htend.congr fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsum' : Summable (fun n : ℕ ↦
      |‖r (n + 1) * ((Real.sqrt (β (n + 2) / β (n + 1)) : ℝ) : ℂ)‖ ^ 2 -
        ‖r n * ((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ)‖ ^ 2|) := by
    refine hsum.congr fun n ↦ ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg (IsDiscWeight.nonneg (n + 2)) (IsDiscWeight.nonneg (n + 1))),
      Real.sq_sqrt (div_nonneg (IsDiscWeight.nonneg (n + 1)) (IsDiscWeight.nonneg n))]
  exact ContinuousLinearMap.operatorTrace_polyWeightedShiftCommutator (hilbertBasis β)
    (fun n : ℕ ↦ r n * ((Real.sqrt (β (n + 1) / β n) : ℝ) : ℂ))
    (bddAbove_monomialWeightedShift r hr) htend' hsum' f g

end ShiftCommutator

end WeightedHardySpace

end Complex
