module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.Martingale.Concentration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Predictable Truncation, Lenglart Control, and Freedman Dyadic Chaining

This module establishes the martingale empirical-process infrastructure needed for
smoothness-minimal asymptotic normality of nonlinear least-squares and quadratic martingale
$M$-estimators:

1. Predictable Lenglart control of maximal increments `max_{1 ≤ i ≤ n} |e_i| > √n` under the
   conditional Lindeberg condition.
2. Explicit integer-grid dyadic chaining nets on closed Euclidean balls and Freedman's exponential
   tail bound for truncated martingale empirical processes.
3. Local rescaled supremum convergence in probability on `√n`-shrinking balls for Lipschitz
   predictable remainders with vanishing modulus `ω_mod r → 0`.

## Main declarations

* `ProbabilityTheory.gridEntropyConst`, `ProbabilityTheory.gridEntropyConst_def`,
  `ProbabilityTheory.chainConst`, `ProbabilityTheory.chainConst_def`,
  `ProbabilityTheory.chainConst_pos`, `ProbabilityTheory.condVarSum`,
  `ProbabilityTheory.condVarSum_def`, `ProbabilityTheory.lindebergSum`,
  `ProbabilityTheory.lindebergSum_def`, `ProbabilityTheory.truncDiff`,
  `ProbabilityTheory.centeredTruncDiff`.
* `ProbabilityTheory.tendsto_measureReal_exists_abs_gt_sqrt_of_condLindeberg`,
  `ProbabilityTheory.freedman_chaining_truncated_ball_sup`,
  `ProbabilityTheory.ae_abs_Z_sub_Z_bar_le`,
  `ProbabilityTheory.tendsto_measureReal_exists_ball_sup_martingale_lipschitz_zero`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Predictable Truncation, Conditional Variance, and Lenglart Jump Control -/

section LenglartAndHelpers

/-- Truncated `1`-indexed increment `e (k + 1)` at threshold `√n`. -/
noncomputable def truncDiff {Ω : Type*} (e : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  e (k + 1) ω * Set.indicator {ω' | |e (k + 1) ω'| ≤ Real.sqrt (n : ℝ)} 1 ω

theorem truncDiff_def {Ω : Type*} (e : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    truncDiff e n k ω =
      e (k + 1) ω * Set.indicator {ω' | |e (k + 1) ω'| ≤ Real.sqrt (n : ℝ)} 1 ω := rfl

@[simp, grind =]
theorem truncDiff_of_abs_le {Ω : Type*} {e : ℕ → Ω → ℝ} {n k : ℕ} {ω : Ω}
    (h : |e (k + 1) ω| ≤ Real.sqrt (n : ℝ)) : truncDiff e n k ω = e (k + 1) ω := by
  simp [truncDiff, h]

/-- Predictably centered truncated increment `truncDiff e n k - P[truncDiff e n k | ℱ k]`. -/
noncomputable def centeredTruncDiff {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (P : Measure Ω) (e : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  truncDiff e n k ω - P[truncDiff e n k | ℱ k] ω

theorem centeredTruncDiff_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (P : Measure Ω) (e : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    centeredTruncDiff ℱ P e n k ω = truncDiff e n k ω - P[truncDiff e n k | ℱ k] ω := rfl

/-- Cumulative predictable quadratic variation `∑_{k < n} P[(e (k + 1))^2 | ℱ k]`. -/
noncomputable def condVarSum {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (P : Measure Ω) (e : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω

theorem condVarSum_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (P : Measure Ω) (e : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    condVarSum ℱ P e n ω = ∑ k ∈ Finset.range n, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω := rfl

/-- Normalized conditional Lindeberg sum at threshold `√n`. -/
noncomputable def lindebergSum {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (P : Measure Ω) (e : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
    P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
      ℱ (i - 1)] ω

theorem lindebergSum_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (P : Measure Ω) (e : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    lindebergSum ℱ P e n ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω := rfl

private lemma sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma integrable_mul_indicator_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {s : Set Ω} (hf : Integrable f P) (hs : MeasurableSet s) :
    Integrable (fun ω ↦ f ω * s.indicator 1 ω) P := by
  classical
  exact hf.norm.mono'
    (hf.aestronglyMeasurable.mul (stronglyMeasurable_const.indicator hs).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> simp)

private lemma sum_indicator_prefix_le {v : ℕ → ℝ} {m : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ j < m, 0 ≤ v j) :
    ∑ j ∈ Finset.range m,
      (if ∑ r ∈ Finset.range (j + 1), v r ≤ K then (1 : ℝ) else 0) * v j ≤ K := by
  induction m with
  | zero => simp [hK]
  | succ m ih =>
    by_cases hlast : ∑ r ∈ Finset.range (m + 1), v r ≤ K
    · refine (Finset.sum_le_sum fun j hj ↦ ?_).trans hlast
      have hsub : ∑ r ∈ Finset.range (j + 1), v r ≤ K :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
          fun r hr _ ↦ hv r (Finset.mem_range.mp hr)).trans hlast
      rw [ite_eq_left hsub, one_mul]
    · rw [Finset.sum_range_succ, ite_eq_right hlast, zero_mul, add_zero]
      exact ih fun j hj ↦ hv j (Nat.lt_succ_of_lt hj)

private lemma condExp_sub_condExp_sq_le {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    P[fun ω ↦ (Y ω - P[Y | m] ω) ^ 2 | m] ≤ᵐ[P] P[fun ω ↦ Y ω ^ 2 | m] := by
  let mY := P[Y | m]; have hmY2 : MemLp mY 2 P := hY.condExp one_le_two
  have hprod : Integrable (mY * Y) P := hmY2.integrable_mul hY
  have hpull : P[mY * Y | m] =ᵐ[P] fun ω ↦ mY ω ^ 2 :=
    (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hprod
      (hY.integrable one_le_two)).trans (.of_forall fun ω ↦ by simp [mY, sq])
  have hself : P[fun ω ↦ mY ω ^ 2 | m] = fun ω ↦ mY ω ^ 2 :=
    condExp_of_stronglyMeasurable hm (stronglyMeasurable_condExp.pow 2) hmY2.integrable_sq
  rw [show (fun ω ↦ (Y ω - mY ω) ^ 2) =
      ((fun ω ↦ Y ω ^ 2) - (2 : ℝ) • (mY * Y)) + fun ω ↦ mY ω ^ 2 by ext ω; simp; ring]
  filter_upwards [condExp_add (hY.integrable_sq.sub (hprod.smul (2 : ℝ))) hmY2.integrable_sq m,
    condExp_sub hY.integrable_sq (hprod.smul (2 : ℝ)) m, condExp_smul (μ := P) (2 : ℝ) (mY * Y) m,
    hpull] with ω h1 h2 h3 hp
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 hp
  rw [h1, h2, h3, hp, hself]; nlinarith [sq_nonneg (mY ω)]

/-- Convergence in probability to `0` of `lindebergSum ℱ P e n` under the conditional Lindeberg
hypothesis `hL`. -/
theorem tendsto_measureReal_lindebergSum_gt_zero
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {e : ℕ → Ω → ℝ}
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ dist (lindebergSum ℱ P e n ω) 0}) atTop (𝓝 0) :=
  tendsto_measureReal_dist_ge_of_tendsto_ae
    (fun _ ↦ (Finset.aemeasurable_fun_sum _ fun _ _ ↦ integrable_condExp.aemeasurable).const_mul _)
    ((hL 1 zero_lt_one).mono fun _ h ↦ by simpa only [lindebergSum, one_mul] using h) hδ

/-- **Predictable Lenglart maximal-jump control**: if a `1`-indexed square-integrable adapted
sequence `e` satisfies the conditional Lindeberg condition at scale `ε * √n`, then the probability
that any increment `|e i|` (`1 ≤ i ≤ n`) exceeds `√n` converges to `0` as `n → ∞`. -/
theorem tendsto_measureReal_exists_abs_gt_sqrt_of_condLindeberg
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη; have hδ : 0 < η / 2 := half_pos hη
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_measureReal_lindebergSum_gt_zero hL hδ).eventually (gt_mem_nhds hδ)] with n hn hLn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let A : ℕ → Set Ω := fun k ↦ {ω | Real.sqrt (n : ℝ) < |e (k + 1) ω|}
  have hA_m : ∀ k, MeasurableSet (A k) := fun k ↦
    measurableSet_lt measurable_const (((he_meas k).mono (ℱ.le (k + 1))).norm.measurable)
  let p : ℕ → Ω → ℝ := fun k ↦ P[(A k).indicator (1 : Ω → ℝ) | ℱ k]
  let C : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, p j ω
  have hCn_le : C n ≤ᵐ[P] lindebergSum ℱ P e n := by
    have hstep : ∀ k : Fin n, p k.1 ≤ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ *
        P[fun ω' ↦ (e (k.1 + 1) ω') ^ 2 * (A k.1).indicator 1 ω' | ℱ k.1] ω := fun k ↦ by
      let f2 : Ω → ℝ := fun ω' ↦ (e (k.1 + 1) ω') ^ 2 * (A k.1).indicator 1 ω'
      have hpt : ∀ ω', (A k.1).indicator (1 : Ω → ℝ) ω' ≤ (n : ℝ)⁻¹ * f2 ω' := fun ω' ↦ by
        dsimp only [f2]; rw [Set.indicator_apply]; split_ifs with hmem
        · simp only [Pi.one_apply, mul_one]
          have h1 := pow_lt_pow_left₀ hmem (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rw [Real.sq_sqrt (Nat.cast_nonneg n), sq_abs] at h1
          exact (one_le_inv_mul₀ hn_pos).mpr h1.le
        · simp
      filter_upwards [condExp_mono (m := ℱ k.1) ((integrable_const (1 : ℝ)).indicator (hA_m k.1))
          ((integrable_mul_indicator_one (he_L2 k.1).integrable_sq (hA_m k.1)).const_mul (n : ℝ)⁻¹)
          (ae_of_all _ hpt), condExp_smul (μ := P) (n : ℝ)⁻¹ f2 (ℱ k.1)] with ω hm hs
      exact hm.trans_eq hs
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    dsimp only [C, lindebergSum]; rw [sum_Icc_one_eq_sum_range_succ _ n, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ by simpa using hω ⟨k, Finset.mem_range.mp hk⟩
  let B : ℕ → Set Ω := fun k ↦ {ω | C (k + 1) ω ≤ η / 2}
  have hB_m : ∀ k, MeasurableSet[ℱ k] (B k) := fun k ↦ by
    have hC_sm : StronglyMeasurable[ℱ k] (C (k + 1)) := by
      rw [show C (k + 1) = ∑ j ∈ Finset.range (k + 1), p j by ext ω; simp [C]]
      exact Finset.stronglyMeasurable_sum _ fun j hj ↦
        stronglyMeasurable_condExp.mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    exact @measurableSet_le _ _ _ _ _ (ℱ k) _ _ _ _ _ hC_sm.measurable measurable_const
  let E : Set Ω := {ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|}
  have hE_eq : E = ⋃ k ∈ Finset.range n, A k := by
    ext ω; simp only [E, A, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨i, ⟨hi1, hin⟩, hlt⟩ ↦ ⟨i - 1, by omega, by rwa [Nat.sub_add_cancel hi1]⟩,
      fun ⟨k, hk, hlt⟩ ↦ ⟨k + 1, ⟨by omega, by omega⟩, hlt⟩⟩
  have hS_m : MeasurableSet (E ∩ {ω | C n ω ≤ η / 2}) := by
    have hC_sm : StronglyMeasurable (C n) := by
      rw [show C n = ∑ j ∈ Finset.range n, p j by ext ω; simp [C]]
      exact Finset.stronglyMeasurable_sum _ fun j _ ↦ stronglyMeasurable_condExp.mono (ℱ.le j)
    exact (hE_eq ▸ Finset.measurableSet_biUnion _ fun k _ ↦ hA_m k).inter
      (measurableSet_le hC_sm.measurable measurable_const)
  have hS_le : P.real (E ∩ {ω | C n ω ≤ η / 2}) ≤ η / 2 := by
    have hterm_int : ∀ k,
        Integrable (fun ω ↦ (B k).indicator (1 : Ω → ℝ) ω * (A k).indicator 1 ω) P :=
      fun k ↦ integrable_mul_indicator_one
        ((integrable_const (1 : ℝ)).indicator (ℱ.le k _ (hB_m k))) (hA_m k)
    have hp_int_B : ∀ k, Integrable (fun ω ↦ (B k).indicator (1 : Ω → ℝ) ω * p k ω) P := fun k ↦ by
      rw [show (fun ω ↦ (B k).indicator (1 : Ω → ℝ) ω * p k ω) = (B k).indicator (p k) by
        ext ω; by_cases h : ω ∈ B k <;> simp [h]]
      exact integrable_condExp.indicator (ℱ.le k _ (hB_m k))
    have hall_nn : ∀ᵐ ω ∂P, ∀ k : Fin n, 0 ≤ p k.1 ω := ae_all_iff.mpr fun k ↦
      condExp_nonneg (ae_of_all _ fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
    have hpt_S : (E ∩ {ω | C n ω ≤ η / 2}).indicator (1 : Ω → ℝ) ≤ᵐ[P]
        fun ω ↦ ∑ k ∈ Finset.range n, (B k).indicator (1 : Ω → ℝ) ω * (A k).indicator 1 ω := by
      filter_upwards [hall_nn] with ω hω_nn
      have hnn : ∀ j, 0 ≤ (B j).indicator (1 : Ω → ℝ) ω * (A j).indicator 1 ω := fun j ↦
        mul_nonneg (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
          (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
      by_cases hω : ω ∈ E ∩ {ω | C n ω ≤ η / 2}
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        obtain ⟨k, hk, hAk⟩ := Set.mem_iUnion₂.mp (hE_eq ▸ hω.1)
        have hBk : ω ∈ B k := show C (k + 1) ω ≤ η / 2 from
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
            fun j hj _ ↦ hω_nn ⟨j, Finset.mem_range.mp hj⟩).trans
            (Set.mem_ofPred_eq.mp hω.2)
        have h1 : (1 : ℝ) = (B k).indicator (1 : Ω → ℝ) ω * (A k).indicator 1 ω := by
          rw [Set.indicator_of_mem hBk, Set.indicator_of_mem hAk]; simp
        exact h1 ▸ Finset.single_le_sum (fun j _ ↦ hnn j) hk
      · rw [Set.indicator_of_notMem hω]; exact Finset.sum_nonneg fun j _ ↦ hnn j
    have htower : ∀ k, ∫ ω, (B k).indicator (1 : Ω → ℝ) ω * (A k).indicator 1 ω ∂P =
        ∫ ω, (B k).indicator (1 : Ω → ℝ) ω * p k ω ∂P := fun k ↦ by
      have hBm := ℱ.le k _ (hB_m k)
      rw [show (fun ω ↦ (B k).indicator (1 : Ω → ℝ) ω * (A k).indicator 1 ω) =
          (B k).indicator ((A k).indicator 1) by ext ω; by_cases h : ω ∈ B k <;> simp [h],
        show (fun ω ↦ (B k).indicator (1 : Ω → ℝ) ω * p k ω) = (B k).indicator (p k) by
          ext ω; by_cases h : ω ∈ B k <;> simp [h], integral_indicator hBm, integral_indicator hBm]
      exact (setIntegral_condExp (ℱ.le k) ((integrable_const 1).indicator (hA_m k)) (hB_m k)).symm
    have hsum_le : (fun ω ↦ ∑ k ∈ Finset.range n, (B k).indicator (1 : Ω → ℝ) ω * p k ω) ≤ᵐ[P]
        fun _ ↦ η / 2 := hall_nn.mono fun ω hω_nn ↦ by
      dsimp only; rw [Finset.sum_congr rfl fun k _ ↦ show (B k).indicator (1 : Ω → ℝ) ω * p k ω =
          (if ∑ r ∈ Finset.range (k + 1), p r ω ≤ η / 2 then (1 : ℝ) else 0) * p k ω by
        simp [B, C, Set.indicator_apply]]
      exact sum_indicator_prefix_le hδ.le fun j hj ↦ hω_nn ⟨j, hj⟩
    calc P.real (E ∩ {ω | C n ω ≤ η / 2})
        = ∫ ω, (E ∩ {ω | C n ω ≤ η / 2}).indicator (1 : Ω → ℝ) ω ∂P :=
          (integral_indicator_one hS_m).symm
      _ ≤ ∫ ω, (∑ k ∈ Finset.range n, (B k).indicator (1 : Ω → ℝ) ω * (A k).indicator 1 ω) ∂P :=
          integral_mono_ae ((integrable_const (1 : ℝ)).indicator hS_m)
            (integrable_finsetSum _ fun k _ ↦ hterm_int k) hpt_S
      _ = ∫ ω, (∑ k ∈ Finset.range n, (B k).indicator (1 : Ω → ℝ) ω * p k ω) ∂P := by
          rw [integral_finsetSum _ fun k _ ↦ hterm_int k, integral_finsetSum _ fun k _ ↦ hp_int_B k]
          exact Finset.sum_congr rfl fun k _ ↦ htower k
      _ ≤ ∫ _ : Ω, (η / 2) ∂P :=
          integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hp_int_B k) (integrable_const _)
            hsum_le
      _ = η / 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hC_tail : P.real {ω | η / 2 < C n ω} ≤
      P.real {ω | η / 2 ≤ dist (lindebergSum ℱ P e n ω) 0} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae <|
      hCn_le.mono fun ω hω hlt ↦ by
        simp only [Real.dist_eq, sub_zero] at hlt ⊢; exact hlt.le.trans (hω.trans (le_abs_self _)))
  have hLn' : P.real {ω | η / 2 ≤ dist (lindebergSum ℱ P e n ω) 0} < η / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hLn
  have hsubE : E ⊆ (E ∩ {ω | C n ω ≤ η / 2}) ∪ {ω | η / 2 < C n ω} := fun ω hω ↦ by
    by_cases hC : C n ω ≤ η / 2
    · exact Or.inl ⟨hω, hC⟩
    · exact Or.inr (lt_of_not_ge hC)
  exact ((measureReal_mono hsubE).trans (measureReal_union_le _ _)).trans_lt (by linarith)

private lemma measureReal_iUnion_exp_neg_succ_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℕ → Set Ω} {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ k : ℕ, P (S k) ≤ ENNReal.ofReal (c * Real.exp (-((k : ℝ) + 1)))) :
    P.real (⋃ k : ℕ, S k) ≤ c := by
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hr_lt : Real.exp (-1) < (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_strictAnti₀ (by norm_num) he1
  have hrew : (fun k : ℕ ↦ Real.exp (-((k : ℝ) + 1))) =
      fun k ↦ Real.exp (-1) * (Real.exp (-1)) ^ k := by
    ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have htsum : ∑' k : ℕ, Real.exp (-((k : ℝ) + 1)) ≤ 1 := by
    rw [hrew, tsum_mul_left,
      tsum_geometric_of_lt_one (Real.exp_pos _).le (hr_lt.trans (by norm_num)),
      ← div_eq_mul_inv, div_le_one (by linarith)]
    linarith
  have hsumm : Summable (fun k : ℕ ↦ c * Real.exp (-((k : ℝ) + 1))) :=
    (hrew ▸ (summable_geometric_of_lt_one (Real.exp_pos _).le
      (hr_lt.trans (by norm_num))).mul_left _).mul_left c
  refine ENNReal.toReal_le_of_le_ofReal hc <| (measure_iUnion_le _).trans <|
    (tsum_le_tsum hS).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
  exact ENNReal.ofReal_le_ofReal (by rw [tsum_mul_left]; exact mul_le_of_le_one_right hc htsum)

private lemma exists_two_mul_exp_neg_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ℝ, 0 ≤ u ∧ 2 * Real.exp (-u) < δ := by
  refine ⟨max 0 (Real.log (2 / δ) + 1), le_max_left _ _, ?_⟩
  have h1 := Real.exp_lt_exp.mpr
    (by linarith [le_max_right (0 : ℝ) (Real.log (2 / δ) + 1)] :
      -max 0 (Real.log (2 / δ) + 1) < -Real.log (2 / δ))
  have h2 : Real.exp (-Real.log (2 / δ)) = (2 / δ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 2 / δ)]
  rw [h2] at h1
  have h3 : 2 * (2 / δ)⁻¹ = δ := by field_simp [hδ.ne']
  linarith

private lemma tendsto_div_sqrt_nhdsGT_zero {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ K / Real.sqrt (n : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul K)
    ((eventually_ge_atTop 1).mono fun _ hn ↦
      div_pos hK (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))

end LenglartAndHelpers

/-! ### 2. Freedman Dyadic Chaining on Euclidean Balls -/

section FreedmanChaining

private lemma sum_range_add_one_mul_inv_two_pow_le (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k ≤ 4 := by
  have hex : ∀ m ≥ 1, ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k =
      4 - ((m : ℝ) + 2) * (2 : ℝ)⁻¹ ^ (m - 1) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp; norm_num
    | succ m hm ih =>
      have hp : (2 : ℝ)⁻¹ ^ (m - 1) = 2 * (2 : ℝ)⁻¹ ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        ring
      rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel, hp]; push_cast; ring
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · rw [hex N hpos]; linarith [show 0 ≤ ((N : ℝ) + 2) * (2 : ℝ)⁻¹ ^ (N - 1) by positivity]

private lemma sum_range_inv_two_pow_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ k ≤ 2 := by
  have hex : ∀ m : ℕ, ∑ k ∈ Finset.range m, (2 : ℝ)⁻¹ ^ k = 2 - 2 * (2 : ℝ)⁻¹ ^ m := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hex N]; linarith [show 0 ≤ 2 * (2 : ℝ)⁻¹ ^ N by positivity]

/-- Explicit integer-grid entropy constant in dimension `d`. -/
noncomputable def gridEntropyConst (d : ℕ) : ℝ :=
  2 * (d : ℝ) * Real.log (4 * (d : ℝ) + 1) + 2 * (d : ℝ) * Real.log 2 + 1

theorem gridEntropyConst_def (d : ℕ) :
    gridEntropyConst d =
      2 * (d : ℝ) * Real.log (4 * (d : ℝ) + 1) + 2 * (d : ℝ) * Real.log 2 + 1 := rfl

private lemma gridEntropyConst_pos (d : ℕ) : 0 < gridEntropyConst d := by
  dsimp only [gridEntropyConst]
  have h1 : 0 ≤ Real.log (4 * (d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

/-- Deterministic chaining constant depending on Euclidean dimension `d` and conditional-variance
bound `C_V`. -/
noncomputable def chainConst (d : ℕ) (C_V : ℝ) : ℝ :=
  4 * (Real.sqrt (2 * C_V) + 2) * (2 * gridEntropyConst d + 4)

theorem chainConst_def (d : ℕ) (C_V : ℝ) :
    chainConst d C_V = 4 * (Real.sqrt (2 * C_V) + 2) * (2 * gridEntropyConst d + 4) := rfl

theorem chainConst_pos (d : ℕ) {C_V : ℝ} (hCV : 0 < C_V) : 0 < chainConst d C_V := by
  dsimp only [chainConst]; have := gridEntropyConst_pos d; positivity

private lemma exists_dyadic_chain_nets {ι : Type*} [Fintype ι] [Nonempty ι] {R : ℝ} (hR : 0 < R) :
    ∃ (π : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (E_net : ℕ → Finset (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)),
      (∀ u, π 0 u = 0) ∧
      (∀ k u, u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R →
        π k u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R) ∧
      (∀ k u, u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R →
        ‖u - π k u‖ ≤ R * (2 : ℝ)⁻¹ ^ k) ∧
      (∀ k u, u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R →
        (π k u, π (k + 1) u) ∈ E_net k) ∧
      (∀ k p, p ∈ E_net k →
        p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R ∧
        p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R ∧
        ‖p.2 - p.1‖ ≤ 2 * R * (2 : ℝ)⁻¹ ^ k) ∧
      (∀ k, ((E_net k).card : ℝ) ≤
        Real.exp (gridEntropyConst (Fintype.card ι) * ((k : ℝ) + 1))) := by
  classical
  let d : ℕ := Fintype.card ι; have hd_pos : 0 < d := Fintype.card_pos
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  let M : ℕ → ℕ := fun k ↦ d * 2 ^ k
  have hM_pos : ∀ k, (0 : ℝ) < (M k : ℝ) := fun k ↦ by dsimp only [M]; positivity
  let s : ℕ → ℝ := fun k ↦ R / (M k : ℝ)
  have hs_pos : ∀ k, 0 < s k := fun k ↦ div_pos hR (hM_pos k)
  let box : ℕ → EuclideanSpace ℝ ι → (ι → ℤ) := fun k u j ↦ ⌊u.ofLp j / s k⌋
  let B_grid : ℕ → Finset (ι → ℤ) := fun k ↦
    Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(M k : ℤ)) (M k : ℤ)
  have hbox_mem : ∀ k u, u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R →
      box k u ∈ B_grid k := fun k u hu ↦ by
    rw [Fintype.mem_piFinset]; intro j; rw [Finset.mem_Icc]
    have hcoord : |u.ofLp j| ≤ R :=
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u j : |u.ofLp j| ≤ ‖u‖).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
    have hdiv : |u.ofLp j / s k| ≤ (M k : ℝ) := by
      rw [abs_div, abs_of_pos (hs_pos k), div_le_iff₀ (hs_pos k)]
      have : (M k : ℝ) * s k = R := by dsimp only [s]; field_simp [(hM_pos k).ne']
      linarith
    exact ⟨Int.le_floor.mpr (by simpa using (abs_le.mp hdiv).1),
      Int.floor_le_iff.mpr (by push_cast; linarith [(abs_le.mp hdiv).2])⟩
  let rep : ℕ → (ι → ℤ) → EuclideanSpace ℝ ι := fun k m ↦
    if h : ∃ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R, box k v = m
    then Classical.choose h else 0
  have hrep_ball : ∀ k m, rep k m ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R := fun k m ↦ by
    dsimp only [rep]; split_ifs with h
    · exact (Classical.choose_spec h).1
    · simp [Metric.mem_closedBall, hR.le]
  let π : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun k u ↦
    match k with | 0 => 0 | k + 1 => rep (k + 1) (box (k + 1) u)
  let N_fin : ℕ → Finset (EuclideanSpace ℝ ι) := fun k ↦
    match k with | 0 => {0} | k + 1 => (B_grid (k + 1)).image (rep (k + 1))
  let E_net : ℕ → Finset (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := fun k ↦
    ((N_fin k) ×ˢ (N_fin (k + 1))).filter fun p ↦ ‖p.2 - p.1‖ ≤ 2 * R * (2 : ℝ)⁻¹ ^ k
  have hπ_dist : ∀ k u, u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R →
      ‖u - π k u‖ ≤ R * (2 : ℝ)⁻¹ ^ k := fun k u hu ↦ by
    cases k with
    | zero => simpa [π, Metric.mem_closedBall, dist_zero_right] using hu
    | succ k =>
      have hex : ∃ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
          box (k + 1) v = box (k + 1) u := ⟨u, hu, rfl⟩
      have hspec := Classical.choose_spec hex
      rw [show π (k + 1) u = Classical.choose hex by dsimp only [π, rep]; rw [dite_eq_left hex]]
      let v := Classical.choose hex
      have hcoord : ∀ j : ι, |u.ofLp j - v.ofLp j| ≤ s (k + 1) := fun j ↦ by
        have hfl : (⌊v.ofLp j / s (k + 1)⌋ : ℝ) = (⌊u.ofLp j / s (k + 1)⌋ : ℝ) :=
          congrArg Int.cast (congrFun hspec.2 j)
        have habs : |u.ofLp j / s (k + 1) - v.ofLp j / s (k + 1)| ≤ 1 := abs_le.mpr
          ⟨by linarith [Int.floor_le (u.ofLp j / s (k + 1)),
              Int.lt_floor_add_one (v.ofLp j / s (k + 1))],
           by linarith [Int.lt_floor_add_one (u.ofLp j / s (k + 1)),
              Int.floor_le (v.ofLp j / s (k + 1))]⟩
        rwa [← sub_div, abs_div, abs_of_pos (hs_pos (k + 1)), div_le_one (hs_pos (k + 1))] at habs
      have hsq : ‖u - v‖ ^ 2 ≤ (R * (2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hsum : ∑ j : ι, ‖(u - v).ofLp j‖ ^ 2 ≤ (d : ℝ) * s (k + 1) ^ 2 :=
          (Finset.sum_le_sum (g := fun _ ↦ s (k + 1) ^ 2) fun j _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2).trans_eq
            (by simp [d])
        have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
          nlinarith
        refine hsum.trans ?_; dsimp only [s, M]
        rw [div_pow, Nat.cast_mul, mul_pow, Nat.cast_pow, Nat.cast_ofNat, mul_pow, inv_pow]
        have h2_pos : (0 : ℝ) < ((2 : ℝ) ^ (k + 1)) ^ 2 := by positivity
        rw [← mul_div_assoc, div_le_iff₀ (mul_pos (sq_pos_of_pos hd_real) h2_pos),
          show R ^ 2 * ((2 : ℝ) ^ (k + 1))⁻¹ ^ 2 * ((d : ℝ) ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2) =
            R ^ 2 * (d : ℝ) ^ 2 by rw [inv_pow]; field_simp [h2_pos.ne']]
        nlinarith [sq_nonneg R]
      nlinarith [norm_nonneg (u - v), show 0 ≤ R * (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
  have hN_card : ∀ k, ((N_fin k).card : ℝ) ≤ ((4 * (d : ℝ) + 1) * (2 : ℝ) ^ k) ^ d := fun k ↦ by
    cases k with
    | zero =>
      simp only [N_fin, Finset.card_singleton, Nat.cast_one, pow_zero, mul_one]
      exact one_le_pow₀ (by linarith)
    | succ k =>
      have hB_card : (B_grid (k + 1)).card = (2 * M (k + 1) + 1) ^ d := by
        simp only [B_grid, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, d,
          Int.card_Icc]
        congr 1; omega
      exact (Nat.cast_le.mpr Finset.card_image_le).trans <|
        (by rw [hB_card]; push_cast; rfl : ((B_grid (k + 1)).card : ℝ) = _).trans_le <|
          pow_le_pow_left₀ (by positivity) (by
            dsimp only [M]; push_cast
            nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k + 1)]) d
  refine ⟨π, E_net, fun _ ↦ rfl, ?_, hπ_dist, ?_, ?_, ?_⟩
  · intro k u _
    cases k with | zero => simp [π, Metric.mem_closedBall, hR.le] | succ k => exact hrep_ball _ _
  · intro k u hu; rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨?_, Finset.mem_image_of_mem _ (hbox_mem (k + 1) u hu)⟩, ?_⟩
    · cases k with
      | zero => simp [π, N_fin]
      | succ k => exact Finset.mem_image_of_mem _ (hbox_mem (k + 1) u hu)
    · have htri : ‖π (k + 1) u - π k u‖ ≤ ‖u - π k u‖ + ‖u - π (k + 1) u‖ := by
        simpa only [sub_sub_sub_cancel_left] using norm_sub_le (u - π k u) (u - π (k + 1) u)
      have h1 := hπ_dist (k + 1) u hu; rw [pow_succ'] at h1
      linarith [hπ_dist k u hu, show 0 ≤ R * (2 : ℝ)⁻¹ ^ k by positivity]
  · intro k p hp; rw [Finset.mem_filter, Finset.mem_product] at hp; refine ⟨?_, ?_, hp.2⟩
    · cases k with
      | zero =>
        simp only [N_fin, Finset.mem_singleton] at hp; rw [hp.1.1]
        simp [Metric.mem_closedBall, hR.le]
      | succ k => obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hp.1.1; exact hm ▸ hrep_ball (k + 1) m
    · obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hp.1.2; exact hm ▸ hrep_ball (k + 1) m
  · intro k
    have hcard_le : ((E_net k).card : ℝ) ≤ ((N_fin k).card : ℝ) * ((N_fin (k + 1)).card : ℝ) := by
      have h1 := Finset.card_filter_le ((N_fin k) ×ˢ (N_fin (k + 1)))
        (fun p ↦ ‖p.2 - p.1‖ ≤ 2 * R * (2 : ℝ)⁻¹ ^ k)
      rw [Finset.card_product] at h1; exact_mod_cast h1
    have hmon : ((4 * (d : ℝ) + 1) * (2 : ℝ) ^ k) ^ d ≤
        ((4 * (d : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) ^ d :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by positivity)) d
    have hprod : ((N_fin k).card : ℝ) * ((N_fin (k + 1)).card : ℝ) ≤
        ((4 * (d : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) ^ (2 * d) := by
      have h1 :=
        mul_le_mul ((hN_card k).trans hmon) (hN_card (k + 1)) (Nat.cast_nonneg _) (by positivity)
      rwa [← pow_add, ← two_mul] at h1
    have hlog : Real.log (((4 * (d : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) ^ (2 * d)) ≤
        gridEntropyConst d * ((k : ℝ) + 1) := by
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      dsimp only [gridEntropyConst]; push_cast
      have hlog1 : 0 ≤ Real.log (4 * (d : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hlog1)
          (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hlog2) (Nat.cast_nonneg (α := ℝ) k)]
    have hpos_rhs : 0 < ((4 * (d : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) ^ (2 * d) := by positivity
    exact (hcard_le.trans hprod).trans ((Real.exp_log hpos_rhs).symm ▸ Real.exp_le_exp.mpr hlog)

private lemma freedman_pair_truncated_bound
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    {n : ℕ} (hn : 1 ≤ n) {C_V L_pair lam : ℝ} (hCV : 0 < C_V) (hL_nn : 0 ≤ L_pair)
    (hlam : 0 < lam) {w : ℕ → Ω → ℝ}
    (hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k)) (hw_bdd : ∀ k ω, |w k ω| ≤ L_pair) :
    let t : ℝ := L_pair * Real.sqrt (n : ℝ) * (Real.sqrt (2 * C_V * lam) + 2 * lam)
    P.real ({ω | t < |∑ k ∈ Finset.range n, w k ω * centeredTruncDiff ℱ P e n k ω|} ∩
        {ω | condVarSum ℱ P e n ω ≤ C_V * (n : ℝ)}) ≤ 2 * Real.exp (-lam) := by
  intro t
  rcases eq_or_lt_of_le hL_nn with rfl | hL_pos
  · have hemp : {ω | t < |∑ k ∈ Finset.range n, w k ω * centeredTruncDiff ℱ P e n k ω|} ∩
        {ω | condVarSum ℱ P e n ω ≤ C_V * (n : ℝ)} = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hlt _
      have hz : ∑ k ∈ Finset.range n, w k ω * centeredTruncDiff ℱ P e n k ω = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [abs_nonpos_iff.mp (hw_bdd k ω)]
      rw [hz, abs_zero] at hlt; simp only [t, zero_mul] at hlt; exact lt_irrefl 0 hlt
    rw [hemp, measureReal_empty]; positivity
  have he_tr_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (truncDiff e n k) := fun k ↦
    (he_meas k).mul (stronglyMeasurable_const.indicator
      (@measurableSet_le _ _ _ _ _ (ℱ (k + 1)) _ _ _ _ _
        (he_meas k).norm.measurable measurable_const))
  have he_tr_bdd : ∀ k ω, |truncDiff e n k ω| ≤ Real.sqrt (n : ℝ) := fun k ω ↦ by
    dsimp only [truncDiff]; rw [Set.indicator_apply]; split_ifs with h
    · simpa only [Pi.one_apply, mul_one] using Set.mem_ofPred.mp h
    · simp [Real.sqrt_nonneg]
  have he_tr_L2 : ∀ k, MemLp (truncDiff e n k) 2 P := fun k ↦
    MemLp.of_bound ((he_tr_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable (Real.sqrt (n : ℝ))
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using he_tr_bdd k ω)
  have he_bar_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (centeredTruncDiff ℱ P e n k) := fun k ↦
    (he_tr_sm k).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))
  have he_bar_bdd : ∀ k, ∀ᵐ ω ∂P, |centeredTruncDiff ℱ P e n k ω| ≤ 2 * Real.sqrt (n : ℝ) :=
    fun k ↦ by
      have h1 := condExp_mono (m := ℱ k) ((he_tr_L2 k).integrable one_le_two)
        (integrable_const (Real.sqrt (n : ℝ))) (ae_of_all _ fun ω ↦ (abs_le.mp (he_tr_bdd k ω)).2)
      have h2 := condExp_mono (m := ℱ k) (integrable_const (-Real.sqrt (n : ℝ)))
        ((he_tr_L2 k).integrable one_le_two) (ae_of_all _ fun ω ↦ (abs_le.mp (he_tr_bdd k ω)).1)
      rw [condExp_const (ℱ.le k)] at h1 h2
      filter_upwards [h1, h2] with ω hω1 hω2
      exact (abs_sub _ _).trans (by linarith [he_tr_bdd k ω, abs_le.mpr ⟨hω2, hω1⟩])
  let ξ : ℕ → Ω → ℝ := fun k ↦ if k < n then w k * centeredTruncDiff ℱ P e n k else 0
  let M : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range m, ξ k ω
  have hξ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k) := fun k ↦ by
    dsimp only [ξ]; split_ifs
    · exact ((hw_meas k).mono (ℱ.mono (Nat.le_succ k))).mul (he_bar_sm k)
    · exact stronglyMeasurable_const
  have hξ_bdd : ∀ k, ∀ᵐ ω ∂P, |ξ k ω| ≤ 2 * L_pair * Real.sqrt (n : ℝ) := fun k ↦ by
    dsimp only [ξ]; split_ifs
    · filter_upwards [he_bar_bdd k] with ω hω
      rw [Pi.mul_apply, abs_mul]
      exact (mul_le_mul (hw_bdd k ω) hω (abs_nonneg _) hL_pos.le).trans_eq (by ring)
    · exact ae_of_all _ fun _ ↦ by simp only [Pi.zero_apply, abs_zero]; positivity
  have hξ_int : ∀ k, Integrable (ξ k) P := fun k ↦
    Integrable.of_bound ((hξ_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable _
      ((hξ_bdd k).mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
  have hM_adp : StronglyAdapted ℱ M := fun m ↦ by
    rw [show M m = ∑ k ∈ Finset.range m, ξ k by ext ω; simp [M]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hξ_sm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hM_int : ∀ m, Integrable (M m) P := fun m ↦ integrable_finsetSum _ fun k _ ↦ hξ_int k
  have hξ_cond0 : ∀ k, P[ξ k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    dsimp only [ξ]; split_ifs with hk
    · have he_bar_int : Integrable (centeredTruncDiff ℱ P e n k) P :=
        ((he_tr_L2 k).integrable one_le_two).sub integrable_condExp
      have he_bar_0 : P[centeredTruncDiff ℱ P e n k | ℱ k] =ᵐ[P] 0 := by
        have hsub := condExp_sub ((he_tr_L2 k).integrable one_le_two)
          (integrable_condExp (μ := P) (m := ℱ k) (f := truncDiff e n k)) (ℱ k)
        have hid := condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp
          (integrable_condExp (μ := P) (m := ℱ k) (f := truncDiff e n k))
        filter_upwards [hsub] with ω hω
        change P[truncDiff e n k - P[truncDiff e n k | ℱ k] | ℱ k] ω = 0
        rw [hω, Pi.sub_apply, hid, sub_self]
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hw_meas k)
        (by simpa only [ξ, ite_eq_left hk] using hξ_int k) he_bar_int, he_bar_0] with ω hp h0
      simp only [Pi.mul_apply, Pi.zero_apply] at hp h0 ⊢; rw [hp, h0, mul_zero]
    · simp
  have hM_mg : Martingale M ℱ P := martingale_nat hM_adp hM_int fun k ↦ by
    rw [show M (k + 1) = M k + ξ k by ext ω; simp [M, Finset.sum_range_succ]]
    have hMk := condExp_of_stronglyMeasurable (ℱ.le k) (hM_adp k) (hM_int k)
    filter_upwards [condExp_add (hM_int k) (hξ_int k) (ℱ k), hξ_cond0 k] with ω ha h0
    simp only [Pi.add_apply] at ha; rw [ha, hMk, h0, Pi.zero_apply, add_zero]
  have hPQV_le :
      predictableQuadVariation M ℱ P n ≤ᵐ[P] fun ω ↦ L_pair ^ 2 * condVarSum ℱ P e n ω := by
    have hstep : ∀ k : Fin n, P[fun ω' ↦ ‖M (k.1 + 1) ω' - M k.1 ω'‖ ^ 2 | ℱ k.1] ≤ᵐ[P]
        fun ω' ↦ L_pair ^ 2 * P[fun ω'' ↦ (e (k.1 + 1) ω'') ^ 2 | ℱ k.1] ω' := fun k ↦ by
      let f2 : Ω → ℝ := fun ω' ↦ centeredTruncDiff ℱ P e n k.1 ω' ^ 2
      rw [show (fun ω' ↦ ‖M (k.1 + 1) ω' - M k.1 ω'‖ ^ 2) = (w k.1 ^ 2) * f2 by
        ext ω'; simp [M, Finset.sum_range_succ, ξ, k.2, f2, mul_pow]]
      have he_bar_L2 : MemLp (centeredTruncDiff ℱ P e n k.1) 2 P :=
        (he_tr_L2 k.1).sub ((he_tr_L2 k.1).condExp one_le_two)
      have hprod_int : Integrable ((w k.1 ^ 2) * f2) P :=
        (he_bar_L2.integrable_sq.const_mul (L_pair ^ 2)).mono'
          ((((hw_meas k.1).mono (ℱ.le k.1)).pow 2).mul
            (((he_bar_sm k.1).mono (ℱ.le (k.1 + 1))).pow 2)).aestronglyMeasurable
          (ae_of_all _ fun ω' ↦ by
            simp only [Pi.mul_apply, Pi.pow_apply, f2, Real.norm_eq_abs]
            rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right
              (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw_bdd k.1 ω') 2)
              (sq_nonneg _))
      have hvar2 : P[fun ω' ↦ truncDiff e n k.1 ω' ^ 2 | ℱ k.1] ≤ᵐ[P]
          P[fun ω' ↦ (e (k.1 + 1) ω') ^ 2 | ℱ k.1] :=
        condExp_mono (he_tr_L2 k.1).integrable_sq (he_L2 k.1).integrable_sq (ae_of_all _ fun ω' ↦ by
          dsimp only [truncDiff]; rw [Set.indicator_apply]; split_ifs <;> simp [sq_nonneg])
      filter_upwards [condExp_mul_of_stronglyMeasurable_left ((hw_meas k.1).pow 2) hprod_int
        he_bar_L2.integrable_sq, condExp_sub_condExp_sq_le (ℱ.le k.1) (he_tr_L2 k.1), hvar2,
        condExp_nonneg (m := ℱ k.1) (ae_of_all P fun ω' ↦ sq_nonneg (e (k.1 + 1) ω'))]
        with ω hp h1 h2 hnn
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, f2] at hp hnn ⊢; rw [hp]
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw_bdd k.1 ω) 2) hnn)
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    rw [predictableQuadVariation_def, condVarSum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ hω ⟨k, Finset.mem_range.mp hk⟩
  let b : ℝ := 2 * L_pair * Real.sqrt (n : ℝ); let v : ℝ := L_pair ^ 2 * C_V * (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfreed := hM_mg.measureReal_exists_abs_ge_and_predictableQuadVariation_le (b := b) (v := v)
    (ε := t) (ae_of_all _ fun _ ↦ by simp [M]) (by dsimp only [b]; positivity)
    (fun k ↦ (hξ_bdd k).mono fun ω hω ↦ by simpa [M, b, Finset.sum_range_succ] using hω)
    (by dsimp only [t]; positivity) (by dsimp only [v]; positivity)
  have hmeas_le : P.real ({ω | t < |∑ k ∈ Finset.range n, w k ω * centeredTruncDiff ℱ P e n k ω|} ∩
      {ω | condVarSum ℱ P e n ω ≤ C_V * (n : ℝ)}) ≤
      P.real {ω | ∃ m : ℕ, t ≤ |M m ω| ∧ predictableQuadVariation M ℱ P m ω ≤ v} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae <|
      hPQV_le.mono fun ω hω ⟨hlt, hVn⟩ ↦ ⟨n, by
        rw [show M n ω = ∑ k ∈ Finset.range n, w k ω * centeredTruncDiff ℱ P e n k ω from
          Finset.sum_congr rfl fun k hk ↦ by simp [ξ, Finset.mem_range.mp hk]]
        exact hlt.le,
        hω.trans ((mul_le_mul_of_nonneg_left hVn (sq_nonneg _)).trans_eq
          (by dsimp only [v]; ring))⟩)
  have hexp_le : -t ^ 2 / (2 * (v + b * t / 3)) ≤ -lam := by
    let α : ℝ := Real.sqrt (2 * C_V * lam) + 2 * lam
    rw [div_le_iff₀ (by positivity : 0 < 2 * (v + b * t / 3))]
    have hα_ineq : 2 * lam * (C_V + 2 * α / 3) ≤ α ^ 2 := by
      have h1 : α ^ 2 = 2 * C_V * lam + 4 * lam * Real.sqrt (2 * C_V * lam) + 4 * lam ^ 2 := by
        dsimp only [α]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * C_V * lam)]
      have h2 : 2 * lam * (C_V + 2 * α / 3) =
          2 * C_V * lam + (4 / 3) * lam * Real.sqrt (2 * C_V * lam) + (8 / 3) * lam ^ 2 := by
        dsimp only [α]; ring
      nlinarith [mul_nonneg hlam.le (Real.sqrt_nonneg (2 * C_V * lam)), sq_nonneg lam]
    have hmul_ineq := mul_le_mul_of_nonneg_left hα_ineq (by positivity : 0 ≤ L_pair ^ 2 * (n : ℝ))
    have hlhs : L_pair ^ 2 * (n : ℝ) * α ^ 2 = t ^ 2 := by
      change _ = (L_pair * Real.sqrt (n : ℝ) * α) ^ 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hrhs : L_pair ^ 2 * (n : ℝ) * (2 * lam * (C_V + 2 * α / 3)) =
        lam * (2 * (v + b * t / 3)) := by
      have hbt : b * t = 2 * L_pair ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * α := by
        dsimp only [b]; change 2 * L_pair * √↑n * (L_pair * √↑n * α) = _; ring
      rw [hbt, Real.mul_self_sqrt (Nat.cast_nonneg n)]; dsimp only [v]; ring
    linarith
  exact hmeas_le.trans (hfreed.trans (by gcongr))

/-- Dyadic chaining tail bound on `closedBall 0 R` for the truncated, predictably centered
empirical process `∑ k < n, g (k + 1) ω h * centeredTruncDiff ℱ P e n k ω`. -/
theorem freedman_chaining_truncated_ball_sup
    {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    {g : ℕ → Ω → EuclideanSpace ℝ ι → ℝ} {n : ℕ} (hn : 1 ≤ n) {R L_lip C_V u_param : ℝ}
    (hR : 0 < R) (hL_nn : 0 ≤ L_lip) (hCV : 0 < C_V) (hu_nn : 0 ≤ u_param)
    (hg0 : ∀ k ω, g (k + 1) ω 0 = 0)
    (hg_meas : ∀ k, ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
      StronglyMeasurable[ℱ k] (fun ω ↦ g (k + 1) ω h))
    (hg_lip : ∀ k ω, ∀ h₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
      ∀ h₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
      |g (k + 1) ω h₁ - g (k + 1) ω h₂| ≤ L_lip * ‖h₁ - h₂‖) :
    P.real ({ω | ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        L_lip * R * Real.sqrt (n : ℝ) * chainConst (Fintype.card ι) C_V * (1 + u_param) <
          |∑ k ∈ Finset.range n, g (k + 1) ω h * centeredTruncDiff ℱ P e n k ω|} ∩
        {ω | condVarSum ℱ P e n ω ≤ C_V * (n : ℝ)}) ≤ 2 * Real.exp (-u_param) := by
  let Z_bar : Ω → EuclideanSpace ℝ ι → ℝ := fun ω h ↦
    ∑ k ∈ Finset.range n, g (k + 1) ω h * centeredTruncDiff ℱ P e n k ω
  let T_tot : ℝ := L_lip * R * Real.sqrt (n : ℝ) * chainConst (Fintype.card ι) C_V * (1 + u_param)
  by_cases hne : Nonempty ι
  · let A_d : ℝ := gridEntropyConst (Fintype.card ι)
    have hAd_pos : 0 < A_d := gridEntropyConst_pos (Fintype.card ι)
    obtain ⟨π, E_net, hπ0, hπ_ball, hπ_dist, hπ_edge, hE_prop, hE_card⟩ :=
      exists_dyadic_chain_nets (ι := ι) hR
    let lam : ℕ → ℝ := fun k ↦ (A_d + 1) * ((k : ℝ) + 1) + u_param
    let L_k : ℕ → ℝ := fun k ↦ L_lip * (2 * R * (2 : ℝ)⁻¹ ^ k)
    let t_k : ℕ → ℝ := fun k ↦ L_k k * Real.sqrt (n : ℝ) * (Real.sqrt (2 * C_V * lam k) + 2 * lam k)
    let S_edge : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → Set Ω := fun k p ↦
      {ω | t_k k < |∑ j ∈ Finset.range n,
          (g (j + 1) ω p.2 - g (j + 1) ω p.1) * centeredTruncDiff ℱ P e n j ω|} ∩
        {ω | condVarSum ℱ P e n ω ≤ C_V * (n : ℝ)}
    have ht_sum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, t_k k ≤ T_tot := fun N ↦ by
      have hterm : ∀ k : ℕ,
          t_k k ≤ (2 * L_lip * R * Real.sqrt (n : ℝ)) * (Real.sqrt (2 * C_V) + 2) *
          ((A_d + 1) * (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) + (u_param + 1) * (2 : ℝ)⁻¹ ^ k) :=
        fun k ↦ by
          have hlam_nn : 0 ≤ lam k := by dsimp only [lam]; positivity
          have hsqrt_le : Real.sqrt (2 * C_V * lam k) ≤ Real.sqrt (2 * C_V) * (lam k + 1) := by
            rw [Real.sqrt_mul (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) (Real.sqrt_nonneg _)
          calc t_k k ≤ L_k k * Real.sqrt (n : ℝ) * ((Real.sqrt (2 * C_V) + 2) * (lam k + 1)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [L_k]; positivity)
            _ = _ := by dsimp only [L_k, lam]; ring
      calc ∑ k ∈ Finset.range N, t_k k
          ≤ (2 * L_lip * R * Real.sqrt (n : ℝ)) * (Real.sqrt (2 * C_V) + 2) *
              ((A_d + 1) * (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) +
                (u_param + 1) * (∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ k)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_le_sum fun k _ ↦ hterm k
        _ ≤ (2 * L_lip * R * Real.sqrt (n : ℝ)) * (Real.sqrt (2 * C_V) + 2) *
              ((A_d + 1) * 4 + (u_param + 1) * 2) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (sum_range_add_one_mul_inv_two_pow_le N)
                (by positivity))
              (mul_le_mul_of_nonneg_left (sum_range_inv_two_pow_le N) (by positivity)))
              (by positivity)
        _ ≤ T_tot := by
            dsimp only [T_tot, chainConst]
            rw [show (2 * L_lip * R * Real.sqrt (n : ℝ)) * (Real.sqrt (2 * C_V) + 2) *
                  ((A_d + 1) * 4 + (u_param + 1) * 2) =
                (L_lip * R * Real.sqrt (n : ℝ) * (Real.sqrt (2 * C_V) + 2)) *
                  (2 * ((A_d + 1) * 4 + (u_param + 1) * 2)) by ring,
              show L_lip * R * Real.sqrt (n : ℝ) *
                  (4 * (Real.sqrt (2 * C_V) + 2) * (2 * A_d + 4)) * (1 + u_param) =
                (L_lip * R * Real.sqrt (n : ℝ) * (Real.sqrt (2 * C_V) + 2)) *
                  (4 * (2 * A_d + 4) * (1 + u_param)) by ring]
            exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have hsub : {ω | ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R, T_tot < |Z_bar ω h|} ∩
        {ω | condVarSum ℱ P e n ω ≤ C_V * (n : ℝ)} ⊆ ⋃ k : ℕ, ⋃ p ∈ E_net k, S_edge k p := by
      rintro ω ⟨⟨h, hh, hT_lt⟩, hVn⟩; by_contra hnot
      simp only [Set.mem_iUnion, S_edge, Set.mem_inter_iff, Set.mem_ofPred_eq, not_exists,
        not_and] at hnot
      have hstep : ∀ k : ℕ, |Z_bar ω (π (k + 1) h) - Z_bar ω (π k h)| ≤ t_k k := fun k ↦ by
        have hle := not_lt.mp fun hlt ↦ hnot k (π k h, π (k + 1) h) (hπ_edge k h hh) hlt hVn
        rwa [show Z_bar ω (π (k + 1) h) - Z_bar ω (π k h) = ∑ j ∈ Finset.range n,
            (g (j + 1) ω (π (k + 1) h) - g (j + 1) ω (π k h)) * centeredTruncDiff ℱ P e n j ω by
          dsimp only [Z_bar]; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring]
      have hN_le : ∀ N : ℕ, |Z_bar ω (π N h)| ≤ T_tot := fun N ↦ by
        have h0 : Z_bar ω (π 0 h) = 0 := by
          rw [hπ0 h]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hg0 j ω, zero_mul]
        rw [show Z_bar ω (π N h) =
              ∑ k ∈ Finset.range N, (Z_bar ω (π (k + 1) h) - Z_bar ω (π k h)) by
          rw [Finset.sum_range_sub (fun k ↦ Z_bar ω (π k h)) N, h0, sub_zero]]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ hstep k).trans (ht_sum_le N))
      have hlim : Tendsto (fun N : ℕ ↦ |Z_bar ω (π N h)|) atTop (𝓝 |Z_bar ω h|) := by
        let M_e : ℝ := ∑ j ∈ Finset.range n, |centeredTruncDiff ℱ P e n j ω|
        have hM_nn : 0 ≤ M_e := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hgeo : Tendsto (fun N : ℕ ↦ M_e * L_lip * R * (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (M_e * L_lip * R)
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [hgeo.eventually (gt_mem_nhds hε)] with N hN
        rw [Real.dist_eq]
        have h2 : |Z_bar ω (π N h) - Z_bar ω h| ≤ M_e * (L_lip * ‖π N h - h‖) := by
          dsimp only [Z_bar, M_e]; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [show g (j + 1) ω (π N h) * centeredTruncDiff ℱ P e n j ω -
              g (j + 1) ω h * centeredTruncDiff ℱ P e n j ω =
              (g (j + 1) ω (π N h) - g (j + 1) ω h) * centeredTruncDiff ℱ P e n j ω by ring,
            abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (hg_lip j ω (π N h) (hπ_ball N h hh) h hh) (abs_nonneg _)
        have h3 : ‖π N h - h‖ ≤ R * (2 : ℝ)⁻¹ ^ N := by rw [norm_sub_rev]; exact hπ_dist N h hh
        have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hL_nn) hM_nn
        have hN' : M_e * L_lip * R * (2 : ℝ)⁻¹ ^ N < ε := by
          simpa only [Real.dist_eq, sub_zero,
            abs_of_nonneg (by positivity : 0 ≤ M_e * L_lip * R * (2 : ℝ)⁻¹ ^ N)] using hN
        linarith [abs_abs_sub_abs_le (Z_bar ω (π N h)) (Z_bar ω h)]
      exact not_lt_of_ge (le_of_tendsto hlim (Eventually.of_forall hN_le)) hT_lt
    have hlevel : ∀ k : ℕ, P (⋃ p ∈ E_net k, S_edge k p) ≤
        ENNReal.ofReal (2 * Real.exp (-u_param) * Real.exp (-((k : ℝ) + 1))) := fun k ↦ by
      rw [← ofReal_measureReal (h := measure_ne_top P _)]; refine ENNReal.ofReal_le_ofReal ?_
      calc P.real (⋃ p ∈ E_net k, S_edge k p)
          ≤ ∑ p ∈ E_net k, P.real (S_edge k p) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _ ∈ E_net k, (2 * Real.exp (-lam k)) := Finset.sum_le_sum fun p hp ↦ by
            obtain ⟨hp1, hp2, hpdist⟩ := hE_prop k p hp
            exact freedman_pair_truncated_bound he_meas he_L2 hn hCV
              (by dsimp only [L_k]; positivity) (by dsimp only [lam]; positivity)
              (fun j ↦ (hg_meas j p.2 hp2).sub (hg_meas j p.1 hp1))
              (fun j ω ↦ (hg_lip j ω p.2 hp2 p.1 hp1).trans
                (mul_le_mul_of_nonneg_left hpdist hL_nn))
        _ = ((E_net k).card : ℝ) * (2 * Real.exp (-lam k)) := by simp [nsmul_eq_mul]
        _ ≤ Real.exp (A_d * ((k : ℝ) + 1)) * (2 * Real.exp (-lam k)) :=
            mul_le_mul_of_nonneg_right (hE_card k) (by positivity)
        _ = 2 * Real.exp (-u_param) * Real.exp (-((k : ℝ) + 1)) := by
            rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
            congr 2; dsimp only [lam]; ring
    exact (measureReal_mono (μ := P) (h₂ := measure_ne_top P _) hsub).trans
      (measureReal_iUnion_exp_neg_succ_le (by positivity) hlevel)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hemp : {ω | ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R, T_tot < |Z_bar ω h|} ∩
        {ω | condVarSum ℱ P e n ω ≤ C_V * (n : ℝ)} = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro ⟨h, _, hlt⟩ _
      have hz : Z_bar ω h = 0 := by
        rw [Subsingleton.elim h 0]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hg0 j ω, zero_mul]
      rw [hz, abs_zero] at hlt; have := chainConst_pos (Fintype.card ι) hCV
      linarith [show 0 ≤ T_tot by dsimp only [T_tot]; positivity]
    rw [hemp, measureReal_empty]; positivity

/-- Pathwise bias bound comparing the untruncated empirical process against its predictably
centered truncated counterpart on `{ω | ∀ i ∈ Icc 1 n, |e i ω| ≤ √n}`. -/
theorem ae_abs_Z_sub_Z_bar_le
    {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P) (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    {g : ℕ → Ω → EuclideanSpace ℝ ι → ℝ} {n : ℕ} (hn : 1 ≤ n) {R L_lip : ℝ}
    (hR : 0 < R) (hL_nn : 0 ≤ L_lip) (hg0 : ∀ k ω, g (k + 1) ω 0 = 0)
    (hg_lip : ∀ k ω, ∀ h₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
      ∀ h₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
      |g (k + 1) ω h₁ - g (k + 1) ω h₂| ≤ L_lip * ‖h₁ - h₂‖) :
    ∀ᵐ ω ∂P, (∀ i ∈ Finset.Icc 1 n, |e i ω| ≤ Real.sqrt (n : ℝ)) →
      ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        |∑ i ∈ Finset.Icc 1 n, e i ω * g i ω h -
          ∑ k ∈ Finset.range n, g (k + 1) ω h * centeredTruncDiff ℱ P e n k ω| ≤
          L_lip * R * Real.sqrt (n : ℝ) * lindebergSum ℱ P e n ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hstep : ∀ k : Fin n, ∀ᵐ ω ∂P, |P[truncDiff e n k.1 | ℱ k.1] ω| ≤
      (Real.sqrt (n : ℝ))⁻¹ * P[fun ω' ↦ (e (k.1 + 1) ω') ^ 2 *
        Set.indicator {ω'' | Real.sqrt (n : ℝ) < |e (k.1 + 1) ω''|} 1 ω' | ℱ k.1] ω := fun k ↦ by
    let B : Set Ω := {ω'' | Real.sqrt (n : ℝ) < |e (k.1 + 1) ω''|}
    have hA_m : MeasurableSet {ω'' | |e (k.1 + 1) ω''| ≤ Real.sqrt (n : ℝ)} :=
      measurableSet_le ((he_meas k.1).mono (ℱ.le (k.1 + 1))).norm.measurable measurable_const
    have hB_m : MeasurableSet B :=
      measurableSet_lt measurable_const ((he_meas k.1).mono (ℱ.le (k.1 + 1))).norm.measurable
    let fB : Ω → ℝ := fun ω' ↦ e (k.1 + 1) ω' * B.indicator 1 ω'
    let fB2 : Ω → ℝ := fun ω' ↦ (e (k.1 + 1) ω') ^ 2 * B.indicator 1 ω'
    let gB2 : Ω → ℝ := fun ω' ↦ (Real.sqrt (n : ℝ))⁻¹ * fB2 ω'
    have hfA_int : Integrable (truncDiff e n k.1) P :=
      integrable_mul_indicator_one ((he_L2 k.1).integrable one_le_two) hA_m
    have hfB_int : Integrable fB P :=
      integrable_mul_indicator_one ((he_L2 k.1).integrable one_le_two) hB_m
    have hfB2_int : Integrable fB2 P := integrable_mul_indicator_one (he_L2 k.1).integrable_sq hB_m
    have hsum_eq : e (k.1 + 1) = truncDiff e n k.1 + fB := by
      ext ω'; simp only [Pi.add_apply, truncDiff, fB, B, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases h : |e (k.1 + 1) ω'| ≤ Real.sqrt (n : ℝ)
      · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h)]; simp
      · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h)]; simp
    have hpt : ∀ ω', |fB ω'| ≤ gB2 ω' := fun ω' ↦ by
      dsimp only [fB, fB2, gB2]; rw [Set.indicator_apply]; split_ifs with h
      · simp only [Pi.one_apply, mul_one]
        exact (le_inv_mul_iff₀ hsqrt_pos).mpr
          (by nlinarith [show Real.sqrt (n : ℝ) < |e (k.1 + 1) ω'| from h,
            sq_abs (e (k.1 + 1) ω'), abs_nonneg (e (k.1 + 1) ω')])
      · simp
    filter_upwards [he_cond k.1, condExp_add hfA_int hfB_int (ℱ k.1),
      condExp_mono (m := ℱ k.1) hfB_int (hfB2_int.const_mul (Real.sqrt (n : ℝ))⁻¹)
        (ae_of_all _ fun ω' ↦ (le_abs_self _).trans (hpt ω')),
      condExp_mono (m := ℱ k.1) ((hfB2_int.const_mul (Real.sqrt (n : ℝ))⁻¹).neg) hfB_int
        (ae_of_all _ fun ω' ↦ show -gB2 ω' ≤ fB ω' by linarith [neg_abs_le (fB ω'), hpt ω']),
      condExp_smul (μ := P) (Real.sqrt (n : ℝ))⁻¹ fB2 (ℱ k.1),
      condExp_neg gB2 (ℱ k.1)] with ω h0 ha h1 h2 hs1 hs2
    rw [hsum_eq] at h0
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      at h0 ha h1 h2 hs1 hs2
    change |P[truncDiff e n k.1 | ℱ k.1] ω| ≤ (Real.sqrt (n : ℝ))⁻¹ * P[fB2 | ℱ k.1] ω
    have h1' : P[fB | ℱ k.1] ω ≤ P[gB2 | ℱ k.1] ω := h1
    have h2' : P[-gB2 | ℱ k.1] ω ≤ P[fB | ℱ k.1] ω := h2
    have hs1' : P[gB2 | ℱ k.1] ω = (Real.sqrt (n : ℝ))⁻¹ * P[fB2 | ℱ k.1] ω := hs1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  filter_upwards [ae_all_iff.mpr hstep] with ω hω htr h hh
  rw [sum_Icc_one_eq_sum_range_succ (fun i ↦ e i ω * g i ω h) n, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun k hk ↦ show e (k + 1) ω * g (k + 1) ω h -
        g (k + 1) ω h * centeredTruncDiff ℱ P e n k ω =
        g (k + 1) ω h * P[truncDiff e n k | ℱ k] ω by
      have hle : |e (k + 1) ω| ≤ Real.sqrt (n : ℝ) :=
        htr (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      dsimp only [centeredTruncDiff, truncDiff]
      rw [Set.indicator_of_mem hle, Pi.one_apply, mul_one]; ring]
  have hg_le : ∀ k : ℕ, |g (k + 1) ω h| ≤ L_lip * R := fun k ↦ by
    have h1 := hg_lip k ω h hh 0 (by simp [Metric.mem_closedBall, hR.le])
    rw [hg0 k ω, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hh) hL_nn)
  calc |∑ k ∈ Finset.range n, g (k + 1) ω h * P[truncDiff e n k | ℱ k] ω|
      ≤ ∑ k ∈ Finset.range n, |g (k + 1) ω h| * |P[truncDiff e n k | ℱ k] ω| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])
    _ ≤ ∑ k ∈ Finset.range n, (L_lip * R) * ((Real.sqrt (n : ℝ))⁻¹ * P[fun ω' ↦ (e (k + 1) ω') ^ 2 *
          Set.indicator {ω'' | Real.sqrt (n : ℝ) < |e (k + 1) ω''|} 1 ω' | ℱ k] ω) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul (hg_le k) (hω ⟨k, Finset.mem_range.mp hk⟩)
          (abs_nonneg _) (mul_nonneg hL_nn hR.le)
    _ = L_lip * R * Real.sqrt (n : ℝ) * lindebergSum ℱ P e n ω := by
        dsimp only [lindebergSum]
        rw [sum_Icc_one_eq_sum_range_succ _ n]; simp only [Nat.add_sub_cancel]
        rw [← Finset.mul_sum, ← Finset.mul_sum,
          show (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ by
            have := Real.mul_self_sqrt (Nat.cast_nonneg n)
            field_simp [hsqrt_pos.ne', hn_pos.ne']; linarith]
        ring

/-- **Local rescaled Freedman chaining bound for Lipschitz martingale empirical processes**:
if `e` is a square-integrable martingale difference sequence satisfying the conditional Lindeberg
condition `hL` and high-probability conditional-variance control `V_n ≤ C_V * n`, and `g` is
predictable with `g i ω 0 = 0` and uniform vanishing Lipschitz modulus `ω_mod r → 0` on
`closedBall 0 ρ₀`, then for every fixed `K > 0` and `ε > 0`,
`P.real {ω | ∃ u ∈ closedBall 0 K, ε ≤ |∑ i ∈ Icc 1 n, e i ω * g i ω ((√n)⁻¹ • u)|} → 0`. -/
theorem tendsto_measureReal_exists_ball_sup_martingale_lipschitz_zero
    {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P) (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0))
    {C_V : ℝ} (hCV : 0 < C_V)
    (hV_bdd : Tendsto (fun n : ℕ ↦ P.real {ω | C_V * (n : ℝ) <
      ∑ k ∈ Finset.range n, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω}) atTop (𝓝 0))
    {g : ℕ → Ω → EuclideanSpace ℝ ι → ℝ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hg0 : ∀ k ω, g (k + 1) ω 0 = 0)
    (hg_meas : ∀ k, ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀,
      StronglyMeasurable[ℱ k] (fun ω ↦ g (k + 1) ω h))
    {ω_mod : ℝ → ℝ} (hω_nn : ∀ r, 0 ≤ ω_mod r) (hω_lim : Tendsto ω_mod (𝓝[>] 0) (𝓝 0))
    (hg_lip : ∀ r ∈ Set.Ioc 0 ρ₀, ∀ k ω,
      ∀ h₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      ∀ h₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      |g (k + 1) ω h₁ - g (k + 1) ω h₂| ≤ ω_mod r * ‖h₁ - h₂‖)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) K,
      ε ≤ |∑ i ∈ Finset.Icc 1 n, e i ω * g i ω ((Real.sqrt (n : ℝ))⁻¹ • u)|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη; have hη4 : 0 < η / 4 := by positivity
  obtain ⟨u_param, hu_nn, hu_exp⟩ := exists_two_mul_exp_neg_lt hη4
  have hCch_pos : 0 < chainConst (Fintype.card ι) C_V := chainConst_pos (Fintype.card ι) hCV
  have hL_prob := tendsto_measureReal_lindebergSum_gt_zero hL zero_lt_one
  have htr_prob := tendsto_measureReal_exists_abs_gt_sqrt_of_condLindeberg he_meas he_L2 hL
  have hKdiv := tendsto_div_sqrt_nhdsGT_zero hK
  let α : ℝ := ε / (2 * K * (chainConst (Fintype.card ι) C_V * (1 + u_param) + 1))
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_nhdsWithin_iff.mp hKdiv).1.eventually (gt_mem_nhds hρ₀),
    (hω_lim.comp hKdiv).eventually (gt_mem_nhds (by dsimp only [α]; positivity : 0 < α)),
    hV_bdd.eventually (gt_mem_nhds hη4), htr_prob.eventually (gt_mem_nhds hη4),
    hL_prob.eventually (gt_mem_nhds hη4)] with n hn hR_lt hω_lt hV_lt htr_lt hLn_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let R_n : ℝ := K / Real.sqrt (n : ℝ)
  have hRn_pos : 0 < R_n := div_pos hK hsqrt_pos
  have hRn_le : R_n ≤ ρ₀ :=
    (by simpa only [R_n, Real.dist_eq, sub_zero, abs_of_pos hRn_pos] using hR_lt : R_n < ρ₀).le
  have hω_lt' : ω_mod R_n < α := by
    simpa only [Function.comp_apply, R_n, Real.dist_eq, sub_zero,
      abs_of_nonneg (hω_nn R_n)] using hω_lt
  let B_chain : Set Ω :=
    {ω | ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R_n,
      ω_mod R_n * R_n * Real.sqrt (n : ℝ) * chainConst (Fintype.card ι) C_V * (1 + u_param) <
        |∑ k ∈ Finset.range n, g (k + 1) ω h * centeredTruncDiff ℱ P e n k ω|} ∩
      {ω | condVarSum ℱ P e n ω ≤ C_V * (n : ℝ)}
  have hchain : P.real B_chain < η / 4 :=
    (freedman_chaining_truncated_ball_sup he_meas he_L2 hn hRn_pos (hω_nn R_n) hCV hu_nn hg0
      (fun k h hh ↦ hg_meas k h (Metric.closedBall_subset_closedBall hRn_le hh))
      (hg_lip R_n ⟨hRn_pos, hRn_le⟩)).trans_lt hu_exp
  have hae_sub : ({ω | ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) K,
      ε ≤ |∑ i ∈ Finset.Icc 1 n, e i ω * g i ω ((Real.sqrt (n : ℝ))⁻¹ • u)|} : Set Ω) ≤ᵐ[P]
      (B_chain ∪ {ω | C_V * (n : ℝ) < condVarSum ℱ P e n ω}) ∪
      ({ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|} ∪
        {ω | 1 ≤ dist (lindebergSum ℱ P e n ω) 0}) := by
    filter_upwards [ae_abs_Z_sub_Z_bar_le he_meas he_L2 he_cond hn hRn_pos (hω_nn R_n) hg0
      (hg_lip R_n ⟨hRn_pos, hRn_le⟩)] with ω hω_bias ⟨u, hu, hε_le⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra! hgood; obtain ⟨⟨hnot_ch, hV_le⟩, ⟨hnot_tr, hL_lt⟩⟩ := hgood
    let h_u : EuclideanSpace ℝ ι := (Real.sqrt (n : ℝ))⁻¹ • u
    have hhu : h_u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R_n := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
        show R_n = (Real.sqrt (n : ℝ))⁻¹ * K by dsimp only [R_n]; rw [div_eq_inv_mul]]
      exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
        (inv_nonneg.mpr hsqrt_pos.le)
    have hch_le : |∑ k ∈ Finset.range n, g (k + 1) ω h_u * centeredTruncDiff ℱ P e n k ω| ≤
        ω_mod R_n * R_n * Real.sqrt (n : ℝ) * chainConst (Fintype.card ι) C_V * (1 + u_param) :=
      not_lt.mp fun hgt ↦ hnot_ch ⟨⟨h_u, hhu, hgt⟩, hV_le⟩
    have hbias_u := hω_bias hnot_tr h_u hhu
    have hLn_le : lindebergSum ℱ P e n ω ≤ 1 := by
      rw [Real.dist_eq, sub_zero] at hL_lt; exact (le_abs_self _).trans hL_lt.le
    have hRsqrt : R_n * Real.sqrt (n : ℝ) = K := by dsimp only [R_n]; field_simp [hsqrt_pos.ne']
    have htri := abs_add_le (∑ k ∈ Finset.range n, g (k + 1) ω h_u * centeredTruncDiff ℱ P e n k ω)
      (∑ i ∈ Finset.Icc 1 n, e i ω * g i ω h_u -
        ∑ k ∈ Finset.range n, g (k + 1) ω h_u * centeredTruncDiff ℱ P e n k ω)
    rw [add_sub_cancel] at htri
    have h1 : ω_mod R_n * R_n * Real.sqrt (n : ℝ) * lindebergSum ℱ P e n ω ≤ ω_mod R_n * K := by
      rw [mul_assoc (ω_mod R_n), hRsqrt]
      exact mul_le_of_le_one_right (mul_nonneg (hω_nn R_n) hK.le) hLn_le
    have h2 : ω_mod R_n * R_n * Real.sqrt (n : ℝ) * chainConst (Fintype.card ι) C_V *
        (1 + u_param) = ω_mod R_n * K * chainConst (Fintype.card ι) C_V * (1 + u_param) := by
      rw [mul_assoc (ω_mod R_n), hRsqrt]
    have hα_mul : α * (K * (chainConst (Fintype.card ι) C_V * (1 + u_param) + 1)) = ε / 2 := by
      dsimp only [α]
      have hden2 : chainConst (Fintype.card ι) C_V * (1 + u_param) + 1 ≠ 0 := by positivity
      field_simp [hK.ne', hden2]
    have hlt2 : ω_mod R_n * (K * (chainConst (Fintype.card ι) C_V * (1 + u_param) + 1)) < ε / 2 :=
      hα_mul ▸ mul_lt_mul_of_pos_right hω_lt' (by positivity)
    linarith
  have h2 : P.real {ω | C_V * (n : ℝ) < condVarSum ℱ P e n ω} < η / 4 := by
    simpa only [condVarSum, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hV_lt
  have h3 : P.real {ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|} < η / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using htr_lt
  have h4 : P.real {ω | 1 ≤ dist (lindebergSum ℱ P e n ω) 0} < η / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hLn_lt
  have hmono := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
  have hunion := (measureReal_union_le (μ := P)
      (B_chain ∪ {ω | C_V * (n : ℝ) < condVarSum ℱ P e n ω})
      ({ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|} ∪
        {ω | 1 ≤ dist (lindebergSum ℱ P e n ω) 0})).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
  have htot : P.real (B_chain ∪ {ω | C_V * (n : ℝ) < condVarSum ℱ P e n ω} ∪
      ({ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|} ∪
        {ω | 1 ≤ dist (lindebergSum ℱ P e n ω) 0})) < η := by linarith
  exact hmono.trans_lt htot

end FreedmanChaining

end ProbabilityTheory
