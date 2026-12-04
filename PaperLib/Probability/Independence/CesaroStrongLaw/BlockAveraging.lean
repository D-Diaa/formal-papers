module

public import PaperLib.Probability.Independence.CesaroStrongLaw.Summation

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Block Averaging and the Davenport–Erdős–LeVeque $L^p$ Strong Law

Block arithmetic means along increasing integer sequences, summability transfer via weighted block
spacing, oscillation bounds between Cesàro averages and their block means, slow-multiplier
constructions for arbitrary convergent nonnegative series, Jensen's inequality for block means,
and the $L^p$ Davenport–Erdős–LeVeque strong law of large numbers ($p \ge 1$) for bounded
random variables in real seminormed spaces.

## Main declarations

* `PaperLib.ProbabilityTheory.blockMean`: arithmetic mean over `[M m, M (m + 1))` in any real
  module `E`, with `blockMean_def`, `blockMean_zero_left`, `blockMean_of_le`, `blockMean_congr`,
  `blockMean_const`, `blockMean_add`, `blockMean_smul`, `blockMean_neg`, `blockMean_sub`,
  `blockMean_real_eq`, `blockMean_nonneg`, `blockMean_mono`, `norm_blockMean_le`,
  `norm_blockMean_le_of_le`, and nontrivial witnesses on `ℝ`.
* `PaperLib.ProbabilityTheory.div_sub_le_iff_le_div_sub_one_mul`,
  `PaperLib.ProbabilityTheory.blockMean_le_div_sub_mul_sum_div`,
  `PaperLib.ProbabilityTheory.blockMean_le_sum_Ico_mul_div`,
  `PaperLib.ProbabilityTheory.summable_blockMean_of_summable_mul_div`: weighted block-mean
  summability.
* `PaperLib.ProbabilityTheory.norm_cesaroMean_sub_cesaroMean_le`,
  `PaperLib.ProbabilityTheory.norm_cesaroMean_sub_blockMean_le`,
  `PaperLib.ProbabilityTheory.abs_norm_cesaroMean_sub_blockMean_norm_le`,
  `PaperLib.ProbabilityTheory.tendsto_blockMean_of_tendsto`,
  `PaperLib.ProbabilityTheory.tendsto_sup_norm_cesaroMean_sub_blockMean_zero`,
  `PaperLib.ProbabilityTheory.tendsto_cesaroMean_iff_tendsto_blockMean`,
  `PaperLib.ProbabilityTheory.tendsto_norm_cesaroMean_iff_tendsto_blockMean_norm`: block
  oscillation bounds and Cesàro-vs-block convergence equivalences.
* `PaperLib.ProbabilityTheory.exists_slow_multiplier_of_summable`,
  `PaperLib.ProbabilityTheory.slowMultiplierBlockSeq`,
  `PaperLib.ProbabilityTheory.rpow_blockMean_le_blockMean_rpow`: slow-multiplier construction,
  ceiling block sequence, and block Jensen inequality.
* `PaperLib.ProbabilityTheory.ae_tendsto_cesaroMean_zero_of_summable_integral_norm_rpow_div`,
  `PaperLib.ProbabilityTheory.ae_tendsto_cesaroMean_zero_of_summable_integral_sq_div`,
  `PaperLib.ProbabilityTheory.exists_del_witness_summable_and_ae_tendsto_zero`,
  `PaperLib.ProbabilityTheory.exists_del_counterexample_const_one`: Davenport–Erdős–LeVeque $L^p$
  strong law ($p \ge 1$), $L^2$ specialization, and positive/negative witnesses on `Bool`.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Block arithmetic means -/

section BlockMeanMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Arithmetic mean of `u : ℕ → E` over the half-open block `[M m, M (m + 1))` using real
subtraction in the denominator (vanishing whenever `M (m + 1) ≤ M m`). -/
@[expose] noncomputable def blockMean (M : ℕ → ℕ) (u : ℕ → E) (m : ℕ) : E :=
  (((M (m + 1) : ℝ) - (M m : ℝ))⁻¹) • ∑ N ∈ Finset.Ico (M m) (M (m + 1)), u N

/-- Explicit formula for `PaperLib.ProbabilityTheory.blockMean`. -/
theorem blockMean_def (M : ℕ → ℕ) (u : ℕ → E) (m : ℕ) :
    blockMean M u m =
      (((M (m + 1) : ℝ) - (M m : ℝ))⁻¹) • ∑ N ∈ Finset.Ico (M m) (M (m + 1)), u N := rfl

/-- The block mean of the zero sequence is `0`. -/
@[simp, grind =] theorem blockMean_zero_left (M : ℕ → ℕ) (m : ℕ) :
    blockMean M (0 : ℕ → E) m = 0 := by simp [blockMean]

/-- A degenerate block `M (m + 1) ≤ M m` has zero block mean. -/
theorem blockMean_of_le {M : ℕ → ℕ} {m : ℕ} (hM : M (m + 1) ≤ M m) (u : ℕ → E) :
    blockMean M u m = 0 := by
  simp [blockMean, Finset.Ico_eq_empty_of_le hM]

/-- Pointwise congruence on `Finset.Ico (M m) (M (m + 1))` for `blockMean`. -/
theorem blockMean_congr {M : ℕ → ℕ} {u v : ℕ → E} {m : ℕ}
    (h : ∀ N ∈ Finset.Ico (M m) (M (m + 1)), u N = v N) :
    blockMean M u m = blockMean M v m := by
  simp only [blockMean]; rw [Finset.sum_congr rfl h]

/-- The block mean of a constant sequence equals that constant on every nonempty block. -/
theorem blockMean_const {M : ℕ → ℕ} {m : ℕ} (hM : M m < M (m + 1)) (c : E) :
    blockMean M (fun _ ↦ c) m = c := by
  have hdiff : (M (m + 1) : ℝ) - (M m : ℝ) ≠ 0 := by
    have : (M m : ℝ) < (M (m + 1) : ℝ) := Nat.cast_lt.mpr hM; linarith
  rw [blockMean_def, Finset.sum_const, Nat.card_Ico, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_sub hM.le, smul_smul, inv_mul_cancel₀ hdiff, one_smul]

/-- Additivity of `blockMean` in the sequence argument. -/
theorem blockMean_add (M : ℕ → ℕ) (u v : ℕ → E) (m : ℕ) :
    blockMean M (u + v) m = blockMean M u m + blockMean M v m := by
  simp only [blockMean, Pi.add_apply, Finset.sum_add_distrib, smul_add]

/-- Real scalar homogeneity of `blockMean` in the sequence argument. -/
theorem blockMean_smul (M : ℕ → ℕ) (r : ℝ) (u : ℕ → E) (m : ℕ) :
    blockMean M (r • u) m = r • blockMean M u m := by
  simp only [blockMean, Pi.smul_apply, ← Finset.smul_sum]; exact smul_comm _ _ _

end BlockMeanMonoid

section BlockMeanGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negation commutes with `blockMean`. -/
theorem blockMean_neg (M : ℕ → ℕ) (u : ℕ → E) (m : ℕ) :
    blockMean M (-u) m = -blockMean M u m := by
  simp only [blockMean, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]

/-- Subtraction commutes with `blockMean`. -/
theorem blockMean_sub (M : ℕ → ℕ) (u v : ℕ → E) (m : ℕ) :
    blockMean M (u - v) m = blockMean M u m - blockMean M v m := by
  rw [sub_eq_add_neg, blockMean_add, blockMean_neg, ← sub_eq_add_neg]

end BlockMeanGroup

section BlockMeanReal

/-- Scalar multiplication formula for `blockMean` on `ℝ`. -/
theorem blockMean_real_eq (M : ℕ → ℕ) (u : ℕ → ℝ) (m : ℕ) :
    blockMean M u m =
      ((M (m + 1) : ℝ) - (M m : ℝ))⁻¹ * ∑ N ∈ Finset.Ico (M m) (M (m + 1)), u N := rfl

/-- Nonnegativity of `blockMean` for nonnegative real sequences (unconditional on `M`). -/
theorem blockMean_nonneg {M : ℕ → ℕ} {u : ℕ → ℝ} {m : ℕ}
    (hu : ∀ N ∈ Finset.Ico (M m) (M (m + 1)), 0 ≤ u N) : 0 ≤ blockMean M u m := by
  rcases le_or_gt (M (m + 1)) (M m) with hle | hlt
  · rw [blockMean_of_le hle]
  · rw [blockMean_real_eq]
    refine mul_nonneg (inv_nonneg.mpr ?_) (Finset.sum_nonneg hu)
    have : (M m : ℝ) ≤ (M (m + 1) : ℝ) := Nat.cast_le.mpr hlt.le; linarith

/-- Monotonicity of `blockMean` on real sequences. -/
theorem blockMean_mono {M : ℕ → ℕ} {u v : ℕ → ℝ} {m : ℕ}
    (huv : ∀ N ∈ Finset.Ico (M m) (M (m + 1)), u N ≤ v N) :
    blockMean M u m ≤ blockMean M v m := by
  rcases le_or_gt (M (m + 1)) (M m) with hle | hlt
  · rw [blockMean_of_le hle, blockMean_of_le hle]
  · rw [blockMean_real_eq, blockMean_real_eq]
    have hpos : (0 : ℝ) ≤ (M (m + 1) : ℝ) - (M m : ℝ) := by
      have : (M m : ℝ) ≤ (M (m + 1) : ℝ) := Nat.cast_le.mpr hlt.le; linarith
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum huv) (inv_nonneg.mpr hpos)

/-- Concrete positive witness on `ℝ`: the block mean of the constant sequence `1` along
`m ↦ 2 * m + 1` equals `1`. -/
theorem blockMean_two_mul_add_one_const_one (m : ℕ) :
    blockMean (fun k ↦ 2 * k + 1) (fun _ ↦ (1 : ℝ)) m = 1 :=
  blockMean_const (by omega : 2 * m + 1 < 2 * (m + 1) + 1) (1 : ℝ)

/-- Non-vacuity witness on `ℝ`: there exist a strictly increasing block sequence `M` and sequence
`u : ℕ → ℝ` with `blockMean M u m ≠ 0`. -/
theorem exists_nontrivial_blockMean_nonzero :
    ∃ (M : ℕ → ℕ) (u : ℕ → ℝ), StrictMono M ∧ ∀ m, blockMean M u m ≠ 0 :=
  ⟨fun k ↦ 2 * k + 1, fun _ ↦ (1 : ℝ), fun _ _ h ↦ by dsimp only; omega,
    fun m ↦ by rw [blockMean_two_mul_add_one_const_one m]; norm_num⟩

end BlockMeanReal

section BlockMeanNorm

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Triangle inequality bound for `blockMean` (valid for all `M`, including degenerate blocks). -/
theorem norm_blockMean_le (M : ℕ → ℕ) (u : ℕ → E) (m : ℕ) :
    ‖blockMean M u m‖ ≤
      ((M (m + 1) : ℝ) - (M m : ℝ))⁻¹ * ∑ N ∈ Finset.Ico (M m) (M (m + 1)), ‖u N‖ := by
  rcases le_or_gt (M (m + 1)) (M m) with hle | hlt
  · simp [blockMean_of_le hle, Finset.Ico_eq_empty_of_le hle]
  · have hnn : (0 : ℝ) ≤ (M (m + 1) : ℝ) - (M m : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr hlt.le)
    rw [blockMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnn)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hnn)

/-- Uniform norm bound for `blockMean` when every entry on `[M m, M (m + 1))` has norm at most
`B` (`0 ≤ B`). -/
theorem norm_blockMean_le_of_le {M : ℕ → ℕ} {u : ℕ → E} {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ N ∈ Finset.Ico (M m) (M (m + 1)), ‖u N‖ ≤ B) : ‖blockMean M u m‖ ≤ B := by
  rcases le_or_gt (M (m + 1)) (M m) with hle | hlt
  · rw [blockMean_of_le hle, norm_zero]; exact hB
  · have hpos : (0 : ℝ) < (M (m + 1) : ℝ) - (M m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    calc ‖blockMean M u m‖
        ≤ ((M (m + 1) : ℝ) - (M m : ℝ))⁻¹ * ∑ N ∈ Finset.Ico (M m) (M (m + 1)), ‖u N‖ :=
          norm_blockMean_le M u m
      _ ≤ ((M (m + 1) : ℝ) - (M m : ℝ))⁻¹ * ∑ _N ∈ Finset.Ico (M m) (M (m + 1)), B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu) (inv_nonneg.mpr hpos.le)
      _ = B := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hlt.le]
          field_simp [hpos.ne']

end BlockMeanNorm

/-! ### 2. Block-mean summability -/

section BlockSummability

/-- Algebraic equivalence behind the block-spacing condition: for `a < b` and `1 < v`,
$b / (b - a) \le v \iff (v / (v - 1)) a \le b$. -/
theorem div_sub_le_iff_le_div_sub_one_mul {a b v : ℝ} (hab : a < b) (hv : 1 < v) :
    b / (b - a) ≤ v ↔ (v / (v - 1)) * a ≤ b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hv1 : 0 < v - 1 := sub_pos.mpr hv
  rw [div_le_iff₀ hba, div_mul_eq_mul_div, div_le_iff₀ hv1]
  constructor <;> intro h <;> linarith

/-- Intermediate comparison between `blockMean M u m` and the weighted harmonic block sum. -/
theorem blockMean_le_div_sub_mul_sum_div {M : ℕ → ℕ} {u : ℕ → ℝ} {m : ℕ}
    (hM0 : 1 ≤ M m) (hM : M m < M (m + 1))
    (hu : ∀ N ∈ Finset.Ico (M m) (M (m + 1)), 0 ≤ u N) :
    blockMean M u m ≤
      ((M (m + 1) : ℝ) / ((M (m + 1) : ℝ) - (M m : ℝ))) *
        ∑ N ∈ Finset.Ico (M m) (M (m + 1)), u N / (N : ℝ) := by
  have hdiff : (0 : ℝ) < (M (m + 1) : ℝ) - (M m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hM)
  rw [blockMean_real_eq,
    show ((M (m + 1) : ℝ) / ((M (m + 1) : ℝ) - (M m : ℝ))) *
        ∑ N ∈ Finset.Ico (M m) (M (m + 1)), u N / (N : ℝ) =
      ((M (m + 1) : ℝ) - (M m : ℝ))⁻¹ *
        ∑ N ∈ Finset.Ico (M m) (M (m + 1)), (M (m + 1) : ℝ) * (u N / (N : ℝ)) by
      rw [div_eq_inv_mul, mul_assoc, Finset.mul_sum]]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun N hN ↦ ?_) (inv_nonneg.mpr hdiff.le)
  have hN_mem := Finset.mem_Ico.mp hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNle : (N : ℝ) ≤ (M (m + 1) : ℝ) := Nat.cast_le.mpr hN_mem.2.le
  calc u N = (N : ℝ) * (u N / (N : ℝ)) := by field_simp [hNpos.ne']
    _ ≤ (M (m + 1) : ℝ) * (u N / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hNle (div_nonneg (hu N hN) hNpos.le)

/-- Single-block comparison under the spacing condition $M_{m+1} \ge \frac{v(M_m)}{v(M_m)-1} M_m$
for a sequence $v$ monotone on $[1, \infty)$ with $v(M_m) > 1$. -/
theorem blockMean_le_sum_Ico_mul_div {M : ℕ → ℕ} {u v : ℕ → ℝ} {m : ℕ}
    (hM0 : 1 ≤ M m) (hM : M m < M (m + 1))
    (hu : ∀ N ∈ Finset.Ico (M m) (M (m + 1)), 0 ≤ u N)
    (hv_mono : MonotoneOn v (Set.Ici 1)) (hv1 : 1 < v (M m))
    (hstep : (v (M m) / (v (M m) - 1)) * (M m : ℝ) ≤ (M (m + 1) : ℝ)) :
    blockMean M u m ≤ ∑ N ∈ Finset.Ico (M m) (M (m + 1)), u N * v N / (N : ℝ) := by
  have hratio : (M (m + 1) : ℝ) / ((M (m + 1) : ℝ) - (M m : ℝ)) ≤ v (M m) :=
    (div_sub_le_iff_le_div_sub_one_mul (Nat.cast_lt.mpr hM) hv1).mpr hstep
  have hsum_nn : 0 ≤ ∑ N ∈ Finset.Ico (M m) (M (m + 1)), u N / (N : ℝ) :=
    Finset.sum_nonneg fun N hN ↦ div_nonneg (hu N hN) (Nat.cast_nonneg N)
  calc blockMean M u m
      ≤ ((M (m + 1) : ℝ) / ((M (m + 1) : ℝ) - (M m : ℝ))) *
          ∑ N ∈ Finset.Ico (M m) (M (m + 1)), u N / (N : ℝ) :=
        blockMean_le_div_sub_mul_sum_div hM0 hM hu
    _ ≤ v (M m) * ∑ N ∈ Finset.Ico (M m) (M (m + 1)), u N / (N : ℝ) :=
        mul_le_mul_of_nonneg_right hratio hsum_nn
    _ = ∑ N ∈ Finset.Ico (M m) (M (m + 1)), v (M m) * (u N / (N : ℝ)) := Finset.mul_sum ..
    _ ≤ ∑ N ∈ Finset.Ico (M m) (M (m + 1)), u N * v N / (N : ℝ) := by
        refine Finset.sum_le_sum fun N hN ↦ ?_
        have hN1 : 1 ≤ N := hM0.trans (Finset.mem_Ico.mp hN).1
        have hvle : v (M m) ≤ v N := hv_mono hM0 hN1 (Finset.mem_Ico.mp hN).1
        rw [show u N * v N / (N : ℝ) = v N * (u N / (N : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hvle (div_nonneg (hu N hN) (Nat.cast_nonneg N))

private lemma sum_range_sum_Ico {α : Type*} [AddCommMonoid α] (M : ℕ → ℕ)
    (hM : Monotone M) (f : ℕ → α) (K : ℕ) :
    ∑ m ∈ Finset.range K, ∑ N ∈ Finset.Ico (M m) (M (m + 1)), f N =
      ∑ N ∈ Finset.Ico (M 0) (M K), f N := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive f (hM (Nat.zero_le K))
      (hM (Nat.le_succ K))]

/-- Summability transfer from weighted harmonic series to block means (relaxed to $u_N \ge 0$). -/
theorem summable_blockMean_of_summable_mul_div {M : ℕ → ℕ} {u v : ℕ → ℝ}
    (hM0 : 1 ≤ M 0) (hM_strict : StrictMono M) (hu : ∀ N, 1 ≤ N → 0 ≤ u N)
    (hv_mono : MonotoneOn v (Set.Ici 1)) (hv1 : ∀ N, 1 ≤ N → 1 < v N)
    (hstep : ∀ m, (v (M m) / (v (M m) - 1)) * (M m : ℝ) ≤ (M (m + 1) : ℝ))
    (hsum : Summable (fun N : ℕ ↦ u N * v N / (N : ℝ))) :
    Summable (blockMean M u) := by
  have hbm_nn : ∀ m, 0 ≤ blockMean M u m := fun m ↦
    blockMean_nonneg fun N hN ↦ hu N (hM0.trans ((hM_strict.monotone (Nat.zero_le m)).trans
      (Finset.mem_Ico.mp hN).1))
  have hterm_nn : ∀ N : ℕ, 0 ≤ u N * v N / (N : ℝ) := fun N ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact div_nonneg (mul_nonneg (hu N hN) (by linarith [hv1 N hN])) (Nat.cast_nonneg N)
  refine summable_of_sum_range_le (c := ∑' N : ℕ, u N * v N / (N : ℝ)) hbm_nn fun K ↦ ?_
  calc ∑ m ∈ Finset.range K, blockMean M u m
      ≤ ∑ m ∈ Finset.range K, ∑ N ∈ Finset.Ico (M m) (M (m + 1)), u N * v N / (N : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hMm : 1 ≤ M m := hM0.trans (hM_strict.monotone (Nat.zero_le m))
        exact blockMean_le_sum_Ico_mul_div hMm (hM_strict (Nat.lt_succ_self m))
          (fun N hN ↦ hu N (hMm.trans (Finset.mem_Ico.mp hN).1)) hv_mono (hv1 (M m) hMm) (hstep m)
    _ = ∑ N ∈ Finset.Ico (M 0) (M K), u N * v N / (N : ℝ) :=
        sum_range_sum_Ico M hM_strict.monotone _ K
    _ ≤ ∑' N : ℕ, u N * v N / (N : ℝ) := hsum.sum_le_tsum _ fun N _ ↦ hterm_nn N

end BlockSummability

/-! ### 3. Block oscillation bounds and convergence equivalences -/

section BlockOscillation

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Oscillation bound between two 1-indexed Cesàro means of a unit-bounded sequence `a : ℕ → E`. -/
theorem norm_cesaroMean_sub_cesaroMean_le {a : ℕ → E} (ha : ∀ n, 1 ≤ n → ‖a n‖ ≤ 1)
    {N₀ N : ℕ} (hN₀ : 1 ≤ N₀) (hN : 1 ≤ N) :
    ‖cesaroMean a N₀ - cesaroMean a N‖ ≤ 2 * |(N₀ : ℝ) - (N : ℝ)| / (N₀ : ℝ) := by
  have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let S : ℕ → E := fun k ↦ ∑ n ∈ Finset.Icc 1 k, a n
  have hS_norm : ‖S N‖ ≤ (N : ℝ) := by
    calc ‖S N‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
          Finset.sum_le_sum fun n hn ↦ ha n (Finset.mem_Icc.mp hn).1
      _ = (N : ℝ) := by simp [Nat.card_Icc]
  have hdiff_norm : ‖S N₀ - S N‖ ≤ |(N₀ : ℝ) - (N : ℝ)| := by
    have hblock : ∀ {j k : ℕ}, j ≤ k → ‖S k - S j‖ ≤ (k : ℝ) - (j : ℝ) := fun {j k} hjk ↦ by
      have hs : Finset.Icc 1 k = Finset.Icc 1 j ∪ Finset.Icc (j + 1) k := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) k) :=
        Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
      have hsub : S k - S j = ∑ n ∈ Finset.Icc (j + 1) k, a n := by
        dsimp only [S]; rw [hs, Finset.sum_union hd, add_sub_cancel_left]
      rw [hsub]
      calc ‖∑ n ∈ Finset.Icc (j + 1) k, a n‖
          ≤ ∑ n ∈ Finset.Icc (j + 1) k, ‖a n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc (j + 1) k, (1 : ℝ) :=
            Finset.sum_le_sum fun n hn ↦ ha n (by have := (Finset.mem_Icc.mp hn).1; omega)
        _ = (k : ℝ) - (j : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
              show k + 1 - (j + 1) = k - j by omega, Nat.cast_sub hjk]
    rcases le_total N N₀ with h | h
    · exact (hblock h).trans (le_abs_self _)
    · rw [← norm_neg, neg_sub]
      exact (hblock h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have hid : cesaroMean a N₀ - cesaroMean a N =
      (N₀ : ℝ)⁻¹ • ((S N₀ - S N) + (1 - (N₀ : ℝ) / (N : ℝ)) • S N) := by
    rw [cesaroMean_def, cesaroMean_def]
    change (N₀ : ℝ)⁻¹ • S N₀ - (N : ℝ)⁻¹ • S N = _
    rw [smul_add, smul_sub, sub_smul, one_smul, smul_sub, smul_smul]
    have hc : (N₀ : ℝ)⁻¹ * ((N₀ : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := by
      field_simp [hN₀pos.ne', hNpos.ne']
    rw [hc]; abel
  have hterm2 : ‖(1 - (N₀ : ℝ) / (N : ℝ)) • S N‖ ≤ |(N₀ : ℝ) - (N : ℝ)| := by
    rw [norm_smul, Real.norm_eq_abs,
      show 1 - (N₀ : ℝ) / (N : ℝ) = ((N : ℝ) - (N₀ : ℝ)) / (N : ℝ) by field_simp [hNpos.ne'],
      abs_div, abs_of_pos hNpos, abs_sub_comm]
    calc |(N₀ : ℝ) - (N : ℝ)| / (N : ℝ) * ‖S N‖
        ≤ |(N₀ : ℝ) - (N : ℝ)| / (N : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hS_norm (by positivity)
      _ = |(N₀ : ℝ) - (N : ℝ)| := div_mul_cancel₀ _ hNpos.ne'
  rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN₀pos.le), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hN₀pos.le
  calc ‖(S N₀ - S N) + (1 - (N₀ : ℝ) / (N : ℝ)) • S N‖
      ≤ ‖S N₀ - S N‖ + ‖(1 - (N₀ : ℝ) / (N : ℝ)) • S N‖ := norm_add_le _ _
    _ ≤ 2 * |(N₀ : ℝ) - (N : ℝ)| := by linarith

/-- Distance between a Cesàro mean `cesaroMean a N₀` and its enclosing block mean. -/
theorem norm_cesaroMean_sub_blockMean_le {a : ℕ → E} (ha : ∀ n, 1 ≤ n → ‖a n‖ ≤ 1)
    {M : ℕ → ℕ} {m N₀ : ℕ} (hM0 : 1 ≤ M m) (hN₀ : N₀ ∈ Finset.Ico (M m) (M (m + 1))) :
    ‖cesaroMean a N₀ - blockMean M (cesaroMean a) m‖ ≤
      2 * ((M (m + 1) : ℝ) - (M m : ℝ)) / (N₀ : ℝ) := by
  have hN₀m := Finset.mem_Ico.mp hN₀
  have hMlt : M m < M (m + 1) := hN₀m.1.trans_lt hN₀m.2
  have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_nn : (0 : ℝ) ≤ (M (m + 1) : ℝ) - (M m : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hMlt.le)
  have hrew : cesaroMean a N₀ - blockMean M (cesaroMean a) m =
      blockMean M (fun N ↦ cesaroMean a N₀ - cesaroMean a N) m := by
    change _ = blockMean M ((fun _ ↦ cesaroMean a N₀) - cesaroMean a) m
    rw [blockMean_sub, blockMean_const hMlt]
  rw [hrew]
  refine norm_blockMean_le_of_le (by positivity) fun N hN ↦ ?_
  have hNm := Finset.mem_Ico.mp hN
  refine (norm_cesaroMean_sub_cesaroMean_le ha (by omega) (by omega)).trans ?_
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) hN₀pos.le
  have h1 : (M m : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hN₀m.1
  have h2 : (N₀ : ℝ) ≤ (M (m + 1) : ℝ) := Nat.cast_le.mpr hN₀m.2.le
  have h3 : (M m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNm.1
  have h4 : (N : ℝ) ≤ (M (m + 1) : ℝ) := Nat.cast_le.mpr hNm.2.le
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Distance between the norm `‖cesaroMean a N₀‖` and the enclosing block mean of norms. -/
theorem abs_norm_cesaroMean_sub_blockMean_norm_le {a : ℕ → E} (ha : ∀ n, 1 ≤ n → ‖a n‖ ≤ 1)
    {M : ℕ → ℕ} {m N₀ : ℕ} (hM0 : 1 ≤ M m) (hN₀ : N₀ ∈ Finset.Ico (M m) (M (m + 1))) :
    |‖cesaroMean a N₀‖ - blockMean M (fun N ↦ ‖cesaroMean a N‖) m| ≤
      2 * ((M (m + 1) : ℝ) - (M m : ℝ)) / (N₀ : ℝ) := by
  have hN₀m := Finset.mem_Ico.mp hN₀
  have hMlt : M m < M (m + 1) := hN₀m.1.trans_lt hN₀m.2
  have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_nn : (0 : ℝ) ≤ (M (m + 1) : ℝ) - (M m : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hMlt.le)
  have hrew : ‖cesaroMean a N₀‖ - blockMean M (fun N ↦ ‖cesaroMean a N‖) m =
      blockMean M (fun N ↦ ‖cesaroMean a N₀‖ - ‖cesaroMean a N‖) m := by
    change _ = blockMean M ((fun _ ↦ ‖cesaroMean a N₀‖) - fun N ↦ ‖cesaroMean a N‖) m
    rw [blockMean_sub, blockMean_const hMlt]
  rw [← Real.norm_eq_abs, hrew]
  refine norm_blockMean_le_of_le (by positivity) fun N hN ↦ ?_
  have hNm := Finset.mem_Ico.mp hN
  rw [Real.norm_eq_abs]
  refine (abs_norm_sub_norm_le _ _).trans
    ((norm_cesaroMean_sub_cesaroMean_le ha (by omega) (by omega)).trans ?_)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) hN₀pos.le
  have h1 : (M m : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hN₀m.1
  have h2 : (N₀ : ℝ) ≤ (M (m + 1) : ℝ) := Nat.cast_le.mpr hN₀m.2.le
  have h3 : (M m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNm.1
  have h4 : (N : ℝ) ≤ (M (m + 1) : ℝ) := Nat.cast_le.mpr hNm.2.le
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- If `u → L`, then `blockMean M u → L` along any strictly increasing block sequence `M`. -/
theorem tendsto_blockMean_of_tendsto {u : ℕ → E} {M : ℕ → ℕ} {L : E}
    (hM_strict : StrictMono M) (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (blockMean M u) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N₀, fun m hm ↦ ?_⟩
  have hlt : M m < M (m + 1) := hM_strict (Nat.lt_succ_self m)
  rw [dist_eq_norm, show blockMean M u m - L = blockMean M (fun N ↦ u N - L) m by
    change blockMean M u m - L = blockMean M (u - fun _ ↦ L) m
    rw [blockMean_sub, blockMean_const hlt]]
  refine (norm_blockMean_le_of_le (half_pos hε).le fun N hN ↦ ?_).trans_lt (half_lt_self hε)
  have hNm : N₀ ≤ N := hm.trans ((hM_strict.id_le m).trans (Finset.mem_Ico.mp hN).1)
  exact (by simpa [dist_eq_norm] using hN₀ N hNm : ‖u N - L‖ < ε / 2).le

private lemma exists_mem_Ico_of_strictMono {M : ℕ → ℕ} (hM : StrictMono M) {m₀ N : ℕ}
    (hN : M m₀ ≤ N) : ∃ m, m₀ ≤ m ∧ N ∈ Finset.Ico (M m) (M (m + 1)) := by
  classical
  have hex : ∃ k : ℕ, N < M k := ⟨N + 1, lt_of_lt_of_le (Nat.lt_succ_self N) (hM.id_le (N + 1))⟩
  let k := Nat.find hex
  have hk_gt : N < M k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this] at hk_gt
    exact absurd (hM.monotone (Nat.zero_le m₀) |>.trans hN) (not_le.mpr hk_gt)
  have hk_pred : M (k - 1) ≤ N := not_lt.mp (Nat.find_min hex (by omega : k - 1 < k))
  have hm₀ : m₀ ≤ k - 1 := by
    by_contra hlt
    have hk_le : k ≤ m₀ := by omega
    exact absurd (hM.monotone hk_le |>.trans hN) (not_le.mpr hk_gt)
  refine ⟨k - 1, hm₀, Finset.mem_Ico.mpr ⟨hk_pred, by rwa [Nat.sub_add_cancel hk_pos]⟩⟩

private lemma tendsto_of_tendsto_blockMean_of_osc {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {u : ℕ → F} {M : ℕ → ℕ} {δ : ℕ → ℝ} {L : F}
    (hM_strict : StrictMono M) (hδ : Tendsto δ atTop (𝓝 0))
    (hosc : ∀ m, ∀ N ∈ Finset.Ico (M m) (M (m + 1)), ‖u N - blockMean M u m‖ ≤ δ m)
    (hbm : Tendsto (blockMean M u) atTop (𝓝 L)) : Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hbm hδ ⊢
  intro ε hε
  obtain ⟨m₁, hm₁⟩ := hbm (ε / 2) (half_pos hε)
  obtain ⟨m₂, hm₂⟩ := hδ (ε / 2) (half_pos hε)
  refine ⟨M (max m₁ m₂), fun N hN ↦ ?_⟩
  obtain ⟨m, hm, hmem⟩ := exists_mem_Ico_of_strictMono hM_strict hN
  have h1 : ‖blockMean M u m - L‖ < ε / 2 := by
    simpa [dist_eq_norm] using hm₁ m ((le_max_left _ _).trans hm)
  have h2 : |δ m| < ε / 2 := by
    simpa [dist_zero_right, Real.norm_eq_abs] using hm₂ m ((le_max_right _ _).trans hm)
  rw [dist_eq_norm]
  calc ‖u N - L‖
      = ‖(u N - blockMean M u m) + (blockMean M u m - L)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖u N - blockMean M u m‖ + ‖blockMean M u m - L‖ := norm_add_le _ _
    _ ≤ δ m + ‖blockMean M u m - L‖ := add_le_add (hosc m N hmem) le_rfl
    _ ≤ |δ m| + ‖blockMean M u m - L‖ := add_le_add (le_abs_self _) le_rfl
    _ < ε := by linarith

/-- The block-maximum oscillation between `cesaroMean a` and its block mean tends to `0` when
$M_{m+1} / M_m \to 1$. -/
theorem tendsto_sup_norm_cesaroMean_sub_blockMean_zero {a : ℕ → E} {M : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → ‖a n‖ ≤ 1) (hM0 : 1 ≤ M 0) (hM_strict : StrictMono M)
    (hratio : Tendsto (fun m ↦ (M (m + 1) : ℝ) / (M m : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun m ↦ (Finset.Ico (M m) (M (m + 1))).sup'
      (Finset.nonempty_Ico.mpr (hM_strict (Nat.lt_succ_self m)))
      (fun N ↦ ‖cesaroMean a N - blockMean M (cesaroMean a) m‖)) atTop (𝓝 0) := by
  have hub : Tendsto (fun m ↦ 2 * ((M (m + 1) : ℝ) / (M m : ℝ) - 1)) atTop (𝓝 0) := by
    simpa [sub_self, mul_zero] using (hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 2
  refine squeeze_zero (fun m ↦ ?_) (fun m ↦ ?_) hub
  · exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun N ↦ ‖cesaroMean a N - blockMean M (cesaroMean a) m‖)
        (Finset.left_mem_Ico.mpr (hM_strict (Nat.lt_succ_self m))))
  · refine Finset.sup'_le _ _ fun N hN ↦ ?_
    have hMm : 1 ≤ M m := hM0.trans (hM_strict.monotone (Nat.zero_le m))
    have hMmpos : (0 : ℝ) < (M m : ℝ) := Nat.cast_pos.mpr hMm
    have hdiff_nn : (0 : ℝ) ≤ (M (m + 1) : ℝ) - (M m : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (hM_strict (Nat.lt_succ_self m)).le)
    refine (norm_cesaroMean_sub_blockMean_le ha hMm hN).trans ?_
    calc 2 * ((M (m + 1) : ℝ) - (M m : ℝ)) / (N : ℝ)
        ≤ 2 * ((M (m + 1) : ℝ) - (M m : ℝ)) / (M m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hMmpos
            (Nat.cast_le.mpr (Finset.mem_Ico.mp hN).1)
      _ = 2 * ((M (m + 1) : ℝ) / (M m : ℝ) - 1) := by field_simp [hMmpos.ne']

/-- When `‖a n‖ ≤ 1` (`n ≥ 1`) and $M_{m+1} / M_m \to 1$, `cesaroMean a` converges to `L` if and
only if its block means converge to `L`. -/
theorem tendsto_cesaroMean_iff_tendsto_blockMean {a : ℕ → E} {M : ℕ → ℕ} {L : E}
    (ha : ∀ n, 1 ≤ n → ‖a n‖ ≤ 1) (hM0 : 1 ≤ M 0) (hM_strict : StrictMono M)
    (hratio : Tendsto (fun m ↦ (M (m + 1) : ℝ) / (M m : ℝ)) atTop (𝓝 1)) :
    Tendsto (cesaroMean a) atTop (𝓝 L) ↔ Tendsto (blockMean M (cesaroMean a)) atTop (𝓝 L) := by
  refine ⟨tendsto_blockMean_of_tendsto hM_strict, fun hbm ↦ ?_⟩
  have hδ : Tendsto (fun m ↦ 2 * ((M (m + 1) : ℝ) / (M m : ℝ) - 1)) atTop (𝓝 0) := by
    simpa [sub_self, mul_zero] using (hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 2
  refine tendsto_of_tendsto_blockMean_of_osc hM_strict hδ (fun m N hN ↦ ?_) hbm
  have hMm : 1 ≤ M m := hM0.trans (hM_strict.monotone (Nat.zero_le m))
  have hMmpos : (0 : ℝ) < (M m : ℝ) := Nat.cast_pos.mpr hMm
  have hdiff_nn : (0 : ℝ) ≤ (M (m + 1) : ℝ) - (M m : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (hM_strict (Nat.lt_succ_self m)).le)
  calc ‖cesaroMean a N - blockMean M (cesaroMean a) m‖
      ≤ 2 * ((M (m + 1) : ℝ) - (M m : ℝ)) / (N : ℝ) :=
        norm_cesaroMean_sub_blockMean_le ha hMm hN
    _ ≤ 2 * ((M (m + 1) : ℝ) - (M m : ℝ)) / (M m : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hMmpos
          (Nat.cast_le.mpr (Finset.mem_Ico.mp hN).1)
    _ = 2 * ((M (m + 1) : ℝ) / (M m : ℝ) - 1) := by field_simp [hMmpos.ne']

/-- Norm counterpart of `tendsto_cesaroMean_iff_tendsto_blockMean`: `‖cesaroMean a N‖ → L` if and
only if its block means converge to `L`. -/
theorem tendsto_norm_cesaroMean_iff_tendsto_blockMean_norm {a : ℕ → E} {M : ℕ → ℕ} {L : ℝ}
    (ha : ∀ n, 1 ≤ n → ‖a n‖ ≤ 1) (hM0 : 1 ≤ M 0) (hM_strict : StrictMono M)
    (hratio : Tendsto (fun m ↦ (M (m + 1) : ℝ) / (M m : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun N ↦ ‖cesaroMean a N‖) atTop (𝓝 L) ↔
      Tendsto (blockMean M (fun N ↦ ‖cesaroMean a N‖)) atTop (𝓝 L) := by
  refine ⟨tendsto_blockMean_of_tendsto hM_strict, fun hbm ↦ ?_⟩
  have hδ : Tendsto (fun m ↦ 2 * ((M (m + 1) : ℝ) / (M m : ℝ) - 1)) atTop (𝓝 0) := by
    simpa [sub_self, mul_zero] using (hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 2
  refine tendsto_of_tendsto_blockMean_of_osc hM_strict hδ (fun m N hN ↦ ?_) hbm
  have hMm : 1 ≤ M m := hM0.trans (hM_strict.monotone (Nat.zero_le m))
  have hMmpos : (0 : ℝ) < (M m : ℝ) := Nat.cast_pos.mpr hMm
  have hdiff_nn : (0 : ℝ) ≤ (M (m + 1) : ℝ) - (M m : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (hM_strict (Nat.lt_succ_self m)).le)
  rw [Real.norm_eq_abs]
  calc |‖cesaroMean a N‖ - blockMean M (fun N ↦ ‖cesaroMean a N‖) m|
      ≤ 2 * ((M (m + 1) : ℝ) - (M m : ℝ)) / (N : ℝ) :=
        abs_norm_cesaroMean_sub_blockMean_norm_le ha hMm hN
    _ ≤ 2 * ((M (m + 1) : ℝ) - (M m : ℝ)) / (M m : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hMmpos
          (Nat.cast_le.mpr (Finset.mem_Ico.mp hN).1)
    _ = 2 * ((M (m + 1) : ℝ) / (M m : ℝ) - 1) := by field_simp [hMmpos.ne']

end BlockOscillation

/-! ### 4. Slow-multiplier construction and block Jensen inequality -/

section SlowMultiplier

/-- For any summable nonnegative series `w : ℕ → ℝ`, there exists a monotone diverging multiplier
`v : ℕ → ℝ` with `1 < v n` everywhere such that `n ↦ w n * v n` remains summable. -/
theorem exists_slow_multiplier_of_summable {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hsum : Summable w) :
    ∃ v : ℕ → ℝ, Monotone v ∧ (∀ n, 1 < v n) ∧ Tendsto v atTop atTop ∧
      Summable (fun n ↦ w n * v n) := by
  set S : ℝ := ∑' n, w n
  have htend : Tendsto (fun R ↦ ∑ n ∈ Finset.range R, w n) atTop (𝓝 S) :=
    hsum.hasSum.tendsto_sum_nat
  have htail : ∀ k : ℕ, ∃ R : ℕ, S - ∑ n ∈ Finset.range R, w n ≤ (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    have hdiff : Tendsto (fun R ↦ S - ∑ n ∈ Finset.range R, w n) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := S)).sub htend
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hdiff) ((2 : ℝ)⁻¹ ^ k) hpos
    refine ⟨R, ?_⟩
    have := hR R le_rfl
    rw [dist_zero_right, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this.le
  obtain ⟨N, hN_strict, hN_tail⟩ :
      ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ k : ℕ, S - ∑ n ∈ Finset.range (N k), w n ≤ (2 : ℝ)⁻¹ ^ k := by
    let N₀ : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (Classical.choose (htail 0))
      fun k prev ↦ max (prev + 1) (Classical.choose (htail (k + 1)))
    refine ⟨N₀, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · have hmono_sum : ∀ {a b : ℕ}, a ≤ b →
          ∑ n ∈ Finset.range a, w n ≤ ∑ n ∈ Finset.range b, w n :=
        fun hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ hw _
      cases k with
      | zero => exact Classical.choose_spec (htail 0)
      | succ k =>
        have hspec := Classical.choose_spec (htail (k + 1))
        have hle : Classical.choose (htail (k + 1)) ≤ N₀ (k + 1) := le_max_right _ _
        linarith [hmono_sum hle]
  let v : ℕ → ℝ := fun n : ℕ ↦
    2 + (((Finset.range (n + 1)).filter (fun k : ℕ ↦ N k ≤ n)).card : ℝ)
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro n₁ n₂ hle
    refine add_le_add le_rfl (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2.trans hle⟩
  · intro n
    have : (0 : ℝ) ≤ (((Finset.range (n + 1)).filter (fun k ↦ N k ≤ n)).card : ℝ) :=
      Nat.cast_nonneg _
    dsimp only [v]; linarith
  · rw [tendsto_atTop_atTop]
    intro C
    obtain ⟨K, hK⟩ := exists_nat_gt C
    refine ⟨N K, fun n hn ↦ ?_⟩
    have hsub : Finset.range K ⊆ (Finset.range (n + 1)).filter (fun k ↦ N k ≤ n) := fun k hk ↦ by
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hk_le : N k ≤ N K := hN_strict.monotone hk_lt.le
      have : k ≤ N k := hN_strict.id_le k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hk_le.trans hn⟩
    have hcard : (K : ℝ) ≤ (((Finset.range (n + 1)).filter (fun k ↦ N k ≤ n)).card : ℝ) := by
      exact_mod_cast (Finset.card_range K ▸ Finset.card_le_card hsub)
    dsimp only [v]; linarith
  · refine summable_of_sum_range_le (c := 2 * S + 2)
      (fun n ↦ mul_nonneg (hw n) (by linarith [show (0 : ℝ) ≤
        (((Finset.range (n + 1)).filter (fun k ↦ N k ≤ n)).card : ℝ) from Nat.cast_nonneg _]))
      fun R ↦ ?_
    have hdecomp : ∑ n ∈ Finset.range R, w n * v n =
        2 * ∑ n ∈ Finset.range R, w n +
          ∑ k ∈ Finset.range R, ∑ n ∈ (Finset.range R).filter (fun n ↦ N k ≤ n), w n := by
      have hterm : ∀ n ∈ Finset.range R, w n * v n =
          2 * w n + ∑ k ∈ Finset.range R, if N k ≤ n then w n else 0 := fun n hn ↦ by
        have hnR : n < R := Finset.mem_range.mp hn
        have hfeq : (Finset.range (n + 1)).filter (fun k ↦ N k ≤ n) =
            (Finset.range R).filter (fun k ↦ N k ≤ n) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]
          have : k ≤ N k := hN_strict.id_le k
          constructor <;> intro h <;> omega
        dsimp only [v]
        rw [hfeq, mul_add, mul_comm (w n) 2, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, mul_comm (w n)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_filter _ _).symm
    have h1 : ∑ n ∈ Finset.range R, w n ≤ S := hsum.sum_le_tsum _ fun _ _ ↦ hw _
    have h2 : ∑ k ∈ Finset.range R, ∑ n ∈ (Finset.range R).filter (fun n ↦ N k ≤ n), w n ≤
        ∑ k ∈ Finset.range R, (2 : ℝ)⁻¹ ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rcases le_or_gt R (N k) with hRN | hNR
      · have hempty : (Finset.range R).filter (fun n ↦ N k ≤ n) = ∅ := by
          ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          omega
        rw [hempty, Finset.sum_empty]; positivity
      · have heq : (Finset.range R).filter (fun n ↦ N k ≤ n) = Finset.Ico (N k) R := by
          ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        have hs : Finset.range R = Finset.range (N k) ∪ Finset.Ico (N k) R := by
          ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hd : Disjoint (Finset.range (N k)) (Finset.Ico (N k) R) :=
          Finset.disjoint_left.mpr fun n h1 h2 ↦ by
            simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
        have hadd : ∑ n ∈ Finset.range R, w n =
            ∑ n ∈ Finset.range (N k), w n + ∑ n ∈ Finset.Ico (N k) R, w n := by
          rw [hs, Finset.sum_union hd]
        rw [heq]; linarith [hN_tail k]
    have hgeom : ∑ k ∈ Finset.range R, (2 : ℝ)⁻¹ ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
      have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ R := by positivity
      have hdiv : ((2 : ℝ)⁻¹ ^ R - 1) / ((2 : ℝ)⁻¹ - 1) = 2 - 2 * (2 : ℝ)⁻¹ ^ R := by ring
      linarith
    rw [hdecomp]; linarith

/-- Ceiling block sequence associated to a multiplier `v : ℕ → ℝ`:
$M_0 = 1$ and $M_{m+1} = \lceil \frac{v(M_m)}{v(M_m) - 1} M_m \rceil$. -/
@[expose] noncomputable def slowMultiplierBlockSeq (v : ℕ → ℝ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => Nat.ceil ((v (slowMultiplierBlockSeq v m) /
      (v (slowMultiplierBlockSeq v m) - 1)) * (slowMultiplierBlockSeq v m : ℝ))

/-- Base term of `slowMultiplierBlockSeq`: `M 0 = 1`. -/
@[simp, grind =] theorem slowMultiplierBlockSeq_zero (v : ℕ → ℝ) :
    slowMultiplierBlockSeq v 0 = 1 := rfl

/-- Explicit recurrence formula for `slowMultiplierBlockSeq`. -/
theorem slowMultiplierBlockSeq_succ (v : ℕ → ℝ) (m : ℕ) :
    slowMultiplierBlockSeq v (m + 1) = Nat.ceil ((v (slowMultiplierBlockSeq v m) /
      (v (slowMultiplierBlockSeq v m) - 1)) * (slowMultiplierBlockSeq v m : ℝ)) := rfl

/-- The ceiling block sequence satisfies the required block-spacing inequality for every `m`. -/
theorem le_slowMultiplierBlockSeq_succ (v : ℕ → ℝ) (m : ℕ) :
    (v (slowMultiplierBlockSeq v m) / (v (slowMultiplierBlockSeq v m) - 1)) *
        (slowMultiplierBlockSeq v m : ℝ) ≤
      (slowMultiplierBlockSeq v (m + 1) : ℝ) :=
  Nat.le_ceil _

private lemma slowMultiplierBlockSeq_lt_succ {v : ℕ → ℝ} (hv1 : ∀ n, 1 ≤ n → 1 < v n) (m : ℕ)
    (hm : 1 ≤ slowMultiplierBlockSeq v m) :
    slowMultiplierBlockSeq v m < slowMultiplierBlockSeq v (m + 1) := by
  have hv := hv1 _ hm
  have hv_sub : 0 < v (slowMultiplierBlockSeq v m) - 1 := sub_pos.mpr hv
  have hgt : (slowMultiplierBlockSeq v m : ℝ) <
      (v (slowMultiplierBlockSeq v m) / (v (slowMultiplierBlockSeq v m) - 1)) *
        (slowMultiplierBlockSeq v m : ℝ) := by
    have hMpos : (0 : ℝ) < (slowMultiplierBlockSeq v m : ℝ) := Nat.cast_pos.mpr hm
    have hfrac : 1 < v (slowMultiplierBlockSeq v m) / (v (slowMultiplierBlockSeq v m) - 1) :=
      (one_lt_div hv_sub).mpr (by linarith)
    nlinarith
  exact Nat.cast_lt (α := ℝ).mp (hgt.trans_le (le_slowMultiplierBlockSeq_succ v m))

/-- Every entry of `slowMultiplierBlockSeq v` is at least `1` when `v n > 1` for `n ≥ 1`. -/
theorem one_le_slowMultiplierBlockSeq {v : ℕ → ℝ} (hv1 : ∀ n, 1 ≤ n → 1 < v n) (m : ℕ) :
    1 ≤ slowMultiplierBlockSeq v m := by
  induction m with
  | zero => simp
  | succ m ih => exact ih.trans (slowMultiplierBlockSeq_lt_succ hv1 m ih).le

/-- `slowMultiplierBlockSeq v` is strictly increasing whenever `v n > 1` for `n ≥ 1`. -/
theorem strictMono_slowMultiplierBlockSeq {v : ℕ → ℝ} (hv1 : ∀ n, 1 ≤ n → 1 < v n) :
    StrictMono (slowMultiplierBlockSeq v) :=
  strictMono_nat_of_lt_succ fun m ↦
    slowMultiplierBlockSeq_lt_succ hv1 m (one_le_slowMultiplierBlockSeq hv1 m)

/-- Upper ratio bound for consecutive entries of `slowMultiplierBlockSeq v`. -/
theorem slowMultiplierBlockSeq_succ_div_le {v : ℕ → ℝ} (hv1 : ∀ n, 1 ≤ n → 1 < v n) (m : ℕ) :
    (slowMultiplierBlockSeq v (m + 1) : ℝ) / (slowMultiplierBlockSeq v m : ℝ) ≤
      v (slowMultiplierBlockSeq v m) / (v (slowMultiplierBlockSeq v m) - 1) +
        (slowMultiplierBlockSeq v m : ℝ)⁻¹ := by
  set M := slowMultiplierBlockSeq v
  have hm : 1 ≤ M m := one_le_slowMultiplierBlockSeq hv1 m
  have hMpos : (0 : ℝ) < (M m : ℝ) := Nat.cast_pos.mpr hm
  have hv := hv1 (M m) hm
  have hxnn : 0 ≤ (v (M m) / (v (M m) - 1)) * (M m : ℝ) :=
    mul_nonneg (div_nonneg (by linarith) (sub_pos.mpr hv).le) hMpos.le
  have hceil : (M (m + 1) : ℝ) < (v (M m) / (v (M m) - 1)) * (M m : ℝ) + 1 :=
    Nat.ceil_lt_add_one hxnn
  rw [div_le_iff₀ hMpos]
  calc (M (m + 1) : ℝ)
      ≤ (v (M m) / (v (M m) - 1)) * (M m : ℝ) + 1 := hceil.le
    _ = (v (M m) / (v (M m) - 1) + (M m : ℝ)⁻¹) * (M m : ℝ) := by
        field_simp [hMpos.ne']

/-- When `v → +∞` with `v n > 1` (`n ≥ 1`), consecutive ratios of `slowMultiplierBlockSeq v`
converge to `1`. -/
theorem tendsto_slowMultiplierBlockSeq_ratio_one {v : ℕ → ℝ} (hv1 : ∀ n, 1 ≤ n → 1 < v n)
    (hv_top : Tendsto v atTop atTop) :
    Tendsto (fun m ↦ (slowMultiplierBlockSeq v (m + 1) : ℝ) /
      (slowMultiplierBlockSeq v m : ℝ)) atTop (𝓝 1) := by
  set M := slowMultiplierBlockSeq v
  have hM_strict : StrictMono M := strictMono_slowMultiplierBlockSeq hv1
  have hM_top : Tendsto M atTop atTop := hM_strict.tendsto_atTop
  have hvM_top : Tendsto (fun m ↦ v (M m)) atTop atTop := hv_top.comp hM_top
  have hfrac : Tendsto (fun m ↦ v (M m) / (v (M m) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m ↦ (1 - (v (M m))⁻¹)⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m ↦ 1 - (v (M m))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hvM_top)
      simpa using h0.inv₀ one_ne_zero
    refine hinv.congr fun m ↦ ?_
    have hv := hv1 (M m) (one_le_slowMultiplierBlockSeq hv1 m)
    have hv0 : v (M m) ≠ 0 := by linarith
    have hvsub : v (M m) - 1 ≠ 0 := by linarith
    field_simp [hv0, hvsub]
  have hMinv : Tendsto (fun m ↦ (M m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hM_top)
  have hub : Tendsto (fun m ↦ v (M m) / (v (M m) - 1) + (M m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using hfrac.add hMinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub (fun m ↦ ?_)
    (slowMultiplierBlockSeq_succ_div_le hv1)
  have hMpos : (0 : ℝ) < (M m : ℝ) := Nat.cast_pos.mpr (one_le_slowMultiplierBlockSeq hv1 m)
  exact (one_le_div hMpos).mpr (Nat.cast_le.mpr (hM_strict (Nat.lt_succ_self m)).le)

/-- Jensen's inequality for block means: for $p \ge 1$ and nonnegative `f` on `[M m, M (m + 1))`,
`(blockMean M f m) ^ p ≤ blockMean M (fun N ↦ (f N) ^ p) m`. -/
theorem rpow_blockMean_le_blockMean_rpow {M : ℕ → ℕ} {f : ℕ → ℝ} {m : ℕ} {p : ℝ}
    (hM : M m < M (m + 1)) (hp : 1 ≤ p)
    (hf : ∀ N ∈ Finset.Ico (M m) (M (m + 1)), 0 ≤ f N) :
    (blockMean M f m) ^ p ≤ blockMean M (fun N ↦ (f N) ^ p) m := by
  set s := Finset.Ico (M m) (M (m + 1))
  set w : ℝ := ((M (m + 1) : ℝ) - (M m : ℝ))⁻¹
  have hdiff : (0 : ℝ) < (M (m + 1) : ℝ) - (M m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hM)
  have hsum_w : ∑ _N ∈ s, w = 1 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hM.le]
    dsimp only [w]; field_simp [hdiff.ne']
  have hj := (convexOn_rpow hp).map_sum_le (t := s) (w := fun _ ↦ w) (p := f)
    (fun _ _ ↦ inv_nonneg.mpr hdiff.le) hsum_w fun N hN ↦ hf N hN
  simpa only [blockMean_real_eq, smul_eq_mul, Finset.mul_sum] using hj

end SlowMultiplier

/-! ### 5. Davenport–Erdős–LeVeque $L^p$ strong law -/

section DavenportErdosLeVeque

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Davenport–Erdős–LeVeque $L^p$ strong law** ($p \ge 1$): on any finite measure space, if
$(X_n)_{n \ge 1}$ are `AEStronglyMeasurable` with `‖X n ω‖ ≤ 1` a.e. and
$\sum_{N=1}^\infty \frac{1}{N} \int \| \mathrm{cesaroMean}(X(\omega), N) \|^p \, d\mu < \infty$,
then $\mathrm{cesaroMean}(X(\omega), N) \to 0$ as $N \to \infty$ for $\mu$-almost every $\omega$. -/
theorem ae_tendsto_cesaroMean_zero_of_summable_integral_norm_rpow_div [IsFiniteMeasure μ]
    {p : ℝ} (hp : 1 ≤ p) {X : ℕ → Ω → E}
    (hX_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (X n) μ)
    (hX_bound : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, ‖X n ω‖ ≤ 1)
    (hsum : Summable (fun N : ℕ ↦
      (∫ ω, ‖cesaroMean (fun n ↦ X n ω) N‖ ^ p ∂μ) / (N : ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun N ↦ cesaroMean (fun n ↦ X n ω) N) atTop (𝓝 0) := by
  let T : ℕ → Ω → E := fun N ω ↦ cesaroMean (fun n ↦ X n ω) N
  let u : ℕ → ℝ := fun N ↦ ∫ ω, ‖T N ω‖ ^ p ∂μ
  have hX_ae : ∀ᵐ ω ∂μ, ∀ n, 1 ≤ n → ‖X n ω‖ ≤ 1 := by
    rw [ae_all_iff]; intro n
    by_cases hn : 1 ≤ n
    · filter_upwards [hX_bound n hn] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hn
  have hT_meas : ∀ N, AEStronglyMeasurable (T N) μ := fun N ↦ by
    have hsum_m : AEStronglyMeasurable (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, X n ω) μ :=
      Finset.aestronglyMeasurable_fun_sum _ fun n hn ↦ hX_meas n (Finset.mem_Icc.mp hn).1
    have hfun : T N = fun ω ↦ ((N : ℝ)⁻¹) • ∑ n ∈ Finset.Icc 1 N, X n ω :=
      funext fun ω ↦ cesaroMean_def (fun n ↦ X n ω) N
    rw [hfun]; exact hsum_m.const_smul _
  have hT_int : ∀ N, Integrable (fun ω ↦ ‖T N ω‖ ^ p) μ := fun N ↦ by
    have hm : AEStronglyMeasurable (fun ω ↦ ‖T N ω‖ ^ p) μ :=
      ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ p)).comp_aestronglyMeasurable
        (hT_meas N).norm)
    refine Integrable.of_bound hm 1 ?_
    filter_upwards [hX_ae] with ω hω
    have hle1 : ‖T N ω‖ ≤ 1 := norm_cesaroMean_le_of_le zero_le_one
      fun n hn ↦ hω n (Finset.mem_Icc.mp hn).1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖T N ω‖ ^ p ≤ (1 : ℝ) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hle1 (by linarith)
      _ = 1 := Real.one_rpow p
  have hu_nn : ∀ N, 0 ≤ u N := fun N ↦
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨v, hv_mono, hv1, hv_top, hsum_wv⟩ := exists_slow_multiplier_of_summable
    (w := fun N ↦ u N / (N : ℝ)) (fun N ↦ div_nonneg (hu_nn N) (Nat.cast_nonneg N)) hsum
  have hsum_mul : Summable (fun N : ℕ ↦ u N * v N / (N : ℝ)) :=
    hsum_wv.congr fun N ↦ by ring
  set M := slowMultiplierBlockSeq v
  have hM_strict : StrictMono M := strictMono_slowMultiplierBlockSeq fun n _ ↦ hv1 n
  have hM_ratio : Tendsto (fun m ↦ (M (m + 1) : ℝ) / (M m : ℝ)) atTop (𝓝 1) :=
    tendsto_slowMultiplierBlockSeq_ratio_one (fun n _ ↦ hv1 n) hv_top
  have hbm_sum : Summable (blockMean M u) :=
    summable_blockMean_of_summable_mul_div (by simp [M]) hM_strict
      (fun N _ ↦ hu_nn N) (hv_mono.monotoneOn _) (fun N _ ↦ hv1 N)
      (le_slowMultiplierBlockSeq_succ v) hsum_mul
  let V : ℕ → Ω → ℝ := fun m ω ↦ blockMean M (fun N ↦ ‖T N ω‖ ^ p) m
  have hV_nn : ∀ m ω, 0 ≤ V m ω := fun m ω ↦
    blockMean_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hV_int : ∀ m, Integrable (V m) μ := fun m ↦ by
    have hfun : V m = fun ω ↦ ((M (m + 1) : ℝ) - (M m : ℝ))⁻¹ *
        ∑ N ∈ Finset.Ico (M m) (M (m + 1)), ‖T N ω‖ ^ p :=
      funext fun ω ↦ blockMean_real_eq M _ m
    rw [hfun]
    exact (integrable_finsetSum _ fun N _ ↦ hT_int N).const_mul _
  have hV_eq : ∀ m, ∫ ω, V m ω ∂μ = blockMean M u m := fun m ↦ by
    simp only [V, blockMean_real_eq, u]
    rw [integral_const_mul, integral_finsetSum _ fun N _ ↦ hT_int N]
  have hV_aem : ∀ m, AEMeasurable (fun ω ↦ ENNReal.ofReal (V m ω)) μ := fun m ↦
    (hV_int m).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlint_lt : ∫⁻ ω, ∑' m, ENNReal.ofReal (V m ω) ∂μ ≠ ∞ := by
    rw [lintegral_tsum hV_aem]
    have hstep : ∀ m, ∫⁻ ω, ENNReal.ofReal (V m ω) ∂μ = ENNReal.ofReal (blockMean M u m) :=
      fun m ↦ by
        rw [← hV_eq m, ofReal_integral_eq_lintegral_ofReal (hV_int m)
          (Filter.Eventually.of_forall fun ω ↦ hV_nn m ω)]
    simp_rw [hstep]
    exact hbm_sum.tsum_ofReal_lt_top.ne
  have hV_ae_finite : ∀ᵐ ω ∂μ, ∑' m, ENNReal.ofReal (V m ω) ≠ ∞ :=
    ae_lt_top' (AEMeasurable.tsum hV_aem) hlint_lt |>.mono fun _ h ↦ h.ne
  filter_upwards [hX_ae, hV_ae_finite] with ω hω hfin
  have hV_sum : Summable (fun m ↦ V m ω) := by
    have hcoe : (∑' m, ((Real.toNNReal (V m ω) : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := by
      simpa only [ENNReal.ofReal] using hfin
    have hnn := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hcoe
    exact hnn.congr fun m ↦ Real.coe_toNNReal (V m ω) (hV_nn m ω)
  have hV_zero : Tendsto (fun m ↦ V m ω) atTop (𝓝 0) := hV_sum.tendsto_atTop_zero
  let W : ℕ → ℝ := blockMean M (fun N ↦ ‖T N ω‖)
  have hW_nn : ∀ m, 0 ≤ W m := fun m ↦ blockMean_nonneg fun _ _ ↦ norm_nonneg _
  have hWp_zero : Tendsto (fun m ↦ (W m) ^ p) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ Real.rpow_nonneg (hW_nn m) p)
      (fun m ↦ rpow_blockMean_le_blockMean_rpow (hM_strict (Nat.lt_succ_self m)) hp
        fun _ _ ↦ norm_nonneg _) hV_zero
  have hp_pos : (0 : ℝ) < p := by linarith
  have hW_zero : Tendsto W atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ p⁻¹) 0 :=
      (Real.continuous_rpow_const (inv_nonneg.mpr hp_pos.le)).continuousAt
    have h0 : Tendsto (fun m ↦ ((W m) ^ p) ^ p⁻¹) atTop (𝓝 ((0 : ℝ) ^ p⁻¹)) :=
      hcont.tendsto.comp hWp_zero
    rw [Real.zero_rpow (inv_ne_zero hp_pos.ne')] at h0
    exact h0.congr fun m ↦ Real.rpow_rpow_inv (hW_nn m) hp_pos.ne'
  have hnorm_zero : Tendsto (fun N ↦ ‖T N ω‖) atTop (𝓝 0) :=
    (tendsto_norm_cesaroMean_iff_tendsto_blockMean_norm hω (by simp [M]) hM_strict hM_ratio).mpr
      hW_zero
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

/-- $L^2$ specialization of the Davenport–Erdős–LeVeque strong law. -/
theorem ae_tendsto_cesaroMean_zero_of_summable_integral_sq_div [IsFiniteMeasure μ]
    {X : ℕ → Ω → E}
    (hX_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (X n) μ)
    (hX_bound : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, ‖X n ω‖ ≤ 1)
    (hsum : Summable (fun N : ℕ ↦
      (∫ ω, ‖cesaroMean (fun n ↦ X n ω) N‖ ^ 2 ∂μ) / (N : ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun N ↦ cesaroMean (fun n ↦ X n ω) N) atTop (𝓝 0) := by
  have hsum' : Summable (fun N : ℕ ↦
      (∫ ω, ‖cesaroMean (fun n ↦ X n ω) N‖ ^ (2 : ℝ) ∂μ) / (N : ℝ)) := by
    simpa only [Real.rpow_two] using hsum
  exact ae_tendsto_cesaroMean_zero_of_summable_integral_norm_rpow_div
    (by norm_num : (1 : ℝ) ≤ 2) hX_meas hX_bound hsum'

end DavenportErdosLeVeque

section Witnesses

private noncomputable def uniformBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Positive non-vacuity witness on the nontrivial probability space `Bool` with uniform measure:
the alternating sequence `X n _ = (-1 : ℝ) ^ n` satisfies the $L^2$ Davenport–Erdős–LeVeque
summability condition and has `cesaroMean → 0` almost everywhere. -/
theorem exists_del_witness_summable_and_ae_tendsto_zero :
    ∃ (μ : Measure Bool) (X : ℕ → Bool → ℝ), IsProbabilityMeasure μ ∧
      (∀ n, 1 ≤ n → AEStronglyMeasurable (X n) μ) ∧
      (∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, ‖X n ω‖ ≤ 1) ∧
      Summable (fun N : ℕ ↦ (∫ ω, ‖cesaroMean (fun n ↦ X n ω) N‖ ^ 2 ∂μ) / (N : ℝ)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun N ↦ cesaroMean (fun n ↦ X n ω) N) atTop (𝓝 0)) := by
  have hprob : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let X : ℕ → Bool → ℝ := fun n _ ↦ (-1 : ℝ) ^ n
  have hmeas : ∀ n, 1 ≤ n → AEStronglyMeasurable (X n) uniformBoolMeasure :=
    fun _ _ ↦ aestronglyMeasurable_const
  have hbnd : ∀ n, 1 ≤ n → ∀ᵐ ω ∂uniformBoolMeasure, ‖X n ω‖ ≤ 1 := fun n _ ↦
    Filter.Eventually.of_forall fun _ ↦ by simp [X]
  have hces_le : ∀ N : ℕ, |cesaroMean (fun n ↦ (-1 : ℝ) ^ n) N| ≤ (N : ℝ)⁻¹ := fun N ↦ by
    have heval : ∑ l ∈ Finset.Icc 1 N, (-1 : ℝ) ^ l = if Even N then 0 else -1 := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih]
        by_cases hE : Even N
        · have hO : ¬ Even (N + 1) := by rwa [Nat.even_add_one, not_not]
          simp [hE, hO, pow_succ, hE.neg_one_pow]
        · have hE' : Even (N + 1) := by rwa [Nat.even_add_one]
          simp [hE, hE', hE'.neg_one_pow]
    have hsum1 : |∑ l ∈ Finset.Icc 1 N, (-1 : ℝ) ^ l| ≤ 1 := by
      rw [heval]; split_ifs <;> norm_num
    rw [cesaroMean_real_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    simpa using mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hsum : Summable (fun N : ℕ ↦
      (∫ ω, ‖cesaroMean (fun n ↦ X n ω) N‖ ^ 2 ∂uniformBoolMeasure) / (N : ℝ)) := by
    have hdom : Summable (fun N : ℕ ↦ ((N : ℝ) ^ (3 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    refine Summable.of_nonneg_of_le (fun N ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (Nat.cast_nonneg N)) (fun N ↦ ?_) hdom
    have hconst : ∫ ω, ‖cesaroMean (fun n ↦ X n ω) N‖ ^ 2 ∂uniformBoolMeasure =
        |cesaroMean (fun n ↦ (-1 : ℝ) ^ n) N| ^ 2 := by
      simp only [X, Real.norm_eq_abs, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_smul]
    rw [hconst]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hsq : |cesaroMean (fun n ↦ (-1 : ℝ) ^ n) N| ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hces_le N) 2
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      calc |cesaroMean (fun n ↦ (-1 : ℝ) ^ n) N| ^ 2 / (N : ℝ)
          ≤ ((N : ℝ)⁻¹) ^ 2 / (N : ℝ) := div_le_div_of_nonneg_right hsq hNpos.le
        _ = ((N : ℝ) ^ (3 : ℕ))⁻¹ := by field_simp [hNpos.ne']
  exact ⟨uniformBoolMeasure, X, hprob, hmeas, hbnd, hsum,
    ae_tendsto_cesaroMean_zero_of_summable_integral_sq_div hmeas hbnd hsum⟩

/-- Negative sharpness witness on `Bool` with uniform measure: the constant sequence `X n _ = 1`
satisfies `‖X n ω‖ ≤ 1`, fails the weighted harmonic summability hypothesis (the harmonic series
diverges), and fails `cesaroMean → 0` everywhere. -/
theorem exists_del_counterexample_const_one :
    ∃ (μ : Measure Bool) (X : ℕ → Bool → ℝ), IsProbabilityMeasure μ ∧
      (∀ n, 1 ≤ n → ∀ ω, ‖X n ω‖ ≤ 1) ∧
      ¬ Summable (fun N : ℕ ↦ (∫ ω, ‖cesaroMean (fun n ↦ X n ω) N‖ ^ 2 ∂μ) / (N : ℝ)) ∧
      ∀ ω, ¬ Tendsto (fun N ↦ cesaroMean (fun n ↦ X n ω) N) atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let X : ℕ → Bool → ℝ := fun _ _ ↦ (1 : ℝ)
  refine ⟨uniformBoolMeasure, X, hprob, fun _ _ _ ↦ by simp [X], ?_, ?_⟩
  · intro hs
    have heq : (fun N : ℕ ↦
          (∫ ω, ‖cesaroMean (fun n ↦ X n ω) N‖ ^ 2 ∂uniformBoolMeasure) / (N : ℝ)) =
        fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) := by
      ext N
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [X]
      · simp only [X, cesaroMean_const_one_eq_one hN, norm_one, one_pow, integral_const,
          Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    rw [heq] at hs
    exact Real.not_summable_one_div_natCast hs
  · intro ω hlim
    have h1 : Tendsto (fun N ↦ cesaroMean (fun _ ↦ (1 : ℝ)) N) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        exact (cesaroMean_const_one_eq_one hN).symm)
    have : (1 : ℝ) = 0 := tendsto_nhds_unique h1 hlim
    norm_num at this

end Witnesses

end PaperLib.ProbabilityTheory
