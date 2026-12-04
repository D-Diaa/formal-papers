module

public import PaperLib.Optimization.Conic.ConvexEnvelope
public import PaperLib.Statistics.HighDimensional.PhaseSyncMinimax

import PaperLib.Optimization.Conic.MatrixCompletionCertificate
import PaperLib.Statistics.HighDimensional.BernoulliMatrixConcentration
import PaperLib.Statistics.HighDimensional.BernoulliMaskLayering
import PaperLib.Statistics.HighDimensional.MatrixCompletionGolfing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Incoherence-Optimal Bernoulli Nuclear-Norm Matrix Completion

Unconditional proof under standard Lean axioms of Chen's (2015) incoherence-optimal exact
recovery theorem for nuclear-norm matrix completion under independent Bernoulli entry sampling,
together with its strict-minimality and positive-probability corollaries and base-case and
hypothesis-sharpness results.

## Main results

- `PaperLib.Optimization.unique_nuclearNorm_completion_iff_strict_min`: deterministic equivalence
  between unique nuclear-norm recovery and strict nuclear-norm minimality among feasible
  completions.
- `PaperLib.Optimization.chen_incoherent_matrix_completion`: unconditional theorem proving Chen
  (2015), Theorem 2 (`IEEE Trans. Inform. Theory` 61(5):2909–2923) via the golfing
  dual-certificate construction (`C = 18000`, `c = 1`).
- `PaperLib.Optimization.chen_incoherent_matrix_completion_unique_min`,
  `PaperLib.Optimization.chen_incoherent_matrix_completion_pos_prob`,
  `PaperLib.Optimization.chen_incoherent_matrix_completion_exists_mask`: corollaries giving strict
  nuclear-norm minimality, recovery probability `> 1 / 2` for large dimensions, and existence of
  exact-recovery masks.
- `PaperLib.Optimization.bernoulli_completion_rank_zero_prob_one`: unconditional base case
  (`X_s = 0`).
- `PaperLib.Optimization.bernoulli_completion_zero_prob_failure`: sharpness counterexample at
  `p = 0` showing exact recovery probability drops to `0` for every nonzero `X_s`.
- `PaperLib.Optimization.bernoulli_completion_upper_bound_of_coherent`,
  `PaperLib.Optimization.bernoulli_completion_exact_prob_of_coherent`: sharpness counterexamples
  on maximally coherent rank-one coordinate matrices `Matrix.single i₀ j₀ 1` showing exact
  recovery probability equals `p` (and hence is `≤ p < 1`).

## References

* Yudong Chen, *Incoherence-optimal matrix completion*, IEEE Trans. Inform. Theory 61 (2015),
  no. 5, 2909–2923, doi:10.1109/TIT.2015.2415195.
* Emmanuel J. Candès and Benjamin Recht, *Exact matrix completion via convex optimization*,
  Found. Comput. Math. 9 (2009), no. 6, 717–772, doi:10.1007/s10208-009-9045-5.
* David Gross, *Recovering low-rank matrices from few coefficients in any basis*,
  IEEE Trans. Inform. Theory 57 (2011), no. 3, 1548–1566, doi:10.1109/TIT.2011.2104999.
* Benjamin Recht, *A simpler approach to matrix completion*, J. Mach. Learn. Res. 12 (2011),
  3413–3430.
-/

public section

noncomputable section

open MeasureTheory Optimization ProbabilityTheory Set
open scoped ENNReal Matrix

namespace PaperLib.Optimization

/-! ### 1. Deterministic Equivalences and Marginal Probabilities -/

section DeterministicAndMarginals

/-- Exact recovery of `X_s` by nuclear-norm minimization is equivalent to `X_s` being a solution
and strictly beating every other feasible completion in nuclear norm. -/
theorem unique_nuclearNorm_completion_iff_strict_min {n₁ n₂ : ℕ}
    (mask : Fin n₁ × Fin n₂ → Bool) (X_s : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
      IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s) ↔
      IsNuclearNormCompletionSolution mask X_s X_s ∧
        ∀ Y : Matrix (Fin n₁) (Fin n₂) ℝ,
          (∀ i j, mask (i, j) = true → Y i j = X_s i j) →
            Y ≠ X_s → Matrix.matrixNuclearNorm X_s < Matrix.matrixNuclearNorm Y := by
  constructor
  · intro huniq
    have hsol : IsNuclearNormCompletionSolution mask X_s X_s := (huniq X_s).mpr rfl
    refine ⟨hsol, fun Y hY_feas hY_ne ↦ lt_of_le_of_ne (hsol.2 Y hY_feas) fun heq ↦ hY_ne ?_⟩
    exact (huniq Y).mp ⟨hY_feas, fun Z hZ ↦ heq ▸ hsol.2 Z hZ⟩
  · rintro ⟨hsol, hstrict⟩ X
    refine ⟨fun hX ↦ by_contra fun hne ↦ ?_, fun hX ↦ hX ▸ hsol⟩
    have hlt := hstrict X hX.1 hne
    have hle := hX.2 X_s hsol.1
    linarith

private lemma bernoulliMaskMeasure_real_eval_eq (n₁ n₂ : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (i₀ : Fin n₁) (j₀ : Fin n₂) (b : Bool) :
    (bernoulliMaskMeasure n₁ n₂ p hp₀ hp₁).real {mask | mask (i₀, j₀) = b} =
      (ProbabilityTheory.bernoulliMeasure true false ⟨p, ⟨hp₀, hp₁⟩⟩).real {b} := by
  let pI : unitInterval := ⟨p, ⟨hp₀, hp₁⟩⟩
  have mp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin n₁ × Fin n₂ ↦ ProbabilityTheory.bernoulliMeasure true false pI) (i₀, j₀)
  simp only [bernoulliMaskMeasure_def, measureReal_def,
    show ({mask : Fin n₁ × Fin n₂ → Bool | mask (i₀, j₀) = b} : Set _) =
      Function.eval (i₀, j₀) ⁻¹' ({b} : Set Bool) from rfl]
  exact congrArg ENNReal.toReal (mp.measure_preimage (MeasurableSet.singleton b).nullMeasurableSet)

/-- Marginal probability that entry `(i₀, j₀)` is observed under `bernoulliMaskMeasure`. -/
theorem bernoulliMaskMeasure_real_eval_true (n₁ n₂ : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (i₀ : Fin n₁) (j₀ : Fin n₂) :
    (bernoulliMaskMeasure n₁ n₂ p hp₀ hp₁).real {mask | mask (i₀, j₀) = true} = p := by
  rw [bernoulliMaskMeasure_real_eval_eq n₁ n₂ hp₀ hp₁ i₀ j₀ true]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem ⟨p, ⟨hp₀, hp₁⟩⟩
    (MeasurableSet.singleton true) (by simp) (by simp)

/-- Marginal probability that entry `(i₀, j₀)` is unobserved under `bernoulliMaskMeasure`. -/
theorem bernoulliMaskMeasure_real_eval_false (n₁ n₂ : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (i₀ : Fin n₁) (j₀ : Fin n₂) :
    (bernoulliMaskMeasure n₁ n₂ p hp₀ hp₁).real {mask | mask (i₀, j₀) = false} = 1 - p := by
  rw [bernoulliMaskMeasure_real_eval_eq n₁ n₂ hp₀ hp₁ i₀ j₀ false]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem ⟨p, ⟨hp₀, hp₁⟩⟩
    (MeasurableSet.singleton false) (by simp) (by simp)

end DeterministicAndMarginals

/-! ### 2. Chen (2015) Incoherence-Optimal Matrix Completion -/

section ChenMatrixCompletion

private lemma isNuclearNormCompletionSolution_iff_minimizer {n₁ n₂ : ℕ}
    (mask : Fin n₁ × Fin n₂ → Bool) (X_s X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsNuclearNormCompletionSolution mask X_s X ↔
      Matrix.IsNuclearCompletionMinimizer {ij | mask ij = true} X_s X := by
  simp only [isNuclearNormCompletionSolution_iff, Matrix.isNuclearCompletionMinimizer_iff,
    Matrix.agreesOnMask_iff, matrixNuclearNorm_eq_nuclearNorm, Set.mem_ofPred_eq]

private theorem chen_regime_bounds {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hmax : 2 ≤ max n₁ n₂)
    (hreg : 18000 * ((n₁ + n₂ : ℕ) : ℝ) * (Real.log ((max n₁ n₂ : ℕ) : ℝ)) ^ 2 ≤
      ((n₁ * n₂ : ℕ) : ℝ)) :
    4800 ≤ n₁ ∧ 4800 ≤ n₂ ∧ 8 < Real.log ((max n₁ n₂ : ℕ) : ℝ) ∧
      (Nat.ceil (8 * Real.log ((max n₁ n₂ : ℕ) : ℝ)) : ℝ) ≤
        9 * Real.log ((max n₁ n₂ : ℕ) : ℝ) ∧
      64 ≤ Nat.ceil (8 * Real.log ((max n₁ n₂ : ℕ) : ℝ)) := by
  let M : ℕ := max n₁ n₂
  let m : ℕ := min n₁ n₂
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmax
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogM_ge : (0.69 : ℝ) < Real.log (M : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hM_ge2)
  have hlogM_sq : (0.4761 : ℝ) < (Real.log (M : ℝ)) ^ 2 := by nlinarith
  have hm_ge1 : 1 ≤ m := le_min hn₁ hn₂
  have hsum_ge : (M : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by
    exact_mod_cast (by have := min_add_max n₁ n₂; omega : M ≤ n₁ + n₂)
  have hprod_eq : ((n₁ * n₂ : ℕ) : ℝ) = (m : ℝ) * (M : ℝ) := by
    exact_mod_cast (min_mul_max n₁ n₂).symm
  have hreg' : 18000 * (M : ℝ) * (Real.log (M : ℝ)) ^ 2 ≤ (m : ℝ) * (M : ℝ) := by
    have hmul : 18000 * (M : ℝ) * (Real.log (M : ℝ)) ^ 2 ≤
        18000 * ((n₁ + n₂ : ℕ) : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
      gcongr
    exact (hmul.trans hreg).trans_eq hprod_eq
  have hm_ge_real : 18000 * (Real.log (M : ℝ)) ^ 2 ≤ (m : ℝ) := by
    have hmul : 18000 * (Real.log (M : ℝ)) ^ 2 * (M : ℝ) ≤ (m : ℝ) * (M : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hM_pos
  have hm_gt : (8569 : ℝ) < (m : ℝ) := by nlinarith
  have hm_ge_4800 : 4800 ≤ m := by
    have : (4800 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this.le
  have hn₁_ge : 4800 ≤ n₁ := hm_ge_4800.trans (min_le_left n₁ n₂)
  have hn₂_ge : 4800 ≤ n₂ := hm_ge_4800.trans (min_le_right n₁ n₂)
  have hm_le_M : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (min_le_max : m ≤ M)
  have hexp8 : Real.exp 8 < (M : ℝ) := by
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt3 : (Real.exp 1) ^ 8 < (3 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
    have h38 : (3 : ℝ) ^ 8 = 6561 := by norm_num
    linarith
  have hlog_gt_8 : 8 < Real.log (M : ℝ) := by
    rw [← Real.log_exp 8]
    exact Real.log_lt_log (Real.exp_pos 8) hexp8
  have hceil_le : (Nat.ceil (8 * Real.log (M : ℝ)) : ℝ) ≤ 9 * Real.log (M : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (a := 8 * Real.log (M : ℝ)) (by linarith)
    linarith
  have hceil_ge : 64 ≤ Nat.ceil (8 * Real.log (M : ℝ)) := by
    have h64 : (64 : ℝ) < (Nat.ceil (8 * Real.log (M : ℝ)) : ℝ) :=
      (by linarith : (64 : ℝ) < 8 * Real.log (M : ℝ)).trans_le (Nat.le_ceil _)
    exact_mod_cast h64.le
  exact ⟨hn₁_ge, hn₂_ge, hlog_gt_8, hceil_le, hceil_ge⟩

private theorem chen_rpow_sqrt_bound {n₁ n₂ r : ℕ} {p : ℝ}
    (hn₁ : 4800 ≤ n₁) (hn₂ : 4800 ≤ n₂) (hr₁ : 1 ≤ r) (hr₂ : r ≤ min n₁ n₂)
    (hp : 0 < p) (hpn : 1 / p ≤ (n₁ * n₂ : ℝ)) :
    let L : ℕ := Nat.ceil (8 * Real.log ((max n₁ n₂ : ℕ) : ℝ))
    (1 / 2 : ℝ) ^ L * Real.sqrt (r : ℝ) ≤ 1 / (4 * Real.sqrt (2 / p)) := by
  intro L
  let M : ℕ := max n₁ n₂
  have hM_ge : 4800 ≤ M := hn₁.trans (le_max_left n₁ n₂)
  have hM_real : (4800 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hn₁_le : (n₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left n₁ n₂
  have hn₂_le : (n₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right n₁ n₂
  have hr_le : (r : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hr₂.trans ((min_le_left n₁ n₂).trans (le_max_left n₁ n₂))
  have hsq_lhs : (4 * Real.sqrt (2 / p) * Real.sqrt (r : ℝ)) ^ 2 ≤ ((M : ℝ) ^ 2) ^ 2 := by
    have h2p_nonneg : 0 ≤ 2 / p := by positivity
    have hr_nonneg : 0 ≤ (r : ℝ) := zero_le_one.trans (by exact_mod_cast hr₁)
    calc
      (4 * Real.sqrt (2 / p) * Real.sqrt (r : ℝ)) ^ 2
        = 32 * (1 / p) * (r : ℝ) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt h2p_nonneg, Real.sq_sqrt hr_nonneg]
          ring
      _ ≤ 32 * ((n₁ : ℝ) * (n₂ : ℝ)) * (r : ℝ) := by gcongr
      _ ≤ (M : ℝ) * ((M : ℝ) * (M : ℝ)) * (M : ℝ) := by
          have h32 : (32 : ℝ) ≤ (M : ℝ) := by linarith
          gcongr
      _ = ((M : ℝ) ^ 2) ^ 2 := by ring
  have hlhs_le_M2 : 4 * Real.sqrt (2 / p) * Real.sqrt (r : ℝ) ≤ (M : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((M : ℝ) ^ 2 - 4 * Real.sqrt (2 / p) * Real.sqrt (r : ℝ)),
      Real.sqrt_nonneg (2 / p), Real.sqrt_nonneg (r : ℝ), sq_nonneg (M : ℝ)]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h2_pow_L : (M : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := by
    have hceil : 8 * Real.log (M : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
    have hexp_eq : (2 : ℝ) ^ (8 * Real.log (M : ℝ)) = (M : ℝ) ^ (8 * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hM_pos]
      ring_nf
    have hM2_le : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ (8 * Real.log 2) := by
      rw [← Real.rpow_natCast (M : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num; linarith)
    have h2_mono : (2 : ℝ) ^ (8 * Real.log (M : ℝ)) ≤ (2 : ℝ) ^ L := by
      rw [← Real.rpow_natCast (2 : ℝ) L]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    exact hM2_le.trans (hexp_eq.symm.trans_le h2_mono)
  have hprod_le : 4 * Real.sqrt (2 / p) * Real.sqrt (r : ℝ) ≤ (2 : ℝ) ^ L :=
    hlhs_le_M2.trans h2_pow_L
  have h4sqrt_pos : 0 < 4 * Real.sqrt (2 / p) := by positivity
  have h2L_pos : 0 < (2 : ℝ) ^ L := by positivity
  rw [one_div_pow, one_div, inv_mul_eq_div, div_le_div_iff₀ h2L_pos h4sqrt_pos]
  linarith

private theorem chen_failure_prob_le {n : ℕ} (hn : 4800 ≤ n) :
    let L : ℕ := Nat.ceil (8 * Real.log (n : ℝ))
    ((L : ℝ) * (2 * (n : ℝ) ^ (-198 : ℤ) + 2 * (n : ℝ) ^ (-13 : ℤ) +
      4 * (n : ℝ) ^ (-12 : ℤ) + 6 * (n : ℝ) ^ (-25 : ℤ)) +
      2 * (n : ℝ) ^ (-198 : ℤ)) ≤ 1 / (n : ℝ) := by
  intro L
  have hn_real : (4800 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hexp1 : Real.exp 1 < (n : ℝ) := Real.exp_one_lt_three.trans (by linarith)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hL_le : (L : ℝ) ≤ 9 * (n : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (a := 8 * Real.log (n : ℝ)) (by linarith)
    linarith
  have h198 : (n : ℝ) ^ (-198 : ℤ) ≤ (n : ℝ) ^ (-12 : ℤ) :=
    zpow_le_zpow_right₀ hn_ge1 (by norm_num)
  have h13 : (n : ℝ) ^ (-13 : ℤ) ≤ (n : ℝ) ^ (-12 : ℤ) :=
    zpow_le_zpow_right₀ hn_ge1 (by norm_num)
  have h25 : (n : ℝ) ^ (-25 : ℤ) ≤ (n : ℝ) ^ (-12 : ℤ) :=
    zpow_le_zpow_right₀ hn_ge1 (by norm_num)
  have hsum_le : 2 * (n : ℝ) ^ (-198 : ℤ) + 2 * (n : ℝ) ^ (-13 : ℤ) +
      4 * (n : ℝ) ^ (-12 : ℤ) + 6 * (n : ℝ) ^ (-25 : ℤ) ≤ 14 * (n : ℝ) ^ (-12 : ℤ) := by
    linarith
  have hsum_nonneg : 0 ≤ 2 * (n : ℝ) ^ (-198 : ℤ) + 2 * (n : ℝ) ^ (-13 : ℤ) +
      4 * (n : ℝ) ^ (-12 : ℤ) + 6 * (n : ℝ) ^ (-25 : ℤ) := by positivity
  have hterm1 : (L : ℝ) * (2 * (n : ℝ) ^ (-198 : ℤ) + 2 * (n : ℝ) ^ (-13 : ℤ) +
      4 * (n : ℝ) ^ (-12 : ℤ) + 6 * (n : ℝ) ^ (-25 : ℤ)) ≤
      9 * (n : ℝ) * (14 * (n : ℝ) ^ (-12 : ℤ)) :=
    mul_le_mul hL_le hsum_le hsum_nonneg (by linarith)
  have hn12_eq : (n : ℝ) * (n : ℝ) ^ (-12 : ℤ) = (n : ℝ) ^ (-11 : ℤ) := by
    calc
      (n : ℝ) * (n : ℝ) ^ (-12 : ℤ) = (n : ℝ) ^ (1 : ℤ) * (n : ℝ) ^ (-12 : ℤ) := by
        rw [zpow_one]
      _ = (n : ℝ) ^ ((1 : ℤ) + (-12 : ℤ)) := (zpow_add₀ hn_ne 1 (-12)).symm
      _ = (n : ℝ) ^ (-11 : ℤ) := by norm_num
  have h11_le : (n : ℝ) ^ (-11 : ℤ) ≤ (n : ℝ) ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ hn_ge1 (by norm_num)
  have h12_le : (n : ℝ) ^ (-12 : ℤ) ≤ (n : ℝ) ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ hn_ge1 (by norm_num)
  have h128 : 128 * (n : ℝ) ^ (-2 : ℤ) ≤ 1 / (n : ℝ) := by
    have h2 : (n : ℝ) ^ (-2 : ℤ) = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
      rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, sq, mul_inv]
    rw [h2, one_div]
    calc
      128 * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) ≤ (n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
        have hle : (128 : ℝ) ≤ (n : ℝ) := by linarith
        gcongr
      _ = (n : ℝ)⁻¹ := by field_simp
  calc
    (L : ℝ) * (2 * (n : ℝ) ^ (-198 : ℤ) + 2 * (n : ℝ) ^ (-13 : ℤ) +
        4 * (n : ℝ) ^ (-12 : ℤ) + 6 * (n : ℝ) ^ (-25 : ℤ)) +
        2 * (n : ℝ) ^ (-198 : ℤ)
      ≤ 9 * (n : ℝ) * (14 * (n : ℝ) ^ (-12 : ℤ)) + 2 * (n : ℝ) ^ (-12 : ℤ) := by
        linarith
    _ = 126 * ((n : ℝ) * (n : ℝ) ^ (-12 : ℤ)) + 2 * (n : ℝ) ^ (-12 : ℤ) := by ring
    _ = 126 * (n : ℝ) ^ (-11 : ℤ) + 2 * (n : ℝ) ^ (-12 : ℤ) := by rw [hn12_eq]
    _ ≤ 126 * (n : ℝ) ^ (-2 : ℤ) + 2 * (n : ℝ) ^ (-2 : ℤ) := by linarith
    _ = 128 * (n : ℝ) ^ (-2 : ℤ) := by ring
    _ ≤ 1 / (n : ℝ) := h128

/-- **Incoherence-Optimal Matrix Completion** (Yudong Chen, *Incoherence-optimal matrix
completion*, IEEE Transactions on Information Theory, 61(5):2909–2923, 2015, Theorem 2):
there exist universal constants $C, c > 0$ (`C = 18000`, `c = 1`) such that for all integers
$n_1, n_2 \ge 1$, every sampling probability $p \in (0, 1]$, and every ground-truth matrix
$X^s \in \mathbb{R}^{n_1 \times n_2}$ satisfying
$C \, \mu_0(X^s) \, \mathrm{rank}(X^s) \, (n_1 + n_2) \log^2(\max(n_1, n_2)) \le n_1 n_2 p$,
with probability at least $1 - \max(n_1, n_2)^{-c}$ under the i.i.d. $\mathrm{Bernoulli}(p)$
observation mask, $X^s$ is the unique global minimizer of the nuclear norm subject to agreement
on the observed entries. -/
theorem chen_incoherent_matrix_completion :
    ∃ C > 0, ∃ c > (0 : ℝ),
      ∀ {n₁ n₂ : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ →
        ∀ {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
          (X_s : Matrix (Fin n₁) (Fin n₂) ℝ),
          C * X_s.incoherence * (X_s.rank : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) *
              (Real.log (max n₁ n₂ : ℕ)) ^ 2 ≤
            ((n₁ * n₂ : ℕ) : ℝ) * p →
          1 - 1 / ((max n₁ n₂ : ℕ) : ℝ) ^ c ≤
            (bernoulliMaskMeasure n₁ n₂ p hp₀.le hp₁).real
              {mask | ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
                IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s} := by
  refine ⟨18000, by norm_num, 1, one_pos, fun {n₁ n₂} hn₁ hn₂ {p} hp₀ hp₁ X_s hsample ↦ ?_⟩
  let M : ℕ := max n₁ n₂
  have hM_ge1 : 1 ≤ M := hn₁.trans (le_max_left n₁ n₂)
  by_cases hM_lt2 : ¬ 2 ≤ M
  · have hM_eq1 : M = 1 := by omega
    have hlhs : 1 - 1 / ((M : ℕ) : ℝ) ^ (1 : ℝ) = 0 := by simp [hM_eq1]
    rw [hlhs]
    exact measureReal_nonneg
  rw [not_not] at hM_lt2
  by_cases hr0 : X_s.rank = 0
  · obtain ⟨U, _, V, _, _, _, hM⟩ := Matrix.exists_isPosCompactSVD X_s
    have hX0 : X_s = 0 := by
      rw [hM]; ext i j
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ False.elim (Nat.not_lt_zero k.1 (hr0 ▸ k.2))
    have huniv : {mask : Fin n₁ × Fin n₂ → Bool |
        ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
          IsNuclearNormCompletionSolution mask 0 X ↔ X = 0} = Set.univ := by
      ext mask
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact fun X ↦ zero_matrix_nuclearNorm_completion mask X
    rw [hX0, huniv, probReal_univ]
    have : 0 ≤ 1 / ((M : ℕ) : ℝ) ^ (1 : ℝ) := by positivity
    linarith
  have hr : 1 ≤ X_s.rank := Nat.pos_of_ne_zero hr0
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    rw [full_observation_nuclearNorm_completion n₁ n₂ X_s]
    have : 0 ≤ 1 / ((M : ℕ) : ℝ) ^ (1 : ℝ) := by positivity
    linarith
  have hp_lt1 : p < 1 := lt_of_le_of_ne hp₁ hp_eq1
  have hinc_ge1 : 1 ≤ X_s.incoherence := Matrix.one_le_incoherence hr
  have hr_min : X_s.rank ≤ min n₁ n₂ :=
    le_min (by simpa using X_s.rank_le_card_height) (by simpa using X_s.rank_le_card_width)
  have hinc_r_le : X_s.incoherence * (X_s.rank : ℝ) ≤ (M : ℝ) := by
    have hdiv := Matrix.incoherence_le_max_div_rank hr
    have hr_pos : (0 : ℝ) < X_s.rank := by positivity
    exact (mul_le_mul_of_nonneg_right hdiv hr_pos.le).trans_eq (div_mul_cancel₀ _ hr_pos.ne')
  have hreg_one : 18000 * ((n₁ + n₂ : ℕ) : ℝ) * (Real.log (M : ℝ)) ^ 2 ≤ ((n₁ * n₂ : ℕ) : ℝ) := by
    have hr_real : (1 : ℝ) ≤ X_s.rank := by exact_mod_cast hr
    have h1 : 18000 * ((n₁ + n₂ : ℕ) : ℝ) * (Real.log (M : ℝ)) ^ 2 ≤
        18000 * X_s.incoherence * (X_s.rank : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) *
          (Real.log (M : ℝ)) ^ 2 := by
      have hlog2 : 0 ≤ (Real.log (M : ℝ)) ^ 2 := sq_nonneg _
      have hsum : 0 ≤ ((n₁ + n₂ : ℕ) : ℝ) := by positivity
      calc 18000 * ((n₁ + n₂ : ℕ) : ℝ) * (Real.log (M : ℝ)) ^ 2
          = 18000 * 1 * 1 * ((n₁ + n₂ : ℕ) : ℝ) * (Real.log (M : ℝ)) ^ 2 := by ring
        _ ≤ 18000 * X_s.incoherence * (X_s.rank : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) *
              (Real.log (M : ℝ)) ^ 2 := by gcongr
    have h2 : ((n₁ * n₂ : ℕ) : ℝ) * p ≤ ((n₁ * n₂ : ℕ) : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ ((n₁ * n₂ : ℕ) : ℝ) by positivity]
    exact h1.trans (hsample.trans h2)
  obtain ⟨hn₁_4800, hn₂_4800, hlog_gt8, _, hL_ge64⟩ :=
    chen_regime_bounds hn₁ hn₂ hM_lt2 hreg_one
  have hM_4800 : 4800 ≤ M := hn₁_4800.trans (le_max_left n₁ n₂)
  have hM_ge1_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := by positivity
  let L : ℕ := Nat.ceil (8 * Real.log (M : ℝ))
  have hL_ge1 : 1 ≤ L := le_trans (by decide : 1 ≤ 64) hL_ge64
  have hL_lt_65_8 : (L : ℝ) ≤ (65 / 8 : ℝ) * Real.log (M : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (a := 8 * Real.log (M : ℝ)) (by linarith)
    linarith
  have hpn : 1 / p ≤ (n₁ : ℝ) * (n₂ : ℝ) := by
    have h1_le_reg : (1 : ℝ) ≤ 18000 * ((n₁ + n₂ : ℕ) : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
      have hn12 : (9600 : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 9600 ≤ n₁ + n₂)
      nlinarith [hlog_gt8]
    have h1_le_lhs : (1 : ℝ) ≤
        18000 * X_s.incoherence * (X_s.rank : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) *
          (Real.log (M : ℝ)) ^ 2 := by
      have hlog2 : 0 ≤ (Real.log (M : ℝ)) ^ 2 := sq_nonneg _
      have hsum : 0 ≤ ((n₁ + n₂ : ℕ) : ℝ) := by positivity
      calc (1 : ℝ) ≤ 18000 * 1 * 1 * ((n₁ + n₂ : ℕ) : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
            linarith [h1_le_reg]
        _ ≤ 18000 * X_s.incoherence * (X_s.rank : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) *
              (Real.log (M : ℝ)) ^ 2 := by
            have hr_real : (1 : ℝ) ≤ X_s.rank := by exact_mod_cast hr
            gcongr
    have h1_le_np : (1 : ℝ) ≤ (n₁ : ℝ) * (n₂ : ℝ) * p := by
      have hcast : ((n₁ * n₂ : ℕ) : ℝ) * p = (n₁ : ℝ) * (n₂ : ℝ) * p := by push_cast; rfl
      exact h1_le_lhs.trans (hsample.trans_eq hcast)
    exact (div_le_iff₀ hp₀).mpr h1_le_np
  have hrpow_bound : (1 / 2 : ℝ) ^ L * Real.sqrt (X_s.rank : ℝ) ≤ 1 / (4 * Real.sqrt (2 / p)) :=
    chen_rpow_sqrt_bound hn₁_4800 hn₂_4800 hr hr_min hp₀ hpn
  let q : ℝ := 1 - (1 - p) ^ ((1 : ℝ) / L)
  have hq₀ : 0 < q := bernoulliLayerProb_pos hL_ge1 hp₀ hp_lt1
  have hq₁_lt : q < 1 := bernoulliLayerProb_lt_one hL_ge1 hp₀ hp_lt1
  have hq₁ : q ≤ 1 := hq₁_lt.le
  have hq_le_p : q ≤ p := by
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
    have h1p_le1 : 1 - p ≤ 1 := by linarith
    have hL_ge1_real : (1 : ℝ) ≤ L := by exact_mod_cast hL_ge1
    have hinv_le1 : (1 : ℝ) / L ≤ 1 := (div_le_one (by positivity)).mpr hL_ge1_real
    have hrpow_ge : 1 - p ≤ (1 - p) ^ ((1 : ℝ) / L) := by
      conv_lhs => rw [← Real.rpow_one (1 - p)]
      exact Real.rpow_le_rpow_of_exponent_ge h1p_pos h1p_le1 hinv_le1
    linarith
  have hp_div_L : p / (L : ℝ) ≤ q := div_le_bernoulliLayerProb hL_ge1 hp₀ hp_lt1
  have hregime_q :
      (X_s.incoherence * (X_s.rank : ℝ) / (n₁ : ℝ) +
          X_s.incoherence * (X_s.rank : ℝ) / (n₂ : ℝ)) / q ≤
        13 / (28800 * Real.log (M : ℝ)) := by
    have hBop_eq :
        X_s.incoherence * (X_s.rank : ℝ) / (n₁ : ℝ) +
            X_s.incoherence * (X_s.rank : ℝ) / (n₂ : ℝ) =
          X_s.incoherence * (X_s.rank : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    have hfrac1 :
        X_s.incoherence * (X_s.rank : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) / (((n₁ * n₂ : ℕ) : ℝ) * p) ≤
          1 / (18000 * Real.log (M : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hsample]
    have hfrac2 : p / q ≤ (65 / 8 : ℝ) * Real.log (M : ℝ) := by
      rw [div_le_iff₀ hq₀]
      calc p = (p / (L : ℝ)) * (L : ℝ) := by
            have hLpos : (0 : ℝ) < L := by positivity
            field_simp [hLpos.ne']
        _ ≤ q * ((65 / 8 : ℝ) * Real.log (M : ℝ)) := mul_le_mul hp_div_L hL_lt_65_8
            (by positivity) hq₀.le
        _ = (65 / 8 : ℝ) * Real.log (M : ℝ) * q := by ring
    calc (X_s.incoherence * (X_s.rank : ℝ) / (n₁ : ℝ) +
            X_s.incoherence * (X_s.rank : ℝ) / (n₂ : ℝ)) / q
        = (X_s.incoherence * (X_s.rank : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) /
              (((n₁ * n₂ : ℕ) : ℝ) * p)) * (p / q) := by
            rw [hBop_eq]; field_simp [hp₀.ne', hq₀.ne']
      _ ≤ (1 / (18000 * Real.log (M : ℝ) ^ 2)) * ((65 / 8 : ℝ) * Real.log (M : ℝ)) :=
            mul_le_mul hfrac1 hfrac2 (by positivity) (by positivity)
      _ = 13 / (28800 * Real.log (M : ℝ)) := by
            field_simp
            norm_num
  obtain ⟨U, σ, V, hsvd⟩ := Matrix.exists_isPosCompactSVD X_s
  have hU := hsvd.1
  have hV := hsvd.2.1
  let μ_q := bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁
  let μ_p := bernoulliMaskMeasure n₁ n₂ p hp₀.le hp₁
  let μ_L : Measure (Fin L → Fin n₁ × Fin n₂ → Bool) := Measure.pi fun _ : Fin L ↦ μ_q
  let unionMask : (Fin L → Fin n₁ × Fin n₂ → Bool) → (Fin n₁ × Fin n₂ → Bool) :=
    fun masks ij ↦ decide (∃ ℓ : Fin L, masks ℓ ij = true)
  have hunion_eq : μ_L.map unionMask = μ_p :=
    bernoulliMaskMeasure_union_eq n₁ n₂ L hL_ge1 hp₀ hp_lt1
  let step := golfStep U V q
  let Good := GolfGood U V X_s.incoherence
  let StepOK := GolfStepOK U V X_s.incoherence q
  let δ : ℝ := 2 * (M : ℝ) ^ (-198 : ℤ) + 2 * (M : ℝ) ^ (-13 : ℤ) +
    4 * (M : ℝ) ^ (-12 : ℤ) + 6 * (M : ℝ) ^ (-25 : ℤ)
  have hδ_nn : 0 ≤ δ := by positivity
  have hprob_step : ∀ st, Good st → μ_q.real {mask | ¬ StepOK st mask} ≤ δ := fun st hst ↦
    golfStep_bad_prob_le hn₁_4800 hn₂_4800 hr hsvd hq₀ hq₁ hregime_q (by linarith) hinc_r_le st hst
  have hinit : Good (0, 0) := golfGood_init hr hsvd
  have hpreserve : ∀ st mask, Good st → StepOK st mask → Good (step st mask) :=
    fun st mask hst hok ↦ golfGood_step hr hsvd q st mask hst hok
  have hpi_bad : μ_L.real {masks : Fin L → Fin n₁ × Fin n₂ → Bool |
      ¬ GoodPrefix step Good StepOK (0, 0) L masks} ≤ (L : ℝ) * δ :=
    pi_measureReal_bad_inductive_le step Good StepOK (0, 0) hδ_nn hprob_step hinit hpreserve L
  let RIP : (Fin n₁ × Fin n₂ → Bool) → Prop := fun mask ↦
    ∀ H : Matrix (Fin n₁) (Fin n₂) ℝ,
      Matrix.matrixFrobNorm (tangentProjUV U V H -
          p⁻¹ • tangentProjUV U V (maskRestrict mask (tangentProjUV U V H))) ≤
        (1 / 2) * Matrix.matrixFrobNorm H
  have hRIP_bad : μ_p.real {mask | ¬ RIP mask} ≤ 2 * (M : ℝ) ^ (-198 : ℤ) := by
    have hPU_symm : (U * Uᵀ)ᵀ = U * Uᵀ := by simp [Matrix.transpose_mul]
    have hPV_symm : (V * Vᵀ)ᵀ = V * Vᵀ := by simp [Matrix.transpose_mul]
    have hPU_idem : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    have hPV_idem : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
    let B_op : ℝ := X_s.incoherence * (X_s.rank : ℝ) / (n₁ : ℝ) +
      X_s.incoherence * (X_s.rank : ℝ) / (n₂ : ℝ)
    have hBop_pos : 0 < B_op := by positivity
    have hconc := tangentProjOp_bernoulli_concentration hn₁ hn₂ hp₀ hp₁
      (U * Uᵀ) hPU_symm hPU_idem (V * Vᵀ) hPV_symm hPV_idem hBop_pos.le
      (by norm_num : (0 : ℝ) ≤ 1 / 2) fun i j ↦
      add_le_add (IsPosCompactSVD.mul_transpose_diag_le_incoherence hsvd hr i)
        (IsPosCompactSVD.mul_transpose_diag_right_le_incoherence hsvd hr j)
    have hset : {mask | ¬ RIP mask} = {mask | ∃ H : Matrix (Fin n₁) (Fin n₂) ℝ,
        (1 / 2 : ℝ) * Matrix.matrixFrobNorm H < Matrix.matrixFrobNorm
          ((fun H ↦ U * Uᵀ * H + H * (V * Vᵀ) - U * Uᵀ * H * (V * Vᵀ)) H - p⁻¹ •
            (fun H ↦ U * Uᵀ * H + H * (V * Vᵀ) - U * Uᵀ * H * (V * Vᵀ))
              (Matrix.of fun i j ↦ if mask (i, j) then
                (U * Uᵀ * H + H * (V * Vᵀ) - U * Uᵀ * H * (V * Vᵀ)) i j else 0))} := by
      ext mask; simp only [RIP, Set.mem_ofPred_eq, not_forall, not_le]; rfl
    rw [hset]
    refine hconc.trans ?_
    have hBop_p_le : B_op / p ≤ 13 / (28800 * Real.log (M : ℝ)) :=
      (div_le_div_of_nonneg_left hBop_pos.le hq₀ hq_le_p).trans hregime_q
    have hdenom : 0 < B_op / p + B_op / p * (1 / 2) / 3 := by positivity
    have hc : 200 * Real.log (M : ℝ) * (B_op / p + B_op / p * (1 / 2) / 3) ≤
        (1 / 2 : ℝ) ^ 2 / 2 := by
      have h1 : (B_op / p) * Real.log (M : ℝ) ≤ 13 / 28800 := by
        calc (B_op / p) * Real.log (M : ℝ)
            ≤ (13 / (28800 * Real.log (M : ℝ))) * Real.log (M : ℝ) :=
              mul_le_mul_of_nonneg_right hBop_p_le (by linarith)
          _ = 13 / 28800 := by
              rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
      calc 200 * Real.log (M : ℝ) * (B_op / p + B_op / p * (1 / 2) / 3)
          = (700 / 3 : ℝ) * ((B_op / p) * Real.log (M : ℝ)) := by ring
        _ ≤ (700 / 3 : ℝ) * (13 / 28800) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ (1 / 2 : ℝ) ^ 2 / 2 := by norm_num
    have hn_le : ((n₁ * n₂ : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
      push_cast; rw [sq]
      exact mul_le_mul (by exact_mod_cast le_max_left n₁ n₂)
        (by exact_mod_cast le_max_right n₁ n₂) (by positivity) hM_pos_real.le
    have hexp_pos : 0 ≤ Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) / (B_op / p + B_op / p * (1 / 2) / 3)) :=
      (Real.exp_pos _).le
    calc 2 * ((n₁ * n₂ : ℕ) : ℝ) *
          Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) / (B_op / p + B_op / p * (1 / 2) / 3))
        ≤ 2 * ((M : ℝ) ^ 2 *
          Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) / (B_op / p + B_op / p * (1 / 2) / 3))) := by
          nlinarith [hn_le, hexp_pos]
      _ ≤ 2 * (M : ℝ) ^ (-198 : ℤ) :=
          mul_le_mul_of_nonneg_left
            (sq_mul_exp_neg_div_le_pow hM_ge1_real hdenom hc
              (by norm_num : (2 : ℝ) - 200 ≤ (-198 : ℤ)))
            (by norm_num)
  let RecSet : Set (Fin n₁ × Fin n₂ → Bool) :=
    {mask | ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
      IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s}
  have hcompl_sub : unionMask ⁻¹' RecSetᶜ ⊆
      {masks : Fin L → Fin n₁ × Fin n₂ → Bool |
        ¬ GoodPrefix step Good StepOK (0, 0) L masks} ∪
      (unionMask ⁻¹' {mask | ¬ RIP mask}) := by
    intro masks hbad
    by_contra hgood
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or,
      not_not] at hbad hgood
    rcases hgood with ⟨hpref, hrip⟩
    have hfold_good := good_maskFold_of_goodPrefix hinit hpreserve hpref
    have hfst := maskFold_golfStep_fst U V q L masks
    let W := (maskFold step (0, 0) L masks).2
    have hW_supp : ∀ i j, unionMask masks (i, j) = false → W i j = 0 := fun i j hij ↦ by
      refine maskFold_golfStep_support U V q L masks i j fun ℓ ↦ ?_
      by_contra htrue
      have hb : masks ℓ (i, j) = true := Bool.eq_true_of_not_eq_false htrue
      have : unionMask masks (i, j) = true := decide_eq_true ⟨ℓ, hb⟩
      simp [hij] at this
    dsimp only [Good] at hfold_good
    rw [golfGood_def] at hfold_good
    rcases hfold_good with ⟨hW_tan_raw, hW_perp_raw, _, _, _⟩
    rw [hfst] at hW_tan_raw hW_perp_raw
    open scoped Matrix.Norms.L2Operator in
    have hW_perp : ‖normalProjUV U V W‖ ≤ 1 / 2 := by
      have hα_pos : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
      linarith
    have hW_tan : Matrix.matrixFrobNorm (tangentProjUV U V W - U * Vᵀ) ≤
        1 / (4 * Real.sqrt (2 / p)) := by
      rw [show tangentProjUV U V W - U * Vᵀ =
          -(U * Vᵀ - tangentProjUV U V W) by abel, Matrix.matrixFrobNorm_neg]
      exact hW_tan_raw.trans hrpow_bound
    apply hbad
    intro X
    rw [isNuclearNormCompletionSolution_iff_minimizer]
    exact isNuclearCompletionMinimizer_iff_eq_of_approxDualCert hp₀ hU hV hsvd.2.2.1
      hsvd.2.2.2 hW_supp hW_perp hW_tan hrip X
  have hmap_real (S : Set (Fin n₁ × Fin n₂ → Bool)) :
      μ_p.real S = μ_L.real (unionMask ⁻¹' S) := by
    rw [← hunion_eq, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_of_finite unionMask) (MeasurableSet.of_discrete)]
  have hfail_le : μ_p.real RecSetᶜ ≤ 1 / (M : ℝ) := by
    calc μ_p.real RecSetᶜ = μ_L.real (unionMask ⁻¹' RecSetᶜ) := hmap_real RecSetᶜ
      _ ≤ μ_L.real ({masks | ¬ GoodPrefix step Good StepOK (0, 0) L masks} ∪
            (unionMask ⁻¹' {mask | ¬ RIP mask})) := measureReal_mono hcompl_sub
      _ ≤ μ_L.real {masks | ¬ GoodPrefix step Good StepOK (0, 0) L masks} +
            μ_L.real (unionMask ⁻¹' {mask | ¬ RIP mask}) := measureReal_union_le _ _
      _ = μ_L.real {masks | ¬ GoodPrefix step Good StepOK (0, 0) L masks} +
            μ_p.real {mask | ¬ RIP mask} := by rw [← hmap_real]
      _ ≤ (L : ℝ) * δ + 2 * (M : ℝ) ^ (-198 : ℤ) := add_le_add hpi_bad hRIP_bad
      _ ≤ 1 / (M : ℝ) := chen_failure_prob_le hM_4800
  have hcompl_eq : μ_p.real RecSetᶜ = 1 - μ_p.real RecSet :=
    probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hrpow1 : ((M : ℕ) : ℝ) ^ (1 : ℝ) = (M : ℝ) := Real.rpow_one _
  rw [hrpow1]
  linarith [hcompl_eq, hfail_le]

/-! ### 3. Standard Corollaries of Chen's Theorem -/

/-- Under the incoherence-optimal sampling threshold of Chen (2015), with probability at least
$1 - \max(n_1, n_2)^{-c}$, $X^s$ is a nuclear-norm completion solution and every distinct
feasible completion $Y \ne X^s$ has strictly larger nuclear norm. -/
theorem chen_incoherent_matrix_completion_unique_min :
    ∃ C > 0, ∃ c > (0 : ℝ),
      ∀ {n₁ n₂ : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ →
        ∀ {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
          (X_s : Matrix (Fin n₁) (Fin n₂) ℝ),
          C * X_s.incoherence * (X_s.rank : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) *
              (Real.log (max n₁ n₂ : ℕ)) ^ 2 ≤
            ((n₁ * n₂ : ℕ) : ℝ) * p →
          1 - 1 / ((max n₁ n₂ : ℕ) : ℝ) ^ c ≤
            (bernoulliMaskMeasure n₁ n₂ p hp₀.le hp₁).real
              {mask | IsNuclearNormCompletionSolution mask X_s X_s ∧
                ∀ Y : Matrix (Fin n₁) (Fin n₂) ℝ,
                  (∀ i j, mask (i, j) = true → Y i j = X_s i j) →
                    Y ≠ X_s → Matrix.matrixNuclearNorm X_s < Matrix.matrixNuclearNorm Y} := by
  obtain ⟨C, hC, c, hc, hchen⟩ := chen_incoherent_matrix_completion
  refine ⟨C, hC, c, hc, fun {n₁ n₂} hn₁ hn₂ {p} hp₀ hp₁ X_s hsample ↦ ?_⟩
  have hbase := hchen hn₁ hn₂ hp₀ hp₁ X_s hsample
  have heq :
      {mask : Fin n₁ × Fin n₂ → Bool |
        ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
          IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s} =
      {mask : Fin n₁ × Fin n₂ → Bool |
        IsNuclearNormCompletionSolution mask X_s X_s ∧
          ∀ Y : Matrix (Fin n₁) (Fin n₂) ℝ,
            (∀ i j, mask (i, j) = true → Y i j = X_s i j) →
              Y ≠ X_s → Matrix.matrixNuclearNorm X_s < Matrix.matrixNuclearNorm Y} := by
    ext mask
    exact unique_nuclearNorm_completion_iff_strict_min mask X_s
  rwa [← heq]

/-- For sufficiently large ambient dimension $\max(n_1, n_2) \ge N_0$, Chen's exact-recovery event
has probability strictly greater than $1 / 2$ (and in particular is nonempty). -/
theorem chen_incoherent_matrix_completion_pos_prob :
    ∃ C > 0, ∃ N₀ : ℕ,
      ∀ {n₁ n₂ : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → N₀ ≤ max n₁ n₂ →
        ∀ {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
          (X_s : Matrix (Fin n₁) (Fin n₂) ℝ),
          C * X_s.incoherence * (X_s.rank : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) *
              (Real.log (max n₁ n₂ : ℕ)) ^ 2 ≤
            ((n₁ * n₂ : ℕ) : ℝ) * p →
          1 / 2 <
            (bernoulliMaskMeasure n₁ n₂ p hp₀.le hp₁).real
              {mask | ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
                IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s} := by
  obtain ⟨C, hC, c, hc, hchen⟩ := chen_incoherent_matrix_completion
  refine ⟨C, hC, Nat.ceil ((2 : ℝ) ^ (1 / c)) + 1,
    fun {n₁ n₂} hn₁ hn₂ hN {p} hp₀ hp₁ X_s hsample ↦ ?_⟩
  have hbase := hchen hn₁ hn₂ hp₀ hp₁ X_s hsample
  have hlt_base : (2 : ℝ) ^ (1 / c) < ((max n₁ n₂ : ℕ) : ℝ) := by
    have hceil : (2 : ℝ) ^ (1 / c) ≤ (Nat.ceil ((2 : ℝ) ^ (1 / c)) : ℝ) := Nat.le_ceil _
    have hnat : (Nat.ceil ((2 : ℝ) ^ (1 / c)) : ℝ) + 1 ≤ ((max n₁ n₂ : ℕ) : ℝ) := by
      exact_mod_cast hN
    linarith
  have hpow_gt : (2 : ℝ) < ((max n₁ n₂ : ℕ) : ℝ) ^ c := by
    have h2 : ((2 : ℝ) ^ (1 / c)) ^ c = (2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hc.ne',
        Real.rpow_one]
    rw [← h2]
    exact Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hlt_base hc
  have hdiv_lt : 1 / ((max n₁ n₂ : ℕ) : ℝ) ^ c < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) hpow_gt
  linarith

/-- Existence of an exact-recovery observation mask in the large-dimension regime of Chen (2015). -/
theorem chen_incoherent_matrix_completion_exists_mask :
    ∃ C > 0, ∃ N₀ : ℕ,
      ∀ {n₁ n₂ : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → N₀ ≤ max n₁ n₂ →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 →
          ∀ (X_s : Matrix (Fin n₁) (Fin n₂) ℝ),
          C * X_s.incoherence * (X_s.rank : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) *
              (Real.log (max n₁ n₂ : ℕ)) ^ 2 ≤
            ((n₁ * n₂ : ℕ) : ℝ) * p →
          ∃ mask : Fin n₁ × Fin n₂ → Bool,
            ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
              IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s := by
  obtain ⟨C, hC, N₀, hpos⟩ := chen_incoherent_matrix_completion_pos_prob
  refine ⟨C, hC, N₀, fun {n₁ n₂} hn₁ hn₂ hN {p} hp₀ hp₁ X_s hsample ↦ ?_⟩
  have hgt := hpos hn₁ hn₂ hN hp₀ hp₁ X_s hsample
  by_contra hempty
  have hset : {mask : Fin n₁ × Fin n₂ → Bool |
      ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
        IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s} = ∅ := by
    ext mask; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h ↦ hempty ⟨mask, h⟩
  rw [hset, measureReal_empty] at hgt
  linarith

end ChenMatrixCompletion

/-! ### 4. Base Cases and Hypothesis-Sharpness Counterexamples (Standard Lean Axioms) -/

section BaseAndSharpness

/-- Unconditional base case (`X_s = 0`): for any dimensions `n₁, n₂` and any `p ∈ [0, 1]`,
exact recovery of the zero matrix holds with probability `1`. -/
theorem bernoulli_completion_rank_zero_prob_one (n₁ n₂ : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (bernoulliMaskMeasure n₁ n₂ p hp₀ hp₁).real
      {mask | ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
        IsNuclearNormCompletionSolution mask 0 X ↔ X = 0} = 1 := by
  have huniv : {mask : Fin n₁ × Fin n₂ → Bool |
      ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
        IsNuclearNormCompletionSolution mask 0 X ↔ X = 0} = Set.univ := by
    ext mask
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact fun X ↦ zero_matrix_nuclearNorm_completion mask X
  rw [huniv, probReal_univ]

/-- Hypothesis-sharpness counterexample (dropping `0 < p`): at `p = 0`, for every nonzero matrix
`X_s ≠ 0`, the exact-recovery event has probability `0`, since the all-unobserved mask occurs
almost surely and has `0 ≠ X_s` as its unique nuclear-norm completion solution. -/
theorem bernoulli_completion_zero_prob_failure {n₁ n₂ : ℕ}
    {X_s : Matrix (Fin n₁) (Fin n₂) ℝ} (hX : X_s ≠ 0) :
    (bernoulliMaskMeasure n₁ n₂ 0 le_rfl zero_le_one).real
      {mask | ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
        IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s} = 0 := by
  let μ := bernoulliMaskMeasure n₁ n₂ 0 le_rfl zero_le_one
  let allFalse : Fin n₁ × Fin n₂ → Bool := fun _ ↦ false
  let S : Set (Fin n₁ × Fin n₂ → Bool) :=
    {mask | ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
      IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s}
  have hsing : μ.real {allFalse} = 1 := by
    have h0 : (⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ : unitInterval) = 0 := rfl
    simp [μ, bernoulliMaskMeasure_def, measureReal_def, Measure.pi_singleton, h0, allFalse]
  have hnotmem : allFalse ∉ S := fun hmem ↦ by
    have hzero_sol : IsNuclearNormCompletionSolution allFalse X_s 0 :=
      ⟨fun i j hij ↦ by simp [allFalse] at hij, fun Y _ ↦ by
        rw [Matrix.matrixNuclearNorm_zero]; exact Matrix.matrixNuclearNorm_nonneg Y⟩
    exact hX ((hmem 0).mp hzero_sol).symm
  have hsub : S ⊆ ({allFalse} : Set (Fin n₁ × Fin n₂ → Bool))ᶜ :=
    Set.subset_compl_singleton_iff.mpr hnotmem
  have hcompl : μ.real ({allFalse} : Set (Fin n₁ × Fin n₂ → Bool))ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (MeasurableSet.singleton allFalse), hsing, sub_self]
  exact le_antisymm ((measureReal_mono hsub).trans_eq hcompl) measureReal_nonneg

private lemma matrixFrobNorm_single_one {n₁ n₂ : ℕ} (i₀ : Fin n₁) (j₀ : Fin n₂) :
    Matrix.matrixFrobNorm (Matrix.single i₀ j₀ (1 : ℝ)) = 1 := by
  rw [Matrix.matrixFrobNorm_def, Finset.sum_eq_single i₀
    (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]) (by simp),
    Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
  simp

private lemma matrixNuclearNorm_single_one {n₁ n₂ : ℕ} (i₀ : Fin n₁) (j₀ : Fin n₂) :
    Matrix.matrixNuclearNorm (Matrix.single i₀ j₀ (1 : ℝ)) = 1 := by
  set X_s : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.single i₀ j₀ (1 : ℝ)
  have hge : 1 ≤ Matrix.matrixNuclearNorm X_s :=
    matrixFrobNorm_single_one i₀ j₀ ▸ Matrix.matrixFrobNorm_le_matrixNuclearNorm X_s
  have houter : X_s = Matrix.vecMulVec (Pi.single i₀ (1 : ℝ)) (Pi.single j₀ (1 : ℝ)) := by
    ext i j; by_cases hi : i = i₀ <;> by_cases hj : j = j₀
    · subst hi hj; simp [X_s, Matrix.vecMulVec_apply]
    · subst hi; simp [X_s, Matrix.vecMulVec_apply, hj, Ne.symm hj]
    · subst hj; simp [X_s, Matrix.vecMulVec_apply, hi, Ne.symm hi]
    · simp [X_s, Matrix.vecMulVec_apply, hi, Ne.symm hi]
  have hrank_le : X_s.rank ≤ 1 := houter ▸ Matrix.rank_vecMulVec_le _ _
  have hop : X_s ∈ Matrix.opUnitBall (Fin n₁) (Fin n₂) ℝ := by
    rw [Matrix.mem_opUnitBall_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, LinearMap.coe_toContinuousLinearMap']
    have hnorm_sq : ‖X_s.toEuclideanLin x‖ ^ 2 = (x j₀) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i₀]
      · have hval : (X_s.toEuclideanLin x).ofLp i₀ = x j₀ := by
          simp only [X_s, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
          simp
        rw [hval, Real.norm_eq_abs, sq_abs]
      · intro i _ hi
        have hval : (X_s.toEuclideanLin x).ofLp i = 0 := by
          simp [X_s, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hi.symm]
        simp [hval]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hcoord_le : (x j₀) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hj : ‖x j₀‖ ^ 2 ≤ ∑ j : Fin n₂, ‖x j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ j₀)
      simpa [Real.norm_eq_abs, sq_abs] using hj
    exact le_of_sq_le_sq (hnorm_sq.le.trans hcoord_le) (norm_nonneg x)
  have hle : Matrix.matrixNuclearNorm X_s ≤ 1 :=
    (Matrix.matrixNuclearNorm_le_rank_of_mem_opUnitBall hop).trans (by exact_mod_cast hrank_le)
  exact le_antisymm hle hge

/-- Deterministic characterization for a coordinate basis matrix `X_s = Matrix.single i₀ j₀ 1`:
nuclear-norm completion recovers `X_s` uniquely if and only if `(i₀, j₀)` is observed. -/
theorem single_nuclearNorm_completion_iff_obs {n₁ n₂ : ℕ}
    (mask : Fin n₁ × Fin n₂ → Bool) (i₀ : Fin n₁) (j₀ : Fin n₂) :
    let X_s : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.single i₀ j₀ (1 : ℝ)
    (∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
      IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s) ↔
      mask (i₀, j₀) = true := by
  intro X_s
  constructor
  · intro huniq
    by_contra hfalse
    have hmask : mask (i₀, j₀) = false := Bool.eq_false_iff.mpr hfalse
    have hzero_feas : ∀ i j, mask (i, j) = true →
        (0 : Matrix (Fin n₁) (Fin n₂) ℝ) i j = X_s i j := fun i j hij ↦ by
      by_cases hi : i₀ = i <;> by_cases hj : j₀ = j
      · subst hi hj; simp [hmask] at hij
      · simp [X_s, hj]
      · simp [X_s, hi]
      · simp [X_s, hi]
    have hzero_sol : IsNuclearNormCompletionSolution mask X_s 0 :=
      ⟨hzero_feas, fun Y _ ↦ by
        rw [Matrix.matrixNuclearNorm_zero]; exact Matrix.matrixNuclearNorm_nonneg Y⟩
    have h0eq : (0 : Matrix (Fin n₁) (Fin n₂) ℝ) = X_s := (huniq 0).mp hzero_sol
    have hval := congr_fun (congr_fun h0eq i₀) j₀
    simp [X_s] at hval
  · intro hobs X
    rw [isNuclearNormCompletionSolution_iff]
    refine ⟨fun ⟨hX_feas, hX_min⟩ ↦ ?_, ?_⟩
    · have hX_i0j0 : X i₀ j₀ = 1 := by
        simpa [X_s] using hX_feas i₀ j₀ hobs
      have hfrob_le : Matrix.matrixFrobNorm X ≤ 1 := by
        calc Matrix.matrixFrobNorm X
            ≤ Matrix.matrixNuclearNorm X := Matrix.matrixFrobNorm_le_matrixNuclearNorm X
          _ ≤ Matrix.matrixNuclearNorm X_s := hX_min X_s (fun _ _ _ ↦ rfl)
          _ = 1 := matrixNuclearNorm_single_one i₀ j₀
      have hsq_le : ∑ i : Fin n₁, ∑ j : Fin n₂, (X i j) ^ 2 ≤ 1 := by
        have hnonneg : 0 ≤ ∑ i : Fin n₁, ∑ j : Fin n₂, ‖X i j‖ ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        have hsq := sq_le_sq' (by linarith [Matrix.matrixFrobNorm_nonneg X]) hfrob_le
        rw [Matrix.matrixFrobNorm_def, Real.sq_sqrt hnonneg] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      ext i j
      by_cases hij : i = i₀ ∧ j = j₀
      · rcases hij with ⟨rfl, rfl⟩; simp [X_s, hX_i0j0]
      · have hzero : (X i j) ^ 2 = 0 := by
          have hpair : (X i₀ j₀) ^ 2 + (X i j) ^ 2 ≤ ∑ a : Fin n₁, ∑ b : Fin n₂, (X a b) ^ 2 := by
            have hsum_prod :
                ∑ a : Fin n₁, ∑ b : Fin n₂, (X a b) ^ 2 =
                  ∑ p : Fin n₁ × Fin n₂, (X p.1 p.2) ^ 2 :=
              (Fintype.sum_prod_type (fun p : Fin n₁ × Fin n₂ ↦ (X p.1 p.2) ^ 2)).symm
            rw [hsum_prod]
            have hne : (i₀, j₀) ≠ (i, j) := fun heq ↦ hij ⟨(Prod.ext_iff.mp heq).1.symm,
              (Prod.ext_iff.mp heq).2.symm⟩
            have hpair_eq :
                (X i₀ j₀) ^ 2 + (X i j) ^ 2 =
                  ∑ p ∈ ({(i₀, j₀), (i, j)} : Finset (Fin n₁ × Fin n₂)), (X p.1 p.2) ^ 2 := by
              rw [Finset.sum_pair hne]
            rw [hpair_eq]
            exact Finset.sum_le_univ_sum_of_nonneg fun p ↦ sq_nonneg (X p.1 p.2)
          rw [hX_i0j0, one_pow] at hpair
          linarith [sq_nonneg (X i j)]
        have hXij : X i j = 0 := sq_eq_zero_iff.mp hzero
        by_cases hi : i₀ = i
        · have hj : j₀ ≠ j := fun h ↦ hij ⟨hi.symm, h.symm⟩
          simp [X_s, hj, hXij]
        · simp [X_s, hi, hXij]
    · rintro rfl
      refine ⟨fun _ _ _ ↦ rfl, fun Y hY_feas ↦ ?_⟩
      have hY_i0j0 : Y i₀ j₀ = 1 := by simpa [X_s] using hY_feas i₀ j₀ hobs
      have hfrob_ge : 1 ≤ Matrix.matrixFrobNorm Y := by
        rw [Matrix.matrixFrobNorm_def]
        have hle_sum : 1 ≤ ∑ i : Fin n₁, ∑ j : Fin n₂, (Y i j) ^ 2 := by
          have h1 : (Y i₀ j₀) ^ 2 ≤ ∑ j : Fin n₂, (Y i₀ j) ^ 2 :=
            Finset.single_le_sum (fun j _ ↦ sq_nonneg (Y i₀ j)) (Finset.mem_univ j₀)
          have h2 : ∑ j : Fin n₂, (Y i₀ j) ^ 2 ≤ ∑ i : Fin n₁, ∑ j : Fin n₂, (Y i j) ^ 2 :=
            Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (Y i j))
              (Finset.mem_univ i₀)
          rw [hY_i0j0, one_pow] at h1
          exact h1.trans h2
        simpa using Real.sqrt_le_sqrt hle_sum
      calc Matrix.matrixNuclearNorm X_s = 1 := matrixNuclearNorm_single_one i₀ j₀
        _ ≤ Matrix.matrixFrobNorm Y := hfrob_ge
        _ ≤ Matrix.matrixNuclearNorm Y := Matrix.matrixFrobNorm_le_matrixNuclearNorm Y

/-- Exact recovery probability for the maximally coherent rank-one matrix
`X_s = Matrix.single i₀ j₀ 1` equals `p`. -/
theorem bernoulli_completion_exact_prob_of_coherent {n₁ n₂ : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (i₀ : Fin n₁) (j₀ : Fin n₂) :
    let X_s : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.single i₀ j₀ (1 : ℝ)
    (bernoulliMaskMeasure n₁ n₂ p hp₀ hp₁).real
      {mask | ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
        IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s} = p := by
  intro X_s
  have hset : {mask : Fin n₁ × Fin n₂ → Bool |
      ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
        IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s} =
      {mask | mask (i₀, j₀) = true} := by
    ext mask
    exact single_nuclearNorm_completion_iff_obs mask i₀ j₀
  rw [hset]
  exact bernoulliMaskMeasure_real_eval_true n₁ n₂ hp₀ hp₁ i₀ j₀

/-- Hypothesis-sharpness counterexample (necessity of the incoherence sampling bound): for any
`p ∈ (0, 1)` and any maximally coherent rank-one matrix `X_s = Matrix.single i₀ j₀ 1` (which has
`X_s.rank = 1` and `X_s.incoherence = max n₁ n₂`), the exact recovery probability is at most `p`
(strictly less than `1`, and arbitrarily close to `0` as `p → 0⁺`). -/
theorem bernoulli_completion_upper_bound_of_coherent {n₁ n₂ : ℕ} {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (i₀ : Fin n₁) (j₀ : Fin n₂) :
    let X_s : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.single i₀ j₀ (1 : ℝ)
    (bernoulliMaskMeasure n₁ n₂ p hp₀.le hp₁.le).real
      {mask | ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
        IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s} ≤ p :=
  (bernoulli_completion_exact_prob_of_coherent hp₀.le hp₁.le i₀ j₀).le

end BaseAndSharpness

end PaperLib.Optimization
