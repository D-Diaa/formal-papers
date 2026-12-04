module

public import PaperLib.Probability.Concentration.MatrixProduct

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Martingale.Basic

/-!
# Sub-Gaussian and Doob Submartingale Maximal Tail Bounds for Random Matrix Products

This module develops fixed-time sub-Gaussian operator-norm tail inequalities and Doob
submartingale maximal inequalities for left-multiplied products of independent real random
matrices, building on the Schatten-`p` moment bounds in
`PaperLib.Probability.Concentration.MatrixProduct` and proved under standard Lean axioms:

1. **Fixed-time sub-Gaussian operator-norm tail bounds**:
   `ProbabilityTheory.measureReal_norm_reverseProd_sub_ge_le` (`u ∈ [0, e]`, relative variance
   `v_N = ∑ (σ_i / m_i)^2`) and
   `ProbabilityTheory.measureReal_norm_reverseProd_sub_ge_le_of_one_le` (additive variance
   `V_N = ∑ σ_i^2` when `1 ≤ m_i`).
2. **Doob submartingale maximal moment and tail bounds**:
   `ProbabilityTheory.integral_posPart_rpow_le_of_le_norm_reverseProd_sub`,
   `ProbabilityTheory.measureReal_exists_le_ge_le_of_submartingale_le_norm_reverseProd_sub`,
   `ProbabilityTheory.measureReal_exists_le_sqrt_ge_le_of_pos`,
   `ProbabilityTheory.measureReal_exists_le_sqrt_gt_le_half_exp_neg`,
   `ProbabilityTheory.measureReal_exists_le_exp_mul_ge_le_half_exp_neg`,
   `ProbabilityTheory.measureReal_exists_le_sqrt_gt_le_half_delta`, and
   `ProbabilityTheory.measureReal_exists_le_exp_mul_ge_le_half_delta`.
3. **Non-vacuity and hypothesis-sharpness witnesses**: concrete non-commuting `2 × 2` Rademacher
   shear-product witness on `Fin 2 → Fin 2` and a counterexample when the almost-sure deviation
   bound is omitted.

## Main declarations

- `ProbabilityTheory.measureReal_norm_reverseProd_sub_ge_le`,
  `ProbabilityTheory.measureReal_norm_reverseProd_sub_ge_le_of_one_le`.
- `ProbabilityTheory.integral_posPart_rpow_le_of_le_norm_reverseProd_sub`,
  `ProbabilityTheory.measureReal_exists_le_ge_le_of_submartingale_le_norm_reverseProd_sub`,
  `ProbabilityTheory.measureReal_exists_le_sqrt_ge_le_of_pos`,
  `ProbabilityTheory.measureReal_exists_le_sqrt_gt_le_half_exp_neg`,
  `ProbabilityTheory.measureReal_exists_le_exp_mul_ge_le_half_exp_neg`,
  `ProbabilityTheory.measureReal_exists_le_sqrt_gt_le_half_delta`,
  `ProbabilityTheory.measureReal_exists_le_exp_mul_ge_le_half_delta`.
- `ProbabilityTheory.exists_nontrivial_reverseProd_concentration_fin_two`,
  `ProbabilityTheory.exists_counterexample_reverseProd_tail_dev_dropped_fin_two`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

section RandomMatrixProductTails

variable {Ω d : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype d]

omit [IsProbabilityMeasure P] in
private lemma integrable_rpow_of_memLp_real_tail {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ |f ω| ^ p) P := by
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private lemma opt_subgaussian_tail_of_rpow_bound
    {X : Ω → ℝ} {M v u : ℝ} (hM : 0 < M) (hv : 0 < v) (hu0 : 0 ≤ u) (hue : u ≤ Real.exp 1)
    (hX_nn : ∀ ω, 0 ≤ X ω)
    (hX_Lp : ∀ p : ℝ, 3 ≤ p → MemLp X (ENNReal.ofReal p) P)
    (hX_bd : ∀ p : ℝ, 3 ≤ p →
      (∫ ω, X ω ^ p ∂P) ^ (1 / p) ≤
        (Fintype.card d : ℝ) ^ (1 / p) * M * Real.sqrt (Real.exp ((p - 1) * v) - 1)) :
    P.real {ω | M * u ≤ X ω} ≤
      max (Fintype.card d : ℝ) (Real.exp 1) *
        Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * v)) := by
  classical
  set q : ℝ := u ^ 2 / (Real.exp 1 ^ 2 * v)
  have hq_nn : 0 ≤ q := by positivity
  rcases le_or_gt (u ^ 2 / (2 * Real.exp 1 ^ 2 * v)) 1 with harg_le | harg_gt
  · have h_rhs_ge1 : 1 ≤ max (Fintype.card d : ℝ) (Real.exp 1) *
        Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * v)) := by
      have he_le : Real.exp 1 ≤ max (Fintype.card d : ℝ) (Real.exp 1) := le_max_right _ _
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * v)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div]
        linarith
      have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc 1 = Real.exp 1 * Real.exp (-1) := hprod.symm
        _ ≤ max (Fintype.card d : ℝ) (Real.exp 1) *
              Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * v)) :=
            mul_le_mul he_le hexp_ge (Real.exp_pos _).le (le_trans (Real.exp_pos 1).le he_le)
    exact measureReal_le_one.trans h_rhs_ge1
  · have hq_gt2 : 2 < q := by
      dsimp only [q]
      have h2 : u ^ 2 / (Real.exp 1 ^ 2 * v) = 2 * (u ^ 2 / (2 * Real.exp 1 ^ 2 * v)) := by ring
      linarith
    set p : ℝ := q + 1
    have hp3 : 3 ≤ p := by dsimp only [p]; linarith
    have hp0 : 0 < p := by linarith
    have hu_pos : 0 < u := by
      by_contra hle; push Not at hle
      have hu0' : u = 0 := le_antisymm hle hu0
      rw [hu0', zero_pow two_ne_zero, zero_div] at harg_gt; linarith
    have hX_pow_int : Integrable (fun ω ↦ X ω ^ p) P := by
      have hLp := hX_Lp p hp3
      simpa only [Real.norm_of_nonneg (hX_nn _), ENNReal.toReal_ofReal hp0.le] using
        hLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    have hmarkov : (M * u) ^ p * P.real {ω | M * u ≤ X ω} ≤ ∫ ω, X ω ^ p ∂P := by
      have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ Real.rpow_nonneg (hX_nn ω) p)
        hX_pow_int ((M * u) ^ p)
      have hset : {ω | (M * u) ^ p ≤ X ω ^ p} = {ω | M * u ≤ X ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        exact Real.rpow_le_rpow_iff (mul_nonneg hM.le hu0) (hX_nn ω) hp0
      rwa [hset] at h
    have hmom_p : ∫ ω, X ω ^ p ∂P ≤
        (Fintype.card d : ℝ) * M ^ p * (Real.exp ((p - 1) * v) - 1) ^ (p / 2) := by
      have h0 : 0 ≤ ∫ ω, X ω ^ p ∂P := integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) p
      have he_ge : 1 ≤ Real.exp ((p - 1) * v) := Real.one_le_exp (mul_nonneg (by linarith) hv.le)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) (hX_bd p hp3) hp0.le
      rw [← Real.rpow_mul h0, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
      refine hpow.trans_eq ?_
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hM.le)
          (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hM.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (sub_nonneg.mpr he_ge), show (1 / 2 : ℝ) * p = p / 2 by ring]
      rcases eq_or_lt_of_le (Nat.cast_nonneg (Fintype.card d) : (0 : ℝ) ≤ _) with h0d | hposd
      · rw [← h0d, Real.zero_rpow (one_div_pos.mpr hp0).ne', Real.zero_rpow hp0.ne']
      · rw [← Real.rpow_mul hposd.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hMu_pos : 0 < (M * u) ^ p := Real.rpow_pos_of_pos (mul_pos hM hu_pos) p
    have hprob_le : P.real {ω | M * u ≤ X ω} ≤
        (Fintype.card d : ℝ) * ((Real.exp (q * v) - 1) ^ (p / 2) / u ^ p) := by
      have hprod_pos : 0 < M ^ p * u ^ p :=
        mul_pos (Real.rpow_pos_of_pos hM p) (Real.rpow_pos_of_pos hu_pos p)
      rw [← mul_le_mul_iff_right₀ hprod_pos]
      refine (le_of_eq (by rw [Real.mul_rpow hM.le hu0])).trans (hmarkov.trans (hmom_p.trans_eq ?_))
      have hq_eq : p - 1 = q := by simp [p]
      rw [hq_eq]
      field_simp [(Real.rpow_pos_of_pos hu_pos p).ne']
    have he_exp_le : (Real.exp (q * v) - 1) ^ (p / 2) / u ^ p ≤ Real.exp (-q / 2) := by
      have hqv_le : q * v ≤ 1 := by
        dsimp only [q]
        have h1 : u ^ 2 / (Real.exp 1 ^ 2 * v) * v = u ^ 2 / Real.exp 1 ^ 2 := by
          field_simp [hv.ne', (Real.exp_pos 1).ne']
        rw [h1, div_le_one (pow_pos (Real.exp_pos 1) 2)]
        exact (sq_le_sq₀ hu0 (Real.exp_pos 1).le).mpr hue
      have hqv_nn : 0 ≤ q * v := mul_nonneg hq_nn hv.le
      have hexp_sub : Real.exp (q * v) - 1 ≤ (Real.exp 1 - 1) * (q * v) := by
        have hconv : ConvexOn ℝ (Set.Icc 0 1) Real.exp :=
          convexOn_exp.subset (subset_univ _) (convex_Icc 0 1)
        have h := hconv.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
          (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) (sub_nonneg.mpr hqv_le) hqv_nn (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at h
        linarith
      have hrat_eq : q * v / u ^ 2 = 1 / Real.exp 1 ^ 2 := by
        dsimp only [q]
        field_simp [hv.ne', hu_pos.ne', (Real.exp_pos 1).ne']
      have hu_p : u ^ p = (u ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0]; congr 1; push_cast; ring
      have hquot : (Real.exp (q * v) - 1) ^ (p / 2) / u ^ p ≤
          ((Real.exp 1 - 1) * (q * v) / u ^ 2) ^ (p / 2) := by
        rw [hu_p, ← Real.div_rpow (sub_nonneg.mpr (Real.one_le_exp hqv_nn)) (sq_nonneg u)]
        exact Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hqv_nn)) (sq_nonneg u))
          (div_le_div_of_nonneg_right hexp_sub (sq_nonneg u)) (by positivity)
      have hsimp : (Real.exp 1 - 1) * (q * v) / u ^ 2 = (Real.exp 1 - 1) / Real.exp 1 ^ 2 := by
        rw [mul_div_assoc, hrat_eq]; ring
      have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hbase_le : (Real.exp 1 - 1) / Real.exp 1 ^ 2 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, div_le_iff₀ (pow_pos he_pos 2)]
        have h1 : Real.exp 1 - 1 ≤ Real.exp 1 := by linarith
        have h2 : Real.exp 1 = (Real.exp 1)⁻¹ * Real.exp 1 ^ 2 := by field_simp [he_pos.ne']
        linarith
      have he1_nn : 0 ≤ (Real.exp 1 - 1) / Real.exp 1 ^ 2 :=
        div_nonneg (by linarith) (sq_nonneg _)
      have hpow_le : ((Real.exp 1 - 1) / Real.exp 1 ^ 2) ^ (p / 2) ≤ (Real.exp (-1)) ^ (p / 2) :=
        Real.rpow_le_rpow he1_nn hbase_le (by positivity)
      have hexp_p : (Real.exp (-1)) ^ (p / 2) = Real.exp (-(p / 2)) := by
        rw [← Real.exp_mul]; ring_nf
      refine hquot.trans ?_
      rw [hsimp]
      refine hpow_le.trans ?_
      rw [hexp_p]
      exact Real.exp_le_exp.mpr (by dsimp only [p]; linarith)
    have hd_le : (Fintype.card d : ℝ) ≤ max (Fintype.card d : ℝ) (Real.exp 1) := le_max_left _ _
    have hexp_neg : Real.exp (-q / 2) = Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * v)) := by
      dsimp only [q]; congr 1; ring
    calc P.real {ω | M * u ≤ X ω}
        ≤ (Fintype.card d : ℝ) * ((Real.exp (q * v) - 1) ^ (p / 2) / u ^ p) := hprob_le
      _ ≤ (Fintype.card d : ℝ) * Real.exp (-q / 2) :=
          mul_le_mul_of_nonneg_left he_exp_le (Nat.cast_nonneg _)
      _ ≤ max (Fintype.card d : ℝ) (Real.exp 1) * Real.exp (-q / 2) :=
          mul_le_mul_of_nonneg_right hd_le (Real.exp_pos _).le
      _ = _ := by rw [hexp_neg]

private lemma half_exp_neg_div_exp_le (L : ℝ) (hL1 : 1 ≤ L) :
    (Real.exp 1 - 1) ^ (L + 1 / 2) / Real.exp (2 * L + 1) ≤ (1 / 2 : ℝ) * Real.exp (-L) := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he1_pos : 0 < Real.exp 1 - 1 := by linarith
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hrat_pos : 0 < (Real.exp 1 - 1) / Real.exp 1 := div_pos he1_pos he_pos
  have hrat_le : (Real.exp 1 - 1) / Real.exp 1 ≤ 1 := (div_le_one he_pos).mpr (by linarith)
  have hthree_halves : (Real.exp 1 - 1) ^ (3 / 2 : ℝ) / Real.exp 1 ^ 2 ≤ 1 / 2 := by
    have h1 : (Real.exp 1 - 1) ^ 3 ≤ (1 / 2 * Real.exp 1 ^ 2) ^ 2 := by nlinarith
    have hsq : (Real.exp 1 - 1) ^ (3 / 2 : ℝ) ≤ 1 / 2 * Real.exp 1 ^ 2 := by
      refine (sq_le_sq₀ (Real.rpow_nonneg he1_pos.le _) (by positivity)).mp ?_
      rw [← Real.rpow_natCast ((Real.exp 1 - 1) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul he1_pos.le,
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      exact h1
    exact (div_le_iff₀ (pow_pos he_pos 2)).mpr hsq
  have hmain : (Real.exp 1 - 1) ^ (L + 1 / 2) / Real.exp (L + 1) ≤ 1 / 2 := by
    calc (Real.exp 1 - 1) ^ (L + 1 / 2) / Real.exp (L + 1)
        = ((Real.exp 1 - 1) / Real.exp 1) ^ (L - 1) *
            ((Real.exp 1 - 1) ^ (3 / 2 : ℝ) / Real.exp 1 ^ 2) := by
          have hexp_L1 : Real.exp (L + 1) = Real.exp 1 ^ (L - 1) * Real.exp 1 ^ 2 := by
            rw [← Real.rpow_natCast (Real.exp 1) 2, ← Real.exp_mul, ← Real.exp_mul, one_mul,
              one_mul, ← Real.exp_add]
            congr 1; push_cast; ring
          have he1_split : (Real.exp 1 - 1) ^ (L + 1 / 2) =
              (Real.exp 1 - 1) ^ (L - 1) * (Real.exp 1 - 1) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add he1_pos]; congr 1; ring
          rw [hexp_L1, he1_split, Real.div_rpow he1_pos.le he_pos.le, div_mul_div_comm]
      _ ≤ 1 * (1 / 2 : ℝ) :=
          mul_le_mul (Real.rpow_le_one hrat_pos.le hrat_le (sub_nonneg.mpr hL1)) hthree_halves
            (by positivity) zero_le_one
      _ = 1 / 2 := one_mul _
  calc (Real.exp 1 - 1) ^ (L + 1 / 2) / Real.exp (2 * L + 1)
      = (Real.exp 1 - 1) ^ (L + 1 / 2) / (Real.exp (L + 1) * Real.exp L) := by
          rw [← Real.exp_add, show L + 1 + L = 2 * L + 1 by ring]
    _ = ((Real.exp 1 - 1) ^ (L + 1 / 2) / Real.exp (L + 1)) * Real.exp (-L) := by
          rw [Real.exp_neg, div_mul_eq_div_div, div_eq_mul_inv]
    _ ≤ (1 / 2 : ℝ) * Real.exp (-L) :=
        mul_le_mul_of_nonneg_right hmain (Real.exp_pos (-L)).le

/-- **Fixed-time sub-Gaussian operator-norm tail inequality** for centered products of independent
random matrices (`u ∈ [0, e]`):
`P.real {ω | (∏ m_i) * u ≤ ‖Z_N - E_N‖} ≤ max(d, e) * exp(-u^2 / (2 e^2 v_N))`. -/
theorem measureReal_norm_reverseProd_sub_ge_le {N : ℕ}
    {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} [DecidableEq d]
    (hY_ind : iIndepFun (m := fun _ : Fin N ↦ inferInstance) (fun i : Fin N ↦ Y i) P)
    (hY_int : ∀ i < N, Integrable (Y i) P)
    (hm_pos : ∀ i < N, 0 < m i) (hσ_nn : ∀ i < N, 0 ≤ σ i)
    (hmean_norm : ∀ i < N, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < N, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i)
    {u : ℝ} (hu0 : 0 ≤ u) (hue : u ≤ Real.exp 1) :
    P.real {ω | (∏ i ∈ Finset.range N, m i) * u ≤
        ‖Matrix.reverseProd (fun i ↦ Y i ω) N -
          Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N‖} ≤
      max (Fintype.card d : ℝ) (Real.exp 1) *
        Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * ∑ i ∈ Finset.range N, (σ i / m i) ^ 2)) := by
  set M_N := ∏ i ∈ Finset.range N, m i
  set v_N := ∑ i ∈ Finset.range N, (σ i / m i) ^ 2
  set E_N := Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N
  set X : Ω → ℝ := fun ω ↦ ‖Matrix.reverseProd (fun i ↦ Y i ω) N - E_N‖
  have hM_pos : 0 < M_N := Finset.prod_pos fun i hi ↦ hm_pos i (Finset.mem_range.mp hi)
  have hv_nn : 0 ≤ v_N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have hσ0 : ∀ i < N, σ i = 0 := fun i hi ↦ by
      have hterm0 : (σ i / m i) ^ 2 = 0 := by
        have hle : (σ i / m i) ^ 2 ≤ ∑ j ∈ Finset.range N, (σ j / m j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (σ j / m j)) (Finset.mem_range.mpr hi)
        have hsq_nn : 0 ≤ (σ i / m i) ^ 2 := sq_nonneg _
        change (σ i / m i) ^ 2 ≤ v_N at hle
        linarith
      exact ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp hterm0)).resolve_right
        (hm_pos i hi).ne')
    have hY_eq_mean : ∀ i < N, Y i =ᵐ[P] fun _ ↦ ∫ ω', Y i ω' ∂P := fun i hi ↦ by
      filter_upwards [hdev_norm i hi] with ω hω
      rw [hσ0 i hi] at hω
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hω)
    have hZ_eq : (fun ω ↦ Matrix.reverseProd (fun i ↦ Y i ω) N) =ᵐ[P] fun _ ↦ E_N :=
      reverseProd_ae_eq hY_eq_mean
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · rw [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      have hmax : (1 : ℝ) ≤ max (Fintype.card d : ℝ) (Real.exp 1) :=
        le_trans (Real.one_le_exp zero_le_one) (le_max_right _ _)
      exact measureReal_le_one.trans hmax
    · have hmeas0 : P {ω | M_N * u ≤ X ω} = 0 := by
        refine measure_mono_null (fun ω (hω : M_N * u ≤ X ω) ↦ ?_) (ae_iff.mp hZ_eq)
        intro hEq
        have hX0 : X ω = 0 := by simp [X, hEq]
        linarith [mul_pos hM_pos hu_pos]
      rw [measureReal_def, hmeas0, ENNReal.toReal_zero]
      positivity
  · exact opt_subgaussian_tail_of_rpow_bound hM_pos hv_pos hu0 hue
      (fun _ ↦ norm_nonneg _)
      (fun p hp ↦ (memLp_and_rpow_integral_schattenNorm_reverseProd_le (by linarith) hY_ind hY_int
        (fun i hi ↦ (hm_pos i hi).le) hσ_nn hmean_norm hdev_norm).2.1.norm)
      (fun p hp ↦ rpow_one_div_integral_norm_reverseProd_sub_le_exp hp hY_ind hY_int
        hm_pos hσ_nn hmean_norm hdev_norm)

/-- Additive-variance specialization (`1 ≤ m_i`, `V_N = ∑ σ_i^2`) of
`measureReal_norm_reverseProd_sub_ge_le`. -/
theorem measureReal_norm_reverseProd_sub_ge_le_of_one_le {N : ℕ}
    {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} [DecidableEq d]
    (hY_ind : iIndepFun (m := fun _ : Fin N ↦ inferInstance) (fun i : Fin N ↦ Y i) P)
    (hY_int : ∀ i < N, Integrable (Y i) P)
    (hm_one : ∀ i < N, 1 ≤ m i) (hσ_nn : ∀ i < N, 0 ≤ σ i)
    (hmean_norm : ∀ i < N, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < N, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i)
    {u : ℝ} (hu0 : 0 ≤ u) (hue : u ≤ Real.exp 1) :
    P.real {ω | (∏ i ∈ Finset.range N, m i) * u ≤
        ‖Matrix.reverseProd (fun i ↦ Y i ω) N -
          Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N‖} ≤
      max (Fintype.card d : ℝ) (Real.exp 1) *
        Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * ∑ i ∈ Finset.range N, σ i ^ 2)) := by
  have hm_pos : ∀ i < N, 0 < m i := fun i hi ↦ zero_lt_one.trans_le (hm_one i hi)
  refine (measureReal_norm_reverseProd_sub_ge_le hY_ind hY_int hm_pos hσ_nn
    hmean_norm hdev_norm hu0 hue).trans ?_
  have hv_le : ∑ i ∈ Finset.range N, (σ i / m i) ^ 2 ≤ ∑ i ∈ Finset.range N, σ i ^ 2 :=
    Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀
      (div_nonneg (hσ_nn i (Finset.mem_range.mp hi)) (hm_pos i (Finset.mem_range.mp hi)).le)
      (div_le_self (hσ_nn i (Finset.mem_range.mp hi)) (hm_one i (Finset.mem_range.mp hi))) 2
  set v1 := ∑ i ∈ Finset.range N, (σ i / m i) ^ 2
  set v2 := ∑ i ∈ Finset.range N, σ i ^ 2
  have hv1_nn : 0 ≤ v1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hv1_nn with hv10 | hv1_pos
  · have hv1_eq0 : v1 = 0 := hv10.symm
    have hσ0 : ∀ i < N, σ i = 0 := fun i hi ↦ by
      have hterm0 : (σ i / m i) ^ 2 = 0 := by
        have hle : (σ i / m i) ^ 2 ≤ ∑ j ∈ Finset.range N, (σ j / m j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (σ j / m j)) (Finset.mem_range.mpr hi)
        have hsq_nn : 0 ≤ (σ i / m i) ^ 2 := sq_nonneg _
        change (σ i / m i) ^ 2 ≤ v1 at hle
        linarith
      exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hterm0)).resolve_right (hm_pos i hi).ne'
    have hV0 : v2 = 0 := by
      dsimp only [v2]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [hσ0 i (Finset.mem_range.mp hi), zero_pow two_ne_zero]
    rw [hv1_eq0, hV0]
  · have hv2_pos : 0 < v2 := hv1_pos.trans_le hv_le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (le_trans (Real.exp_pos 1).le (le_max_right _ _))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
      (mul_le_mul_of_nonneg_left hv_le (by positivity))

/-- Terminal positive-part `L^p` moment bound (`p ≥ 3`) for a submartingale `W` dominated at
horizon `N` by `‖Z_N - E_N‖`. -/
theorem integral_posPart_rpow_le_of_le_norm_reverseProd_sub
    {W : ℕ → Ω → ℝ} {N : ℕ} {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} {p : ℝ}
    [DecidableEq d] (hp : 3 ≤ p)
    (hY_ind : iIndepFun (m := fun _ : Fin N ↦ inferInstance) (fun i : Fin N ↦ Y i) P)
    (hY_int : ∀ i < N, Integrable (Y i) P)
    (hm_pos : ∀ i < N, 0 < m i) (hσ_nn : ∀ i < N, 0 ≤ σ i)
    (hmean_norm : ∀ i < N, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < N, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i)
    (hWN_sm : StronglyMeasurable (W N))
    (hWN_le : ∀ᵐ ω ∂P, W N ω ≤ ‖Matrix.reverseProd (fun i ↦ Y i ω) N -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N‖) :
    MemLp (fun ω ↦ max (W N ω) 0) (ENNReal.ofReal p) P ∧
      (∫ ω, max (W N ω) 0 ^ p ∂P) ^ (1 / p) ≤
        (Fintype.card d : ℝ) ^ (1 / p) * (∏ i ∈ Finset.range N, m i) *
          Real.sqrt (Real.exp ((p - 1) * ∑ i ∈ Finset.range N, (σ i / m i) ^ 2) - 1) := by
  have hp2 : 2 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  set E_N := Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N
  set X : Ω → ℝ := fun ω ↦ ‖Matrix.reverseProd (fun i ↦ Y i ω) N - E_N‖
  have hX_Lp : MemLp X (ENNReal.ofReal p) P :=
    (memLp_and_rpow_integral_schattenNorm_reverseProd_le hp2 hY_ind hY_int
      (fun i hi ↦ (hm_pos i hi).le) hσ_nn hmean_norm hdev_norm).2.1.norm
  have hWN_Lp : MemLp (fun ω ↦ max (W N ω) 0) (ENNReal.ofReal p) P :=
    hX_Lp.mono' (hWN_sm.sup stronglyMeasurable_const).aestronglyMeasurable
      (hWN_le.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ 0)]
        exact max_le hω (norm_nonneg _))
  refine ⟨hWN_Lp, ?_⟩
  have hW_int : Integrable (fun ω ↦ max (W N ω) 0 ^ p) P := by
    simpa only [abs_of_nonneg (le_max_right _ (0 : ℝ))] using
      integrable_rpow_of_memLp_real_tail hp0 hWN_Lp
  have hX_int : Integrable (fun ω ↦ X ω ^ p) P := by
    have h1 := integrable_rpow_of_memLp_real_tail hp0 hX_Lp
    exact h1.congr (ae_of_all P fun ω ↦ by
      dsimp only; rw [abs_of_nonneg (norm_nonneg _)])
  have hmono : ∫ ω, max (W N ω) 0 ^ p ∂P ≤ ∫ ω, X ω ^ p ∂P := by
    refine integral_mono_ae hW_int hX_int (hWN_le.mono fun ω hω ↦ ?_)
    exact Real.rpow_le_rpow (le_max_right _ 0) (max_le hω (norm_nonneg _)) hp0.le
  refine (Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ 0) p) hmono (by positivity)).trans ?_
  exact rpow_one_div_integral_norm_reverseProd_sub_le_exp hp hY_ind hY_int
    hm_pos hσ_nn hmean_norm hdev_norm

/-- **General Doob submartingale maximal moment tail bound** (`p ≥ 3`) for a submartingale `W`
dominated at horizon `N` by `‖Z_N - E_N‖`. -/
theorem measureReal_exists_le_ge_le_of_submartingale_le_norm_reverseProd_sub
    {ℱ : Filtration ℕ m₀} {W : ℕ → Ω → ℝ} (hW : Submartingale W ℱ P)
    {N : ℕ} {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} {p : ℝ} [DecidableEq d]
    (hp : 3 ≤ p)
    (hY_ind : iIndepFun (m := fun _ : Fin N ↦ inferInstance) (fun i : Fin N ↦ Y i) P)
    (hY_int : ∀ i < N, Integrable (Y i) P)
    (hm_pos : ∀ i < N, 0 < m i) (hσ_nn : ∀ i < N, 0 ≤ σ i)
    (hmean_norm : ∀ i < N, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < N, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i)
    (hWN_le : ∀ᵐ ω ∂P, W N ω ≤ ‖Matrix.reverseProd (fun i ↦ Y i ω) N -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N‖)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∃ k ≤ N, t ≤ W k ω} ≤
      ((Fintype.card d : ℝ) ^ (1 / p) * (∏ i ∈ Finset.range N, m i) *
        Real.sqrt (Real.exp ((p - 1) * ∑ i ∈ Finset.range N, (σ i / m i) ^ 2) - 1) / t) ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨hWN_Lp, hmom⟩ := integral_posPart_rpow_le_of_le_norm_reverseProd_sub hp
    hY_ind hY_int hm_pos hσ_nn hmean_norm hdev_norm
    ((hW.stronglyMeasurable N).mono (ℱ.le N)) hWN_le
  have hdoob := hW.mul_measureReal_exists_le_ge_le_integral_posPart_rpow hp1 hWN_Lp ht
  have hmom_p : ∫ ω, max (W N ω) 0 ^ p ∂P ≤
      ((Fintype.card d : ℝ) ^ (1 / p) * (∏ i ∈ Finset.range N, m i) *
        Real.sqrt (Real.exp ((p - 1) * ∑ i ∈ Finset.range N, (σ i / m i) ^ 2) - 1)) ^ p := by
    have h0 : 0 ≤ ∫ ω, max (W N ω) 0 ^ p ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ 0) p
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hmom hp0.le
    rwa [← Real.rpow_mul h0, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hnum_nn : 0 ≤ (Fintype.card d : ℝ) ^ (1 / p) * (∏ i ∈ Finset.range N, m i) *
      Real.sqrt (Real.exp ((p - 1) * ∑ i ∈ Finset.range N, (σ i / m i) ^ 2) - 1) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.prod_nonneg fun i hi ↦ (hm_pos i (Finset.mem_range.mp hi)).le))
      (Real.sqrt_nonneg _)
  rw [← mul_le_mul_iff_right₀ htp_pos]
  refine hdoob.trans (hmom_p.trans_eq ?_)
  rw [Real.div_rpow hnum_nn ht.le]
  field_simp [htp_pos.ne']

/-- **Sub-Gaussian Doob submartingale maximal tail bound** (`u ∈ [0, e]`, positive variance
`v_N > 0`):
`P.real {ω | ∃ k ≤ N, (∏ m_i) * u ≤ W k ω} ≤ max(d, e) * exp(-u^2 / (2 e^2 v_N))`. -/
theorem measureReal_exists_le_sqrt_ge_le_of_pos {ℱ : Filtration ℕ m₀} {W : ℕ → Ω → ℝ}
    (hW : Submartingale W ℱ P) {N : ℕ} {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} [DecidableEq d]
    (hY_ind : iIndepFun (m := fun _ : Fin N ↦ inferInstance) (fun i : Fin N ↦ Y i) P)
    (hY_int : ∀ i < N, Integrable (Y i) P)
    (hm_pos : ∀ i < N, 0 < m i) (hσ_nn : ∀ i < N, 0 ≤ σ i)
    (hmean_norm : ∀ i < N, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < N, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i)
    (hWN_le : ∀ᵐ ω ∂P, W N ω ≤ ‖Matrix.reverseProd (fun i ↦ Y i ω) N -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N‖)
    {u : ℝ} (hu0 : 0 ≤ u) (hue : u ≤ Real.exp 1)
    (hv_pos : 0 < ∑ i ∈ Finset.range N, (σ i / m i) ^ 2) :
    P.real {ω | ∃ k ≤ N, (∏ i ∈ Finset.range N, m i) * u ≤ W k ω} ≤
      max (Fintype.card d : ℝ) (Real.exp 1) *
        Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * ∑ i ∈ Finset.range N, (σ i / m i) ^ 2)) := by
  classical
  set M_N := ∏ i ∈ Finset.range N, m i
  set v_N := ∑ i ∈ Finset.range N, (σ i / m i) ^ 2
  have hM_pos : 0 < M_N := Finset.prod_pos fun i hi ↦ hm_pos i (Finset.mem_range.mp hi)
  set X : Ω → ℝ := fun ω ↦ ‖Matrix.reverseProd (fun i ↦ Y i ω) N -
    Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N‖
  have hX_Lp : ∀ p : ℝ, 3 ≤ p → MemLp X (ENNReal.ofReal p) P := fun p hp ↦
    (memLp_and_rpow_integral_schattenNorm_reverseProd_le (by linarith) hY_ind hY_int
      (fun i hi ↦ (hm_pos i hi).le) hσ_nn hmean_norm hdev_norm).2.1.norm
  have hX_bd : ∀ p : ℝ, 3 ≤ p →
      (∫ ω, X ω ^ p ∂P) ^ (1 / p) ≤
        (Fintype.card d : ℝ) ^ (1 / p) * M_N * Real.sqrt (Real.exp ((p - 1) * v_N) - 1) :=
    fun p hp ↦ rpow_one_div_integral_norm_reverseProd_sub_le_exp hp hY_ind hY_int
      hm_pos hσ_nn hmean_norm hdev_norm
  rcases le_or_gt (u ^ 2 / (2 * Real.exp 1 ^ 2 * v_N)) 1 with harg_le | harg_gt
  · have h_rhs_ge1 : 1 ≤ max (Fintype.card d : ℝ) (Real.exp 1) *
        Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * v_N)) := by
      have he_le : Real.exp 1 ≤ max (Fintype.card d : ℝ) (Real.exp 1) := le_max_right _ _
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * v_N)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div]
        linarith
      have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc 1 = Real.exp 1 * Real.exp (-1) := hprod.symm
        _ ≤ max (Fintype.card d : ℝ) (Real.exp 1) *
              Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * v_N)) :=
            mul_le_mul he_le hexp_ge (Real.exp_pos _).le (le_trans (Real.exp_pos 1).le he_le)
    exact measureReal_le_one.trans h_rhs_ge1
  · have hu_pos : 0 < u := by
      by_contra hle; push Not at hle
      have hu0' : u = 0 := le_antisymm hle hu0
      rw [hu0', zero_pow two_ne_zero, zero_div] at harg_gt; linarith
    set q : ℝ := u ^ 2 / (Real.exp 1 ^ 2 * v_N)
    set p : ℝ := q + 1
    have hq_gt2 : 2 < q := by
      dsimp only [q]
      have h2 : u ^ 2 / (Real.exp 1 ^ 2 * v_N) = 2 * (u ^ 2 / (2 * Real.exp 1 ^ 2 * v_N)) := by
        ring
      linarith
    have hp3 : 3 ≤ p := by dsimp only [p]; linarith
    have hp0 : 0 < p := by linarith
    have ht_pos : 0 < M_N * u := mul_pos hM_pos hu_pos
    have hdoob := measureReal_exists_le_ge_le_of_submartingale_le_norm_reverseProd_sub
      hW hp3 hY_ind hY_int hm_pos hσ_nn hmean_norm hdev_norm hWN_le ht_pos
    refine hdoob.trans ?_
    have hpow_eq : ((Fintype.card d : ℝ) ^ (1 / p) * M_N *
          Real.sqrt (Real.exp ((p - 1) * v_N) - 1) / (M_N * u)) ^ p =
        (Fintype.card d : ℝ) * ((Real.exp (q * v_N) - 1) ^ (p / 2) / u ^ p) := by
      have he_ge : 1 ≤ Real.exp (q * v_N) := Real.one_le_exp (by positivity)
      have hsub_eq : p - 1 = q := by simp [p]
      rw [hsub_eq, mul_assoc ((Fintype.card d : ℝ) ^ (1 / p)),
        show (Fintype.card d : ℝ) ^ (1 / p) * (M_N * Real.sqrt (Real.exp (q * v_N) - 1)) /
          (M_N * u) = (Fintype.card d : ℝ) ^ (1 / p) *
            (Real.sqrt (Real.exp (q * v_N) - 1) / u) by
          field_simp [hM_pos.ne', hu_pos.ne'],
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity),
        Real.div_rpow (Real.sqrt_nonneg _) hu0, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (sub_nonneg.mpr he_ge), show (1 / 2 : ℝ) * p = p / 2 by ring]
      rcases eq_or_lt_of_le (Nat.cast_nonneg (Fintype.card d) : (0 : ℝ) ≤ _) with h0d | hposd
      · rw [← h0d, Real.zero_rpow (one_div_pos.mpr hp0).ne', Real.zero_rpow hp0.ne']
      · rw [← Real.rpow_mul hposd.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [hpow_eq]
    have hqv_le : q * v_N ≤ 1 := by
      dsimp only [q]
      have h1 : u ^ 2 / (Real.exp 1 ^ 2 * v_N) * v_N = u ^ 2 / Real.exp 1 ^ 2 := by
        field_simp [hv_pos.ne', (Real.exp_pos 1).ne']
      rw [h1, div_le_one (pow_pos (Real.exp_pos 1) 2)]
      exact (sq_le_sq₀ hu0 (Real.exp_pos 1).le).mpr hue
    have hqv_nn : 0 ≤ q * v_N := by positivity
    have hexp_sub : Real.exp (q * v_N) - 1 ≤ (Real.exp 1 - 1) * (q * v_N) := by
      have hconv : ConvexOn ℝ (Set.Icc 0 1) Real.exp :=
        convexOn_exp.subset (subset_univ _) (convex_Icc 0 1)
      have h := hconv.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) (sub_nonneg.mpr hqv_le) hqv_nn (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at h
      linarith
    have hrat_eq : q * v_N / u ^ 2 = 1 / Real.exp 1 ^ 2 := by
      dsimp only [q]; field_simp [hv_pos.ne', hu_pos.ne', (Real.exp_pos 1).ne']
    have hu_p : u ^ p = (u ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0]; congr 1; push_cast; ring
    have hquot : (Real.exp (q * v_N) - 1) ^ (p / 2) / u ^ p ≤
        ((Real.exp 1 - 1) / Real.exp 1 ^ 2) ^ (p / 2) := by
      rw [hu_p, ← Real.div_rpow (sub_nonneg.mpr (Real.one_le_exp hqv_nn)) (sq_nonneg u)]
      refine Real.rpow_le_rpow
        (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hqv_nn)) (sq_nonneg u)) ?_ (by positivity)
      calc (Real.exp (q * v_N) - 1) / u ^ 2
          ≤ (Real.exp 1 - 1) * (q * v_N) / u ^ 2 :=
            div_le_div_of_nonneg_right hexp_sub (sq_nonneg u)
        _ = (Real.exp 1 - 1) * (q * v_N / u ^ 2) := by ring
        _ = (Real.exp 1 - 1) / Real.exp 1 ^ 2 := by rw [hrat_eq]; ring
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hbase_le : (Real.exp 1 - 1) / Real.exp 1 ^ 2 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, div_le_iff₀ (pow_pos he_pos 2)]
      have h1 : Real.exp 1 - 1 ≤ Real.exp 1 := by linarith
      have h2 : Real.exp 1 = (Real.exp 1)⁻¹ * Real.exp 1 ^ 2 := by field_simp [he_pos.ne']
      linarith
    have hexp_le : (Real.exp (q * v_N) - 1) ^ (p / 2) / u ^ p ≤
        Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * v_N)) := by
      refine hquot.trans ?_
      refine (Real.rpow_le_rpow
        (div_nonneg (by linarith [Real.one_le_exp zero_le_one]) (sq_nonneg _))
        hbase_le (by positivity)).trans ?_
      rw [← Real.exp_mul, show -1 * (p / 2) = -(p / 2) by ring]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div]
      have h2 : q / 2 = u ^ 2 / (2 * Real.exp 1 ^ 2 * v_N) := by dsimp only [q]; ring
      dsimp only [p]
      linarith
    calc (Fintype.card d : ℝ) * ((Real.exp (q * v_N) - 1) ^ (p / 2) / u ^ p)
        ≤ (Fintype.card d : ℝ) * Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * v_N)) :=
          mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
      _ ≤ max (Fintype.card d : ℝ) (Real.exp 1) *
            Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * v_N)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- **Half-exponential Doob submartingale maximal quantile bound** (strict threshold `>`,
covering `v_N ≥ 0` uniformly): under `1 ≤ L` and `2 v_N L ≤ 1`,
`P.real {ω | ∃ k ≤ N, e * (∏ m_i) * √(2 v_N L) < W k ω} ≤ (1 / 2) * max(d, e) * exp(-L)`. -/
theorem measureReal_exists_le_sqrt_gt_le_half_exp_neg {ℱ : Filtration ℕ m₀} {W : ℕ → Ω → ℝ}
    (hW : Submartingale W ℱ P) {N : ℕ} {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} [DecidableEq d]
    (hY_ind : iIndepFun (m := fun _ : Fin N ↦ inferInstance) (fun i : Fin N ↦ Y i) P)
    (hY_int : ∀ i < N, Integrable (Y i) P)
    (hm_pos : ∀ i < N, 0 < m i) (hσ_nn : ∀ i < N, 0 ≤ σ i)
    (hmean_norm : ∀ i < N, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < N, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i)
    (hWN_le : ∀ᵐ ω ∂P, W N ω ≤ ‖Matrix.reverseProd (fun i ↦ Y i ω) N -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N‖)
    {L : ℝ} (hL1 : 1 ≤ L) (hLv : 2 * (∑ i ∈ Finset.range N, (σ i / m i) ^ 2) * L ≤ 1) :
    P.real {ω | ∃ k ≤ N, Real.exp 1 * (∏ i ∈ Finset.range N, m i) *
        Real.sqrt (2 * (∑ i ∈ Finset.range N, (σ i / m i) ^ 2) * L) < W k ω} ≤
      (1 / 2 : ℝ) * max (Fintype.card d : ℝ) (Real.exp 1) * Real.exp (-L) := by
  set M_N := ∏ i ∈ Finset.range N, m i
  set v_N := ∑ i ∈ Finset.range N, (σ i / m i) ^ 2
  set E_N := Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N
  have hv_nn : 0 ≤ v_N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have hσ0 : ∀ i < N, σ i = 0 := fun i hi ↦ by
      have hterm0 : (σ i / m i) ^ 2 = 0 := by
        have hle : (σ i / m i) ^ 2 ≤ ∑ j ∈ Finset.range N, (σ j / m j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (σ j / m j)) (Finset.mem_range.mpr hi)
        have hsq_nn : 0 ≤ (σ i / m i) ^ 2 := sq_nonneg _
        change (σ i / m i) ^ 2 ≤ v_N at hle
        linarith
      exact ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp hterm0)).resolve_right
        (hm_pos i hi).ne')
    have hY_eq_mean : ∀ i < N, Y i =ᵐ[P] fun _ ↦ ∫ ω', Y i ω' ∂P := fun i hi ↦ by
      filter_upwards [hdev_norm i hi] with ω hω
      rw [hσ0 i hi] at hω; exact sub_eq_zero.mp (norm_le_zero_iff.mp hω)
    have hZ_eq : (fun ω ↦ Matrix.reverseProd (fun i ↦ Y i ω) N) =ᵐ[P] fun _ ↦ E_N :=
      reverseProd_ae_eq hY_eq_mean
    have hWN_nonpos : ∀ᵐ ω ∂P, W N ω ≤ 0 := hWN_le.mp (hZ_eq.mono fun ω hZ hle ↦ by
      change Matrix.reverseProd (fun i ↦ Y i ω) N = E_N at hZ
      have h0 : ‖Matrix.reverseProd (fun i ↦ Y i ω) N - E_N‖ = 0 := by rw [hZ, sub_self, norm_zero]
      linarith)
    have hWk_nonpos : ∀ k ≤ N, ∀ᵐ ω ∂P, W k ω ≤ 0 := fun k hk ↦ by
      have hce_le : W k ≤ᵐ[P] P[W N | ℱ k] := hW.ae_le_condExp hk
      have hce0 : P[W N | ℱ k] ≤ᵐ[P] 0 :=
        (condExp_mono (hW.integrable N) (integrable_zero _ _ _) hWN_nonpos).trans
          (EventuallyEq.le (EventuallyEq.of_eq condExp_zero))
      exact hce_le.trans hce0
    have hall : ∀ᵐ ω ∂P, ∀ k ≤ N, W k ω ≤ 0 := by
      have hfin : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (N + 1), W k ω ≤ 0 :=
        (ae_ball_iff (Finset.range (N + 1)).countable_toSet).mpr fun k hk ↦
          hWk_nonpos k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      exact hfin.mono fun ω hω k hk ↦ hω k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hmeas0 : P {ω | ∃ k ≤ N, Real.exp 1 * M_N * Real.sqrt (2 * v_N * L) < W k ω} = 0 := by
      refine measure_mono_null (fun ω ⟨k, hk, hgt⟩ ↦ ?_) (ae_iff.mp hall)
      intro hle_all
      have hsqrt0 : Real.sqrt (2 * v_N * L) = 0 := by rw [← hv0]; simp
      rw [hsqrt0, mul_zero] at hgt
      linarith [hle_all k hk]
    rw [measureReal_def, hmeas0, ENNReal.toReal_zero]
    positivity
  · set p : ℝ := 2 * L + 1
    have hp3 : 3 ≤ p := by dsimp only [p]; linarith
    have hp0 : 0 < p := by linarith
    set t : ℝ := Real.exp 1 * M_N * Real.sqrt (2 * v_N * L)
    have ht_pos : 0 < t := by
      have hM_pos : 0 < M_N := Finset.prod_pos fun i hi ↦ hm_pos i (Finset.mem_range.mp hi)
      positivity
    have hsub : {ω | ∃ k ≤ N, t < W k ω} ⊆ {ω | ∃ k ≤ N, t ≤ W k ω} :=
      fun _ ⟨k, hk, hlt⟩ ↦ ⟨k, hk, hlt.le⟩
    refine (measureReal_mono hsub).trans ?_
    have hM_pos : 0 < M_N := Finset.prod_pos fun i hi ↦ hm_pos i (Finset.mem_range.mp hi)
    have hdoob := measureReal_exists_le_ge_le_of_submartingale_le_norm_reverseProd_sub
      hW hp3 hY_ind hY_int hm_pos hσ_nn hmean_norm hdev_norm hWN_le ht_pos
    refine hdoob.trans ?_
    have hp_sub : (p - 1) * v_N = 2 * v_N * L := by dsimp only [p]; ring
    have h2vL_pos : 0 < 2 * v_N * L := by positivity
    have he_ge : 1 ≤ Real.exp (2 * v_N * L) := Real.one_le_exp h2vL_pos.le
    have hpow_eq : ((Fintype.card d : ℝ) ^ (1 / p) * M_N *
          Real.sqrt (Real.exp ((p - 1) * v_N) - 1) / t) ^ p =
        (Fintype.card d : ℝ) * ((Real.exp (2 * v_N * L) - 1) ^ (L + 1 / 2) /
          (Real.exp (2 * L + 1) * (2 * v_N * L) ^ (L + 1 / 2))) := by
      have htp_eq : t ^ p = M_N ^ p * Real.exp (2 * L + 1) * (2 * v_N * L) ^ (L + 1 / 2) := by
        dsimp only [t]
        rw [Real.mul_rpow (mul_nonneg (Real.exp_pos 1).le hM_pos.le) (Real.sqrt_nonneg _),
          Real.mul_rpow (Real.exp_pos 1).le hM_pos.le, ← Real.exp_mul, one_mul, Real.sqrt_eq_rpow,
          ← Real.rpow_mul h2vL_pos.le,
          show (1 / 2 : ℝ) * p = L + 1 / 2 by dsimp only [p]; ring,
          show p = 2 * L + 1 from rfl]
        ring
      rw [Real.div_rpow (by positivity) ht_pos.le, htp_eq,
        Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hM_pos.le)
          (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hM_pos.le,
        Real.sqrt_eq_rpow, hp_sub, ← Real.rpow_mul (sub_nonneg.mpr he_ge),
        show (1 / 2 : ℝ) * p = L + 1 / 2 by dsimp only [p]; ring]
      have hcard_eq : ((Fintype.card d : ℝ) ^ (1 / p)) ^ p = (Fintype.card d : ℝ) := by
        rcases eq_or_lt_of_le (Nat.cast_nonneg (Fintype.card d) : (0 : ℝ) ≤ _) with h0d | hposd
        · rw [← h0d, Real.zero_rpow (one_div_pos.mpr hp0).ne', Real.zero_rpow hp0.ne']
        · rw [← Real.rpow_mul hposd.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [hcard_eq]
      field_simp [hM_pos.ne', (Real.exp_pos (2 * L + 1)).ne',
        (Real.rpow_pos_of_pos h2vL_pos (L + 1 / 2)).ne']
    rw [hpow_eq]
    have hexp_sub : Real.exp (2 * v_N * L) - 1 ≤ (Real.exp 1 - 1) * (2 * v_N * L) := by
      have hconv : ConvexOn ℝ (Set.Icc 0 1) Real.exp :=
        convexOn_exp.subset (subset_univ _) (convex_Icc 0 1)
      have h := hconv.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) (sub_nonneg.mpr hLv) h2vL_pos.le (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at h
      linarith
    have he1_nn : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    have hquot : (Real.exp (2 * v_N * L) - 1) ^ (L + 1 / 2) /
          (Real.exp (2 * L + 1) * (2 * v_N * L) ^ (L + 1 / 2)) ≤
        (Real.exp 1 - 1) ^ (L + 1 / 2) / Real.exp (2 * L + 1) := by
      have hpow_mono : (Real.exp (2 * v_N * L) - 1) ^ (L + 1 / 2) ≤
          (Real.exp 1 - 1) ^ (L + 1 / 2) * (2 * v_N * L) ^ (L + 1 / 2) := by
        rw [← Real.mul_rpow he1_nn h2vL_pos.le]
        exact Real.rpow_le_rpow (sub_nonneg.mpr he_ge) hexp_sub (by positivity)
      rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
      nlinarith [(Real.exp_pos (2 * L + 1)).le]
    have hnum := half_exp_neg_div_exp_le L hL1
    calc (Fintype.card d : ℝ) * ((Real.exp (2 * v_N * L) - 1) ^ (L + 1 / 2) /
            (Real.exp (2 * L + 1) * (2 * v_N * L) ^ (L + 1 / 2)))
        ≤ (Fintype.card d : ℝ) * ((1 / 2 : ℝ) * Real.exp (-L)) :=
          mul_le_mul_of_nonneg_left (hquot.trans hnum) (Nat.cast_nonneg _)
      _ = (1 / 2 : ℝ) * (Fintype.card d : ℝ) * Real.exp (-L) := by ring
      _ ≤ (1 / 2 : ℝ) * max (Fintype.card d : ℝ) (Real.exp 1) * Real.exp (-L) := by
          gcongr; exact le_max_left _ _

/-- **Uniform half-exponential Doob submartingale maximal bound** at the threshold
`e * (∏ m_i)`: under `1 ≤ L` and `2 v_N L ≤ 1`,
`P.real {ω | ∃ k ≤ N, e * (∏ m_i) ≤ W k ω} ≤ (1 / 2) * max(d, e) * exp(-L)`. -/
theorem measureReal_exists_le_exp_mul_ge_le_half_exp_neg {ℱ : Filtration ℕ m₀} {W : ℕ → Ω → ℝ}
    (hW : Submartingale W ℱ P) {N : ℕ} {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} [DecidableEq d]
    (hY_ind : iIndepFun (m := fun _ : Fin N ↦ inferInstance) (fun i : Fin N ↦ Y i) P)
    (hY_int : ∀ i < N, Integrable (Y i) P)
    (hm_pos : ∀ i < N, 0 < m i) (hσ_nn : ∀ i < N, 0 ≤ σ i)
    (hmean_norm : ∀ i < N, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < N, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i)
    (hWN_le : ∀ᵐ ω ∂P, W N ω ≤ ‖Matrix.reverseProd (fun i ↦ Y i ω) N -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N‖)
    {L : ℝ} (hL1 : 1 ≤ L) (hLv : 2 * (∑ i ∈ Finset.range N, (σ i / m i) ^ 2) * L ≤ 1) :
    P.real {ω | ∃ k ≤ N, Real.exp 1 * (∏ i ∈ Finset.range N, m i) ≤ W k ω} ≤
      (1 / 2 : ℝ) * max (Fintype.card d : ℝ) (Real.exp 1) * Real.exp (-L) := by
  set M_N := ∏ i ∈ Finset.range N, m i
  set v_N := ∑ i ∈ Finset.range N, (σ i / m i) ^ 2
  set p : ℝ := 2 * L + 1
  have hp3 : 3 ≤ p := by dsimp only [p]; linarith
  have hp0 : 0 < p := by linarith
  have hM_pos : 0 < M_N := Finset.prod_pos fun i hi ↦ hm_pos i (Finset.mem_range.mp hi)
  set t : ℝ := Real.exp 1 * M_N
  have ht_pos : 0 < t := mul_pos (Real.exp_pos 1) hM_pos
  have hdoob := measureReal_exists_le_ge_le_of_submartingale_le_norm_reverseProd_sub
    hW hp3 hY_ind hY_int hm_pos hσ_nn hmean_norm hdev_norm hWN_le ht_pos
  refine hdoob.trans ?_
  have hp_sub : (p - 1) * v_N = 2 * v_N * L := by dsimp only [p]; ring
  have hv_nn : 0 ≤ v_N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2vL_nn : 0 ≤ 2 * v_N * L := by positivity
  have he_ge : 1 ≤ Real.exp (2 * v_N * L) := Real.one_le_exp h2vL_nn
  have hpow_eq : ((Fintype.card d : ℝ) ^ (1 / p) * M_N *
        Real.sqrt (Real.exp ((p - 1) * v_N) - 1) / t) ^ p =
      (Fintype.card d : ℝ) * ((Real.exp (2 * v_N * L) - 1) ^ (L + 1 / 2) /
        Real.exp (2 * L + 1)) := by
    have htp_eq : t ^ p = M_N ^ p * Real.exp (2 * L + 1) := by
      dsimp only [t]
      rw [Real.mul_rpow (Real.exp_pos 1).le hM_pos.le, ← Real.exp_mul, one_mul,
        show p = 2 * L + 1 from rfl]
      ring
    rw [Real.div_rpow (by positivity) ht_pos.le, htp_eq,
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hM_pos.le)
        (Real.sqrt_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hM_pos.le,
      Real.sqrt_eq_rpow, hp_sub, ← Real.rpow_mul (sub_nonneg.mpr he_ge),
      show (1 / 2 : ℝ) * p = L + 1 / 2 by dsimp only [p]; ring]
    have hcard_eq : ((Fintype.card d : ℝ) ^ (1 / p)) ^ p = (Fintype.card d : ℝ) := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (Fintype.card d) : (0 : ℝ) ≤ _) with h0d | hposd
      · rw [← h0d, Real.zero_rpow (one_div_pos.mpr hp0).ne', Real.zero_rpow hp0.ne']
      · rw [← Real.rpow_mul hposd.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [hcard_eq]
    field_simp [hM_pos.ne', (Real.exp_pos (2 * L + 1)).ne']
  rw [hpow_eq]
  have hexp_le : Real.exp (2 * v_N * L) - 1 ≤ Real.exp 1 - 1 := by
    linarith [Real.exp_le_exp.mpr hLv]
  have hquot : (Real.exp (2 * v_N * L) - 1) ^ (L + 1 / 2) / Real.exp (2 * L + 1) ≤
      (Real.exp 1 - 1) ^ (L + 1 / 2) / Real.exp (2 * L + 1) :=
    div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.mpr he_ge) hexp_le (by positivity))
      (Real.exp_pos _).le
  have hnum := half_exp_neg_div_exp_le L hL1
  calc (Fintype.card d : ℝ) *
          ((Real.exp (2 * v_N * L) - 1) ^ (L + 1 / 2) / Real.exp (2 * L + 1))
      ≤ (Fintype.card d : ℝ) * ((1 / 2 : ℝ) * Real.exp (-L)) :=
        mul_le_mul_of_nonneg_left (hquot.trans hnum) (Nat.cast_nonneg _)
    _ = (1 / 2 : ℝ) * (Fintype.card d : ℝ) * Real.exp (-L) := by ring
    _ ≤ (1 / 2 : ℝ) * max (Fintype.card d : ℝ) (Real.exp 1) * Real.exp (-L) := by
        gcongr; exact le_max_left _ _

/-- **Strict `δ / 2` maximal quantile bound** at threshold
`e * (∏ m_i) * √(2 v_N log(max(d, e) / δ))`. -/
theorem measureReal_exists_le_sqrt_gt_le_half_delta {ℱ : Filtration ℕ m₀} {W : ℕ → Ω → ℝ}
    (hW : Submartingale W ℱ P) {N : ℕ} {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} [DecidableEq d]
    (hY_ind : iIndepFun (m := fun _ : Fin N ↦ inferInstance) (fun i : Fin N ↦ Y i) P)
    (hY_int : ∀ i < N, Integrable (Y i) P)
    (hm_pos : ∀ i < N, 0 < m i) (hσ_nn : ∀ i < N, 0 ≤ σ i)
    (hmean_norm : ∀ i < N, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < N, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i)
    (hWN_le : ∀ᵐ ω ∂P, W N ω ≤ ‖Matrix.reverseProd (fun i ↦ Y i ω) N -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N‖)
    {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hLv : (2 * ∑ i ∈ Finset.range N, (σ i / m i) ^ 2) *
      Real.log (max (Fintype.card d : ℝ) (Real.exp 1) / δ) ≤ 1) :
    P.real {ω | ∃ k ≤ N, Real.exp 1 * (∏ i ∈ Finset.range N, m i) *
        Real.sqrt (2 * (∑ i ∈ Finset.range N, (σ i / m i) ^ 2) *
          Real.log (max (Fintype.card d : ℝ) (Real.exp 1) / δ)) < W k ω} ≤ δ / 2 := by
  set D_max := max (Fintype.card d : ℝ) (Real.exp 1)
  have hD_ge_e : Real.exp 1 ≤ D_max := le_max_right _ _
  have hD_pos : 0 < D_max := (Real.exp_pos 1).trans_le hD_ge_e
  have hrat_ge_e : Real.exp 1 ≤ D_max / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith [Real.exp_pos 1]
  have hL1 : 1 ≤ Real.log (D_max / δ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hrat_ge_e
  have hLv' : 2 * (∑ i ∈ Finset.range N, (σ i / m i) ^ 2) * Real.log (D_max / δ) ≤ 1 := by
    simpa only [mul_assoc] using hLv
  refine (measureReal_exists_le_sqrt_gt_le_half_exp_neg hW hY_ind hY_int hm_pos hσ_nn
    hmean_norm hdev_norm hWN_le hL1 hLv').trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (div_pos hD_pos hδ0), inv_div]
  change (1 / 2 : ℝ) * D_max * (δ / D_max) = δ / 2
  field_simp [hD_pos.ne']

/-- **Uniform `δ / 2` maximal quantile bound** at threshold `e * (∏ m_i)`. -/
theorem measureReal_exists_le_exp_mul_ge_le_half_delta {ℱ : Filtration ℕ m₀} {W : ℕ → Ω → ℝ}
    (hW : Submartingale W ℱ P) {N : ℕ} {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} [DecidableEq d]
    (hY_ind : iIndepFun (m := fun _ : Fin N ↦ inferInstance) (fun i : Fin N ↦ Y i) P)
    (hY_int : ∀ i < N, Integrable (Y i) P)
    (hm_pos : ∀ i < N, 0 < m i) (hσ_nn : ∀ i < N, 0 ≤ σ i)
    (hmean_norm : ∀ i < N, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < N, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i)
    (hWN_le : ∀ᵐ ω ∂P, W N ω ≤ ‖Matrix.reverseProd (fun i ↦ Y i ω) N -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) N‖)
    {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hLv : (2 * ∑ i ∈ Finset.range N, (σ i / m i) ^ 2) *
      Real.log (max (Fintype.card d : ℝ) (Real.exp 1) / δ) ≤ 1) :
    P.real {ω | ∃ k ≤ N, Real.exp 1 * (∏ i ∈ Finset.range N, m i) ≤ W k ω} ≤ δ / 2 := by
  set D_max := max (Fintype.card d : ℝ) (Real.exp 1)
  have hD_ge_e : Real.exp 1 ≤ D_max := le_max_right _ _
  have hD_pos : 0 < D_max := (Real.exp_pos 1).trans_le hD_ge_e
  have hrat_ge_e : Real.exp 1 ≤ D_max / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith [Real.exp_pos 1]
  have hL1 : 1 ≤ Real.log (D_max / δ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hrat_ge_e
  have hLv' : 2 * (∑ i ∈ Finset.range N, (σ i / m i) ^ 2) * Real.log (D_max / δ) ≤ 1 := by
    simpa only [mul_assoc] using hLv
  refine (measureReal_exists_le_exp_mul_ge_le_half_exp_neg hW hY_ind hY_int hm_pos hσ_nn
    hmean_norm hdev_norm hWN_le hL1 hLv').trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (div_pos hD_pos hδ0), inv_div]
  change (1 / 2 : ℝ) * D_max * (δ / D_max) = δ / 2
  field_simp [hD_pos.ne']

end RandomMatrixProductTails

section Witnesses

private def rademacherSign (b : Fin 2) : ℝ := if b = 0 then -1 else 1

private lemma norm_single_fin2_le_one (i j : Fin 2) :
    ‖Matrix.single i j (1 : ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.single_apply] <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Concrete non-commuting `2 × 2` Rademacher shear-product witness on `Fin 2 → Fin 2`
instantiating `integral_reverseProd_eq`, `rpow_integral_schattenNorm_reverseProd_sub_le`, and
`measureReal_norm_reverseProd_sub_ge_le`. -/
theorem exists_nontrivial_reverseProd_concentration_fin_two :
    ∃ (P : Measure (Fin 2 → Fin 2)) (_ : IsProbabilityMeasure P)
      (Y : ℕ → (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      iIndepFun (m := fun _ : Fin 2 ↦ inferInstance) (fun i : Fin 2 ↦ Y i) P ∧
      (∀ i < 2, ∫ ω, Y i ω ∂P = 1) ∧
      (∀ ω, Y 1 ω * Y 0 ω ≠ Y 0 ω * Y 1 ω) ∧
      (∫ ω, Matrix.reverseProd (fun i ↦ Y i ω) 2 ∂P) = 1 ∧
      (∫ ω, Matrix.schattenNorm 3
          (Matrix.reverseProd (fun i ↦ Y i ω) 2 - 1) ^ (3 : ℝ) ∂P) ^ ((2 : ℝ) / 3) ≤
        (2 : ℝ) ^ ((2 : ℝ) / 3) * (17 / 64 : ℝ) ∧
      P.real {ω | (1 : ℝ) ≤ ‖Matrix.reverseProd (fun i ↦ Y i ω) 2 - 1‖} ≤
        Real.exp 1 * Real.exp (-4 / Real.exp 1 ^ 2) := by
  let μ0 : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ0_prob : IsProbabilityMeasure μ0 := ⟨by
    simp only [smul_apply, smul_eq_mul, Measure.count_univ, μ0]
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)⟩
  let P : Measure (Fin 2 → Fin 2) := Measure.pi fun _ : Fin 2 ↦ μ0
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let E01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 0 1
  let Y : ℕ → (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun i ω ↦
    if i = 0 then 1 + ((1 / 4 : ℝ) * rademacherSign (ω 0)) • E01
    else if i = 1 then 1 + ((1 / 4 : ℝ) * rademacherSign (ω 1)) • E10
    else 1
  have hcoord_ind : iIndepFun (m := fun _ : Fin 2 ↦ inferInstance)
      (fun (i : Fin 2) (ω : Fin 2 → Fin 2) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  let Φ : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i b ↦
    if (i : ℕ) = 0 then 1 + ((1 / 4 : ℝ) * rademacherSign b) • E01
    else 1 + ((1 / 4 : ℝ) * rademacherSign b) • E10
  have hY_eq_comp : (fun i : Fin 2 ↦ Y i) = fun i ω ↦ Φ i (ω i) := by
    ext i ω r c; fin_cases i <;> rfl
  have hY_ind : iIndepFun (m := fun _ : Fin 2 ↦ inferInstance) (fun i : Fin 2 ↦ Y i) P := by
    rw [hY_eq_comp]
    exact hcoord_ind.comp Φ fun _ ↦ measurable_of_finite _
  have hP_single : ∀ ω : Fin 2 → Fin 2, P.real {ω} = 1 / 4 := fun ω ↦ by
    have hset : ({ω} : Set (Fin 2 → Fin 2)) = Set.univ.pi fun i ↦ {ω i} := by
      ext ω'; simp [funext_iff, Fin.forall_fin_two]
    rw [measureReal_def, hset, Measure.pi_pi]
    simp only [smul_apply, smul_eq_mul, Fin.prod_univ_two, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, μ0]
    norm_num
  have hmean : ∀ i < 2, ∫ ω, Y i ω ∂P = 1 := by
    intro i hi
    rw [integral_fintype (μ := P) (f := Y i) Integrable.of_finite]
    rw [← (piFinTwoEquiv fun _ ↦ Fin 2).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hP_single, piFinTwoEquiv_symm_apply]
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl <;>
    · ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Y, E01, E10, rademacherSign, Matrix.single] <;> norm_num
  have hnoncomm : ∀ ω, Y 1 ω * Y 0 ω ≠ Y 0 ω * Y 1 ω := fun ω h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp only [Y, one_ne_zero, ↓reduceIte, E01, E10, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul] at h00
    norm_num at h00
    have hrad : ∀ b : Fin 2, rademacherSign b = -1 ∨ rademacherSign b = 1 := fun b ↦ by
      fin_cases b <;> simp [rademacherSign]
    rcases hrad (ω 0) with h0 | h0 <;> rcases hrad (ω 1) with h1 | h1 <;>
      · rw [h0, h1] at h00; norm_num at h00
  have hexp_prod : (∫ ω, Matrix.reverseProd (fun i ↦ Y i ω) 2 ∂P) = 1 := by
    rw [(integral_reverseProd_eq hY_ind fun _ _ ↦ Integrable.of_finite).2,
      Matrix.reverseProd_succ, Matrix.reverseProd_one, hmean 1 (by decide), hmean 0 (by decide),
      mul_one]
  have hnorm_one_le : ∀ i < 2, ‖∫ ω, Y i ω ∂P‖ ≤ (1 : ℝ) := fun i hi ↦ by
    rw [hmean i hi]; exact Matrix.l2_opNorm_one_le
  have hdev_le : ∀ i < 2, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ (1 / 4 : ℝ) := fun i hi ↦ by
    rw [hmean i hi]
    refine ae_of_all P fun ω ↦ ?_
    have hrad_abs : ∀ b : Fin 2, |rademacherSign b| = 1 := fun b ↦ by
      fin_cases b <;> simp [rademacherSign]
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · simp only [Y, ↓reduceIte, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
        hrad_abs (ω 0)]
      have hE : ‖E01‖ ≤ 1 := norm_single_fin2_le_one 0 1
      norm_num; linarith
    · simp only [Y, one_ne_zero, ↓reduceIte, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_mul, hrad_abs (ω 1)]
      have hE : ‖E10‖ ≤ 1 := norm_single_fin2_le_one 1 0
      norm_num; linarith
  have hmean_prod : Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) 2 = 1 := by
    rw [Matrix.reverseProd_succ, Matrix.reverseProd_one, hmean 1 (by decide),
      hmean 0 (by decide), mul_one]
  have hmom := rpow_integral_schattenNorm_reverseProd_sub_le (m := fun _ ↦ 1)
    (σ := fun _ ↦ 1 / 4) (p := 3) (by norm_num) hY_ind (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ by norm_num) hnorm_one_le hdev_le
  rw [hmean_prod, Fintype.card_fin] at hmom
  have hmom' : (∫ ω, Matrix.schattenNorm 3
      (Matrix.reverseProd (fun i ↦ Y i ω) 2 - 1) ^ (3 : ℝ) ∂P) ^ ((2 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((2 : ℝ) / 3) * (17 / 64 : ℝ) := by
    refine hmom.trans ?_
    rw [Finset.prod_range_succ, Finset.prod_range_one, Finset.prod_range_succ,
      Finset.prod_range_one, max_eq_left (by norm_num : (2 : ℝ) ≤ 3 - 1)]
    norm_num
  have htail := measureReal_norm_reverseProd_sub_ge_le (m := fun _ ↦ 1) (σ := fun _ ↦ 1 / 4)
    hY_ind (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ by norm_num)
    hnorm_one_le hdev_le zero_le_one (Real.one_lt_exp_iff.mpr one_pos).le
  rw [hmean_prod, Fintype.card_fin] at htail
  have hmax_e : max ((2 : ℕ) : ℝ) (Real.exp 1) = Real.exp 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact max_eq_right (by exact_mod_cast he)
  have htail' : P.real {ω | (1 : ℝ) ≤ ‖Matrix.reverseProd (fun i ↦ Y i ω) 2 - 1‖} ≤
      Real.exp 1 * Real.exp (-4 / Real.exp 1 ^ 2) := by
    have hexp_arg : -(1 : ℝ) ^ 2 / (2 * Real.exp 1 ^ 2 * ((2 : ℕ) * (1 / 4 : ℝ) ^ 2)) =
        -4 / Real.exp 1 ^ 2 := by
      push_cast; field_simp; ring
    simpa only [Finset.prod_const_one, mul_one, hmax_e, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, div_one, hexp_arg] using htail
  exact ⟨P, hP_prob, Y, hY_ind, hmean, hnoncomm, hexp_prod, hmom', htail'⟩

/-- Hypothesis-sharpness counterexample for `measureReal_norm_reverseProd_sub_ge_le`: dropping the
almost-sure deviation bound `‖Y 0 ω - ∫ Y 0‖ ≤ σ 0` invalidates the tail inequality on
`Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_counterexample_reverseProd_tail_dev_dropped_fin_two :
    ∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      iIndepFun (m := fun _ : Fin 1 ↦ inferInstance) (fun i : Fin 1 ↦ Y i) P ∧
      (∀ i < 1, Integrable (Y i) P) ∧
      (∀ i < 1, ‖∫ ω, Y i ω ∂P‖ ≤ (1 : ℝ)) ∧
      ¬ (P.real {ω | Real.exp 1 * (∏ _i ∈ Finset.range 1, (1 : ℝ)) ≤
            ‖Matrix.reverseProd (fun i ↦ Y i ω) 1 -
              Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) 1‖} ≤
          max (Fintype.card (Fin 2) : ℝ) (Real.exp 1) *
            Real.exp (-Real.exp 1 ^ 2 /
              (2 * Real.exp 1 ^ 2 * ∑ _i ∈ Finset.range 1, ((1 / 4 : ℝ) / 1) ^ 2))) := by
  let P : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [smul_apply, smul_eq_mul, Measure.count_univ, P]
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)⟩
  let Y : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun i ω ↦ if i = 0 then 1 + (2 * Real.exp 1 * rademacherSign ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      else 1
  have hY_ind : iIndepFun (m := fun _ : Fin 1 ↦ inferInstance) (fun i : Fin 1 ↦ Y i) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp
    · have hS : S = {0} := by
        ext i; simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ Fin.eq_zero i, fun hi ↦ by rwa [hi, ← Fin.eq_zero j]⟩
      subst hS; simp
  have hmean0 : ∫ ω, Y 0 ω ∂P = 1 := by
    rw [integral_fintype (μ := P) (f := Y 0) Integrable.of_finite, Fin.sum_univ_two]
    have hp0 : P.real {0} = 1 / 2 := by simp [measureReal_def, P]
    have hp1 : P.real {1} = 1 / 2 := by simp [measureReal_def, P]
    rw [hp0, hp1]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Y, rademacherSign] <;> ring
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 :=
    le_antisymm Matrix.l2_opNorm_one_le (by
      have h00 := Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      simpa only [Matrix.one_apply_eq, norm_one] using h00)
  have hlhs : P.real {ω | Real.exp 1 * (∏ _i ∈ Finset.range 1, (1 : ℝ)) ≤
      ‖Matrix.reverseProd (fun i ↦ Y i ω) 1 -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) 1‖} = 1 := by
    rw [show {ω : Fin 2 | Real.exp 1 * (∏ _i ∈ Finset.range 1, (1 : ℝ)) ≤
        ‖Matrix.reverseProd (fun i ↦ Y i ω) 1 -
          Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) 1‖} = Set.univ by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.prod_const_one, mul_one,
        Matrix.reverseProd_one, hmean0]
      have hs : |rademacherSign ω| = 1 := by fin_cases ω <;> simp [rademacherSign]
      simp only [Y, ↓reduceIte, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos 1), hs, mul_one, hnorm1]
      linarith [Real.exp_pos 1]]
    exact probReal_univ
  refine ⟨P, hP_prob, Y, hY_ind, fun _ _ ↦ Integrable.of_finite, fun i hi ↦ ?_, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0; rw [hmean0, hnorm1]
  · rw [hlhs]
    have hmax_e : max (Fintype.card (Fin 2) : ℝ) (Real.exp 1) = Real.exp 1 := by
      rw [Fintype.card_fin]
      have he : ((2 : ℕ) : ℝ) ≤ Real.exp 1 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact_mod_cast h1
      exact max_eq_right he
    rw [hmax_e, Finset.sum_range_one]
    have harg : -Real.exp 1 ^ 2 / (2 * Real.exp 1 ^ 2 * ((1 / 4 : ℝ) / 1) ^ 2) = -8 := by
      field_simp [(pow_pos (Real.exp_pos 1) 2).ne']; ring
    rw [harg, ← Real.exp_add, show (1 : ℝ) + -8 = -7 by ring]
    exact not_le.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

end Witnesses

end ProbabilityTheory

end
