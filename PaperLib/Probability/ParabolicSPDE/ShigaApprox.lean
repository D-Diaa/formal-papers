module

public import PaperLib.Probability.ParabolicSPDE.ShigaCanonical

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trapezoidal Rule and Martingale Approximation for the Shiga Discretization

This module bridges the discrete-time martingale `shigaDiscMart` and the canonical continuous-time
martingale functional `shigaCanMart`:

1. **Exact trapezoidal rule**: `shigaInterpU_pairing_timeIntegral_grid` computes the `nnvolume`
   time integral of any compactly supported spatial pairing of `shigaInterpU` up to a grid node.
2. **Uniform moments**: `shigaDiscU_pairing_moment_bound` and `shigaDiscMart_moment_bound` provide
   uniform `L^{2p}` bounds for discrete spatial pairings and `shigaDiscMart`.
3. **`L²` martingale approximation**: `tendsto_integral_sq_shigaCanMart_sub_shigaDiscMart` shows
   that `shigaCanMart ... φ t` and `shigaDiscMart ... φ (⌊N_n t⌋ + 1)` agree in `L²` as
   `n → ∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Real Set TauCeti
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory.Shiga

section TrapezoidalAndMartingaleApprox

private lemma shigaGridTime_coe (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) :
    ((shigaGridTime b M_h n k : ℝ≥0) : ℝ) =
      (k : ℝ) / (shigaStepsPerUnit b M_h n : ℝ) := by
  change (k : ℝ) * shigaStepSize b M_h n = (k : ℝ) / (shigaStepsPerUnit b M_h n : ℝ)
  rw [shigaStepSize_eq_inv, div_eq_mul_inv]

/-- Exact integral of a linear interpolant over `[j * δ, (j + 1) * δ]` with `δ = 1 / N`. -/
lemma linInterp_intervalIntegral_eq {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (a b : ℝ) :
    ∫ r in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
      ((1 - ((N : ℝ) * r - (j : ℝ))) * a + ((N : ℝ) * r - (j : ℝ)) * b) =
      (1 / (N : ℝ)) / 2 * (a + b) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hrew : (fun r : ℝ ↦ (1 - ((N : ℝ) * r - (j : ℝ))) * a +
        ((N : ℝ) * r - (j : ℝ)) * b) =
      fun r : ℝ ↦ ((1 + (j : ℝ)) * a - (j : ℝ) * b) + ((N : ℝ) * (b - a)) * r := by
    ext r; ring
  have hint_lin : IntervalIntegrable (fun r : ℝ ↦ ((N : ℝ) * (b - a)) * r) volume
      ((j : ℝ) / (N : ℝ)) (((j : ℝ) + 1) / (N : ℝ)) :=
    (continuous_id.const_mul _).intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_add intervalIntegrable_const hint_lin,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id, smul_eq_mul]
  field_simp [hNne]
  ring

/-- Exact trapezoidal rule for time integration of a spatial pairing of `shigaInterpU` up to a
grid node `m * δ_n`. -/
theorem shigaInterpU_pairing_timeIntegral_grid
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g)
    (n m : ℕ) (ω : ShigaCoin) :
    ∫ s in Set.Ioc (0 : ℝ≥0) (shigaGridTime b M_h n m),
      (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * g x) ∂nnvolume =
      (∑ j ∈ range m, shigaStepSize b M_h n *
        (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g x)) +
      (shigaStepSize b M_h n / 2) *
        ((∫ x : ℝ, shigaDiscU γ u₀ b h M_h n m ω x * g x) -
          (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n 0 ω x * g x)) := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  set δ : ℝ := shigaStepSize b M_h n
  have hNpos : 1 ≤ N := shigaStepsPerUnit_pos b M_h n
  let P : ℝ≥0 → ℝ := fun s ↦ ∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * g x
  let a : ℕ → ℝ := fun j ↦ ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g x
  have hP_cont : Continuous (fun r : ℝ ↦ P (Real.toNNReal r)) :=
    (continuous_integral_mul_of_hasCompactSupport
      (continuous_shigaInterpU hu₀_cont hu₀_nn b hh_meas hh_bdd n ω) hg hsupp).comp
      continuous_real_toNNReal
  have hgrid_coe : ∀ k : ℕ,
      ((shigaGridTime b M_h n k : ℝ≥0) : ℝ) = (k : ℝ) / (N : ℝ) :=
    fun k ↦ shigaGridTime_coe b M_h n k
  have hstep : ∀ j : ℕ,
      ∫ r in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), P (Real.toNNReal r) =
        (δ / 2) * (a j + a (j + 1)) := fun j ↦ by
    have hcongr : Set.EqOn (fun r : ℝ ↦ P (Real.toNNReal r))
        (fun r : ℝ ↦ (1 - ((N : ℝ) * r - (j : ℝ))) * a j +
          ((N : ℝ) * r - (j : ℝ)) * a (j + 1))
        (Set.uIcc ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ))) := by
      intro r hr
      have hle_end : (j : ℝ) / (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N)
      rw [Set.uIcc_of_le hle_end] at hr
      have hr0 : 0 ≤ r := le_trans (div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg N)) hr.1
      have hcoe : (Real.toNNReal r : ℝ) = r := Real.coe_toNNReal r hr0
      have hint_j : Integrable (fun x : ℝ ↦ shigaDiscU γ u₀ b h M_h n j ω x * g x) volume :=
        ((continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω).mul hg)
          |>.integrable_of_hasCompactSupport hsupp.mul_left
      have hint_j1 : Integrable (fun x : ℝ ↦ shigaDiscU γ u₀ b h M_h n (j + 1) ω x * g x)
          volume :=
        ((continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n (j + 1) ω).mul hg)
          |>.integrable_of_hasCompactSupport hsupp.mul_left
      have hlin : ∀ x : ℝ, shigaInterpU γ u₀ b h M_h n (Real.toNNReal r) ω x * g x =
          (1 - ((N : ℝ) * r - (j : ℝ))) * (shigaDiscU γ u₀ b h M_h n j ω x * g x) +
            ((N : ℝ) * r - (j : ℝ)) * (shigaDiscU γ u₀ b h M_h n (j + 1) ω x * g x) :=
        fun x ↦ by
          have hI : shigaInterpU γ u₀ b h M_h n (Real.toNNReal r) ω x =
              linInterpTime N (fun m ↦ shigaDiscU γ u₀ b h M_h n m ω)
                (Real.toNNReal r) x := rfl
          rw [hI, linInterpTime_eq_on_Icc hNpos _ j (by rw [hcoe]; exact hr.1)
            (by rw [hcoe]; simpa [Nat.cast_add_one] using hr.2) x, hcoe]
          ring
      dsimp only [P, a]
      simp_rw [hlin]
      rw [integral_add (hint_j.const_mul _) (hint_j1.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [intervalIntegral.integral_congr hcongr]
    have hcast : (((j + 1 : ℕ) : ℝ) / (N : ℝ)) = ((j : ℝ) + 1) / (N : ℝ) := by
      rw [Nat.cast_add_one]
    rw [hcast, linInterp_intervalIntegral_eq hNpos j (a j) (a (j + 1))]
    rfl
  rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral (shigaGridTime b M_h n m).2, NNReal.coe_zero,
    hgrid_coe m]
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (f := fun r : ℝ ↦ P (Real.toNNReal r))
      (a := (0 : ℝ)) (b := (k : ℝ) / (N : ℝ)) (c := ((k + 1 : ℕ) : ℝ) / (N : ℝ))
      (hP_cont.intervalIntegrable _ _) (hP_cont.intervalIntegrable _ _)
    rw [← hsplit, ih, hstep k, Finset.sum_range_succ]
    dsimp only [a, δ]
    ring

/-- Uniform `L^{2p}` bound for spatial pairings of `shigaDiscU ... j` with `j ≤ T * N_n`. -/
lemma shigaDiscU_pairing_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    (T : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_U : ℝ, 0 ≤ C_U ∧
      ∀ n j : ℕ, j ≤ T * shigaStepsPerUnit b M_h n →
        ∀ {g : ℝ → ℝ} {Cg : ℝ}, 0 ≤ Cg → Measurable g →
          (∀ x, |g x| ≤ Cg * exp (-|x|)) →
          ∫ ω, (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g x) ^ (2 * p)
            ∂shigaCoinMeasure ≤ (2 * Cg) ^ (2 * p) * C_U * 2 := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  set lam : ℝ := 1 / (4 * (p : ℝ))
  have hlam : 0 < lam := by positivity
  have h2plam : 2 * (p : ℝ) * lam ≤ 1 / 2 := by
    dsimp only [lam]
    have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hp).ne'
    field_simp [hp0]; norm_num
  obtain ⟨C₀, hC₀⟩ := hu₀_tem lam hlam
  have hC₀0 : 0 ≤ C₀ := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hC₀ 0)
  have hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|) := fun x ↦ by
    have h1 := hC₀ x
    have h2 : exp (-lam * |x|) = (exp (lam * |x|))⁻¹ := by rw [neg_mul, exp_neg]
    rw [h2, mul_inv_le_iff₀ (exp_pos _)] at h1
    exact h1
  obtain ⟨CU, hCU0, hCU⟩ :=
    shigaDiscU_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hlam hC₀0 hu₀_exp
      b hh_meas hh_summ hh_sum T hp
  have hexp1_int : Integrable (fun x : ℝ ↦ exp (-|x|)) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
  refine ⟨CU, hCU0, fun n j hj g Cg hCg0 hg_meas hg ↦ ?_⟩
  set r : ℕ := j * (2 * (n + 1))
  obtain ⟨Φ, hΦ⟩ := shigaDiscU_factors_prefix γ u₀ b h M_h n j
  have hΦ_cont_bdd : ∀ v, Continuous (Φ v) ∧ ∃ M : ℝ, ∀ x, |Φ v x| ≤ M := by
    intro v
    obtain ⟨ω, hω⟩ := shigaCoinPrefix_surjective (n + 1) r v
    have heq : Φ v = shigaDiscU γ u₀ b h M_h n j ω := by
      ext x; rw [hΦ ω x, hω]
    rw [heq]
    obtain ⟨M₀, _, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
    exact ⟨continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω,
      (3 / 2 : ℝ) ^ j * M₀, fun x ↦ by
        rw [abs_of_nonneg (shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω x)]
        exact shigaDiscU_le_pow hu₀_nn b hh_bdd n
          (fun y ↦ (le_abs_self _).trans (hM₀ y)) j ω x⟩
  have hrew : (fun ω ↦ (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g x) ^ (2 * p)) =
      fun ω ↦ (∫ x : ℝ, Φ (shigaCoinPrefix (n + 1) r ω) x * g x) ^ (2 * p) := by
    ext ω; congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [hΦ ω x]
  rw [hrew]
  refine integral_pow_pairing_le hp hCg0 hCU0 h2plam hg_meas hg
    (fun v ↦ (hΦ_cont_bdd v).1.measurable) (fun v ↦ ?_) (fun x ↦ ?_)
  · obtain ⟨hcont, M, hM⟩ := hΦ_cont_bdd v
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    refine (hexp1_int.const_mul (Cg * M ^ (2 * p))).mono'
      ((continuous_abs.measurable.comp hg_meas).mul
        (hcont.abs.measurable.pow_const _)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc |g x| * |Φ v x| ^ (2 * p)
        ≤ (Cg * exp (-|x|)) * M ^ (2 * p) :=
          mul_le_mul (hg x) (pow_le_pow_left₀ (abs_nonneg _) (hM x) _) (by positivity)
            (by positivity)
      _ = Cg * M ^ (2 * p) * exp (-|x|) := by ring
  · have heq : (fun ω ↦ (Φ (shigaCoinPrefix (n + 1) r ω) x) ^ (2 * p)) =
        fun ω ↦ (shigaDiscU γ u₀ b h M_h n j ω x) ^ (2 * p) := by
      ext ω; rw [hΦ ω x]
    rw [heq]; exact hCU n j hj x

/-- Uniform `L^{2p}` bound for `shigaDiscMart γ u₀ b h M_h n φ m` for `m ≤ T * N_n`. -/
theorem shigaDiscMart_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (T : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_DM : ℝ, 0 ≤ C_DM ∧
      ∀ n m : ℕ, m ≤ T * shigaStepsPerUnit b M_h n →
        ∫ ω, (shigaDiscMart γ u₀ b h M_h n φ m ω) ^ (2 * p)
          ∂shigaCoinMeasure ≤ C_DM := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨CU, hCU0, hCU⟩ :=
    shigaDiscU_pairing_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum T hp
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_abs_le_exp_neg_of_hasCompactSupport hφ.continuous hsupp
  obtain ⟨C1, hC10, hC1⟩ := shigaHeatFlow_first_order_bound hφ hsupp
  have hφ2 : ContDiff ℝ (2 : ℕ) φ := hφ.of_le (by simp)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.1 ((contDiff_succ_iff_deriv (n := 1)).1 hφ2).2.2).2
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  have hexp1_int : Integrable (fun x : ℝ ↦ exp (-|x|)) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
  set A1 : ℝ := (2 * Cφ) ^ (2 * p) * CU * 2
  set A2 : ℝ := (2 * C1) ^ (2 * p) * CU * 2
  set C_DM : ℝ := (2 : ℝ) ^ (4 * p) * (A1 + A1 + (T : ℝ) ^ (2 * p) * A2)
  refine ⟨C_DM, by positivity, fun n m hm ↦ ?_⟩
  set N : ℕ := shigaStepsPerUnit b M_h n
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδle1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
  have hmδ : (m : ℝ) * δ ≤ (T : ℝ) := by
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 (shigaStepsPerUnit_pos b M_h n)).ne'
    have hm' : (m : ℝ) ≤ (T : ℝ) * (N : ℝ) := by exact_mod_cast hm
    have hNδ : (N : ℝ) * δ = 1 := by
      rw [show δ = (N : ℝ)⁻¹ from shigaStepSize_eq_inv b M_h n]
      exact mul_inv_cancel₀ hNne
    calc (m : ℝ) * δ ≤ ((T : ℝ) * (N : ℝ)) * δ := mul_le_mul_of_nonneg_right hm' hδpos.le
      _ = (T : ℝ) * ((N : ℝ) * δ) := by ring
      _ = (T : ℝ) := by rw [hNδ, mul_one]
  let g_δ : ℝ → ℝ := fun x ↦ shigaHeatFlow δ φ x - φ x
  have hgδ_cont : Continuous g_δ := by
    obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hsupp
    exact (continuous_shigaHeatFlow_space_of_bounded hδpos hφ.continuous.aestronglyMeasurable
      (M := Mφ) fun x ↦ by simpa [Real.norm_eq_abs] using hMφ x).sub hφ.continuous
  have hgδ_le : ∀ x, |g_δ x| ≤ (C1 * δ) * exp (-|x|) := fun x ↦
    hC1 δ ⟨hδpos.le, hδle1⟩ x
  have hpt : ∀ ω, (shigaDiscMart γ u₀ b h M_h n φ m ω) ^ (2 * p) ≤
      (2 : ℝ) ^ (4 * p) *
        ((∫ x : ℝ, shigaDiscU γ u₀ b h M_h n m ω x * φ x) ^ (2 * p) +
          (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n 0 ω x * φ x) ^ (2 * p) +
          (m : ℝ) ^ (2 * p - 1) * ∑ j ∈ range m,
            (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p)) := fun ω ↦ by
    have hpair := shigaDiscU_pairing_eq (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
      hφ hsupp n m ω
    set P1 : ℝ := ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n m ω x * φ x
    set P0 : ℝ := ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n 0 ω x * φ x
    set S : ℝ := ∑ j ∈ range m, ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x
    have hS_comb : (∑ j ∈ range m, δ *
          ∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y * deriv (deriv φ) y) +
        (∑ j ∈ range m, ∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y *
          (shigaHeatFlow δ φ y - φ y - δ * deriv (deriv φ) y)) = S := by
      dsimp only [S, g_δ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
      obtain ⟨M₀, _, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
      have hUj_bdd : ∀ x, |shigaDiscU γ u₀ b h M_h n j ω x| ≤ (3 / 2 : ℝ) ^ j * M₀ :=
        fun x ↦ by
          rw [abs_of_nonneg (shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω x)]
          exact shigaDiscU_le_pow hu₀_nn b hh_bdd n
            (fun y ↦ (le_abs_self _).trans (hM₀ y)) j ω x
      have hint_g : Integrable (fun y : ℝ ↦ shigaDiscU γ u₀ b h M_h n j ω y * g_δ y)
          volume := by
        refine (hexp1_int.const_mul ((3 / 2 : ℝ) ^ j * M₀ * (C1 * δ))).mono'
          (hUj_cont.mul hgδ_cont).aestronglyMeasurable (.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |shigaDiscU γ u₀ b h M_h n j ω y| * |g_δ y|
            ≤ ((3 / 2 : ℝ) ^ j * M₀) * ((C1 * δ) * exp (-|y|)) :=
              mul_le_mul (hUj_bdd y) (hgδ_le y) (abs_nonneg _)
                ((abs_nonneg _).trans (hUj_bdd 0))
          _ = (3 / 2 : ℝ) ^ j * M₀ * (C1 * δ) * exp (-|y|) := by ring
      have hint_d : Integrable (fun y : ℝ ↦
          δ * (shigaDiscU γ u₀ b h M_h n j ω y * deriv (deriv φ) y)) volume :=
        ((continuous_const.mul (hUj_cont.mul hφ''_cont)).integrable_of_hasCompactSupport
          (hφ''_supp.mul_left.mul_left))
      have hrew_sub : (fun y : ℝ ↦ shigaDiscU γ u₀ b h M_h n j ω y *
            (shigaHeatFlow δ φ y - φ y - δ * deriv (deriv φ) y)) =
          fun y ↦ shigaDiscU γ u₀ b h M_h n j ω y * g_δ y -
            δ * (shigaDiscU γ u₀ b h M_h n j ω y * deriv (deriv φ) y) := by
        ext y; dsimp only [g_δ]; ring
      rw [← integral_const_mul, hrew_sub, integral_sub hint_g hint_d]; ring
    have hP0_eq : P0 = ∫ x : ℝ, shigaInitCutoff u₀ n x * φ x := by
      dsimp only [P0]; rfl
    have hM_eq : shigaDiscMart γ u₀ b h M_h n φ m ω = P1 - P0 - S := by
      rw [hP0_eq]; linarith only [hpair, hS_comb]
    have hM_le : |shigaDiscMart γ u₀ b h M_h n φ m ω| ≤ (|P1| + |P0|) + |S| := by
      rw [hM_eq]
      calc |P1 - P0 - S| ≤ |P1 - P0| + |S| := abs_sub _ _
        _ ≤ (|P1| + |P0|) + |S| := add_le_add (abs_sub _ _) le_rfl
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hM_le (2 * p)
    rw [pow_mul, sq_abs, ← pow_mul] at h1
    have h2pow : (2 : ℝ) ^ (2 * p - 1) ≤ (2 : ℝ) ^ (2 * p) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h2 : ((|P1| + |P0|) + |S|) ^ (2 * p) ≤
        (2 : ℝ) ^ (2 * p) * ((|P1| + |P0|) ^ (2 * p) + |S| ^ (2 * p)) :=
      (add_pow_le_two_pow_mul (a := |P1| + |P0|) (b := |S|) (by positivity) (abs_nonneg _)
        (q := 2 * p) (by omega)).trans (mul_le_mul_of_nonneg_right h2pow (by positivity))
    have h3 : (|P1| + |P0|) ^ (2 * p) ≤
        (2 : ℝ) ^ (2 * p) * (|P1| ^ (2 * p) + |P0| ^ (2 * p)) :=
      (add_pow_le_two_pow_mul (a := |P1|) (b := |P0|) (abs_nonneg _) (abs_nonneg _)
        (q := 2 * p) (by omega)).trans (mul_le_mul_of_nonneg_right h2pow (by positivity))
    have hS_pow : |S| ^ (2 * p) ≤ (m : ℝ) ^ (2 * p - 1) *
        ∑ j ∈ range m,
          (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p) := by
      have hS_abs : |S| ≤ ∑ j ∈ range m,
          |∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x| :=
        Finset.abs_sum_le_sum_abs _ _
      have hfin := finset_sum_pow_le_sum_pow_mul (range m) (w := fun _ ↦ (1 : ℝ))
        (a := fun j ↦ |∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x|)
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ abs_nonneg _) (p := 2 * p) (by omega)
      simp only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at hfin
      refine (pow_le_pow_left₀ (abs_nonneg _) hS_abs (2 * p)).trans (hfin.trans (le_of_eq ?_))
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul, sq_abs, ← pow_mul]
    have hP1 : |P1| ^ (2 * p) = P1 ^ (2 * p) := by rw [pow_mul, sq_abs, ← pow_mul]
    have hP0 : |P0| ^ (2 * p) = P0 ^ (2 * p) := by rw [pow_mul, sq_abs, ← pow_mul]
    have h2p_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpow2 : (2 : ℝ) ^ (2 * p) * (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ (4 * p) := by
      rw [← pow_add]; congr 1; omega
    calc (shigaDiscMart γ u₀ b h M_h n φ m ω) ^ (2 * p)
        ≤ (2 : ℝ) ^ (2 * p) * (((2 : ℝ) ^ (2 * p) * (P1 ^ (2 * p) + P0 ^ (2 * p))) +
            |S| ^ (2 * p)) := by
          refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
          rw [hP1, hP0] at h3
          exact add_le_add h3 le_rfl
      _ ≤ (2 : ℝ) ^ (2 * p) * ((2 : ℝ) ^ (2 * p) * (P1 ^ (2 * p) + P0 ^ (2 * p)) +
            (2 : ℝ) ^ (2 * p) * |S| ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (le_mul_of_one_le_left (by positivity) h2p_ge)) (by positivity)
      _ = (2 : ℝ) ^ (4 * p) * (P1 ^ (2 * p) + P0 ^ (2 * p) + |S| ^ (2 * p)) := by
          rw [← mul_add, ← mul_assoc, hpow2]
      _ ≤ (2 : ℝ) ^ (4 * p) * (P1 ^ (2 * p) + P0 ^ (2 * p) + (m : ℝ) ^ (2 * p - 1) *
            ∑ j ∈ range m,
              (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hS_pow) (by positivity)
  have hint_M : Integrable (fun ω ↦ (shigaDiscMart γ u₀ b h M_h n φ m ω) ^ (2 * p))
      shigaCoinMeasure := by
    obtain ⟨C, hC⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ m
    refine Integrable.of_bound
      ((factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ m).measurable.pow_const _
        |>.aestronglyMeasurable) (C ^ (2 * p)) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) _
  have hint_P1 : Integrable
      (fun ω ↦ (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n m ω x * φ x) ^ (2 * p))
      shigaCoinMeasure :=
    integrable_comp_shigaDiscU γ u₀ b h M_h n m (fun f ↦ (∫ x : ℝ, f x * φ x) ^ (2 * p))
  have hint_P0 : Integrable
      (fun ω ↦ (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n 0 ω x * φ x) ^ (2 * p))
      shigaCoinMeasure :=
    integrable_comp_shigaDiscU γ u₀ b h M_h n 0 (fun f ↦ (∫ x : ℝ, f x * φ x) ^ (2 * p))
  have hint_Sj : ∀ j ∈ range m, Integrable
      (fun ω ↦ (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p))
      shigaCoinMeasure := fun j _ ↦
    integrable_comp_shigaDiscU γ u₀ b h M_h n j (fun f ↦ (∫ x : ℝ, f x * g_δ x) ^ (2 * p))
  have hint_S : Integrable (fun ω ↦ ∑ j ∈ range m,
      (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p)) shigaCoinMeasure :=
    integrable_finsetSum _ hint_Sj
  have hint_P10 : Integrable (fun ω ↦
      (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n m ω x * φ x) ^ (2 * p) +
        (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n 0 ω x * φ x) ^ (2 * p))
      shigaCoinMeasure := hint_P1.add hint_P0
  have hint_mS : Integrable (fun ω ↦ (m : ℝ) ^ (2 * p - 1) * ∑ j ∈ range m,
      (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p))
      shigaCoinMeasure := hint_S.const_mul _
  have hint_rhs : Integrable (fun ω ↦ (2 : ℝ) ^ (4 * p) *
      ((∫ x : ℝ, shigaDiscU γ u₀ b h M_h n m ω x * φ x) ^ (2 * p) +
        (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n 0 ω x * φ x) ^ (2 * p) +
        (m : ℝ) ^ (2 * p - 1) * ∑ j ∈ range m,
          (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p)))
      shigaCoinMeasure := (hint_P10.add hint_mS).const_mul _
  have hS_int_le : (m : ℝ) ^ (2 * p - 1) * ∫ ω, (∑ j ∈ range m,
        (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p))
          ∂shigaCoinMeasure ≤
      (T : ℝ) ^ (2 * p) * A2 := by
    rw [integral_finsetSum _ hint_Sj]
    have hterm : ∀ j ∈ range m, ∫ ω,
        (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p)
          ∂shigaCoinMeasure ≤
          δ ^ (2 * p) * A2 := fun j hj ↦ by
      have hjle : j ≤ T * N := (Finset.mem_range.1 hj).le.trans hm
      have h1 := hCU n j hjle (mul_nonneg hC10 hδpos.le) hgδ_cont.measurable hgδ_le
      refine h1.trans (le_of_eq ?_)
      dsimp only [A2]; rw [show 2 * (C1 * δ) = (2 * C1) * δ by ring, mul_pow]; ring
    have hsum := Finset.sum_le_sum hterm
    simp only [sum_const, card_range, nsmul_eq_mul] at hsum
    calc (m : ℝ) ^ (2 * p - 1) *
          ∑ j ∈ range m,
            ∫ ω, (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p)
              ∂shigaCoinMeasure
        ≤ (m : ℝ) ^ (2 * p - 1) * ((m : ℝ) * (δ ^ (2 * p) * A2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((m : ℝ) * δ) ^ (2 * p) * A2 := by
          rw [mul_pow, ← mul_assoc, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ (T : ℝ) ^ (2 * p) * A2 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hmδ _) (by positivity)
  calc ∫ ω, (shigaDiscMart γ u₀ b h M_h n φ m ω) ^ (2 * p) ∂shigaCoinMeasure
      ≤ ∫ ω, (2 : ℝ) ^ (4 * p) *
          ((∫ x : ℝ, shigaDiscU γ u₀ b h M_h n m ω x * φ x) ^ (2 * p) +
            (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n 0 ω x * φ x) ^ (2 * p) +
            (m : ℝ) ^ (2 * p - 1) * ∑ j ∈ range m,
              (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p))
          ∂shigaCoinMeasure := integral_mono hint_M hint_rhs hpt
    _ = (2 : ℝ) ^ (4 * p) *
          ((∫ ω, (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n m ω x * φ x) ^ (2 * p)
              ∂shigaCoinMeasure) +
            (∫ ω, (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n 0 ω x * φ x) ^ (2 * p)
              ∂shigaCoinMeasure) +
            (m : ℝ) ^ (2 * p - 1) * ∫ ω, (∑ j ∈ range m,
              (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_δ x) ^ (2 * p))
              ∂shigaCoinMeasure) := by
        rw [integral_const_mul, integral_add hint_P10 hint_mS,
          integral_add hint_P1 hint_P0, integral_const_mul]
    _ ≤ (2 : ℝ) ^ (4 * p) * (A1 + A1 + (T : ℝ) ^ (2 * p) * A2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add (add_le_add
          (hCU n m hm hCφ0 hφ.continuous.measurable hCφ)
          (hCU n 0 (Nat.zero_le _) hCφ0 hφ.continuous.measurable hCφ)) hS_int_le

/-- `L²` convergence of spatial pairings of `shigaInterpZ` across small time shifts
`|t₁ - t₂| ≤ δ_n`. -/
lemma tendsto_integral_sq_shigaInterpZ_pairing_shift
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g)
    (T : ℕ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t₁ t₂ : ℝ≥0,
      (t₁ : ℝ) ≤ (T : ℝ) → (t₂ : ℝ) ≤ (T : ℝ) →
      |(t₁ : ℝ) - (t₂ : ℝ)| ≤ shigaStepSize b M_h n →
      ∫ ω, (∫ x : ℝ, (shigaInterpZ γ u₀ b h M_h n t₁ ω x -
          shigaInterpZ γ u₀ b h M_h n t₂ ω x) * g x) ^ 2 ∂shigaCoinMeasure < ε := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  set lam : ℝ := 1 / 52
  have hlam : 0 < lam := by norm_num
  obtain ⟨C₀, hC₀⟩ := hu₀_tem lam hlam
  have hC₀0 : 0 ≤ C₀ := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hC₀ 0)
  have hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|) := fun x ↦ by
    have h1 := hC₀ x
    have h2 : exp (-lam * |x|) = (exp (lam * |x|))⁻¹ := by rw [neg_mul, exp_neg]
    rw [h2, mul_inv_le_iff₀ (exp_pos _)] at h1
    exact h1
  obtain ⟨C_inc, hCinc0, hCinc⟩ :=
    shigaInterpZ_increment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hlam hC₀0
      hu₀_exp b hh_meas hh_summ hh_sum T
  obtain ⟨Cg, hCg0, hCg⟩ := exists_abs_le_exp_neg_of_hasCompactSupport hg hsupp
  intro ε hε
  set c : ℝ := √(ε / 2)
  have hcpos : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hcsq : c ^ 2 = ε / 2 := Real.sq_sqrt (by linarith)
  set K₀ : ℝ := (2 * Cg) ^ 26 * (2 * C_inc) * 2
  have hK₀0 : 0 ≤ K₀ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((c ^ 24)⁻¹ * K₀ / (ε / 2))
  refine ⟨N₀, fun n hn t₁ t₂ ht₁ ht₂ hdt ↦ ?_⟩
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδle_inv : δ ≤ 1 / ((n : ℝ) + 1) := shigaStepSize_le_inv b M_h n
  have hδle1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
  set r : ℕ := (T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨Φ, hΦ⟩ := shigaInterpU_family_factors_prefix γ u₀ b h M_h n T
  let D : (Fin r → Bool) → ℝ → ℝ := fun v x ↦
    (Φ v t₁ x - shigaInterpInit u₀ b M_h n t₁ x) -
      (Φ v t₂ x - shigaInterpInit u₀ b M_h n t₂ x)
  have hD_eq : ∀ ω x, shigaInterpZ γ u₀ b h M_h n t₁ ω x -
      shigaInterpZ γ u₀ b h M_h n t₂ ω x =
        D (shigaCoinPrefix (n + 1) r ω) x := fun ω x ↦ by
    dsimp only [D]
    rw [← hΦ t₁ ht₁ ω x, ← hΦ t₂ ht₂ ω x,
      shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n t₁ ω x,
      shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n t₂ ω x]
    ring
  have hD_cont : ∀ v, Continuous (D v) := fun v ↦ by
    obtain ⟨ω, hω⟩ := shigaCoinPrefix_surjective (n + 1) r v
    have heq : D v = fun x ↦ shigaInterpZ γ u₀ b h M_h n t₁ ω x -
        shigaInterpZ γ u₀ b h M_h n t₂ ω x := by
      ext x; rw [hD_eq ω x, hω]
    rw [heq]
    exact ((continuous_shigaInterpZ hu₀_cont hu₀_nn b hh_meas hh_bdd n ω).comp
      (continuous_const.prodMk continuous_id)).sub
      ((continuous_shigaInterpZ hu₀_cont hu₀_nn b hh_meas hh_bdd n ω).comp
      (continuous_const.prodMk continuous_id))
  have h26 : ∫ ω, (∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x) ^ 26
      ∂shigaCoinMeasure ≤ K₀ * δ ^ 3 := by
    have h2plam : 2 * ((13 : ℕ) : ℝ) * lam ≤ 1 / 2 := by dsimp only [lam]; norm_num
    have hmom : ∀ x : ℝ,
        ∫ ω, (D (shigaCoinPrefix (n + 1) r ω) x) ^ (2 * 13) ∂shigaCoinMeasure ≤
          (2 * C_inc * δ ^ 3) * exp (2 * ((13 : ℕ) : ℝ) * lam * |x|) := fun x ↦ by
      have heq : (fun ω ↦ (D (shigaCoinPrefix (n + 1) r ω) x) ^ (2 * 13)) =
          fun ω ↦ (shigaInterpZ γ u₀ b h M_h n t₁ ω x -
            shigaInterpZ γ u₀ b h M_h n t₂ ω x) ^ 26 := by
        ext ω; rw [← hD_eq ω x]
      rw [heq]
      have hi := hCinc n t₁ t₂ ht₁ ht₂ x x
      rw [sub_self, abs_zero, zero_pow (by norm_num), add_zero] at hi
      have hdt3 : |(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 ≤ δ ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hdt 3
      calc ∫ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x -
              shigaInterpZ γ u₀ b h M_h n t₂ ω x) ^ 26 ∂shigaCoinMeasure
          ≤ C_inc * |(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 *
              (exp (26 * lam * |x|) + exp (26 * lam * |x|)) := hi
        _ ≤ C_inc * δ ^ 3 * (exp (26 * lam * |x|) + exp (26 * lam * |x|)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt3 hCinc0) (by positivity)
        _ = (2 * C_inc * δ ^ 3) * exp (2 * ((13 : ℕ) : ℝ) * lam * |x|) := by
              rw [show (26 : ℝ) * lam * |x| = 2 * ((13 : ℕ) : ℝ) * lam * |x| by
                push_cast; ring]
              ring
    have hpair := integral_pow_pairing_le (p := 13) (by omega) hCg0 (by positivity) h2plam
      hg.measurable hCg (fun v ↦ (hD_cont v).measurable)
      (fun v ↦ (hg.abs.mul ((hD_cont v).abs.pow _)).integrable_of_hasCompactSupport
        hsupp.abs.mul_right)
      hmom
    refine hpair.trans (le_of_eq ?_)
    dsimp only [K₀]; ring
  have hrew : (fun ω ↦ (∫ x : ℝ, (shigaInterpZ γ u₀ b h M_h n t₁ ω x -
        shigaInterpZ γ u₀ b h M_h n t₂ ω x) * g x) ^ 2) =
      fun ω ↦ (∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x) ^ 2 := by
    ext ω; congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [hD_eq ω x]
  rw [hrew]
  have hpt : ∀ ω, (∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x) ^ 2 ≤
      c ^ 2 + (c ^ 24)⁻¹ * (∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x) ^ 26 :=
    fun ω ↦ by
      have h := pow_le_add_inv_pow_mul_pow
        (d := |∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x|) (abs_nonneg _) hcpos
        (a := 2) (b := 26) (by omega)
      simpa only [sq_abs, show |∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x| ^ 26 =
        (∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x) ^ 26 by
          rw [show (26 : ℕ) = 2 * 13 by norm_num, pow_mul, sq_abs, ← pow_mul]] using h
  have hint2 : Integrable (fun ω ↦ (∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x) ^ 2)
      shigaCoinMeasure :=
    integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (∫ x : ℝ, D v x * g x) ^ 2)
  have hint26 : Integrable (fun ω ↦ (∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x) ^ 26)
      shigaCoinMeasure :=
    integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (∫ x : ℝ, D v x * g x) ^ 26)
  have hδ3 : δ ^ 3 ≤ 1 / ((n : ℝ) + 1) := by
    calc δ ^ 3 = δ * δ ^ 2 := by ring
      _ ≤ (1 / ((n : ℝ) + 1)) * 1 ^ 2 :=
          mul_le_mul hδle_inv (pow_le_pow_left₀ hδpos.le hδle1 2)
            (by positivity) (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by ring
  have htail : (c ^ 24)⁻¹ * (K₀ * δ ^ 3) < ε / 2 := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN₀_lt : (c ^ 24)⁻¹ * K₀ / (ε / 2) < (n : ℝ) + 1 := by
      have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmul : (c ^ 24)⁻¹ * K₀ < (ε / 2) * ((n : ℝ) + 1) :=
      ((div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).1 hN₀_lt).trans_eq (mul_comm _ _)
    calc (c ^ 24)⁻¹ * (K₀ * δ ^ 3)
        ≤ (c ^ 24)⁻¹ * (K₀ * (1 / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ3 hK₀0) (by positivity)
      _ = ((c ^ 24)⁻¹ * K₀) / ((n : ℝ) + 1) := by ring
      _ < ε / 2 := (div_lt_iff₀ hn1_pos).2 hmul
  calc ∫ ω, (∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x) ^ 2 ∂shigaCoinMeasure
      ≤ ∫ ω, (c ^ 2 + (c ^ 24)⁻¹ *
            (∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x) ^ 26)
          ∂shigaCoinMeasure :=
        integral_mono hint2 ((integrable_const _).add (hint26.const_mul _)) hpt
    _ = c ^ 2 + (c ^ 24)⁻¹ *
          ∫ ω, (∫ x : ℝ, D (shigaCoinPrefix (n + 1) r ω) x * g x) ^ 26
            ∂shigaCoinMeasure := by
        rw [integral_add (integrable_const _) (hint26.const_mul _), integral_const_mul,
          integral_const]; simp [Measure.real]
    _ ≤ c ^ 2 + (c ^ 24)⁻¹ * (K₀ * δ ^ 3) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h26 (by positivity))
    _ < ε / 2 + ε / 2 := by rw [hcsq]; linarith
    _ = ε := by ring

/-- Exact 6-term decomposition of `shigaCanMart t - shigaDiscMart (⌊N_n t⌋ + 1)`
once `R ≤ n`. -/
private lemma shigaCanMart_sub_shigaDiscMart_eq
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {R : ℝ} (hsupp_R : ∀ x, R < |x| → φ x = 0)
    (n : ℕ) (hRn : R ≤ (n : ℝ)) (t : ℝ≥0) (ω : ShigaCoin) :
    let N : ℕ := shigaStepsPerUnit b M_h n
    let δ : ℝ := shigaStepSize b M_h n
    let m : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊ + 1
    let t_n : ℝ≥0 := shigaGridTime b M_h n m
    let g_tay : ℝ → ℝ := fun x ↦ shigaHeatFlow δ φ x - φ x - δ * deriv (deriv φ) x
    shigaCanMart γ u₀ b h M_h n φ t ω - shigaDiscMart γ u₀ b h M_h n φ m ω =
      ((∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x) -
        (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n t ω x * φ x)) +
      ((∫ x : ℝ, shigaInterpU γ u₀ b h M_h n t ω x * φ x) -
        (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n t_n ω x * φ x)) +
      ((∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume)) +
      (∫ s in Set.Ioc t t_n,
        (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume) +
      (-(δ / 2) * ((∫ x : ℝ, shigaDiscU γ u₀ b h M_h n m ω x * deriv (deriv φ) x) -
        (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n 0 ω x * deriv (deriv φ) x))) +
      (∑ j ∈ range m, ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_tay x) := by
  intro N δ m t_n g_tay
  have hNpos : 1 ≤ N := shigaStepsPerUnit_pos b M_h n
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hNpos).ne'
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hNδ : (N : ℝ) * δ = 1 := by
    rw [show δ = (N : ℝ)⁻¹ from shigaStepSize_eq_inv b M_h n]
    exact mul_inv_cancel₀ hNne
  have ht_le_tn : t ≤ t_n := by
    rw [← NNReal.coe_le_coe]
    have hlt := Nat.lt_floor_add_one ((N : ℝ) * (t : ℝ))
    have hcoe : (t_n : ℝ) = (m : ℝ) * δ := rfl
    rw [hcoe]
    have hm_cast : (m : ℝ) = (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1 := Nat.cast_add_one _
    calc (t : ℝ) = ((N : ℝ) * δ) * (t : ℝ) := by rw [hNδ, one_mul]
      _ = ((N : ℝ) * (t : ℝ)) * δ := by ring
      _ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right (by linarith) hδpos.le
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.1 ((contDiff_succ_iff_deriv (n := 1)).1 hφ2).2.2).2
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  have hinterp_tn : ∀ x, shigaInterpU γ u₀ b h M_h n t_n ω x =
      shigaDiscU γ u₀ b h M_h n m ω x := fun x ↦
    linInterpTime_node hNpos (fun j ↦ shigaDiscU γ u₀ b h M_h n j ω) m
      (shigaGridTime_coe b M_h n m) x
  have htn_pair : ∫ x : ℝ, shigaInterpU γ u₀ b h M_h n t_n ω x * φ x =
      ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n m ω x * φ x :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hinterp_tn x])
  have hinit_eq : ∫ x : ℝ, shigaInitCutoff u₀ n x * φ x = ∫ x : ℝ, u₀ x * φ x := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : |x| ≤ R
    · have hxn : |x| ≤ (n : ℝ) + 1 := by linarith
      rw [shigaInitCutoff_of_abs_le u₀ hxn]
    · rw [hsupp_R x (lt_of_not_ge hx), mul_zero, mul_zero]
  have hpair := shigaDiscU_pairing_eq (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
    hφ hsupp n m ω
  have htrap := shigaInterpU_pairing_timeIntegral_grid (γ := γ) hu₀_cont hu₀_nn b
    hh_meas hh_bdd hφ''_cont hφ''_supp n m ω
  have hcont_P'' : Continuous (fun s : ℝ≥0 ↦
      ∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) :=
    continuous_integral_mul_of_hasCompactSupport
      (continuous_shigaInterpU hu₀_cont hu₀_nn b hh_meas hh_bdd n ω) hφ''_cont hφ''_supp
  have hsplit_Ioc : ∫ s in Set.Ioc (0 : ℝ≥0) t_n,
        (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume =
      (∫ s in Set.Ioc (0 : ℝ≥0) t,
        (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume) +
      (∫ s in Set.Ioc t t_n,
        (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume) := by
    rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral t_n.2,
      setIntegral_Ioc_nnvolume_eq_intervalIntegral t.2,
      setIntegral_Ioc_nnvolume_eq_intervalIntegral ht_le_tn, NNReal.coe_zero]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hcont_P''.comp continuous_real_toNNReal).intervalIntegrable _ _)
      ((hcont_P''.comp continuous_real_toNNReal).intervalIntegrable _ _)).symm
  rw [shigaCanMart_def, htn_pair]
  rw [hinit_eq] at hpair
  dsimp only [g_tay]
  linarith only [hpair, htrap, hsplit_Ioc]

/-- Pointwise squared-error bound combining the 6 error terms `E₁, …, E₆`. -/
private lemma shigaCanMart_sub_shigaDiscMart_sq_bound
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {C_half : ℝ} (hChalf : ∀ x : ℝ, |u₀ x| * exp (-(1 / 2) * |x|) ≤ C_half)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {R : ℝ} (hsupp_R : ∀ x, R < |x| → φ x = 0)
    (hsupp''_R : ∀ x, R < |x| → deriv (deriv φ) x = 0)
    {T n : ℕ} {t : ℝ≥0} (htT : (t : ℝ) ≤ (T : ℝ)) (hRn : R ≤ (n : ℝ))
    {ε η_init : ℝ} (hε72 : 0 < ε / 72) (hη0 : 0 < η_init)
    (hη_Iφ : η_init * (∫ x : ℝ, |φ x|) ≤ √(ε / 72) / 3)
    (hη_Iφ'' : η_init * ((T : ℝ) * ∫ x : ℝ, |deriv (deriv φ) x|) ≤ √(ε / 72) / 3)
    (hinit_unif : ∀ s : ℝ≥0, (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ) → ∀ x : ℝ,
      |x| ≤ R →
      |shigaInterpInit u₀ b M_h n s x - shigaHeatFlow (s : ℝ) u₀ x| ≤ η_init / 2)
    (hheat_shift : ∀ x : ℝ, |x| ≤ R →
      |shigaHeatFlow (t : ℝ) u₀ x -
        shigaHeatFlow ((shigaGridTime b M_h n (⌊(shigaStepsPerUnit b M_h n : ℝ) *
          (t : ℝ)⌋₊ + 1) : ℝ≥0) : ℝ) u₀ x| ≤ η_init / 2)
    (ω : ShigaCoin) :
    let N : ℕ := shigaStepsPerUnit b M_h n
    let δ : ℝ := shigaStepSize b M_h n
    let k : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊
    let m : ℕ := k + 1
    let t_n : ℝ≥0 := shigaGridTime b M_h n m
    let Zsh : ℝ := ∫ x : ℝ, (shigaInterpZ γ u₀ b h M_h n t ω x -
      shigaInterpZ γ u₀ b h M_h n t_n ω x) * φ x
    let a'' : ℕ → ℝ := fun j ↦
      ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * deriv (deriv φ) x
    let tay : ℕ → ℝ := fun j ↦ ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x *
      (shigaHeatFlow δ φ x - φ x - δ * deriv (deriv φ) x)
    (shigaCanMart γ u₀ b h M_h n φ t ω - shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2 ≤
      6 * ((ε / 72 + ε / 144 + ε / 72) + 2 * Zsh ^ 2 +
        2 * δ ^ 2 * ((a'' k) ^ 2 + (a'' m) ^ 2) +
        (δ ^ 2 / 2) * ((a'' m) ^ 2 + (a'' 0) ^ 2) +
        (m : ℝ) * ∑ j ∈ range m, (tay j) ^ 2) := by
  intro N δ k m t_n Zsh a'' tay
  have hNpos : 1 ≤ N := shigaStepsPerUnit_pos b M_h n
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hNpos).ne'
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδle1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
  have hNδ : (N : ℝ) * δ = 1 := by
    rw [show δ = (N : ℝ)⁻¹ from shigaStepSize_eq_inv b M_h n]
    exact mul_inv_cancel₀ hNne
  have ht_ge_k : (k : ℝ) / (N : ℝ) ≤ (t : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.2 hNpos), mul_comm]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2)
  have ht_le_tn : t ≤ t_n := by
    rw [← NNReal.coe_le_coe]
    have hlt := Nat.lt_floor_add_one ((N : ℝ) * (t : ℝ))
    have hcoe : (t_n : ℝ) = (m : ℝ) * δ := rfl
    rw [hcoe]
    have hm_cast : (m : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one _
    calc (t : ℝ) = ((N : ℝ) * δ) * (t : ℝ) := by rw [hNδ, one_mul]
      _ = ((N : ℝ) * (t : ℝ)) * δ := by ring
      _ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right (by linarith) hδpos.le
  have htn_sub_t : (t_n : ℝ) - (t : ℝ) ≤ δ := by
    have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2)
    have hcoe : (t_n : ℝ) = (m : ℝ) * δ := rfl
    have hm_cast : (m : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one _
    rw [hcoe, hm_cast, add_mul, one_mul]
    have h1 : (k : ℝ) * δ ≤ (t : ℝ) := by
      calc (k : ℝ) * δ ≤ ((N : ℝ) * (t : ℝ)) * δ :=
            mul_le_mul_of_nonneg_right hfl hδpos.le
        _ = ((N : ℝ) * δ) * (t : ℝ) := by ring
        _ = (t : ℝ) := by rw [hNδ, one_mul]
    linarith
  have htn_le : (t_n : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by push_cast; linarith
  have ht_le_T1 : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.1 ((contDiff_succ_iff_deriv (n := 1)).1 hφ2).2.2).2
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  have hIφ_int : Integrable (fun x : ℝ ↦ |φ x|) volume :=
    hφ_cont.abs.integrable_of_hasCompactSupport hsupp.abs
  have hIφ''_int : Integrable (fun x : ℝ ↦ |deriv (deriv φ) x|) volume :=
    hφ''_cont.abs.integrable_of_hasCompactSupport hφ''_supp.abs
  set Iφ : ℝ := ∫ x : ℝ, |φ x|
  set Iφ'' : ℝ := ∫ x : ℝ, |deriv (deriv φ) x|
  let E₁ : ℝ := (∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x) -
    (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n t ω x * φ x)
  let E₂ : ℝ := (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n t ω x * φ x) -
    (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n t_n ω x * φ x)
  let E₃ : ℝ := (∫ s in Set.Ioc (0 : ℝ≥0) t,
      (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume) -
    (∫ s in Set.Ioc (0 : ℝ≥0) t,
      (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume)
  let E₄ : ℝ := ∫ s in Set.Ioc t t_n,
    (∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume
  let E₅ : ℝ := -(δ / 2) * (a'' m - a'' 0)
  let E₆ : ℝ := ∑ j ∈ range m, tay j
  have hdecomp := shigaCanMart_sub_shigaDiscMart_eq (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
    hφ hsupp hsupp_R n hRn t ω
  have hE₁_sq : E₁ ^ 2 ≤ ε / 72 := by
    have h1 : Integrable (fun x : ℝ ↦ shigaCanU γ u₀ b h M_h n t ω x * φ x) volume :=
      (((continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω).comp
        (continuous_const.prodMk continuous_id)).mul hφ_cont).integrable_of_hasCompactSupport
        hsupp.mul_left
    have h2 : Integrable (fun x : ℝ ↦ shigaInterpU γ u₀ b h M_h n t ω x * φ x) volume :=
      (((continuous_shigaInterpU hu₀_cont hu₀_nn b hh_meas hh_bdd n ω).comp
        (continuous_const.prodMk continuous_id)).mul hφ_cont).integrable_of_hasCompactSupport
        hsupp.mul_left
    have hE1_abs : |E₁| ≤ (η_init / 2) * Iφ := by
      dsimp only [E₁]
      rw [← integral_sub h1 h2]
      calc |∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x * φ x -
              shigaInterpU γ u₀ b h M_h n t ω x * φ x)|
          ≤ ∫ x : ℝ, |shigaCanU γ u₀ b h M_h n t ω x * φ x -
              shigaInterpU γ u₀ b h M_h n t ω x * φ x| := abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ, (η_init / 2) * |φ x| := by
            refine integral_mono (h1.sub h2).abs (hIφ_int.const_mul _) fun x ↦ ?_
            by_cases hx : |x| ≤ R
            · rw [← sub_mul, abs_mul]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              refine (abs_shigaCanU_sub_shigaInterpU_le hu₀_cont hu₀_nn b hh_meas hh_bdd
                n t ω x).trans ?_
              rw [abs_sub_comm]; exact hinit_unif t ht_le_T1 x hx
            · rw [hsupp_R x (lt_of_not_ge hx)]; simp
        _ = (η_init / 2) * Iφ := integral_const_mul _ _
    have hle : |E₁| ≤ √(ε / 72) := by
      have hsq0 : 0 ≤ √(ε / 72) := Real.sqrt_nonneg _
      have hrew : (η_init / 2) * Iφ = (1 / 2) * (η_init * Iφ) := by ring
      linarith only [hE1_abs, hrew, hη_Iφ, hsq0]
    calc E₁ ^ 2 = |E₁| ^ 2 := (sq_abs _).symm
      _ ≤ (√(ε / 72)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = ε / 72 := Real.sq_sqrt hε72.le
  have hE₂_sq : E₂ ^ 2 ≤ ε / 144 + 2 * Zsh ^ 2 := by
    have hint_t : Integrable (fun x : ℝ ↦
        shigaInterpU γ u₀ b h M_h n t ω x * φ x) volume :=
      (((continuous_shigaInterpU hu₀_cont hu₀_nn b hh_meas hh_bdd n ω).comp
        (continuous_const.prodMk continuous_id)).mul hφ_cont).integrable_of_hasCompactSupport
        hsupp.mul_left
    have hint_tn : Integrable (fun x : ℝ ↦
        shigaInterpU γ u₀ b h M_h n t_n ω x * φ x) volume :=
      (((continuous_shigaInterpU hu₀_cont hu₀_nn b hh_meas hh_bdd n ω).comp
        (continuous_const.prodMk continuous_id)).mul hφ_cont).integrable_of_hasCompactSupport
        hsupp.mul_left
    have hint_Z : Integrable (fun x : ℝ ↦ (shigaInterpZ γ u₀ b h M_h n t ω x -
        shigaInterpZ γ u₀ b h M_h n t_n ω x) * φ x) volume :=
      ((((continuous_shigaInterpZ hu₀_cont hu₀_nn b hh_meas hh_bdd n ω).comp
          (continuous_const.prodMk continuous_id)).sub
        ((continuous_shigaInterpZ hu₀_cont hu₀_nn b hh_meas hh_bdd n ω).comp
          (continuous_const.prodMk continuous_id))).mul hφ_cont).integrable_of_hasCompactSupport
        hsupp.mul_left
    have hint_I : Integrable (fun x : ℝ ↦ (shigaInterpInit u₀ b M_h n t x -
        shigaInterpInit u₀ b M_h n t_n x) * φ x) volume := by
      refine ((hint_t.sub hint_tn).sub hint_Z).congr (.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply]
      rw [shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n t ω x,
        shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n t_n ω x]
      ring
    set detI : ℝ := ∫ x : ℝ, (shigaInterpInit u₀ b M_h n t x -
      shigaInterpInit u₀ b M_h n t_n x) * φ x
    have hE2_eq : E₂ = detI + Zsh := by
      dsimp only [E₂, detI, Zsh]
      rw [← integral_sub hint_t hint_tn, ← integral_add hint_I hint_Z]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n t ω x,
        shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n t_n ω x]
      ring
    have hdet : |detI| ≤ (3 / 2 * η_init) * Iφ := by
      calc |detI|
          ≤ ∫ x : ℝ, |(shigaInterpInit u₀ b M_h n t x -
              shigaInterpInit u₀ b M_h n t_n x) * φ x| := abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ, (3 / 2 * η_init) * |φ x| := by
            refine integral_mono hint_I.abs (hIφ_int.const_mul _) fun x ↦ ?_
            by_cases hx : |x| ≤ R
            · rw [abs_mul]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have h1 := hinit_unif t ht_le_T1 x hx
              have h2 := hinit_unif t_n htn_le x hx
              have h3 := hheat_shift x hx
              have htri1 := abs_sub_le (shigaInterpInit u₀ b M_h n t x)
                (shigaHeatFlow (t : ℝ) u₀ x) (shigaInterpInit u₀ b M_h n t_n x)
              have htri2 := abs_sub_le (shigaHeatFlow (t : ℝ) u₀ x)
                (shigaHeatFlow (t_n : ℝ) u₀ x) (shigaInterpInit u₀ b M_h n t_n x)
              rw [abs_sub_comm (shigaHeatFlow (t_n : ℝ) u₀ x)] at htri2
              linarith only [h1, h2, h3, htri1, htri2]
            · rw [hsupp_R x (lt_of_not_ge hx)]; simp
        _ = (3 / 2 * η_init) * Iφ := integral_const_mul _ _
    have hdet_sq : 2 * detI ^ 2 ≤ ε / 144 := by
      have hle : |detI| ≤ √(ε / 72) / 2 := by
        have hrew : (3 / 2 * η_init) * Iφ = (3 / 2) * (η_init * Iφ) := by ring
        linarith only [hdet, hrew, hη_Iφ]
      calc 2 * detI ^ 2 = 2 * |detI| ^ 2 := by rw [sq_abs]
        _ ≤ 2 * (√(ε / 72) / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hle 2) (by norm_num)
        _ = ε / 144 := by rw [div_pow, Real.sq_sqrt hε72.le]; ring
    have hsq2 : (detI + Zsh) ^ 2 ≤ 2 * detI ^ 2 + 2 * Zsh ^ 2 := by
      nlinarith only [sq_nonneg (detI - Zsh)]
    rw [hE2_eq]; linarith only [hsq2, hdet_sq]
  have hE₃_sq : E₃ ^ 2 ≤ ε / 72 := by
    have hcont1 : Continuous (fun s : ℝ≥0 ↦
        ∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) :=
      continuous_integral_mul_of_hasCompactSupport
        (continuous_shigaInterpU hu₀_cont hu₀_nn b hh_meas hh_bdd n ω) hφ''_cont hφ''_supp
    have hcont2 : Continuous (fun s : ℝ≥0 ↦
        ∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) :=
      continuous_integral_mul_of_hasCompactSupport
        (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω)
        hφ''_cont hφ''_supp
    have hi1 : IntegrableOn (fun s : ℝ≥0 ↦
        ∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x)
        (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
      hcont1.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun s : ℝ≥0 ↦
        ∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x)
        (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
      hcont2.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
    have hpt_s : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t,
        |(∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) -
          (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x)| ≤
          (η_init / 2) * Iφ'' := fun s hs ↦ by
      have hsT : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (NNReal.coe_le_coe.2 hs.2).trans ht_le_T1
      have h1 : Integrable (fun x : ℝ ↦
          shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) volume :=
        (((continuous_shigaInterpU hu₀_cont hu₀_nn b hh_meas hh_bdd n ω).comp
          (continuous_const.prodMk continuous_id)).mul hφ''_cont).integrable_of_hasCompactSupport
          hφ''_supp.mul_left
      have h2 : Integrable (fun x : ℝ ↦
          shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) volume :=
        (((continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω).comp
          (continuous_const.prodMk continuous_id)).mul hφ''_cont).integrable_of_hasCompactSupport
          hφ''_supp.mul_left
      rw [← integral_sub h1 h2]
      calc |∫ x : ℝ, (shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x -
              shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x)|
          ≤ ∫ x : ℝ, |shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x -
              shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ, (η_init / 2) * |deriv (deriv φ) x| := by
            refine integral_mono (h1.sub h2).abs (hIφ''_int.const_mul _) fun x ↦ ?_
            by_cases hx : |x| ≤ R
            · rw [← sub_mul, abs_mul, abs_sub_comm (shigaInterpU γ u₀ b h M_h n s ω x)]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              refine (abs_shigaCanU_sub_shigaInterpU_le hu₀_cont hu₀_nn b hh_meas hh_bdd
                n s ω x).trans ?_
              rw [abs_sub_comm]; exact hinit_unif s hsT x hx
            · rw [hsupp''_R x (lt_of_not_ge hx)]; simp
        _ = (η_init / 2) * Iφ'' := integral_const_mul _ _
    have hE3_abs : |E₃| ≤ (η_init / 2) * ((T : ℝ) * Iφ'') := by
      dsimp only [E₃]
      rw [← integral_sub hi1 hi2]
      calc |∫ s in Set.Ioc (0 : ℝ≥0) t,
              ((∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) -
                (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x)) ∂nnvolume|
          ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t,
              |(∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) -
                (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x)|
                ∂nnvolume := abs_integral_le_integral_abs
        _ ≤ ∫ _s in Set.Ioc (0 : ℝ≥0) t, (η_init / 2) * Iφ'' ∂nnvolume :=
            setIntegral_mono_on (hi1.sub hi2).abs (integrableOn_const (by simp))
              measurableSet_Ioc hpt_s
        _ = (t : ℝ) * ((η_init / 2) * Iφ'') := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, TauCeti.nnvolume_Ioc, tsub_zero]
            simp
        _ ≤ (T : ℝ) * ((η_init / 2) * Iφ'') :=
            mul_le_mul_of_nonneg_right htT
              (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _))
        _ = (η_init / 2) * ((T : ℝ) * Iφ'') := by ring
    have hle : |E₃| ≤ √(ε / 72) := by
      have hsq0 : 0 ≤ √(ε / 72) := Real.sqrt_nonneg _
      have hrew : (η_init / 2) * ((T : ℝ) * Iφ'') =
          (1 / 2) * (η_init * ((T : ℝ) * Iφ'')) := by ring
      linarith only [hE3_abs, hrew, hη_Iφ'', hsq0]
    calc E₃ ^ 2 = |E₃| ^ 2 := (sq_abs _).symm
      _ ≤ (√(ε / 72)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = ε / 72 := Real.sq_sqrt hε72.le
  have hE₄_sq : E₄ ^ 2 ≤ 2 * δ ^ 2 * ((a'' k) ^ 2 + (a'' m) ^ 2) := by
    have hcont : Continuous (fun s : ℝ≥0 ↦
        ∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) :=
      continuous_integral_mul_of_hasCompactSupport
        (continuous_shigaInterpU hu₀_cont hu₀_nn b hh_meas hh_bdd n ω) hφ''_cont hφ''_supp
    have hint_Ioc : IntegrableOn (fun s : ℝ≥0 ↦
        ∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x)
        (Set.Ioc t t_n) nnvolume :=
      hcont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
    have hint_k : Integrable (fun x : ℝ ↦
        shigaDiscU γ u₀ b h M_h n k ω x * deriv (deriv φ) x) volume :=
      ((continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n k ω).mul hφ''_cont)
        |>.integrable_of_hasCompactSupport hφ''_supp.mul_left
    have hint_m : Integrable (fun x : ℝ ↦
        shigaDiscU γ u₀ b h M_h n m ω x * deriv (deriv φ) x) volume :=
      ((continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω).mul hφ''_cont)
        |>.integrable_of_hasCompactSupport hφ''_supp.mul_left
    have hpt_s : ∀ s ∈ Set.Ioc t t_n,
        |∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x| ≤
          |a'' k| + |a'' m| := fun s hs ↦ by
      have hs_lo : (k : ℝ) / (N : ℝ) ≤ (s : ℝ) :=
        ht_ge_k.trans (NNReal.coe_le_coe.2 hs.1.le)
      have hs_hi : (s : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ) := by
        have hcoe : (t_n : ℝ) = ((k : ℝ) + 1) / (N : ℝ) := by
          rw [shigaGridTime_coe, Nat.cast_add_one]
        exact (NNReal.coe_le_coe.2 hs.2).trans_eq hcoe
      set α : ℝ := (N : ℝ) * (s : ℝ) - (k : ℝ)
      have hα0 : 0 ≤ α := by
        dsimp only [α]
        have h1 := (div_le_iff₀ (Nat.cast_pos.2 hNpos)).1 hs_lo
        linarith only [h1]
      have hα1 : α ≤ 1 := by
        dsimp only [α]
        have h1 := (le_div_iff₀ (Nat.cast_pos.2 hNpos)).1 hs_hi
        linarith only [h1]
      have hlin : ∀ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x =
          (1 - α) * (shigaDiscU γ u₀ b h M_h n k ω x * deriv (deriv φ) x) +
            α * (shigaDiscU γ u₀ b h M_h n m ω x * deriv (deriv φ) x) := fun x ↦ by
        have hI : shigaInterpU γ u₀ b h M_h n s ω x =
            linInterpTime N (fun j ↦ shigaDiscU γ u₀ b h M_h n j ω) s x := rfl
        rw [hI, linInterpTime_eq_on_Icc hNpos _ k hs_lo hs_hi x]
        dsimp only [α, m]; ring
      simp_rw [hlin]
      rw [integral_add (hint_k.const_mul _) (hint_m.const_mul _),
        integral_const_mul, integral_const_mul]
      calc |(1 - α) * a'' k + α * a'' m|
          ≤ |(1 - α) * a'' k| + |α * a'' m| := abs_add_le _ _
        _ = (1 - α) * |a'' k| + α * |a'' m| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hα1]), abs_of_nonneg hα0]
        _ ≤ 1 * |a'' k| + 1 * |a'' m| :=
            add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hα0]) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hα1 (abs_nonneg _))
        _ = |a'' k| + |a'' m| := by ring
    have hE4_abs : |E₄| ≤ δ * (|a'' k| + |a'' m|) := by
      calc |E₄|
          ≤ ∫ s in Set.Ioc t t_n,
              |∫ x : ℝ, shigaInterpU γ u₀ b h M_h n s ω x * deriv (deriv φ) x|
                ∂nnvolume := abs_integral_le_integral_abs
        _ ≤ ∫ _s in Set.Ioc t t_n, (|a'' k| + |a'' m|) ∂nnvolume :=
            setIntegral_mono_on hint_Ioc.abs (integrableOn_const (by simp))
              measurableSet_Ioc hpt_s
        _ = ((t_n : ℝ) - (t : ℝ)) * (|a'' k| + |a'' m|) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, TauCeti.nnvolume_Ioc,
              ENNReal.coe_toReal, NNReal.coe_sub ht_le_tn]
        _ ≤ δ * (|a'' k| + |a'' m|) :=
            mul_le_mul_of_nonneg_right htn_sub_t (by positivity)
    have hsq2 : (|a'' k| + |a'' m|) ^ 2 ≤ 2 * ((a'' k) ^ 2 + (a'' m) ^ 2) := by
      have h1 : (|a'' k| + |a'' m|) ^ 2 ≤ 2 * (|a'' k| ^ 2 + |a'' m| ^ 2) := by
        nlinarith only [sq_nonneg (|a'' k| - |a'' m|)]
      simpa [sq_abs] using h1
    calc E₄ ^ 2 = |E₄| ^ 2 := (sq_abs _).symm
      _ ≤ (δ * (|a'' k| + |a'' m|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hE4_abs 2
      _ = δ ^ 2 * (|a'' k| + |a'' m|) ^ 2 := by ring
      _ ≤ δ ^ 2 * (2 * ((a'' k) ^ 2 + (a'' m) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq2 (sq_nonneg δ)
      _ = 2 * δ ^ 2 * ((a'' k) ^ 2 + (a'' m) ^ 2) := by ring
  have hE₅_sq : E₅ ^ 2 ≤ (δ ^ 2 / 2) * ((a'' m) ^ 2 + (a'' 0) ^ 2) := by
    have h1 : (a'' m - a'' 0) ^ 2 ≤ 2 * ((a'' m) ^ 2 + (a'' 0) ^ 2) := by
      nlinarith only [sq_nonneg (a'' m + a'' 0)]
    calc E₅ ^ 2 = (δ ^ 2 / 4) * (a'' m - a'' 0) ^ 2 := by dsimp only [E₅]; ring
      _ ≤ (δ ^ 2 / 4) * (2 * ((a'' m) ^ 2 + (a'' 0) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (δ ^ 2 / 2) * ((a'' m) ^ 2 + (a'' 0) ^ 2) := by ring
  have hE₆_sq : E₆ ^ 2 ≤ (m : ℝ) * ∑ j ∈ range m, (tay j) ^ 2 := by
    have h1 : |E₆| ≤ ∑ j ∈ range m, |tay j| := Finset.abs_sum_le_sum_abs _ _
    have hfin := finset_sum_pow_le_sum_pow_mul (range m) (w := fun _ ↦ (1 : ℝ))
      (a := fun j ↦ |tay j|) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ abs_nonneg _)
      (p := 2) (by omega)
    simp only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.reduceSub, pow_one,
      sq_abs] at hfin
    calc E₆ ^ 2 = |E₆| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j ∈ range m, |tay j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (m : ℝ) * ∑ j ∈ range m, (tay j) ^ 2 := hfin
  have hsq6 : (E₁ + E₂ + E₃ + E₄ + E₅ + E₆) ^ 2 ≤
      6 * (E₁ ^ 2 + E₂ ^ 2 + E₃ ^ 2 + E₄ ^ 2 + E₅ ^ 2 + E₆ ^ 2) := by
    nlinarith only [sq_nonneg (E₁ - E₂), sq_nonneg (E₁ - E₃), sq_nonneg (E₁ - E₄),
      sq_nonneg (E₁ - E₅), sq_nonneg (E₁ - E₆), sq_nonneg (E₂ - E₃),
      sq_nonneg (E₂ - E₄), sq_nonneg (E₂ - E₅), sq_nonneg (E₂ - E₆),
      sq_nonneg (E₃ - E₄), sq_nonneg (E₃ - E₅), sq_nonneg (E₃ - E₆),
      sq_nonneg (E₄ - E₅), sq_nonneg (E₄ - E₆), sq_nonneg (E₅ - E₆)]
  have hM : shigaCanMart γ u₀ b h M_h n φ t ω - shigaDiscMart γ u₀ b h M_h n φ m ω =
      E₁ + E₂ + E₃ + E₄ + E₅ + E₆ := hdecomp
  rw [hM]
  linarith only [hsq6, hE₁_sq, hE₂_sq, hE₃_sq, hE₄_sq, hE₅_sq, hE₆_sq]

/-- `L²` convergence `E[(shigaCanMart ... t - shigaDiscMart ... (⌊N_n t⌋ + 1)) ^ 2] → 0` for
any smooth compactly supported test function `φ` and fixed `t : ℝ≥0`. -/
theorem tendsto_integral_sq_shigaCanMart_sub_shigaDiscMart
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (t : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω -
        shigaDiscMart γ u₀ b h M_h n φ
          (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1) ω) ^ 2
        ∂shigaCoinMeasure) atTop (𝓝 0) := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  set T : ℕ := ⌈(t : ℝ)⌉₊ + 1
  have htT : (t : ℝ) ≤ (T : ℝ) := by
    have h1 : (t : ℝ) ≤ (⌈(t : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (T : ℝ) = (⌈(t : ℝ)⌉₊ : ℝ) + 1 := Nat.cast_add_one _
    linarith
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.1 ((contDiff_succ_iff_deriv (n := 1)).1 hφ2).2.2).2
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  obtain ⟨R₀, hR₀⟩ :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hsupp.isBounded
  set R : ℝ := max R₀ 0
  have hsupp_R : ∀ x, R < |x| → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hbx := hR₀ hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hbx
      linarith [le_max_left R₀ 0]
  have hsupp''_R : ∀ x, R < |x| → deriv (deriv φ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hmem' : x ∈ tsupport φ :=
        (tsupport_deriv_subset (f := deriv φ) hmem |> tsupport_deriv_subset (f := φ))
      have hbx := hR₀ hmem'
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hbx
      linarith [le_max_left R₀ 0]
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨CU, hCU0, hCU⟩ :=
    shigaDiscU_pairing_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum (T + 1) (p := 1) le_rfl
  obtain ⟨Cφ'', hCφ''0, hCφ''⟩ :=
    exists_abs_le_exp_neg_of_hasCompactSupport hφ''_cont hφ''_supp
  obtain ⟨Ctay, hCtay0, hCtay⟩ := shigaHeatFlow_taylor_bound hφ hsupp
  set Iφ : ℝ := ∫ x : ℝ, |φ x|
  set Iφ'' : ℝ := ∫ x : ℝ, |deriv (deriv φ) x|
  have hIφ0 : 0 ≤ Iφ := integral_nonneg fun _ ↦ abs_nonneg _
  have hIφ''0 : 0 ≤ Iφ'' := integral_nonneg fun _ ↦ abs_nonneg _
  have huc_heat : UniformContinuousOn
      (fun p : ℝ≥0 × ℝ ↦ shigaHeatFlow (p.1 : ℝ) u₀ p.2)
      (Set.Icc (0 : ℝ≥0) ((T + 1 : ℕ) : ℝ≥0) ×ˢ Set.Icc (-R) R) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_shigaHeatFlow_of_tempered hu₀_cont hChalf).continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε72 : 0 < ε / 72 := by linarith
  set η_init : ℝ := √(ε / 72) / (3 * max 1 (Iφ + (T : ℝ) * Iφ''))
  have hη_init : 0 < η_init := by positivity
  obtain ⟨N₁, hN₁⟩ :=
    shigaInterpInit_tendsto_uniform hu₀_cont hChalf b M_h (T + 1) (R := R)
      (ε := η_init / 2) (by linarith)
  rw [Metric.uniformContinuousOn_iff] at huc_heat
  obtain ⟨ρ_hc, hρ_hc, huc_ρ⟩ := huc_heat (η_init / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ρ_hc)
  obtain ⟨N₃, hN₃⟩ :=
    tendsto_integral_sq_shigaInterpZ_pairing_shift hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφ_cont hsupp (T + 1) (ε / 144) (by linarith)
  obtain ⟨N₄, hN₄⟩ := exists_nat_ge R
  set B_tail : ℝ := (2 * Cφ'') ^ 2 * CU * 2
  set B_tay : ℝ := ((T : ℝ) + 1) ^ 2 * ((2 * Ctay) ^ 2 * CU * 2)
  set B_δ : ℝ := max 1 (max (4 * B_tail) B_tay)
  have hB_δ0 : 0 < B_δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N₅, hN₅⟩ := exists_nat_gt (√(B_δ / (ε / 72)))
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) N₅), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hn
  have hn4 : N₄ ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) hn
  have hn5 : N₅ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hRn : R ≤ (n : ℝ) := hN₄.trans (by exact_mod_cast hn4)
  set N : ℕ := shigaStepsPerUnit b M_h n
  set δ : ℝ := shigaStepSize b M_h n
  have hNpos : 1 ≤ N := shigaStepsPerUnit_pos b M_h n
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hNpos).ne'
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδle1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
  have hδle_inv : δ ≤ 1 / ((n : ℝ) + 1) := shigaStepSize_le_inv b M_h n
  have hNδ : (N : ℝ) * δ = 1 := by
    rw [show δ = (N : ℝ)⁻¹ from shigaStepSize_eq_inv b M_h n]
    exact mul_inv_cancel₀ hNne
  set k : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊
  set m : ℕ := k + 1
  set t_n : ℝ≥0 := shigaGridTime b M_h n m
  have ht_le_tn : t ≤ t_n := by
    rw [← NNReal.coe_le_coe]
    have hlt := Nat.lt_floor_add_one ((N : ℝ) * (t : ℝ))
    have hcoe : (t_n : ℝ) = (m : ℝ) * δ := rfl
    rw [hcoe]
    have hm_cast : (m : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one _
    calc (t : ℝ) = ((N : ℝ) * δ) * (t : ℝ) := by rw [hNδ, one_mul]
      _ = ((N : ℝ) * (t : ℝ)) * δ := by ring
      _ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right (by linarith) hδpos.le
  have htn_sub_t : (t_n : ℝ) - (t : ℝ) ≤ δ := by
    have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2)
    have hcoe : (t_n : ℝ) = (m : ℝ) * δ := rfl
    have hm_cast : (m : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one _
    rw [hcoe, hm_cast, add_mul, one_mul]
    have h1 : (k : ℝ) * δ ≤ (t : ℝ) := by
      calc (k : ℝ) * δ ≤ ((N : ℝ) * (t : ℝ)) * δ :=
            mul_le_mul_of_nonneg_right hfl hδpos.le
        _ = ((N : ℝ) * δ) * (t : ℝ) := by ring
        _ = (t : ℝ) := by rw [hNδ, one_mul]
    linarith
  have htn_le : (t_n : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by push_cast; linarith
  have ht_le_T1 : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hm_le : m ≤ (T + 1) * N := by
    have h1 : k ≤ T * N := Nat.floor_le_of_le (by
      push_cast; rw [mul_comm (T : ℝ)]
      exact mul_le_mul_of_nonneg_left htT (Nat.cast_nonneg N))
    rw [Nat.add_mul, one_mul]; omega
  have hk_le : k ≤ (T + 1) * N := (Nat.le_succ k).trans hm_le
  have hδ_lt_ρ : δ < ρ_hc := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN2' : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    calc δ ≤ 1 / ((n : ℝ) + 1) := hδle_inv
      _ < ρ_hc := by
          rw [div_lt_iff₀ hn1_pos]
          have h1 : 1 / ρ_hc < (n : ℝ) + 1 := by linarith
          exact ((div_lt_iff₀ hρ_hc).1 h1).trans_eq (mul_comm _ _)
  have hδsq_B : δ ^ 2 * B_δ < ε / 72 := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN5' : (N₅ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    have hgt : √(B_δ / (ε / 72)) < (n : ℝ) + 1 := by linarith
    have hsq : B_δ / (ε / 72) < ((n : ℝ) + 1) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h1
    have h2 : B_δ < (ε / 72) * ((n : ℝ) + 1) ^ 2 :=
      ((div_lt_iff₀ hε72).1 hsq).trans_eq (mul_comm _ _)
    calc δ ^ 2 * B_δ ≤ (1 / ((n : ℝ) + 1)) ^ 2 * B_δ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδpos.le hδle_inv 2) hB_δ0.le
      _ = B_δ / ((n : ℝ) + 1) ^ 2 := by rw [one_div, inv_pow, inv_mul_eq_div]
      _ < ε / 72 := (div_lt_iff₀ (pow_pos hn1_pos 2)).2 h2
  have hη_Iφ : η_init * Iφ ≤ √(ε / 72) / 3 := by
    have hmax : Iφ ≤ max 1 (Iφ + (T : ℝ) * Iφ'') :=
      le_trans (le_add_of_nonneg_right (by positivity)) (le_max_right _ _)
    have hdiv : Iφ / max 1 (Iφ + (T : ℝ) * Iφ'') ≤ 1 :=
      (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).2 hmax
    calc η_init * Iφ = (√(ε / 72) / 3) * (Iφ / max 1 (Iφ + (T : ℝ) * Iφ'')) := by
          dsimp only [η_init]; ring
      _ ≤ (√(ε / 72) / 3) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = √(ε / 72) / 3 := mul_one _
  have hη_Iφ'' : η_init * ((T : ℝ) * Iφ'') ≤ √(ε / 72) / 3 := by
    have hmax : (T : ℝ) * Iφ'' ≤ max 1 (Iφ + (T : ℝ) * Iφ'') :=
      le_trans (le_add_of_nonneg_left hIφ0) (le_max_right _ _)
    have hdiv : ((T : ℝ) * Iφ'') / max 1 (Iφ + (T : ℝ) * Iφ'') ≤ 1 :=
      (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).2 hmax
    calc η_init * ((T : ℝ) * Iφ'') =
          (√(ε / 72) / 3) * (((T : ℝ) * Iφ'') / max 1 (Iφ + (T : ℝ) * Iφ'')) := by
          dsimp only [η_init]; ring
      _ ≤ (√(ε / 72) / 3) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = √(ε / 72) / 3 := mul_one _
  have hheat_shift : ∀ x : ℝ, |x| ≤ R →
      |shigaHeatFlow (t : ℝ) u₀ x - shigaHeatFlow (t_n : ℝ) u₀ x| ≤
        η_init / 2 := fun x hx ↦ by
    have hdist : dist (t, x) (t_n, x) < ρ_hc := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, NNReal.dist_eq,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht_le_tn))]
      exact htn_sub_t.trans_lt hδ_lt_ρ
    have ht_mem : t ∈ Set.Icc (0 : ℝ≥0) ((T + 1 : ℕ) : ℝ≥0) :=
      ⟨t.2, by rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact ht_le_T1⟩
    have htn_mem : t_n ∈ Set.Icc (0 : ℝ≥0) ((T + 1 : ℕ) : ℝ≥0) :=
      ⟨t_n.2, by rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact htn_le⟩
    exact (huc_ρ (t, x) ⟨ht_mem, abs_le.1 hx⟩ (t_n, x) ⟨htn_mem, abs_le.1 hx⟩ hdist).le
  let g_tay : ℝ → ℝ := fun x ↦ shigaHeatFlow δ φ x - φ x - δ * deriv (deriv φ) x
  have hg_tay_cont : Continuous g_tay := by
    obtain ⟨Mφ, hMφ⟩ := hφ_cont.bounded_above_of_compact_support hsupp
    exact ((continuous_shigaHeatFlow_space_of_bounded hδpos hφ_cont.aestronglyMeasurable
      (M := Mφ) fun x ↦ by simpa [Real.norm_eq_abs] using hMφ x).sub hφ_cont).sub
      (continuous_const.mul hφ''_cont)
  have hg_tay_le : ∀ x, |g_tay x| ≤ (Ctay * δ ^ 2) * exp (-|x|) := fun x ↦
    hCtay δ ⟨hδpos.le, hδle1⟩ x
  let Zsh : ShigaCoin → ℝ := fun ω ↦
    ∫ x : ℝ, (shigaInterpZ γ u₀ b h M_h n t ω x -
      shigaInterpZ γ u₀ b h M_h n t_n ω x) * φ x
  let a'' : ℕ → ShigaCoin → ℝ := fun j ω ↦
    ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * deriv (deriv φ) x
  let tay : ℕ → ShigaCoin → ℝ := fun j ω ↦
    ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n j ω x * g_tay x
  have hpt_all : ∀ ω,
      (shigaCanMart γ u₀ b h M_h n φ t ω - shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2 ≤
        6 * ((ε / 72 + ε / 144 + ε / 72) + 2 * (Zsh ω) ^ 2 +
          2 * δ ^ 2 * ((a'' k ω) ^ 2 + (a'' m ω) ^ 2) +
          (δ ^ 2 / 2) * ((a'' m ω) ^ 2 + (a'' 0 ω) ^ 2) +
          (m : ℝ) * ∑ j ∈ range m, (tay j ω) ^ 2) := fun ω ↦
    shigaCanMart_sub_shigaDiscMart_sq_bound hu₀_cont hu₀_nn hChalf b hh_meas hh_bdd
      hφ hsupp hsupp_R hsupp''_R htT hRn hε72 hη_init hη_Iφ hη_Iφ''
      (fun s hs x hx ↦ (hN₁ n hn1 s hs x hx).le) hheat_shift ω
  have hint_lhs : Integrable (fun ω ↦
      (shigaCanMart γ u₀ b h M_h n φ t ω - shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2)
      shigaCoinMeasure := by
    set r_can : ℕ := (T * N + 1) * (2 * (n + 1))
    obtain ⟨F, hF⟩ :=
      shigaCanMart_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T φ htT
    have hM1_meas : Measurable (shigaCanMart γ u₀ b h M_h n φ t) := by
      have heq : shigaCanMart γ u₀ b h M_h n φ t =
          fun ω ↦ F (shigaCoinPrefix (n + 1) r_can ω) := funext hF
      rw [heq]
      exact (measurable_of_finite F).comp (measurable_shigaCoinPrefix (n + 1) r_can)
    obtain ⟨C1, hC1⟩ : ∃ C : ℝ, ∀ ω, |shigaCanMart γ u₀ b h M_h n φ t ω| ≤ C := by
      refine ⟨∑ v : Fin r_can → Bool, |F v|, fun ω ↦ ?_⟩
      rw [hF ω]
      exact Finset.single_le_sum (fun v _ ↦ abs_nonneg (F v)) (Finset.mem_univ _)
    obtain ⟨C2, hC2⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ m
    refine Integrable.of_bound
      ((hM1_meas.sub (factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ m).measurable).pow_const
        2 |>.aestronglyMeasurable) ((C1 + C2) ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : |shigaCanMart γ u₀ b h M_h n φ t ω -
        shigaDiscMart γ u₀ b h M_h n φ m ω| ≤ C1 + C2 :=
      (abs_sub _ _).trans (add_le_add (hC1 ω) (hC2 ω))
    calc (shigaCanMart γ u₀ b h M_h n φ t ω - shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2
        = |shigaCanMart γ u₀ b h M_h n φ t ω - shigaDiscMart γ u₀ b h M_h n φ m ω| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (C1 + C2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hint_Zsh : Integrable (fun ω ↦ (Zsh ω) ^ 2) shigaCoinMeasure := by
    set r_z : ℕ := ((T + 1) * N + 1) * (2 * (n + 1))
    obtain ⟨Φ, hΦ⟩ := shigaInterpU_family_factors_prefix γ u₀ b h M_h n (T + 1)
    have heq : (fun ω ↦ (Zsh ω) ^ 2) = fun ω ↦
        (∫ x : ℝ, ((Φ (shigaCoinPrefix (n + 1) r_z ω) t x -
            shigaInterpInit u₀ b M_h n t x) -
          (Φ (shigaCoinPrefix (n + 1) r_z ω) t_n x -
            shigaInterpInit u₀ b M_h n t_n x)) * φ x) ^ 2 := by
      ext ω; congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← hΦ t ht_le_T1 ω x, ← hΦ t_n htn_le ω x,
        shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n t ω x,
        shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n t_n ω x]
      ring
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r_z fun v ↦
      (∫ x : ℝ, ((Φ v t x - shigaInterpInit u₀ b M_h n t x) -
        (Φ v t_n x - shigaInterpInit u₀ b M_h n t_n x)) * φ x) ^ 2
  have hint_a : ∀ j : ℕ, Integrable (fun ω ↦ (a'' j ω) ^ 2) shigaCoinMeasure := fun j ↦
    integrable_comp_shigaDiscU γ u₀ b h M_h n j
      (fun f ↦ (∫ x : ℝ, f x * deriv (deriv φ) x) ^ 2)
  have hint_tay : ∀ j : ℕ, Integrable (fun ω ↦ (tay j ω) ^ 2) shigaCoinMeasure := fun j ↦
    integrable_comp_shigaDiscU γ u₀ b h M_h n j (fun f ↦ (∫ x : ℝ, f x * g_tay x) ^ 2)
  have hint_sum_tay : Integrable (fun ω ↦ ∑ j ∈ range m, (tay j ω) ^ 2) shigaCoinMeasure :=
    integrable_finsetSum _ fun j _ ↦ hint_tay j
  have hint_t1 : Integrable (fun ω ↦ (ε / 72 + ε / 144 + ε / 72) + 2 * (Zsh ω) ^ 2)
      shigaCoinMeasure := (integrable_const _).add (hint_Zsh.const_mul _)
  have hint_t2 : Integrable (fun ω ↦ 2 * δ ^ 2 * ((a'' k ω) ^ 2 + (a'' m ω) ^ 2))
      shigaCoinMeasure := ((hint_a k).add (hint_a m)).const_mul _
  have hint_t3 : Integrable (fun ω ↦ (δ ^ 2 / 2) * ((a'' m ω) ^ 2 + (a'' 0 ω) ^ 2))
      shigaCoinMeasure := ((hint_a m).add (hint_a 0)).const_mul _
  have hint_t4 : Integrable (fun ω ↦ (m : ℝ) * ∑ j ∈ range m, (tay j ω) ^ 2)
      shigaCoinMeasure := hint_sum_tay.const_mul _
  have hint_t12 : Integrable (fun ω ↦ ((ε / 72 + ε / 144 + ε / 72) + 2 * (Zsh ω) ^ 2) +
      2 * δ ^ 2 * ((a'' k ω) ^ 2 + (a'' m ω) ^ 2)) shigaCoinMeasure :=
    hint_t1.add hint_t2
  have hint_t123 : Integrable (fun ω ↦ (((ε / 72 + ε / 144 + ε / 72) + 2 * (Zsh ω) ^ 2) +
      2 * δ ^ 2 * ((a'' k ω) ^ 2 + (a'' m ω) ^ 2)) +
      (δ ^ 2 / 2) * ((a'' m ω) ^ 2 + (a'' 0 ω) ^ 2)) shigaCoinMeasure :=
    hint_t12.add hint_t3
  have hint_rhs : Integrable (fun ω ↦
      6 * ((ε / 72 + ε / 144 + ε / 72) + 2 * (Zsh ω) ^ 2 +
        2 * δ ^ 2 * ((a'' k ω) ^ 2 + (a'' m ω) ^ 2) +
        (δ ^ 2 / 2) * ((a'' m ω) ^ 2 + (a'' 0 ω) ^ 2) +
        (m : ℝ) * ∑ j ∈ range m, (tay j ω) ^ 2)) shigaCoinMeasure :=
    (hint_t123.add hint_t4).const_mul _
  have hI_Zsh : ∫ ω, (Zsh ω) ^ 2 ∂shigaCoinMeasure < ε / 144 := by
    have hdt : |(t : ℝ) - (t_n : ℝ)| ≤ δ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht_le_tn))]
      exact htn_sub_t
    exact hN₃ n hn3 t t_n ht_le_T1 htn_le hdt
  have hI_a : ∀ j ≤ (T + 1) * N,
      ∫ ω, (a'' j ω) ^ 2 ∂shigaCoinMeasure ≤ B_tail := fun j hj ↦
    hCU n j hj hCφ''0 hφ''_cont.measurable hCφ''
  have hI_E4 : 2 * δ ^ 2 * ((∫ ω, (a'' k ω) ^ 2 ∂shigaCoinMeasure) +
      ∫ ω, (a'' m ω) ^ 2 ∂shigaCoinMeasure) < ε / 72 := by
    calc 2 * δ ^ 2 * ((∫ ω, (a'' k ω) ^ 2 ∂shigaCoinMeasure) +
            ∫ ω, (a'' m ω) ^ 2 ∂shigaCoinMeasure)
        ≤ 2 * δ ^ 2 * (B_tail + B_tail) :=
          mul_le_mul_of_nonneg_left (add_le_add (hI_a k hk_le) (hI_a m hm_le)) (by positivity)
      _ = δ ^ 2 * (4 * B_tail) := by ring
      _ ≤ δ ^ 2 * B_δ :=
          mul_le_mul_of_nonneg_left
            (le_trans (le_max_left _ _) (le_max_right _ _)) (sq_nonneg δ)
      _ < ε / 72 := hδsq_B
  have hI_E5 : (δ ^ 2 / 2) * ((∫ ω, (a'' m ω) ^ 2 ∂shigaCoinMeasure) +
      ∫ ω, (a'' 0 ω) ^ 2 ∂shigaCoinMeasure) < ε / 72 := by
    have hBtail0 : 0 ≤ B_tail := by positivity
    calc (δ ^ 2 / 2) * ((∫ ω, (a'' m ω) ^ 2 ∂shigaCoinMeasure) +
            ∫ ω, (a'' 0 ω) ^ 2 ∂shigaCoinMeasure)
        ≤ (δ ^ 2 / 2) * (B_tail + B_tail) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hI_a m hm_le) (hI_a 0 (Nat.zero_le _))) (by positivity)
      _ = δ ^ 2 * B_tail := by ring
      _ ≤ δ ^ 2 * (4 * B_tail) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
      _ ≤ δ ^ 2 * B_δ :=
          mul_le_mul_of_nonneg_left
            (le_trans (le_max_left _ _) (le_max_right _ _)) (sq_nonneg δ)
      _ < ε / 72 := hδsq_B
  have hI_E6 : (m : ℝ) *
      ∫ ω, (∑ j ∈ range m, (tay j ω) ^ 2) ∂shigaCoinMeasure < ε / 72 := by
    rw [integral_finsetSum _ fun j _ ↦ hint_tay j]
    have hterm : ∀ j ∈ range m,
        ∫ ω, (tay j ω) ^ 2 ∂shigaCoinMeasure ≤
          δ ^ 4 * ((2 * Ctay) ^ 2 * CU * 2) := fun j hj ↦ by
      have hjle : j ≤ (T + 1) * N := (Finset.mem_range.1 hj).le.trans hm_le
      have h1 := hCU n j hjle (by positivity) hg_tay_cont.measurable hg_tay_le
      refine h1.trans (le_of_eq ?_)
      ring
    have hsum := Finset.sum_le_sum hterm
    simp only [sum_const, card_range, nsmul_eq_mul] at hsum
    have hmδ_le : (m : ℝ) * δ ≤ (T : ℝ) + 1 := by
      have hcoe : (t_n : ℝ) = (m : ℝ) * δ := rfl
      rw [← hcoe]; exact_mod_cast htn_le
    calc (m : ℝ) * ∑ j ∈ range m, ∫ ω, (tay j ω) ^ 2 ∂shigaCoinMeasure
        ≤ (m : ℝ) * ((m : ℝ) * (δ ^ 4 * ((2 * Ctay) ^ 2 * CU * 2))) :=
          mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
      _ = δ ^ 2 * (((m : ℝ) * δ) ^ 2 * ((2 * Ctay) ^ 2 * CU * 2)) := by ring
      _ ≤ δ ^ 2 * (((T : ℝ) + 1) ^ 2 * ((2 * Ctay) ^ 2 * CU * 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hmδ_le 2) (by positivity))
            (sq_nonneg δ)
      _ ≤ δ ^ 2 * B_δ :=
          mul_le_mul_of_nonneg_left
            (le_trans (le_max_right _ _) (le_max_right _ _)) (sq_nonneg δ)
      _ < ε / 72 := hδsq_B
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  calc ∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω -
          shigaDiscMart γ u₀ b h M_h n φ m ω) ^ 2 ∂shigaCoinMeasure
      ≤ ∫ ω, 6 * ((ε / 72 + ε / 144 + ε / 72) + 2 * (Zsh ω) ^ 2 +
          2 * δ ^ 2 * ((a'' k ω) ^ 2 + (a'' m ω) ^ 2) +
          (δ ^ 2 / 2) * ((a'' m ω) ^ 2 + (a'' 0 ω) ^ 2) +
          (m : ℝ) * ∑ j ∈ range m, (tay j ω) ^ 2) ∂shigaCoinMeasure :=
        integral_mono hint_lhs hint_rhs hpt_all
    _ = 6 * ((ε / 72 + ε / 144 + ε / 72) + 2 * ∫ ω, (Zsh ω) ^ 2 ∂shigaCoinMeasure +
          2 * δ ^ 2 * ((∫ ω, (a'' k ω) ^ 2 ∂shigaCoinMeasure) +
            ∫ ω, (a'' m ω) ^ 2 ∂shigaCoinMeasure) +
          (δ ^ 2 / 2) * ((∫ ω, (a'' m ω) ^ 2 ∂shigaCoinMeasure) +
            ∫ ω, (a'' 0 ω) ^ 2 ∂shigaCoinMeasure) +
          (m : ℝ) * ∫ ω, (∑ j ∈ range m, (tay j ω) ^ 2) ∂shigaCoinMeasure) := by
        rw [integral_const_mul,
          integral_add hint_t123 hint_t4,
          integral_add hint_t12 hint_t3,
          integral_add hint_t1 hint_t2,
          integral_add (integrable_const _) (hint_Zsh.const_mul _),
          integral_const, integral_const_mul,
          integral_const_mul, integral_add (hint_a k) (hint_a m),
          integral_const_mul, integral_add (hint_a m) (hint_a 0),
          integral_const_mul]
        simp [Measure.real]
    _ < 6 * ((ε / 72 + ε / 144 + ε / 72) + 2 * (ε / 144) + ε / 72 + ε / 72 + ε / 72) := by
        linarith only [hI_Zsh, hI_E4, hI_E5, hI_E6]
    _ < ε := by linarith only [hε]

end TrapezoidalAndMartingaleApprox

end ProbabilityTheory.Shiga
