module

public import PaperLib.Probability.ParabolicSPDE.ShigaHolder

/-!
# Temporal Grid Increments, Interpolated Increments, Rescaled Box Maps, and Initial-Flow Convergence

This module complements `ShigaHolder` by deriving the uniform `L^{26}` temporal grid increment
bound for `shigaDiscZ`, combining spatial and temporal bounds into the full space-time `L^{26}`
increment bound for `shigaInterpZ`, defining the unit-square rescaled continuous random fields
`shigaBoxMap` with matching `edist` chaining bounds, and proving uniform compact convergence of the
deterministic initial heat-flow term `shigaInterpInit`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.Shiga

section TemporalAndBox

/-- Uniform temporal `L^{26}` increment bound for `shigaDiscZ`: for `m₁ ≤ m₂ ≤ T * N_n`,
`E[(Z^{(n)}_{m₂}(x) - Z^{(n)}_{m₁}(x))^{26}] ≤ C * ((m₂ - m₁) δ_n)^3 * e^{26 λ |x|}`. -/
theorem shigaDiscZ_temporal_increment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {lam C₀ : ℝ} (hlam : 0 < lam) (hC₀0 : 0 ≤ C₀)
    (hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h) (T : ℕ) :
    ∃ C_tm : ℝ, 0 ≤ C_tm ∧
      ∀ n : ℕ, ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → m₂ ≤ T * shigaStepsPerUnit b M_h n → ∀ x : ℝ,
        ∫ ω, (shigaDiscZ γ u₀ b h M_h n m₂ ω x - shigaDiscZ γ u₀ b h M_h n m₁ ω x) ^ 26
            ∂shigaCoinMeasure ≤
          C_tm * (((m₂ - m₁ : ℕ) : ℝ) * shigaStepSize b M_h n) ^ 3 * exp (26 * lam * |x|) := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_mom, hCmom0, hCmom⟩ := shigaDiscU_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hlam hC₀0
    hu₀_exp b hh_meas hh_summ hh_sum T (p := 13) (by norm_num)
  set a : ℝ := 26 * lam
  have ha0 : 0 ≤ a := by positivity
  set M_h' : ℝ := max M_h 0
  have hMh'0 : 0 ≤ M_h' := le_max_right _ _
  set C_bdg : ℝ := rademacherBdgConst 13
  have hCbdg0 : 0 ≤ C_bdg := (rademacherBdgConst_pos 13).le
  set WA : ℝ := 4 * (T : ℝ) ^ ((1 : ℝ) / 4)
  set WB : ℝ := (4 / 3 : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 4)
  set cDiffA : ℝ := WA ^ 12 * (6 : ℝ) ^ 13 * (2 : ℝ) ^ 12 * (2 / √(8 * π)) ^ 12 * (1 + C_mom) *
    (16 * √(T : ℝ) * exp (a ^ 2 * (T : ℝ) / 2))
  set cDiffB : ℝ := WB ^ 12 * (2 * M_h') ^ 13 * (2 : ℝ) ^ 12 * C_mom *
    (4 * (T : ℝ) * exp (a ^ 2 * (T : ℝ)))
  set cTailA : ℝ := (2 : ℝ) ^ 12 * (6 : ℝ) ^ 13 * (2 : ℝ) ^ 12 * (1 + C_mom) *
    (4 * exp (a ^ 2 * (T : ℝ) / 2)) * ((T : ℝ) ^ 3 * √(T : ℝ))
  set cTailB : ℝ := (2 * M_h') ^ 13 * C_mom * (2 * exp (a ^ 2 * (T : ℝ))) * (T : ℝ) ^ 10
  set C_tm : ℝ := (2 : ℝ) ^ 25 * (C_bdg * (2 : ℝ) ^ 12 * (cDiffA + cDiffB) +
    C_bdg * (2 : ℝ) ^ 12 * (cTailA + cTailB))
  refine ⟨C_tm, by positivity, fun n m₁ m₂ hm12 hm2 x ↦ ?_⟩
  set N : ℕ := shigaStepsPerUnit b M_h n
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (shigaStepsPerUnit_pos b M_h n)
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hm2δ : (m₂ : ℝ) * δ ≤ (T : ℝ) := by
    change (m₂ : ℝ) * (1 / (N : ℝ)) ≤ (T : ℝ)
    rw [mul_one_div, div_le_iff₀ hNposR]; exact_mod_cast hm2
  have hm1δ : (m₁ : ℝ) * δ ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm12) hδpos.le).trans hm2δ
  set h_step : ℝ := ((m₂ - m₁ : ℕ) : ℝ) * δ
  have hh0 : 0 ≤ h_step := mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hhT : h_step ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le m₂ m₁)) hδpos.le).trans hm2δ
  let D_diff : ℕ → ℝ → ℝ := fun j y ↦
    heatKernel (((m₂ - j : ℕ) : ℝ) * δ) (x - y) - heatKernel (((m₁ - j : ℕ) : ℝ) * δ) (x - y)
  let D_tail : ℕ → ℝ → ℝ := fun j y ↦ heatKernel (((m₂ - j : ℕ) : ℝ) * δ) (x - y)
  let Z_diff : ShigaCoin → ℝ := fun ω ↦ ∑ j ∈ range m₁,
    (∑ k ∈ range (n + 1),
        (√δ * ∫ y : ℝ, D_diff j y *
          (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
            shigaBasisClamp b n k y)) * shigaXi j k ω +
      ∑ k ∈ range (n + 1),
        (√δ * ∫ y : ℝ, D_diff j y * (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) * shigaEta j k ω)
  let Z_tail : ShigaCoin → ℝ := fun ω ↦ ∑ j ∈ Finset.Ico m₁ m₂,
    (∑ k ∈ range (n + 1),
        (√δ * ∫ y : ℝ, D_tail j y *
          (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
            shigaBasisClamp b n k y)) * shigaXi j k ω +
      ∑ k ∈ range (n + 1),
        (√δ * ∫ y : ℝ, D_tail j y * (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) * shigaEta j k ω)
  have hdecomp : ∀ ω, shigaDiscZ γ u₀ b h M_h n m₂ ω x - shigaDiscZ γ u₀ b h M_h n m₁ ω x =
      Z_diff ω + Z_tail ω := by
    intro ω
    rw [shigaDiscZ_eq_double_sum hu₀_cont hu₀_nn b hh_meas hh_bdd n m₂ ω x,
      shigaDiscZ_eq_double_sum hu₀_cont hu₀_nn b hh_meas hh_bdd n m₁ ω x,
      ← Finset.sum_range_add_sum_Ico _ hm12, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt1 : j < m₁ := Finset.mem_range.1 hj
    have hτ₁ : 0 < ((m₁ - j : ℕ) : ℝ) * δ :=
      mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hjlt1)) hδpos
    have hτ₂ : 0 < ((m₂ - j : ℕ) : ℝ) * δ :=
      mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (lt_of_lt_of_le hjlt1 hm12))) hδpos
    have h1 : ∀ a₁ b₁ a₂ b₂ : ℝ, (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) := by
      intros; ring
    rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sub_mul, ← mul_sub, ← integral_sub
        (integrable_heatKernel_mul_shigaSigma_clamp hu₀_cont hu₀_nn b hh_meas hh_bdd hτ₂ n j k ω x)
        (integrable_heatKernel_mul_shigaSigma_clamp hu₀_cont hu₀_nn b hh_meas hh_bdd hτ₁ n j k ω x)]
      congr 3; ext y; simp only [D_diff]; ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sub_mul, ← mul_sub, ← integral_sub
        (integrable_heatKernel_mul_shigaDiscU_h hu₀_cont hu₀_nn b hh_meas hh_bdd hτ₂ n j k ω x)
        (integrable_heatKernel_mul_shigaDiscU_h hu₀_cont hu₀_nn b hh_meas hh_bdd hτ₁ n j k ω x)]
      congr 3; ext y; simp only [D_diff]; ring
  have hhmom : ∀ j ∈ range m₂, ∀ y : ℝ,
      ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * 13) ∂shigaCoinMeasure ≤
        C_mom * exp (a * |y|) := fun j hj y ↦ by
    have h := hCmom n j ((Finset.mem_range.1 hj).le.trans hm2) y
    simpa only [show 2 * ((13 : ℕ) : ℝ) * lam = a by push_cast; ring] using h
  -- Part 1: Z_diff bound
  let wA1 : ℕ → ℝ := fun j ↦ δ * (((m₁ - j : ℕ) : ℝ) * δ) ^ (-(3 : ℝ) / 4)
  let wB1 : ℕ → ℝ := fun j ↦ δ * (((m₁ - j : ℕ) : ℝ) * δ) ^ (-(1 : ℝ) / 4)
  have hdiff_bound : ∫ ω, (Z_diff ω) ^ 26 ∂shigaCoinMeasure ≤
      C_bdg * (2 : ℝ) ^ 12 * (cDiffA + cDiffB) * h_step ^ 3 * exp (a * |x|) := by
    have hmain := shiga_conv_kernel_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn b hh_meas hh_summ hh_sum
      n m₂ (p := 13) (by norm_num) ha0 hCmom0 hhmom (range m₁) (Finset.range_mono hm12) D_diff
      (fun j _ ↦ (((contDiff_heatKernel _ (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).sub
        ((contDiff_heatKernel _ (k := 0)).continuous.comp
          (continuous_const.sub continuous_id))).measurable)
      (fun j hj ↦ by
        have hj1 := Finset.mem_range.1 hj
        have hτ₁ : 0 < ((m₁ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hj1)) hδpos
        have hτ₂ : 0 < ((m₂ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (lt_of_lt_of_le hj1 hm12))) hδpos
        simpa using integrable_heatKernel_diff_sq_exp (a := 0) hτ₂ hτ₁ x x)
      (fun j hj ↦ by
        have hj1 := Finset.mem_range.1 hj
        have hτ₁ : 0 < ((m₁ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hj1)) hδpos
        have hτ₂ : 0 < ((m₂ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (lt_of_lt_of_le hj1 hm12))) hδpos
        simpa using integrable_heatKernel_diff_abs_exp (a := 0) hτ₂ hτ₁ x x)
      (fun j hj ↦ by
        have hj1 := Finset.mem_range.1 hj
        have hτ₁ : 0 < ((m₁ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hj1)) hδpos
        have hτ₂ : 0 < ((m₂ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (lt_of_lt_of_le hj1 hm12))) hδpos
        exact integrable_heatKernel_diff_sq_exp hτ₂ hτ₁ x x)
      (fun j hj ↦ by
        have hj1 := Finset.mem_range.1 hj
        have hτ₁ : 0 < ((m₁ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hj1)) hδpos
        have hτ₂ : 0 < ((m₂ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (lt_of_lt_of_le hj1 hm12))) hδpos
        exact integrable_heatKernel_diff_abs_exp hτ₂ hτ₁ x x)
      wA1 wB1
      (fun j hj ↦ mul_pos hδpos (rpow_pos_of_pos
        (mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos) _))
      (fun j hj ↦ mul_pos hδpos (rpow_pos_of_pos
        (mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos) _))
      (WA := WA) (WB := WB)
      (κA := (2 / √(8 * π)) * h_step ^ ((1 : ℝ) / 4))
      (κB := 2 * h_step ^ ((1 : ℝ) / 4))
      (EA := 16 * √(T : ℝ) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|))
      (EB := 4 * (T : ℝ) * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|))
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by
        have h1 := sum_range_step_rpow_neg_le (α := (3 : ℝ) / 4)
          (by norm_num) (by norm_num) hδpos m₁
        have hneg : -(3 / 4 : ℝ) = -(3 : ℝ) / 4 := by ring
        rw [hneg, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at h1
        have h2 : ((m₁ : ℝ) * δ) ^ ((1 : ℝ) / 4) / (1 / 4 : ℝ) ≤ WA := by
          calc ((m₁ : ℝ) * δ) ^ ((1 : ℝ) / 4) / (1 / 4 : ℝ)
              = 4 * ((m₁ : ℝ) * δ) ^ ((1 : ℝ) / 4) := by ring
            _ ≤ 4 * (T : ℝ) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left
                (rpow_le_rpow (mul_nonneg (Nat.cast_nonneg m₁) hδpos.le) hm1δ (by norm_num))
                (by norm_num)
        exact h1.trans h2)
      (by
        have h1 := sum_range_step_rpow_neg_le (α := (1 : ℝ) / 4)
          (by norm_num) (by norm_num) hδpos m₁
        have hneg : -(1 / 4 : ℝ) = -(1 : ℝ) / 4 := by ring
        rw [hneg, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h1
        have h2 : ((m₁ : ℝ) * δ) ^ ((3 : ℝ) / 4) / (3 / 4 : ℝ) ≤ WB := by
          calc ((m₁ : ℝ) * δ) ^ ((3 : ℝ) / 4) / (3 / 4 : ℝ)
              = (4 / 3 : ℝ) * ((m₁ : ℝ) * δ) ^ ((3 : ℝ) / 4) := by ring
            _ ≤ (4 / 3 : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left
                (rpow_le_rpow (mul_nonneg (Nat.cast_nonneg m₁) hδpos.le) hm1δ (by norm_num))
                (by norm_num)
        exact h1.trans h2)
      (by
        intro j hj
        have hj1 := Finset.mem_range.1 hj
        set τ : ℝ := ((m₁ - j : ℕ) : ℝ) * δ
        have hτpos : 0 < τ := mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hj1)) hδpos
        have hτ2 : ((m₂ - j : ℕ) : ℝ) * δ = τ + h_step := by
          have : m₂ - j = (m₁ - j) + (m₂ - m₁) := by omega
          rw [this, Nat.cast_add, add_mul]
        have hdiv : δ / wA1 j = τ ^ ((3 : ℝ) / 4) := by
          simp only [wA1, τ]
          rw [div_mul_eq_div_div, div_self hδpos.ne', one_div, ← rpow_neg hτpos.le]
          congr 1; ring
        rw [hdiv]
        have hsq := integral_sq_heatKernel_sub_temporal_le hτpos hh0 x
        simp only [D_diff, hτ2]
        calc τ ^ ((3 : ℝ) / 4) * ∫ y, (heatKernel (τ + h_step) (x - y) - heatKernel τ (x - y)) ^ 2
            ≤ τ ^ ((3 : ℝ) / 4) * ((2 / √(8 * π)) * h_step ^ ((1 : ℝ) / 4) *
                τ ^ (-(3 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hsq (rpow_nonneg hτpos.le _)
          _ = (2 / √(8 * π)) * h_step ^ ((1 : ℝ) / 4) *
                (τ ^ ((3 : ℝ) / 4) * τ ^ (-(3 : ℝ) / 4)) := by ring
          _ = (2 / √(8 * π)) * h_step ^ ((1 : ℝ) / 4) := by
              rw [← rpow_add hτpos, show (3 : ℝ) / 4 + -(3 : ℝ) / 4 = 0 by ring,
                rpow_zero, mul_one])
      (by
        intro j hj
        have hj1 := Finset.mem_range.1 hj
        set τ : ℝ := ((m₁ - j : ℕ) : ℝ) * δ
        have hτpos : 0 < τ := mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hj1)) hδpos
        have hτ2 : ((m₂ - j : ℕ) : ℝ) * δ = τ + h_step := by
          have : m₂ - j = (m₁ - j) + (m₂ - m₁) := by omega
          rw [this, Nat.cast_add, add_mul]
        simp only [D_diff, hτ2]
        exact (integral_abs_heatKernel_sub_temporal_le hτpos hh0 x).trans (min_le_left _ _))
      (by
        intro j hj
        have hj1 := Finset.mem_range.1 hj
        set τ : ℝ := ((m₁ - j : ℕ) : ℝ) * δ
        have hτpos : 0 < τ := mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hj1)) hδpos
        have hτ2 : ((m₂ - j : ℕ) : ℝ) * δ = τ + h_step := by
          have : m₂ - j = (m₁ - j) + (m₂ - m₁) := by omega
          rw [this, Nat.cast_add, add_mul]
        have hdiv : δ / wB1 j = τ ^ ((1 : ℝ) / 4) := by
          simp only [wB1, τ]
          rw [div_mul_eq_div_div, div_self hδpos.ne', one_div, ← rpow_neg hτpos.le]
          congr 1; ring
        rw [hdiv]
        simp only [D_diff, hτ2]
        have hL1 : ∫ y, |heatKernel (τ + h_step) (x - y) - heatKernel τ (x - y)| ≤
            2 * h_step ^ ((1 : ℝ) / 4) * τ ^ (-(1 : ℝ) / 4) := by
          calc _ ≤ min 2 (h_step / τ) := integral_abs_heatKernel_sub_temporal_le hτpos hh0 x
            _ ≤ 2 * (h_step / τ) ^ ((1 : ℝ) / 4) :=
                min_two_le_two_mul_rpow (by positivity) (by norm_num) (by norm_num)
            _ = 2 * h_step ^ ((1 : ℝ) / 4) * τ ^ (-(1 : ℝ) / 4) := by
                rw [div_rpow hh0 hτpos.le, div_eq_mul_inv,
                  show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, rpow_neg hτpos.le]; ring
        calc τ ^ ((1 : ℝ) / 4) * ∫ y, |heatKernel (τ + h_step) (x - y) - heatKernel τ (x - y)|
            ≤ τ ^ ((1 : ℝ) / 4) * (2 * h_step ^ ((1 : ℝ) / 4) * τ ^ (-(1 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left hL1 (rpow_nonneg hτpos.le _)
          _ = 2 * h_step ^ ((1 : ℝ) / 4) * (τ ^ ((1 : ℝ) / 4) * τ ^ (-(1 : ℝ) / 4)) := by ring
          _ = 2 * h_step ^ ((1 : ℝ) / 4) := by
              rw [← rpow_add hτpos, show (1 : ℝ) / 4 + -(1 : ℝ) / 4 = 0 by ring,
                rpow_zero, mul_one])
      (by
        have hterm : ∀ j ∈ range m₁, δ * ∫ y, (D_diff j y) ^ 2 * exp (a * |y|) ≤
            (8 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) *
              (δ / √(((m₁ - j : ℕ) : ℝ) * δ)) := by
          intro j hj
          have hj1 := Finset.mem_range.1 hj
          set τ₁ : ℝ := ((m₁ - j : ℕ) : ℝ) * δ
          set τ₂ : ℝ := ((m₂ - j : ℕ) : ℝ) * δ
          have hτ₁ : 0 < τ₁ := mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hj1)) hδpos
          have hτ₂ : 0 < τ₂ :=
            mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (lt_of_lt_of_le hj1 hm12))) hδpos
          have hτ12 : τ₁ ≤ τ₂ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le_sub_right hm12 j)) hδpos.le
          have hτ₂T : τ₂ ≤ (T : ℝ) :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le m₂ j)) hδpos.le).trans hm2δ
          have hτ₁T : τ₁ ≤ (T : ℝ) := hτ12.trans hτ₂T
          have hint_le : ∫ y, (D_diff j y) ^ 2 * exp (a * |y|) ≤
              2 * ((∫ y, heatKernel τ₂ (x - y) ^ 2 * exp (a * |y|)) +
                ∫ y, heatKernel τ₁ (x - y) ^ 2 * exp (a * |y|)) := by
            rw [← integral_add (integrable_heatKernel_sq_mul_exp_abs hτ₂ a x)
              (integrable_heatKernel_sq_mul_exp_abs hτ₁ a x), ← integral_const_mul]
            refine integral_mono (integrable_heatKernel_diff_sq_exp hτ₂ hτ₁ x x)
              (((integrable_heatKernel_sq_mul_exp_abs hτ₂ a x).add
                (integrable_heatKernel_sq_mul_exp_abs hτ₁ a x)).const_mul 2) fun y ↦ ?_
            have hsq : (D_diff j y) ^ 2 ≤
                2 * (heatKernel τ₂ (x - y) ^ 2 + heatKernel τ₁ (x - y) ^ 2) := by
              simp only [D_diff, τ₁, τ₂]
              nlinarith [sq_nonneg (heatKernel τ₂ (x - y) + heatKernel τ₁ (x - y))]
            have := mul_le_mul_of_nonneg_right hsq (exp_pos (a * |y|)).le
            linarith
          have h8pi1 : 2 / √(8 * π * τ₁) ≤ 2 / √τ₁ := by
            have : 1 ≤ 8 * π := by linarith [Real.two_le_pi]
            exact div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.2 hτ₁)
              (sqrt_le_sqrt (by nlinarith))
          have h8pi2 : 2 / √(8 * π * τ₂) ≤ 2 / √τ₁ := by
            have : 1 ≤ 8 * π := by linarith [Real.two_le_pi]
            exact div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.2 hτ₁)
              (sqrt_le_sqrt (by nlinarith))
          have h1 : ∫ y, heatKernel τ₁ (x - y) ^ 2 * exp (a * |y|) ≤
              (2 / √τ₁) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|) :=
            (integral_heatKernel_sq_mul_exp_abs_le hτ₁ ha0 x).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul h8pi1 (exp_le_exp.2 (by gcongr))
                (exp_pos _).le (by positivity)) (exp_pos _).le)
          have h2 : ∫ y, heatKernel τ₂ (x - y) ^ 2 * exp (a * |y|) ≤
              (2 / √τ₁) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|) :=
            (integral_heatKernel_sq_mul_exp_abs_le hτ₂ ha0 x).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul h8pi2 (exp_le_exp.2 (by gcongr))
                (exp_pos _).le (by positivity)) (exp_pos _).le)
          have hcomb : ∫ y, (D_diff j y) ^ 2 * exp (a * |y|) ≤
              (8 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) / √τ₁ := by
            calc ∫ y, (D_diff j y) ^ 2 * exp (a * |y|)
                ≤ 2 * ((2 / √τ₁) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|) +
                    (2 / √τ₁) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) :=
                  hint_le.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h1) (by norm_num))
              _ = (8 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) / √τ₁ := by ring
          calc δ * ∫ y, (D_diff j y) ^ 2 * exp (a * |y|)
              ≤ δ * ((8 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) / √τ₁) :=
                mul_le_mul_of_nonneg_left hcomb hδpos.le
            _ = (8 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) * (δ / √τ₁) := by ring
        calc ∑ j ∈ range m₁, δ * ∫ y, (D_diff j y) ^ 2 * exp (a * |y|)
            ≤ ∑ j ∈ range m₁, (8 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) *
                (δ / √(((m₁ - j : ℕ) : ℝ) * δ)) := Finset.sum_le_sum hterm
          _ = (8 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) *
                ∑ j ∈ range m₁, δ / √(((m₁ - j : ℕ) : ℝ) * δ) := (Finset.mul_sum ..).symm
          _ ≤ (8 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) * (2 * √(T : ℝ)) :=
              mul_le_mul_of_nonneg_left ((sum_range_step_div_sqrt_le hδpos m₁).trans
                (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm1δ) (by norm_num))) (by positivity)
          _ = 16 * √(T : ℝ) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|) := by ring)
      (by
        have hterm : ∀ j ∈ range m₁, δ * ∫ y, |D_diff j y| * exp (a * |y|) ≤
            δ * (4 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|)) := by
          intro j hj
          have hj1 := Finset.mem_range.1 hj
          set τ₁ : ℝ := ((m₁ - j : ℕ) : ℝ) * δ
          set τ₂ : ℝ := ((m₂ - j : ℕ) : ℝ) * δ
          have hτ₁ : 0 < τ₁ := mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hj1)) hδpos
          have hτ₂ : 0 < τ₂ :=
            mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (lt_of_lt_of_le hj1 hm12))) hδpos
          have hτ₂T : τ₂ ≤ (T : ℝ) :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le m₂ j)) hδpos.le).trans hm2δ
          have hτ₁T : τ₁ ≤ (T : ℝ) :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le m₁ j)) hδpos.le).trans hm1δ
          refine mul_le_mul_of_nonneg_left ?_ hδpos.le
          have hint_le : ∫ y, |D_diff j y| * exp (a * |y|) ≤
              (∫ y, heatKernel τ₂ (x - y) * exp (a * |y|)) +
                ∫ y, heatKernel τ₁ (x - y) * exp (a * |y|) := by
            rw [← integral_add (integrable_heatKernel_mul_exp_abs hτ₂ a x)
              (integrable_heatKernel_mul_exp_abs hτ₁ a x)]
            refine integral_mono (integrable_heatKernel_diff_abs_exp hτ₂ hτ₁ x x)
              ((integrable_heatKernel_mul_exp_abs hτ₂ a x).add
                (integrable_heatKernel_mul_exp_abs hτ₁ a x)) fun y ↦ ?_
            have habs : |D_diff j y| ≤ heatKernel τ₂ (x - y) + heatKernel τ₁ (x - y) :=
              (abs_sub _ _).trans (by rw [abs_of_pos (heatKernel_pos hτ₂ _),
                abs_of_pos (heatKernel_pos hτ₁ _)])
            have := mul_le_mul_of_nonneg_right habs (exp_pos (a * |y|)).le
            linarith
          have h1 : ∫ y, heatKernel τ₁ (x - y) * exp (a * |y|) ≤
              2 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|) :=
            (integral_heatKernel_mul_exp_abs_le hτ₁ ha0 x).trans (by gcongr)
          have h2 : ∫ y, heatKernel τ₂ (x - y) * exp (a * |y|) ≤
              2 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|) :=
            (integral_heatKernel_mul_exp_abs_le hτ₂ ha0 x).trans (by gcongr)
          linarith
        calc ∑ j ∈ range m₁, δ * ∫ y, |D_diff j y| * exp (a * |y|)
            ≤ ∑ _j ∈ range m₁, δ * (4 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|)) :=
              Finset.sum_le_sum hterm
          _ = ((m₁ : ℝ) * δ) * (4 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ (T : ℝ) * (4 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|)) :=
              mul_le_mul_of_nonneg_right hm1δ (by positivity)
          _ = 4 * (T : ℝ) * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|) := by ring)
    have hpow3 : (h_step ^ ((1 : ℝ) / 4)) ^ 12 = h_step ^ 3 := by
      rw [← rpow_natCast, ← rpow_mul hh0]; norm_num
    refine hmain.trans_eq ?_
    simp only [Nat.reduceSub, mul_pow, hpow3]
    ring
  -- Part 2: Z_tail bound
  let wA2 : ℕ → ℝ := fun j ↦ δ / √(((m₂ - j : ℕ) : ℝ) * δ)
  let wB2 : ℕ → ℝ := fun _ ↦ δ
  have hIco_sub : Finset.Ico m₁ m₂ ⊆ range m₂ :=
    fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  have hsum_wA2 : ∑ j ∈ Finset.Ico m₁ m₂, wA2 j ≤ 2 * √h_step := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hrew : ∑ k ∈ range (m₂ - m₁), wA2 (m₁ + k) =
        ∑ k ∈ range (m₂ - m₁), δ / √((((m₂ - m₁) - k : ℕ) : ℝ) * δ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [wA2, Nat.sub_add_eq]
    rw [hrew]
    exact sum_range_step_div_sqrt_le hδpos (m₂ - m₁)
  have htail_bound : ∫ ω, (Z_tail ω) ^ 26 ∂shigaCoinMeasure ≤
      C_bdg * (2 : ℝ) ^ 12 * (cTailA + cTailB) * h_step ^ 3 * exp (a * |x|) := by
    have hmain := shiga_conv_kernel_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn b hh_meas hh_summ hh_sum
      n m₂ (p := 13) (by norm_num) ha0 hCmom0 hhmom (Finset.Ico m₁ m₂) hIco_sub D_tail
      (fun j _ ↦ ((contDiff_heatKernel _ (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).measurable)
      (fun j hj ↦ by
        have hσpos : 0 < ((m₂ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_Ico.1 hj).2)) hδpos
        simpa using integrable_heatKernel_sq_mul_exp_abs hσpos 0 x)
      (fun j hj ↦ by
        have hσpos : 0 < ((m₂ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_Ico.1 hj).2)) hδpos
        have habs : (fun y : ℝ ↦ |D_tail j y|) =
            fun y ↦ heatKernel (((m₂ - j : ℕ) : ℝ) * δ) (x - y) :=
          funext fun y ↦ abs_of_pos (heatKernel_pos hσpos _)
        rw [habs]
        simpa using integrable_heatKernel_mul_exp_abs hσpos 0 x)
      (fun j hj ↦ by
        have hσpos : 0 < ((m₂ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_Ico.1 hj).2)) hδpos
        exact integrable_heatKernel_sq_mul_exp_abs hσpos a x)
      (fun j hj ↦ by
        have hσpos : 0 < ((m₂ - j : ℕ) : ℝ) * δ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_Ico.1 hj).2)) hδpos
        have habs : (fun y : ℝ ↦ |D_tail j y| * exp (a * |y|)) =
            fun y ↦ heatKernel (((m₂ - j : ℕ) : ℝ) * δ) (x - y) * exp (a * |y|) :=
          funext fun y ↦ by rw [abs_of_pos (heatKernel_pos hσpos _)]
        rw [habs]
        exact integrable_heatKernel_mul_exp_abs hσpos a x)
      wA2 wB2
      (fun j hj ↦ div_pos hδpos (sqrt_pos.2
        (mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_Ico.1 hj).2)) hδpos)))
      (fun _ _ ↦ hδpos)
      (WA := 2 * √h_step) (WB := h_step) (κA := 1) (κB := 1)
      (EA := 4 * √h_step * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|))
      (EB := 2 * h_step * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|))
      (by positivity) hh0 zero_le_one zero_le_one
      hsum_wA2
      (by simp only [wB2, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, h_step]; exact le_rfl)
      (by
        intro j hj
        set σ : ℝ := ((m₂ - j : ℕ) : ℝ) * δ
        have hσpos : 0 < σ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_Ico.1 hj).2)) hδpos
        have hdiv : δ / wA2 j = √σ := by
          simp only [wA2, σ]; field_simp [hδpos.ne', (sqrt_pos.2 hσpos).ne']
        have hsq : ∫ y, (D_tail j y) ^ 2 = 1 / √(8 * π * σ) := by
          have hfun : (fun y : ℝ ↦ (D_tail j y) ^ 2) =
              fun y ↦ (1 / √(8 * π * σ)) * heatKernel (σ / 2) (x - y) := by
            ext y; exact heatKernel1D_sq hσpos (x - y)
          rw [hfun, integral_const_mul, integral_sub_left_eq_self,
            integral_heatKernel (E := ℝ) (half_pos hσpos), mul_one]
        rw [hdiv, hsq]
        have h8pi : 1 ≤ 8 * π := by linarith [Real.two_le_pi]
        have hle : √σ ≤ √(8 * π * σ) := sqrt_le_sqrt (by nlinarith)
        calc √σ * (1 / √(8 * π * σ)) = √σ / √(8 * π * σ) := by ring
          _ ≤ 1 := (div_le_one (sqrt_pos.2 (by positivity))).2 hle)
      (by
        intro j hj
        set σ : ℝ := ((m₂ - j : ℕ) : ℝ) * δ
        have hσpos : 0 < σ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_Ico.1 hj).2)) hδpos
        have h1 : ∫ y, |D_tail j y| = 1 := by
          have habs : (fun y : ℝ ↦ |D_tail j y|) = fun y ↦ heatKernel σ (x - y) :=
            funext fun y ↦ abs_of_pos (heatKernel_pos hσpos _)
          rw [habs, integral_sub_left_eq_self, integral_heatKernel (E := ℝ) hσpos]
        rw [h1]; norm_num)
      (by
        intro j hj
        set σ : ℝ := ((m₂ - j : ℕ) : ℝ) * δ
        have hσpos : 0 < σ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_Ico.1 hj).2)) hδpos
        have h1 : ∫ y, |D_tail j y| = 1 := by
          have habs : (fun y : ℝ ↦ |D_tail j y|) = fun y ↦ heatKernel σ (x - y) :=
            funext fun y ↦ abs_of_pos (heatKernel_pos hσpos _)
          rw [habs, integral_sub_left_eq_self, integral_heatKernel (E := ℝ) hσpos]
        change δ / δ * ∫ y, |D_tail j y| ≤ 1
        rw [div_self hδpos.ne', one_mul, h1])
      (by
        have hterm : ∀ j ∈ Finset.Ico m₁ m₂, δ * ∫ y, (D_tail j y) ^ 2 * exp (a * |y|) ≤
            (2 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) * wA2 j := by
          intro j hj
          set σ : ℝ := ((m₂ - j : ℕ) : ℝ) * δ
          have hσpos : 0 < σ :=
            mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_Ico.1 hj).2)) hδpos
          have hσT : σ ≤ (T : ℝ) :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le m₂ j)) hδpos.le).trans hm2δ
          have h8pi : 2 / √(8 * π * σ) ≤ 2 / √σ := by
            have : 1 ≤ 8 * π := by linarith [Real.two_le_pi]
            exact div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.2 hσpos)
              (sqrt_le_sqrt (by nlinarith))
          have hb : ∫ y, heatKernel σ (x - y) ^ 2 * exp (a * |y|) ≤
              (2 / √σ) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|) :=
            (integral_heatKernel_sq_mul_exp_abs_le hσpos ha0 x).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul h8pi (exp_le_exp.2 (by gcongr))
                (exp_pos _).le (by positivity)) (exp_pos _).le)
          calc δ * ∫ y, (D_tail j y) ^ 2 * exp (a * |y|)
              ≤ δ * ((2 / √σ) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) :=
                mul_le_mul_of_nonneg_left hb hδpos.le
            _ = (2 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) * wA2 j := by
                simp only [wA2, σ]; ring
        calc ∑ j ∈ Finset.Ico m₁ m₂, δ * ∫ y, (D_tail j y) ^ 2 * exp (a * |y|)
            ≤ ∑ j ∈ Finset.Ico m₁ m₂, (2 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) * wA2 j :=
              Finset.sum_le_sum hterm
          _ = (2 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) * ∑ j ∈ Finset.Ico m₁ m₂, wA2 j :=
              (Finset.mul_sum ..).symm
          _ ≤ (2 * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) * (2 * √h_step) :=
              mul_le_mul_of_nonneg_left hsum_wA2 (by positivity)
          _ = 4 * √h_step * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|) := by ring)
      (by
        have hterm : ∀ j ∈ Finset.Ico m₁ m₂, δ * ∫ y, |D_tail j y| * exp (a * |y|) ≤
            δ * (2 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|)) := by
          intro j hj
          set σ : ℝ := ((m₂ - j : ℕ) : ℝ) * δ
          have hσpos : 0 < σ :=
            mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_Ico.1 hj).2)) hδpos
          have hσT : σ ≤ (T : ℝ) :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le m₂ j)) hδpos.le).trans hm2δ
          have habs : (fun y : ℝ ↦ |D_tail j y| * exp (a * |y|)) =
              fun y ↦ heatKernel σ (x - y) * exp (a * |y|) :=
            funext fun y ↦ by rw [abs_of_pos (heatKernel_pos hσpos _)]
          rw [habs]
          have hb : ∫ y, heatKernel σ (x - y) * exp (a * |y|) ≤
              2 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|) :=
            (integral_heatKernel_mul_exp_abs_le hσpos ha0 x).trans (by gcongr)
          exact mul_le_mul_of_nonneg_left hb hδpos.le
        calc ∑ j ∈ Finset.Ico m₁ m₂, δ * ∫ y, |D_tail j y| * exp (a * |y|)
            ≤ ∑ _j ∈ Finset.Ico m₁ m₂, δ * (2 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|)) :=
              Finset.sum_le_sum hterm
          _ = h_step * (2 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; simp only [h_step]; ring
          _ = 2 * h_step * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|) := by ring)
    have hpowA : (√h_step) ^ 12 * √h_step ≤ ((T : ℝ) ^ 3 * √(T : ℝ)) * h_step ^ 3 := by
      have hsq : (√h_step) ^ 12 = h_step ^ 6 := by
        rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, sq_sqrt hh0]
      rw [hsq]
      calc h_step ^ 6 * √h_step = (h_step ^ 3 * √h_step) * h_step ^ 3 := by ring
        _ ≤ ((T : ℝ) ^ 3 * √(T : ℝ)) * h_step ^ 3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (pow_le_pow_left₀ hh0 hhT 3) (sqrt_le_sqrt hhT) (sqrt_nonneg _)
                (by positivity)) (pow_nonneg hh0 3)
    have hpowB : h_step ^ 12 * h_step ≤ (T : ℝ) ^ 10 * h_step ^ 3 := by
      calc h_step ^ 12 * h_step = h_step ^ 10 * h_step ^ 3 := by ring
        _ ≤ (T : ℝ) ^ 10 * h_step ^ 3 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh0 hhT 10) (pow_nonneg hh0 3)
    refine hmain.trans ?_
    simp only [Nat.reduceSub, one_pow, mul_one]
    rw [mul_pow (2 : ℝ) (√h_step) 12]
    have hA_le : (2 : ℝ) ^ 12 * (√h_step) ^ 12 * (6 : ℝ) ^ 13 * (2 : ℝ) ^ 12 * (1 + C_mom) *
          (4 * √h_step * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) ≤
        cTailA * h_step ^ 3 * exp (a * |x|) := by
      have heq : (2 : ℝ) ^ 12 * (√h_step) ^ 12 * (6 : ℝ) ^ 13 * (2 : ℝ) ^ 12 * (1 + C_mom) *
            (4 * √h_step * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) =
          ((2 : ℝ) ^ 12 * (6 : ℝ) ^ 13 * (2 : ℝ) ^ 12 * (1 + C_mom) *
            (4 * exp (a ^ 2 * (T : ℝ) / 2)) * exp (a * |x|)) * ((√h_step) ^ 12 * √h_step) := by
        ring
      rw [heq]
      calc _ ≤ ((2 : ℝ) ^ 12 * (6 : ℝ) ^ 13 * (2 : ℝ) ^ 12 * (1 + C_mom) *
              (4 * exp (a ^ 2 * (T : ℝ) / 2)) * exp (a * |x|)) *
              (((T : ℝ) ^ 3 * √(T : ℝ)) * h_step ^ 3) :=
            mul_le_mul_of_nonneg_left hpowA (by positivity)
        _ = cTailA * h_step ^ 3 * exp (a * |x|) := by simp only [cTailA]; ring
    have hB_le : h_step ^ 12 * (2 * M_h') ^ 13 * C_mom *
          (2 * h_step * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|)) ≤
        cTailB * h_step ^ 3 * exp (a * |x|) := by
      have heq : h_step ^ 12 * (2 * M_h') ^ 13 * C_mom *
            (2 * h_step * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|)) =
          ((2 * M_h') ^ 13 * C_mom * (2 * exp (a ^ 2 * (T : ℝ))) * exp (a * |x|)) *
            (h_step ^ 12 * h_step) := by ring
      rw [heq]
      calc _ ≤ ((2 * M_h') ^ 13 * C_mom * (2 * exp (a ^ 2 * (T : ℝ))) * exp (a * |x|)) *
              ((T : ℝ) ^ 10 * h_step ^ 3) := mul_le_mul_of_nonneg_left hpowB (by positivity)
        _ = cTailB * h_step ^ 3 * exp (a * |x|) := by simp only [cTailB]; ring
    calc C_bdg * (2 : ℝ) ^ 12 *
          ((2 : ℝ) ^ 12 * (√h_step) ^ 12 * (6 : ℝ) ^ 13 * (2 : ℝ) ^ 12 * (1 + C_mom) *
            (4 * √h_step * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|)) +
          h_step ^ 12 * (2 * M_h') ^ 13 * C_mom *
            (2 * h_step * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|)))
        ≤ C_bdg * (2 : ℝ) ^ 12 *
            (cTailA * h_step ^ 3 * exp (a * |x|) + cTailB * h_step ^ 3 * exp (a * |x|)) :=
          mul_le_mul_of_nonneg_left (add_le_add hA_le hB_le) (by positivity)
      _ = C_bdg * (2 : ℝ) ^ 12 * (cTailA + cTailB) * h_step ^ 3 * exp (a * |x|) := by ring
  -- Combine Z_diff and Z_tail via (a + b)^26 ≤ 2^25 (a^26 + b^26)
  have hZdiff_int : Integrable (fun ω ↦ (Z_diff ω) ^ 26) shigaCoinMeasure :=
    integrable_conv_double_sum_pow γ u₀ b h M_h n m₂ 26 (range m₁) (Finset.range_mono hm12) D_diff
  have hZtot_int : Integrable (fun ω ↦
      (shigaDiscZ γ u₀ b h M_h n m₂ ω x - shigaDiscZ γ u₀ b h M_h n m₁ ω x) ^ 26)
      shigaCoinMeasure := by
    have hsub : ∀ k ω, shigaDiscZ γ u₀ b h M_h n k ω x =
        shigaDiscU γ u₀ b h M_h n k ω x -
          shigaHeatFlow ((k : ℝ) * δ) (shigaInitCutoff u₀ n) x := fun k ω ↦ by
      linarith [shigaDiscU_eq_heatFlow_add_discZ (γ := γ)
        hu₀_cont hu₀_nn b hh_meas hh_bdd n k ω x]
    simp_rw [hsub]
    exact integrable_comp_shigaDiscU_pair γ u₀ b h M_h n m₂ m₁
      (fun f₂ f₁ ↦ ((f₂ x - shigaHeatFlow ((m₂ : ℝ) * δ) (shigaInitCutoff u₀ n) x) -
        (f₁ x - shigaHeatFlow ((m₁ : ℝ) * δ) (shigaInitCutoff u₀ n) x)) ^ 26)
  have hZtail_int : Integrable (fun ω ↦ (Z_tail ω) ^ 26) shigaCoinMeasure :=
    integrable_conv_double_sum_pow γ u₀ b h M_h n m₂ 26 (Finset.Ico m₁ m₂) hIco_sub D_tail
  calc ∫ ω, (shigaDiscZ γ u₀ b h M_h n m₂ ω x - shigaDiscZ γ u₀ b h M_h n m₁ ω x) ^ 26
          ∂shigaCoinMeasure
      ≤ ∫ ω, (2 : ℝ) ^ 25 * ((Z_diff ω) ^ 26 + (Z_tail ω) ^ 26) ∂shigaCoinMeasure := by
        refine integral_mono hZtot_int ((hZdiff_int.add hZtail_int).const_mul _) fun ω ↦ ?_
        rw [hdecomp ω]
        have habs : |Z_diff ω + Z_tail ω| ≤ |Z_diff ω| + |Z_tail ω| := abs_add_le _ _
        have hpow := (pow_le_pow_left₀ (abs_nonneg _) habs 26).trans
          (add_pow_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) (by norm_num : 1 ≤ 26))
        have hev : ∀ z : ℝ, |z| ^ 26 = z ^ 26 := fun z ↦ by
          rw [show (26 : ℕ) = 2 * 13 by norm_num, pow_mul, sq_abs, ← pow_mul]
        simpa only [hev] using hpow
    _ = (2 : ℝ) ^ 25 * ((∫ ω, (Z_diff ω) ^ 26 ∂shigaCoinMeasure) +
          ∫ ω, (Z_tail ω) ^ 26 ∂shigaCoinMeasure) := by
        rw [integral_const_mul, integral_add hZdiff_int hZtail_int]
    _ ≤ (2 : ℝ) ^ 25 * (C_bdg * (2 : ℝ) ^ 12 * (cDiffA + cDiffB) * h_step ^ 3 * exp (a * |x|) +
          C_bdg * (2 : ℝ) ^ 12 * (cTailA + cTailB) * h_step ^ 3 * exp (a * |x|)) :=
        mul_le_mul_of_nonneg_left (add_le_add hdiff_bound htail_bound) (by positivity)
    _ = C_tm * h_step ^ 3 * exp (26 * lam * |x|) := by simp only [C_tm, a]; ring



private lemma integrable_shigaDiscZ_sub_pow {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n m₁ m₂ q : ℕ) (x₁ x₂ : ℝ) :
    Integrable (fun ω ↦
      (shigaDiscZ γ u₀ b h M_h n m₁ ω x₁ - shigaDiscZ γ u₀ b h M_h n m₂ ω x₂) ^ q)
      shigaCoinMeasure := by
  have hsub : ∀ k y ω, shigaDiscZ γ u₀ b h M_h n k ω y =
      shigaDiscU γ u₀ b h M_h n k ω y -
        shigaHeatFlow ((k : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) y := fun k y ω ↦ by
    linarith [shigaDiscU_eq_heatFlow_add_discZ (γ := γ)
      hu₀_cont hu₀_nn b hh_meas hh_bdd n k ω y]
  simp_rw [hsub]
  exact integrable_comp_shigaDiscU_pair γ u₀ b h M_h n m₁ m₂
    (fun f₁ f₂ ↦ ((f₁ x₁ - shigaHeatFlow ((m₁ : ℝ) * shigaStepSize b M_h n)
        (shigaInitCutoff u₀ n) x₁) -
      (f₂ x₂ - shigaHeatFlow ((m₂ : ℝ) * shigaStepSize b M_h n)
        (shigaInitCutoff u₀ n) x₂)) ^ q)

private lemma integrable_shigaInterpZ_sub_pow {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n q : ℕ) (t₁ t₂ : ℝ≥0) (x₁ x₂ : ℝ) :
    Integrable (fun ω ↦
      (shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ - shigaInterpZ γ u₀ b h M_h n t₂ ω x₂) ^ q)
      shigaCoinMeasure := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  set j₁ : ℕ := ⌊(N : ℝ) * (t₁ : ℝ)⌋₊
  set j₂ : ℕ := ⌊(N : ℝ) * (t₂ : ℝ)⌋₊
  set m : ℕ := max (j₁ + 1) (j₂ + 1)
  obtain ⟨Φ₁, hΦ₁⟩ := shigaDiscU_factors_prefix_le γ u₀ b h M_h n
    ((Nat.le_succ j₁).trans (le_max_left _ _) : j₁ ≤ m)
  obtain ⟨Φ₁', hΦ₁'⟩ := shigaDiscU_factors_prefix_le γ u₀ b h M_h n
    (le_max_left (j₁ + 1) (j₂ + 1))
  obtain ⟨Φ₂, hΦ₂⟩ := shigaDiscU_factors_prefix_le γ u₀ b h M_h n
    ((Nat.le_succ j₂).trans (le_max_right _ _) : j₂ ≤ m)
  obtain ⟨Φ₂', hΦ₂'⟩ := shigaDiscU_factors_prefix_le γ u₀ b h M_h n
    (le_max_right (j₁ + 1) (j₂ + 1))
  have hsub : ∀ k y ω, shigaDiscZ γ u₀ b h M_h n k ω y =
      shigaDiscU γ u₀ b h M_h n k ω y -
        shigaHeatFlow ((k : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) y := fun k y ω ↦ by
    linarith [shigaDiscU_eq_heatFlow_add_discZ (γ := γ)
      hu₀_cont hu₀_nn b hh_meas hh_bdd n k ω y]
  set θ₁ : ℝ := (N : ℝ) * (t₁ : ℝ) - (j₁ : ℝ)
  set θ₂ : ℝ := (N : ℝ) * (t₂ : ℝ) - (j₂ : ℝ)
  set H₁ : ℝ := shigaHeatFlow ((j₁ : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x₁
  set H₁' : ℝ :=
    shigaHeatFlow (((j₁ + 1 : ℕ) : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x₁
  set H₂ : ℝ := shigaHeatFlow ((j₂ : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x₂
  set H₂' : ℝ :=
    shigaHeatFlow (((j₂ + 1 : ℕ) : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x₂
  have heq : (fun ω ↦
        (shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ - shigaInterpZ γ u₀ b h M_h n t₂ ω x₂) ^ q) =
      fun ω ↦ (((1 - θ₁) * (Φ₁ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) x₁ - H₁) +
          θ₁ * (Φ₁' (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) x₁ - H₁')) -
        ((1 - θ₂) * (Φ₂ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) x₂ - H₂) +
          θ₂ * (Φ₂' (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) x₂ - H₂'))) ^ q := by
    ext ω
    have hI1 : shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ =
        (1 - θ₁) * shigaDiscZ γ u₀ b h M_h n j₁ ω x₁ +
          θ₁ * shigaDiscZ γ u₀ b h M_h n (j₁ + 1) ω x₁ := rfl
    have hI2 : shigaInterpZ γ u₀ b h M_h n t₂ ω x₂ =
        (1 - θ₂) * shigaDiscZ γ u₀ b h M_h n j₂ ω x₂ +
          θ₂ * shigaDiscZ γ u₀ b h M_h n (j₂ + 1) ω x₂ := rfl
    rw [hI1, hI2, hsub, hsub, hsub, hsub, hΦ₁ ω x₁, hΦ₁' ω x₁, hΦ₂ ω x₂, hΦ₂' ω x₂]
  rw [heq]
  exact integrable_comp_shigaCoinPrefix (n + 1) (m * (2 * (n + 1)))
    (fun v ↦ (((1 - θ₁) * (Φ₁ v x₁ - H₁) + θ₁ * (Φ₁' v x₁ - H₁')) -
      ((1 - θ₂) * (Φ₂ v x₂ - H₂) + θ₂ * (Φ₂' v x₂ - H₂'))) ^ q)

private lemma shigaInterpZ_time_increment_ord
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {lam : ℝ} (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {T : ℕ} {C_tm : ℝ} (hCtm0 : 0 ≤ C_tm)
    (hCtm : ∀ n m₁ m₂ : ℕ, m₁ ≤ m₂ → m₂ ≤ (T + 1) * shigaStepsPerUnit b M_h n → ∀ x : ℝ,
      ∫ ω, (shigaDiscZ γ u₀ b h M_h n m₂ ω x - shigaDiscZ γ u₀ b h M_h n m₁ ω x) ^ 26
          ∂shigaCoinMeasure ≤
        C_tm * (((m₂ - m₁ : ℕ) : ℝ) * shigaStepSize b M_h n) ^ 3 * exp (26 * lam * |x|))
    (n : ℕ) (x₂ : ℝ) {s₁ s₂ : ℝ≥0} (hs12 : s₁ ≤ s₂) (hs2T : (s₂ : ℝ) ≤ (T : ℝ)) :
    ∫ ω, (shigaInterpZ γ u₀ b h M_h n s₂ ω x₂ - shigaInterpZ γ u₀ b h M_h n s₁ ω x₂) ^ 26
        ∂shigaCoinMeasure ≤
      ((2 : ℝ) ^ 50 * 3 * C_tm) * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  have hNpos : 1 ≤ N := shigaStepsPerUnit_pos b M_h n
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hNδ : (N : ℝ) * δ = 1 := mul_one_div_cancel hNposR.ne'
  have hpow26 : ∀ c : ℝ, c ^ 26 * δ ^ 3 = c ^ 23 * (c * δ) ^ 3 := fun c ↦ by ring
  set u₁ : ℝ := (N : ℝ) * (s₁ : ℝ)
  set u₂ : ℝ := (N : ℝ) * (s₂ : ℝ)
  set j₁ : ℕ := ⌊u₁⌋₊
  set j₂ : ℕ := ⌊u₂⌋₊
  set θ₁ : ℝ := u₁ - (j₁ : ℝ)
  set θ₂ : ℝ := u₂ - (j₂ : ℝ)
  have hu12 : u₁ ≤ u₂ := mul_le_mul_of_nonneg_left hs12 (Nat.cast_nonneg N)
  have hj12 : j₁ ≤ j₂ := Nat.floor_mono hu12
  have hθ₁0 : 0 ≤ θ₁ := sub_nonneg.2 (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s₁.2))
  have hθ₁1 : θ₁ ≤ 1 := by linarith [Nat.lt_floor_add_one u₁]
  have hθ₂0 : 0 ≤ θ₂ := sub_nonneg.2 (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s₂.2))
  have hθ₂1 : θ₂ ≤ 1 := by linarith [Nat.lt_floor_add_one u₂]
  have hj₂_le : j₂ + 1 ≤ (T + 1) * N := by
    have : j₂ ≤ T * N := Nat.floor_le_of_le (by
      push_cast; rw [mul_comm (T : ℝ)]; exact mul_le_mul_of_nonneg_left hs2T (Nat.cast_nonneg N))
    rw [Nat.add_mul, one_mul]; omega
  have hdt0 : 0 ≤ (s₂ : ℝ) - (s₁ : ℝ) := sub_nonneg.2 hs12
  have hI1 : ∀ ω, shigaInterpZ γ u₀ b h M_h n s₁ ω x₂ =
      (1 - θ₁) * shigaDiscZ γ u₀ b h M_h n j₁ ω x₂ +
        θ₁ * shigaDiscZ γ u₀ b h M_h n (j₁ + 1) ω x₂ := fun _ ↦ rfl
  have hI2 : ∀ ω, shigaInterpZ γ u₀ b h M_h n s₂ ω x₂ =
      (1 - θ₂) * shigaDiscZ γ u₀ b h M_h n j₂ ω x₂ +
        θ₂ * shigaDiscZ γ u₀ b h M_h n (j₂ + 1) ω x₂ := fun _ ↦ rfl
  rcases eq_or_lt_of_le hj12 with hj_eq | hj_lt
  · have hcell : ∀ ω, shigaInterpZ γ u₀ b h M_h n s₂ ω x₂ -
          shigaInterpZ γ u₀ b h M_h n s₁ ω x₂ =
        (θ₂ - θ₁) * (shigaDiscZ γ u₀ b h M_h n (j₁ + 1) ω x₂ -
          shigaDiscZ γ u₀ b h M_h n j₁ ω x₂) := fun ω ↦ by
      rw [hI2 ω, hI1 ω, ← hj_eq]; ring
    have hθdiff_eq : θ₂ - θ₁ = (N : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ)) := by
      simp only [θ₁, θ₂, u₁, u₂, hj_eq]; ring
    have hθdiff0 : 0 ≤ θ₂ - θ₁ := by rw [hθdiff_eq]; positivity
    have hθdiff1 : θ₂ - θ₁ ≤ 1 := by linarith
    simp_rw [hcell, mul_pow, integral_const_mul]
    have hgrid := hCtm n j₁ (j₁ + 1) (Nat.le_succ j₁) (by rw [hj_eq]; exact hj₂_le) x₂
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul] at hgrid
    have hθδ : (θ₂ - θ₁) * δ = (s₂ : ℝ) - (s₁ : ℝ) := by
      rw [hθdiff_eq, mul_comm (N : ℝ), mul_assoc, hNδ, mul_one]
    have hpow_le : (θ₂ - θ₁) ^ 26 * δ ^ 3 ≤ ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 := by
      calc (θ₂ - θ₁) ^ 26 * δ ^ 3
          = (θ₂ - θ₁) ^ 23 * ((θ₂ - θ₁) * δ) ^ 3 := hpow26 (θ₂ - θ₁)
        _ = (θ₂ - θ₁) ^ 23 * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 := by rw [hθδ]
        _ ≤ 1 * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hθdiff0 hθdiff1) (pow_nonneg hdt0 3)
        _ = ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 := one_mul _
    calc (θ₂ - θ₁) ^ 26 * ∫ ω, (shigaDiscZ γ u₀ b h M_h n (j₁ + 1) ω x₂ -
            shigaDiscZ γ u₀ b h M_h n j₁ ω x₂) ^ 26 ∂shigaCoinMeasure
        ≤ (θ₂ - θ₁) ^ 26 * (C_tm * δ ^ 3 * exp (26 * lam * |x₂|)) :=
          mul_le_mul_of_nonneg_left hgrid (pow_nonneg hθdiff0 26)
      _ = C_tm * ((θ₂ - θ₁) ^ 26 * δ ^ 3) * exp (26 * lam * |x₂|) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm ((θ₂ - θ₁) ^ 26) C_tm, mul_assoc C_tm]
      _ ≤ C_tm * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le hCtm0) (exp_pos _).le
      _ ≤ ((2 : ℝ) ^ 50 * 3 * C_tm) * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) := by
          have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ 50 * 3 := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 50 := one_le_pow₀ (by norm_num)
            linarith
          have hC_le : C_tm ≤ (2 : ℝ) ^ 50 * 3 * C_tm := by
            simpa [one_mul] using mul_le_mul_of_nonneg_right h2p hCtm0
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (pow_nonneg hdt0 3)) (exp_pos _).le
  · have hj1_le_j2 : j₁ + 1 ≤ j₂ := hj_lt
    let A1 : ShigaCoin → ℝ := fun ω ↦ (1 - θ₁) *
      (shigaDiscZ γ u₀ b h M_h n (j₁ + 1) ω x₂ - shigaDiscZ γ u₀ b h M_h n j₁ ω x₂)
    let A2 : ShigaCoin → ℝ := fun ω ↦
      shigaDiscZ γ u₀ b h M_h n j₂ ω x₂ - shigaDiscZ γ u₀ b h M_h n (j₁ + 1) ω x₂
    let A3 : ShigaCoin → ℝ := fun ω ↦ θ₂ *
      (shigaDiscZ γ u₀ b h M_h n (j₂ + 1) ω x₂ - shigaDiscZ γ u₀ b h M_h n j₂ ω x₂)
    have hsplit : ∀ ω, shigaInterpZ γ u₀ b h M_h n s₂ ω x₂ -
          shigaInterpZ γ u₀ b h M_h n s₁ ω x₂ = (A1 ω + A2 ω) + A3 ω := fun ω ↦ by
      dsimp only [A1, A2, A3]
      rw [hI2 ω, hI1 ω]; ring
    have hsum_step : (1 - θ₁) + ((j₂ - (j₁ + 1) : ℕ) : ℝ) + θ₂ =
        (N : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ)) := by
      have hcast : ((j₂ - (j₁ + 1) : ℕ) : ℝ) = (j₂ : ℝ) - ((j₁ : ℝ) + 1) := by
        rw [Nat.cast_sub hj1_le_j2, Nat.cast_add, Nat.cast_one]
      rw [hcast]; simp only [θ₁, θ₂, u₁, u₂]; ring
    have h1_le : (1 - θ₁) * δ ≤ (s₂ : ℝ) - (s₁ : ℝ) := by
      have : 1 - θ₁ ≤ (N : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ)) := by
        linarith [Nat.cast_nonneg (α := ℝ) (j₂ - (j₁ + 1))]
      calc (1 - θ₁) * δ ≤ ((N : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ))) * δ :=
            mul_le_mul_of_nonneg_right this hδpos.le
        _ = ((s₂ : ℝ) - (s₁ : ℝ)) * ((N : ℝ) * δ) := by ring
        _ = (s₂ : ℝ) - (s₁ : ℝ) := by rw [hNδ, mul_one]
    have h2_le : ((j₂ - (j₁ + 1) : ℕ) : ℝ) * δ ≤ (s₂ : ℝ) - (s₁ : ℝ) := by
      have : ((j₂ - (j₁ + 1) : ℕ) : ℝ) ≤ (N : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ)) := by linarith
      calc ((j₂ - (j₁ + 1) : ℕ) : ℝ) * δ ≤ ((N : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ))) * δ :=
            mul_le_mul_of_nonneg_right this hδpos.le
        _ = ((s₂ : ℝ) - (s₁ : ℝ)) * ((N : ℝ) * δ) := by ring
        _ = (s₂ : ℝ) - (s₁ : ℝ) := by rw [hNδ, mul_one]
    have h3_le : θ₂ * δ ≤ (s₂ : ℝ) - (s₁ : ℝ) := by
      have : θ₂ ≤ (N : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ)) := by
        linarith [Nat.cast_nonneg (α := ℝ) (j₂ - (j₁ + 1))]
      calc θ₂ * δ ≤ ((N : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ))) * δ :=
            mul_le_mul_of_nonneg_right this hδpos.le
        _ = ((s₂ : ℝ) - (s₁ : ℝ)) * ((N : ℝ) * δ) := by ring
        _ = (s₂ : ℝ) - (s₁ : ℝ) := by rw [hNδ, mul_one]
    have hA1_int : Integrable (fun ω ↦ (A1 ω) ^ 26) shigaCoinMeasure := by
      simp only [A1, mul_pow]
      exact (integrable_shigaDiscZ_sub_pow (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        n (j₁ + 1) j₁ 26 x₂ x₂).const_mul _
    have hA2_int : Integrable (fun ω ↦ (A2 ω) ^ 26) shigaCoinMeasure :=
      integrable_shigaDiscZ_sub_pow (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        n j₂ (j₁ + 1) 26 x₂ x₂
    have hA3_int : Integrable (fun ω ↦ (A3 ω) ^ 26) shigaCoinMeasure := by
      simp only [A3, mul_pow]
      exact (integrable_shigaDiscZ_sub_pow (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        n (j₂ + 1) j₂ 26 x₂ x₂).const_mul _
    have hA1_bd : ∫ ω, (A1 ω) ^ 26 ∂shigaCoinMeasure ≤
        C_tm * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) := by
      simp only [A1, mul_pow, integral_const_mul]
      have hg := hCtm n j₁ (j₁ + 1) (Nat.le_succ j₁)
        (hj1_le_j2.trans ((Nat.le_succ j₂).trans hj₂_le)) x₂
      simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul] at hg
      have hp : (1 - θ₁) ^ 26 * δ ^ 3 ≤ ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 := by
        calc (1 - θ₁) ^ 26 * δ ^ 3 = (1 - θ₁) ^ 23 * ((1 - θ₁) * δ) ^ 3 := hpow26 (1 - θ₁)
          _ ≤ 1 * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 :=
              mul_le_mul (pow_le_one₀ (sub_nonneg.2 hθ₁1) (by linarith))
                (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hθ₁1) hδpos.le) h1_le 3)
                (by positivity) zero_le_one
          _ = ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 := one_mul _
      calc (1 - θ₁) ^ 26 * _ ≤ (1 - θ₁) ^ 26 * (C_tm * δ ^ 3 * exp (26 * lam * |x₂|)) :=
            mul_le_mul_of_nonneg_left hg (pow_nonneg (sub_nonneg.2 hθ₁1) 26)
        _ = C_tm * ((1 - θ₁) ^ 26 * δ ^ 3) * exp (26 * lam * |x₂|) := by
            rw [← mul_assoc, ← mul_assoc, mul_comm ((1 - θ₁) ^ 26) C_tm, mul_assoc C_tm]
        _ ≤ C_tm * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hCtm0) (exp_pos _).le
    have hA2_bd : ∫ ω, (A2 ω) ^ 26 ∂shigaCoinMeasure ≤
        C_tm * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) := by
      have hg := hCtm n (j₁ + 1) j₂ hj1_le_j2 ((Nat.le_succ j₂).trans hj₂_le) x₂
      exact hg.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2_le 3) hCtm0)
        (exp_pos _).le)
    have hA3_bd : ∫ ω, (A3 ω) ^ 26 ∂shigaCoinMeasure ≤
        C_tm * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) := by
      simp only [A3, mul_pow, integral_const_mul]
      have hg := hCtm n j₂ (j₂ + 1) (Nat.le_succ j₂) hj₂_le x₂
      simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul] at hg
      have hp : θ₂ ^ 26 * δ ^ 3 ≤ ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 := by
        calc θ₂ ^ 26 * δ ^ 3 = θ₂ ^ 23 * (θ₂ * δ) ^ 3 := hpow26 θ₂
          _ ≤ 1 * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 :=
              mul_le_mul (pow_le_one₀ hθ₂0 hθ₂1)
                (pow_le_pow_left₀ (mul_nonneg hθ₂0 hδpos.le) h3_le 3)
                (by positivity) zero_le_one
          _ = ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 := one_mul _
      calc θ₂ ^ 26 * _ ≤ θ₂ ^ 26 * (C_tm * δ ^ 3 * exp (26 * lam * |x₂|)) :=
            mul_le_mul_of_nonneg_left hg (pow_nonneg hθ₂0 26)
        _ = C_tm * (θ₂ ^ 26 * δ ^ 3) * exp (26 * lam * |x₂|) := by
            rw [← mul_assoc, ← mul_assoc, mul_comm (θ₂ ^ 26) C_tm, mul_assoc C_tm]
        _ ≤ C_tm * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hCtm0) (exp_pos _).le
    have h3sum : ∀ a b : ℝ, a * (b + b + b) = a * 3 * b := fun a b ↦ by ring
    calc ∫ ω, (shigaInterpZ γ u₀ b h M_h n s₂ ω x₂ -
            shigaInterpZ γ u₀ b h M_h n s₁ ω x₂) ^ 26 ∂shigaCoinMeasure
        ≤ ∫ ω, (2 : ℝ) ^ 50 * ((A1 ω) ^ 26 + (A2 ω) ^ 26 + (A3 ω) ^ 26) ∂shigaCoinMeasure := by
          refine integral_mono
            (integrable_shigaInterpZ_sub_pow (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
              n 26 s₂ s₁ x₂ x₂)
            (((hA1_int.add hA2_int).add hA3_int).const_mul _) fun ω ↦ ?_
          rw [hsplit ω]
          have hev : ∀ z : ℝ, |z| ^ 26 = z ^ 26 := fun z ↦ by
            rw [show (26 : ℕ) = 2 * 13 by norm_num, pow_mul, sq_abs, ← pow_mul]
          have h1 := (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (A1 ω + A2 ω) (A3 ω)) 26).trans
            (add_pow_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) (by norm_num : 1 ≤ 26))
          have h2 := (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (A1 ω) (A2 ω)) 26).trans
            (add_pow_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) (by norm_num : 1 ≤ 26))
          simp only [hev] at h1 h2
          have hA3nn : 0 ≤ (A3 ω) ^ 26 := by
            rw [show (26 : ℕ) = 2 * 13 by norm_num, pow_mul]; positivity
          have h25 : (2 : ℝ) ^ 25 ≤ (2 : ℝ) ^ 50 :=
            pow_le_pow_right₀ (by norm_num) (by norm_num)
          have h50 : (2 : ℝ) ^ 25 * (2 : ℝ) ^ 25 = (2 : ℝ) ^ 50 := by
            rw [← pow_add]
          have h3 : (2 : ℝ) ^ 25 * (A3 ω) ^ 26 ≤ (2 : ℝ) ^ 50 * (A3 ω) ^ 26 :=
            mul_le_mul_of_nonneg_right h25 hA3nn
          have h12 : (2 : ℝ) ^ 25 * ((A1 ω + A2 ω) ^ 26 + (A3 ω) ^ 26) ≤
              (2 : ℝ) ^ 25 * ((2 : ℝ) ^ 25 * ((A1 ω) ^ 26 + (A2 ω) ^ 26) + (A3 ω) ^ 26) :=
            mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (by positivity)
          have hexp : (2 : ℝ) ^ 25 * ((2 : ℝ) ^ 25 * ((A1 ω) ^ 26 + (A2 ω) ^ 26) + (A3 ω) ^ 26) =
              (2 : ℝ) ^ 50 * ((A1 ω) ^ 26 + (A2 ω) ^ 26) + (2 : ℝ) ^ 25 * (A3 ω) ^ 26 := by
            rw [mul_add, ← mul_assoc, h50]
          calc ((A1 ω + A2 ω) + A3 ω) ^ 26
              ≤ (2 : ℝ) ^ 25 * ((A1 ω + A2 ω) ^ 26 + (A3 ω) ^ 26) := h1
            _ ≤ (2 : ℝ) ^ 50 * ((A1 ω) ^ 26 + (A2 ω) ^ 26) + (2 : ℝ) ^ 25 * (A3 ω) ^ 26 :=
                h12.trans_eq hexp
            _ ≤ (2 : ℝ) ^ 50 * ((A1 ω) ^ 26 + (A2 ω) ^ 26) + (2 : ℝ) ^ 50 * (A3 ω) ^ 26 :=
                add_le_add le_rfl h3
            _ = (2 : ℝ) ^ 50 * ((A1 ω) ^ 26 + (A2 ω) ^ 26 + (A3 ω) ^ 26) := (mul_add ..).symm
      _ = (2 : ℝ) ^ 50 * ((∫ ω, (A1 ω) ^ 26 ∂shigaCoinMeasure) +
            (∫ ω, (A2 ω) ^ 26 ∂shigaCoinMeasure) +
            ∫ ω, (A3 ω) ^ 26 ∂shigaCoinMeasure) := by
          have hA12_int : Integrable (fun ω ↦ (A1 ω) ^ 26 + (A2 ω) ^ 26) shigaCoinMeasure :=
            hA1_int.add hA2_int
          rw [integral_const_mul, integral_add hA12_int hA3_int, integral_add hA1_int hA2_int]
      _ ≤ (2 : ℝ) ^ 50 * (C_tm * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) +
            C_tm * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) +
            C_tm * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA1_bd hA2_bd) hA3_bd) (by positivity)
      _ = ((2 : ℝ) ^ 50 * 3 * C_tm) * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) := by
          rw [h3sum, ← mul_assoc, ← mul_assoc]

/-- Uniform space-time `L^{26}` increment bound for the piecewise-linearly interpolated
stochastic convolution `shigaInterpZ` on `[0, T] × ℝ`. -/
theorem shigaInterpZ_increment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {lam C₀ : ℝ} (hlam : 0 < lam) (hC₀0 : 0 ≤ C₀)
    (hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h) (T : ℕ) :
    ∃ C_inc : ℝ, 0 ≤ C_inc ∧
      ∀ n : ℕ, ∀ t₁ t₂ : ℝ≥0, (t₁ : ℝ) ≤ (T : ℝ) → (t₂ : ℝ) ≤ (T : ℝ) → ∀ x₁ x₂ : ℝ,
        ∫ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ - shigaInterpZ γ u₀ b h M_h n t₂ ω x₂) ^ 26
            ∂shigaCoinMeasure ≤
          C_inc * (|(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 + |x₁ - x₂| ^ 6) *
            (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)) := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_sp, hCsp0, hCsp⟩ := shigaDiscZ_spatial_increment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn
    hlam hC₀0 hu₀_exp b hh_meas hh_summ hh_sum (T + 1)
  obtain ⟨C_tm, hCtm0, hCtm⟩ := shigaDiscZ_temporal_increment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn
    hlam hC₀0 hu₀_exp b hh_meas hh_summ hh_sum (T + 1)
  set C_inc : ℝ := (2 : ℝ) ^ 25 * max C_sp ((2 : ℝ) ^ 50 * 3 * C_tm)
  refine ⟨C_inc, by positivity, fun n t₁ t₂ ht₁ ht₂ x₁ x₂ ↦ ?_⟩
  set N : ℕ := shigaStepsPerUnit b M_h n
  have hNpos : 1 ≤ N := shigaStepsPerUnit_pos b M_h n
  -- Step 1: spatial increment at fixed t₁
  have hsp : ∫ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ -
        shigaInterpZ γ u₀ b h M_h n t₁ ω x₂) ^ 26 ∂shigaCoinMeasure ≤
      C_sp * |x₁ - x₂| ^ 6 * (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)) := by
    set u : ℝ := (N : ℝ) * (t₁ : ℝ)
    set j : ℕ := ⌊u⌋₊
    set θ : ℝ := u - (j : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.2 (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t₁.2))
    have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one u]
    have hj_le : j ≤ T * N := Nat.floor_le_of_le (by
      push_cast; rw [mul_comm (T : ℝ)]; exact mul_le_mul_of_nonneg_left ht₁ (Nat.cast_nonneg N))
    have hj1_le : j + 1 ≤ (T + 1) * N := by rw [Nat.add_mul, one_mul]; omega
    have hpt : ∀ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ -
          shigaInterpZ γ u₀ b h M_h n t₁ ω x₂) ^ 26 ≤
        (1 - θ) * (shigaDiscZ γ u₀ b h M_h n j ω x₁ - shigaDiscZ γ u₀ b h M_h n j ω x₂) ^ 26 +
        θ * (shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₁ -
          shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₂) ^ 26 := by
      intro ω
      have hI : ∀ y, shigaInterpZ γ u₀ b h M_h n t₁ ω y =
          (1 - θ) * shigaDiscZ γ u₀ b h M_h n j ω y +
            θ * shigaDiscZ γ u₀ b h M_h n (j + 1) ω y := fun _ ↦ rfl
      have hlin : shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ - shigaInterpZ γ u₀ b h M_h n t₁ ω x₂ =
          (1 - θ) * (shigaDiscZ γ u₀ b h M_h n j ω x₁ - shigaDiscZ γ u₀ b h M_h n j ω x₂) +
          θ * (shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₁ -
            shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₂) := by
        rw [hI x₁, hI x₂]; ring
      rw [hlin]
      set d1 : ℝ := |shigaDiscZ γ u₀ b h M_h n j ω x₁ - shigaDiscZ γ u₀ b h M_h n j ω x₂|
      set d2 : ℝ :=
        |shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₁ - shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₂|
      have habs : |(1 - θ) * (shigaDiscZ γ u₀ b h M_h n j ω x₁ -
              shigaDiscZ γ u₀ b h M_h n j ω x₂) +
            θ * (shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₁ -
              shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₂)| ≤
          (1 - θ) * d1 + θ * d2 :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hθ1), abs_of_nonneg hθ0])
      have hc := (convexOn_pow 26 (𝕜 := ℝ)).2 (x := d1) (y := d2)
        (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (abs_nonneg _))
        (sub_nonneg.2 hθ1) hθ0 (by ring)
      simp only [smul_eq_mul] at hc
      have hpow := (pow_le_pow_left₀ (abs_nonneg _) habs 26).trans hc
      have hev : ∀ z : ℝ, |z| ^ 26 = z ^ 26 := fun z ↦ by
        rw [show (26 : ℕ) = 2 * 13 by norm_num, pow_mul, sq_abs, ← pow_mul]
      simpa only [d1, d2, hev] using hpow
    have hint1 := integrable_shigaDiscZ_sub_pow (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
      n j j 26 x₁ x₂
    have hint2 := integrable_shigaDiscZ_sub_pow (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
      n (j + 1) (j + 1) 26 x₁ x₂
    calc ∫ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ -
            shigaInterpZ γ u₀ b h M_h n t₁ ω x₂) ^ 26 ∂shigaCoinMeasure
        ≤ ∫ ω, ((1 - θ) * (shigaDiscZ γ u₀ b h M_h n j ω x₁ -
              shigaDiscZ γ u₀ b h M_h n j ω x₂) ^ 26 +
            θ * (shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₁ -
              shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₂) ^ 26) ∂shigaCoinMeasure :=
          integral_mono
            (integrable_shigaInterpZ_sub_pow (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
              n 26 t₁ t₁ x₁ x₂)
            ((hint1.const_mul _).add (hint2.const_mul _)) hpt
      _ = (1 - θ) * (∫ ω, (shigaDiscZ γ u₀ b h M_h n j ω x₁ -
              shigaDiscZ γ u₀ b h M_h n j ω x₂) ^ 26 ∂shigaCoinMeasure) +
          θ * (∫ ω, (shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₁ -
              shigaDiscZ γ u₀ b h M_h n (j + 1) ω x₂) ^ 26 ∂shigaCoinMeasure) := by
          rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (1 - θ) * (C_sp * |x₁ - x₂| ^ 6 * (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|))) +
          θ * (C_sp * |x₁ - x₂| ^ 6 * (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|))) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hCsp n j ((Nat.le_succ j).trans hj1_le) x₁ x₂)
              (sub_nonneg.2 hθ1))
            (mul_le_mul_of_nonneg_left (hCsp n (j + 1) hj1_le x₁ x₂) hθ0)
      _ = C_sp * |x₁ - x₂| ^ 6 * (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)) := by ring
  -- Step 2: temporal increment at fixed x₂ (ordered helper)
  have htm_ord : ∀ s₁ s₂ : ℝ≥0, s₁ ≤ s₂ → (s₂ : ℝ) ≤ (T : ℝ) →
      ∫ ω, (shigaInterpZ γ u₀ b h M_h n s₂ ω x₂ - shigaInterpZ γ u₀ b h M_h n s₁ ω x₂) ^ 26
          ∂shigaCoinMeasure ≤
        ((2 : ℝ) ^ 50 * 3 * C_tm) * ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 * exp (26 * lam * |x₂|) :=
    fun _ _ hs12 hs2T ↦
      shigaInterpZ_time_increment_ord hu₀_cont hu₀_nn b hh_meas hh_bdd hCtm0 hCtm n x₂ hs12 hs2T
  -- Step 3: temporal increment for unordered (t₁, t₂)
  have htm : ∫ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x₂ -
        shigaInterpZ γ u₀ b h M_h n t₂ ω x₂) ^ 26 ∂shigaCoinMeasure ≤
      ((2 : ℝ) ^ 50 * 3 * C_tm) * |(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 *
        (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)) := by
    have hexp_le : exp (26 * lam * |x₂|) ≤ exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|) := by
      linarith [exp_pos (26 * lam * |x₁|)]
    rcases le_total t₁ t₂ with hle | hle
    · have hsymm : ∀ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x₂ -
            shigaInterpZ γ u₀ b h M_h n t₂ ω x₂) ^ 26 =
          (shigaInterpZ γ u₀ b h M_h n t₂ ω x₂ - shigaInterpZ γ u₀ b h M_h n t₁ ω x₂) ^ 26 := by
        intro ω
        have : shigaInterpZ γ u₀ b h M_h n t₁ ω x₂ - shigaInterpZ γ u₀ b h M_h n t₂ ω x₂ =
            -(shigaInterpZ γ u₀ b h M_h n t₂ ω x₂ - shigaInterpZ γ u₀ b h M_h n t₁ ω x₂) := by ring
        rw [this, neg_pow, show (-1 : ℝ) ^ 26 = 1 by norm_num, one_mul]
      simp_rw [hsymm]
      have hdt0 : 0 ≤ (t₂ : ℝ) - (t₁ : ℝ) := sub_nonneg.2 (NNReal.coe_le_coe.2 hle)
      have habs : (t₂ : ℝ) - (t₁ : ℝ) = |(t₁ : ℝ) - (t₂ : ℝ)| := by
        rw [abs_sub_comm, abs_of_nonneg hdt0]
      rw [← habs]
      exact (htm_ord t₁ t₂ hle ht₂).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    · have hdt0 : 0 ≤ (t₁ : ℝ) - (t₂ : ℝ) := sub_nonneg.2 (NNReal.coe_le_coe.2 hle)
      have habs : (t₁ : ℝ) - (t₂ : ℝ) = |(t₁ : ℝ) - (t₂ : ℝ)| := (abs_of_nonneg hdt0).symm
      rw [← habs]
      exact (htm_ord t₂ t₁ hle ht₁).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  -- Step 4: combine spatial + temporal
  have hint_sp := integrable_shigaInterpZ_sub_pow (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
    n 26 t₁ t₁ x₁ x₂
  have hint_tm := integrable_shigaInterpZ_sub_pow (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
    n 26 t₁ t₂ x₂ x₂
  calc ∫ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ - shigaInterpZ γ u₀ b h M_h n t₂ ω x₂) ^ 26
          ∂shigaCoinMeasure
      ≤ ∫ ω, (2 : ℝ) ^ 25 *
          ((shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ - shigaInterpZ γ u₀ b h M_h n t₁ ω x₂) ^ 26 +
            (shigaInterpZ γ u₀ b h M_h n t₁ ω x₂ - shigaInterpZ γ u₀ b h M_h n t₂ ω x₂) ^ 26)
          ∂shigaCoinMeasure := by
        refine integral_mono
          (integrable_shigaInterpZ_sub_pow (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
            n 26 t₁ t₂ x₁ x₂)
          ((hint_sp.add hint_tm).const_mul _) fun ω ↦ ?_
        set d1 : ℝ :=
          shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ - shigaInterpZ γ u₀ b h M_h n t₁ ω x₂
        set d2 : ℝ :=
          shigaInterpZ γ u₀ b h M_h n t₁ ω x₂ - shigaInterpZ γ u₀ b h M_h n t₂ ω x₂
        have htri : shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ - shigaInterpZ γ u₀ b h M_h n t₂ ω x₂ =
            d1 + d2 := by
          dsimp only [d1, d2]; ring
        rw [htri]
        have hpow := (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le d1 d2) 26).trans
          (add_pow_le_two_pow_mul (abs_nonneg d1) (abs_nonneg d2) (by norm_num : 1 ≤ 26))
        have hev : ∀ z : ℝ, |z| ^ 26 = z ^ 26 := fun z ↦ by
          rw [show (26 : ℕ) = 2 * 13 by norm_num, pow_mul, sq_abs, ← pow_mul]
        simpa only [d1, d2, hev] using hpow
    _ = (2 : ℝ) ^ 25 *
          ((∫ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ -
              shigaInterpZ γ u₀ b h M_h n t₁ ω x₂) ^ 26 ∂shigaCoinMeasure) +
            ∫ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x₂ -
              shigaInterpZ γ u₀ b h M_h n t₂ ω x₂) ^ 26 ∂shigaCoinMeasure) := by
        rw [integral_const_mul, integral_add hint_sp hint_tm]
    _ ≤ (2 : ℝ) ^ 25 *
          (C_sp * |x₁ - x₂| ^ 6 * (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)) +
            ((2 : ℝ) ^ 50 * 3 * C_tm) * |(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 *
              (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|))) :=
        mul_le_mul_of_nonneg_left (add_le_add hsp htm) (by positivity)
    _ ≤ C_inc * (|(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 + |x₁ - x₂| ^ 6) *
          (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)) := by
        have h1 : C_sp ≤ max C_sp ((2 : ℝ) ^ 50 * 3 * C_tm) := le_max_left _ _
        have h2 : (2 : ℝ) ^ 50 * 3 * C_tm ≤ max C_sp ((2 : ℝ) ^ 50 * 3 * C_tm) := le_max_right _ _
        have hsum : C_sp * |x₁ - x₂| ^ 6 + ((2 : ℝ) ^ 50 * 3 * C_tm) * |(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 ≤
            max C_sp ((2 : ℝ) ^ 50 * 3 * C_tm) * (|(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 + |x₁ - x₂| ^ 6) := by
          nlinarith [pow_nonneg (abs_nonneg (x₁ - x₂)) 6,
            pow_nonneg (abs_nonneg ((t₁ : ℝ) - (t₂ : ℝ))) 3]
        calc (2 : ℝ) ^ 25 *
              (C_sp * |x₁ - x₂| ^ 6 * (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)) +
                ((2 : ℝ) ^ 50 * 3 * C_tm) * |(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 *
                  (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)))
            = (2 : ℝ) ^ 25 * (C_sp * |x₁ - x₂| ^ 6 +
                ((2 : ℝ) ^ 50 * 3 * C_tm) * |(t₁ : ℝ) - (t₂ : ℝ)| ^ 3) *
                (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)) := by ring
          _ ≤ (2 : ℝ) ^ 25 * (max C_sp ((2 : ℝ) ^ 50 * 3 * C_tm) *
                (|(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 + |x₁ - x₂| ^ 6)) *
                (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
                (by positivity)
          _ = C_inc * (|(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 + |x₁ - x₂| ^ 6) *
                (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)) := by simp only [C_inc]; ring

/-- Unit-square rescaled continuous random field `shigaBoxMap`: maps `p = (s, y) ∈ I × I` to
`shigaInterpZ ... (T * s) ω (a + (b_end - a) * y)`. -/
def shigaBoxMap (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (T : ℕ) (a b_end : ℝ) (n : ℕ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (ω : ShigaCoin) : C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p ↦ shigaInterpZ γ u₀ b h M_h n
      ⟨(T : ℝ) * (p.1 : ℝ), mul_nonneg (Nat.cast_nonneg T) p.1.2.1⟩
      ω (a + (b_end - a) * (p.2 : ℝ)), by
    have ht : Continuous (fun p : unitInterval × unitInterval ↦
        (⟨(T : ℝ) * (p.1 : ℝ), mul_nonneg (Nat.cast_nonneg T) p.1.2.1⟩ : ℝ≥0)) :=
      Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) _
    have hx : Continuous (fun p : unitInterval × unitInterval ↦ a + (b_end - a) * (p.2 : ℝ)) :=
      continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
    exact (continuous_shigaInterpZ hu₀_cont hu₀_nn b hh_meas hh_bdd n ω).comp (ht.prodMk hx)⟩

@[simp] lemma shigaBoxMap_apply (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (T : ℕ) (a b_end : ℝ) (n : ℕ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (ω : ShigaCoin) (p : unitInterval × unitInterval) :
    shigaBoxMap γ u₀ b h M_h T a b_end n hu₀_cont hu₀_nn hh_meas hh_bdd ω p =
      shigaInterpZ γ u₀ b h M_h n
        ⟨(T : ℝ) * (p.1 : ℝ), mul_nonneg (Nat.cast_nonneg T) p.1.2.1⟩
        ω (a + (b_end - a) * (p.2 : ℝ)) := rfl

lemma measurable_shigaBoxMap_eval (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (T : ℕ) (a b_end : ℝ) (n : ℕ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (p : unitInterval × unitInterval) :
    Measurable (fun ω : ShigaCoin ↦
      shigaBoxMap γ u₀ b h M_h T a b_end n hu₀_cont hu₀_nn hh_meas hh_bdd ω p) := by
  set t : ℝ≥0 := ⟨(T : ℝ) * (p.1 : ℝ), mul_nonneg (Nat.cast_nonneg T) p.1.2.1⟩
  set x : ℝ := a + (b_end - a) * (p.2 : ℝ)
  set N : ℕ := shigaStepsPerUnit b M_h n
  set j : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊
  set θ : ℝ := (N : ℝ) * (t : ℝ) - (j : ℝ)
  have hsub : ∀ k ω, shigaDiscZ γ u₀ b h M_h n k ω x =
      shigaDiscU γ u₀ b h M_h n k ω x -
        shigaHeatFlow ((k : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x := fun k ω ↦ by
    linarith [shigaDiscU_eq_heatFlow_add_discZ (γ := γ)
      hu₀_cont hu₀_nn b hh_meas hh_bdd n k ω x]
  have heq : (fun ω ↦ shigaBoxMap γ u₀ b h M_h T a b_end n hu₀_cont hu₀_nn hh_meas hh_bdd ω p) =
      fun ω ↦ (1 - θ) * (shigaDiscU γ u₀ b h M_h n j ω x -
          shigaHeatFlow ((j : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x) +
        θ * (shigaDiscU γ u₀ b h M_h n (j + 1) ω x -
          shigaHeatFlow (((j + 1 : ℕ) : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x) := by
    ext ω
    change (1 - θ) * shigaDiscZ γ u₀ b h M_h n j ω x +
        θ * shigaDiscZ γ u₀ b h M_h n (j + 1) ω x = _
    rw [hsub j ω, hsub (j + 1) ω]
  rw [heq]
  have hm1 : Measurable (fun ω ↦ shigaDiscU γ u₀ b h M_h n j ω x -
      shigaHeatFlow ((j : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x) :=
    (measurable_comp_shigaDiscU γ u₀ b h M_h n j (fun f ↦
      f x - shigaHeatFlow ((j : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x)).mono
      ((shigaCoinFiltration (n + 1)).le _) le_rfl
  have hm2 : Measurable (fun ω ↦ shigaDiscU γ u₀ b h M_h n (j + 1) ω x -
      shigaHeatFlow (((j + 1 : ℕ) : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x) :=
    (measurable_comp_shigaDiscU γ u₀ b h M_h n (j + 1) (fun f ↦
      f x - shigaHeatFlow (((j + 1 : ℕ) : ℝ) * shigaStepSize b M_h n)
        (shigaInitCutoff u₀ n) x)).mono
      ((shigaCoinFiltration (n + 1)).le _) le_rfl
  exact (measurable_const.mul hm1).add (measurable_const.mul hm2)

/-- Uniform `lintegral` `edist ^ 26` increment bound for `shigaBoxMap` matching
`dyadic_chaining_2d_tail` and `dyadic_chaining_2d_sup_lintegral` with `q = 26, β = 3`,
keeping the spatial exponential weight `exp (26 * lam * max |a| |b_end|)` explicitly factored. -/
theorem shigaBoxMap_edist_lintegral_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {lam C₀ : ℝ} (hlam : 0 < lam) (hC₀0 : 0 ≤ C₀)
    (hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h) (T : ℕ) :
    ∃ C_inc : ℝ, 0 ≤ C_inc ∧
      ∀ a b_end : ℝ, ∀ n : ℕ, ∀ p₁ p₂ : unitInterval × unitInterval,
        ∫⁻ ω, edist
            (shigaBoxMap γ u₀ b h M_h T a b_end n hu₀_cont hu₀_nn hh_meas
              (abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum) ω p₁)
            (shigaBoxMap γ u₀ b h M_h T a b_end n hu₀_cont hu₀_nn hh_meas
              (abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum) ω p₂) ^ (26 : ℝ) ∂shigaCoinMeasure ≤
          ENNReal.ofReal (2 * C_inc * ((T : ℝ) ^ 3 + |b_end - a| ^ 6) *
            exp (26 * lam * max |a| |b_end|)) *
            ENNReal.ofReal (dist p₁ p₂) ^ (3 : ℝ) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_inc, hCinc0, hCinc⟩ := shigaInterpZ_increment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn
    hlam hC₀0 hu₀_exp b hh_meas hh_summ hh_sum T
  refine ⟨C_inc, hCinc0, fun a b_end n p₁ p₂ ↦ ?_⟩
  set t₁ : ℝ≥0 := ⟨(T : ℝ) * (p₁.1 : ℝ), mul_nonneg (Nat.cast_nonneg T) p₁.1.2.1⟩
  set t₂ : ℝ≥0 := ⟨(T : ℝ) * (p₂.1 : ℝ), mul_nonneg (Nat.cast_nonneg T) p₂.1.2.1⟩
  set x₁ : ℝ := a + (b_end - a) * (p₁.2 : ℝ)
  set x₂ : ℝ := a + (b_end - a) * (p₂.2 : ℝ)
  have ht₁ : (t₁ : ℝ) ≤ (T : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg T) p₁.1.2.2
  have ht₂ : (t₂ : ℝ) ≤ (T : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg T) p₂.1.2.2
  have hx_bound : ∀ y : unitInterval, |a + (b_end - a) * (y : ℝ)| ≤ max |a| |b_end| := fun y ↦ by
    have h1 : a + (b_end - a) * (y : ℝ) = (1 - (y : ℝ)) * a + (y : ℝ) * b_end := by ring
    rw [h1]
    calc |(1 - (y : ℝ)) * a + (y : ℝ) * b_end|
        ≤ |(1 - (y : ℝ)) * a| + |(y : ℝ) * b_end| := abs_add_le _ _
      _ = (1 - (y : ℝ)) * |a| + (y : ℝ) * |b_end| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 y.2.2), abs_of_nonneg y.2.1]
      _ ≤ (1 - (y : ℝ)) * max |a| |b_end| + (y : ℝ) * max |a| |b_end| :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 y.2.2))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) y.2.1)
      _ = max |a| |b_end| := by ring
  have hd_le1 : dist p₁ p₂ ≤ 1 := by
    rw [Prod.dist_eq, max_le_iff]
    constructor <;>
    · rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor <;> linarith [p₁.1.2.1, p₁.1.2.2, p₂.1.2.1, p₂.1.2.2,
        p₁.2.2.1, p₁.2.2.2, p₂.2.2.1, p₂.2.2.2]
  have hdt : |(t₁ : ℝ) - (t₂ : ℝ)| ≤ (T : ℝ) * dist p₁ p₂ := by
    have : (t₁ : ℝ) - (t₂ : ℝ) = (T : ℝ) * ((p₁.1 : ℝ) - (p₂.1 : ℝ)) := by
      change (T : ℝ) * (p₁.1 : ℝ) - (T : ℝ) * (p₂.1 : ℝ) = _; ring
    rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg T)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
    rw [← Real.dist_eq, ← Subtype.dist_eq]
    exact le_trans (le_max_left _ _) (Prod.dist_eq (x := p₁) (y := p₂)).symm.le
  have hdx : |x₁ - x₂| ≤ |b_end - a| * dist p₁ p₂ := by
    have : x₁ - x₂ = (b_end - a) * ((p₁.2 : ℝ) - (p₂.2 : ℝ)) := by simp only [x₁, x₂]; ring
    rw [this, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.dist_eq, ← Subtype.dist_eq]
    exact le_trans (le_max_right _ _) (Prod.dist_eq (x := p₁) (y := p₂)).symm.le
  have hinc_real :
      ∫ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ - shigaInterpZ γ u₀ b h M_h n t₂ ω x₂) ^ 26
          ∂shigaCoinMeasure ≤
        (2 * C_inc * ((T : ℝ) ^ 3 + |b_end - a| ^ 6) * exp (26 * lam * max |a| |b_end|)) *
          (dist p₁ p₂) ^ 3 := by
    have hd6 : (dist p₁ p₂) ^ 6 ≤ (dist p₁ p₂) ^ 3 := by
      calc (dist p₁ p₂) ^ 6 = (dist p₁ p₂) ^ 3 * (dist p₁ p₂) ^ 3 := by ring
        _ ≤ 1 * (dist p₁ p₂) ^ 3 :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ dist_nonneg hd_le1) (pow_nonneg dist_nonneg 3)
        _ = (dist p₁ p₂) ^ 3 := one_mul _
    have hgeom : |(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 + |x₁ - x₂| ^ 6 ≤
        ((T : ℝ) ^ 3 + |b_end - a| ^ 6) * (dist p₁ p₂) ^ 3 := by
      have h1 : |(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 ≤ (T : ℝ) ^ 3 * (dist p₁ p₂) ^ 3 := by
        calc |(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 ≤ ((T : ℝ) * dist p₁ p₂) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) hdt 3
          _ = (T : ℝ) ^ 3 * (dist p₁ p₂) ^ 3 := mul_pow _ _ 3
      have h2 : |x₁ - x₂| ^ 6 ≤ |b_end - a| ^ 6 * (dist p₁ p₂) ^ 3 := by
        calc |x₁ - x₂| ^ 6 ≤ (|b_end - a| * dist p₁ p₂) ^ 6 :=
              pow_le_pow_left₀ (abs_nonneg _) hdx 6
          _ = |b_end - a| ^ 6 * (dist p₁ p₂) ^ 6 := mul_pow _ _ 6
          _ ≤ |b_end - a| ^ 6 * (dist p₁ p₂) ^ 3 :=
              mul_le_mul_of_nonneg_left hd6 (pow_nonneg (abs_nonneg _) 6)
      linarith
    have hexp : exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|) ≤
        2 * exp (26 * lam * max |a| |b_end|) := by
      have h1 : exp (26 * lam * |x₁|) ≤ exp (26 * lam * max |a| |b_end|) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left (hx_bound p₁.2) (by positivity))
      have h2 : exp (26 * lam * |x₂|) ≤ exp (26 * lam * max |a| |b_end|) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left (hx_bound p₂.2) (by positivity))
      linarith
    calc _ ≤ C_inc * (|(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 + |x₁ - x₂| ^ 6) *
            (exp (26 * lam * |x₁|) + exp (26 * lam * |x₂|)) := hCinc n t₁ t₂ ht₁ ht₂ x₁ x₂
      _ ≤ C_inc * (((T : ℝ) ^ 3 + |b_end - a| ^ 6) * (dist p₁ p₂) ^ 3) *
            (2 * exp (26 * lam * max |a| |b_end|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgeom hCinc0) hexp (by positivity) (by positivity)
      _ = (2 * C_inc * ((T : ℝ) ^ 3 + |b_end - a| ^ 6) * exp (26 * lam * max |a| |b_end|)) *
            (dist p₁ p₂) ^ 3 := by ring
  have hlhs : ∫⁻ ω, edist
        (shigaBoxMap γ u₀ b h M_h T a b_end n hu₀_cont hu₀_nn hh_meas hh_bdd ω p₁)
        (shigaBoxMap γ u₀ b h M_h T a b_end n hu₀_cont hu₀_nn hh_meas hh_bdd ω p₂) ^ (26 : ℝ)
        ∂shigaCoinMeasure =
      ENNReal.ofReal (∫ ω, (shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ -
        shigaInterpZ γ u₀ b h M_h n t₂ ω x₂) ^ 26 ∂shigaCoinMeasure) := by
    have hint := integrable_shigaInterpZ_sub_pow (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
      n 26 t₁ t₂ x₁ x₂
    have hnn : ∀ ω, 0 ≤ (shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ -
        shigaInterpZ γ u₀ b h M_h n t₂ ω x₂) ^ 26 := fun ω ↦ by
      rw [show (26 : ℕ) = 2 * 13 by norm_num, pow_mul]; positivity
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)]
    refine lintegral_congr fun ω ↦ ?_
    rw [shigaBoxMap_apply, shigaBoxMap_apply, edist_dist, Real.dist_eq]
    change ENNReal.ofReal |shigaInterpZ γ u₀ b h M_h n t₁ ω x₁ -
        shigaInterpZ γ u₀ b h M_h n t₂ ω x₂| ^ (26 : ℝ) = _
    rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _)]
    congr 1
    rw [show (26 : ℕ) = 2 * 13 by norm_num, pow_mul, sq_abs, ← pow_mul]
  have hrpow3 : ENNReal.ofReal (dist p₁ p₂) ^ (3 : ℝ) = ENNReal.ofReal ((dist p₁ p₂) ^ 3) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow dist_nonneg]
  rw [hlhs, hrpow3, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hinc_real

/-- Uniform convergence of the piecewise-linearly interpolated deterministic initial heat flow
`shigaInterpInit` to `shigaHeatFlow t u₀ x` on every compact rectangle `[0, T] × [-R, R]`. -/
theorem shigaInterpInit_tendsto_uniform
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    {C_half : ℝ} (hChalf : ∀ x, |u₀ x| * exp (-(1 / 2 : ℝ) * |x|) ≤ C_half)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ)
    (T : ℕ) {R : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) → ∀ x : ℝ, |x| ≤ R →
      |shigaInterpInit u₀ b M_h n t x - shigaHeatFlow (t : ℝ) u₀ x| < ε := by
  have hChalf0 : 0 ≤ C_half := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hChalf 0)
  -- Step 1: cutoff error < ε / 2 uniformly on [0, T + 1] × [-R, R]
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ,
      2 * C_half * exp (-(N₁ : ℝ) / 2) * exp ((T : ℝ) + 1) * exp R < ε / 2 := by
    have htend : Tendsto (fun n : ℕ ↦
        (2 * C_half * exp ((T : ℝ) + 1) * exp R) * exp (-(n : ℝ) / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ exp (-(n : ℝ) / 2)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp
            (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)))).congr
          fun n ↦ by dsimp only [Function.comp_apply]; rw [neg_div]
      simpa [mul_zero] using h1.const_mul (2 * C_half * exp ((T : ℝ) + 1) * exp R)
    obtain ⟨N₁, hN₁⟩ := (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).exists
    exact ⟨N₁, by linarith⟩
  -- Step 2: uniform continuity of (t, x) ↦ shigaHeatFlow t u₀ x on compact [0, T+1] × [-R, R]
  let K : Set (ℝ≥0 × ℝ) := Icc (0 : ℝ≥0) ⟨(T : ℝ) + 1, by positivity⟩ ×ˢ Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (fun p : ℝ≥0 × ℝ ↦ shigaHeatFlow (p.1 : ℝ) u₀ p.2) K :=
    hK.uniformContinuousOn_of_continuous
      (continuous_shigaHeatFlow_of_tempered hu₀_cont hChalf).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη_uc⟩ := huc (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / η)
  refine ⟨max N₁ N₂, fun n hn t ht x hx ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  set N : ℕ := shigaStepsPerUnit b M_h n
  have hNpos : 1 ≤ N := shigaStepsPerUnit_pos b M_h n
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδ_lt_η : δ < η := by
    have h1 : δ ≤ 1 / (n + 1 : ℝ) := shigaStepSize_le_inv b M_h n
    have h2 : 1 / η < (n + 1 : ℝ) := by
      have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn2
      linarith
    have h3 : 1 / (n + 1 : ℝ) < η := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
      have := (div_lt_iff₀ hη).1 h2
      linarith
    exact h1.trans_lt h3
  set u : ℝ := (N : ℝ) * (t : ℝ)
  set j : ℕ := ⌊u⌋₊
  set θ : ℝ := u - (j : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2))
  have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one u]
  have hcut_err : ∀ s : ℝ, 0 ≤ s → s ≤ (T : ℝ) + 1 →
      |shigaHeatFlow s (shigaInitCutoff u₀ n) x - shigaHeatFlow s u₀ x| < ε / 2 := by
    intro s hs0 hsT
    have hsub := abs_shigaHeatFlow_sub_cutoff_le hu₀_cont.aestronglyMeasurable hChalf0 hChalf
      (n + 1 : ℝ) hs0 x
    rw [abs_sub_comm] at hsub
    have hle1 : exp (-(n + 1 : ℝ) / 2) ≤ exp (-(N₁ : ℝ) / 2) :=
      exp_le_exp.2 (by
        have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn1
        linarith)
    have hle2 : exp s ≤ exp ((T : ℝ) + 1) := exp_le_exp.2 hsT
    have hle3 : exp |x| ≤ exp R := exp_le_exp.2 hx
    have h1 : 2 * C_half * exp (-(n + 1 : ℝ) / 2) * exp s * exp |x| ≤
        2 * C_half * exp (-(N₁ : ℝ) / 2) * exp ((T : ℝ) + 1) * exp R := by
      gcongr
    have heq : (fun y ↦ u₀ y * shigaCutoff (n + 1 : ℝ) y) = shigaInitCutoff u₀ n := rfl
    rw [heq] at hsub
    exact (hsub.trans h1).trans_lt hN₁
  set s₁ : ℝ≥0 := ⟨(j : ℝ) * δ, mul_nonneg (Nat.cast_nonneg j) hδpos.le⟩
  set s₂ : ℝ≥0 := ⟨((j + 1 : ℕ) : ℝ) * δ, mul_nonneg (Nat.cast_nonneg _) hδpos.le⟩
  have hs1_le_t : (s₁ : ℝ) ≤ (t : ℝ) := by
    change (j : ℝ) * (1 / (N : ℝ)) ≤ (t : ℝ)
    rw [mul_one_div, div_le_iff₀ hNposR]
    linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2)]
  have ht_le_s2 : (t : ℝ) ≤ (s₂ : ℝ) := by
    change (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (1 / (N : ℝ))
    rw [mul_one_div, le_div_iff₀ hNposR, Nat.cast_add, Nat.cast_one]
    linarith [Nat.lt_floor_add_one u]
  have hs2_sub_s1 : (s₂ : ℝ) - (s₁ : ℝ) = δ := by
    change ((j + 1 : ℕ) : ℝ) * δ - (j : ℝ) * δ = δ
    rw [Nat.cast_add, Nat.cast_one]; ring
  have hs2_le : (s₂ : ℝ) ≤ (T : ℝ) + 1 := by
    have hδ1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
    linarith
  have hx_mem : x ∈ Icc (-R) R := abs_le.1 hx
  have htK : (t, x) ∈ K :=
    ⟨⟨t.2, by exact_mod_cast (by linarith : (t : ℝ) ≤ (T : ℝ) + 1)⟩, hx_mem⟩
  have hs1K : (s₁, x) ∈ K :=
    ⟨⟨s₁.2, by exact_mod_cast (by linarith : (s₁ : ℝ) ≤ (T : ℝ) + 1)⟩, hx_mem⟩
  have hs2K : (s₂, x) ∈ K := ⟨⟨s₂.2, by exact_mod_cast hs2_le⟩, hx_mem⟩
  have hd1 : dist (s₁, x) (t, x) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, NNReal.dist_eq,
      abs_of_nonpos (by linarith)]
    linarith
  have hd2 : dist (s₂, x) (t, x) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, NNReal.dist_eq,
      abs_of_nonneg (by linarith)]
    linarith
  have huc1 : |shigaHeatFlow (s₁ : ℝ) u₀ x - shigaHeatFlow (t : ℝ) u₀ x| < ε / 2 := by
    simpa [Real.dist_eq] using hη_uc (s₁, x) hs1K (t, x) htK hd1
  have huc2 : |shigaHeatFlow (s₂ : ℝ) u₀ x - shigaHeatFlow (t : ℝ) u₀ x| < ε / 2 := by
    simpa [Real.dist_eq] using hη_uc (s₂, x) hs2K (t, x) htK hd2
  have herr1 :
      |shigaHeatFlow (s₁ : ℝ) (shigaInitCutoff u₀ n) x - shigaHeatFlow (t : ℝ) u₀ x| < ε := by
    have hc1 := hcut_err (s₁ : ℝ) s₁.2 (by linarith)
    linarith [abs_sub_le (shigaHeatFlow (s₁ : ℝ) (shigaInitCutoff u₀ n) x)
      (shigaHeatFlow (s₁ : ℝ) u₀ x) (shigaHeatFlow (t : ℝ) u₀ x)]
  have herr2 :
      |shigaHeatFlow (s₂ : ℝ) (shigaInitCutoff u₀ n) x - shigaHeatFlow (t : ℝ) u₀ x| < ε := by
    have hc2 := hcut_err (s₂ : ℝ) s₂.2 hs2_le
    linarith [abs_sub_le (shigaHeatFlow (s₂ : ℝ) (shigaInitCutoff u₀ n) x)
      (shigaHeatFlow (s₂ : ℝ) u₀ x) (shigaHeatFlow (t : ℝ) u₀ x)]
  have hlin : shigaInterpInit u₀ b M_h n t x - shigaHeatFlow (t : ℝ) u₀ x =
      (1 - θ) * (shigaHeatFlow (s₁ : ℝ) (shigaInitCutoff u₀ n) x - shigaHeatFlow (t : ℝ) u₀ x) +
      θ * (shigaHeatFlow (s₂ : ℝ) (shigaInitCutoff u₀ n) x - shigaHeatFlow (t : ℝ) u₀ x) := by
    have hI : shigaInterpInit u₀ b M_h n t x =
        (1 - θ) * shigaHeatFlow (s₁ : ℝ) (shigaInitCutoff u₀ n) x +
          θ * shigaHeatFlow (s₂ : ℝ) (shigaInitCutoff u₀ n) x := rfl
    rw [hI]; ring
  rw [hlin]
  calc |(1 - θ) * (shigaHeatFlow (s₁ : ℝ) (shigaInitCutoff u₀ n) x - shigaHeatFlow (t : ℝ) u₀ x) +
        θ * (shigaHeatFlow (s₂ : ℝ) (shigaInitCutoff u₀ n) x - shigaHeatFlow (t : ℝ) u₀ x)|
      ≤ |(1 - θ) * (shigaHeatFlow (s₁ : ℝ) (shigaInitCutoff u₀ n) x - shigaHeatFlow (t : ℝ) u₀ x)| +
        |θ * (shigaHeatFlow (s₂ : ℝ) (shigaInitCutoff u₀ n) x - shigaHeatFlow (t : ℝ) u₀ x)| :=
        abs_add_le _ _
    _ = (1 - θ) * |shigaHeatFlow (s₁ : ℝ) (shigaInitCutoff u₀ n) x - shigaHeatFlow (t : ℝ) u₀ x| +
        θ * |shigaHeatFlow (s₂ : ℝ) (shigaInitCutoff u₀ n) x - shigaHeatFlow (t : ℝ) u₀ x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hθ1), abs_of_nonneg hθ0]
    _ < (1 - θ) * ε + θ * ε := by
        rcases eq_or_lt_of_le hθ0 with h0 | hpos
        · rw [← h0]; linarith
        · rcases eq_or_lt_of_le hθ1 with h1 | hlt
          · rw [h1]; linarith
          · exact add_lt_add (mul_lt_mul_of_pos_left herr1 (by linarith))
              (mul_lt_mul_of_pos_left herr2 hpos)
    _ = ε := by ring


end TemporalAndBox

end ProbabilityTheory.Shiga
