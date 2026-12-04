module

public import PaperLib.Probability.ParabolicSPDE.ShigaBounds
public import PaperLib.Probability.ParabolicSPDE.ShigaChain

/-!
# Space-Time Kolmogorov/Hölder Increment Bounds and Rescaled Box Maps for Shiga's Scheme

This module derives uniform `L^{26}` space-time increment bounds for the discrete and
piecewise-linearly interpolated stochastic convolutions `shigaDiscZ` and `shigaInterpZ`,
packages the unit-square rescaled random continuous fields `shigaBoxMap`, and proves uniform
compact convergence of the deterministic initial heat-flow term `shigaInterpInit`.

1. **Master convolution moment bound** (`shiga_conv_kernel_moment_bound`): factors the BDG,
   Bessel/environment channel, discrete Jensen, integral Jensen, and Fubini steps once for an
   arbitrary weighted kernel family `D : ℕ → ℝ → ℝ` on any index subset `S ⊆ range m`.
2. **Grid increment bounds** (`shigaDiscZ_spatial_increment_bound`,
   `shigaDiscZ_temporal_increment_bound`): instantiate the master bound at `p = 13` (`2p = 26`)
   to obtain `|x - x'|^6` spatial and `h^3` temporal moment bounds with exponential weights.
3. **Interpolated increment bounds, rescaled box maps, and deterministic convergence**
   (`shigaInterpZ_increment_bound`, `shigaBoxMap`, `shigaBoxMap_edist_lintegral_bound`,
   `shigaInterpInit_tendsto_uniform`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Master Weighted Kernel-Convolution `L^{2p}` Moment Bound -/

section KernelConvolutionBound

/-- Master `L^{2p}` moment bound for a discrete Rademacher double-sum stochastic convolution
with arbitrary measurable kernels `D j` supported on `S ⊆ range m` and positive step weights
`wA, wB`. -/
theorem shiga_conv_kernel_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    (n m : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {a C_mom : ℝ} (ha0 : 0 ≤ a) (hCmom0 : 0 ≤ C_mom)
    (hmom : ∀ j ∈ range m, ∀ y : ℝ,
      ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure ≤
        C_mom * exp (a * |y|))
    (S : Finset ℕ) (hS : S ⊆ range m) (D : ℕ → ℝ → ℝ)
    (hD_meas : ∀ j ∈ S, Measurable (D j))
    (hD_sq_int : ∀ j ∈ S, Integrable (fun y ↦ (D j y) ^ 2) volume)
    (hD_abs_int : ∀ j ∈ S, Integrable (fun y ↦ |D j y|) volume)
    (hD_sq_exp_int : ∀ j ∈ S, Integrable (fun y ↦ (D j y) ^ 2 * exp (a * |y|)) volume)
    (hD_abs_exp_int : ∀ j ∈ S, Integrable (fun y ↦ |D j y| * exp (a * |y|)) volume)
    (wA wB : ℕ → ℝ) (hwA_pos : ∀ j ∈ S, 0 < wA j) (hwB_pos : ∀ j ∈ S, 0 < wB j)
    {WA WB κA κB EA EB : ℝ} (hWA0 : 0 ≤ WA) (hWB0 : 0 ≤ WB)
    (hκA0 : 0 ≤ κA) (hκB0 : 0 ≤ κB)
    (hwA_sum : ∑ j ∈ S, wA j ≤ WA) (hwB_sum : ∑ j ∈ S, wB j ≤ WB)
    (hκA : ∀ j ∈ S, (shigaStepSize b M_h n / wA j) * ∫ y, (D j y) ^ 2 ≤ κA)
    (hD_L1_le : ∀ j ∈ S, ∫ y, |D j y| ≤ 2)
    (hκB : ∀ j ∈ S, (shigaStepSize b M_h n / wB j) * ∫ y, |D j y| ≤ κB)
    (hEA : ∑ j ∈ S, shigaStepSize b M_h n * ∫ y, (D j y) ^ 2 * exp (a * |y|) ≤ EA)
    (hEB : ∑ j ∈ S, shigaStepSize b M_h n * ∫ y, |D j y| * exp (a * |y|) ≤ EB) :
    ∫ ω, (∑ j ∈ S,
        (∑ k ∈ range (n + 1),
            (√(shigaStepSize b M_h n) *
              ∫ y : ℝ, D j y * (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
                shigaBasisClamp b n k y)) * shigaXi j k ω +
          ∑ k ∈ range (n + 1),
            (√(shigaStepSize b M_h n) *
              ∫ y : ℝ, D j y * (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) *
                shigaEta j k ω)) ^ (2 * p) ∂shigaCoinMeasure ≤
      rademacherBdgConst p * (2 : ℝ) ^ (p - 1) *
        (WA ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1) * (1 + C_mom) * EA +
          WB ^ (p - 1) * (2 * max M_h 0) ^ p * κB ^ (p - 1) * C_mom * EB) := by
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : γ ≤ 1 := hγ₂.le
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  set M_h' : ℝ := max M_h 0
  have hMh'0 : 0 ≤ M_h' := le_max_right _ _
  set C_bdg : ℝ := rademacherBdgConst p
  have hCbdg0 : 0 ≤ C_bdg := (rademacherBdgConst_pos p).le
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  have hM₀' : ∀ y, shigaInitCutoff u₀ n y ≤ M₀ := fun y ↦ (le_abs_self _).trans (hM₀ y)
  let FA : ℕ → ℕ → (ℝ → ℝ) → ℝ := fun j k f ↦
    if j ∈ S then
      √δ * ∫ y : ℝ, D j y * (shigaSigma γ (n + 1 : ℝ) (f y) * shigaBasisClamp b n k y)
    else 0
  let FB : ℕ → ℕ → (ℝ → ℝ) → ℝ := fun j k f ↦
    if j ∈ S then √δ * ∫ y : ℝ, D j y * (f y * h k y) else 0
  let A : ℕ → ℕ → ShigaCoin → ℝ := fun j k ω ↦ FA j k (shigaDiscU γ u₀ b h M_h n j ω)
  let B : ℕ → ℕ → ShigaCoin → ℝ := fun j k ω ↦ FB j k (shigaDiscU γ u₀ b h M_h n j ω)
  have hsum_eq : (fun ω ↦ (∑ j ∈ S,
        (∑ k ∈ range (n + 1),
            (√δ * ∫ y : ℝ, D j y * (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
                shigaBasisClamp b n k y)) * shigaXi j k ω +
          ∑ k ∈ range (n + 1),
            (√δ * ∫ y : ℝ, D j y * (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) *
                shigaEta j k ω)) ^ (2 * p)) =
      fun ω ↦ (∑ j ∈ range m, (∑ k ∈ range (n + 1), A j k ω * shigaXi j k ω +
        ∑ k ∈ range (n + 1), B j k ω * shigaEta j k ω)) ^ (2 * p) := by
    ext ω; congr 1
    symm
    rw [← Finset.sum_subset hS]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [A, B, FA, FB, hj, ↓reduceIte]
    · intro j _ hjS
      simp only [A, B, FA, FB, hjS, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hsum_eq]
  have hbdg := rademacher_bdg_double_sum (K := n + 1) (Nat.succ_pos n) m A B
    (fun j _ k _ ↦ stronglyMeasurable_comp_shigaDiscU γ u₀ b h M_h n j (FA j k))
    (fun j _ k _ ↦ stronglyMeasurable_comp_shigaDiscU γ u₀ b h M_h n j (FB j k))
    (fun j _ k _ ↦ exists_abs_le_comp_shigaDiscU γ u₀ b h M_h n j (FA j k))
    (fun j _ k _ ↦ exists_abs_le_comp_shigaDiscU γ u₀ b h M_h n j (FB j k)) hp
  let FIA : ℕ → (ℝ → ℝ) → ℝ := fun j f ↦
    if j ∈ S then 6 * δ * ∫ y : ℝ, (D j y) ^ 2 * (1 + (f y) ^ 2) else 0
  let FIB : ℕ → (ℝ → ℝ) → ℝ := fun j f ↦
    if j ∈ S then M_h' * δ * (∫ y : ℝ, |D j y|) * ∫ y : ℝ, |D j y| * (f y) ^ 2 else 0
  let I_A : ℕ → ShigaCoin → ℝ := fun j ω ↦ FIA j (shigaDiscU γ u₀ b h M_h n j ω)
  let I_B : ℕ → ShigaCoin → ℝ := fun j ω ↦ FIB j (shigaDiscU γ u₀ b h M_h n j ω)
  have hchA : ∀ j ∈ range m, ∀ ω, ∑ k ∈ range (n + 1), (A j k ω) ^ 2 ≤ I_A j ω := by
    intro j _ ω
    by_cases hjS : j ∈ S
    · simp only [A, FA, I_A, FIA, hjS, ↓reduceIte]
      have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
      have hUj_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω
      have hUj_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' j ω
      set B_j : ℝ := (3 / 2 : ℝ) ^ j * M₀
      have hD2 := hD_sq_int j hjS
      let f : ℝ → ℝ := fun y ↦
        D j y * shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y)
      have hf_meas : AEStronglyMeasurable f volume :=
        (hD_meas j hjS).aestronglyMeasurable.mul
          ((measurable_shigaSigma γ _).comp hUj_cont.measurable).aestronglyMeasurable
      have hf_memLp : MemLp f 2 volume := by
        rw [memLp_two_iff_integrable_sq hf_meas]
        refine Integrable.mono' (hD2.const_mul (((n + 1 : ℝ) * B_j) ^ 2))
          (hf_meas.pow 2) (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simp only [f, mul_pow]
        have hsig_nn := shigaSigma_nonneg (γ := γ) (u := shigaDiscU γ u₀ b h M_h n j ω y)
          (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity)
        have hsig_le : shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) ≤
            (n + 1 : ℝ) * B_j :=
          (shigaSigma_le_mul (hUj_nn y)).trans
            (mul_le_mul_of_nonneg_left (hUj_le y) (by positivity))
        have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsig_nn hsig_le 2)
          (sq_nonneg (D j y))
        rw [mul_pow] at hsq
        linarith
      have hpull : ∑ k ∈ range (n + 1),
            (√δ * ∫ y : ℝ, D j y * (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
              shigaBasisClamp b n k y)) ^ 2 =
          δ * ∑ k ∈ range (n + 1), (∫ y : ℝ, f y * shigaBasisClamp b n k y) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [f, mul_pow, sq_sqrt hδpos.le, mul_assoc]
      rw [hpull]
      have hbess := sum_sq_integral_mul_shigaBasisClamp_le b hf_memLp n
      have hD2u2 :=
        integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j 2 ω hD2
      have hsig_sq : ∫ y : ℝ, (f y) ^ 2 ≤
          2 * ∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) := by
        rw [← integral_const_mul]
        have hint_rhs : Integrable (fun y : ℝ ↦ 2 * ((D j y) ^ 2 *
            (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2))) volume := by
          have heq : (fun y : ℝ ↦ 2 * ((D j y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2))) =
              fun y ↦ 2 * ((D j y) ^ 2 +
                (D j y) ^ 2 * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) := by ext y; ring
          rw [heq]; exact (hD2.add hD2u2).const_mul 2
        refine integral_mono ((memLp_two_iff_integrable_sq hf_meas).1 hf_memLp) hint_rhs fun y ↦ ?_
        simp only [f, mul_pow]
        have hsig_nn := shigaSigma_nonneg (γ := γ) (u := shigaDiscU γ u₀ b h M_h n j ω y)
          (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity)
        have hsig1 := shigaSigma_le_one_add (c := (n + 1 : ℝ)) hγ0 hγ1 (hUj_nn y)
        have hsq : shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ≤
            2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) :=
          (pow_le_pow_left₀ hsig_nn hsig1 2).trans
            (by nlinarith [sq_nonneg (1 - shigaDiscU γ u₀ b h M_h n j ω y)])
        have := mul_le_mul_of_nonneg_left hsq (sq_nonneg (D j y))
        linarith
      calc δ * ∑ k ∈ range (n + 1), (∫ y : ℝ, f y * shigaBasisClamp b n k y) ^ 2
          ≤ δ * (3 * ∫ y : ℝ, (f y) ^ 2) := mul_le_mul_of_nonneg_left hbess hδpos.le
        _ ≤ δ * (3 * (2 * ∫ y : ℝ, (D j y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsig_sq (by norm_num)) hδpos.le
        _ = 6 * δ * ∫ y : ℝ, (D j y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) := by ring
    · simp [A, FA, I_A, FIA, hjS]
  have hchB : ∀ j ∈ range m, ∀ ω, ∑ k ∈ range (n + 1), (B j k ω) ^ 2 ≤ I_B j ω := by
    intro j _ ω
    by_cases hjS : j ∈ S
    · simp only [B, FB, I_B, FIB, hjS, ↓reduceIte]
      have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
      have hUj_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω
      have hUj_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' j ω
      set B_j : ℝ := (3 / 2 : ℝ) ^ j * M₀
      have hBj0 : 0 ≤ B_j := by positivity
      have hW_int := hD_abs_int j hjS
      have hWU2_int :=
        integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j 2 ω hW_int
      have hWUh1 : ∀ k < n + 1, Integrable (fun y : ℝ ↦
          |D j y| * |shigaDiscU γ u₀ b h M_h n j ω y * h k y|) volume := by
        intro k _
        have hmeas : AEStronglyMeasurable
            (fun y ↦ |D j y| * |shigaDiscU γ u₀ b h M_h n j ω y * h k y|) volume :=
          ((continuous_abs.measurable.comp (hD_meas j hjS)).mul
            (continuous_abs.measurable.comp
              (hUj_cont.measurable.mul (hh_meas k)))).aestronglyMeasurable
        refine Integrable.mono' (hW_int.const_mul (B_j * √M_h')) hmeas
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
          abs_mul, abs_of_nonneg (hUj_nn y), mul_comm (B_j * √M_h')]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hUj_le y) (hh_bdd k y) (abs_nonneg _) hBj0) (abs_nonneg _)
      have hWUh2 : ∀ k < n + 1, Integrable (fun y : ℝ ↦
          |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y * h k y) ^ 2) volume := by
        intro k _
        have hmeas : AEStronglyMeasurable
            (fun y ↦ |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y * h k y) ^ 2) volume :=
          ((continuous_abs.measurable.comp (hD_meas j hjS)).mul
            ((hUj_cont.measurable.mul (hh_meas k)).pow_const 2)).aestronglyMeasurable
        refine Integrable.mono' (hW_int.const_mul ((B_j * √M_h') ^ 2)) hmeas
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)),
          ← sq_abs, abs_mul, abs_of_nonneg (hUj_nn y), mul_comm ((B_j * √M_h') ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (hUj_nn y) (abs_nonneg _))
            (mul_le_mul (hUj_le y) (hh_bdd k y) (abs_nonneg _) hBj0) 2) (abs_nonneg _)
      have hpull : ∑ k ∈ range (n + 1),
            (√δ * ∫ y : ℝ, D j y * (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) ^ 2 =
          δ * ∑ k ∈ range (n + 1),
            (∫ y : ℝ, D j y * (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, sq_sqrt hδpos.le]
      rw [hpull]
      have henv := sum_sq_integral_mul_env_le hh_summ hh_sum hW_int hWU2_int hWUh1 hWUh2
      calc δ * ∑ k ∈ range (n + 1),
            (∫ y : ℝ, D j y * (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) ^ 2
          ≤ δ * (M_h' * (∫ y : ℝ, |D j y|) *
              ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) :=
            mul_le_mul_of_nonneg_left henv hδpos.le
        _ = M_h' * δ * (∫ y : ℝ, |D j y|) *
              ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 := by ring
    · simp [B, FB, I_B, FIB, hjS]
  -- Pointwise Jensen bounds on Channel A and Channel B
  have hIA_pt : ∀ ω, (∑ j ∈ range m, I_A j ω) ^ p ≤
      (WA ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1)) *
        ∑ j ∈ S, δ * ∫ y : ℝ, (D j y) ^ 2 *
          (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) := by
    intro ω
    have hsubS : ∑ j ∈ range m, I_A j ω = ∑ j ∈ S, I_A j ω :=
      (Finset.sum_subset hS fun j _ hjS ↦ by simp [I_A, FIA, hjS]).symm
    rw [hsubS]
    have hrew : ∑ j ∈ S, I_A j ω =
        ∑ j ∈ S, wA j * (6 * (δ / wA j) *
          ∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [I_A, FIA, hj, ↓reduceIte]
      field_simp [(hwA_pos j hj).ne']
    rw [hrew]
    have hfj := finset_sum_pow_le_sum_pow_mul S (w := wA)
      (a := fun j ↦ 6 * (δ / wA j) *
        ∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2))
      (fun j hj ↦ (hwA_pos j hj).le)
      (fun j hj ↦ mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hδpos.le (hwA_pos j hj).le))
        (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (by positivity))) hp
    have hw_pow : (∑ j ∈ S, wA j) ^ (p - 1) ≤ WA ^ (p - 1) :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun j hj ↦ (hwA_pos j hj).le) hwA_sum (p - 1)
    have hterm_le : ∀ j ∈ S,
        wA j * (6 * (δ / wA j) *
          ∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) ^ p ≤
        ((6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1)) *
          (δ * ∫ y : ℝ, (D j y) ^ 2 *
            (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) := by
      intro j hj
      have hwpos := hwA_pos j hj
      have hD2 := hD_sq_int j hj
      have hD2u2 :=
        integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j 2 ω hD2
      have hD2u2p :=
        integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j (2 * p) ω hD2
      have hD2_g : Integrable (fun y : ℝ ↦
          (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) volume := by
        have heq : (fun y : ℝ ↦ (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) =
            (fun y ↦ (D j y) ^ 2) +
              (fun y ↦ (D j y) ^ 2 * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) := by
          ext y; simp only [Pi.add_apply]; ring
        rw [heq]; exact hD2.add hD2u2
      have hD2_2p : Integrable (fun y : ℝ ↦
          (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) volume := by
        have heq : (fun y : ℝ ↦ (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) =
            (fun y ↦ (D j y) ^ 2) +
              (fun y ↦ (D j y) ^ 2 * (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) := by
          ext y; simp only [Pi.add_apply]; ring
        rw [heq]; exact hD2.add hD2u2p
      have hD2_gp : Integrable (fun y : ℝ ↦
          (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p) volume := by
        have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
        refine Integrable.mono' (hD2_2p.const_mul ((2 : ℝ) ^ (p - 1)))
          (hD2.aestronglyMeasurable.mul
            (((continuous_const.add (hUj_cont.pow 2)).pow p).aestronglyMeasurable))
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
        have hadd := add_pow_le_two_pow_mul (a := (1 : ℝ))
          (b := (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) zero_le_one (sq_nonneg _) hp
        rw [one_pow, ← pow_mul] at hadd
        have := mul_le_mul_of_nonneg_left hadd (sq_nonneg (D j y))
        linarith
      have hjens := integral_mul_pow_le (K := fun y ↦ (D j y) ^ 2)
        (g := fun y ↦ 1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)
        (fun _ ↦ sq_nonneg _) (fun _ ↦ by positivity) hD2 hD2_g hp hD2_gp
      have hadd_int : ∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p ≤
          (2 : ℝ) ^ (p - 1) * ∫ y : ℝ, (D j y) ^ 2 *
            (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) := by
        rw [← integral_const_mul]
        refine integral_mono hD2_gp (hD2_2p.const_mul _) fun y ↦ ?_
        have hadd := add_pow_le_two_pow_mul (a := (1 : ℝ))
          (b := (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) zero_le_one (sq_nonneg _) hp
        rw [one_pow, ← pow_mul] at hadd
        have := mul_le_mul_of_nonneg_left hadd (sq_nonneg (D j y))
        linarith
      have hcoeff_eq : wA j * (6 * (δ / wA j)) ^ p * (∫ y : ℝ, (D j y) ^ 2) ^ (p - 1) =
          (6 : ℝ) ^ p * δ * ((δ / wA j) * ∫ y : ℝ, (D j y) ^ 2) ^ (p - 1) := by
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
        have h1 : wA j * (δ / wA j) ^ p = δ * (δ / wA j) ^ (p - 1) := by
          conv_lhs => rw [hp1, pow_succ]
          field_simp [hwpos.ne']
        rw [mul_pow, mul_pow]
        calc wA j * ((6 : ℝ) ^ p * (δ / wA j) ^ p) * (∫ y : ℝ, (D j y) ^ 2) ^ (p - 1)
            = (6 : ℝ) ^ p * (wA j * (δ / wA j) ^ p) * (∫ y : ℝ, (D j y) ^ 2) ^ (p - 1) := by ring
          _ = (6 : ℝ) ^ p * (δ * (δ / wA j) ^ (p - 1)) * (∫ y : ℝ, (D j y) ^ 2) ^ (p - 1) := by
              rw [h1]
          _ = (6 : ℝ) ^ p * δ * ((δ / wA j) ^ (p - 1) * (∫ y : ℝ, (D j y) ^ 2) ^ (p - 1)) := by
              ring
      have hκ_pow : ((δ / wA j) * ∫ y : ℝ, (D j y) ^ 2) ^ (p - 1) ≤ κA ^ (p - 1) :=
        pow_le_pow_left₀ (mul_nonneg (div_nonneg hδpos.le hwpos.le)
          (integral_nonneg fun _ ↦ sq_nonneg _)) (hκA j hj) (p - 1)
      calc wA j * (6 * (δ / wA j) *
              ∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) ^ p
          = wA j * (6 * (δ / wA j)) ^ p *
              (∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) ^ p := by
            rw [mul_pow]; ring
        _ ≤ wA j * (6 * (δ / wA j)) ^ p *
              ((∫ y : ℝ, (D j y) ^ 2) ^ (p - 1) *
                ∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p) :=
            mul_le_mul_of_nonneg_left hjens (by positivity)
        _ = (wA j * (6 * (δ / wA j)) ^ p * (∫ y : ℝ, (D j y) ^ 2) ^ (p - 1)) *
              ∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p := by ring
        _ = ((6 : ℝ) ^ p * δ * ((δ / wA j) * ∫ y : ℝ, (D j y) ^ 2) ^ (p - 1)) *
              ∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p := by
            rw [hcoeff_eq]
        _ ≤ ((6 : ℝ) ^ p * δ * κA ^ (p - 1)) *
              ((2 : ℝ) ^ (p - 1) * ∫ y : ℝ, (D j y) ^ 2 *
                (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hκ_pow (by positivity)) hadd_int
              (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (by positivity)) (by positivity)
        _ = ((6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1)) *
              (δ * ∫ y : ℝ, (D j y) ^ 2 *
                (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) := by ring
    calc (∑ j ∈ S, wA j * (6 * (δ / wA j) *
            ∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2))) ^ p
        ≤ (∑ j ∈ S, wA j) ^ (p - 1) * ∑ j ∈ S, wA j * (6 * (δ / wA j) *
            ∫ y : ℝ, (D j y) ^ 2 * (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) ^ p := hfj
      _ ≤ WA ^ (p - 1) * ∑ j ∈ S, ((6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1)) *
            (δ * ∫ y : ℝ, (D j y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) :=
          mul_le_mul hw_pow (Finset.sum_le_sum hterm_le)
            (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hwA_pos j hj).le (pow_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hδpos.le (hwA_pos j hj).le))
                (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (by positivity))) p))
            (by positivity)
      _ = (WA ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1)) *
            ∑ j ∈ S, δ * ∫ y : ℝ, (D j y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) := by
          rw [← Finset.mul_sum]; ring
  have hIB_pt : ∀ ω, (∑ j ∈ range m, I_B j ω) ^ p ≤
      (WB ^ (p - 1) * (2 * M_h') ^ p * κB ^ (p - 1)) *
        ∑ j ∈ S, δ * ∫ y : ℝ, |D j y| *
          (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) := by
    intro ω
    have hsubS : ∑ j ∈ range m, I_B j ω = ∑ j ∈ S, I_B j ω :=
      (Finset.sum_subset hS fun j _ hjS ↦ by simp [I_B, FIB, hjS]).symm
    rw [hsubS]
    have hrew : ∑ j ∈ S, I_B j ω =
        ∑ j ∈ S, wB j * (M_h' * (δ / wB j) * (∫ y : ℝ, |D j y|) *
          ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [I_B, FIB, hj, ↓reduceIte]
      field_simp [(hwB_pos j hj).ne']
    rw [hrew]
    have hfj := finset_sum_pow_le_sum_pow_mul S (w := wB)
      (a := fun j ↦ M_h' * (δ / wB j) * (∫ y : ℝ, |D j y|) *
        ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)
      (fun j hj ↦ (hwB_pos j hj).le)
      (fun j hj ↦ mul_nonneg (mul_nonneg (mul_nonneg hMh'0 (div_nonneg hδpos.le (hwB_pos j hj).le))
        (integral_nonneg fun _ ↦ abs_nonneg _))
        (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))) hp
    have hw_pow : (∑ j ∈ S, wB j) ^ (p - 1) ≤ WB ^ (p - 1) :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun j hj ↦ (hwB_pos j hj).le) hwB_sum (p - 1)
    have hterm_le : ∀ j ∈ S,
        wB j * (M_h' * (δ / wB j) * (∫ y : ℝ, |D j y|) *
          ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p ≤
        ((2 * M_h') ^ p * κB ^ (p - 1)) *
          (δ * ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) := by
      intro j hj
      have hwpos := hwB_pos j hj
      have hW_int := hD_abs_int j hj
      have hWU2 :=
        integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j 2 ω hW_int
      have hWU2p :=
        integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j (2 * p) ω hW_int
      have hWU2p' : Integrable (fun y : ℝ ↦
          |D j y| * ((shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p) volume := by
        simpa only [← pow_mul] using hWU2p
      have hjens := integral_mul_pow_le (K := fun y ↦ |D j y|)
        (g := fun y ↦ (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)
        (fun _ ↦ abs_nonneg _) (fun _ ↦ sq_nonneg _) hW_int hWU2 hp hWU2p'
      simp only [← pow_mul] at hjens
      set L : ℝ := ∫ y : ℝ, |D j y|
      have hL0 : 0 ≤ L := integral_nonneg fun _ ↦ abs_nonneg _
      have hL2 : L ≤ 2 := hD_L1_le j hj
      have hcoeff_eq : wB j * (M_h' * (δ / wB j) * L) ^ p * L ^ (p - 1) =
          M_h' ^ p * δ * ((δ / wB j) * L) ^ (p - 1) * L ^ p := by
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
        have h1 : wB j * (δ / wB j) ^ p = δ * (δ / wB j) ^ (p - 1) := by
          conv_lhs => rw [hp1, pow_succ]
          field_simp [hwpos.ne']
        rw [mul_pow, mul_pow, mul_pow]
        calc wB j * (M_h' ^ p * (δ / wB j) ^ p * L ^ p) * L ^ (p - 1)
            = M_h' ^ p * (wB j * (δ / wB j) ^ p) * L ^ (p - 1) * L ^ p := by ring
          _ = M_h' ^ p * (δ * (δ / wB j) ^ (p - 1)) * L ^ (p - 1) * L ^ p := by rw [h1]
          _ = M_h' ^ p * δ * ((δ / wB j) ^ (p - 1) * L ^ (p - 1)) * L ^ p := by ring
      have hκ_pow : ((δ / wB j) * L) ^ (p - 1) ≤ κB ^ (p - 1) :=
        pow_le_pow_left₀ (mul_nonneg (div_nonneg hδpos.le hwpos.le) hL0) (hκB j hj) (p - 1)
      have hL_pow : L ^ p ≤ (2 : ℝ) ^ p := pow_le_pow_left₀ hL0 hL2 p
      calc wB j * (M_h' * (δ / wB j) * L *
              ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p
          = wB j * (M_h' * (δ / wB j) * L) ^ p *
              (∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p := by
            rw [mul_pow]; ring
        _ ≤ wB j * (M_h' * (δ / wB j) * L) ^ p *
              (L ^ (p - 1) * ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) :=
            mul_le_mul_of_nonneg_left hjens (by positivity)
        _ = (wB j * (M_h' * (δ / wB j) * L) ^ p * L ^ (p - 1)) *
              ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) := by ring
        _ = (M_h' ^ p * δ * ((δ / wB j) * L) ^ (p - 1) * L ^ p) *
              ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) := by
            rw [hcoeff_eq]
        _ ≤ (M_h' ^ p * δ * κB ^ (p - 1) * (2 : ℝ) ^ p) *
              ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hκ_pow (by positivity)) hL_pow
                (pow_nonneg hL0 p) (by positivity))
              (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _)
                (pow_nonneg (shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω _) _))
        _ = ((2 * M_h') ^ p * κB ^ (p - 1)) *
              (δ * ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) := by
            rw [mul_pow]; ring
    calc (∑ j ∈ S, wB j * (M_h' * (δ / wB j) * (∫ y : ℝ, |D j y|) *
            ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)) ^ p
        ≤ (∑ j ∈ S, wB j) ^ (p - 1) * ∑ j ∈ S, wB j *
            (M_h' * (δ / wB j) * (∫ y : ℝ, |D j y|) *
              ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ^ p := hfj
      _ ≤ WB ^ (p - 1) * ∑ j ∈ S, ((2 * M_h') ^ p * κB ^ (p - 1)) *
            (δ * ∫ y : ℝ, |D j y| * (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) :=
          mul_le_mul hw_pow (Finset.sum_le_sum hterm_le)
            (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hwB_pos j hj).le (pow_nonneg
              (mul_nonneg (mul_nonneg (mul_nonneg hMh'0 (div_nonneg hδpos.le (hwB_pos j hj).le))
                (integral_nonneg fun _ ↦ abs_nonneg _))
                (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))) p))
            (by positivity)
      _ = (WB ^ (p - 1) * (2 * M_h') ^ p * κB ^ (p - 1)) *
            ∑ j ∈ S, δ * ∫ y : ℝ, |D j y| *
              (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) := by
          rw [← Finset.mul_sum]; ring
  -- Integrate over ω and swap with spatial integrals
  have hsq_int : Integrable (fun ω ↦ (∑ j ∈ range m,
        (∑ k ∈ range (n + 1), (A j k ω) ^ 2 +
          ∑ k ∈ range (n + 1), (B j k ω) ^ 2)) ^ p) shigaCoinMeasure :=
    integrable_pow_finset_sum_comp_shigaDiscU γ u₀ b h M_h n m p
      (fun j f ↦ ∑ k ∈ range (n + 1), (FA j k f) ^ 2 + ∑ k ∈ range (n + 1), (FB j k f) ^ 2)
  have hIA_int : Integrable (fun ω ↦ (∑ j ∈ range m, I_A j ω) ^ p) shigaCoinMeasure :=
    integrable_pow_finset_sum_comp_shigaDiscU γ u₀ b h M_h n m p FIA
  have hIB_int : Integrable (fun ω ↦ (∑ j ∈ range m, I_B j ω) ^ p) shigaCoinMeasure :=
    integrable_pow_finset_sum_comp_shigaDiscU γ u₀ b h M_h n m p FIB
  have htermA_int : ∀ j ∈ S, Integrable (fun ω ↦ δ * ∫ y : ℝ, (D j y) ^ 2 *
        (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) shigaCoinMeasure := fun j _ ↦
    integrable_comp_shigaDiscU γ u₀ b h M_h n j
      (fun f ↦ δ * ∫ y : ℝ, (D j y) ^ 2 * (1 + (f y) ^ (2 * p)))
  have htermB_int : ∀ j ∈ S, Integrable (fun ω ↦ δ * ∫ y : ℝ, |D j y| *
        (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)) shigaCoinMeasure := fun j _ ↦
    integrable_comp_shigaDiscU γ u₀ b h M_h n j
      (fun f ↦ δ * ∫ y : ℝ, |D j y| * (f y) ^ (2 * p))
  have hEA_int : ∫ ω, (∑ j ∈ range m, I_A j ω) ^ p ∂shigaCoinMeasure ≤
      WA ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1) * (1 + C_mom) * EA := by
    calc ∫ ω, (∑ j ∈ range m, I_A j ω) ^ p ∂shigaCoinMeasure
        ≤ ∫ ω, ((WA ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1)) *
            ∑ j ∈ S, δ * (∫ y : ℝ, (D j y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)))) ∂shigaCoinMeasure :=
          integral_mono hIA_int ((integrable_finsetSum S htermA_int).const_mul _) hIA_pt
      _ = (WA ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1)) *
            ∑ j ∈ S, ∫ ω, (δ * (∫ y : ℝ, (D j y) ^ 2 *
              (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p)))) ∂shigaCoinMeasure := by
          rw [integral_const_mul, integral_finsetSum S htermA_int]
      _ ≤ (WA ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1)) *
            ∑ j ∈ S, (1 + C_mom) * (δ * ∫ y : ℝ, (D j y) ^ 2 * exp (a * |y|)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
          have hD2 := hD_sq_int j hj
          have hD2e := hD_sq_exp_int j hj
          have hsplit : (fun ω ↦ ∫ y : ℝ, (D j y) ^ 2 *
                (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) =
              fun ω ↦ (∫ y : ℝ, (D j y) ^ 2) +
                ∫ y : ℝ, (D j y) ^ 2 * (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) := by
            ext ω
            have heq : (fun y : ℝ ↦ (D j y) ^ 2 *
                  (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) =
                fun y ↦ (D j y) ^ 2 +
                  (D j y) ^ 2 * (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) := by
              ext y; ring
            rw [heq, integral_add hD2
              (integrable_mul_shigaDiscU_pow γ hu₀_cont hu₀_nn b hh_meas hh_bdd n j (2 * p) ω hD2)]
          rw [integral_const_mul, hsplit,
            integral_add (integrable_const _) (integrable_comp_shigaDiscU γ u₀ b h M_h n j
              (fun f ↦ ∫ y : ℝ, (D j y) ^ 2 * (f y) ^ (2 * p))),
            integral_const, probReal_univ, one_smul,
            integral_shigaDiscU_pow_swap hu₀_cont hu₀_nn b hh_meas hh_bdd n j (2 * p) hD2]
          have h1le : ∫ y : ℝ, (D j y) ^ 2 ≤ ∫ y : ℝ, (D j y) ^ 2 * exp (a * |y|) :=
            integral_mono hD2 hD2e fun y ↦
              le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (mul_nonneg ha0 (abs_nonneg y)))
          have hD2E_int : Integrable (fun y : ℝ ↦ (D j y) ^ 2 *
              ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure) volume := by
            refine Integrable.mono' (hD2e.const_mul C_mom)
              (hD2.aestronglyMeasurable.mul
                (aestronglyMeasurable_integral_shigaDiscU_pow hu₀_cont hu₀_nn b hh_meas hh_bdd
                  n j (2 * p))) (Eventually.of_forall fun y ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
              abs_of_nonneg (integral_nonneg fun ω ↦
                pow_nonneg (shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω y) _)]
            have hmy := hmom j (hS hj) y
            have := mul_le_mul_of_nonneg_left hmy (sq_nonneg (D j y))
            linarith
          have h2le : ∫ y : ℝ, (D j y) ^ 2 *
                ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure ≤
              C_mom * ∫ y : ℝ, (D j y) ^ 2 * exp (a * |y|) := by
            rw [← integral_const_mul]
            refine integral_mono hD2E_int (hD2e.const_mul C_mom) fun y ↦ ?_
            have := mul_le_mul_of_nonneg_left (hmom j (hS hj) y) (sq_nonneg (D j y))
            linarith
          have hsum_le : (∫ y : ℝ, (D j y) ^ 2) +
                ∫ y : ℝ, (D j y) ^ 2 *
                  ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure ≤
              (1 + C_mom) * ∫ y : ℝ, (D j y) ^ 2 * exp (a * |y|) := by linarith
          calc δ * ((∫ y : ℝ, (D j y) ^ 2) + ∫ y : ℝ, (D j y) ^ 2 *
                ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure)
              ≤ δ * ((1 + C_mom) * ∫ y : ℝ, (D j y) ^ 2 * exp (a * |y|)) :=
                mul_le_mul_of_nonneg_left hsum_le hδpos.le
            _ = (1 + C_mom) * (δ * ∫ y : ℝ, (D j y) ^ 2 * exp (a * |y|)) := by ring
      _ = (WA ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1) * (1 + C_mom)) *
            ∑ j ∈ S, δ * ∫ y : ℝ, (D j y) ^ 2 * exp (a * |y|) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ WA ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1) * (1 + C_mom) * EA :=
          mul_le_mul_of_nonneg_left hEA (by positivity)
  have hEB_int : ∫ ω, (∑ j ∈ range m, I_B j ω) ^ p ∂shigaCoinMeasure ≤
      WB ^ (p - 1) * (2 * M_h') ^ p * κB ^ (p - 1) * C_mom * EB := by
    calc ∫ ω, (∑ j ∈ range m, I_B j ω) ^ p ∂shigaCoinMeasure
        ≤ ∫ ω, ((WB ^ (p - 1) * (2 * M_h') ^ p * κB ^ (p - 1)) *
            ∑ j ∈ S, δ * (∫ y : ℝ, |D j y| *
              (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) ∂shigaCoinMeasure :=
          integral_mono hIB_int ((integrable_finsetSum S htermB_int).const_mul _) hIB_pt
      _ = (WB ^ (p - 1) * (2 * M_h') ^ p * κB ^ (p - 1)) *
            ∑ j ∈ S, ∫ ω, (δ * (∫ y : ℝ, |D j y| *
              (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p))) ∂shigaCoinMeasure := by
          rw [integral_const_mul, integral_finsetSum S htermB_int]
      _ ≤ (WB ^ (p - 1) * (2 * M_h') ^ p * κB ^ (p - 1)) *
            ∑ j ∈ S, C_mom * (δ * ∫ y : ℝ, |D j y| * exp (a * |y|)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
          have hW_int := hD_abs_int j hj
          have hWe := hD_abs_exp_int j hj
          rw [integral_const_mul,
            integral_shigaDiscU_pow_swap hu₀_cont hu₀_nn b hh_meas hh_bdd n j (2 * p) hW_int]
          have hWE_int : Integrable (fun y : ℝ ↦ |D j y| *
              ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure) volume := by
            refine Integrable.mono' (hWe.const_mul C_mom)
              (hW_int.aestronglyMeasurable.mul
                (aestronglyMeasurable_integral_shigaDiscU_pow hu₀_cont hu₀_nn b hh_meas hh_bdd
                  n j (2 * p))) (Eventually.of_forall fun y ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_abs,
              abs_of_nonneg (integral_nonneg fun ω ↦
                pow_nonneg (shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω y) _)]
            have := mul_le_mul_of_nonneg_left (hmom j (hS hj) y) (abs_nonneg (D j y))
            linarith
          have hle : ∫ y : ℝ, |D j y| *
                ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure ≤
              C_mom * ∫ y : ℝ, |D j y| * exp (a * |y|) := by
            rw [← integral_const_mul]
            refine integral_mono hWE_int (hWe.const_mul C_mom) fun y ↦ ?_
            have := mul_le_mul_of_nonneg_left (hmom j (hS hj) y) (abs_nonneg (D j y))
            linarith
          calc δ * ∫ y : ℝ, |D j y| *
                ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * p) ∂shigaCoinMeasure
              ≤ δ * (C_mom * ∫ y : ℝ, |D j y| * exp (a * |y|)) :=
                mul_le_mul_of_nonneg_left hle hδpos.le
            _ = C_mom * (δ * ∫ y : ℝ, |D j y| * exp (a * |y|)) := by ring
      _ = (WB ^ (p - 1) * (2 * M_h') ^ p * κB ^ (p - 1) * C_mom) *
            ∑ j ∈ S, δ * ∫ y : ℝ, |D j y| * exp (a * |y|) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ WB ^ (p - 1) * (2 * M_h') ^ p * κB ^ (p - 1) * C_mom * EB :=
          mul_le_mul_of_nonneg_left hEB (by positivity)
  -- Assemble BDG + Channel A + Channel B
  have hsum_AB : ∫ ω, (∑ j ∈ range m, (∑ k ∈ range (n + 1), (A j k ω) ^ 2 +
        ∑ k ∈ range (n + 1), (B j k ω) ^ 2)) ^ p ∂shigaCoinMeasure ≤
      (2 : ℝ) ^ (p - 1) *
        ((∫ ω, (∑ j ∈ range m, I_A j ω) ^ p ∂shigaCoinMeasure) +
          ∫ ω, (∑ j ∈ range m, I_B j ω) ^ p ∂shigaCoinMeasure) := by
    calc _ ≤ ∫ ω, (2 : ℝ) ^ (p - 1) *
            ((∑ j ∈ range m, I_A j ω) ^ p + (∑ j ∈ range m, I_B j ω) ^ p) ∂shigaCoinMeasure := by
          refine integral_mono hsq_int ((hIA_int.add hIB_int).const_mul _) fun ω ↦ ?_
          have h1 : ∑ j ∈ range m, (∑ k ∈ range (n + 1), (A j k ω) ^ 2 +
                ∑ k ∈ range (n + 1), (B j k ω) ^ 2) ≤
              (∑ j ∈ range m, I_A j ω) + ∑ j ∈ range m, I_B j ω := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun j hj ↦ add_le_add (hchA j hj ω) (hchB j hj ω)
          have hIA_nn : 0 ≤ ∑ j ∈ range m, I_A j ω := Finset.sum_nonneg fun j hj ↦
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hchA j hj ω)
          have hIB_nn : 0 ≤ ∑ j ∈ range m, I_B j ω := Finset.sum_nonneg fun j hj ↦
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hchB j hj ω)
          exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ add_nonneg
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            h1 p).trans (add_pow_le_two_pow_mul hIA_nn hIB_nn hp)
      _ = (2 : ℝ) ^ (p - 1) * ((∫ ω, (∑ j ∈ range m, I_A j ω) ^ p ∂shigaCoinMeasure) +
            ∫ ω, (∑ j ∈ range m, I_B j ω) ^ p ∂shigaCoinMeasure) := by
          rw [integral_const_mul, integral_add hIA_int hIB_int]
  calc _ ≤ C_bdg * ∫ ω, (∑ j ∈ range m, (∑ k ∈ range (n + 1), (A j k ω) ^ 2 +
            ∑ k ∈ range (n + 1), (B j k ω) ^ 2)) ^ p ∂shigaCoinMeasure := hbdg
    _ ≤ C_bdg * ((2 : ℝ) ^ (p - 1) *
          ((∫ ω, (∑ j ∈ range m, I_A j ω) ^ p ∂shigaCoinMeasure) +
            ∫ ω, (∑ j ∈ range m, I_B j ω) ^ p ∂shigaCoinMeasure)) :=
        mul_le_mul_of_nonneg_left hsum_AB hCbdg0
    _ ≤ C_bdg * ((2 : ℝ) ^ (p - 1) *
          (WA ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1) * (1 + C_mom) * EA +
            WB ^ (p - 1) * (2 * M_h') ^ p * κB ^ (p - 1) * C_mom * EB)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hEA_int hEB_int) (by positivity)) hCbdg0
    _ = C_bdg * (2 : ℝ) ^ (p - 1) *
          (WA ^ (p - 1) * (6 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * κA ^ (p - 1) * (1 + C_mom) * EA +
            WB ^ (p - 1) * (2 * M_h') ^ p * κB ^ (p - 1) * C_mom * EB) := by ring

end KernelConvolutionBound

/-! ### Section 2: Spatial and Temporal `L^{26}` Grid Increment Bounds for `shigaDiscZ` -/

section GridIncrements

lemma integrable_heatKernel_mul_shigaSigma_clamp {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {τ : ℝ} (hτ : 0 < τ) (n j k : ℕ) (ω : ShigaCoin) (x : ℝ) :
    Integrable (fun y : ℝ ↦ heatKernel τ (x - y) *
      (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
        shigaBasisClamp b n k y)) volume := by
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  have hM₀' : ∀ y, shigaInitCutoff u₀ n y ≤ M₀ := fun y ↦ (le_abs_self _).trans (hM₀ y)
  have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
  have hUj_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω
  have hUj_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' j ω
  have hmeas : Measurable (fun y : ℝ ↦
      shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
        shigaBasisClamp b n k y) :=
    ((measurable_shigaSigma γ _).comp hUj_cont.measurable).mul (measurable_shigaBasisClamp b n k)
  refine integrable_heatKernel_mul_of_exp_bound hτ hmeas.aestronglyMeasurable
    (lam := 0) (C := ((n + 1 : ℝ) * ((3 / 2 : ℝ) ^ j * M₀)) * shigaBasisBound b n k)
    (fun y ↦ ?_) x
  simp only [zero_mul, exp_zero, mul_one]
  rw [abs_mul, abs_of_nonneg (shigaSigma_nonneg (by positivity))]
  exact mul_le_mul ((shigaSigma_le_mul (hUj_nn y)).trans
    (mul_le_mul_of_nonneg_left (hUj_le y) (by positivity)))
    (abs_shigaBasisClamp_le b n k y) (abs_nonneg _) (by positivity)

lemma integrable_heatKernel_mul_shigaDiscU_h {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {τ : ℝ} (hτ : 0 < τ) (n j k : ℕ) (ω : ShigaCoin) (x : ℝ) :
    Integrable (fun y : ℝ ↦ heatKernel τ (x - y) *
      (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) volume := by
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  have hM₀' : ∀ y, shigaInitCutoff u₀ n y ≤ M₀ := fun y ↦ (le_abs_self _).trans (hM₀ y)
  have hUj_cont := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
  have hUj_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω
  have hUj_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀' j ω
  have hmeas : Measurable (fun y : ℝ ↦ shigaDiscU γ u₀ b h M_h n j ω y * h k y) :=
    hUj_cont.measurable.mul (hh_meas k)
  refine integrable_heatKernel_mul_of_exp_bound hτ hmeas.aestronglyMeasurable
    (lam := 0) (C := ((3 / 2 : ℝ) ^ j * M₀) * √(max M_h 0)) (fun y ↦ ?_) x
  simp only [zero_mul, exp_zero, mul_one]
  rw [abs_mul, abs_of_nonneg (hUj_nn y)]
  exact mul_le_mul (hUj_le y) (hh_bdd k y) (abs_nonneg _) (by positivity)

lemma integrable_heatKernel_diff_sq_exp {τ₁ τ₂ a : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (x₁ x₂ : ℝ) :
    Integrable (fun y : ℝ ↦
      (heatKernel τ₁ (x₁ - y) - heatKernel τ₂ (x₂ - y)) ^ 2 * exp (a * |y|)) volume := by
  have hdom : Integrable (fun y : ℝ ↦
      2 * (heatKernel τ₁ (x₁ - y) ^ 2 * exp (a * |y|) +
        heatKernel τ₂ (x₂ - y) ^ 2 * exp (a * |y|))) volume :=
    ((integrable_heatKernel_sq_mul_exp_abs hτ₁ a x₁).add
      (integrable_heatKernel_sq_mul_exp_abs hτ₂ a x₂)).const_mul 2
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦
      (heatKernel τ₁ (x₁ - y) - heatKernel τ₂ (x₂ - y)) ^ 2 * exp (a * |y|)) volume :=
    (((((contDiff_heatKernel τ₁ (k := 0)).continuous.comp (continuous_const.sub continuous_id)).sub
      ((contDiff_heatKernel τ₂ (k := 0)).continuous.comp (continuous_const.sub continuous_id))).pow
      2).mul (continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
  refine Integrable.mono' hdom hmeas (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
  have hsq : (heatKernel τ₁ (x₁ - y) - heatKernel τ₂ (x₂ - y)) ^ 2 ≤
      2 * (heatKernel τ₁ (x₁ - y) ^ 2 + heatKernel τ₂ (x₂ - y) ^ 2) := by
    nlinarith [sq_nonneg (heatKernel τ₁ (x₁ - y) + heatKernel τ₂ (x₂ - y))]
  have := mul_le_mul_of_nonneg_right hsq (exp_pos (a * |y|)).le
  linarith

lemma integrable_heatKernel_diff_abs_exp {τ₁ τ₂ a : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (x₁ x₂ : ℝ) :
    Integrable (fun y : ℝ ↦
      |heatKernel τ₁ (x₁ - y) - heatKernel τ₂ (x₂ - y)| * exp (a * |y|)) volume := by
  have hdom : Integrable (fun y : ℝ ↦
      heatKernel τ₁ (x₁ - y) * exp (a * |y|) +
        heatKernel τ₂ (x₂ - y) * exp (a * |y|)) volume :=
    (integrable_heatKernel_mul_exp_abs hτ₁ a x₁).add (integrable_heatKernel_mul_exp_abs hτ₂ a x₂)
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦
      |heatKernel τ₁ (x₁ - y) - heatKernel τ₂ (x₂ - y)| * exp (a * |y|)) volume :=
    ((continuous_abs.comp (((contDiff_heatKernel τ₁ (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).sub
      ((contDiff_heatKernel τ₂ (k := 0)).continuous.comp (continuous_const.sub continuous_id)))).mul
      (continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
  refine Integrable.mono' hdom hmeas (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le)]
  have habs : |heatKernel τ₁ (x₁ - y) - heatKernel τ₂ (x₂ - y)| ≤
      heatKernel τ₁ (x₁ - y) + heatKernel τ₂ (x₂ - y) :=
    (abs_sub _ _).trans (by rw [abs_of_pos (heatKernel_pos hτ₁ _),
      abs_of_pos (heatKernel_pos hτ₂ _)])
  have := mul_le_mul_of_nonneg_right habs (exp_pos (a * |y|)).le
  linarith

/-- Any power of a discrete Rademacher double-sum stochastic convolution supported on `S ⊆ range m`
is integrable against `shigaCoinMeasure` since it factors through a finite coin prefix. -/
lemma integrable_conv_double_sum_pow (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n m q : ℕ)
    (S : Finset ℕ) (hS : S ⊆ range m) (D : ℕ → ℝ → ℝ) :
    Integrable (fun ω ↦
      (∑ j ∈ S,
        (∑ k ∈ range (n + 1),
            (√(shigaStepSize b M_h n) * ∫ y : ℝ, D j y *
              (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
                shigaBasisClamp b n k y)) * shigaXi j k ω +
          ∑ k ∈ range (n + 1),
            (√(shigaStepSize b M_h n) * ∫ y : ℝ, D j y *
              (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) *
              shigaEta j k ω)) ^ q) shigaCoinMeasure := by
  set δ : ℝ := shigaStepSize b M_h n
  have hfac : ∀ j ∈ S, ∃ Ψ : (Fin (m * (2 * (n + 1))) → Bool) → ℝ,
      ∀ ω, (∑ k ∈ range (n + 1),
          (√δ * ∫ y : ℝ, D j y *
            (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
              shigaBasisClamp b n k y)) * shigaXi j k ω +
        ∑ k ∈ range (n + 1),
          (√δ * ∫ y : ℝ, D j y * (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) *
            shigaEta j k ω) =
        Ψ (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω) := by
    intro j hj
    have hjlt : j < m := Finset.mem_range.1 (hS hj)
    obtain ⟨Φj, hΦj⟩ := shigaDiscU_factors_prefix_le γ u₀ b h M_h n hjlt.le
    refine ⟨fun v ↦ ∑ k ∈ (range (n + 1)).attach,
        (√δ * ∫ y : ℝ, D j y *
          (shigaSigma γ (n + 1 : ℝ) (Φj v y) * shigaBasisClamp b n k.1 y)) *
          rademacherVal (v ⟨j * (2 * (n + 1)) + 2 * k.1, by
            have hk := Finset.mem_range.1 k.2
            have h1 : j + 1 ≤ m := hjlt
            have h2 : (j + 1) * (2 * (n + 1)) ≤ m * (2 * (n + 1)) :=
              Nat.mul_le_mul_right _ h1
            have h3 : (j + 1) * (2 * (n + 1)) = j * (2 * (n + 1)) + 2 * (n + 1) := by ring
            omega⟩) +
      ∑ k ∈ (range (n + 1)).attach,
        (√δ * ∫ y : ℝ, D j y * (Φj v y * h k.1 y)) *
          rademacherVal (v ⟨j * (2 * (n + 1)) + (2 * k.1 + 1), by
            have hk := Finset.mem_range.1 k.2
            have h1 : j + 1 ≤ m := hjlt
            have h2 : (j + 1) * (2 * (n + 1)) ≤ m * (2 * (n + 1)) :=
              Nat.mul_le_mul_right _ h1
            have h3 : (j + 1) * (2 * (n + 1)) = j * (2 * (n + 1)) + 2 * (n + 1) := by ring
            omega⟩), fun ω ↦ ?_⟩
    dsimp only
    rw [← Finset.sum_attach (range (n + 1)), ← Finset.sum_attach (range (n + 1))]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
    · congr 1
      · congr 2; ext y; rw [hΦj ω y]
      · simp only [shigaXi_def, shigaCoinPrefix_apply,
          shigaCoinIdx_even j (Finset.mem_range.1 k.2)]
    · congr 1
      · congr 2; ext y; rw [hΦj ω y]
      · simp only [shigaEta_def, shigaCoinPrefix_apply,
          shigaCoinIdx_odd j (Finset.mem_range.1 k.2)]
  choose Ψ hΨ using hfac
  have heq : (fun ω ↦
      (∑ j ∈ S,
        (∑ k ∈ range (n + 1),
            (√δ * ∫ y : ℝ, D j y *
              (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
                shigaBasisClamp b n k y)) * shigaXi j k ω +
          ∑ k ∈ range (n + 1),
            (√δ * ∫ y : ℝ, D j y * (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) *
              shigaEta j k ω)) ^ q) =
      fun ω ↦ (∑ j ∈ S.attach, Ψ j.1 j.2 (shigaCoinPrefix (n + 1) (m * (2 * (n + 1))) ω)) ^ q := by
    ext ω; congr 1
    rw [← Finset.sum_attach S]
    exact Finset.sum_congr rfl fun j _ ↦ hΨ j.1 j.2 ω
  rw [heq]
  exact integrable_comp_shigaCoinPrefix (n + 1) (m * (2 * (n + 1)))
    (fun v ↦ (∑ j ∈ S.attach, Ψ j.1 j.2 v) ^ q)

/-- Uniform spatial `L^{26}` increment bound for `shigaDiscZ`:
`E[(Z^{(n)}_m(x) - Z^{(n)}_m(x'))^{26}] ≤ C * |x - x'|^6 * (e^{26 λ |x|} + e^{26 λ |x'|})`. -/
theorem shigaDiscZ_spatial_increment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {lam C₀ : ℝ} (hlam : 0 < lam) (hC₀0 : 0 ≤ C₀)
    (hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h) (T : ℕ) :
    ∃ C_sp : ℝ, 0 ≤ C_sp ∧
      ∀ n : ℕ, ∀ m ≤ T * shigaStepsPerUnit b M_h n, ∀ x x' : ℝ,
        ∫ ω, (shigaDiscZ γ u₀ b h M_h n m ω x - shigaDiscZ γ u₀ b h M_h n m ω x') ^ 26
            ∂shigaCoinMeasure ≤
          C_sp * |x - x'| ^ 6 * (exp (26 * lam * |x|) + exp (26 * lam * |x'|)) := by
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
  set cA : ℝ := WA ^ 12 * (6 : ℝ) ^ 13 * (2 : ℝ) ^ 12 * (1 / √(2 * π)) ^ 12 * (1 + C_mom) *
    (8 * √(T : ℝ) * exp (a ^ 2 * (T : ℝ) / 2))
  set cB : ℝ := WB ^ 12 * (2 * M_h') ^ 13 * (2 / π ^ ((1 : ℝ) / 4)) ^ 12 * C_mom *
    (2 * (T : ℝ) * exp (a ^ 2 * (T : ℝ)))
  refine ⟨C_bdg * (2 : ℝ) ^ 12 * (cA + cB), by positivity, fun n m hm x x' ↦ ?_⟩
  set N : ℕ := shigaStepsPerUnit b M_h n
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (shigaStepsPerUnit_pos b M_h n)
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hmδ : (m : ℝ) * δ ≤ (T : ℝ) := by
    change (m : ℝ) * (1 / (N : ℝ)) ≤ (T : ℝ)
    rw [mul_one_div, div_le_iff₀ hNposR]; exact_mod_cast hm
  let D : ℕ → ℝ → ℝ := fun j y ↦
    heatKernel (((m - j : ℕ) : ℝ) * δ) (x - y) - heatKernel (((m - j : ℕ) : ℝ) * δ) (x' - y)
  have hdiff_eq : ∀ ω, shigaDiscZ γ u₀ b h M_h n m ω x - shigaDiscZ γ u₀ b h M_h n m ω x' =
      ∑ j ∈ range m,
        (∑ k ∈ range (n + 1),
            (√δ * ∫ y : ℝ, D j y * (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
              shigaBasisClamp b n k y)) * shigaXi j k ω +
          ∑ k ∈ range (n + 1),
            (√δ * ∫ y : ℝ, D j y * (shigaDiscU γ u₀ b h M_h n j ω y * h k y)) *
              shigaEta j k ω) := by
    intro ω
    rw [shigaDiscZ_eq_double_sum hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω x,
      shigaDiscZ_eq_double_sum hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω x', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hτpos : 0 < ((m - j : ℕ) : ℝ) * δ :=
      mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
    have h1 : ∀ a₁ b₁ a₂ b₂ : ℝ, (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) := by
      intros; ring
    rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sub_mul, ← mul_sub, ← integral_sub
        (integrable_heatKernel_mul_shigaSigma_clamp hu₀_cont hu₀_nn b hh_meas hh_bdd
          hτpos n j k ω x)
        (integrable_heatKernel_mul_shigaSigma_clamp hu₀_cont hu₀_nn b hh_meas hh_bdd
          hτpos n j k ω x')]
      congr 3; ext y; simp only [D]; ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sub_mul, ← mul_sub, ← integral_sub
        (integrable_heatKernel_mul_shigaDiscU_h hu₀_cont hu₀_nn b hh_meas hh_bdd hτpos n j k ω x)
        (integrable_heatKernel_mul_shigaDiscU_h hu₀_cont hu₀_nn b hh_meas hh_bdd hτpos n j k ω x')]
      congr 3; ext y; simp only [D]; ring
  simp_rw [hdiff_eq]
  have hhmom : ∀ j ∈ range m, ∀ y : ℝ,
      ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * 13) ∂shigaCoinMeasure ≤
        C_mom * exp (a * |y|) := fun j hj y ↦ by
    have h := hCmom n j ((Finset.mem_range.1 hj).le.trans hm) y
    simpa only [show 2 * ((13 : ℕ) : ℝ) * lam = a by push_cast; ring] using h
  let wA : ℕ → ℝ := fun j ↦ δ * (((m - j : ℕ) : ℝ) * δ) ^ (-(3 : ℝ) / 4)
  let wB : ℕ → ℝ := fun j ↦ δ * (((m - j : ℕ) : ℝ) * δ) ^ (-(1 : ℝ) / 4)
  have hmain := shiga_conv_kernel_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn b hh_meas hh_summ hh_sum
    n m (p := 13) (by norm_num) ha0 hCmom0 hhmom (range m) Finset.Subset.rfl D
    (fun j _ ↦ (((contDiff_heatKernel _ (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).sub
      ((contDiff_heatKernel _ (k := 0)).continuous.comp
        (continuous_const.sub continuous_id))).measurable)
    (fun j hj ↦ by
      have hτpos : 0 < ((m - j : ℕ) : ℝ) * δ :=
        mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
      simpa using integrable_heatKernel_diff_sq_exp (a := 0) hτpos hτpos x x')
    (fun j hj ↦ by
      have hτpos : 0 < ((m - j : ℕ) : ℝ) * δ :=
        mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
      simpa using integrable_heatKernel_diff_abs_exp (a := 0) hτpos hτpos x x')
    (fun j hj ↦ by
      have hτpos : 0 < ((m - j : ℕ) : ℝ) * δ :=
        mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
      exact integrable_heatKernel_diff_sq_exp hτpos hτpos x x')
    (fun j hj ↦ by
      have hτpos : 0 < ((m - j : ℕ) : ℝ) * δ :=
        mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
      exact integrable_heatKernel_diff_abs_exp hτpos hτpos x x')
    wA wB
    (fun j hj ↦ mul_pos hδpos (rpow_pos_of_pos
      (mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos) _))
    (fun j hj ↦ mul_pos hδpos (rpow_pos_of_pos
      (mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos) _))
    (WA := WA) (WB := WB)
    (κA := (1 / √(2 * π)) * |x - x'| ^ ((1 : ℝ) / 2))
    (κB := (2 / π ^ ((1 : ℝ) / 4)) * |x - x'| ^ ((1 : ℝ) / 2))
    (EA := 8 * √(T : ℝ) * exp (a ^ 2 * (T : ℝ) / 2) * (exp (a * |x|) + exp (a * |x'|)))
    (EB := 2 * (T : ℝ) * exp (a ^ 2 * (T : ℝ)) * (exp (a * |x|) + exp (a * |x'|)))
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by
      have h1 := sum_range_step_rpow_neg_le (α := (3 : ℝ) / 4) (by norm_num) (by norm_num) hδpos m
      have hneg : -(3 / 4 : ℝ) = -(3 : ℝ) / 4 := by ring
      rw [hneg] at h1
      have h1' : ∑ j ∈ range m, wA j ≤ 4 * ((m : ℝ) * δ) ^ ((1 : ℝ) / 4) := by
        refine h1.trans_eq ?_
        rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]; ring
      exact h1'.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (mul_nonneg (Nat.cast_nonneg m) hδpos.le) hmδ (by norm_num)) (by norm_num)))
    (by
      have h1 := sum_range_step_rpow_neg_le (α := (1 : ℝ) / 4) (by norm_num) (by norm_num) hδpos m
      have hneg : -(1 / 4 : ℝ) = -(1 : ℝ) / 4 := by ring
      rw [hneg] at h1
      have h1' : ∑ j ∈ range m, wB j ≤ (4 / 3 : ℝ) * ((m : ℝ) * δ) ^ ((3 : ℝ) / 4) := by
        refine h1.trans_eq ?_
        rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]; ring
      exact h1'.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (mul_nonneg (Nat.cast_nonneg m) hδpos.le) hmδ (by norm_num)) (by norm_num)))
    (by
      intro j hj
      set τ : ℝ := ((m - j : ℕ) : ℝ) * δ
      have hτpos : 0 < τ :=
        mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
      have hdiv : δ / wA j = τ ^ ((3 : ℝ) / 4) := by
        simp only [wA, τ]
        rw [div_mul_eq_div_div, div_self hδpos.ne', one_div, ← rpow_neg hτpos.le]
        congr 1; ring
      rw [hdiv]
      calc τ ^ ((3 : ℝ) / 4) * ∫ y, (D j y) ^ 2
          ≤ τ ^ ((3 : ℝ) / 4) * ((1 / √(2 * π)) * |x - x'| ^ ((1 : ℝ) / 2) *
              τ ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (integral_sq_heatKernel_sub_spatial_le hτpos x x')
              (rpow_nonneg hτpos.le _)
        _ = (1 / √(2 * π)) * |x - x'| ^ ((1 : ℝ) / 2) *
              (τ ^ ((3 : ℝ) / 4) * τ ^ (-(3 : ℝ) / 4)) := by ring
        _ = (1 / √(2 * π)) * |x - x'| ^ ((1 : ℝ) / 2) := by
            rw [← rpow_add hτpos, show (3 : ℝ) / 4 + -(3 : ℝ) / 4 = 0 by ring, rpow_zero, mul_one])
    (by
      intro j hj
      have hτpos : 0 < ((m - j : ℕ) : ℝ) * δ :=
        mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
      exact (integral_abs_heatKernel_sub_spatial_le hτpos x x').trans (min_le_left _ _))
    (by
      intro j hj
      set τ : ℝ := ((m - j : ℕ) : ℝ) * δ
      have hτpos : 0 < τ :=
        mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
      have hdiv : δ / wB j = τ ^ ((1 : ℝ) / 4) := by
        simp only [wB, τ]
        rw [div_mul_eq_div_div, div_self hδpos.ne', one_div, ← rpow_neg hτpos.le]
        congr 1; ring
      rw [hdiv]
      have hL1 : ∫ y, |D j y| ≤ (2 / π ^ ((1 : ℝ) / 4)) * |x - x'| ^ ((1 : ℝ) / 2) *
          τ ^ (-(1 : ℝ) / 4) := by
        calc ∫ y, |D j y| ≤ min 2 (|x - x'| / √(π * τ)) :=
              integral_abs_heatKernel_sub_spatial_le hτpos x x'
          _ ≤ 2 * (|x - x'| / √(π * τ)) ^ ((1 : ℝ) / 2) :=
              min_two_le_two_mul_rpow (by positivity) (by norm_num) (by norm_num)
          _ = 2 * (|x - x'| ^ ((1 : ℝ) / 2) / (π * τ) ^ ((1 : ℝ) / 4)) := by
              rw [div_rpow (abs_nonneg _) (sqrt_nonneg _), sqrt_eq_rpow,
                ← rpow_mul (by positivity : 0 ≤ π * τ)]
              norm_num
          _ = (2 / π ^ ((1 : ℝ) / 4)) * |x - x'| ^ ((1 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 4) := by
              rw [mul_rpow pi_pos.le hτpos.le,
                show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, rpow_neg hτpos.le]
              ring
      calc τ ^ ((1 : ℝ) / 4) * ∫ y, |D j y|
          ≤ τ ^ ((1 : ℝ) / 4) * ((2 / π ^ ((1 : ℝ) / 4)) * |x - x'| ^ ((1 : ℝ) / 2) *
              τ ^ (-(1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hL1 (rpow_nonneg hτpos.le _)
        _ = (2 / π ^ ((1 : ℝ) / 4)) * |x - x'| ^ ((1 : ℝ) / 2) *
              (τ ^ ((1 : ℝ) / 4) * τ ^ (-(1 : ℝ) / 4)) := by ring
        _ = (2 / π ^ ((1 : ℝ) / 4)) * |x - x'| ^ ((1 : ℝ) / 2) := by
            rw [← rpow_add hτpos, show (1 : ℝ) / 4 + -(1 : ℝ) / 4 = 0 by ring, rpow_zero, mul_one])
    (by
      have hterm : ∀ j ∈ range m, δ * ∫ y, (D j y) ^ 2 * exp (a * |y|) ≤
          (4 * exp (a ^ 2 * (T : ℝ) / 2) * (exp (a * |x|) + exp (a * |x'|))) *
            (δ / √(((m - j : ℕ) : ℝ) * δ)) := by
        intro j hj
        set τ : ℝ := ((m - j : ℕ) : ℝ) * δ
        have hτpos : 0 < τ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
        have hτT : τ ≤ (T : ℝ) :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le m j)) hδpos.le).trans hmδ
        have hint_le : ∫ y, (D j y) ^ 2 * exp (a * |y|) ≤
            2 * ((∫ y, heatKernel τ (x - y) ^ 2 * exp (a * |y|)) +
              ∫ y, heatKernel τ (x' - y) ^ 2 * exp (a * |y|)) := by
          rw [← integral_add (integrable_heatKernel_sq_mul_exp_abs hτpos a x)
            (integrable_heatKernel_sq_mul_exp_abs hτpos a x'), ← integral_const_mul]
          refine integral_mono (integrable_heatKernel_diff_sq_exp hτpos hτpos x x')
            (((integrable_heatKernel_sq_mul_exp_abs hτpos a x).add
              (integrable_heatKernel_sq_mul_exp_abs hτpos a x')).const_mul 2) fun y ↦ ?_
          have hsq : (D j y) ^ 2 ≤ 2 * (heatKernel τ (x - y) ^ 2 + heatKernel τ (x' - y) ^ 2) := by
            simp only [D, τ]
            nlinarith [sq_nonneg (heatKernel τ (x - y) + heatKernel τ (x' - y))]
          have := mul_le_mul_of_nonneg_right hsq (exp_pos (a * |y|)).le
          linarith
        have h8pi : 2 / √(8 * π * τ) ≤ 2 / √τ := by
          have : 1 ≤ 8 * π := by linarith [Real.two_le_pi]
          exact div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.2 hτpos)
            (sqrt_le_sqrt (by nlinarith))
        have hx1 : ∫ y, heatKernel τ (x - y) ^ 2 * exp (a * |y|) ≤
            (2 / √τ) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|) :=
          (integral_heatKernel_sq_mul_exp_abs_le hτpos ha0 x).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul h8pi
              (exp_le_exp.2 (by gcongr)) (exp_pos _).le (by positivity)) (exp_pos _).le)
        have hx2 : ∫ y, heatKernel τ (x' - y) ^ 2 * exp (a * |y|) ≤
            (2 / √τ) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x'|) :=
          (integral_heatKernel_sq_mul_exp_abs_le hτpos ha0 x').trans
            (mul_le_mul_of_nonneg_right (mul_le_mul h8pi
              (exp_le_exp.2 (by gcongr)) (exp_pos _).le (by positivity)) (exp_pos _).le)
        have hcomb : ∫ y, (D j y) ^ 2 * exp (a * |y|) ≤
            (4 * exp (a ^ 2 * (T : ℝ) / 2) * (exp (a * |x|) + exp (a * |x'|))) / √τ := by
          have hadd := add_le_add hx1 hx2
          calc ∫ y, (D j y) ^ 2 * exp (a * |y|)
              ≤ 2 * ((2 / √τ) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x|) +
                  (2 / √τ) * exp (a ^ 2 * (T : ℝ) / 2) * exp (a * |x'|)) :=
                hint_le.trans (mul_le_mul_of_nonneg_left hadd (by norm_num))
            _ = (4 * exp (a ^ 2 * (T : ℝ) / 2) * (exp (a * |x|) + exp (a * |x'|))) / √τ := by ring
        calc δ * ∫ y, (D j y) ^ 2 * exp (a * |y|)
            ≤ δ * ((4 * exp (a ^ 2 * (T : ℝ) / 2) * (exp (a * |x|) + exp (a * |x'|))) / √τ) :=
              mul_le_mul_of_nonneg_left hcomb hδpos.le
          _ = (4 * exp (a ^ 2 * (T : ℝ) / 2) * (exp (a * |x|) + exp (a * |x'|))) * (δ / √τ) := by
              ring
      calc ∑ j ∈ range m, δ * ∫ y, (D j y) ^ 2 * exp (a * |y|)
          ≤ ∑ j ∈ range m, (4 * exp (a ^ 2 * (T : ℝ) / 2) * (exp (a * |x|) + exp (a * |x'|))) *
              (δ / √(((m - j : ℕ) : ℝ) * δ)) := Finset.sum_le_sum hterm
        _ = (4 * exp (a ^ 2 * (T : ℝ) / 2) * (exp (a * |x|) + exp (a * |x'|))) *
              ∑ j ∈ range m, δ / √(((m - j : ℕ) : ℝ) * δ) := (Finset.mul_sum ..).symm
        _ ≤ (4 * exp (a ^ 2 * (T : ℝ) / 2) * (exp (a * |x|) + exp (a * |x'|))) *
              (2 * √(T : ℝ)) :=
            mul_le_mul_of_nonneg_left ((sum_range_step_div_sqrt_le hδpos m).trans
              (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hmδ) (by norm_num))) (by positivity)
        _ = 8 * √(T : ℝ) * exp (a ^ 2 * (T : ℝ) / 2) * (exp (a * |x|) + exp (a * |x'|)) := by
            ring)
    (by
      have hterm : ∀ j ∈ range m, δ * ∫ y, |D j y| * exp (a * |y|) ≤
          δ * (2 * exp (a ^ 2 * (T : ℝ)) * (exp (a * |x|) + exp (a * |x'|))) := by
        intro j hj
        set τ : ℝ := ((m - j : ℕ) : ℝ) * δ
        have hτpos : 0 < τ :=
          mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))) hδpos
        have hτT : τ ≤ (T : ℝ) :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le m j)) hδpos.le).trans hmδ
        refine mul_le_mul_of_nonneg_left ?_ hδpos.le
        have hint_le : ∫ y, |D j y| * exp (a * |y|) ≤
            (∫ y, heatKernel τ (x - y) * exp (a * |y|)) +
              ∫ y, heatKernel τ (x' - y) * exp (a * |y|) := by
          rw [← integral_add (integrable_heatKernel_mul_exp_abs hτpos a x)
            (integrable_heatKernel_mul_exp_abs hτpos a x')]
          refine integral_mono (integrable_heatKernel_diff_abs_exp hτpos hτpos x x')
            ((integrable_heatKernel_mul_exp_abs hτpos a x).add
              (integrable_heatKernel_mul_exp_abs hτpos a x')) fun y ↦ ?_
          have habs : |D j y| ≤ heatKernel τ (x - y) + heatKernel τ (x' - y) :=
            (abs_sub _ _).trans (by rw [abs_of_pos (heatKernel_pos hτpos _),
              abs_of_pos (heatKernel_pos hτpos _)])
          have := mul_le_mul_of_nonneg_right habs (exp_pos (a * |y|)).le
          linarith
        have hx1 : ∫ y, heatKernel τ (x - y) * exp (a * |y|) ≤
            2 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x|) :=
          (integral_heatKernel_mul_exp_abs_le hτpos ha0 x).trans (by gcongr)
        have hx2 : ∫ y, heatKernel τ (x' - y) * exp (a * |y|) ≤
            2 * exp (a ^ 2 * (T : ℝ)) * exp (a * |x'|) :=
          (integral_heatKernel_mul_exp_abs_le hτpos ha0 x').trans (by gcongr)
        linarith
      calc ∑ j ∈ range m, δ * ∫ y, |D j y| * exp (a * |y|)
          ≤ ∑ _j ∈ range m, δ * (2 * exp (a ^ 2 * (T : ℝ)) * (exp (a * |x|) + exp (a * |x'|))) :=
            Finset.sum_le_sum hterm
        _ = ((m : ℝ) * δ) * (2 * exp (a ^ 2 * (T : ℝ)) * (exp (a * |x|) + exp (a * |x'|))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (T : ℝ) * (2 * exp (a ^ 2 * (T : ℝ)) * (exp (a * |x|) + exp (a * |x'|))) :=
            mul_le_mul_of_nonneg_right hmδ (by positivity)
        _ = 2 * (T : ℝ) * exp (a ^ 2 * (T : ℝ)) * (exp (a * |x|) + exp (a * |x'|)) := by ring)
  have hpow6 : (|x - x'| ^ ((1 : ℝ) / 2)) ^ 12 = |x - x'| ^ 6 := by
    rw [← rpow_natCast, ← rpow_mul (abs_nonneg _)]
    norm_num
  refine hmain.trans_eq ?_
  simp only [Nat.reduceSub, mul_pow, hpow6]
  ring


end GridIncrements

end ProbabilityTheory.Shiga
