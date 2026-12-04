module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.DuhamelIncrements

/-!
# Spatial and Temporal $L^{32}$ Increment Bounds for Duhamel Noise Term

Establishes uniform $L^{32}$ spatial and temporal increment estimates for `duhamelNoiseTerm`
on rescaled intervals `[N² a₀, N² s]` using `DuhamelIncrements` and `DuhamelBounds`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section DuhamelNoiseIncrements

private lemma isCadlag_restrict_Icc {c d a b : ℝ} (hsub : Icc a b ⊆ Icc c d) (f : ℝ → ℝ)
    (hf : IsCadlag (fun t : Icc c d ↦ f t.1)) :
    IsCadlag (fun t : Icc a b ↦ f t.1) := by
  let incl : Icc a b → Icc c d := fun t ↦ ⟨t.1, hsub t.2⟩
  have h_incl : Continuous incl := continuous_subtype_val.subtype_mk _
  exact
    { isRightContinuous := fun u ↦
        (hf.isRightContinuous (incl u)).comp h_incl.continuousWithinAt fun _ hv ↦ hv
      tendsto_nhdsLT := fun u ↦ by
        obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (incl u)
        exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
          ⟨h_incl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hv ↦ hv⟩)⟩ }

private lemma add_pow_sixteen_le {u₁ u₂ : ℝ} (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) :
    (u₁ + u₂) ^ 16 ≤ 2 ^ 16 * (u₁ ^ 16 + u₂ ^ 16) := by
  have hmax : u₁ + u₂ ≤ 2 * max u₁ u₂ := by
    linarith [le_max_left u₁ u₂, le_max_right u₁ u₂]
  have h1 : (u₁ + u₂) ^ 16 ≤ (2 * max u₁ u₂) ^ 16 :=
    pow_le_pow_left₀ (add_nonneg h₁ h₂) hmax 16
  have h2 : (max u₁ u₂) ^ 16 ≤ u₁ ^ 16 + u₂ ^ 16 := by
    rcases max_cases u₁ u₂ with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; linarith [pow_nonneg h₂ 16]
    · rw [hm]; linarith [pow_nonneg h₁ 16]
  calc (u₁ + u₂) ^ 16 ≤ (2 * max u₁ u₂) ^ 16 := h1
    _ = 2 ^ 16 * (max u₁ u₂) ^ 16 := mul_pow 2 (max u₁ u₂) 16
    _ ≤ 2 ^ 16 * (u₁ ^ 16 + u₂ ^ 16) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma exp_subexp_add_pow16_le (κ : ℝ) (N : ℕ) (x₁ x₂ : ℤ) :
    (Real.exp ((2 * κ + 1) * |(x₁ : ℝ)| / (N : ℝ)) +
        Real.exp ((2 * κ + 1) * |(x₂ : ℝ)| / (N : ℝ))) ^ 16 ≤
      2 ^ 16 * (Real.exp ((32 * κ + 16) * |(x₁ : ℝ)| / (N : ℝ)) +
        Real.exp ((32 * κ + 16) * |(x₂ : ℝ)| / (N : ℝ))) := by
  have hp := add_pow_sixteen_le
    (Real.exp_pos ((2 * κ + 1) * |(x₁ : ℝ)| / (N : ℝ))).le
    (Real.exp_pos ((2 * κ + 1) * |(x₂ : ℝ)| / (N : ℝ))).le
  have hu1 : (Real.exp ((2 * κ + 1) * |(x₁ : ℝ)| / (N : ℝ))) ^ 16 =
      Real.exp ((32 * κ + 16) * |(x₁ : ℝ)| / (N : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hu2 : (Real.exp ((2 * κ + 1) * |(x₂ : ℝ)| / (N : ℝ))) ^ 16 =
      Real.exp ((32 * κ + 16) * |(x₂ : ℝ)| / (N : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rwa [hu1, hu2] at hp

private lemma exp_32_le_exp_32_16 (κ : ℝ) (N : ℕ) (x₁ x₂ : ℤ) :
    Real.exp (32 * κ * |(x₁ : ℝ)| / (N : ℝ)) +
        Real.exp (32 * κ * |(x₂ : ℝ)| / (N : ℝ)) ≤
      Real.exp ((32 * κ + 16) * |(x₁ : ℝ)| / (N : ℝ)) +
        Real.exp ((32 * κ + 16) * |(x₂ : ℝ)| / (N : ℝ)) := by
  refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
  · have hnn : 0 ≤ 16 * |(x₁ : ℝ)| / (N : ℝ) := by positivity
    linarith [show (32 * κ + 16) * |(x₁ : ℝ)| / (N : ℝ) =
      32 * κ * |(x₁ : ℝ)| / (N : ℝ) + 16 * |(x₁ : ℝ)| / (N : ℝ) by ring]
  · have hnn : 0 ≤ 16 * |(x₂ : ℝ)| / (N : ℝ) := by positivity
    linarith [show (32 * κ + 16) * |(x₂ : ℝ)| / (N : ℝ) =
      32 * κ * |(x₂ : ℝ)| / (N : ℝ) + 16 * |(x₂ : ℝ)| / (N : ℝ) by ring]

private lemma noise_jump_final_alg
    {C_ros C_xi C_sup Cexp2 C_32 exp32k T N13inv e32_sum target Jint : ℝ}
    (hros : 0 ≤ C_ros) (hexp2 : 0 ≤ Cexp2) (hC32 : 0 ≤ C_32) (_hCxi : 0 ≤ C_xi)
    (hCsup : 0 ≤ C_sup) (hexp32k : 0 ≤ exp32k) (hT : 0 ≤ T) (hN13 : 0 ≤ N13inv)
    (hJ : Jint ≤ C_xi ^ 32 * (2 : ℝ) ^ 31 * C_sup * (4 * (T + 1) * Cexp2 * C_32 * exp32k) *
      N13inv * e32_sum)
    (he32_le : e32_sum ≤ target) :
    C_ros * Jint ≤
      (C_ros * C_xi ^ 32 * 2 ^ 31 * C_sup * (4 * (T + 1) * Cexp2 * C_32 * exp32k)) *
        N13inv * target := by
  have hc_nn : 0 ≤ C_xi ^ 32 * (2 : ℝ) ^ 31 * C_sup *
      (4 * (T + 1) * Cexp2 * C_32 * exp32k) * N13inv := by positivity
  calc C_ros * Jint
      ≤ C_ros * (C_xi ^ 32 * (2 : ℝ) ^ 31 * C_sup *
          (4 * (T + 1) * Cexp2 * C_32 * exp32k) * N13inv * e32_sum) :=
        mul_le_mul_of_nonneg_left hJ hros
    _ ≤ C_ros * (C_xi ^ 32 * (2 : ℝ) ^ 31 * C_sup *
          (4 * (T + 1) * Cexp2 * C_32 * exp32k) * N13inv * target) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he32_le hc_nn) hros
    _ = _ := by ring

private lemma space_noise_final_alg
    {C_ros C_cov Csp Cexp1 Cexp2 C_32 C_xi C_sup exp32k T N13inv dX E1 E32 e32_sum
      Vint Jint : ℝ}
    (hros : 0 ≤ C_ros) (hcov : 0 ≤ C_cov) (hsp : 0 ≤ Csp) (hexp1 : 0 ≤ Cexp1)
    (hexp2 : 0 ≤ Cexp2) (hC32 : 0 ≤ C_32) (hCxi : 0 ≤ C_xi) (hCsup : 0 ≤ C_sup)
    (hexp32k : 0 ≤ exp32k) (hT : 0 ≤ T) (hN13 : 0 ≤ N13inv) (hdX : 0 ≤ dX)
    (_hE1 : 0 ≤ E1) (_he32s : 0 ≤ e32_sum)
    (hV : Vint ≤ (C_cov * (Csp * Cexp1 * dX ^ (1 / 2 : ℝ) * E1) *
        (4 * T ^ (1 / 4 : ℝ))) ^ 16 * C_32)
    (hJ : Jint ≤ C_xi ^ 32 * (2 : ℝ) ^ 31 * C_sup * (4 * (T + 1) * Cexp2 * C_32 * exp32k) *
      N13inv * e32_sum)
    (hE1_pow : E1 ^ 16 ≤ 2 ^ 16 * E32) (he32_le : e32_sum ≤ E32) :
    C_ros * (2 ^ 4 : ℝ) ^ (2 ^ 4) * Vint + C_ros * Jint ≤
      ((C_ros * (16 : ℝ) ^ 16 * (C_cov * Csp * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 *
          C_32 * 2 ^ 16) * dX ^ 8 +
        (C_ros * C_xi ^ 32 * 2 ^ 31 * C_sup * (4 * (T + 1) * Cexp2 * C_32 * exp32k)) *
          N13inv) * E32 := by
  have hdX_pow : (dX ^ (1 / 2 : ℝ)) ^ 16 = dX ^ 8 := by
    rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul hdX]; norm_num
  have hbase_nn : 0 ≤ C_cov * Csp * Cexp1 * (4 * T ^ (1 / 4 : ℝ)) := by positivity
  have hV1 : Vint ≤ (C_cov * Csp * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 * C_32 * 2 ^ 16 *
      dX ^ 8 * E32 := by
    refine hV.trans ?_
    have heq1 : (C_cov * (Csp * Cexp1 * dX ^ (1 / 2 : ℝ) * E1) * (4 * T ^ (1 / 4 : ℝ))) ^ 16 =
        (C_cov * Csp * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 * (dX ^ (1 / 2 : ℝ)) ^ 16 *
          E1 ^ 16 := by
      have hlin : C_cov * (Csp * Cexp1 * dX ^ (1 / 2 : ℝ) * E1) * (4 * T ^ (1 / 4 : ℝ)) =
          (C_cov * Csp * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) * dX ^ (1 / 2 : ℝ) * E1 := by ring
      rw [hlin, mul_pow, mul_pow]
    rw [heq1, hdX_pow]
    have hmul := mul_le_mul_of_nonneg_left hE1_pow
      (mul_nonneg (mul_nonneg (pow_nonneg hbase_nn 16) hC32) (pow_nonneg hdX 8))
    calc (C_cov * Csp * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 * dX ^ 8 * E1 ^ 16 * C_32
        = (C_cov * Csp * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 * C_32 * dX ^ 8 * E1 ^ 16 :=
          by ring
      _ ≤ (C_cov * Csp * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 * C_32 * dX ^ 8 *
            (2 ^ 16 * E32) := hmul
      _ = _ := by ring
  have h24 : ((2 ^ 4 : ℝ) ^ (2 ^ 4)) = (16 : ℝ) ^ 16 := by norm_num
  have hV2 : C_ros * (2 ^ 4 : ℝ) ^ (2 ^ 4) * Vint ≤
      (C_ros * (16 : ℝ) ^ 16 * (C_cov * Csp * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 *
        C_32 * 2 ^ 16) * dX ^ 8 * E32 := by
    rw [h24]
    calc C_ros * (16 : ℝ) ^ 16 * Vint
        ≤ C_ros * (16 : ℝ) ^ 16 * ((C_cov * Csp * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 *
            C_32 * 2 ^ 16 * dX ^ 8 * E32) :=
          mul_le_mul_of_nonneg_left hV1 (by positivity)
      _ = _ := by ring
  have hJ2 := noise_jump_final_alg hros hexp2 hC32 hCxi hCsup hexp32k hT hN13 hJ he32_le
  linarith [add_le_add hV2 hJ2]

/-- Covariation prefactor `lam ^ 2 + C_E * (2 * R + 1)` in Duhamel noise bounds. -/
noncomputable def noiseCovConst (lam C_E : ℝ) (R : ℕ) : ℝ :=
  lam ^ 2 + C_E * (2 * (R : ℝ) + 1)

@[simp] lemma noiseCovConst_def (lam C_E : ℝ) (R : ℕ) :
    noiseCovConst lam C_E R = lam ^ 2 + C_E * (2 * (R : ℝ) + 1) := rfl

lemma noiseCovConst_nonneg (lam : ℝ) {C_E : ℝ} (hCE : 0 ≤ C_E) (R : ℕ) :
    0 ≤ noiseCovConst lam C_E R := by
  dsimp only [noiseCovConst]; positivity

/-- First-order exponential heat-kernel growth constant for weighted $\ell^2$ noise bounds. -/
noncomputable def noiseCexp1 (α T κ : ℝ) : ℝ :=
  2 * Real.exp (α * (2 * κ + 1) ^ 2 * Real.cosh (2 * κ + 1) * T / 2)

@[simp] lemma noiseCexp1_def (α T κ : ℝ) :
    noiseCexp1 α T κ =
      2 * Real.exp (α * (2 * κ + 1) ^ 2 * Real.cosh (2 * κ + 1) * T / 2) := rfl

lemma noiseCexp1_nonneg (α T κ : ℝ) : 0 ≤ noiseCexp1 α T κ := by
  dsimp only [noiseCexp1]; positivity

/-- Higher-order exponential heat-kernel growth constant for jump envelope bounds. -/
noncomputable def noiseCexp2 (α T κ : ℝ) : ℝ :=
  2 * Real.exp (α * (32 * κ + 1) ^ 2 * Real.cosh (32 * κ + 1) * T / 2)

@[simp] lemma noiseCexp2_def (α T κ : ℝ) :
    noiseCexp2 α T κ =
      2 * Real.exp (α * (32 * κ + 1) ^ 2 * Real.cosh (32 * κ + 1) * T / 2) := rfl

lemma noiseCexp2_nonneg (α T κ : ℝ) : 0 ≤ noiseCexp2 α T κ := by
  dsimp only [noiseCexp2]; positivity

/-- Uniform $L^{32}$ supremum constant for martingale jump bounds in `NoiseIncrements`. -/
noncomputable def noiseCSup (α C_D : ℝ) : ℝ :=
  let C_d : ℝ := (3 : ℝ) ^ 32 * ((|α| / 2) ^ 32 + (|α| / 2) ^ 32 + (|α| + C_D) ^ 32)
  let C_M : ℝ := (3 : ℝ) ^ 32 * (2 + C_d)
  (3 : ℝ) ^ 32 * (1 + C_d + ((32 : ℝ) / 31) ^ 32 * C_M)

@[simp] lemma noiseCSup_def (α C_D : ℝ) :
    noiseCSup α C_D =
      let C_d : ℝ := (3 : ℝ) ^ 32 * ((|α| / 2) ^ 32 + (|α| / 2) ^ 32 + (|α| + C_D) ^ 32)
      let C_M : ℝ := (3 : ℝ) ^ 32 * (2 + C_d)
      (3 : ℝ) ^ 32 * (1 + C_d + ((32 : ℝ) / 31) ^ 32 * C_M) := rfl

lemma noiseCSup_nonneg (α : ℝ) {C_D : ℝ} (_hCD : 0 ≤ C_D) : 0 ≤ noiseCSup α C_D := by
  dsimp only [noiseCSup]; positivity

private lemma latticeBox_rpow16_bd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N L : ℕ} {a b κ C_32 : ℝ} (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    {Z' : ℝ → ℤ → Ω → ℝ}
    (hZ_32 : ∀ u ∈ Icc a b, ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ))) :
    (∀ u ∈ Icc a b, ∀ y ∈ DiscreteHeat.latticeBox L,
      Integrable (fun om ↦ |Z' u y om| ^ (2 * 2 ^ 4)) μ) ∧
    ∃ B ≥ (0 : ℝ), ∀ u ∈ Icc a b, ∀ y ∈ DiscreteHeat.latticeBox L,
      ∫ om, |Z' u y om| ^ (2 * 2 ^ 4) ∂μ ≤ B := by
  have h32_eq : 2 * 2 ^ 4 = 32 := by norm_num
  refine ⟨fun u hu y _ ↦ ?_, C_32 * Real.exp (32 * κ * (L : ℝ) / (N : ℝ)),
    by positivity, fun u hu y hy ↦ ?_⟩
  · simpa only [h32_eq] using (hZ_32 u hu y).1
  · rw [h32_eq]
    refine (hZ_32 u hu y).2.trans ?_
    have hy_le : |(y : ℝ)| ≤ (L : ℝ) := by
      rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hy
      exact_mod_cast (abs_le.mpr hy)
    gcongr

private lemma rosenthal32_of_jump {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) ^ 2 * T)
    (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ) (J : Ω → ℝ)
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b))
    (hZ_bd : (∀ u ∈ Icc a b, ∀ x ∈ S,
        Integrable (fun om ↦ |Z' u x om| ^ (2 * 2 ^ 4)) μ) ∧
      ∃ B ≥ (0 : ℝ), ∀ u ∈ Icc a b, ∀ x ∈ S,
        ∫ om, |Z' u x om| ^ (2 * 2 ^ 4) ∂μ ≤ B)
    (hJ_meas : AEStronglyMeasurable J μ) (hJ_nn : 0 ≤ᵐ[μ] J)
    (hJ_int : Integrable (fun om ↦ J om ^ (2 * 2 ^ 4)) μ)
    (hJ_jump : ∀ᵐ om ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ microscopicHeatMartingale α Z' D' u y om)
        (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (microscopicHeatMartingale α Z' D' τ y om - mLeft y)| ≤ J om) :
    let M' := microscopicHeatMartingale α Z' D'
    let M_shift : ℝ → ℤ → Ω → ℝ := fun τ x om ↦ M' τ x om - M' a x om
    let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
    let V : ℝ → Ω → ℝ := fun u om ↦
      C_cov * (N : ℝ)⁻¹ * ∑ x ∈ S, (K u x * Z' u x om) ^ 2
    Integrable (fun om ↦
      |DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M_shift t y om)| ^ 32) μ ∧
      ∫ om, |DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M_shift t y om)| ^
          32 ∂μ ≤
        DiscreteHeat.discreteRosenthalConst 4 * ((2 ^ 4 : ℝ) ^ (2 ^ 4)) *
          ∫ om, (∫ u in a..b, V u om) ^ 16 ∂μ +
        DiscreteHeat.discreteRosenthalConst 4 * ∫ om, J om ^ 32 ∂μ := by
  have hros := integral_pathwiseKernelIntegral_rosenthal_of_upgraded hN hCxi hCE hU hab ha hb
    S K K' J 4 hK hK' hZ_bd hJ_meas hJ_nn hJ_int hJ_jump
  have hq32 : 2 * 2 ^ 4 = 32 := by norm_num
  have h16 : 2 ^ 4 = 16 := by norm_num
  rw [hq32, h16] at hros
  exact hros

private lemma summable_discreteHeatKernel_shift_mul_exp
    (α t b : ℝ) (hb : 0 ≤ b) {N : ℕ} (hN_pos : (0 : ℝ) < N) (z : ℤ) :
    Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α t (z - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ)) := by
  have hbase := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α t
    (b / (N : ℝ))).comp_injective
      (show Function.Injective (fun y : ℤ ↦ z - y) from
        fun y₁ y₂ h ↦ by dsimp only at h; omega)
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg
    (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
    (fun y ↦ ?_) (hbase.mul_left (Real.exp (b * |(z : ℝ)| / (N : ℝ))))
  have htri : |(y : ℝ)| ≤ |((z - y : ℤ) : ℝ)| + |(z : ℝ)| := by
    have hyz : (y : ℝ) = (z : ℝ) - ((z - y : ℤ) : ℝ) := by push_cast; ring
    rw [hyz]; calc |(z : ℝ) - ((z - y : ℤ) : ℝ)| ≤ _ := abs_sub _ _
      _ = _ := add_comm _ _
  have hexp : Real.exp (b * |(y : ℝ)| / (N : ℝ)) ≤
      Real.exp (b * |(z : ℝ)| / (N : ℝ)) *
        Real.exp ((b / (N : ℝ)) * |((z - y : ℤ) : ℝ)|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left htri (div_nonneg hb hN_pos.le)
    linarith [show b * |(y : ℝ)| / (N : ℝ) = (b / (N : ℝ)) * |(y : ℝ)| by ring,
      show b * |(z : ℝ)| / (N : ℝ) + (b / (N : ℝ)) * |((z - y : ℤ) : ℝ)| =
        (b / (N : ℝ)) * (|((z - y : ℤ) : ℝ)| + |(z : ℝ)|) by ring]
  calc DiscreteHeat.discreteHeatKernel α t (z - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ))
      ≤ _ := mul_le_mul_of_nonneg_left hexp
        (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
    _ = _ := by dsimp only [Function.comp_def]; ring

lemma duhamelNoiseTerm_space_lintegral_rpow32_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a₀ s : ℝ} (ha₀ : 0 ≤ a₀) (ha₀s : a₀ ≤ s) (hsT : s ≤ T)
    {κ C_32 : ℝ} (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    (hZ_32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    (hm_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s), ∀ y : ℤ,
        |microscopicHeatMartingale α Z' D' u y om -
          microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * a₀) y om| ≤
          Cω * Real.exp (β * |(y : ℝ)|))
    (x x' : ℤ) :
    let M' := microscopicHeatMartingale α Z' D'
    let a : ℝ := (N : ℝ) ^ 2 * a₀
    let b : ℝ := (N : ℝ) ^ 2 * s
    let Csp : ℝ := 4 * (min 1 α) ^ (-(3 / 4 : ℝ))
    let C_ros : ℝ := DiscreteHeat.discreteRosenthalConst 4
    let A_sp : ℝ := C_ros * (16 : ℝ) ^ 16 *
      (noiseCovConst lam C_E R * Csp * noiseCexp1 α T κ * (4 * T ^ (1 / 4 : ℝ))) ^ 16 *
      C_32 * 2 ^ 16
    let B_sp : ℝ := C_ros * C_xi ^ 32 * 2 ^ 31 * noiseCSup α C_D *
      (4 * (T + 1) * noiseCexp2 α T κ * C_32 * Real.exp (32 * κ))
    ∫⁻ om, ENNReal.ofReal
      (|duhamelNoiseTerm α a b x' (M' · · om) -
        duhamelNoiseTerm α a b x (M' · · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal
        ((A_sp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 + B_sp * ((N : ℝ) ^ 13)⁻¹) *
          (Real.exp ((32 * κ + 16) * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)))) := by
  intro M' a b Csp C_ros A_sp B_sp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hab : a ≤ b := mul_le_mul_of_nonneg_left ha₀s hN2_pos.le
  have ha : 0 ≤ a := mul_nonneg hN2_pos.le ha₀
  have hb : b ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hsT hN2_pos.le
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := Icc_subset_Icc ha hb
  let K₁ : ℝ → ℤ → ℝ := fun u y ↦ DiscreteHeat.discreteHeatKernel α (b - u) (x - y)
  let K₂ : ℝ → ℤ → ℝ := fun u y ↦ DiscreteHeat.discreteHeatKernel α (b - u) (x' - y)
  let K : ℝ → ℤ → ℝ := fun u y ↦ K₂ u y - K₁ u y
  let K'₁ : ℝ → ℤ → ℝ := fun u y ↦
    -((α / 2) * DiscreteHeat.discreteLaplacian
      (DiscreteHeat.discreteHeatKernel α (b - u)) (x - y))
  let K'₂ : ℝ → ℤ → ℝ := fun u y ↦
    -((α / 2) * DiscreteHeat.discreteLaplacian
      (DiscreteHeat.discreteHeatKernel α (b - u)) (x' - y))
  let K' : ℝ → ℤ → ℝ := fun u y ↦ K'₂ u y - K'₁ u y
  let f : ℕ → Ω → ℝ := fun L om ↦
    DiscreteHeat.pathwiseKernelIntegral a b (DiscreteHeat.latticeBox L) K K'
      (fun t y ↦ M' t y om - M' a y om)
  let g : Ω → ℝ := fun om ↦
    duhamelNoiseTerm α a b x' (M' · · om) - duhamelNoiseTerm α a b x (M' · · om)
  have hK1_deriv : ∀ y : ℤ, ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun t ↦ K₁ t y) (K'₁ u y) (Icc a b) u :=
    fun y u hu ↦ (backwardHeatKernel_hasDeriv hα x y).1 u hu
  have hK2_deriv : ∀ y : ℤ, ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun t ↦ K₂ t y) (K'₂ u y) (Icc a b) u :=
    fun y u hu ↦ (backwardHeatKernel_hasDeriv hα x' y).1 u hu
  have hK1'_cont : ∀ y : ℤ, ContinuousOn (fun u ↦ K'₁ u y) (Icc a b) :=
    fun y ↦ (backwardHeatKernel_hasDeriv hα x y).2
  have hK2'_cont : ∀ y : ℤ, ContinuousOn (fun u ↦ K'₂ u y) (Icc a b) :=
    fun y ↦ (backwardHeatKernel_hasDeriv hα x' y).2
  have hK_deriv : ∀ y : ℤ, ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun t ↦ K t y) (K' u y) (Icc a b) u :=
    fun y u hu ↦ (hK2_deriv y u hu).sub (hK1_deriv y u hu)
  have hK'_cont : ∀ y : ℤ, ContinuousOn (fun u ↦ K' u y) (Icc a b) :=
    fun y ↦ (hK2'_cont y).sub (hK1'_cont y)
  have hK_cont : ∀ y : ℤ, ContinuousOn (fun u ↦ K u y) (Icc a b) :=
    fun y u hu ↦ (hK_deriv y u hu).continuousWithinAt
  have h_eq_shift : ∀ L om,
      f L om = DiscreteHeat.pathwiseKernelIntegral a b (DiscreteHeat.latticeBox L) K₂ K'₂
          (M' · · om) -
        DiscreteHeat.pathwiseKernelIntegral a b (DiscreteHeat.latticeBox L) K₁ K'₁
          (M' · · om) := fun L om ↦ by
    have h1 : DiscreteHeat.pathwiseKernelIntegral a b (DiscreteHeat.latticeBox L) K K'
        (fun t y ↦ M' t y om - M' a y om) =
        DiscreteHeat.pathwiseKernelIntegral a b (DiscreteHeat.latticeBox L) K K'
          (M' · · om) := by
      simp only [DiscreteHeat.pathwiseKernelIntegral_def, sub_sub_sub_cancel_right]
    dsimp only [f]
    rw [h1]
    refine pathwiseKernelIntegral_sub_kernel (DiscreteHeat.latticeBox L) K₁ K'₁ K₂ K'₂
      (M' · · om) ?_ ?_
    · intro y _
      have hcad : IsCadlag (fun t : Icc a b ↦ M' t.1 y om - M' a y om) :=
        (isCadlag_restrict_Icc hIcc (fun t ↦ M' t y om) (hU.M'_cad om y)).sub IsCadlag.const
      exact (DiscreteHeat.intervalIntegrable_of_isCadlag hcad ⟨le_rfl, hab⟩
        ⟨hab, le_rfl⟩).continuousOn_mul ((hK1'_cont y).mono (by rw [uIcc_of_le hab]))
    · intro y _
      have hcad : IsCadlag (fun t : Icc a b ↦ M' t.1 y om - M' a y om) :=
        (isCadlag_restrict_Icc hIcc (fun t ↦ M' t y om) (hU.M'_cad om y)).sub IsCadlag.const
      exact (DiscreteHeat.intervalIntegrable_of_isCadlag hcad ⟨le_rfl, hab⟩
        ⟨hab, le_rfl⟩).continuousOn_mul ((hK2'_cont y).mono (by rw [uIcc_of_le hab]))
  have hlim : ∀ᵐ om ∂μ, Tendsto (fun L : ℕ ↦ f L om) atTop (𝓝 (g om)) := by
    filter_upwards [hm_ae] with om ⟨Cω, β, hCω, hβ, hbd_om⟩
    have hcad_M : ∀ y : ℤ, IsCadlag (fun t : Icc a b ↦ M' t.1 y om) :=
      fun y ↦ isCadlag_restrict_Icc hIcc (fun t ↦ M' t y om) (hU.M'_cad om y)
    have ht2 := pathwiseKernelIntegral_tendsto_duhamel_noise hα hab hCω hβ hcad_M hbd_om x'
    have ht1 := pathwiseKernelIntegral_tendsto_duhamel_noise hα hab hCω hβ hcad_M hbd_om x
    simp only [h_eq_shift]
    exact ht2.sub ht1
  have hKsum_bd : ∀ S : Finset ℤ, ∀ u ∈ Ioc a b, ∑ y ∈ S, |K u y| ≤ (2 : ℝ) := by
    intro S u hu
    have hbu_nn : 0 ≤ b - u := sub_nonneg.mpr hu.2
    have hsum_single : ∀ z : ℤ,
        ∑ y ∈ S, DiscreteHeat.discreteHeatKernel α (b - u) (z - y) ≤ 1 := fun z ↦ by
      have hs0 := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α (b - u)
        0).comp_injective (show Function.Injective (fun y : ℤ ↦ z - y) from
          fun y₁ y₂ h ↦ by dsimp only at h; omega)
      have hs : Summable (fun y : ℤ ↦ DiscreteHeat.discreteHeatKernel α (b - u) (z - y)) := by
        simpa only [Function.comp_def, zero_mul, Real.exp_zero, mul_one] using hs0
      have h1 : ∑ y ∈ S, DiscreteHeat.discreteHeatKernel α (b - u) (z - y) ≤
          ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (b - u) (z - y) :=
        hs.sum_le_tsum S fun _ _ ↦ DiscreteHeat.discreteHeatKernel_nonneg _ _ _
      have hts_eq : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (b - u) (z - y)) = 1 := by
        have hch := (Equiv.subLeft z).tsum_eq fun w ↦ DiscreteHeat.discreteHeatKernel α (b - u) w
        simpa only [Equiv.subLeft_apply] using
          hch.trans (DiscreteHeat.tsum_discreteHeatKernel hα hbu_nn)
      linarith
    calc ∑ y ∈ S, |K u y|
        ≤ ∑ y ∈ S, (K₂ u y + K₁ u y) := Finset.sum_le_sum fun y _ ↦ by
            dsimp only [K, K₂, K₁]
            have hnn2 := DiscreteHeat.discreteHeatKernel_nonneg α (b - u) (x' - y)
            have hnn1 := DiscreteHeat.discreteHeatKernel_nonneg α (b - u) (x - y)
            rw [abs_le]; constructor <;> linarith
      _ = (∑ y ∈ S, K₂ u y) + ∑ y ∈ S, K₁ u y := Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add (hsum_single x') (hsum_single x)
      _ = 2 := by norm_num
  have hW_bd : ∀ S : Finset ℤ, ∀ u ∈ Ioc a b, ∀ y ∈ S, |K u y| ≤ noiseCexp2 α T κ *
      (Real.exp (-(32 * κ + 1) * |((x' - y : ℤ) : ℝ)| / (N : ℝ)) +
        Real.exp (-(32 * κ + 1) * |((x - y : ℤ) : ℝ)| / (N : ℝ))) := by
    intro S u hu y _
    let r : ℝ := s - u / (N : ℝ) ^ 2
    have hr0 : 0 ≤ r := by
      dsimp only [r]
      have hu_div : u / (N : ℝ) ^ 2 ≤ s := by
        rw [div_le_iff₀ hN2_pos]; dsimp only [b] at hu; linarith [hu.2]
      linarith
    have hrT : r ≤ T := by
      dsimp only [r]
      have hu_nn : 0 ≤ u / (N : ℝ) ^ 2 := div_nonneg (ha.trans_lt hu.1).le hN2_pos.le
      linarith
    have hbu_eq : b - u = (N : ℝ) ^ 2 * r := by
      dsimp only [b, r]; field_simp
    have hp2 := discreteHeatKernel_rescaled_le_exp hα (b := 32 * κ + 1) (by positivity)
      hr0 hrT hN (x' - y)
    have hp1 := discreteHeatKernel_rescaled_le_exp hα (b := 32 * κ + 1) (by positivity)
      hr0 hrT hN (x - y)
    rw [← hbu_eq] at hp2 hp1
    have hnn2 := DiscreteHeat.discreteHeatKernel_nonneg α (b - u) (x' - y)
    have hnn1 := DiscreteHeat.discreteHeatKernel_nonneg α (b - u) (x - y)
    have habs : |K u y| ≤ K₂ u y + K₁ u y := by
      dsimp only [K, K₂, K₁]; rw [abs_le]; constructor <;> linarith
    refine habs.trans ?_
    rw [noiseCexp2_def]
    calc K₂ u y + K₁ u y
        ≤ (2 * Real.exp (α * (32 * κ + 1) ^ 2 * Real.cosh (32 * κ + 1) * T / 2)) *
              Real.exp (-(32 * κ + 1) * |((x' - y : ℤ) : ℝ)| / (N : ℝ)) +
            (2 * Real.exp (α * (32 * κ + 1) ^ 2 * Real.cosh (32 * κ + 1) * T / 2)) *
              Real.exp (-(32 * κ + 1) * |((x - y : ℤ) : ℝ)| / (N : ℝ)) :=
          add_le_add hp2 hp1
      _ = _ := by ring
  let dX : ℝ := |(x' : ℝ) - (x : ℝ)| / (N : ℝ)
  let E1 : ℝ := Real.exp ((2 * κ + 1) * |(x' : ℝ)| / (N : ℝ)) +
    Real.exp ((2 * κ + 1) * |(x : ℝ)| / (N : ℝ))
  let E32 : ℝ := Real.exp ((32 * κ + 16) * |(x' : ℝ)| / (N : ℝ)) +
    Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ))
  have hCcov_nn : 0 ≤ noiseCovConst lam C_E R := noiseCovConst_nonneg lam hCE R
  have hCsp_nn : 0 ≤ Csp := by dsimp only [Csp]; positivity
  have hCe1_nn : 0 ≤ noiseCexp1 α T κ := noiseCexp1_nonneg α T κ
  have hCe2_nn : 0 ≤ noiseCexp2 α T κ := noiseCexp2_nonneg α T κ
  have hCsup_nn : 0 ≤ noiseCSup α C_D := noiseCSup_nonneg α hCD
  have hCros_nn : 0 ≤ C_ros := (DiscreteHeat.discreteRosenthalConst_pos 4).le
  have hAsp_nn : 0 ≤ A_sp := by dsimp only [A_sp]; positivity
  have hBsp_nn : 0 ≤ B_sp := by dsimp only [B_sp]; positivity
  have hdX_nn : 0 ≤ dX := by dsimp only [dX]; positivity
  have hE1_nn : 0 ≤ E1 := by dsimp only [E1]; positivity
  have hE32_nn : 0 ≤ E32 := by dsimp only [E32]; positivity
  have hRHS_nn : 0 ≤ (A_sp * dX ^ 8 + B_sp * ((N : ℝ) ^ 13)⁻¹) * E32 := by positivity
  have hL_bd : ∀ L : ℕ, Integrable (fun om ↦ |f L om| ^ 32) μ ∧
      ∫ om, |f L om| ^ 32 ∂μ ≤ (A_sp * dX ^ 8 + B_sp * ((N : ℝ) ^ 13)⁻¹) * E32 := by
    intro L
    let S : Finset ℤ := DiscreteHeat.latticeBox L
    have hZ_bd_L := latticeBox_rpow16_bd hκ hC32 hZ_32 (L := L)
    obtain ⟨J, hJ_m, hJ_nn, hJ_int, hJ_jump, hJ_bd⟩ := exists_jump_envelope_exp_bound
      hN hT.le hCD hCxi hU ha₀s ha₀ hsT S K hκ hC32 hCe2_nn
      (by norm_num : (0 : ℝ) ≤ 2) x' x (hKsum_bd S) (hW_bd S) hZ_32
    have hros := rosenthal32_of_jump hN hCxi hCE hU hab ha hb
      S K K' J (fun y _ u hu ↦ hK_deriv y u hu) (fun y _ ↦ hK'_cont y) hZ_bd_L
      hJ_m.aestronglyMeasurable (.of_forall hJ_nn) hJ_int hJ_jump
    refine ⟨hros.1, hros.2.trans ?_⟩
    let H : ℝ → ℝ := fun r ↦ (s - r + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ))
    have hH_cont : ContinuousOn H (Icc a₀ s) := by
      refine ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl ?_
      have hr_le : r ≤ s := hr.2
      have hinv : (0 : ℝ) < ((N : ℝ) ^ 2)⁻¹ := inv_pos.mpr hN2_pos
      linarith
    have hH_nn : ∀ r ∈ Icc a₀ s, 0 ≤ H r := fun r hr ↦ Real.rpow_nonneg (by
      have : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
      linarith [show 0 ≤ s - r from sub_nonneg.mpr hr.2]) _
    have hH_int : ∫ r in a₀..s, H r ≤ 4 * T ^ (1 / 4 : ℝ) := by
      refine (integral_sub_add_rpow_neg_three_fourths_le ha₀s (inv_pos.mpr hN2_pos)).trans ?_
      have hsa : s - a₀ ≤ T := by linarith
      gcongr
    have hCK_bd : ∀ r ∈ Icc a₀ s,
        ∑ y ∈ S, (N : ℝ) * (K ((N : ℝ) ^ 2 * r) y) ^ 2 *
          Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) ≤
          (Csp * noiseCexp1 α T κ * dX ^ (1 / 2 : ℝ) * E1) * H r := fun r hr ↦ by
      let sr : ℝ := s - r
      have hsr0 : 0 ≤ sr := sub_nonneg.mpr hr.2
      have hsrT : sr ≤ T := by dsimp only [sr]; linarith [hr.1]
      have hts := (tsum_sq_discreteHeatKernel_sub_space_rescaled_le hα (b := 2 * κ + 1)
        (by positivity) hsr0 hsrT hN x x').2
      have hK_eq : ∀ y : ℤ, K ((N : ℝ) ^ 2 * r) y =
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x' - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y) := fun y ↦ by
        dsimp only [K, K₂, K₁, b, sr]
        congr 2 <;> ring
      have hs_summ : Summable fun y : ℤ ↦ (N : ℝ) *
          (K ((N : ℝ) ^ 2 * r) y) ^ 2 * Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := by
        have h1 : Summable fun y : ℤ ↦ (N : ℝ) *
            (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x' - y) -
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y)) ^ 2 *
            Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := by
          have hs_z : ∀ z : ℤ, Summable fun y : ℤ ↦
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (z - y) *
                Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := fun z ↦
            summable_discreteHeatKernel_shift_mul_exp α ((N : ℝ) ^ 2 * sr) (2 * κ + 1)
              (by positivity) hN_pos z
          have hbd := ((hs_z x').add (hs_z x)).mul_left (Csp * dX ^ (1 / 2 : ℝ) * H r)
          refine Summable.of_nonneg_of_le (fun y ↦ by positivity) (fun y ↦ ?_) hbd
          have hsup_y := (tsum_sq_discreteHeatKernel_sub_space_rescaled_le hα (b := 2 * κ + 1)
            (by positivity) hsr0 hsrT hN x x').1 y
          have hp2 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * sr) (x' - y)
          have hp1 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * sr) (x - y)
          have habs : |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x' - y) -
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y)| ≤
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x' - y) +
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y) := by
            rw [abs_le]; constructor <;> linarith
          calc (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x' - y) -
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y)) ^ 2 *
                Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ))
              = ((N : ℝ) * |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x' - y) -
                  DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y)|) *
                |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x' - y) -
                  DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y)| *
                Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := by rw [← sq_abs, sq]; ring
            _ ≤ (Csp * dX ^ (1 / 2 : ℝ) * H r) *
                  (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x' - y) +
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y)) *
                  Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul hsup_y habs (abs_nonneg _)
                  (by positivity)) (Real.exp_pos _).le
            _ = _ := by ring
        simpa only [hK_eq] using h1
      calc ∑ y ∈ S, (N : ℝ) * (K ((N : ℝ) ^ 2 * r) y) ^ 2 *
              Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ))
          ≤ ∑' y : ℤ, (N : ℝ) * (K ((N : ℝ) ^ 2 * r) y) ^ 2 *
              Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) :=
            hs_summ.sum_le_tsum S fun _ _ ↦ by positivity
        _ ≤ Csp * noiseCexp1 α T κ * dX ^ (1 / 2 : ℝ) * H r * E1 := by
            dsimp only [Csp, dX, H, E1]
            rw [noiseCexp1_def]
            simpa only [hK_eq] using hts
        _ = (Csp * noiseCexp1 α T κ * dX ^ (1 / 2 : ℝ) * E1) * H r := by ring
    have hV_bd := integral_V_pow16_le_of_weighted_kernel_bound hN hU ha₀s ha₀ hsT S K
      (fun y _ ↦ hK_cont y) (κ := κ) (C_cov := noiseCovConst lam C_E R)
      (C_K := Csp * noiseCexp1 α T κ * dX ^ (1 / 2 : ℝ) * E1) (I_H := 4 * T ^ (1 / 4 : ℝ))
      hC32 hCcov_nn (by positivity) (by positivity) hH_cont
      hH_nn hH_int hCK_bd (fun u hu y _ ↦ hZ_32 u hu y)
    refine space_noise_final_alg hCros_nn hCcov_nn hCsp_nn hCe1_nn hCe2_nn
      hC32 hCxi hCsup_nn (by positivity) hT.le (by positivity) hdX_nn hE1_nn
      (by positivity) hV_bd hJ_bd
      (exp_subexp_add_pow16_le κ N x' x) (exp_32_le_exp_32_16 κ N x' x)
  exact lintegral_rpow32_le_of_tendsto_ae hRHS_nn (fun L ↦ (hL_bd L).1)
    (fun L ↦ (hL_bd L).2) hlim

private lemma exp_single_pow16 (κ : ℝ) (N : ℕ) (x : ℤ) :
    (Real.exp ((2 * κ + 1) * |(x : ℝ)| / (N : ℝ))) ^ 16 =
      Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma exp_32_double_le (κ : ℝ) (N : ℕ) (x : ℤ) :
    Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)) +
        Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)) ≤
      2 * Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)) := by
  have h1 : Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)) ≤
      Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ 16 * |(x : ℝ)| / (N : ℝ) := by positivity
    linarith [show (32 * κ + 16) * |(x : ℝ)| / (N : ℝ) =
      32 * κ * |(x : ℝ)| / (N : ℝ) + 16 * |(x : ℝ)| / (N : ℝ) by ring]
  linarith

private lemma time_noise_part1_alg
    {C_ros C_cov Ctm Cexp1 Cexp2 C_32 C_xi C_sup exp32k T N13inv dt Ex1 Ex32 e32_sum
      Vint Jint : ℝ}
    (hros : 0 ≤ C_ros) (hcov : 0 ≤ C_cov) (htm : 0 ≤ Ctm) (hexp1 : 0 ≤ Cexp1)
    (hexp2 : 0 ≤ Cexp2) (hC32 : 0 ≤ C_32) (hCxi : 0 ≤ C_xi) (hCsup : 0 ≤ C_sup)
    (hexp32k : 0 ≤ exp32k) (hT : 0 ≤ T) (hN13 : 0 ≤ N13inv) (hdt : 0 ≤ dt)
    (hV : Vint ≤ (C_cov * (2 * Ctm * Cexp1 * dt ^ (1 / 4 : ℝ) * Ex1) *
        (4 * T ^ (1 / 4 : ℝ))) ^ 16 * C_32)
    (hJ : Jint ≤ C_xi ^ 32 * (2 : ℝ) ^ 31 * C_sup * (4 * (T + 1) * Cexp2 * C_32 * exp32k) *
      N13inv * e32_sum)
    (hEx_pow : Ex1 ^ 16 = Ex32) (he32_le : e32_sum ≤ 2 * Ex32) :
    C_ros * (2 ^ 4 : ℝ) ^ (2 ^ 4) * Vint + C_ros * Jint ≤
      ((C_ros * (16 : ℝ) ^ 16 * (C_cov * 2 * Ctm * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 *
          C_32) * dt ^ 4 +
        (C_ros * C_xi ^ 32 * 2 ^ 32 * C_sup * (4 * (T + 1) * Cexp2 * C_32 * exp32k)) *
          N13inv) * Ex32 := by
  have hdt_pow : (dt ^ (1 / 4 : ℝ)) ^ 16 = dt ^ 4 := by
    rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul hdt]; norm_num
  have hEx32_nn : 0 ≤ Ex32 := by
    rw [← hEx_pow]; exact (even_iff_two_dvd.mpr ⟨8, rfl⟩).pow_nonneg _
  have hbase_nn : 0 ≤ C_cov * 2 * Ctm * Cexp1 * (4 * T ^ (1 / 4 : ℝ)) := by positivity
  have hV1 : Vint ≤ (C_cov * 2 * Ctm * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 * C_32 *
      dt ^ 4 * Ex32 := by
    refine hV.trans_eq ?_
    have hlin : C_cov * (2 * Ctm * Cexp1 * dt ^ (1 / 4 : ℝ) * Ex1) * (4 * T ^ (1 / 4 : ℝ)) =
        (C_cov * 2 * Ctm * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) * dt ^ (1 / 4 : ℝ) * Ex1 := by ring
    rw [hlin, mul_pow, mul_pow, hdt_pow, hEx_pow]; ring
  have h24 : ((2 ^ 4 : ℝ) ^ (2 ^ 4)) = (16 : ℝ) ^ 16 := by norm_num
  have hV2 : C_ros * (2 ^ 4 : ℝ) ^ (2 ^ 4) * Vint ≤
      (C_ros * (16 : ℝ) ^ 16 * (C_cov * 2 * Ctm * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 *
        C_32) * dt ^ 4 * Ex32 := by
    rw [h24]
    calc C_ros * (16 : ℝ) ^ 16 * Vint
        ≤ C_ros * (16 : ℝ) ^ 16 * ((C_cov * 2 * Ctm * Cexp1 * (4 * T ^ (1 / 4 : ℝ))) ^ 16 *
            C_32 * dt ^ 4 * Ex32) := mul_le_mul_of_nonneg_left hV1 (by positivity)
      _ = _ := by ring
  have hJ2 := noise_jump_final_alg hros hexp2 hC32 hCxi hCsup hexp32k hT hN13 hJ he32_le
  linarith [add_le_add hV2 hJ2]

private lemma time_noise_part2_alg
    {C_ros C_cov Cn Cexp1 Cexp2 C_32 C_xi C_sup exp32k T N13inv dt Ex1 Ex32 e32_sum
      Vint Jint : ℝ}
    (hros : 0 ≤ C_ros) (_hcov : 0 ≤ C_cov) (_hcn : 0 ≤ Cn) (_hexp1 : 0 ≤ Cexp1)
    (hexp2 : 0 ≤ Cexp2) (hC32 : 0 ≤ C_32) (hCxi : 0 ≤ C_xi) (hCsup : 0 ≤ C_sup)
    (hexp32k : 0 ≤ exp32k) (hT : 0 ≤ T) (hN13 : 0 ≤ N13inv) (hdt : 0 ≤ dt)
    (hdtT : dt ≤ T)
    (hV : Vint ≤ (C_cov * (Cn * Cexp1 * Ex1) * (2 * dt ^ (1 / 2 : ℝ))) ^ 16 * C_32)
    (hJ : Jint ≤ C_xi ^ 32 * (2 : ℝ) ^ 31 * C_sup * (4 * (T + 1) * Cexp2 * C_32 * exp32k) *
      N13inv * e32_sum)
    (hEx_pow : Ex1 ^ 16 = Ex32) (he32_le : e32_sum ≤ 2 * Ex32) :
    C_ros * (2 ^ 4 : ℝ) ^ (2 ^ 4) * Vint + C_ros * Jint ≤
      ((C_ros * (16 : ℝ) ^ 16 * (C_cov * Cn * Cexp1 * 2) ^ 16 * T ^ 4 * C_32) * dt ^ 4 +
        (C_ros * C_xi ^ 32 * 2 ^ 32 * C_sup * (4 * (T + 1) * Cexp2 * C_32 * exp32k)) *
          N13inv) * Ex32 := by
  have hdt8 : (dt ^ (1 / 2 : ℝ)) ^ 16 = dt ^ 8 := by
    rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul hdt]; norm_num
  have hdt_le : dt ^ 8 ≤ T ^ 4 * dt ^ 4 := by
    have h4 : dt ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ hdt hdtT 4
    calc dt ^ 8 = dt ^ 4 * dt ^ 4 := by ring
      _ ≤ T ^ 4 * dt ^ 4 := mul_le_mul_of_nonneg_right h4 (pow_nonneg hdt 4)
  have hEx32_nn : 0 ≤ Ex32 := by
    rw [← hEx_pow]; exact (even_iff_two_dvd.mpr ⟨8, rfl⟩).pow_nonneg _
  have hV1 : Vint ≤ (C_cov * Cn * Cexp1 * 2) ^ 16 * T ^ 4 * C_32 * dt ^ 4 * Ex32 := by
    have h1 : Vint ≤ (C_cov * Cn * Cexp1 * 2) ^ 16 * C_32 * dt ^ 8 * Ex32 := by
      refine hV.trans_eq ?_
      have hlin : C_cov * (Cn * Cexp1 * Ex1) * (2 * dt ^ (1 / 2 : ℝ)) =
          (C_cov * Cn * Cexp1 * 2) * dt ^ (1 / 2 : ℝ) * Ex1 := by ring
      rw [hlin, mul_pow, mul_pow, hdt8, hEx_pow]; ring
    refine h1.trans ?_
    have hc : 0 ≤ (C_cov * Cn * Cexp1 * 2) ^ 16 * C_32 := by positivity
    calc (C_cov * Cn * Cexp1 * 2) ^ 16 * C_32 * dt ^ 8 * Ex32
        ≤ (C_cov * Cn * Cexp1 * 2) ^ 16 * C_32 * (T ^ 4 * dt ^ 4) * Ex32 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_le hc) hEx32_nn
      _ = _ := by ring
  have h24 : ((2 ^ 4 : ℝ) ^ (2 ^ 4)) = (16 : ℝ) ^ 16 := by norm_num
  have hV2 : C_ros * (2 ^ 4 : ℝ) ^ (2 ^ 4) * Vint ≤
      (C_ros * (16 : ℝ) ^ 16 * (C_cov * Cn * Cexp1 * 2) ^ 16 * T ^ 4 * C_32) * dt ^ 4 * Ex32 := by
    rw [h24]
    calc C_ros * (16 : ℝ) ^ 16 * Vint
        ≤ C_ros * (16 : ℝ) ^ 16 *
            ((C_cov * Cn * Cexp1 * 2) ^ 16 * T ^ 4 * C_32 * dt ^ 4 * Ex32) :=
          mul_le_mul_of_nonneg_left hV1 (by positivity)
      _ = _ := by ring
  have hJ2 := noise_jump_final_alg hros hexp2 hC32 hCxi hCsup hexp32k hT hN13 hJ he32_le
  linarith [add_le_add hV2 hJ2]

private lemma duhamelNoise_time_part1_bd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a₀ s₁ s₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀s₁ : a₀ ≤ s₁)
    (hs₁₂ : s₁ ≤ s₂) (hs₂T : s₂ ≤ T)
    {κ C_32 : ℝ} (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    (hZ_32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s₁), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    (x : ℤ) (L : ℕ) :
    let M' := microscopicHeatMartingale α Z' D'
    let a : ℝ := (N : ℝ) ^ 2 * a₀
    let b₁ : ℝ := (N : ℝ) ^ 2 * s₁
    let b₂ : ℝ := (N : ℝ) ^ 2 * s₂
    let K : ℝ → ℤ → ℝ := fun u y ↦
      DiscreteHeat.discreteHeatKernel α (b₂ - u) (x - y) -
        DiscreteHeat.discreteHeatKernel α (b₁ - u) (x - y)
    let K' : ℝ → ℤ → ℝ := fun u y ↦
      -((α / 2) * DiscreteHeat.discreteLaplacian
        (DiscreteHeat.discreteHeatKernel α (b₂ - u)) (x - y)) -
        (-((α / 2) * DiscreteHeat.discreteLaplacian
          (DiscreteHeat.discreteHeatKernel α (b₁ - u)) (x - y)))
    let f₁ : Ω → ℝ := fun om ↦
      DiscreteHeat.pathwiseKernelIntegral a b₁ (DiscreteHeat.latticeBox L) K K'
        (fun t y ↦ M' t y om - M' a y om)
    let Ctm : ℝ := 8 * α ^ (1 / 4 : ℝ) * (min 1 α) ^ (-(3 / 4 : ℝ))
    let C_ros : ℝ := DiscreteHeat.discreteRosenthalConst 4
    let A_1 : ℝ := C_ros * (16 : ℝ) ^ 16 *
      (noiseCovConst lam C_E R * 2 * Ctm * noiseCexp1 α T κ * (4 * T ^ (1 / 4 : ℝ))) ^ 16 * C_32
    let B_1 : ℝ := C_ros * C_xi ^ 32 * 2 ^ 32 * noiseCSup α C_D *
      (4 * (T + 1) * noiseCexp2 α T κ * C_32 * Real.exp (32 * κ))
    Integrable (fun om ↦ |f₁ om| ^ 32) μ ∧
      ∫ om, |f₁ om| ^ 32 ∂μ ≤
        (A_1 * (s₂ - s₁) ^ 4 + B_1 * ((N : ℝ) ^ 13)⁻¹) *
          Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)) := by
  intro M' a b₁ b₂ K K' f₁ Ctm C_ros A_1 B_1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hab₁ : a ≤ b₁ := mul_le_mul_of_nonneg_left ha₀s₁ hN2_pos.le
  have ha : 0 ≤ a := mul_nonneg hN2_pos.le ha₀
  have hs₁T : s₁ ≤ T := hs₁₂.trans hs₂T
  have hb₁ : b₁ ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hs₁T hN2_pos.le
  let K₁ : ℝ → ℤ → ℝ := fun u y ↦
    DiscreteHeat.discreteHeatKernel α (b₁ - u) (x - y)
  let K₂ : ℝ → ℤ → ℝ := fun u y ↦
    DiscreteHeat.discreteHeatKernel α (b₂ - u) (x - y)
  have hb₁₂ : b₁ ≤ b₂ := mul_le_mul_of_nonneg_left hs₁₂ hN2_pos.le
  have hK_deriv : ∀ y : ℤ, ∀ u ∈ Icc a b₁,
      HasDerivWithinAt (fun t ↦ K t y) (K' u y) (Icc a b₁) u := fun y u hu ↦
    (((backwardHeatKernel_hasDeriv hα x y (a := a) (τ := b₂)).1 u
      ⟨hu.1, hu.2.trans hb₁₂⟩).mono (Icc_subset_Icc le_rfl hb₁₂)).sub
      ((backwardHeatKernel_hasDeriv hα x y (a := a) (τ := b₁)).1 u hu)
  have hK'_cont : ∀ y : ℤ, ContinuousOn (fun u ↦ K' u y) (Icc a b₁) := fun y ↦
    (((backwardHeatKernel_hasDeriv hα x y (a := a) (τ := b₂)).2).mono
      (Icc_subset_Icc le_rfl hb₁₂)).sub
      ((backwardHeatKernel_hasDeriv hα x y (a := a) (τ := b₁)).2)
  have hK_cont : ∀ y : ℤ, ContinuousOn (fun u ↦ K u y) (Icc a b₁) := fun y u hu ↦
    (hK_deriv y u hu).continuousWithinAt
  let S : Finset ℤ := DiscreteHeat.latticeBox L
  have hKsum_bd : ∀ u ∈ Ioc a b₁, ∑ y ∈ S, |K u y| ≤ (2 : ℝ) := fun u hu ↦ by
    have hbu1 : 0 ≤ b₁ - u := sub_nonneg.mpr hu.2
    have hbu2 : 0 ≤ b₂ - u := by
      have : b₁ ≤ b₂ := mul_le_mul_of_nonneg_left hs₁₂ hN2_pos.le
      linarith [hu.2]
    have hsingle : ∀ d : ℝ, 0 ≤ d →
        ∑ y ∈ S, DiscreteHeat.discreteHeatKernel α d (x - y) ≤ 1 := fun d hd ↦ by
      have hs0 := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α d 0).comp_injective
        (show Function.Injective (fun y : ℤ ↦ x - y) from
          fun y₁ y₂ h ↦ by dsimp only at h; omega)
      have hs : Summable fun y : ℤ ↦ DiscreteHeat.discreteHeatKernel α d (x - y) := by
        simpa only [Function.comp_def, zero_mul, Real.exp_zero, mul_one] using hs0
      have h1 := hs.sum_le_tsum S fun _ _ ↦ DiscreteHeat.discreteHeatKernel_nonneg _ _ _
      have hts_eq : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α d (x - y)) = 1 := by
        have hch := (Equiv.subLeft x).tsum_eq fun w ↦ DiscreteHeat.discreteHeatKernel α d w
        simpa only [Equiv.subLeft_apply] using
          hch.trans (DiscreteHeat.tsum_discreteHeatKernel hα hd)
      linarith
    calc ∑ y ∈ S, |K u y|
        ≤ ∑ y ∈ S, (K₂ u y + K₁ u y) := Finset.sum_le_sum fun y _ ↦ by
            dsimp only [K, K₂, K₁]
            have hnn2 := DiscreteHeat.discreteHeatKernel_nonneg α (b₂ - u) (x - y)
            have hnn1 := DiscreteHeat.discreteHeatKernel_nonneg α (b₁ - u) (x - y)
            rw [abs_le]; constructor <;> linarith
      _ = (∑ y ∈ S, K₂ u y) + ∑ y ∈ S, K₁ u y := Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add (hsingle _ hbu2) (hsingle _ hbu1)
      _ = 2 := by norm_num
  have hW_bd : ∀ u ∈ Ioc a b₁, ∀ y ∈ S, |K u y| ≤ noiseCexp2 α T κ *
      (Real.exp (-(32 * κ + 1) * |((x - y : ℤ) : ℝ)| / (N : ℝ)) +
        Real.exp (-(32 * κ + 1) * |((x - y : ℤ) : ℝ)| / (N : ℝ))) := fun u hu y _ ↦ by
    let r₁ : ℝ := s₁ - u / (N : ℝ) ^ 2
    let r₂ : ℝ := s₂ - u / (N : ℝ) ^ 2
    have hu_nn : 0 ≤ u / (N : ℝ) ^ 2 := div_nonneg (ha.trans_lt hu.1).le hN2_pos.le
    have hu_div : u / (N : ℝ) ^ 2 ≤ s₁ := by
      rw [div_le_iff₀ hN2_pos]; dsimp only [b₁] at hu; linarith [hu.2]
    have hr1_0 : 0 ≤ r₁ := sub_nonneg.mpr hu_div
    have hr2_0 : 0 ≤ r₂ := by dsimp only [r₂]; linarith
    have hr1_T : r₁ ≤ T := by dsimp only [r₁]; linarith
    have hr2_T : r₂ ≤ T := by dsimp only [r₂]; linarith
    have hb1_eq : b₁ - u = (N : ℝ) ^ 2 * r₁ := by dsimp only [b₁, r₁]; field_simp
    have hb2_eq : b₂ - u = (N : ℝ) ^ 2 * r₂ := by dsimp only [b₂, r₂]; field_simp
    have hp2 := discreteHeatKernel_rescaled_le_exp hα (b := 32 * κ + 1) (by positivity)
      hr2_0 hr2_T hN (x - y)
    have hp1 := discreteHeatKernel_rescaled_le_exp hα (b := 32 * κ + 1) (by positivity)
      hr1_0 hr1_T hN (x - y)
    rw [← hb2_eq] at hp2
    rw [← hb1_eq] at hp1
    have hnn2 := DiscreteHeat.discreteHeatKernel_nonneg α (b₂ - u) (x - y)
    have hnn1 := DiscreteHeat.discreteHeatKernel_nonneg α (b₁ - u) (x - y)
    have habs : |K u y| ≤ K₂ u y + K₁ u y := by
      dsimp only [K, K₂, K₁]; rw [abs_le]; constructor <;> linarith
    refine habs.trans ?_
    rw [noiseCexp2_def]
    calc K₂ u y + K₁ u y
        ≤ _ * Real.exp (-(32 * κ + 1) * |((x - y : ℤ) : ℝ)| / (N : ℝ)) +
            _ * Real.exp (-(32 * κ + 1) * |((x - y : ℤ) : ℝ)| / (N : ℝ)) :=
          add_le_add hp2 hp1
      _ = _ := by ring
  have hZ_bd_L := latticeBox_rpow16_bd hκ hC32 hZ_32 (L := L)
  obtain ⟨J, hJ_m, hJ_nn, hJ_int, hJ_jump, hJ_bd⟩ := exists_jump_envelope_exp_bound
    hN hT.le hCD hCxi hU ha₀s₁ ha₀ hs₁T S K hκ hC32 (noiseCexp2_nonneg α T κ)
    (by norm_num : (0 : ℝ) ≤ 2) x x hKsum_bd hW_bd hZ_32
  have hros := rosenthal32_of_jump hN hCxi hCE hU hab₁ ha hb₁
    S K K' J (fun y _ u hu ↦ hK_deriv y u hu) (fun y _ ↦ hK'_cont y) hZ_bd_L
    hJ_m.aestronglyMeasurable (.of_forall hJ_nn) hJ_int hJ_jump
  refine ⟨hros.1, hros.2.trans ?_⟩
  let dt : ℝ := s₂ - s₁
  let Ex1 : ℝ := Real.exp ((2 * κ + 1) * |(x : ℝ)| / (N : ℝ))
  let Ex32 : ℝ := Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ))
  let H : ℝ → ℝ := fun r ↦ (s₁ - r + ((N : ℝ) ^ 2)⁻¹) ^ (-(3 / 4 : ℝ))
  have hH_cont : ContinuousOn H (Icc a₀ s₁) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl ?_
    have hr_le : r ≤ s₁ := hr.2
    have hinv : (0 : ℝ) < ((N : ℝ) ^ 2)⁻¹ := inv_pos.mpr hN2_pos
    linarith
  have hH_nn : ∀ r ∈ Icc a₀ s₁, 0 ≤ H r := fun r hr ↦ Real.rpow_nonneg (by
    have : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
    linarith [show 0 ≤ s₁ - r from sub_nonneg.mpr hr.2]) _
  have hH_int : ∫ r in a₀..s₁, H r ≤ 4 * T ^ (1 / 4 : ℝ) := by
    refine (integral_sub_add_rpow_neg_three_fourths_le ha₀s₁ (inv_pos.mpr hN2_pos)).trans ?_
    have hsa : s₁ - a₀ ≤ T := by linarith
    gcongr
  have hCK_bd : ∀ r ∈ Icc a₀ s₁,
      ∑ y ∈ S, (N : ℝ) * (K ((N : ℝ) ^ 2 * r) y) ^ 2 *
        Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) ≤
        (2 * Ctm * noiseCexp1 α T κ * dt ^ (1 / 4 : ℝ) * Ex1) * H r := fun r hr ↦ by
    let sr1 : ℝ := s₁ - r
    let sr2 : ℝ := s₂ - r
    have hsr1_0 : 0 ≤ sr1 := sub_nonneg.mpr hr.2
    have hsr12 : sr1 ≤ sr2 := by dsimp only [sr1, sr2]; linarith
    have hsr2_T : sr2 ≤ T := by dsimp only [sr2]; linarith [hr.1]
    have hts := (tsum_sq_discreteHeatKernel_sub_time_rescaled_le hα (b := 2 * κ + 1)
      (by positivity) hsr1_0 hsr12 hsr2_T hN x).2
    have hsr_diff : sr2 - sr1 = dt := by dsimp only [sr2, sr1, dt]; ring
    rw [hsr_diff] at hts
    have hK_eq : ∀ y : ℤ, K ((N : ℝ) ^ 2 * r) y =
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr2) (x - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr1) (x - y) := fun y ↦ by
      dsimp only [K, b₂, b₁, sr2, sr1]; congr 2 <;> ring
    have hs_summ : Summable fun y : ℤ ↦ (N : ℝ) * (K ((N : ℝ) ^ 2 * r) y) ^ 2 *
        Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := by
      have hs_t : ∀ s : ℝ, 0 ≤ s → Summable fun y : ℤ ↦
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) *
            Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := fun s _ ↦
        summable_discreteHeatKernel_shift_mul_exp α ((N : ℝ) ^ 2 * s) (2 * κ + 1)
          (by positivity) hN_pos x
      have hsup_y := (tsum_sq_discreteHeatKernel_sub_time_rescaled_le hα (b := 2 * κ + 1)
        (by positivity) hsr1_0 hsr12 hsr2_T hN x).1
      have hbd := ((hs_t sr2 (hsr1_0.trans hsr12)).add (hs_t sr1 hsr1_0)).mul_left
        (Ctm * dt ^ (1 / 4 : ℝ) * H r)
      refine Summable.of_nonneg_of_le (fun y ↦ by positivity) (fun y ↦ ?_) hbd
      rw [hK_eq y]
      have hp2 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * sr2) (x - y)
      have hp1 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * sr1) (x - y)
      have habs : |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr2) (x - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr1) (x - y)| ≤
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr2) (x - y) +
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr1) (x - y) := by
        rw [abs_le]; constructor <;> linarith
      have hsup1 := hsup_y y
      rw [hsr_diff] at hsup1
      calc (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr2) (x - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr1) (x - y)) ^ 2 *
            Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ))
          = ((N : ℝ) * |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr2) (x - y) -
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr1) (x - y)|) *
            |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr2) (x - y) -
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr1) (x - y)| *
            Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := by rw [← sq_abs, sq]; ring
        _ ≤ (Ctm * dt ^ (1 / 4 : ℝ) * H r) *
              (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr2) (x - y) +
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr1) (x - y)) *
              Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul hsup1 habs (abs_nonneg _)
              (by dsimp only [Ctm, dt]; positivity)) (Real.exp_pos _).le
        _ = _ := by ring
    calc ∑ y ∈ S, (N : ℝ) * (K ((N : ℝ) ^ 2 * r) y) ^ 2 *
            Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ))
        ≤ ∑' y : ℤ, (N : ℝ) * (K ((N : ℝ) ^ 2 * r) y) ^ 2 *
            Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) :=
          hs_summ.sum_le_tsum S fun _ _ ↦ by positivity
      _ ≤ 2 * Ctm * noiseCexp1 α T κ * dt ^ (1 / 4 : ℝ) * H r * Ex1 := by
          dsimp only [Ctm, dt, H, Ex1]
          rw [noiseCexp1_def]
          simpa only [hK_eq] using hts
      _ = (2 * Ctm * noiseCexp1 α T κ * dt ^ (1 / 4 : ℝ) * Ex1) * H r := by ring
  have hCcov_nn : 0 ≤ noiseCovConst lam C_E R := noiseCovConst_nonneg lam hCE R
  have hCtm_nn : 0 ≤ Ctm := by dsimp only [Ctm]; positivity
  have hCe1_nn : 0 ≤ noiseCexp1 α T κ := noiseCexp1_nonneg α T κ
  have hCe2_nn : 0 ≤ noiseCexp2 α T κ := noiseCexp2_nonneg α T κ
  have hdt_nn : 0 ≤ dt := sub_nonneg.mpr hs₁₂
  have hEx1_nn : 0 ≤ Ex1 := by dsimp only [Ex1]; positivity
  have hV_bd := integral_V_pow16_le_of_weighted_kernel_bound hN hU ha₀s₁ ha₀ hs₁T S K
    (fun y _ ↦ hK_cont y) (κ := κ) (C_cov := noiseCovConst lam C_E R)
    (C_K := 2 * Ctm * noiseCexp1 α T κ * dt ^ (1 / 4 : ℝ) * Ex1) (I_H := 4 * T ^ (1 / 4 : ℝ))
    hC32 hCcov_nn (by positivity) (by positivity) hH_cont
    hH_nn hH_int hCK_bd (fun u hu y _ ↦ hZ_32 u hu y)
  exact time_noise_part1_alg (DiscreteHeat.discreteRosenthalConst_pos 4).le
    hCcov_nn hCtm_nn hCe1_nn hCe2_nn
    hC32 hCxi (noiseCSup_nonneg α hCD) (by positivity) hT.le
    (by positivity) hdt_nn hV_bd hJ_bd
    (exp_single_pow16 κ N x) (exp_32_double_le κ N x)

private lemma duhamelNoise_time_part2_bd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂T : s₂ ≤ T)
    {κ C_32 : ℝ} (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    (hZ_32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * s₁) ((N : ℝ) ^ 2 * s₂), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    (x : ℤ) (L : ℕ) :
    let M' := microscopicHeatMartingale α Z' D'
    let b₁ : ℝ := (N : ℝ) ^ 2 * s₁
    let b₂ : ℝ := (N : ℝ) ^ 2 * s₂
    let K₂ : ℝ → ℤ → ℝ := fun u y ↦
      DiscreteHeat.discreteHeatKernel α (b₂ - u) (x - y)
    let K'₂ : ℝ → ℤ → ℝ := fun u y ↦
      -((α / 2) * DiscreteHeat.discreteLaplacian
        (DiscreteHeat.discreteHeatKernel α (b₂ - u)) (x - y))
    let f₂ : Ω → ℝ := fun om ↦
      DiscreteHeat.pathwiseKernelIntegral b₁ b₂ (DiscreteHeat.latticeBox L) K₂ K'₂
        (fun t y ↦ M' t y om - M' b₁ y om)
    let Cn : ℝ := 2 * (min 1 α) ^ (-(1 / 2 : ℝ))
    let C_ros : ℝ := DiscreteHeat.discreteRosenthalConst 4
    let A_2 : ℝ := C_ros * (16 : ℝ) ^ 16 *
      (noiseCovConst lam C_E R * Cn * noiseCexp1 α T κ * 2) ^ 16 * T ^ 4 * C_32
    let B_2 : ℝ := C_ros * C_xi ^ 32 * 2 ^ 32 * noiseCSup α C_D *
      (4 * (T + 1) * noiseCexp2 α T κ * C_32 * Real.exp (32 * κ))
    Integrable (fun om ↦ |f₂ om| ^ 32) μ ∧
      ∫ om, |f₂ om| ^ 32 ∂μ ≤
        (A_2 * (s₂ - s₁) ^ 4 + B_2 * ((N : ℝ) ^ 13)⁻¹) *
          Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)) := by
  intro M' b₁ b₂ K₂ K'₂ f₂ Cn C_ros A_2 B_2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hb₁₂ : b₁ ≤ b₂ := mul_le_mul_of_nonneg_left hs₁₂ hN2_pos.le
  have hb₁ : 0 ≤ b₁ := mul_nonneg hN2_pos.le hs₁
  have hb₂ : b₂ ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hs₂T hN2_pos.le
  have hK2_deriv : ∀ y : ℤ, ∀ u ∈ Icc b₁ b₂,
      HasDerivWithinAt (fun t ↦ K₂ t y) (K'₂ u y) (Icc b₁ b₂) u :=
    fun y u hu ↦ (backwardHeatKernel_hasDeriv hα x y).1 u hu
  have hK2'_cont : ∀ y : ℤ, ContinuousOn (fun u ↦ K'₂ u y) (Icc b₁ b₂) :=
    fun y ↦ (backwardHeatKernel_hasDeriv hα x y).2
  have hK2_cont : ∀ y : ℤ, ContinuousOn (fun u ↦ K₂ u y) (Icc b₁ b₂) := fun y u hu ↦
    (hK2_deriv y u hu).continuousWithinAt
  let S : Finset ℤ := DiscreteHeat.latticeBox L
  have hKsum_bd : ∀ u ∈ Ioc b₁ b₂, ∑ y ∈ S, |K₂ u y| ≤ (2 : ℝ) := fun u hu ↦ by
    have hbu : 0 ≤ b₂ - u := sub_nonneg.mpr hu.2
    have hs0 := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α (b₂ - u)
      0).comp_injective
        (show Function.Injective (fun y : ℤ ↦ x - y)
          from fun y₁ y₂ h ↦ by dsimp only at h; omega)
    have hs : Summable fun y : ℤ ↦ DiscreteHeat.discreteHeatKernel α (b₂ - u) (x - y) := by
      simpa only [Function.comp_def, zero_mul, Real.exp_zero, mul_one] using hs0
    have h1 := hs.sum_le_tsum S fun _ _ ↦ DiscreteHeat.discreteHeatKernel_nonneg _ _ _
    have hts_eq : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (b₂ - u) (x - y)) = 1 := by
      have hch := (Equiv.subLeft x).tsum_eq
        fun w ↦ DiscreteHeat.discreteHeatKernel α (b₂ - u) w
      simpa only [Equiv.subLeft_apply] using
        hch.trans (DiscreteHeat.tsum_discreteHeatKernel hα hbu)
    have habs_eq : ∑ y ∈ S, |K₂ u y| = ∑ y ∈ S, K₂ u y :=
      Finset.sum_congr rfl fun y _ ↦
        abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
    rw [habs_eq]; linarith
  have hW_bd : ∀ u ∈ Ioc b₁ b₂, ∀ y ∈ S, |K₂ u y| ≤ noiseCexp2 α T κ *
      (Real.exp (-(32 * κ + 1) * |((x - y : ℤ) : ℝ)| / (N : ℝ)) +
        Real.exp (-(32 * κ + 1) * |((x - y : ℤ) : ℝ)| / (N : ℝ))) := fun u hu y _ ↦ by
    let r : ℝ := s₂ - u / (N : ℝ) ^ 2
    have hu_nn : 0 ≤ u / (N : ℝ) ^ 2 := div_nonneg (hb₁.trans_lt hu.1).le hN2_pos.le
    have hu_div : u / (N : ℝ) ^ 2 ≤ s₂ := by
      rw [div_le_iff₀ hN2_pos]; dsimp only [b₂] at hu; linarith [hu.2]
    have hr0 : 0 ≤ r := sub_nonneg.mpr hu_div
    have hrT : r ≤ T := by dsimp only [r]; linarith
    have hb2_eq : b₂ - u = (N : ℝ) ^ 2 * r := by dsimp only [b₂, r]; field_simp
    have hp := discreteHeatKernel_rescaled_le_exp hα (b := 32 * κ + 1) (by positivity)
      hr0 hrT hN (x - y)
    rw [← hb2_eq] at hp
    have habs_eq : |K₂ u y| = K₂ u y :=
      abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
    rw [habs_eq, noiseCexp2_def]
    refine hp.trans ?_
    have hexp_nn : 0 ≤ Real.exp (-(32 * κ + 1) * |((x - y : ℤ) : ℝ)| / (N : ℝ)) :=
      (Real.exp_pos _).le
    linarith [mul_nonneg
      (by positivity :
        0 ≤ 2 * Real.exp (α * (32 * κ + 1) ^ 2 * Real.cosh (32 * κ + 1) * T / 2)) hexp_nn]
  have hZ_bd_L := latticeBox_rpow16_bd hκ hC32 hZ_32 (L := L)
  obtain ⟨J, hJ_m, hJ_nn, hJ_int, hJ_jump, hJ_bd⟩ := exists_jump_envelope_exp_bound
    hN hT.le hCD hCxi hU hs₁₂ hs₁ hs₂T S K₂ hκ hC32 (noiseCexp2_nonneg α T κ)
    (by norm_num : (0 : ℝ) ≤ 2) x x hKsum_bd hW_bd hZ_32
  have hros := rosenthal32_of_jump
    hN hCxi hCE hU hb₁₂ hb₁ hb₂
    S K₂ K'₂ J (fun y _ u hu ↦ hK2_deriv y u hu) (fun y _ ↦ hK2'_cont y) hZ_bd_L
    hJ_m.aestronglyMeasurable (.of_forall hJ_nn) hJ_int hJ_jump
  refine ⟨hros.1, hros.2.trans ?_⟩
  let dt : ℝ := s₂ - s₁
  let Ex1 : ℝ := Real.exp ((2 * κ + 1) * |(x : ℝ)| / (N : ℝ))
  let Ex32 : ℝ := Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ))
  let H : ℝ → ℝ := fun r ↦ (s₂ - r + ((N : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ))
  have hH_cont : ContinuousOn H (Icc s₁ s₂) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl ?_
    have hr_le : r ≤ s₂ := hr.2
    have hinv : (0 : ℝ) < ((N : ℝ) ^ 2)⁻¹ := inv_pos.mpr hN2_pos
    linarith
  have hH_nn : ∀ r ∈ Icc s₁ s₂, 0 ≤ H r := fun r hr ↦ Real.rpow_nonneg (by
    have : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
    linarith [show 0 ≤ s₂ - r from sub_nonneg.mpr hr.2]) _
  have hH_int : ∫ r in s₁..s₂, H r ≤ 2 * dt ^ (1 / 2 : ℝ) :=
    integral_sub_add_rpow_neg_half_le hs₁₂ (inv_pos.mpr hN2_pos)
  have hCK_bd : ∀ r ∈ Icc s₁ s₂,
      ∑ y ∈ S, (N : ℝ) * (K₂ ((N : ℝ) ^ 2 * r) y) ^ 2 *
        Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) ≤
        (Cn * noiseCexp1 α T κ * Ex1) * H r := fun r hr ↦ by
    let sr : ℝ := s₂ - r
    have hsr0 : 0 ≤ sr := sub_nonneg.mpr hr.2
    have hsrT : sr ≤ T := by dsimp only [sr]; linarith [hr.1]
    have hts := (tsum_sq_discreteHeatKernel_rescaled_le hα (b := 2 * κ + 1)
      (by positivity) hsr0 hsrT hN x).2
    have hK_eq : ∀ y : ℤ, K₂ ((N : ℝ) ^ 2 * r) y =
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y) := fun y ↦ by
      dsimp only [K₂, b₂, sr]; congr 2; ring
    have hs_summ : Summable fun y : ℤ ↦ (N : ℝ) * (K₂ ((N : ℝ) ^ 2 * r) y) ^ 2 *
        Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := by
      have hbd := (summable_discreteHeatKernel_shift_mul_exp α ((N : ℝ) ^ 2 * sr) (2 * κ + 1)
        (by positivity) hN_pos x).mul_left (Cn * H r)
      have hsup_y := (tsum_sq_discreteHeatKernel_rescaled_le hα (b := 2 * κ + 1)
        (by positivity) hsr0 hsrT hN x).1
      refine Summable.of_nonneg_of_le (fun y ↦ by positivity) (fun y ↦ ?_) hbd
      rw [hK_eq y]
      have hp_nn := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * sr) (x - y)
      calc (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y)) ^ 2 *
            Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ))
          = ((N : ℝ) * DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y)) *
              (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * sr) (x - y) *
                Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ))) := by ring
        _ ≤ (Cn * H r) * _ := mul_le_mul_of_nonneg_right (hsup_y y)
            (mul_nonneg hp_nn (Real.exp_pos _).le)
    calc ∑ y ∈ S, (N : ℝ) * (K₂ ((N : ℝ) ^ 2 * r) y) ^ 2 *
            Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ))
        ≤ ∑' y : ℤ, (N : ℝ) * (K₂ ((N : ℝ) ^ 2 * r) y) ^ 2 *
            Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) :=
          hs_summ.sum_le_tsum S fun _ _ ↦ by positivity
      _ ≤ Cn * noiseCexp1 α T κ * H r * Ex1 := by
          dsimp only [Cn, H, Ex1]
          rw [noiseCexp1_def]
          simpa only [hK_eq] using hts
      _ = (Cn * noiseCexp1 α T κ * Ex1) * H r := by ring
  have hCcov_nn : 0 ≤ noiseCovConst lam C_E R := noiseCovConst_nonneg lam hCE R
  have hCn_nn : 0 ≤ Cn := by dsimp only [Cn]; positivity
  have hCe1_nn : 0 ≤ noiseCexp1 α T κ := noiseCexp1_nonneg α T κ
  have hCe2_nn : 0 ≤ noiseCexp2 α T κ := noiseCexp2_nonneg α T κ
  have hdt_nn : 0 ≤ dt := sub_nonneg.mpr hs₁₂
  have hEx1_nn : 0 ≤ Ex1 := by dsimp only [Ex1]; positivity
  have hV_bd := integral_V_pow16_le_of_weighted_kernel_bound hN hU hs₁₂ hs₁ hs₂T S K₂
    (fun y _ ↦ hK2_cont y) (κ := κ) (C_cov := noiseCovConst lam C_E R)
    (C_K := Cn * noiseCexp1 α T κ * Ex1) (I_H := 2 * dt ^ (1 / 2 : ℝ))
    hC32 hCcov_nn (by positivity) (by positivity)
    hH_cont hH_nn hH_int hCK_bd (fun u hu y _ ↦ hZ_32 u hu y)
  exact time_noise_part2_alg (DiscreteHeat.discreteRosenthalConst_pos 4).le
    hCcov_nn hCn_nn hCe1_nn hCe2_nn
    hC32 hCxi (noiseCSup_nonneg α hCD) (by positivity) hT.le
    (by positivity) hdt_nn (by linarith) hV_bd hJ_bd
    (exp_single_pow16 κ N x) (exp_32_double_le κ N x)

private lemma aesm_pathwiseKernelIntegral_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) ^ 2 * T)
    (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ)
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b)) :
    AEStronglyMeasurable (fun om ↦ DiscreteHeat.pathwiseKernelIntegral a b S K K'
      (fun t y ↦ microscopicHeatMartingale α Z' D' t y om -
        microscopicHeatMartingale α Z' D' a y om)) μ := by
  let M' := microscopicHeatMartingale α Z' D'
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := Icc_subset_Icc ha hb
  let Xn : ℕ → Ω → ℝ := fun n om ↦ DiscreteHeat.dyadicKernelSum a b n S K
    (fun t y ↦ M' t y om - M' a y om) (2 ^ n)
  have hXn_meas : ∀ n, AEStronglyMeasurable (Xn n) μ := fun n ↦ by
    rw [show Xn n = fun om ↦ ∑ j ∈ Finset.range (2 ^ n), ∑ y ∈ S,
        K (DiscreteHeat.dyadicGridPoint a b n j) y *
          ((M' (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y om - M' a y om) -
            (M' (DiscreteHeat.dyadicGridPoint a b n j) y om - M' a y om)) by
      ext om; simp [Xn, DiscreteHeat.dyadicKernelSum_def]]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦
      Finset.aestronglyMeasurable_fun_sum S fun y _ ↦ AEStronglyMeasurable.const_mul
        ((((hU.M'_sm _ (hIcc (DiscreteHeat.dyadicGridPoint_mem_Icc hab
              (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))) y).mono (𝒢.le _)).sub
            ((hU.M'_sm _ (hIcc ⟨le_rfl, hab⟩) y).mono (𝒢.le _))).sub
          (((hU.M'_sm _ (hIcc (DiscreteHeat.dyadicGridPoint_mem_Icc hab
              (Finset.mem_range.mp hj).le)) y).mono (𝒢.le _)).sub
            ((hU.M'_sm _ (hIcc ⟨le_rfl, hab⟩) y).mono (𝒢.le _)))).aestronglyMeasurable _
  exact aestronglyMeasurable_of_tendsto_ae atTop hXn_meas (.of_forall fun om ↦
    DiscreteHeat.tendsto_dyadicKernelSum_pathwiseKernelIntegral hab S hK hK'
      fun y _ ↦ (isCadlag_restrict_Icc hIcc (fun t ↦ M' t y om) (hU.M'_cad om y)).sub
        IsCadlag.const)

lemma duhamelNoiseTerm_time_lintegral_rpow32_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a₀ s₁ s₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀s₁ : a₀ ≤ s₁)
    (hs₁₂ : s₁ ≤ s₂) (hs₂T : s₂ ≤ T)
    {κ C_32 : ℝ} (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    (hZ_32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s₂), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    (hm_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s₂), ∀ y : ℤ,
        |microscopicHeatMartingale α Z' D' u y om -
          microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * a₀) y om| ≤
          Cω * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    let M' := microscopicHeatMartingale α Z' D'
    let a : ℝ := (N : ℝ) ^ 2 * a₀
    let b₁ : ℝ := (N : ℝ) ^ 2 * s₁
    let b₂ : ℝ := (N : ℝ) ^ 2 * s₂
    let Ctm : ℝ := 8 * α ^ (1 / 4 : ℝ) * (min 1 α) ^ (-(3 / 4 : ℝ))
    let Cn : ℝ := 2 * (min 1 α) ^ (-(1 / 2 : ℝ))
    let C_ros : ℝ := DiscreteHeat.discreteRosenthalConst 4
    let A_tm : ℝ := 2 ^ 32 *
      (C_ros * (16 : ℝ) ^ 16 *
          (noiseCovConst lam C_E R * 2 * Ctm * noiseCexp1 α T κ * (4 * T ^ (1 / 4 : ℝ))) ^ 16 *
          C_32 +
        C_ros * (16 : ℝ) ^ 16 *
          (noiseCovConst lam C_E R * Cn * noiseCexp1 α T κ * 2) ^ 16 * T ^ 4 * C_32)
    let B_tm : ℝ := 2 ^ 33 * (C_ros * C_xi ^ 32 * 2 ^ 32 * noiseCSup α C_D *
      (4 * (T + 1) * noiseCexp2 α T κ * C_32 * Real.exp (32 * κ)))
    ∫⁻ om, ENNReal.ofReal
      (|duhamelNoiseTerm α a b₂ x (M' · · om) -
        duhamelNoiseTerm α a b₁ x (M' · · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal
        ((A_tm * (s₂ - s₁) ^ 4 + B_tm * ((N : ℝ) ^ 13)⁻¹) *
          Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ))) := by
  intro M' a b₁ b₂ Ctm Cn C_ros A_tm B_tm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hab₁ : a ≤ b₁ := mul_le_mul_of_nonneg_left ha₀s₁ hN2_pos.le
  have hb₁₂ : b₁ ≤ b₂ := mul_le_mul_of_nonneg_left hs₁₂ hN2_pos.le
  have ha : 0 ≤ a := mul_nonneg hN2_pos.le ha₀
  have hb₂ : b₂ ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hs₂T hN2_pos.le
  have hIcc1 : Icc a b₁ ⊆ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    Icc_subset_Icc ha ((hb₁₂).trans hb₂)
  have hIcc2 : Icc b₁ b₂ ⊆ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    Icc_subset_Icc (ha.trans hab₁) hb₂
  let K₁ : ℝ → ℤ → ℝ := fun u y ↦
    DiscreteHeat.discreteHeatKernel α (b₁ - u) (x - y)
  let K₂ : ℝ → ℤ → ℝ := fun u y ↦
    DiscreteHeat.discreteHeatKernel α (b₂ - u) (x - y)
  let K'₁ : ℝ → ℤ → ℝ := fun u y ↦
    -((α / 2) * DiscreteHeat.discreteLaplacian
      (DiscreteHeat.discreteHeatKernel α (b₁ - u)) (x - y))
  let K'₂ : ℝ → ℤ → ℝ := fun u y ↦
    -((α / 2) * DiscreteHeat.discreteLaplacian
      (DiscreteHeat.discreteHeatKernel α (b₂ - u)) (x - y))
  let f₁ : ℕ → Ω → ℝ := fun L om ↦
    DiscreteHeat.pathwiseKernelIntegral a b₁ (DiscreteHeat.latticeBox L)
      (fun u y ↦ K₂ u y - K₁ u y) (fun u y ↦ K'₂ u y - K'₁ u y)
      (fun t y ↦ M' t y om - M' a y om)
  let f₂ : ℕ → Ω → ℝ := fun L om ↦
    DiscreteHeat.pathwiseKernelIntegral b₁ b₂ (DiscreteHeat.latticeBox L) K₂ K'₂
      (fun t y ↦ M' t y om - M' b₁ y om)
  let f : ℕ → Ω → ℝ := fun L om ↦ f₁ L om + f₂ L om
  let g : Ω → ℝ := fun om ↦
    duhamelNoiseTerm α a b₂ x (M' · · om) - duhamelNoiseTerm α a b₁ x (M' · · om)
  have h_eq_split : ∀ L om,
      f L om = DiscreteHeat.pathwiseKernelIntegral a b₂ (DiscreteHeat.latticeBox L) K₂ K'₂
          (M' · · om) -
        DiscreteHeat.pathwiseKernelIntegral a b₁ (DiscreteHeat.latticeBox L) K₁ K'₁
          (M' · · om) := fun L om ↦ by
    have h1 : f₁ L om = DiscreteHeat.pathwiseKernelIntegral a b₁ (DiscreteHeat.latticeBox L)
        (fun u y ↦ K₂ u y - K₁ u y) (fun u y ↦ K'₂ u y - K'₁ u y) (M' · · om) := by
      simp only [f₁, DiscreteHeat.pathwiseKernelIntegral_def, sub_sub_sub_cancel_right]
    have h2 : f₂ L om = DiscreteHeat.pathwiseKernelIntegral b₁ b₂ (DiscreteHeat.latticeBox L)
        K₂ K'₂ (M' · · om) := by
      simp only [f₂, DiscreteHeat.pathwiseKernelIntegral_def, sub_sub_sub_cancel_right]
    dsimp only [f]
    rw [h1, h2]
    symm
    refine pathwiseKernelIntegral_split_sub hab₁ hb₁₂
      (DiscreteHeat.latticeBox L) K₁ K'₁ K₂ K'₂ (M' · · om) ?_ ?_ ?_ ?_ ?_
    · intro y _
      have hcad : IsCadlag (fun t : Icc a b₁ ↦ M' t.1 y om - M' a y om) :=
        (isCadlag_restrict_Icc hIcc1 (fun t ↦ M' t y om) (hU.M'_cad om y)).sub IsCadlag.const
      exact (DiscreteHeat.intervalIntegrable_of_isCadlag hcad ⟨le_rfl, hab₁⟩
        ⟨hab₁, le_rfl⟩).continuousOn_mul
          (((backwardHeatKernel_hasDeriv (a := a) (τ := b₁) hα x y).2).mono
            (by rw [uIcc_of_le hab₁]))
    · intro y _
      have hcad : IsCadlag (fun t : Icc a b₁ ↦ M' t.1 y om - M' a y om) :=
        (isCadlag_restrict_Icc hIcc1 (fun t ↦ M' t y om) (hU.M'_cad om y)).sub IsCadlag.const
      exact (DiscreteHeat.intervalIntegrable_of_isCadlag hcad ⟨le_rfl, hab₁⟩
        ⟨hab₁, le_rfl⟩).continuousOn_mul
          (((backwardHeatKernel_hasDeriv (a := a) (τ := b₂) hα x y).2).mono
            (by rw [uIcc_of_le hab₁]; exact Icc_subset_Icc le_rfl hb₁₂))
    · intro y _
      have hcad : IsCadlag (fun t : Icc b₁ b₂ ↦ M' t.1 y om - M' b₁ y om) :=
        (isCadlag_restrict_Icc hIcc2 (fun t ↦ M' t y om) (hU.M'_cad om y)).sub IsCadlag.const
      exact (DiscreteHeat.intervalIntegrable_of_isCadlag hcad ⟨le_rfl, hb₁₂⟩
        ⟨hb₁₂, le_rfl⟩).continuousOn_mul
          (((backwardHeatKernel_hasDeriv (a := b₁) (τ := b₂) hα x y).2).mono
            (by rw [uIcc_of_le hb₁₂]))
    · intro y _
      exact (((backwardHeatKernel_hasDeriv (a := b₁) (τ := b₂) hα x y).2).mono
        (by rw [uIcc_of_le hb₁₂])).intervalIntegrable
    · intro y _
      exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb₁₂
        (fun u hu ↦ ((backwardHeatKernel_hasDeriv (a := b₁) (τ := b₂) hα x y).1 u
          hu).continuousWithinAt)
        (fun u hu ↦ (((backwardHeatKernel_hasDeriv (a := b₁) (τ := b₂) hα x y).1 u
          (Ioo_subset_Icc_self hu)).hasDerivAt
            (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt)
        (((backwardHeatKernel_hasDeriv (a := b₁) (τ := b₂) hα x y).2).mono
          (by rw [uIcc_of_le hb₁₂])).intervalIntegrable
  have hlim : ∀ᵐ om ∂μ, Tendsto (fun L : ℕ ↦ f L om) atTop (𝓝 (g om)) := by
    filter_upwards [hm_ae] with om ⟨Cω, β, hCω, hβ, hbd_om⟩
    have hcad2 : ∀ y : ℤ, IsCadlag (fun t : Icc a b₂ ↦ M' t.1 y om) := fun y ↦
      isCadlag_restrict_Icc (Icc_subset_Icc ha hb₂) (fun t ↦ M' t y om) (hU.M'_cad om y)
    have hcad1 : ∀ y : ℤ, IsCadlag (fun t : Icc a b₁ ↦ M' t.1 y om) := fun y ↦
      isCadlag_restrict_Icc hIcc1 (fun t ↦ M' t y om) (hU.M'_cad om y)
    have ht2 := pathwiseKernelIntegral_tendsto_duhamel_noise hα (hab₁.trans hb₁₂)
      hCω hβ hcad2 hbd_om x
    have ht1 := pathwiseKernelIntegral_tendsto_duhamel_noise hα hab₁ hCω hβ hcad1
      (fun u hu y ↦ hbd_om u ⟨hu.1, hu.2.trans hb₁₂⟩ y) x
    simp only [h_eq_split]
    exact ht2.sub ht1
  have hCcov_nn : 0 ≤ noiseCovConst lam C_E R := noiseCovConst_nonneg lam hCE R
  have hCtm_nn : 0 ≤ Ctm := by dsimp only [Ctm]; positivity
  have hCn_nn : 0 ≤ Cn := by dsimp only [Cn]; positivity
  have hCe1_nn : 0 ≤ noiseCexp1 α T κ := noiseCexp1_nonneg α T κ
  have hCe2_nn : 0 ≤ noiseCexp2 α T κ := noiseCexp2_nonneg α T κ
  have hCsup_nn : 0 ≤ noiseCSup α C_D := noiseCSup_nonneg α hCD
  have hCros_nn : 0 ≤ C_ros := (DiscreteHeat.discreteRosenthalConst_pos 4).le
  have hAtm_nn : 0 ≤ A_tm := by dsimp only [A_tm]; positivity
  have hBtm_nn : 0 ≤ B_tm := by dsimp only [B_tm]; positivity
  have hRHS_nn : 0 ≤ (A_tm * (s₂ - s₁) ^ 4 + B_tm * ((N : ℝ) ^ 13)⁻¹) *
      Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)) := by
    have hdt : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hs₁₂
    positivity
  have hL_bd : ∀ L : ℕ, Integrable (fun om ↦ |f L om| ^ 32) μ ∧
      ∫ om, |f L om| ^ 32 ∂μ ≤ (A_tm * (s₂ - s₁) ^ 4 + B_tm * ((N : ℝ) ^ 13)⁻¹) *
        Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)) := fun L ↦ by
    have hZ_1 : ∀ u ∈ Icc a b₁, ∀ z : ℤ,
        Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
        ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) :=
      fun u hu ↦ hZ_32 u ⟨hu.1, hu.2.trans hb₁₂⟩
    have hZ_2 : ∀ u ∈ Icc b₁ b₂, ∀ z : ℤ,
        Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
        ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) :=
      fun u hu ↦ hZ_32 u ⟨hab₁.trans hu.1, hu.2⟩
    have hp1 := duhamelNoise_time_part1_bd hα hT hN hCD hCxi hCE hU ha₀ ha₀s₁ hs₁₂ hs₂T
      hκ hC32 hZ_1 x L
    have hp2 := duhamelNoise_time_part2_bd hα hT hN hCD hCxi hCE hU (ha₀.trans ha₀s₁)
      hs₁₂ hs₂T hκ hC32 hZ_2 x L
    have hpt : ∀ om,
        |f L om| ^ 32 ≤ 2 ^ 32 * (|f₁ L om| ^ 32 + |f₂ L om| ^ 32) := fun om ↦ by
      have htri : |f L om| ≤ 2 * max |f₁ L om| |f₂ L om| := by
        dsimp only [f]
        calc |f₁ L om + f₂ L om| ≤ |f₁ L om| + |f₂ L om| := abs_add_le _ _
          _ ≤ 2 * max |f₁ L om| |f₂ L om| := by
            linarith [le_max_left |f₁ L om| |f₂ L om|, le_max_right |f₁ L om| |f₂ L om|]
      have hpow1 : |f L om| ^ 32 ≤ (2 * max |f₁ L om| |f₂ L om|) ^ 32 :=
        pow_le_pow_left₀ (abs_nonneg _) htri 32
      have hmax : (max |f₁ L om| |f₂ L om|) ^ 32 ≤ |f₁ L om| ^ 32 + |f₂ L om| ^ 32 := by
        rcases max_cases |f₁ L om| |f₂ L om| with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; linarith [pow_nonneg (abs_nonneg (f₂ L om)) 32]
        · rw [hm]; linarith [pow_nonneg (abs_nonneg (f₁ L om)) 32]
      calc |f L om| ^ 32 ≤ (2 * max |f₁ L om| |f₂ L om|) ^ 32 := hpow1
        _ = 2 ^ 32 * (max |f₁ L om| |f₂ L om|) ^ 32 := mul_pow _ _ 32
        _ ≤ 2 ^ 32 * (|f₁ L om| ^ 32 + |f₂ L om| ^ 32) :=
            mul_le_mul_of_nonneg_left hmax (by positivity)
    have hrhs_int : Integrable (fun om ↦ 2 ^ 32 * (|f₁ L om| ^ 32 + |f₂ L om| ^ 32)) μ :=
      (hp1.1.add hp2.1).const_mul _
    have hf1_m : AEStronglyMeasurable (f₁ L) μ :=
      aesm_pathwiseKernelIntegral_of_upgraded hU hab₁ ha (hb₁₂.trans hb₂)
        (DiscreteHeat.latticeBox L)
        (fun u y ↦ K₂ u y - K₁ u y) (fun u y ↦ K'₂ u y - K'₁ u y)
        (fun y _ u hu ↦
          (((backwardHeatKernel_hasDeriv (a := a) (τ := b₂) hα x y).1 u
              ⟨hu.1, hu.2.trans hb₁₂⟩).mono (Icc_subset_Icc le_rfl hb₁₂)).sub
            ((backwardHeatKernel_hasDeriv (a := a) (τ := b₁) hα x y).1 u hu))
        (fun y _ ↦
          (((backwardHeatKernel_hasDeriv (a := a) (τ := b₂) hα x y).2).mono
              (Icc_subset_Icc le_rfl hb₁₂)).sub
            ((backwardHeatKernel_hasDeriv (a := a) (τ := b₁) hα x y).2))
    have hf2_m : AEStronglyMeasurable (f₂ L) μ :=
      aesm_pathwiseKernelIntegral_of_upgraded hU hb₁₂ (ha.trans hab₁) hb₂
        (DiscreteHeat.latticeBox L) K₂ K'₂
        (fun y _ u hu ↦ (backwardHeatKernel_hasDeriv (a := b₁) (τ := b₂) hα x y).1 u hu)
        (fun y _ ↦ (backwardHeatKernel_hasDeriv (a := b₁) (τ := b₂) hα x y).2)
    have hlhs_m : AEStronglyMeasurable (fun om ↦ |f L om| ^ 32) μ :=
      (continuous_abs.pow 32).comp_aestronglyMeasurable (hf1_m.add hf2_m)
    have hlhs_int : Integrable (fun om ↦ |f L om| ^ 32) μ := by
      refine hrhs_int.mono hlhs_m (.of_forall fun om ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 32),
        Real.norm_of_nonneg (by positivity)]
      exact hpt om
    refine ⟨hlhs_int, (integral_mono hlhs_int hrhs_int hpt).trans ?_⟩
    rw [integral_const_mul, integral_add hp1.1 hp2.1]
    refine (mul_le_mul_of_nonneg_left (add_le_add hp1.2 hp2.2) (by positivity)).trans_eq ?_
    dsimp only [A_tm, B_tm]; ring
  exact lintegral_rpow32_le_of_tendsto_ae hRHS_nn (fun L ↦ (hL_bd L).1)
    (fun L ↦ (hL_bd L).2) hlim

end DuhamelNoiseIncrements

end ProbabilityTheory.MicroscopicLimit
