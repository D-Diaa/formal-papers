module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.FieldIncrements
public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.MartingaleBridge

/-!
# Positive-Time Initial Bounds and Near-Stationary Spatial $L^{32}$ Estimates

Proves positive-time $L^{32}$ spatial and temporal increment bounds for `duhamelInitTerm`
(`duhamelInitTerm_space_lintegral_rpow32_of_pos`,
`duhamelInitTerm_time_lintegral_rpow32_of_pos`), establishes measurability and algebraic
Duhamel-decomposition helpers, and combines the initial, drift, and noise Duhamel estimates into
a uniform-in-`N` $L^{32}$ spatial increment bound on `[0, T]` for near-stationary microscopic SHE
fields (`nearStationary_space_rpow32`).
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib.ProbabilityTheory.MicroscopicLimit
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section PositiveTimeInitBounds

lemma duhamelInitTerm_space_lintegral_rpow32_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a₀ rMin s κ C_32 : ℝ} (ha₀ : 0 ≤ a₀) (hrMin : 0 < rMin)
    (hs_lo : a₀ + rMin ≤ s) (hs_hi : s ≤ T) (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    (hZ_32 : ∀ z : ℤ, Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * a₀) z om| ^ 32) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * a₀) z om| ^ 32 ∂μ ≤
        C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (x x' : ℤ) :
    let a : ℝ := (N : ℝ) ^ 2 * a₀
    let b : ℝ := (N : ℝ) ^ 2 * s
    let Csp : ℝ := 4 * (min 1 α) ^ (-(3 / 4 : ℝ))
    let Cexp5 : ℝ := 2 * Real.exp (α * (5 * κ + 2) ^ 2 * Real.cosh (5 * κ + 2) * T / 2)
    let C_l1 : ℝ := (19 + 2 * Cexp5) * Csp ^ (5 / 8 : ℝ) +
      2 * Cexp5 * (T + 1) ^ (15 / 32 : ℝ)
    let A_init : ℝ := (2 * C_l1 * rMin ^ (-(15 / 32 : ℝ))) ^ 32 * C_32
    ∫⁻ om, ENNReal.ofReal
      (|duhamelInitTerm α a b x' (Z' a · om) -
        duhamelInitTerm α a b x (Z' a · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal
        (A_init * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
          (Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)))) := by
  intro a b Csp Cexp5 C_l1 A_init
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTN_nn : 0 ≤ (N : ℝ) ^ 2 * T := mul_nonneg (sq_nonneg _) hT.le
  have ha_mem : a ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) ha₀,
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)⟩
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hZa_m : ∀ z : ℤ, Measurable (Z' a z) := fun z ↦
    (hU.Z'_sm a ha_mem z).measurable.mono (𝒢.le a) le_rfl
  let r : ℝ := s - a₀
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hrT : r ≤ T := by dsimp only [r]; linarith
  have hl1 := tsum_discreteHeatKernel_sub_space_rescaled_l1 hα hκ hr0 hrT hN x x'
  let dX : ℝ := |(x' : ℝ) - (x : ℝ)| / (N : ℝ)
  let E_hi : ℝ := Real.exp ((5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
    Real.exp ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ))
  let W : ℤ → ℝ := fun y ↦
    |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) -
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)| *
      Real.exp (κ * |(y : ℝ)| / (N : ℝ))
  let G : ℤ → Ω → ℝ := fun y om ↦ Real.exp (-κ * |(y : ℝ)| / (N : ℝ)) * Z' a y om
  have hG_m : ∀ y : ℤ, Measurable (G y) := fun y ↦ measurable_const.mul (hZa_m y)
  have hW_nn : ∀ y : ℤ, 0 ≤ W y := fun y ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hCsp_nn : 0 ≤ Csp := by dsimp only [Csp]; positivity
  have hCexp5_nn : 0 ≤ Cexp5 := by dsimp only [Cexp5]; positivity
  have hCl1_nn : 0 ≤ C_l1 := by dsimp only [C_l1]; positivity
  let M_W : ℝ := C_l1 * rMin ^ (-(15 / 32 : ℝ)) * dX ^ (1 / 4 : ℝ) * E_hi
  have hMW_nn : 0 ≤ M_W := by
    have : 0 ≤ dX := by dsimp only [dX]; positivity
    have : 0 ≤ E_hi := by dsimp only [E_hi]; positivity
    dsimp only [M_W]; positivity
  have hW_tsum : ∑' y : ℤ, W y ≤ M_W := by
    refine hl1.2.trans ?_
    have hpow : (r + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ)) ≤ rMin ^ (-(15 / 32 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hrMin (by
        have hinv : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
        dsimp only [r]; linarith) (by norm_num)
    have h1 : 0 ≤ C_l1 * dX ^ (1 / 4 : ℝ) := by
      have : 0 ≤ dX := by dsimp only [dX]; positivity
      positivity
    have h2 : 0 ≤ E_hi := by dsimp only [E_hi]; positivity
    calc C_l1 * dX ^ (1 / 4 : ℝ) * (r + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ)) * E_hi
        ≤ C_l1 * dX ^ (1 / 4 : ℝ) * rMin ^ (-(15 / 32 : ℝ)) * E_hi := by gcongr
      _ = M_W := by dsimp only [M_W]; ring
  have hW_sum : (∑' y : ℤ, ENNReal.ofReal (W y)) ≤ ENNReal.ofReal M_W :=
    (ennreal_ofReal_tsum_le hW_nn hl1.1).trans (ENNReal.ofReal_le_ofReal hW_tsum)
  have hG_bd :
      ∀ y : ℤ, ∫⁻ om, ENNReal.ofReal (|G y om| ^ 32) ∂μ ≤ ENNReal.ofReal C_32 :=
    fun y ↦ by
      have hz := hZ_32 y
      have hrew : (fun om ↦ |G y om| ^ 32) = fun om ↦
          Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) * |Z' a y om| ^ 32 := by
        ext om; dsimp only [G]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have hint_G : Integrable (fun om ↦ |G y om| ^ 32) μ := by
        rw [hrew]; exact hz.1.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_G (.of_forall fun _ ↦ by positivity), hrew,
        integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcan : Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) *
          Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) * ∫ om, |Z' a y om| ^ 32 ∂μ
          ≤ Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) *
              (C_32 * Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hz.2 (Real.exp_pos _).le
        _ = C_32 * (Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) *
              Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))) := by ring
        _ = C_32 := by rw [hcan, mul_one]
  have hG_sum :
      (∑' y : ℤ, ENNReal.ofReal (W y) * ∫⁻ om, ENNReal.ofReal (|G y om| ^ 32) ∂μ) ≤
      ENNReal.ofReal (M_W * C_32) := by
    calc _ ≤ ∑' y : ℤ, ENNReal.ofReal (W y) * ENNReal.ofReal C_32 :=
          tsum_le_tsum fun y ↦ mul_le_mul_of_nonneg_left (hG_bd y) zero_le
      _ = (∑' y : ℤ, ENNReal.ofReal (W y)) * ENNReal.ofReal C_32 := ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal M_W * ENNReal.ofReal C_32 := by gcongr
      _ = ENNReal.ofReal (M_W * C_32) := (ENNReal.ofReal_mul hMW_nn).symm
  have hlin := lintegral_rpow32_tsum_count_le hMW_nn (mul_nonneg hMW_nn hC32) W G hG_m hW_sum hG_sum
  have hae_pt : ∀ᵐ om ∂μ,
      ENNReal.ofReal
          (|duhamelInitTerm α a b x' (Z' a · om) -
            duhamelInitTerm α a b x (Z' a · om)| ^ 32) ≤
        (∑' y : ℤ, ENNReal.ofReal (W y) * ENNReal.ofReal |G y om|) ^ (32 : ℝ) := by
    filter_upwards [hZ_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩
    have hba_eq : b - a = (N : ℝ) ^ 2 * r := by dsimp only [a, b, r]; ring
    have hsum_z : ∀ z : ℤ, Summable fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α (b - a) (z - y) * Z' a y om := fun z ↦ by
      have hbase : Summable fun y : ℤ ↦
          DiscreteHeat.discreteHeatKernel α (b - a) (z - y) * Real.exp (β * |(y : ℝ)|) := by
        refine (summable_discreteHeatKernel_sub_exp (α := α) (τ := b - a)
          (mul_nonneg hN_pos.le hβ) hN_pos z).congr fun y ↦ ?_
        congr 2; rw [mul_assoc]; exact mul_div_cancel_left₀ _ hN_pos.ne'
      refine Summable.of_norm_bounded (hbase.mul_left Cω) fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      calc DiscreteHeat.discreteHeatKernel α (b - a) (z - y) * |Z' a y om|
          ≤ DiscreteHeat.discreteHeatKernel α (b - a) (z - y) *
              (Cω * Real.exp (β * |(y : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (hZ a ha_mem y)
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        _ = _ := by ring
    have heq_y : duhamelInitTerm α a b x' (Z' a · om) -
        duhamelInitTerm α a b x (Z' a · om) =
        ∑' y : ℤ, (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) * Z' a y om := by
      simp only [duhamelInitTerm_def]
      rw [← (hsum_z x').tsum_sub (hsum_z x), hba_eq]
      exact tsum_congr fun y ↦ by ring
    have hWG : ∀ y : ℤ, W y * |G y om| =
        |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)| * |Z' a y om| :=
      fun y ↦ by
        dsimp only [W, G]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, ← mul_assoc (Real.exp _),
          ← Real.exp_add,
          show κ * |(y : ℝ)| / (N : ℝ) + -κ * |(y : ℝ)| / (N : ℝ) = 0 by ring,
          Real.exp_zero, one_mul]
    have hsum_WG : Summable fun y : ℤ ↦ W y * |G y om| := by
      have hsub : ∀ z : ℤ, Summable fun y : ℤ ↦
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (z - y) * |Z' a y om| :=
        fun z ↦ by
          rw [← hba_eq]
          exact (hsum_z z).abs.congr fun y ↦ by
            rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hW_nn y) (abs_nonneg _))
        (fun y ↦ ?_) ((hsub x').add (hsub x))
      rw [hWG y]
      have hle : |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)| ≤
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) +
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) := by
        have hp2 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * r) (x' - y)
        have hp1 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * r) (x - y)
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_eq (by ring)
    have hnorm : Summable fun y : ℤ ↦
        ‖(DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) * Z' a y om‖ := by
      refine hsum_WG.congr fun y ↦ ?_
      rw [hWG y, Real.norm_eq_abs, abs_mul]
    have habs_le : |duhamelInitTerm α a b x' (Z' a · om) -
          duhamelInitTerm α a b x (Z' a · om)| ≤ ∑' y : ℤ, W y * |G y om| := by
      rw [heq_y, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hnorm).trans_eq (tsum_congr fun y ↦ ?_)
      rw [hWG y, Real.norm_eq_abs, abs_mul]
    have h1 : ENNReal.ofReal |duhamelInitTerm α a b x' (Z' a · om) -
          duhamelInitTerm α a b x (Z' a · om)| ≤
        ∑' y : ℤ, ENNReal.ofReal (W y) * ENNReal.ofReal |G y om| := by
      refine (ENNReal.ofReal_le_ofReal habs_le).trans ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg (hW_nn y) (abs_nonneg _)) hsum_WG]
      exact le_of_eq (tsum_congr fun y ↦ ENNReal.ofReal_mul (hW_nn y))
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 32)
    rwa [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 32),
      show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  refine (lintegral_mono_ae hae_pt).trans (hlin.trans (ENNReal.ofReal_le_ofReal ?_))
  have hE32 : E_hi ^ 32 ≤ (2 : ℝ) ^ 32 *
      (Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))) := by
    let u₁ : ℝ := Real.exp ((5 * κ + 2) * |(x' : ℝ)| / (N : ℝ))
    let u₂ : ℝ := Real.exp ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ))
    have hu1 : u₁ ^ 32 = Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) := by
      dsimp only [u₁]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hu2 : u₂ ^ 32 = Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) := by
      dsimp only [u₂]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hle : u₁ + u₂ ≤ 2 * max u₁ u₂ := by
      have := le_max_left u₁ u₂; have := le_max_right u₁ u₂; linarith
    have hmax : (max u₁ u₂) ^ 32 ≤ u₁ ^ 32 + u₂ ^ 32 := by
      rcases le_total u₁ u₂ with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (Real.exp_pos ((5 * κ + 2) * |(x' : ℝ)| /
          (N : ℝ))).le 32]
      · rw [max_eq_left h]; linarith [pow_nonneg (Real.exp_pos ((5 * κ + 2) * |(x : ℝ)| /
          (N : ℝ))).le 32]
    calc (u₁ + u₂) ^ 32 ≤ (2 * max u₁ u₂) ^ 32 :=
          pow_le_pow_left₀ (by positivity) hle 32
      _ = (2 : ℝ) ^ 32 * (max u₁ u₂) ^ 32 := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ 32 * (u₁ ^ 32 + u₂ ^ 32) := by gcongr
      _ = _ := by rw [hu1, hu2]
  have hdX8 : (dX ^ (1 / 4 : ℝ)) ^ 32 = dX ^ 8 := by
    have hdX_nn : 0 ≤ dX := by dsimp only [dX]; positivity
    rw [← Real.rpow_natCast (dX ^ (1 / 4 : ℝ)), ← Real.rpow_mul hdX_nn,
      show (1 / 4 : ℝ) * ((32 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hMW_pow : M_W ^ 32 = (C_l1 * rMin ^ (-(15 / 32 : ℝ))) ^ 32 *
      (dX ^ (1 / 4 : ℝ)) ^ 32 * E_hi ^ 32 := by
    dsimp only [M_W]
    rw [mul_pow, mul_pow]
  have h_alg : ∀ (X D E C : ℝ), X ^ 32 * D * ((2 : ℝ) ^ 32 * E) * C =
      ((2 * X) ^ 32 * C) * D * E := fun X D E C ↦ by rw [mul_pow]; ring
  calc M_W ^ 31 * (M_W * C_32) = M_W ^ 32 * C_32 := by rw [← mul_assoc, ← pow_succ]
    _ = (C_l1 * rMin ^ (-(15 / 32 : ℝ))) ^ 32 * (dX ^ (1 / 4 : ℝ)) ^ 32 * E_hi ^ 32 * C_32 := by
        rw [hMW_pow]
    _ ≤ (C_l1 * rMin ^ (-(15 / 32 : ℝ))) ^ 32 * dX ^ 8 *
          ((2 : ℝ) ^ 32 * (Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)))) * C_32 := by
        rw [hdX8]
        have : 0 ≤ dX ^ 8 := by dsimp only [dX]; positivity
        gcongr
    _ = A_init * dX ^ 8 * (Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) +
          Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))) := by
        simpa only [A_init, ← mul_assoc 2 C_l1] using
          h_alg (C_l1 * rMin ^ (-(15 / 32 : ℝ))) (dX ^ 8)
            (Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) +
              Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))) C_32

end PositiveTimeInitBounds

section AlgebraicHelpers

lemma lintegral_rpow32_add2_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ : Ω → ℝ} (hf₁ : AEMeasurable f₁ μ) (hf₂ : AEMeasurable f₂ μ)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : ∫⁻ om, ENNReal.ofReal (|f₁ om| ^ 32) ∂μ ≤ ENNReal.ofReal C₁)
    (h2 : ∫⁻ om, ENNReal.ofReal (|f₂ om| ^ 32) ∂μ ≤ ENNReal.ofReal C₂) :
    ∫⁻ om, ENNReal.ofReal (|f₁ om + f₂ om| ^ 32) ∂μ ≤
      ENNReal.ofReal (2 ^ 32 * (C₁ + C₂)) := by
  have hm₁ : AEMeasurable (fun om ↦ ENNReal.ofReal (|f₁ om| ^ 32)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_abs.measurable.comp_aemeasurable hf₁).pow_const 32)
  have hm₂ : AEMeasurable (fun om ↦ ENNReal.ofReal (|f₂ om| ^ 32)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_abs.measurable.comp_aemeasurable hf₂).pow_const 32)
  have hpt : ∀ om, ENNReal.ofReal (|f₁ om + f₂ om| ^ 32) ≤
      ENNReal.ofReal (2 ^ 32) *
        (ENNReal.ofReal (|f₁ om| ^ 32) + ENNReal.ofReal (|f₂ om| ^ 32)) := fun om ↦ by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri : |f₁ om + f₂ om| ≤ 2 * max |f₁ om| |f₂ om| := by
      have := abs_add_le (f₁ om) (f₂ om)
      have := le_max_left |f₁ om| |f₂ om|
      have := le_max_right |f₁ om| |f₂ om|
      linarith
    have hmax : (max |f₁ om| |f₂ om|) ^ 32 ≤ |f₁ om| ^ 32 + |f₂ om| ^ 32 := by
      rcases le_total |f₁ om| |f₂ om| with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg (f₁ om)) 32]
      · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg (f₂ om)) 32]
    calc |f₁ om + f₂ om| ^ 32 ≤ (2 * max |f₁ om| |f₂ om|) ^ 32 :=
          pow_le_pow_left₀ (abs_nonneg _) htri 32
      _ = 2 ^ 32 * (max |f₁ om| |f₂ om|) ^ 32 := by rw [mul_pow]
      _ ≤ 2 ^ 32 * (|f₁ om| ^ 32 + |f₂ om| ^ 32) := by gcongr
  calc ∫⁻ om, ENNReal.ofReal (|f₁ om + f₂ om| ^ 32) ∂μ
      ≤ ∫⁻ om, ENNReal.ofReal (2 ^ 32) *
          (ENNReal.ofReal (|f₁ om| ^ 32) + ENNReal.ofReal (|f₂ om| ^ 32)) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ 32) *
          ((∫⁻ om, ENNReal.ofReal (|f₁ om| ^ 32) ∂μ) +
            ∫⁻ om, ENNReal.ofReal (|f₂ om| ^ 32) ∂μ) := by
        have hsum_m : AEMeasurable
            (fun om ↦ ENNReal.ofReal (|f₁ om| ^ 32) + ENNReal.ofReal (|f₂ om| ^ 32)) μ :=
          hm₁.add hm₂
        rw [lintegral_const_mul'' _ hsum_m]
        congr 1
        exact lintegral_add_left' hm₁ _
    _ ≤ ENNReal.ofReal (2 ^ 32) * (ENNReal.ofReal C₁ + ENNReal.ofReal C₂) := by gcongr
    _ = ENNReal.ofReal (2 ^ 32 * (C₁ + C₂)) := by
        rw [← ENNReal.ofReal_add hC₁ hC₂, ← ENNReal.ofReal_mul (by positivity)]

lemma lintegral_rpow32_add3_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ : Ω → ℝ} (hf₁ : AEMeasurable f₁ μ) (hf₂ : AEMeasurable f₂ μ)
    (hf₃ : AEMeasurable f₃ μ) {C₁ C₂ C₃ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃)
    (h1 : ∫⁻ om, ENNReal.ofReal (|f₁ om| ^ 32) ∂μ ≤ ENNReal.ofReal C₁)
    (h2 : ∫⁻ om, ENNReal.ofReal (|f₂ om| ^ 32) ∂μ ≤ ENNReal.ofReal C₂)
    (h3 : ∫⁻ om, ENNReal.ofReal (|f₃ om| ^ 32) ∂μ ≤ ENNReal.ofReal C₃) :
    ∫⁻ om, ENNReal.ofReal (|f₁ om + f₂ om + f₃ om| ^ 32) ∂μ ≤
      ENNReal.ofReal (4 ^ 32 * (C₁ + C₂ + C₃)) := by
  have h12 := lintegral_rpow32_add2_le hf₁ hf₂ hC₁ hC₂ h1 h2
  have h123 := lintegral_rpow32_add2_le (hf₁.add hf₂) hf₃ (by positivity) hC₃ h12 h3
  refine h123.trans (ENNReal.ofReal_le_ofReal ?_)
  have h4 : (4 : ℝ) ^ 32 = 2 ^ 32 * 2 ^ 32 := by norm_num
  have hnn : 0 ≤ C₃ := hC₃
  nlinarith

lemma integral_sq_le_of_integral_pow32 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ)
    (hf32 : Integrable (fun om ↦ |f om| ^ 32) μ) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∫ om, |f om| ^ 32 ∂μ ≤ B) :
    Integrable (fun om ↦ |f om| ^ 2) μ ∧ ∫ om, |f om| ^ 2 ∂μ ≤ B ^ (1 / 16 : ℝ) := by
  have hf2_int : Integrable (fun om ↦ |f om| ^ 2) μ := by
    refine ((integrable_const (1 : ℝ)).add hf32).mono
      (((continuous_abs.measurable.comp_aemeasurable hf).pow_const 2).aestronglyMeasurable)
      (.of_forall fun om ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (add_nonneg zero_le_one (by positivity))]
    rcases le_or_gt |f om| 1 with h | h
    · exact le_add_of_le_of_nonneg (pow_le_one₀ (abs_nonneg _) h) (by positivity)
    · have hp : |f om| ^ 2 ≤ |f om| ^ 32 := pow_le_pow_right₀ h.le (by omega)
      linarith
  refine ⟨hf2_int, ?_⟩
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · rw [Real.zero_rpow (by norm_num)]
    have heq0 : ∫ om, |f om| ^ 32 ∂μ = 0 :=
      le_antisymm hbd (integral_nonneg fun _ ↦ by positivity)
    have hae0 : (fun om ↦ |f om| ^ 32) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hf32).mp heq0
    have hae2 : (fun om ↦ |f om| ^ 2) =ᵐ[μ] 0 := hae0.mono fun om hom ↦ by
      simp only [Pi.zero_apply] at hom ⊢
      have hab : |f om| = 0 := by
        by_contra h0
        have hpos : 0 < |f om| ^ 32 := pow_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) 32
        linarith
      simp [hab]
    rw [integral_congr_ae hae2]; simp
  · set r : ℝ := B ^ (1 / 16 : ℝ)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hB_pos _
    have hr16 : r ^ 16 = B := by
      dsimp only [r]
      rw [← Real.rpow_natCast (B ^ (1 / 16 : ℝ)), ← Real.rpow_mul hB_pos.le,
        show (1 / 16 : ℝ) * ((16 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hyoung : ∀ u : ℝ, 0 ≤ u → u ≤ (15 + u ^ 16) / 16 := fun u hu ↦ by
      have hterm : ∀ k ∈ Finset.range 16, 0 ≤ (u - 1) * (u ^ k - 1) := fun k _ ↦ by
        rcases le_or_gt 1 u with h1 | h1
        · exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (one_le_pow₀ h1))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1.le)
            (sub_nonpos.mpr (pow_le_one₀ hu h1.le))
      have hsum : 0 ≤ (u - 1) * ∑ k ∈ Finset.range 16, (u ^ k - 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_nonneg hterm
      have hgeom : (u - 1) * ∑ k ∈ Finset.range 16, (u ^ k - 1) = u ^ 16 - 16 * u + 15 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          mul_sub, mul_comm (u - 1) (∑ k ∈ Finset.range 16, u ^ k), geom_sum_mul]
        ring
      linarith
    have hpt : ∀ om, |f om| ^ 2 ≤ (15 / 16) * r + (r / (16 * B)) * |f om| ^ 32 := fun om ↦ by
      have hu := hyoung (|f om| ^ 2 / r) (by positivity)
      have hpow : (|f om| ^ 2 / r) ^ 16 = |f om| ^ 32 / B := by
        rw [div_pow, ← pow_mul, hr16]
      rw [hpow] at hu
      have hmul := mul_le_mul_of_nonneg_left hu hr_pos.le
      have hl : r * (|f om| ^ 2 / r) = |f om| ^ 2 := mul_div_cancel₀ _ hr_pos.ne'
      rw [hl] at hmul
      refine hmul.trans_eq ?_
      field_simp [hB_pos.ne']
    have hint_rhs : Integrable (fun om ↦ (15 / 16) * r + (r / (16 * B)) * |f om| ^ 32) μ :=
      (integrable_const _).add (hf32.const_mul _)
    calc ∫ om, |f om| ^ 2 ∂μ
        ≤ ∫ om, ((15 / 16) * r + (r / (16 * B)) * |f om| ^ 32) ∂μ :=
          integral_mono hf2_int hint_rhs hpt
      _ = (15 / 16) * r + (r / (16 * B)) * ∫ om, |f om| ^ 32 ∂μ := by
          rw [integral_add (integrable_const _) (hf32.const_mul _),
            integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
            integral_const_mul]
      _ ≤ (15 / 16) * r + (r / (16 * B)) * B := by gcongr
      _ = r := by field_simp [hB_pos.ne']; ring

end AlgebraicHelpers

section PositiveTimeInitBoundsMore

lemma duhamelInitTerm_time_lintegral_rpow32_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a₀ rMin s₁ s₂ κ C_32 : ℝ} (ha₀ : 0 ≤ a₀) (hrMin : 0 < rMin)
    (hs1 : a₀ + rMin ≤ s₁) (hs12 : s₁ ≤ s₂) (hs2T : s₂ ≤ T)
    (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    (hZ_32 : ∀ z : ℤ, Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * a₀) z om| ^ 32) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * a₀) z om| ^ 32 ∂μ ≤
        C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    let a : ℝ := (N : ℝ) ^ 2 * a₀
    let b₁ : ℝ := (N : ℝ) ^ 2 * s₁
    let b₂ : ℝ := (N : ℝ) ^ 2 * s₂
    let Ctm : ℝ := 8 * α ^ (1 / 4 : ℝ) * (min 1 α) ^ (-(3 / 4 : ℝ))
    let Cexp5 : ℝ := 2 * Real.exp (α * (5 * κ + 2) ^ 2 * Real.cosh (5 * κ + 2) * T / 2)
    let C_l1 : ℝ := (19 + 2 * Cexp5) * Ctm ^ (5 / 8 : ℝ) * (max T 1) ^ (1 / 32 : ℝ)
    let A_init : ℝ := (C_l1 * rMin ^ (-(15 / 32 : ℝ))) ^ 32 * C_32
    ∫⁻ om, ENNReal.ofReal
      (|duhamelInitTerm α a b₂ x (Z' a · om) -
        duhamelInitTerm α a b₁ x (Z' a · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal
        (A_init * (s₂ - s₁) ^ 4 * Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))) := by
  intro a b₁ b₂ Ctm Cexp5 C_l1 A_init
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTN_nn : 0 ≤ (N : ℝ) ^ 2 * T := mul_nonneg (sq_nonneg _) hT.le
  have ha_mem : a ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) ha₀,
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)⟩
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hZa_m : ∀ z : ℤ, Measurable (Z' a z) := fun z ↦
    (hU.Z'_sm a ha_mem z).measurable.mono (𝒢.le a) le_rfl
  let r₁ : ℝ := s₁ - a₀
  let r₂ : ℝ := s₂ - a₀
  have hr1 : 0 ≤ r₁ := by dsimp only [r₁]; linarith
  have hr12 : r₁ ≤ r₂ := by dsimp only [r₁, r₂]; linarith
  have hr2 : r₂ ≤ T := by dsimp only [r₂]; linarith
  have hl1 := tsum_discreteHeatKernel_sub_time_rescaled_l1 hα hκ hr1 hr12 hr2 hN x
  let dt : ℝ := s₂ - s₁
  have hdt_eq : r₂ - r₁ = dt := by dsimp only [r₁, r₂, dt]; ring
  let E_hi : ℝ := Real.exp ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ))
  let W : ℤ → ℝ := fun y ↦
    |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) -
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y)| *
      Real.exp (κ * |(y : ℝ)| / (N : ℝ))
  let G : ℤ → Ω → ℝ := fun y om ↦ Real.exp (-κ * |(y : ℝ)| / (N : ℝ)) * Z' a y om
  have hG_m : ∀ y : ℤ, Measurable (G y) := fun y ↦ measurable_const.mul (hZa_m y)
  have hW_nn : ∀ y : ℤ, 0 ≤ W y := fun y ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hCtm_nn : 0 ≤ Ctm := by dsimp only [Ctm]; positivity
  have hCexp5_nn : 0 ≤ Cexp5 := by dsimp only [Cexp5]; positivity
  have hCl1_nn : 0 ≤ C_l1 := by dsimp only [C_l1]; positivity
  let M_W : ℝ := C_l1 * rMin ^ (-(15 / 32 : ℝ)) * dt ^ (1 / 8 : ℝ) * E_hi
  have hMW_nn : 0 ≤ M_W := by
    have : 0 ≤ dt := by dsimp only [dt]; linarith
    have : 0 ≤ E_hi := by dsimp only [E_hi]; positivity
    dsimp only [M_W]; positivity
  have hW_tsum : ∑' y : ℤ, W y ≤ M_W := by
    refine hl1.2.trans ?_
    have hpow : (r₁ + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ)) ≤ rMin ^ (-(15 / 32 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hrMin (by
        have hinv : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
        dsimp only [r₁]; linarith) (by norm_num)
    have h1 : 0 ≤ C_l1 * dt ^ (1 / 8 : ℝ) := by
      have : 0 ≤ dt := by dsimp only [dt]; linarith
      positivity
    have h2 : 0 ≤ E_hi := by dsimp only [E_hi]; positivity
    rw [hdt_eq]
    calc C_l1 * dt ^ (1 / 8 : ℝ) * (r₁ + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ)) * E_hi
        ≤ C_l1 * dt ^ (1 / 8 : ℝ) * rMin ^ (-(15 / 32 : ℝ)) * E_hi := by gcongr
      _ = M_W := by dsimp only [M_W]; ring
  have hW_sum : (∑' y : ℤ, ENNReal.ofReal (W y)) ≤ ENNReal.ofReal M_W :=
    (ennreal_ofReal_tsum_le hW_nn hl1.1).trans (ENNReal.ofReal_le_ofReal hW_tsum)
  have hG_bd :
      ∀ y : ℤ, ∫⁻ om, ENNReal.ofReal (|G y om| ^ 32) ∂μ ≤ ENNReal.ofReal C_32 :=
    fun y ↦ by
      have hz := hZ_32 y
      have hrew : (fun om ↦ |G y om| ^ 32) = fun om ↦
          Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) * |Z' a y om| ^ 32 := by
        ext om; dsimp only [G]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have hint_G : Integrable (fun om ↦ |G y om| ^ 32) μ := by
        rw [hrew]; exact hz.1.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_G (.of_forall fun _ ↦ by positivity), hrew,
        integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcan : Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) *
          Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) * ∫ om, |Z' a y om| ^ 32 ∂μ
          ≤ Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) *
              (C_32 * Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hz.2 (Real.exp_pos _).le
        _ = C_32 * (Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) *
              Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))) := by ring
        _ = C_32 := by rw [hcan, mul_one]
  have hG_sum :
      (∑' y : ℤ, ENNReal.ofReal (W y) * ∫⁻ om, ENNReal.ofReal (|G y om| ^ 32) ∂μ) ≤
      ENNReal.ofReal (M_W * C_32) := by
    calc _ ≤ ∑' y : ℤ, ENNReal.ofReal (W y) * ENNReal.ofReal C_32 :=
          tsum_le_tsum fun y ↦ mul_le_mul_of_nonneg_left (hG_bd y) zero_le
      _ = (∑' y : ℤ, ENNReal.ofReal (W y)) * ENNReal.ofReal C_32 := ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal M_W * ENNReal.ofReal C_32 := by gcongr
      _ = ENNReal.ofReal (M_W * C_32) := (ENNReal.ofReal_mul hMW_nn).symm
  have hlin := lintegral_rpow32_tsum_count_le hMW_nn (mul_nonneg hMW_nn hC32) W G hG_m hW_sum hG_sum
  have hae_pt : ∀ᵐ om ∂μ,
      ENNReal.ofReal
          (|duhamelInitTerm α a b₂ x (Z' a · om) -
            duhamelInitTerm α a b₁ x (Z' a · om)| ^ 32) ≤
        (∑' y : ℤ, ENNReal.ofReal (W y) * ENNReal.ofReal |G y om|) ^ (32 : ℝ) := by
    filter_upwards [hZ_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩
    have hba1 : b₁ - a = (N : ℝ) ^ 2 * r₁ := by dsimp only [a, b₁, r₁]; ring
    have hba2 : b₂ - a = (N : ℝ) ^ 2 * r₂ := by dsimp only [a, b₂, r₂]; ring
    have hsum_r : ∀ r : ℝ, Summable fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' a y om := fun r ↦ by
      have hbase : Summable fun y : ℤ ↦
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
            Real.exp (β * |(y : ℝ)|) := by
        refine (summable_discreteHeatKernel_sub_exp (α := α) (τ := (N : ℝ) ^ 2 * r)
          (mul_nonneg hN_pos.le hβ) hN_pos x).congr fun y ↦ ?_
        congr 2; rw [mul_assoc]; exact mul_div_cancel_left₀ _ hN_pos.ne'
      refine Summable.of_norm_bounded (hbase.mul_left Cω) fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' a y om|
          ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
              (Cω * Real.exp (β * |(y : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (hZ a ha_mem y)
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        _ = _ := by ring
    have heq_y : duhamelInitTerm α a b₂ x (Z' a · om) -
        duhamelInitTerm α a b₁ x (Z' a · om) =
        ∑' y : ℤ, (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y)) * Z' a y om := by
      simp only [duhamelInitTerm_def, hba1, hba2]
      rw [← (hsum_r r₂).tsum_sub (hsum_r r₁)]
      exact tsum_congr fun y ↦ by ring
    have hWG : ∀ y : ℤ, W y * |G y om| =
        |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y)| * |Z' a y om| :=
      fun y ↦ by
        dsimp only [W, G]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, ← mul_assoc (Real.exp _),
          ← Real.exp_add,
          show κ * |(y : ℝ)| / (N : ℝ) + -κ * |(y : ℝ)| / (N : ℝ) = 0 by ring,
          Real.exp_zero, one_mul]
    have hsum_WG : Summable fun y : ℤ ↦ W y * |G y om| := by
      have hsub : ∀ r : ℝ, Summable fun y : ℤ ↦
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' a y om| := fun r ↦
        (hsum_r r).abs.congr fun y ↦ by
          rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hW_nn y) (abs_nonneg _))
        (fun y ↦ ?_) ((hsub r₂).add (hsub r₁))
      rw [hWG y]
      have hle : |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y)| ≤
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) +
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y) := by
        have hp2 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * r₂) (x - y)
        have hp1 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * r₁) (x - y)
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_eq (by ring)
    have hnorm : Summable fun y : ℤ ↦
        ‖(DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y)) * Z' a y om‖ := by
      refine hsum_WG.congr fun y ↦ ?_
      rw [hWG y, Real.norm_eq_abs, abs_mul]
    have habs_le : |duhamelInitTerm α a b₂ x (Z' a · om) -
          duhamelInitTerm α a b₁ x (Z' a · om)| ≤ ∑' y : ℤ, W y * |G y om| := by
      rw [heq_y, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hnorm).trans_eq (tsum_congr fun y ↦ ?_)
      rw [hWG y, Real.norm_eq_abs, abs_mul]
    have h1 : ENNReal.ofReal |duhamelInitTerm α a b₂ x (Z' a · om) -
          duhamelInitTerm α a b₁ x (Z' a · om)| ≤
        ∑' y : ℤ, ENNReal.ofReal (W y) * ENNReal.ofReal |G y om| := by
      refine (ENNReal.ofReal_le_ofReal habs_le).trans ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg (hW_nn y) (abs_nonneg _)) hsum_WG]
      exact le_of_eq (tsum_congr fun y ↦ ENNReal.ofReal_mul (hW_nn y))
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 32)
    rwa [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 32),
      show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  refine (lintegral_mono_ae hae_pt).trans (hlin.trans (ENNReal.ofReal_le_ofReal ?_))
  have hE32 : E_hi ^ 32 = Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) := by
    dsimp only [E_hi]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hdt4 : (dt ^ (1 / 8 : ℝ)) ^ 32 = dt ^ 4 := by
    have hdt_nn : 0 ≤ dt := by dsimp only [dt]; linarith
    rw [← Real.rpow_natCast (dt ^ (1 / 8 : ℝ)), ← Real.rpow_mul hdt_nn,
      show (1 / 8 : ℝ) * ((32 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hMW_pow : M_W ^ 32 = (C_l1 * rMin ^ (-(15 / 32 : ℝ))) ^ 32 *
      (dt ^ (1 / 8 : ℝ)) ^ 32 * E_hi ^ 32 := by
    dsimp only [M_W]
    rw [mul_pow, mul_pow]
  have h_alg : ∀ (X D E C : ℝ), X * D * E * C = (X * C) * D * E := fun X D E C ↦ by ring
  refine le_of_eq ?_
  calc M_W ^ 31 * (M_W * C_32) = M_W ^ 32 * C_32 := by rw [← mul_assoc, ← pow_succ]
    _ = (C_l1 * rMin ^ (-(15 / 32 : ℝ))) ^ 32 * (dt ^ (1 / 8 : ℝ)) ^ 32 * E_hi ^ 32 * C_32 := by
        rw [hMW_pow]
    _ = A_init * (s₂ - s₁) ^ 4 * Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) := by
        rw [hdt4, hE32]
        dsimp only [A_init]
        exact h_alg ((C_l1 * rMin ^ (-(15 / 32 : ℝ))) ^ 32) (dt ^ 4)
          (Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))) C_32

end PositiveTimeInitBoundsMore

section MeasurabilityHelpers

lemma aemeasurable_duhamelInitTerm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (ha : 0 ≤ a) (haT : a ≤ (N : ℝ) ^ 2 * T)
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    AEMeasurable (fun om ↦ duhamelInitTerm α a b x (Z' a · om)) μ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hZa_m : ∀ z : ℤ, Measurable (Z' a z) := fun z ↦
    (hU.Z'_sm a ⟨ha, haT⟩ z).measurable.mono (𝒢.le a) le_rfl
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  refine (aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n om ↦ ∑ k ∈ Finset.range n,
      DiscreteHeat.discreteHeatKernel α (b - a) (x - e k) * Z' a (e k) om)
    (fun n ↦ (Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (hZa_m (e k))).aestronglyMeasurable) ?_).aemeasurable
  filter_upwards [hZ_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩
  have hbase : Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α (b - a) (x - y) * Real.exp (β * |(y : ℝ)|) := by
    refine (summable_discreteHeatKernel_sub_exp (α := α) (τ := b - a)
      (mul_nonneg hN_pos.le hβ) hN_pos x).congr fun y ↦ ?_
    congr 2; rw [mul_assoc]; exact mul_div_cancel_left₀ _ hN_pos.ne'
  have hsum : Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α (b - a) (x - y) * Z' a y om := by
    refine Summable.of_norm_bounded (hbase.mul_left Cω) fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
    calc DiscreteHeat.discreteHeatKernel α (b - a) (x - y) * |Z' a y om|
        ≤ DiscreteHeat.discreteHeatKernel α (b - a) (x - y) *
            (Cω * Real.exp (β * |(y : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (hZ a ⟨ha, haT⟩ y)
            (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
      _ = _ := by ring
  rw [duhamelInitTerm_def, ← e.tsum_eq]
  simpa only [Finset.sum_apply, Function.comp_apply] using
    (hsum.comp_injective e.injective).hasSum.tendsto_sum_nat

private lemma intervalIntegrable_and_measurable_D' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ (N : ℝ) ^ 2 * T) (y : ℤ) :
    (∀ om, IntervalIntegrable (fun u ↦ D' u y om) volume 0 τ) ∧
      Measurable (fun om ↦ ∫ u in (0 : ℝ)..τ, D' u y om) := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hTN_nn : 0 ≤ (N : ℝ) ^ 2 * T := hτ0.trans hτT
  have hZ_cad : ∀ om (z : ℤ), IntervalIntegrable (fun u ↦ Z' u z om) volume 0 τ :=
    fun om z ↦ DiscreteHeat.intervalIntegrable_of_isCadlag (hU.Z'_cad om z)
      ⟨le_rfl, hTN_nn⟩ ⟨hτ0, hτT⟩
  have hLap_int : ∀ om, IntervalIntegrable
      (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y) volume 0 τ :=
    fun om ↦ (((hZ_cad om (y + 1)).add (hZ_cad om (y - 1))).sub
      ((hZ_cad om y).const_mul 2)).const_mul (α / 2)
  have hD_int : ∀ om, IntervalIntegrable (fun u ↦ D' u y om) volume 0 τ := fun om ↦
    ((hU.drift_int om y τ ⟨hτ0, hτT⟩).sub (hLap_int om)).congr
      fun u _ ↦ by ring
  refine ⟨hD_int, ?_⟩
  have hZm : ∀ z : ℤ, Measurable (fun om ↦ ∫ u in (0 : ℝ)..τ, Z' u z om) := fun z ↦
    measurable_intervalIntegral_of_jointMeasurable hτ0
      (jointMeasurable_Z'_of_upgraded hU hτ0 le_rfl hτT z)
  have hLap_m : Measurable (fun om ↦ ∫ u in (0 : ℝ)..τ,
      (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y) := by
    have heq : (fun om ↦ ∫ u in (0 : ℝ)..τ,
          (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y) = fun om ↦
        (α / 2) * ((∫ u in (0 : ℝ)..τ, Z' u (y + 1) om) +
          (∫ u in (0 : ℝ)..τ, Z' u (y - 1) om) -
          2 * ∫ u in (0 : ℝ)..τ, Z' u y om) := by
      ext om
      rw [intervalIntegral.integral_const_mul]
      congr 1
      simp only [DiscreteHeat.discreteLaplacian_def]
      rw [intervalIntegral.integral_sub ((hZ_cad om (y + 1)).add (hZ_cad om (y - 1)))
        ((hZ_cad om y).const_mul 2),
        intervalIntegral.integral_add (hZ_cad om (y + 1)) (hZ_cad om (y - 1)),
        intervalIntegral.integral_const_mul]
    rw [heq]
    exact (((hZm (y + 1)).add (hZm (y - 1))).sub ((hZm y).const_mul 2)).const_mul _
  have hTot_eq : (fun om ↦ ∫ u in (0 : ℝ)..τ,
        ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y + D' u y om)) =
      fun om ↦ Z' τ y om - Z' 0 y om - microscopicHeatMartingale α Z' D' τ y om := by
    ext om
    rw [microscopicHeatMartingale_def]
    simp only [intDiscreteLaplacian_eq_discreteLaplacian]
    ring
  have hTot_m : Measurable (fun om ↦ ∫ u in (0 : ℝ)..τ,
      ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y + D' u y om)) := by
    rw [hTot_eq]
    have hZτ := (hU.Z'_sm τ ⟨hτ0, hτT⟩ y).measurable.mono (𝒢.le τ) le_rfl
    have hZ0 := (hU.Z'_sm 0 ⟨le_rfl, hTN_nn⟩ y).measurable.mono (𝒢.le 0) le_rfl
    have hMτ := (hU.M'_sm τ ⟨hτ0, hτT⟩ y).measurable.mono (𝒢.le τ) le_rfl
    exact (hZτ.sub hZ0).sub hMτ
  have heq_D : (fun om ↦ ∫ u in (0 : ℝ)..τ, D' u y om) = fun om ↦
      (∫ u in (0 : ℝ)..τ,
        ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y + D' u y om)) -
      ∫ u in (0 : ℝ)..τ, (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y := by
    ext om
    rw [← intervalIntegral.integral_sub (hU.drift_int om y τ ⟨hτ0, hτT⟩) (hLap_int om)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  rw [heq_D]
  exact hTot_m.sub hLap_m

lemma aemeasurable_duhamelDriftTerm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℝ) ^ 2 * T)
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    AEMeasurable (fun om ↦ duhamelDriftTerm α a b x (D' · · om)) μ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hy_m : ∀ y : ℤ, Measurable (fun om ↦ ∫ u in a..b,
      DiscreteHeat.discreteHeatKernel α (b - u) (x - y) * D' u y om) := fun y ↦ by
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp [measurable_const]
    · let K : ℝ → ℝ := fun u ↦ DiscreteHeat.discreteHeatKernel α (b - u) (x - y)
      have hK_cont : ContinuousOn K (Icc a b) :=
        (DiscreteHeat.continuousOn_discreteHeatKernel_Ici α (x - y)).comp
          (continuousOn_const.sub continuousOn_id) fun _ hu ↦ sub_nonneg.mpr hu.2
      have hK_unif : UniformContinuousOn K (Icc a b) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hK_cont
      let t : ℕ → ℕ → ℝ := fun n k ↦ a + (k : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ)
      have ht_mem : ∀ n k, k ≤ n + 1 → t n k ∈ Icc a b := fun n k hk ↦ by
        dsimp only [t]
        have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hk' : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
        constructor
        · have h0 : 0 ≤ (k : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ) :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hab)) hn.le
          linarith
        · have h1 : (k : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ) ≤ b - a := by
            rw [div_le_iff₀ hn]
            calc (k : ℝ) * (b - a) ≤ ((n + 1 : ℕ) : ℝ) * (b - a) :=
                  mul_le_mul_of_nonneg_right hk' (sub_nonneg.mpr hab)
              _ = (b - a) * ((n + 1 : ℕ) : ℝ) := mul_comm _ _
          linarith
      have ht_TN : ∀ n k, k ≤ n + 1 → 0 ≤ t n k ∧ t n k ≤ (N : ℝ) ^ 2 * T :=
        fun n k hk ↦ ⟨ha.trans (ht_mem n k hk).1, (ht_mem n k hk).2.trans hb⟩
      let I_D : ℝ → Ω → ℝ := fun τ om ↦ ∫ u in (0 : ℝ)..τ, D' u y om
      have hID_m : ∀ n k, k ≤ n + 1 → Measurable (I_D (t n k)) := fun n k hk ↦
        (intervalIntegrable_and_measurable_D' hU (ht_TN n k hk).1 (ht_TN n k hk).2 y).2
      let S : ℕ → Ω → ℝ := fun n om ↦ ∑ k ∈ Finset.range (n + 1),
        K (t n k) * (I_D (t n (k + 1)) om - I_D (t n k) om)
      have hS_m : ∀ n : ℕ, Measurable (S n) := fun n ↦
        Finset.measurable_sum _ fun k hk ↦ by
          have hk' : k ≤ n + 1 := (Finset.mem_range.mp hk).le
          have hk1 : k + 1 ≤ n + 1 := Finset.mem_range.mp hk
          exact measurable_const.mul ((hID_m n (k + 1) hk1).sub (hID_m n k hk'))
      refine measurable_of_tendsto_metrizable' atTop hS_m (tendsto_pi_nhds.mpr fun om ↦ ?_)
      have hD_ab : IntervalIntegrable (fun u ↦ D' u y om) volume a b :=
        ((intervalIntegrable_and_measurable_D' hU (ha.trans hab) hb y).1 om).mono_set
          (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc ha le_rfl)
      have hD_sub : ∀ n k, k ≤ n →
          IntervalIntegrable (fun u ↦ D' u y om) volume (t n k) (t n (k + 1)) := fun n k hk ↦ by
        have ht0 : a ≤ t n k := (ht_mem n k (by omega)).1
        have ht1' : t n (k + 1) ≤ b := (ht_mem n (k + 1) (by omega)).2
        exact hD_ab.mono_set (by
          rw [uIcc_of_le (by dsimp only [t]; gcongr; norm_num), uIcc_of_le hab]
          exact Icc_subset_Icc ht0 ht1')
      have hS_eq : ∀ n, S n om = ∑ k ∈ Finset.range (n + 1),
          ∫ u in (t n k)..(t n (k + 1)), K (t n k) * D' u y om := fun n ↦ by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hI0 := (intervalIntegrable_and_measurable_D' hU
          (ht_TN n k (by omega)).1 (ht_TN n k (by omega)).2 y).1 om
        have hsub : I_D (t n (k + 1)) om - I_D (t n k) om =
            ∫ u in (t n k)..(t n (k + 1)), D' u y om := by
          dsimp only [I_D]
          rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
            hI0 (hD_sub n k hk')]
        rw [hsub, intervalIntegral.integral_const_mul]
      have h_lhs_eq : ∀ n, ∫ u in a..b, K u * D' u y om = ∑ k ∈ Finset.range (n + 1),
          ∫ u in (t n k)..(t n (k + 1)), K u * D' u y om := fun n ↦ by
        have ht_int : ∀ k ∈ Finset.range (n + 1),
            IntervalIntegrable (fun u ↦ K u * D' u y om) volume (t n k) (t n (k + 1)) :=
          fun k hk ↦ by
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            refine (hD_sub n k hk').continuousOn_mul ?_
            rw [uIcc_of_le (by dsimp only [t]; gcongr; norm_num)]
            exact hK_cont.mono (Icc_subset_Icc (ht_mem n k (by omega)).1
              (ht_mem n (k + 1) (by omega)).2)
        have h0 : t n 0 = a := by dsimp only [t]; simp
        have hn1 : t n (n + 1) = b := by
          dsimp only [t]; field_simp; ring
        rw [← h0, ← hn1]
        exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
          ht_int k (Finset.mem_range.mpr hk)).symm
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M_D : ℝ := ∫ u in a..b, |D' u y om|
      have hMD_nn : 0 ≤ M_D := intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
      have hD_abs_sub : ∀ n k, k ≤ n →
          IntervalIntegrable (fun u ↦ |D' u y om|) volume (t n k) (t n (k + 1)) :=
        fun n k hk ↦ (hD_sub n k hk).abs
      have hMD_sum : ∀ n, ∑ k ∈ Finset.range (n + 1),
          ∫ u in (t n k)..(t n (k + 1)), |D' u y om| = M_D := fun n ↦ by
        have h0 : t n 0 = a := by dsimp only [t]; simp
        have hn1 : t n (n + 1) = b := by dsimp only [t]; field_simp; ring
        dsimp only [M_D]
        rw [← h0, ← hn1]
        exact intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
          hD_abs_sub n k (Nat.lt_succ_iff.mp hk)
      let η : ℝ := ε / (2 * (M_D + 1))
      have hη : 0 < η := div_pos hε (by positivity)
      rw [Metric.uniformContinuousOn_iff] at hK_unif
      obtain ⟨δ, hδ, hδ_prop⟩ := hK_unif η hη
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : (b - a) / ((n + 1 : ℕ) : ℝ) < δ := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : (b - a) / δ < ((n + 1 : ℕ) : ℝ) :=
          hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
        rw [div_lt_iff₀ hδ] at h1
        linarith
      rw [Real.dist_eq, abs_sub_comm, h_lhs_eq n, hS_eq n, ← Finset.sum_sub_distrib]
      have hterm_le : ∀ k ∈ Finset.range (n + 1),
          |(∫ u in (t n k)..(t n (k + 1)), K u * D' u y om) -
            (∫ u in (t n k)..(t n (k + 1)), K (t n k) * D' u y om)| ≤
            η * ∫ u in (t n k)..(t n (k + 1)), |D' u y om| := fun k hk ↦ by
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hle_t : t n k ≤ t n (k + 1) := by dsimp only [t]; gcongr; norm_num
        have hsub1 := (hD_sub n k hk').continuousOn_mul (by
          rw [uIcc_of_le hle_t]
          exact hK_cont.mono (Icc_subset_Icc (ht_mem n k (by omega)).1
            (ht_mem n (k + 1) (by omega)).2))
        have hsub2 := (hD_sub n k hk').const_mul (K (t n k))
        rw [← intervalIntegral.integral_sub hsub1 hsub2]
        refine (intervalIntegral.abs_integral_le_integral_abs hle_t).trans ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hle_t (hsub1.sub hsub2).abs
          ((hD_abs_sub n k hk').const_mul η) fun u hu ↦ ?_
        have hu_mem : u ∈ Icc a b :=
          ⟨(ht_mem n k (by omega)).1.trans hu.1, hu.2.trans (ht_mem n (k + 1) (by omega)).2⟩
        have hdist : dist u (t n k) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
          have hdiff : t n (k + 1) - t n k = (b - a) / ((n + 1 : ℕ) : ℝ) := by
            dsimp only [t]; push_cast; ring
          linarith [hu.2]
        have hK_le : |K u - K (t n k)| < η := by
          simpa [Real.dist_eq] using hδ_prop u hu_mem (t n k) (ht_mem n k (by omega)) hdist
        rw [show K u * D' u y om - K (t n k) * D' u y om =
            (K u - K (t n k)) * D' u y om by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right hK_le.le (abs_nonneg _)
      calc |∑ k ∈ Finset.range (n + 1),
              ((∫ u in (t n k)..(t n (k + 1)), K u * D' u y om) -
                (∫ u in (t n k)..(t n (k + 1)), K (t n k) * D' u y om))|
          ≤ ∑ k ∈ Finset.range (n + 1),
              |(∫ u in (t n k)..(t n (k + 1)), K u * D' u y om) -
                (∫ u in (t n k)..(t n (k + 1)), K (t n k) * D' u y om)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1), η * ∫ u in (t n k)..(t n (k + 1)), |D' u y om| :=
            Finset.sum_le_sum hterm_le
        _ = η * M_D := by rw [← Finset.mul_sum, hMD_sum n]
        _ < ε := by
            dsimp only [η]
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  refine (aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n om ↦ ∑ k ∈ Finset.range n,
      ∫ u in a..b, DiscreteHeat.discreteHeatKernel α (b - u) (x - e k) * D' u (e k) om)
    (fun n ↦ (Finset.measurable_sum _ fun k _ ↦ hy_m (e k)).aestronglyMeasurable)
    ?_).aemeasurable
  filter_upwards [hZ_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩
  let f : ℤ → ℝ → ℝ := fun y u ↦
    DiscreteHeat.discreteHeatKernel α (b - u) (x - y) * D' u y om
  have hf_int : ∀ y : ℤ, Integrable (f y) (volume.restrict (Ioc a b)) := fun y ↦ by
    change IntegrableOn (f y) (Ioc a b) volume
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hD := ((intervalIntegrable_and_measurable_D' hU (ha.trans hab) hb y).1 om).mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc ha le_rfl)
    exact hD.continuousOn_mul (by
      rw [uIcc_of_le hab]
      exact (DiscreteHeat.continuousOn_discreteHeatKernel_Ici α (x - y)).comp
        (continuousOn_const.sub continuousOn_id) fun _ hu ↦ sub_nonneg.mpr hu.2)
  let μIoc : Measure ℝ := volume.restrict (Ioc a b)
  let K₁ : ℝ := C_D * ((N : ℝ) ^ 2)⁻¹ * Cω * Real.exp (α * (b - a))
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hsum_k : Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α (b - a) (x - y) * Real.exp (β * |(y : ℝ)|) := by
    refine (summable_discreteHeatKernel_sub_exp (α := α) (τ := b - a)
      (mul_nonneg hN_pos.le hβ) hN_pos x).congr fun y ↦ ?_
    congr 2; rw [mul_assoc]; exact mul_div_cancel_left₀ _ hN_pos.ne'
  have hterm : ∀ y : ℤ, ∫⁻ u, ‖f y u‖ₑ ∂μIoc ≤
      ENNReal.ofReal ((b - a) * K₁ *
        (DiscreteHeat.discreteHeatKernel α (b - a) (x - y) *
          Real.exp (β * |(y : ℝ)|))) := fun y ↦ by
    have hbd_ae : ∀ᵐ u ∂μIoc, ‖f y u‖ₑ ≤
        ENNReal.ofReal (K₁ * (DiscreteHeat.discreteHeatKernel α (b - a) (x - y) *
          Real.exp (β * |(y : ℝ)|))) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
        have hu_TN : u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
          ⟨ha.trans hu.1.le, hu.2.trans hb⟩
        have hp_le : DiscreteHeat.discreteHeatKernel α (b - u) (x - y) ≤
            Real.exp (α * (b - a)) * DiscreteHeat.discreteHeatKernel α (b - a) (x - y) := by
          have h1 := discreteHeatKernel_le_exp_mul hα (s₂ := b - a)
            (sub_nonneg.mpr hu.2) (by linarith [hu.1]) (x - y)
          have hexp : Real.exp (α * ((b - a) - (b - u))) ≤ Real.exp (α * (b - a)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hα.le)
          exact h1.trans (mul_le_mul_of_nonneg_right hexp
            (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
        have hD_le := (hU.D'_bd om y u hu_TN).trans
          (mul_le_mul_of_nonneg_left (hZ u hu_TN y) (by positivity))
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have hk_nn := DiscreteHeat.discreteHeatKernel_nonneg α (b - a) (x - y)
        calc |f y u|
            = DiscreteHeat.discreteHeatKernel α (b - u) (x - y) * |D' u y om| := by
              dsimp only [f]; rw [abs_mul, abs_of_nonneg
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
          _ ≤ (Real.exp (α * (b - a)) * DiscreteHeat.discreteHeatKernel α (b - a) (x - y)) *
                (C_D * ((N : ℝ) ^ 2)⁻¹ * (Cω * Real.exp (β * |(y : ℝ)|))) :=
              mul_le_mul hp_le hD_le (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hk_nn)
          _ = K₁ * (DiscreteHeat.discreteHeatKernel α (b - a) (x - y) *
                Real.exp (β * |(y : ℝ)|)) := by dsimp only [K₁]; ring
    refine (lintegral_mono_ae hbd_ae).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, mul_comm,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
    congr 1; ring
  have hts_fin : (∑' y : ℤ, ∫⁻ u, ‖f y u‖ₑ ∂μIoc) ≠ ⊤ := by
    have hsum_le : (∑' y : ℤ, ∫⁻ u, ‖f y u‖ₑ ∂μIoc) ≤
        ENNReal.ofReal (∑' y : ℤ, (b - a) * K₁ *
          (DiscreteHeat.discreteHeatKernel α (b - a) (x - y) *
            Real.exp (β * |(y : ℝ)|))) :=
      (tsum_le_tsum hterm).trans (ennreal_ofReal_tsum_le
        (fun y ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hK₁)
          (mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le))
        (hsum_k.mul_left ((b - a) * K₁)))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
  have hint_tsum : duhamelDriftTerm α a b x (D' · · om) =
      ∑' y : ℤ, ∫ u in a..b, f y u := by
    rw [duhamelDriftTerm_def, intervalIntegral.integral_of_le hab,
      integral_tsum (fun y ↦ (hf_int y).aestronglyMeasurable) hts_fin]
    exact tsum_congr fun y ↦ (intervalIntegral.integral_of_le hab).symm
  have hsum_int : Summable fun y : ℤ ↦ ∫ u in a..b, f y u := by
    refine Summable.of_norm ?_
    have hnorm_sum : Summable fun y : ℤ ↦ ∫ u in Ioc a b, ‖f y u‖ := by
      refine Summable.of_nonneg_of_le (fun y ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun y ↦ ?_) (hsum_k.mul_left ((b - a) * K₁))
      have h_lin_eq :
          ∫⁻ u, ‖f y u‖ₑ ∂μIoc = ENNReal.ofReal (∫ u in Ioc a b, ‖f y u‖) := by
        dsimp only [μIoc]
        simp_rw [Real.eNorm_eq_ofReal_abs]
        exact (ofReal_integral_eq_lintegral_ofReal
          (hf_int y).norm (.of_forall fun _ ↦ norm_nonneg _)).symm
      have hterm_y := hterm y
      rw [h_lin_eq] at hterm_y
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hK₁)
        (mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le))).mp
        hterm_y
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hnorm_sum
    rw [intervalIntegral.integral_of_le hab]
    exact norm_integral_le_integral_norm _
  rw [hint_tsum, ← e.tsum_eq]
  simpa only [Finset.sum_apply, Function.comp_apply] using
    (hsum_int.comp_injective e.injective).hasSum.tendsto_sum_nat

lemma aemeasurable_duhamelNoiseTerm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℝ) ^ 2 * T)
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (hduh : ∀ᵐ om ∂μ, ∀ a' b' τ' : ℝ, 0 ≤ a' → a' ≤ τ' → τ' ≤ b' →
      b' ≤ (N : ℝ) ^ 2 * T → ∀ y : ℤ,
        Z' τ' y om = duhamelInitTerm α a' τ' y (Z' a' · om) +
          duhamelDriftTerm α a' τ' y (D' · · om) +
          duhamelNoiseTerm α a' τ' y (microscopicHeatMartingale α Z' D' · · om))
    (x : ℤ) :
    AEMeasurable (fun om ↦
      duhamelNoiseTerm α a b x (microscopicHeatMartingale α Z' D' · · om)) μ := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hZb_m : AEMeasurable (Z' b x) μ :=
    ((hU.Z'_sm b ⟨ha.trans hab, hb⟩ x).measurable.mono (𝒢.le b) le_rfl).aemeasurable
  have hI_m := aemeasurable_duhamelInitTerm (b := b) hN hU ha (hab.trans hb) hZ_ae x
  have hD_m := aemeasurable_duhamelDriftTerm hα hN hCD hU ha hab hb hZ_ae x
  refine ((hZb_m.sub hI_m).sub hD_m).congr ?_
  filter_upwards [hduh] with om hom
  have heq := hom a b b ha hab le_rfl hb x
  simp only [Pi.sub_apply]
  linarith

end MeasurabilityHelpers

section CombinedSpaceTimeBounds

lemma decomp_extract_ae_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α T : ℝ} {N : ℕ} {μ : Measure Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {β₀ : ℝ}
    (_hβ₀ : 0 ≤ β₀)
    (hdec : ∀ᵐ om ∂μ, ∃ Cω : ℝ, 0 ≤ Cω ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
        |Z' τ x om| ≤ Cω * Real.exp ((β₀ + 1) * |(x : ℝ)|) ∧
        |D' τ x om| ≤ Cω * Real.exp ((β₀ + 1) * |(x : ℝ)|) ∧
        |microscopicHeatMartingale α Z' D' τ x om| ≤
          Cω * Real.exp ((β₀ + 1) * |(x : ℝ)|)) ∧
      (∀ a b τ : ℝ, 0 ≤ a → a ≤ τ → τ ≤ b →
          b ≤ (N : ℝ) ^ 2 * T → ∀ x : ℤ,
        Z' τ x om =
          duhamelInitTerm α a τ x (Z' a · om) +
          duhamelDriftTerm α a τ x (D' · · om) +
          duhamelNoiseTerm α a τ x (microscopicHeatMartingale α Z' D' · · om))) :
    (∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|)) ∧
    (∀ {a₀ s₂ : ℝ}, 0 ≤ a₀ → a₀ ≤ s₂ → s₂ ≤ T →
      ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
        ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s₂), ∀ y : ℤ,
          |microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * a₀) y om| ≤
            Cω * Real.exp (β * |(y : ℝ)|)) ∧
    (∀ᵐ om ∂μ, ∀ a' b' τ' : ℝ, 0 ≤ a' → a' ≤ τ' → τ' ≤ b' →
      b' ≤ (N : ℝ) ^ 2 * T → ∀ y : ℤ,
        Z' τ' y om = duhamelInitTerm α a' τ' y (Z' a' · om) +
          duhamelDriftTerm α a' τ' y (D' · · om) +
          duhamelNoiseTerm α a' τ' y (microscopicHeatMartingale α Z' D' · · om)) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hdec] with om ⟨Cω, hCω, hbd, _⟩
    exact ⟨Cω, β₀ + 1, hCω, by linarith, fun v hv y ↦ (hbd v hv y).1⟩
  · intro a₀ s₂ ha₀ ha₀s₂ hs₂T
    have ha₀_mem : (N : ℝ) ^ 2 * a₀ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) ha₀,
        mul_le_mul_of_nonneg_left (ha₀s₂.trans hs₂T) (sq_nonneg _)⟩
    have hIcc : Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s₂) ⊆
        Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      Icc_subset_Icc ha₀_mem.1 (mul_le_mul_of_nonneg_left hs₂T (sq_nonneg _))
    filter_upwards [hdec] with om ⟨Cω, hCω, hbd, _⟩
    refine ⟨2 * Cω, β₀ + 1, by positivity, by linarith, fun u hu y ↦ ?_⟩
    have h1 := (hbd u (hIcc hu) y).2.2
    have h2 := (hbd ((N : ℝ) ^ 2 * a₀) ha₀_mem y).2.2
    exact (abs_sub _ _).trans (by linarith)
  · filter_upwards [hdec] with om ⟨_, _, _, hduh⟩
    exact hduh

lemma diff_Z'_eq_sum_diffs {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {N : ℕ}
    {α : ℝ} {μ : Measure Ω} {Z' D' : ℝ → ℤ → Ω → ℝ}
    (hduh : ∀ᵐ om ∂μ, ∀ a' b' τ' : ℝ, 0 ≤ a' → a' ≤ τ' → τ' ≤ b' →
      b' ≤ (N : ℝ) ^ 2 * T → ∀ y : ℤ,
        Z' τ' y om = duhamelInitTerm α a' τ' y (Z' a' · om) +
          duhamelDriftTerm α a' τ' y (D' · · om) +
          duhamelNoiseTerm α a' τ' y (microscopicHeatMartingale α Z' D' · · om))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℝ) ^ 2 * T) (x x' : ℤ) :
    let M' := microscopicHeatMartingale α Z' D'
    ∀ᵐ om ∂μ, Z' b x' om - Z' b x om =
      (duhamelInitTerm α a b x' (Z' a · om) - duhamelInitTerm α a b x (Z' a · om)) +
      (duhamelDriftTerm α a b x' (D' · · om) - duhamelDriftTerm α a b x (D' · · om)) +
      (duhamelNoiseTerm α a b x' (M' · · om) - duhamelNoiseTerm α a b x (M' · · om)) := by
  filter_upwards [hduh] with om hom
  have h1 := hom a b b ha hab le_rfl hb x'
  have h2 := hom a b b ha hab le_rfl hb x
  linarith

lemma diff_Z'_time_eq_sum_diffs {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {N : ℕ}
    {α : ℝ} {μ : Measure Ω} {Z' D' : ℝ → ℤ → Ω → ℝ}
    (hduh : ∀ᵐ om ∂μ, ∀ a' b' τ' : ℝ, 0 ≤ a' → a' ≤ τ' → τ' ≤ b' →
      b' ≤ (N : ℝ) ^ 2 * T → ∀ y : ℤ,
        Z' τ' y om = duhamelInitTerm α a' τ' y (Z' a' · om) +
          duhamelDriftTerm α a' τ' y (D' · · om) +
          duhamelNoiseTerm α a' τ' y (microscopicHeatMartingale α Z' D' · · om))
    {a b₁ b₂ : ℝ} (ha : 0 ≤ a) (hab₁ : a ≤ b₁) (hb₁₂ : b₁ ≤ b₂)
    (hb₂ : b₂ ≤ (N : ℝ) ^ 2 * T) (x : ℤ) :
    let M' := microscopicHeatMartingale α Z' D'
    ∀ᵐ om ∂μ, Z' b₂ x om - Z' b₁ x om =
      (duhamelInitTerm α a b₂ x (Z' a · om) - duhamelInitTerm α a b₁ x (Z' a · om)) +
      (duhamelDriftTerm α a b₂ x (D' · · om) - duhamelDriftTerm α a b₁ x (D' · · om)) +
      (duhamelNoiseTerm α a b₂ x (M' · · om) -
        duhamelNoiseTerm α a b₁ x (M' · · om)) := by
  filter_upwards [hduh] with om hom
  have h2 := hom a b₂ b₂ ha (hab₁.trans hb₁₂) le_rfl hb₂ x
  have h1 := hom a b₂ b₁ ha hab₁ hb₁₂ hb₂ x
  linarith

lemma abs_sub_int_inv_rpow8_le {N : ℕ} (hN : 1 ≤ N) (x x' : ℤ) (hne : x ≠ x') :
    ((N : ℝ) ^ 13)⁻¹ ≤ (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
  have h1 : (1 : ℝ) ≤ |(x' : ℝ) - (x : ℝ)| := by
    have hz : (1 : ℤ) ≤ |x' - x| := Int.one_le_abs (sub_ne_zero.mpr hne.symm)
    exact_mod_cast hz
  have hdiv : (N : ℝ)⁻¹ ≤ |(x' : ℝ) - (x : ℝ)| / (N : ℝ) := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right h1 hN_pos.le
  calc ((N : ℝ) ^ 13)⁻¹ ≤ ((N : ℝ) ^ 8)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact pow_le_pow_right₀ hN_ge1 (by omega)
    _ = ((N : ℝ)⁻¹) ^ 8 := by rw [inv_pow]
    _ ≤ (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 := pow_le_pow_left₀ (by positivity) hdiv 8

/-- Spatial difference constant `4 * (min 1 α) ^ (-3/4)` for discrete heat estimates. -/
noncomputable def spCsp (α : ℝ) : ℝ := 4 * (min 1 α) ^ (-(3 / 4 : ℝ))

@[simp] lemma spCsp_def (α : ℝ) : spCsp α = 4 * (min 1 α) ^ (-(3 / 4 : ℝ)) := rfl

/-- Exponential envelope factor at spatial growth rate `5 * κ + 2`. -/
noncomputable def spCexp5 (α T κ : ℝ) : ℝ :=
  2 * Real.exp (α * (5 * κ + 2) ^ 2 * Real.cosh (5 * κ + 2) * T / 2)

@[simp] lemma spCexp5_def (α T κ : ℝ) :
    spCexp5 α T κ = 2 * Real.exp (α * (5 * κ + 2) ^ 2 * Real.cosh (5 * κ + 2) * T / 2) := rfl

/-- Spatial `L^32` constant for the initial Duhamel term. -/
noncomputable def spInitC (α T κ_sp C_sp0 : ℝ) : ℝ :=
  (2 * Real.exp (α * κ_sp ^ 2 * Real.cosh κ_sp * T / 2)) ^ 32 * C_sp0

@[simp] lemma spInitC_def (α T κ_sp C_sp0 : ℝ) :
    spInitC α T κ_sp C_sp0 =
      (2 * Real.exp (α * κ_sp ^ 2 * Real.cosh κ_sp * T / 2)) ^ 32 * C_sp0 := rfl

/-- Spatial `L^32` constant for the drift Duhamel term. -/
noncomputable def spDriftC (α T C_D κ C_32 : ℝ) : ℝ :=
  let Cl1 := (19 + 2 * spCexp5 α T κ) * spCsp α ^ (5 / 8 : ℝ) +
    2 * spCexp5 α T κ * (T + 1) ^ (15 / 32 : ℝ)
  (3 * C_D * Cl1) ^ 32 * T ^ 17 * C_32 * 2 ^ 32

@[simp] lemma spDriftC_def (α T C_D κ C_32 : ℝ) :
    spDriftC α T C_D κ C_32 =
      (3 * C_D * ((19 + 2 * spCexp5 α T κ) * spCsp α ^ (5 / 8 : ℝ) +
        2 * spCexp5 α T κ * (T + 1) ^ (15 / 32 : ℝ))) ^ 32 * T ^ 17 * C_32 * 2 ^ 32 := rfl

/-- Leading spatial `L^32` constant for the stochastic noise Duhamel term. -/
noncomputable def spNoiseAC (α lam T C_E : ℝ) (R : ℕ) (κ C_32 : ℝ) : ℝ :=
  DiscreteHeat.discreteRosenthalConst 4 * (16 : ℝ) ^ 16 *
    (noiseCovConst lam C_E R * spCsp α * noiseCexp1 α T κ * (4 * T ^ (1 / 4 : ℝ))) ^ 16 *
    C_32 * 2 ^ 16

@[simp] lemma spNoiseAC_def (α lam T C_E : ℝ) (R : ℕ) (κ C_32 : ℝ) :
    spNoiseAC α lam T C_E R κ C_32 =
      DiscreteHeat.discreteRosenthalConst 4 * (16 : ℝ) ^ 16 *
        (noiseCovConst lam C_E R * spCsp α * noiseCexp1 α T κ * (4 * T ^ (1 / 4 : ℝ))) ^ 16 *
        C_32 * 2 ^ 16 := rfl

/-- Subleading `(N^13)⁻¹` spatial `L^32` constant for the noise Duhamel term. -/
noncomputable def spNoiseBC (α T C_D C_xi κ C_32 : ℝ) : ℝ :=
  DiscreteHeat.discreteRosenthalConst 4 * C_xi ^ 32 * 2 ^ 31 * noiseCSup α C_D *
    (4 * (T + 1) * noiseCexp2 α T κ * C_32 * Real.exp (32 * κ))

@[simp] lemma spNoiseBC_def (α T C_D C_xi κ C_32 : ℝ) :
    spNoiseBC α T C_D C_xi κ C_32 =
      DiscreteHeat.discreteRosenthalConst 4 * C_xi ^ 32 * 2 ^ 31 * noiseCSup α C_D *
        (4 * (T + 1) * noiseCexp2 α T κ * C_32 * Real.exp (32 * κ)) := rfl

/-- Combined spatial `L^32` increment constant for near-stationary initial data. -/
noncomputable def nearStatSpConst
    (α lam T C_D C_xi C_E : ℝ) (R : ℕ) (κ C_32 κ_sp C_sp0 : ℝ) : ℝ :=
  4 ^ 32 * (spInitC α T κ_sp C_sp0 + spDriftC α T C_D κ C_32 +
    spNoiseAC α lam T C_E R κ C_32 + spNoiseBC α T C_D C_xi κ C_32)

@[simp] lemma nearStatSpConst_def
    (α lam T C_D C_xi C_E : ℝ) (R : ℕ) (κ C_32 κ_sp C_sp0 : ℝ) :
    nearStatSpConst α lam T C_D C_xi C_E R κ C_32 κ_sp C_sp0 =
      4 ^ 32 * (spInitC α T κ_sp C_sp0 + spDriftC α T C_D κ C_32 +
        spNoiseAC α lam T C_E R κ C_32 + spNoiseBC α T C_D C_xi κ C_32) := rfl

lemma nearStatSpConst_nonneg
    {α lam T C_D C_xi C_E : ℝ} (hα : 0 < α) (_hT : 0 < T)
    (hCD : 0 ≤ C_D) (_hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E) (R : ℕ)
    {κ C_32 κ_sp C_sp0 : ℝ} (_hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32) (hCsp0 : 0 ≤ C_sp0) :
    0 ≤ nearStatSpConst α lam T C_D C_xi C_E R κ C_32 κ_sp C_sp0 := by
  dsimp only [nearStatSpConst, spInitC, spDriftC, spNoiseAC, spNoiseBC, spCsp, spCexp5]
  have h0 : 0 < min 1 α := lt_min zero_lt_one hα
  have h1 : 0 ≤ DiscreteHeat.discreteRosenthalConst 4 :=
    (DiscreteHeat.discreteRosenthalConst_pos 4).le
  have h2 : 0 ≤ noiseCovConst lam C_E R := noiseCovConst_nonneg lam hCE R
  have h3 : 0 ≤ noiseCexp1 α T κ := noiseCexp1_nonneg α T κ
  have h4 : 0 ≤ noiseCexp2 α T κ := noiseCexp2_nonneg α T κ
  have h5 : 0 ≤ noiseCSup α C_D := noiseCSup_nonneg α hCD
  positivity

lemma lintegral_add3_factor_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g h k : Ω → ℝ} {c1 c2 c3 c4 d E : ℝ}
    (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) (hk : AEMeasurable k μ)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hd : 0 ≤ d) (hE : 0 ≤ E)
    (hfgk : ∀ᵐ om ∂μ, f om = g om + h om + k om)
    (hg_bd : ∫⁻ om, ENNReal.ofReal (|g om| ^ 32) ∂μ ≤ ENNReal.ofReal (c1 * d * E))
    (hh_bd : ∫⁻ om, ENNReal.ofReal (|h om| ^ 32) ∂μ ≤ ENNReal.ofReal (c2 * d * E))
    (hk_bd : ∫⁻ om, ENNReal.ofReal (|k om| ^ 32) ∂μ ≤ ENNReal.ofReal ((c3 + c4) * d * E)) :
    ∫⁻ om, ENNReal.ofReal (|f om| ^ 32) ∂μ ≤
      ENNReal.ofReal (4 ^ 32 * (c1 + c2 + c3 + c4) * d * E) := by
  have hsum := lintegral_rpow32_add3_le hg hh hk
    (mul_nonneg (mul_nonneg hc1 hd) hE) (mul_nonneg (mul_nonneg hc2 hd) hE)
    (mul_nonneg (mul_nonneg (add_nonneg hc3 hc4) hd) hE) hg_bd hh_bd hk_bd
  refine (lintegral_mono_ae (hfgk.mono fun om hom ↦ ?_)).trans (hsum.trans ?_)
  · rw [hom]
  · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring

lemma nearStationary_space_rpow32 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T C_D C_xi C_E : ℝ} {R : ℕ}
    (hα : 0 < α) (hT : 0 < T) (hCD : 0 ≤ C_D) (hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {κ C_32 κ_sp C_sp0 κ_eff : ℝ}
    (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32) (hκsp : 0 ≤ κ_sp) (hCsp0 : 0 ≤ C_sp0)
    (hκsp_eff : κ_sp ≤ κ_eff) (h5k_eff : 5 * κ + 2 ≤ κ_eff)
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (hm_ae_of : ∀ {a₀ s₂ : ℝ}, 0 ≤ a₀ → a₀ ≤ s₂ → s₂ ≤ T →
      ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
        ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s₂), ∀ y : ℤ,
          |microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * a₀) y om| ≤
            Cω * Real.exp (β * |(y : ℝ)|))
    (hduh : ∀ᵐ om ∂μ, ∀ a' b' τ' : ℝ, 0 ≤ a' → a' ≤ τ' → τ' ≤ b' →
      b' ≤ (N : ℝ) ^ 2 * T → ∀ y : ℤ,
        Z' τ' y om = duhamelInitTerm α a' τ' y (Z' a' · om) +
          duhamelDriftTerm α a' τ' y (D' · · om) +
          duhamelNoiseTerm α a' τ' y (microscopicHeatMartingale α Z' D' · · om))
    (hZ_32 : ∀ u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    (hInit_sp : ∀ x y : ℤ,
      Integrable (fun om ↦ |Z 0 x om - Z 0 y om| ^ 32) μ ∧
      ∫ om, |Z 0 x om - Z 0 y om| ^ 32 ∂μ ≤
        C_sp0 * (|((x - y : ℤ) : ℝ)| / (N : ℝ)) ^ (32 * (1 / 4 : ℝ)) *
          Real.exp (16 * κ_sp * (|(x : ℝ)| + |(y : ℝ)|) / (N : ℝ)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (x x' : ℤ) :
    let aSp := nearStatSpConst α lam T C_D C_xi C_E R κ C_32 κ_sp C_sp0
    Integrable
      (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x' om - Z' ((N : ℝ) ^ 2 * s) x om| ^ 32) μ ∧
    ∫ om, |Z' ((N : ℝ) ^ 2 * s) x' om - Z' ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂μ ≤
      aSp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
        (Real.exp (32 * κ_eff * |(x' : ℝ)| / (N : ℝ)) +
          Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ))) := by
  intro aSp
  have haSp_nn : 0 ≤ aSp := nearStatSpConst_nonneg hα hT hCD hCxi hCE R hκ hC32 hCsp0
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2
  let b : ℝ := (N : ℝ) ^ 2 * s
  have hb : b ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hsT (sq_nonneg _)
  have hb0 : 0 ≤ b := mul_nonneg (sq_nonneg _) hs0
  have hZb_m : ∀ z : ℤ, Measurable (Z' b z) := fun z ↦
    (hU.Z'_sm b ⟨hb0, hb⟩ z).measurable.mono (𝒢.le b) le_rfl
  have hZ_diff_m : AEStronglyMeasurable (fun om ↦ Z' b x' om - Z' b x om) μ :=
    ((hZb_m x').sub (hZb_m x)).aestronglyMeasurable
  rcases eq_or_ne x x' with rfl | hne
  · have hzero : ∀ om, |Z' b x om - Z' b x om| ^ 32 = 0 := fun om ↦ by simp [sub_self]
    have hAsp_nn : 0 ≤ aSp * (|(x : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
        (Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)) +
          Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ))) :=
      mul_nonneg (mul_nonneg haSp_nn (by positivity)) (by positivity)
    refine ⟨(integrable_zero _ _ _).congr (.of_forall fun om ↦ (hzero om).symm), ?_⟩
    change ∫ om, |Z' b x om - Z' b x om| ^ 32 ∂μ ≤ _
    rw [show (fun om ↦ |Z' b x om - Z' b x om| ^ 32) = fun _ ↦ 0 from funext hzero,
      integral_const, smul_eq_mul, mul_zero]
    exact hAsp_nn
  · have hI_m := (aemeasurable_duhamelInitTerm (b := b) hN hU le_rfl (hb0.trans hb) hZ_ae x').sub
      (aemeasurable_duhamelInitTerm (b := b) hN hU le_rfl (hb0.trans hb) hZ_ae x)
    have hD_m := (aemeasurable_duhamelDriftTerm hα hN hCD hU le_rfl hb0 hb hZ_ae x').sub
      (aemeasurable_duhamelDriftTerm hα hN hCD hU le_rfl hb0 hb hZ_ae x)
    have hM_m := (aemeasurable_duhamelNoiseTerm hα hN hCD hU le_rfl hb0 hb hZ_ae hduh x').sub
      (aemeasurable_duhamelNoiseTerm hα hN hCD hU le_rfl hb0 hb hZ_ae hduh x)
    have hI_bd := duhamelInitTerm_space_lintegral_rpow32_of_holder hα hT hN hU hs0 hsT
      ⟨by norm_num, by norm_num⟩ hκsp hCsp0 hInit_sp hZ_ae x x'
    have hZ_s : ∀ u ∈ Icc ((N : ℝ) ^ 2 * 0) ((N : ℝ) ^ 2 * s), ∀ z : ℤ,
        Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
        ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) :=
      fun u hu z ↦ hZ_32 u (Icc_subset_Icc (by simp) hb hu) z
    have hD_bd := duhamelDriftTerm_space_lintegral_rpow32_le hα hT hN hCD hU le_rfl hs0 hsT
      hκ hC32 hZ_s hZ_ae x x'
    have hm_s := hm_ae_of le_rfl hs0 hsT
    have hM_bd := duhamelNoiseTerm_space_lintegral_rpow32_le hα hT hN hCD hCxi hCE hU
      le_rfl hs0 hsT hκ hC32 hZ_s hm_s x x'
    rw [mul_zero] at hD_bd hM_bd
    have hc1 : 0 ≤ spInitC α T κ_sp C_sp0 := by dsimp only [spInitC]; positivity
    have hc2 : 0 ≤ spDriftC α T C_D κ C_32 := by
      dsimp only [spDriftC, spCsp, spCexp5]; positivity
    have hc3 : 0 ≤ spNoiseAC α lam T C_E R κ C_32 := by
      dsimp only [spNoiseAC, spCsp]
      have : 0 ≤ DiscreteHeat.discreteRosenthalConst 4 :=
        (DiscreteHeat.discreteRosenthalConst_pos 4).le
      have : 0 ≤ noiseCovConst lam C_E R := noiseCovConst_nonneg lam hCE R
      have : 0 ≤ noiseCexp1 α T κ := noiseCexp1_nonneg α T κ
      positivity
    have hc4 : 0 ≤ spNoiseBC α T C_D C_xi κ C_32 := by
      dsimp only [spNoiseBC]
      have : 0 ≤ DiscreteHeat.discreteRosenthalConst 4 :=
        (DiscreteHeat.discreteRosenthalConst_pos 4).le
      have : 0 ≤ noiseCSup α C_D := noiseCSup_nonneg α hCD
      have : 0 ≤ noiseCexp2 α T κ := noiseCexp2_nonneg α T κ
      positivity
    have h_dX8_nn : 0 ≤ (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 := by positivity
    have h_Eeff_nn : 0 ≤ Real.exp (32 * κ_eff * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)) := by positivity
    have hExp_sp : Real.exp (32 * κ_sp * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp (32 * κ_sp * |(x : ℝ)| / (N : ℝ)) ≤
        Real.exp (32 * κ_eff * |(x' : ℝ)| / (N : ℝ)) +
          Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)) := by gcongr
    have hExp_dr : Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) ≤
        Real.exp (32 * κ_eff * |(x' : ℝ)| / (N : ℝ)) +
          Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)) := by gcongr <;> linarith
    have hExp_ns : Real.exp ((32 * κ + 16) * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)) ≤
        Real.exp (32 * κ_eff * |(x' : ℝ)| / (N : ℝ)) +
          Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)) := by gcongr <;> linarith
    have hI_bd' : ∫⁻ om, ENNReal.ofReal
        (|duhamelInitTerm α 0 b x' (Z' 0 · om) -
          duhamelInitTerm α 0 b x (Z' 0 · om)| ^ 32) ∂μ ≤
        ENNReal.ofReal (spInitC α T κ_sp C_sp0 *
          (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
          (Real.exp (32 * κ_eff * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)))) := by
      refine hI_bd.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ (32 * (1 / 4 : ℝ)) =
          (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 := by
        rw [show (32 * (1 / 4 : ℝ)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      change spInitC α T κ_sp C_sp0 *
        (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ (32 * (1 / 4 : ℝ)) * _ ≤ _
      rw [h1]
      exact mul_le_mul_of_nonneg_left hExp_sp (mul_nonneg hc1 h_dX8_nn)
    have hD_bd' : ∫⁻ om, ENNReal.ofReal
        (|duhamelDriftTerm α 0 b x' (D' · · om) -
          duhamelDriftTerm α 0 b x (D' · · om)| ^ 32) ∂μ ≤
        ENNReal.ofReal (spDriftC α T C_D κ C_32 *
          (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
          (Real.exp (32 * κ_eff * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)))) := by
      refine hD_bd.trans (ENNReal.ofReal_le_ofReal ?_)
      change spDriftC α T C_D κ C_32 * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 * _ ≤ _
      exact mul_le_mul_of_nonneg_left hExp_dr (mul_nonneg hc2 h_dX8_nn)
    have hM_bd' : ∫⁻ om, ENNReal.ofReal
        (|duhamelNoiseTerm α 0 b x' (microscopicHeatMartingale α Z' D' · · om) -
          duhamelNoiseTerm α 0 b x (microscopicHeatMartingale α Z' D' · · om)| ^ 32) ∂μ ≤
        ENNReal.ofReal ((spNoiseAC α lam T C_E R κ C_32 +
            spNoiseBC α T C_D C_xi κ C_32) *
          (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
          (Real.exp (32 * κ_eff * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)))) := by
      refine hM_bd.trans (ENNReal.ofReal_le_ofReal ?_)
      have hinv := abs_sub_int_inv_rpow8_le hN x x' hne
      change (spNoiseAC α lam T C_E R κ C_32 * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 +
        spNoiseBC α T C_D C_xi κ C_32 * ((N : ℝ) ^ 13)⁻¹) * _ ≤ _
      have h1 : spNoiseAC α lam T C_E R κ C_32 * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 +
          spNoiseBC α T C_D C_xi κ C_32 * ((N : ℝ) ^ 13)⁻¹ ≤
          (spNoiseAC α lam T C_E R κ C_32 + spNoiseBC α T C_D C_xi κ C_32) *
            (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 := by nlinarith
      calc _ ≤ ((spNoiseAC α lam T C_E R κ C_32 + spNoiseBC α T C_D C_xi κ C_32) *
              (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8) *
            (Real.exp (32 * κ_eff * |(x' : ℝ)| / (N : ℝ)) +
              Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ))) :=
            mul_le_mul h1 hExp_ns (by positivity) (by positivity)
        _ = _ := by ring
    have haSp_eq : aSp = 4 ^ 32 * (spInitC α T κ_sp C_sp0 + spDriftC α T C_D κ C_32 +
        spNoiseAC α lam T C_E R κ C_32 + spNoiseBC α T C_D C_xi κ C_32) := rfl
    have hlin_Z' := lintegral_add3_factor_le hI_m hD_m hM_m hc1 hc2 hc3 hc4 h_dX8_nn h_Eeff_nn
      (diff_Z'_eq_sum_diffs hduh le_rfl hb0 hb x x') hI_bd' hD_bd' hM_bd'
    rw [← haSp_eq] at hlin_Z'
    exact integrable_and_integral_pow_le_of_lintegral
      (mul_nonneg (mul_nonneg haSp_nn h_dX8_nn) h_Eeff_nn) hZ_diff_m hlin_Z'

end CombinedSpaceTimeBounds

end ProbabilityTheory.MicroscopicLimit
