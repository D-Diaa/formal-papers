module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.PosMartProx

/-!
# Positive-Time Narrow-Wedge Quadratic Martingale Proximity

Proves `L^1` proximity between `shePosQuadMartingale` on `patchedNarrowTimeInterpUpgraded`
and the shifted discrete quadratic martingale `(M_t - M_ε)^2 - (A_t - A_ε)`.
-/

@[expose] public section

open Filter MeasureTheory Set Real PaperLib.ProbabilityTheory.MicroscopicLimit
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section PosQuadMartingaleProximity

private lemma aemeasurable_Z'_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (x : ℤ) :
    AEMeasurable (fun om ↦ Z' ((N : ℝ) ^ 2 * r) x om) μ := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hrN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) hr.1, mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)⟩
  exact ((hU.Z'_sm _ hrN x).measurable.mono (𝒢.le _) le_rfl).aemeasurable

private lemma integral_mul_le_L2_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_m : AEMeasurable f μ) (hg_m : AEMeasurable g μ)
    (hf2 : Integrable (fun om ↦ |f om| ^ 2) μ) (hg2 : Integrable (fun om ↦ |g om| ^ 2) μ)
    {A B : ℝ} (hf_bd : ∫ om, |f om| ^ 2 ∂μ ≤ A) (hg_bd : ∫ om, |g om| ^ 2 ∂μ ≤ B) :
    Integrable (fun om ↦ |f om * g om|) μ ∧
      ∫ om, |f om * g om| ∂μ ≤ Real.sqrt A * Real.sqrt B := by
  have h2 : (ENNReal.ofReal (2 : ℝ)) = 2 := by norm_num
  have hflp : MemLp (fun om ↦ |f om|) 2 μ := (memLp_two_iff_integrable_sq
    (continuous_abs.comp_aestronglyMeasurable hf_m.aestronglyMeasurable)).mpr hf2
  have hglp : MemLp (fun om ↦ |g om|) 2 μ := (memLp_two_iff_integrable_sq
    (continuous_abs.comp_aestronglyMeasurable hg_m.aestronglyMeasurable)).mpr hg2
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ abs_nonneg _)
    (h2 ▸ hflp) (h2 ▸ hglp)
  simp only [← abs_mul, Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
  exact ⟨(hflp.integrable_mul hglp).congr (.of_forall fun _ ↦ (abs_mul _ _).symm),
    hh.trans (mul_le_mul (Real.sqrt_le_sqrt hf_bd) (Real.sqrt_le_sqrt hg_bd)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩

private lemma abs_ge_sub_one_phi_sq_eq_zero_pos {φ : ℝ → ℝ} {K₀ : ℝ}
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) {N : ℕ} (hN : 1 ≤ N) {y : ℤ}
    (hy : (Nat.ceil (K₀ * (N : ℝ)) + 1 : ℤ) ≤ |y|) :
    φ ((y : ℝ) / (N : ℝ)) = 0 := by
  refine hsupp _ ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hce : K₀ * (N : ℝ) ≤ (Nat.ceil (K₀ * (N : ℝ)) : ℝ) := Nat.le_ceil _
  have hyR : (Nat.ceil (K₀ * (N : ℝ)) : ℝ) + 1 ≤ |(y : ℝ)| := by exact_mod_cast hy
  rw [abs_div, abs_of_pos hN_pos, le_div_iff₀ hN_pos]
  linarith

private lemma lineSpatialPairing_cells_sq_pos {f φ : ℝ → ℝ}
    (hf : Continuous f) (hφ : Continuous φ) {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) {N : ℕ} (hN : 1 ≤ N) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    lineSpatialPairing f φ =
      ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        ∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)), f y * φ y := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_ge : K₀ * (N : ℝ) + 2 ≤ (L : ℝ) := by
    dsimp only [L]; push_cast; linarith [Nat.le_ceil (K₀ * (N : ℝ))]
  have hLN : K₀ < (L : ℝ) / (N : ℝ) := by rw [lt_div_iff₀ hN_pos]; linarith
  have hLN_pos : (0 : ℝ) < (L : ℝ) / (N : ℝ) := by positivity
  have hneg_div : -(L : ℝ) / (N : ℝ) = -((L : ℝ) / (N : ℝ)) := neg_div _ _
  have heq_Icc : lineSpatialPairing f φ =
      ∫ y in (-(L : ℝ) / (N : ℝ))..((L : ℝ) / (N : ℝ)), f y * φ y := by
    rw [lineSpatialPairing_def, intervalIntegral.integral_of_le
      (by linarith [hneg_div, hLN_pos]),
      ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have hK : K₀ ≤ |y| := by
      rcases not_and_or.mp (mt mem_Icc.mpr hy) with h | h
      · have hlt : y < -(L : ℝ) / (N : ℝ) := not_le.mp h
        have hy_neg : y < 0 := by linarith [hneg_div, hLN_pos]
        rw [abs_of_neg hy_neg]; linarith [hneg_div]
      · have hgt : (L : ℝ) / (N : ℝ) < y := not_le.mp h
        have hy_pos : 0 < y := by linarith [hLN_pos]
        rw [abs_of_pos hy_pos]; linarith
    rw [hsupp y hK, mul_zero]
  rw [heq_Icc]
  let pts : ℕ → ℝ := fun k ↦ ((-(L : ℤ) + (k : ℤ) : ℤ) : ℝ) / (N : ℝ)
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := pts) (n := 2 * L) (f := fun y ↦ f y * φ y)
    fun k _ ↦ (hf.mul hφ).intervalIntegrable (pts k) (pts (k + 1))
  have hpts0 : pts 0 = -(L : ℝ) / (N : ℝ) := by simp [pts]
  have hpts2L : pts (2 * L) = (L : ℝ) / (N : ℝ) := by
    dsimp only [pts]; push_cast; ring
  rw [hpts0, hpts2L] at hsum_adj
  rw [← hsum_adj]
  refine Finset.sum_bij (fun k _ ↦ -(L : ℤ) + (k : ℤ))
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun x hx ↦ ⟨(x + (L : ℤ)).toNat, Finset.mem_range.mpr (by
      simp only [Finset.mem_Icc] at hx; omega), by
      simp only [Finset.mem_Icc] at hx; omega⟩)
    (fun k _ ↦ by
      dsimp only [pts]
      exact congr_arg₂ (fun a b ↦ ∫ y in a..b, f y * φ y)
        (by push_cast; ring) (by push_cast; ring))

private lemma abs_lineSpatialPairing_spatialInterp_sq_sub_riemann_le_pos {φ : ℝ → ℝ}
    {K₀ C₀ C₁ : ℝ} (hK₀ : 1 ≤ K₀) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hφ_cont : Continuous φ) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    (hφ_bd : ∀ z, |φ z| ≤ C₀)
    (hφ_lip : ∀ z₁ z₂, |φ z₁ - φ z₂| ≤ C₁ * |z₁ - z₂|)
    {N : ℕ} (hN : 1 ≤ N) (u : ℤ → ℝ) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    |lineSpatialPairing (fun y ↦ spatialLinearInterp N u y ^ 2) (fun y ↦ φ y ^ 2) -
        (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) ^ 2 * u x ^ 2| ≤
      C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        |u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|) +
      2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ *
        ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), u x ^ 2 := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN0 : N ≠ 0 := by omega
  have hc := lineSpatialPairing_cells_sq_pos
    (f := fun y ↦ spatialLinearInterp N u y ^ 2) (φ := fun y ↦ φ y ^ 2)
    ((spatialLinearInterp N u).continuous.pow 2) (hφ_cont.pow 2) hK₀
    (fun z hz ↦ by rw [hsupp z hz, zero_pow two_ne_zero]) hN
  have hphi_L : φ ((L : ℝ) / (N : ℝ)) = 0 :=
    abs_ge_sub_one_phi_sq_eq_zero_pos hsupp hN
      (by dsimp only [L]; rw [abs_of_nonneg (by omega)]; omega)
  have hbox_eq : DiscreteHeat.latticeBox L =
      insert (L : ℤ) (Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1)) := by
    ext y; simp only [DiscreteHeat.latticeBox_def, Finset.mem_Icc, Finset.mem_insert]; omega
  have hL_notMem : (L : ℤ) ∉ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hsum_drop : (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
      φ ((x : ℝ) / (N : ℝ)) ^ 2 * u x ^ 2 =
      ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        (N : ℝ)⁻¹ * (u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2) := by
    rw [hbox_eq, Finset.sum_insert hL_notMem]
    simp only [Int.cast_natCast, hphi_L, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hc, hsum_drop, ← Finset.sum_sub_distrib]
  have hcell : ∀ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
      |(∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          spatialLinearInterp N u y ^ 2 * φ y ^ 2) -
        (N : ℝ)⁻¹ * (u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2)| ≤
      (N : ℝ)⁻¹ * (C₀ ^ 2 * (|u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|)) +
        2 * C₀ * C₁ * (N : ℝ)⁻¹ * u x ^ 2) := fun x _ ↦ by
    have hle : (x : ℝ) / (N : ℝ) ≤ ((x + 1 : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    have hdiff_len :
        ((x + 1 : ℤ) : ℝ) / (N : ℝ) - (x : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
      push_cast; ring
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ spatialLinearInterp N u y ^ 2 * φ y ^ 2)
        volume ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ)) :=
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    have hi2 : IntervalIntegrable (fun _ : ℝ ↦ u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2)
        volume ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ)) :=
      intervalIntegrable_const
    have hconst_int : ∫ _ in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
        u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2 =
        (N : ℝ)⁻¹ * (u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2) := by
      rw [intervalIntegral.integral_const, hdiff_len, smul_eq_mul]
    rw [← hconst_int, ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
    have hae : ∀ᵐ y ∂volume.restrict
        (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))),
        |spatialLinearInterp N u y ^ 2 * φ y ^ 2 -
          u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2| ≤
        C₀ ^ 2 * (|u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|)) +
          2 * C₀ * C₁ * (N : ℝ)⁻¹ * u x ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr Real.volume_singleton)] with y hy hy_ne
      have hy_lt : y < ((x + 1 : ℤ) : ℝ) / (N : ℝ) :=
        lt_of_le_of_ne hy.2 fun h ↦ hy_ne (by simpa using h)
      have hNy1 : (x : ℝ) < (N : ℝ) * y := (div_lt_iff₀' hN_pos).mp hy.1
      have hNy2 : (N : ℝ) * y < (x : ℝ) + 1 := by
        have := (lt_div_iff₀' hN_pos).mp hy_lt; push_cast at this; linarith
      have hfl : ⌊(N : ℝ) * y⌋ = x := Int.floor_eq_iff.mpr ⟨hNy1.le, hNy2⟩
      have hfr0 : 0 ≤ Int.fract ((N : ℝ) * y) := Int.fract_nonneg _
      have hfr1 : Int.fract ((N : ℝ) * y) ≤ 1 := (Int.fract_lt_one _).le
      have hdu : |spatialLinearInterp N u y - u x| ≤ |u (x + 1) - u x| := by
        rw [spatialLinearInterp_apply_of_ne_zero hN0, hfl]
        have heq : (1 - Int.fract ((N : ℝ) * y)) * u x + Int.fract ((N : ℝ) * y) * u (x + 1) -
            u x = Int.fract ((N : ℝ) * y) * (u (x + 1) - u x) := by ring
        rw [heq, abs_mul, abs_of_nonneg hfr0]
        exact mul_le_of_le_one_left (abs_nonneg _) hfr1
      have hau : |spatialLinearInterp N u y + u x| ≤ 2 * |u x| + |u (x + 1)| := by
        have hv : |spatialLinearInterp N u y| ≤ |u x| + |u (x + 1)| :=
          (abs_spatialLinearInterp_le_max hN u y).trans (by
            rw [hfl]; exact max_le (le_add_of_nonneg_right (abs_nonneg _))
              (le_add_of_nonneg_left (abs_nonneg _)))
        exact (abs_add_le _ _).trans (by linarith)
      have hφ2 : φ y ^ 2 ≤ C₀ ^ 2 := by
        rw [← sq_abs (φ y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd y) 2
      have hdy : |y - (x : ℝ) / (N : ℝ)| ≤ (N : ℝ)⁻¹ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
        linarith [hy.2, hdiff_len]
      have hdφ :
          |φ y ^ 2 - φ ((x : ℝ) / (N : ℝ)) ^ 2| ≤ 2 * C₀ * C₁ * (N : ℝ)⁻¹ := by
        rw [show φ y ^ 2 - φ ((x : ℝ) / (N : ℝ)) ^ 2 =
          (φ y - φ ((x : ℝ) / (N : ℝ))) *
            (φ y + φ ((x : ℝ) / (N : ℝ))) by ring, abs_mul]
        have h1 := hφ_lip y ((x : ℝ) / (N : ℝ))
        have h2 : |φ y + φ ((x : ℝ) / (N : ℝ))| ≤ 2 * C₀ :=
          (abs_add_le _ _).trans (by linarith [hφ_bd y, hφ_bd ((x : ℝ) / (N : ℝ))])
        calc |φ y - φ ((x : ℝ) / (N : ℝ))| * |φ y + φ ((x : ℝ) / (N : ℝ))|
            ≤ (C₁ * |y - (x : ℝ) / (N : ℝ)|) * (2 * C₀) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ ≤ (C₁ * (N : ℝ)⁻¹) * (2 * C₀) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdy hC₁) (by positivity)
          _ = 2 * C₀ * C₁ * (N : ℝ)⁻¹ := by ring
      have hfac :
          spatialLinearInterp N u y ^ 2 * φ y ^ 2 - u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2 =
          (spatialLinearInterp N u y - u x) * (spatialLinearInterp N u y + u x) * φ y ^ 2 +
            u x ^ 2 * (φ y ^ 2 - φ ((x : ℝ) / (N : ℝ)) ^ 2) := by ring
      rw [hfac]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (φ y))]
        calc _ ≤ (|u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|)) * C₀ ^ 2 :=
              mul_le_mul (mul_le_mul hdu hau (abs_nonneg _) (by positivity)) hφ2
                (sq_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [abs_mul, abs_of_nonneg (sq_nonneg (u x))]
        calc u x ^ 2 * |φ y ^ 2 - φ ((x : ℝ) / (N : ℝ)) ^ 2|
            ≤ u x ^ 2 * (2 * C₀ * C₁ * (N : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hdφ (sq_nonneg _)
          _ = 2 * C₀ * C₁ * (N : ℝ)⁻¹ * u x ^ 2 := by ring
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    rw [intervalIntegral.integral_of_le hle]
    have hi_l : IntegrableOn (fun y ↦ ‖spatialLinearInterp N u y ^ 2 * φ y ^ 2 -
        u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2‖)
        (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))) :=
      (((spatialLinearInterp N u).continuous.pow 2).mul (hφ_cont.pow 2) |>.sub
        continuous_const).norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (setIntegral_mono_ae_restrict hi_l
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hae).trans ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul, hdiff_len]
  calc |∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), (_ - _)|
      ≤ ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), _ := Finset.sum_le_sum hcell
    _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma lineSpatialPairing_pos_sq_sub_riemann_L1_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ}
    {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {φ : ℝ → ℝ} {ε K₀ C₀ C₁ C_val C_sp C_tm : ℝ}
    (hε : 0 < ε) (hK₀ : 1 ≤ K₀) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hCval : 0 ≤ C_val) (hCsp : 0 ≤ C_sp) (hCtm : 0 ≤ C_tm)
    (hφ_cont : Continuous φ) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    (hφ_bd : ∀ z, |φ z| ≤ C₀)
    (hφ_lip : ∀ z₁ z₂, |φ z₁ - φ z₂| ≤ C₁ * |z₁ - z₂|)
    (haN : posStartTime T N ≤ ε / 2)
    (hstep : (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ ε / 2)
    (h_val : ∀ r ∈ Icc (ε / 2) T,
      ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂μ ≤ C_val)
    (h_sp : ∀ r ∈ Icc (ε / 2) T,
      ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      Integrable (fun om ↦
        |Z' ((N : ℝ) ^ 2 * r) (x + 1) om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * r) (x + 1) om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂μ ≤
        C_sp * (N : ℝ) ^ (-(1 / 2 : ℝ)))
    (h_tm : ∀ r₁ r₂ : ℝ, ε / 2 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ T →
      r₂ - r₁ ≤ T / ((N : ℝ) ^ 3) →
      ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
        Integrable (fun om ↦
          |Z' ((N : ℝ) ^ 2 * r₂) x om - Z' ((N : ℝ) ^ 2 * r₁) x om| ^ 2) μ ∧
        ∫ om, |Z' ((N : ℝ) ^ 2 * r₂) x om - Z' ((N : ℝ) ^ 2 * r₁) x om| ^ 2 ∂μ ≤
          C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    (N₀ : ℕ) (hN₀ : N₀ ≤ N) {r : ℝ} (hr : r ∈ Icc ε T) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    let C_grid : ℝ := 2 * C_val + 8 * C_tm
    Integrable (fun om ↦ |lineSpatialPairing
        (fun y ↦ patchedNarrowTimeInterpUpgraded hT Z' N₀ N om
          ⟨r, hε.trans_le hr.1, hr.2⟩ y ^ 2)
        (fun y ↦ φ y ^ 2) -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2|) μ ∧
    ∫ om, |lineSpatialPairing
        (fun y ↦ patchedNarrowTimeInterpUpgraded hT Z' N₀ N om
          ⟨r, hε.trans_le hr.1, hr.2⟩ y ^ 2)
        (fun y ↦ φ y ^ 2) -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2| ∂μ ≤
      (2 * K₀ + 7) * (C₀ ^ 2 * (Real.sqrt (24 * C_tm + 3 * C_sp) * Real.sqrt (10 * C_grid) *
        (N : ℝ) ^ (-(1 / 4 : ℝ))) +
        2 * C₀ * C₁ * C_grid * (N : ℝ)⁻¹ +
        C₀ ^ 2 * (Real.sqrt (4 * C_tm) * Real.sqrt (2 * C_grid + 2 * C_val) *
          (N : ℝ) ^ (-(3 / 8 : ℝ)))) := by
  intro L C_grid
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hε.le.trans hr.1, hr.2⟩
  have hr_half : r ∈ Icc (ε / 2) T := ⟨by linarith [hr.1], hr.2⟩
  have haN_pos := posStartTime_pos hT N
  have haN_lt := posStartTime_lt hT N
  have haN_le : posStartTime T N ≤ r := haN.trans (by linarith [hr.1])
  have hZ'c_eq : ∀ om,
      (patchedNarrowTimeInterpUpgraded hT Z' N₀ N om
        ⟨r, hε.trans_le hr.1, hr.2⟩ : ℝ → ℝ) =
        spatialLinearInterp N (posUpgradedGridVal T N Z' r · om) := fun om ↦ by
    have h0 : patchedNarrowTimeInterpUpgraded hT Z' N₀ N om =
        piecewiseTimeInterpPos haN_pos haN_lt (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om)) := by
      rw [patchedNarrowTimeInterpUpgraded_def, ite_eq_left hN₀]
    rw [h0]
    exact congr_arg DFunLike.coe (piecewiseTimeInterpPos_spatialLinearInterp_eq_gridVal
      hT hN Z' om ⟨r, hε.trans_le hr.1, hr.2⟩ haN_le)
  have hcell_sub : ∀ x : ℤ, x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1) →
      x ∈ DiscreteHeat.latticeBox L ∧ x + 1 ∈ DiscreteHeat.latticeBox L := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx
    rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨hx.1, by omega⟩, ⟨by omega, by omega⟩⟩
  have hm_grid :
      ∀ x : ℤ, AEMeasurable (fun om ↦ posUpgradedGridVal T N Z' r x om) μ := fun x ↦
    Finset.aemeasurable_fun_sum _ fun k _ ↦ by
      have hk := timeGridPt_mem_Icc haN_lt.le (by omega : 1 ≤ N ^ 3 + 1)
        (Nat.le_of_lt_succ k.2)
      exact (aemeasurable_Z'_of_upgraded hU ⟨haN_pos.le.trans hk.1, hk.2⟩ x).const_mul _
  have hgrid_bd : ∀ x ∈ DiscreteHeat.latticeBox L,
      Integrable (fun om ↦ |posUpgradedGridVal T N Z' r x om| ^ 2) μ ∧
      ∫ om, |posUpgradedGridVal T N Z' r x om| ^ 2 ∂μ ≤ C_grid := fun x hx ↦
    posUpgradedGridVal_L2_le hT hN hU hε hCval hCtm x haN hstep (h_val · · x hx)
      (fun r₁ r₂ h1 h12 h2 hd ↦ h_tm r₁ r₂ h1 h12 h2 hd x hx) hr
  have hdiff_bd : ∀ x ∈ DiscreteHeat.latticeBox L,
      Integrable (fun om ↦
        |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ ∧
      ∫ om, |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂μ ≤
        4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)) := fun x hx ↦
    posZ'Grid_sub_Z'_L2_le hT hN hU hε hCtm x haN hstep
      (fun r₁ r₂ h1 h12 h2 hd ↦ h_tm r₁ r₂ h1 h12 h2 hd x hx) hr
  have hx_termA : ∀ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
      Integrable (fun om ↦ |posUpgradedGridVal T N Z' r (x + 1) om -
          posUpgradedGridVal T N Z' r x om| *
        (2 * |posUpgradedGridVal T N Z' r x om| +
          |posUpgradedGridVal T N Z' r (x + 1) om|)) μ ∧
      ∫ om, |posUpgradedGridVal T N Z' r (x + 1) om -
          posUpgradedGridVal T N Z' r x om| *
        (2 * |posUpgradedGridVal T N Z' r x om| +
          |posUpgradedGridVal T N Z' r (x + 1) om|) ∂μ ≤
        Real.sqrt (24 * C_tm + 3 * C_sp) * Real.sqrt (10 * C_grid) *
          (N : ℝ) ^ (-(1 / 4 : ℝ)) := fun x hx ↦ by
    obtain ⟨hx0, hx1⟩ := hcell_sub x hx
    let D_x : Ω → ℝ := fun om ↦
      posUpgradedGridVal T N Z' r (x + 1) om - posUpgradedGridVal T N Z' r x om
    let S_x : Ω → ℝ := fun om ↦
      2 * |posUpgradedGridVal T N Z' r x om| + |posUpgradedGridVal T N Z' r (x + 1) om|
    have hm_D : AEMeasurable D_x μ := (hm_grid (x + 1)).sub (hm_grid x)
    have hm_S : AEMeasurable S_x μ :=
      ((continuous_abs.measurable.comp_aemeasurable (hm_grid x)).const_mul 2).add
        (continuous_abs.measurable.comp_aemeasurable (hm_grid (x + 1)))
    have hD_pt : ∀ om, |D_x om| ^ 2 ≤
        3 * (|posUpgradedGridVal T N Z' r (x + 1) om - Z' ((N : ℝ) ^ 2 * r) (x + 1) om| ^ 2 +
          |Z' ((N : ℝ) ^ 2 * r) (x + 1) om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 +
          |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) := fun om ↦ by
      have htri : |D_x om| ≤
          |posUpgradedGridVal T N Z' r (x + 1) om - Z' ((N : ℝ) ^ 2 * r) (x + 1) om| +
          |Z' ((N : ℝ) ^ 2 * r) (x + 1) om - Z' ((N : ℝ) ^ 2 * r) x om| +
          |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| := by
        have hid : D_x om =
            (posUpgradedGridVal T N Z' r (x + 1) om - Z' ((N : ℝ) ^ 2 * r) (x + 1) om) +
            (Z' ((N : ℝ) ^ 2 * r) (x + 1) om - Z' ((N : ℝ) ^ 2 * r) x om) +
            (-(posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om)) := by
          dsimp only [D_x]; ring
        rw [hid]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (by rw [abs_neg]))
      have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 2
      nlinarith [sq_nonneg
          (|posUpgradedGridVal T N Z' r (x + 1) om - Z' ((N : ℝ) ^ 2 * r) (x + 1) om| -
          |Z' ((N : ℝ) ^ 2 * r) (x + 1) om - Z' ((N : ℝ) ^ 2 * r) x om|),
        sq_nonneg (|posUpgradedGridVal T N Z' r (x + 1) om - Z' ((N : ℝ) ^ 2 * r) (x + 1) om| -
          |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om|),
        sq_nonneg (|Z' ((N : ℝ) ^ 2 * r) (x + 1) om - Z' ((N : ℝ) ^ 2 * r) x om| -
          |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om|)]
    have hD_maj : Integrable (fun om ↦
        3 * (|posUpgradedGridVal T N Z' r (x + 1) om - Z' ((N : ℝ) ^ 2 * r) (x + 1) om| ^ 2 +
          |Z' ((N : ℝ) ^ 2 * r) (x + 1) om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 +
          |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2)) μ :=
      (((hdiff_bd (x + 1) hx1).1.add (h_sp r hr_half x hx0).1).add
        (hdiff_bd x hx0).1).const_mul 3
    have hD2 : Integrable (fun om ↦ |D_x om| ^ 2) μ :=
      hD_maj.mono' ((continuous_abs.measurable.comp_aemeasurable hm_D).pow_const
        2).aestronglyMeasurable (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD_pt om)
    have hrp_le : (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hD2_bd :
        ∫ om, |D_x om| ^ 2 ∂μ ≤ (24 * C_tm + 3 * C_sp) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine (integral_mono hD2 hD_maj hD_pt).trans ?_
      have hi12 : Integrable (fun om ↦
          |posUpgradedGridVal T N Z' r (x + 1) om - Z' ((N : ℝ) ^ 2 * r) (x + 1) om| ^ 2 +
            |Z' ((N : ℝ) ^ 2 * r) (x + 1) om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ :=
        (hdiff_bd (x + 1) hx1).1.add (h_sp r hr_half x hx0).1
      rw [integral_const_mul,
        integral_add (μ := μ)
          (f := fun om ↦
            |posUpgradedGridVal T N Z' r (x + 1) om - Z' ((N : ℝ) ^ 2 * r) (x + 1) om| ^ 2 +
              |Z' ((N : ℝ) ^ 2 * r) (x + 1) om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2)
          (g := fun om ↦ |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2)
          hi12 (hdiff_bd x hx0).1,
        integral_add (μ := μ)
          (f := fun om ↦
            |posUpgradedGridVal T N Z' r (x + 1) om - Z' ((N : ℝ) ^ 2 * r) (x + 1) om| ^ 2)
          (g := fun om ↦ |Z' ((N : ℝ) ^ 2 * r) (x + 1) om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2)
          (hdiff_bd (x + 1) hx1).1 (h_sp r hr_half x hx0).1]
      nlinarith [(hdiff_bd (x + 1) hx1).2, (h_sp r hr_half x hx0).2, (hdiff_bd x hx0).2,
        mul_le_mul_of_nonneg_left hrp_le hCtm]
    have hS_pt : ∀ om, |S_x om| ^ 2 ≤
        8 * |posUpgradedGridVal T N Z' r x om| ^ 2 +
          2 * |posUpgradedGridVal T N Z' r (x + 1) om| ^ 2 := fun om ↦ by
      have hnn : 0 ≤ S_x om := by dsimp only [S_x]; positivity
      rw [abs_of_nonneg hnn]
      dsimp only [S_x]
      nlinarith [sq_nonneg (2 * |posUpgradedGridVal T N Z' r x om| -
        |posUpgradedGridVal T N Z' r (x + 1) om|)]
    have hS_maj : Integrable (fun om ↦
        8 * |posUpgradedGridVal T N Z' r x om| ^ 2 +
          2 * |posUpgradedGridVal T N Z' r (x + 1) om| ^ 2) μ :=
      ((hgrid_bd x hx0).1.const_mul 8).add ((hgrid_bd (x + 1) hx1).1.const_mul 2)
    have hS2 : Integrable (fun om ↦ |S_x om| ^ 2) μ :=
      hS_maj.mono' ((continuous_abs.measurable.comp_aemeasurable hm_S).pow_const
        2).aestronglyMeasurable (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hS_pt om)
    have hS2_bd : ∫ om, |S_x om| ^ 2 ∂μ ≤ 10 * C_grid := by
      refine (integral_mono hS2 hS_maj hS_pt).trans ?_
      rw [integral_add (μ := μ)
          (f := fun om ↦ 8 * |posUpgradedGridVal T N Z' r x om| ^ 2)
          (g := fun om ↦ 2 * |posUpgradedGridVal T N Z' r (x + 1) om| ^ 2)
          ((hgrid_bd x hx0).1.const_mul 8) ((hgrid_bd (x + 1) hx1).1.const_mul 2),
        integral_const_mul, integral_const_mul]
      linarith [(hgrid_bd x hx0).2, (hgrid_bd (x + 1) hx1).2]
    have hmul := integral_mul_le_L2_L2 hm_D hm_S hD2 hS2 hD2_bd hS2_bd
    have hnn_S : ∀ om, |D_x om| * S_x om = |D_x om * S_x om| := fun om ↦ by
      rw [abs_mul, (abs_of_nonneg (show 0 ≤ S_x om by dsimp only [S_x]; positivity) :
        |S_x om| = S_x om)]
    have hrt : Real.sqrt ((24 * C_tm + 3 * C_sp) * (N : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (10 * C_grid) =
        Real.sqrt (24 * C_tm + 3 * C_sp) * Real.sqrt (10 * C_grid) *
          (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((N : ℝ) ^ (-(1 / 2 : ℝ))),
        ← Real.rpow_mul hN_pos.le]
      norm_num; ring
    refine ⟨hmul.1.congr (.of_forall fun om ↦ (hnn_S om).symm), ?_⟩
    rw [integral_congr_ae (.of_forall fun om ↦ hnn_S om)]
    exact hmul.2.trans_eq hrt
  have hx_termB : ∀ x ∈ DiscreteHeat.latticeBox L,
      Integrable (fun om ↦
        |posUpgradedGridVal T N Z' r x om ^ 2 - Z' ((N : ℝ) ^ 2 * r) x om ^ 2|) μ ∧
      ∫ om, |posUpgradedGridVal T N Z' r x om ^ 2 - Z' ((N : ℝ) ^ 2 * r) x om ^ 2| ∂μ ≤
        Real.sqrt (4 * C_tm) * Real.sqrt (2 * C_grid + 2 * C_val) *
          (N : ℝ) ^ (-(3 / 8 : ℝ)) := fun x hx ↦ by
    let U_x : Ω → ℝ := fun om ↦
      posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om
    let V_x : Ω → ℝ := fun om ↦
      posUpgradedGridVal T N Z' r x om + Z' ((N : ℝ) ^ 2 * r) x om
    have hm_U : AEMeasurable U_x μ := (hm_grid x).sub (aemeasurable_Z'_of_upgraded hU hr0 x)
    have hm_V : AEMeasurable V_x μ := (hm_grid x).add (aemeasurable_Z'_of_upgraded hU hr0 x)
    have hV_pt : ∀ om, |V_x om| ^ 2 ≤
        2 * |posUpgradedGridVal T N Z' r x om| ^ 2 +
          2 * |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 := fun om ↦ by
      have htri : |V_x om| ≤
          |posUpgradedGridVal T N Z' r x om| + |Z' ((N : ℝ) ^ 2 * r) x om| :=
        abs_add_le _ _
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) htri 2,
        sq_nonneg (|posUpgradedGridVal T N Z' r x om| - |Z' ((N : ℝ) ^ 2 * r) x om|)]
    have hV_maj : Integrable (fun om ↦
        2 * |posUpgradedGridVal T N Z' r x om| ^ 2 +
          2 * |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ :=
      ((hgrid_bd x hx).1.const_mul 2).add ((h_val r hr_half x hx).1.const_mul 2)
    have hV2 : Integrable (fun om ↦ |V_x om| ^ 2) μ :=
      hV_maj.mono' ((continuous_abs.measurable.comp_aemeasurable hm_V).pow_const
        2).aestronglyMeasurable (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hV_pt om)
    have hV2_bd : ∫ om, |V_x om| ^ 2 ∂μ ≤ 2 * C_grid + 2 * C_val := by
      refine (integral_mono hV2 hV_maj hV_pt).trans ?_
      rw [integral_add ((hgrid_bd x hx).1.const_mul 2) ((h_val r hr_half x hx).1.const_mul 2),
        integral_const_mul, integral_const_mul]
      linarith [(hgrid_bd x hx).2, (h_val r hr_half x hx).2]
    have hmul := integral_mul_le_L2_L2 hm_U hm_V (hdiff_bd x hx).1 hV2 (hdiff_bd x hx).2 hV2_bd
    have hsq_eq : ∀ om, |U_x om * V_x om| =
        |posUpgradedGridVal T N Z' r x om ^ 2 - Z' ((N : ℝ) ^ 2 * r) x om ^ 2| := fun om ↦ by
      congr 1; dsimp only [U_x, V_x]; ring
    have hrt : Real.sqrt (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ))) *
        Real.sqrt (2 * C_grid + 2 * C_val) =
        Real.sqrt (4 * C_tm) * Real.sqrt (2 * C_grid + 2 * C_val) *
          (N : ℝ) ^ (-(3 / 8 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((N : ℝ) ^ (-(3 / 4 : ℝ))),
        ← Real.rpow_mul hN_pos.le]
      norm_num; ring
    refine ⟨hmul.1.congr (.of_forall hsq_eq), ?_⟩
    rw [← integral_congr_ae (.of_forall hsq_eq)]
    exact hmul.2.trans_eq hrt
  have hm_lhs : AEMeasurable (fun om ↦ |lineSpatialPairing
        (fun y ↦ patchedNarrowTimeInterpUpgraded hT Z' N₀ N om
          ⟨r, hε.trans_le hr.1, hr.2⟩ y ^ 2)
        (fun y ↦ φ y ^ 2) -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2|) μ := by
    have hm_Z'c : Measurable (patchedNarrowTimeInterpUpgraded hT Z' N₀ N) :=
      measurable_patchedNarrowTimeInterp_upgraded hT hU N₀
    have hc_sq : Continuous (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦
        lineSpatialPairing (fun y ↦ f ⟨r, hε.trans_le hr.1, hr.2⟩ y ^ 2)
          (fun y ↦ φ y ^ 2)) := by
      let sqMap : C(ℝ, ℝ) := ⟨fun y : ℝ ↦ y ^ 2, continuous_pow 2⟩
      let constSq : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → C(Unit, C(ℝ, ℝ)) :=
        fun f ↦ ContinuousMap.const Unit (sqMap.comp (f ⟨r, hε.trans_le hr.1, hr.2⟩))
      have hsq : Continuous constSq := by
        refine ContinuousMap.continuous_of_continuous_uncurry constSq ?_
        change Continuous (fun p : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × Unit ↦
          sqMap.comp (p.1 ⟨r, hε.trans_le hr.1, hr.2⟩))
        exact ((ContinuousMap.continuous_postcomp sqMap).comp
          (continuous_eval_const (⟨r, hε.trans_le hr.1, hr.2⟩ : Ioc (0 : ℝ) T))).comp
            continuous_fst
      exact (continuous_lineSpatialPairing_eval (X := Unit) () (hφ_cont.pow 2)
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -K₀) (b := K₀))
          fun z hz ↦ by
            rw [mem_Icc]; by_contra! hnot
            have hK : K₀ ≤ |z| := by
              rcases lt_or_ge z (-K₀) with h | h
              · exact le_trans (by linarith) (neg_le_abs z)
              · exact le_trans (by linarith [hnot h]) (le_abs_self z)
            exact hz (by simp [hsupp z hK]))).comp hsq
    have hm2 : AEMeasurable (fun om ↦ (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2) μ :=
      (Finset.aemeasurable_fun_sum _ fun x _ ↦
        ((aemeasurable_Z'_of_upgraded hU hr0 x).pow_const 2).const_mul _).const_mul _
    exact continuous_abs.measurable.comp_aemeasurable
      ((hc_sq.measurable.comp hm_Z'c).aemeasurable.sub hm2)
  have hpt : ∀ om, |lineSpatialPairing
        (fun y ↦ patchedNarrowTimeInterpUpgraded hT Z' N₀ N om
          ⟨r, hε.trans_le hr.1, hr.2⟩ y ^ 2)
        (fun y ↦ φ y ^ 2) -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2| ≤
      C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        |posUpgradedGridVal T N Z' r (x + 1) om - posUpgradedGridVal T N Z' r x om| *
          (2 * |posUpgradedGridVal T N Z' r x om| +
            |posUpgradedGridVal T N Z' r (x + 1) om|) +
      2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        posUpgradedGridVal T N Z' r x om ^ 2 +
      C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        |posUpgradedGridVal T N Z' r x om ^ 2 - Z' ((N : ℝ) ^ 2 * r) x om ^ 2| := fun om ↦ by
    have hsplit : lineSpatialPairing
        (fun y ↦ patchedNarrowTimeInterpUpgraded hT Z' N₀ N om
          ⟨r, hε.trans_le hr.1, hr.2⟩ y ^ 2)
        (fun y ↦ φ y ^ 2) -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2 =
      (lineSpatialPairing
          (fun y ↦ spatialLinearInterp N (posUpgradedGridVal T N Z' r · om) y ^ 2)
          (fun y ↦ φ y ^ 2) -
        (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) ^ 2 * posUpgradedGridVal T N Z' r x om ^ 2) +
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 *
          (posUpgradedGridVal T N Z' r x om ^ 2 - Z' ((N : ℝ) ^ 2 * r) x om ^ 2) := by
      rw [hZ'c_eq om]; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]; ring
    have hA := abs_lineSpatialPairing_spatialInterp_sq_sub_riemann_le_pos hK₀ hC₀ hC₁ hφ_cont
      hsupp hφ_bd hφ_lip hN (posUpgradedGridVal T N Z' r · om)
    have hB : |(N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 *
          (posUpgradedGridVal T N Z' r x om ^ 2 - Z' ((N : ℝ) ^ 2 * r) x om ^ 2)| ≤
        C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          |posUpgradedGridVal T N Z' r x om ^ 2 - Z' ((N : ℝ) ^ 2 * r) x om ^ 2| := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le), mul_comm (C₀ ^ 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        (inv_nonneg.mpr hN_pos.le)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [← sq_abs (φ _)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd _) 2
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hA hB)
  have h1i : Integrable (fun om ↦ C₀ ^ 2 * (N : ℝ)⁻¹ *
      ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        |posUpgradedGridVal T N Z' r (x + 1) om - posUpgradedGridVal T N Z' r x om| *
          (2 * |posUpgradedGridVal T N Z' r x om| +
            |posUpgradedGridVal T N Z' r (x + 1) om|)) μ :=
    (integrable_finsetSum _ fun x hx ↦ hx_termA x hx |>.1).const_mul _
  have h2i : Integrable (fun om ↦ 2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ *
      ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), posUpgradedGridVal T N Z' r x om ^ 2) μ :=
    (integrable_finsetSum _ fun x hx ↦ by
      simpa only [sq_abs] using (hgrid_bd x (hcell_sub x hx).1).1).const_mul _
  have h3i : Integrable (fun om ↦ C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
      |posUpgradedGridVal T N Z' r x om ^ 2 - Z' ((N : ℝ) ^ 2 * r) x om ^ 2|) μ :=
    (integrable_finsetSum _ fun x hx ↦ hx_termB x hx |>.1).const_mul _
  have hmaj : Integrable (fun om ↦
      C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        |posUpgradedGridVal T N Z' r (x + 1) om - posUpgradedGridVal T N Z' r x om| *
          (2 * |posUpgradedGridVal T N Z' r x om| + |posUpgradedGridVal T N Z' r (x + 1) om|) +
      2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        posUpgradedGridVal T N Z' r x om ^ 2 +
      C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        |posUpgradedGridVal T N Z' r x om ^ 2 - Z' ((N : ℝ) ^ 2 * r) x om ^ 2|) μ :=
    (h1i.add h2i).add h3i
  have hint : Integrable (fun om ↦ |lineSpatialPairing
        (fun y ↦ patchedNarrowTimeInterpUpgraded hT Z' N₀ N om
          ⟨r, hε.trans_le hr.1, hr.2⟩ y ^ 2)
        (fun y ↦ φ y ^ 2) -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2|) μ :=
    hmaj.mono' hm_lhs.aestronglyMeasurable (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt om)
  refine ⟨hint, (integral_mono hint hmaj hpt).trans ?_⟩
  rw [integral_add (μ := μ)
    (f := fun om ↦
      C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        |posUpgradedGridVal T N Z' r (x + 1) om - posUpgradedGridVal T N Z' r x om| *
          (2 * |posUpgradedGridVal T N Z' r x om| +
            |posUpgradedGridVal T N Z' r (x + 1) om|) +
      2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        posUpgradedGridVal T N Z' r x om ^ 2)
    (g := fun om ↦ C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
      |posUpgradedGridVal T N Z' r x om ^ 2 - Z' ((N : ℝ) ^ 2 * r) x om ^ 2|)
    (h1i.add h2i) h3i,
    integral_add (μ := μ)
      (f := fun om ↦ C₀ ^ 2 * (N : ℝ)⁻¹ *
        ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
          |posUpgradedGridVal T N Z' r (x + 1) om - posUpgradedGridVal T N Z' r x om| *
            (2 * |posUpgradedGridVal T N Z' r x om| +
              |posUpgradedGridVal T N Z' r (x + 1) om|))
      (g := fun om ↦ 2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ *
        ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), posUpgradedGridVal T N Z' r x om ^ 2)
      h1i h2i,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun x hx ↦ hx_termA x hx |>.1),
    integral_finsetSum _ (fun x hx ↦ by
      simpa only [sq_abs] using (hgrid_bd x (hcell_sub x hx).1).1),
    integral_finsetSum _ (fun x hx ↦ hx_termB x hx |>.1)]
  have hcard_box : ((DiscreteHeat.latticeBox L).card : ℝ) ≤ (2 * K₀ + 7) * (N : ℝ) :=
    latticeBox_card_le hK₀ hN
  have hcard_cell :
      ((Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1)).card : ℝ) ≤ (2 * K₀ + 7) * (N : ℝ) := by
    have hsub :
        Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1) ⊆ DiscreteHeat.latticeBox L := fun x hx ↦
      (hcell_sub x hx).1
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcard_box
  have hsumA : C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        ∫ om, |posUpgradedGridVal T N Z' r (x + 1) om - posUpgradedGridVal T N Z' r x om| *
          (2 * |posUpgradedGridVal T N Z' r x om| +
            |posUpgradedGridVal T N Z' r (x + 1) om|) ∂μ ≤
      (2 * K₀ + 7) * (C₀ ^ 2 * (Real.sqrt (24 * C_tm + 3 * C_sp) * Real.sqrt (10 * C_grid) *
        (N : ℝ) ^ (-(1 / 4 : ℝ)))) := by
    have hle := Finset.sum_le_sum fun x hx ↦ (hx_termA x hx).2
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C₀ ^ 2 * (N : ℝ)⁻¹)
    calc _ ≤ C₀ ^ 2 * (N : ℝ)⁻¹ * (((Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1)).card : ℝ) *
          (Real.sqrt (24 * C_tm + 3 * C_sp) * Real.sqrt (10 * C_grid) *
            (N : ℝ) ^ (-(1 / 4 : ℝ)))) := h1
      _ ≤ C₀ ^ 2 * (N : ℝ)⁻¹ * (((2 * K₀ + 7) * (N : ℝ)) *
          (Real.sqrt (24 * C_tm + 3 * C_sp) * Real.sqrt (10 * C_grid) *
            (N : ℝ) ^ (-(1 / 4 : ℝ)))) := by gcongr
      _ = _ := by field_simp [hN_pos.ne']
  have hsumG :
      2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        ∫ om, posUpgradedGridVal T N Z' r x om ^ 2 ∂μ ≤
      (2 * K₀ + 7) * (2 * C₀ * C₁ * C_grid * (N : ℝ)⁻¹) := by
    have hle : ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        ∫ om, posUpgradedGridVal T N Z' r x om ^ 2 ∂μ ≤
        ∑ _x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), C_grid := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      simpa only [sq_abs] using (hgrid_bd x (hcell_sub x hx).1).2
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have h1 := mul_le_mul_of_nonneg_left hle
      (by positivity : 0 ≤ 2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹)
    calc _ ≤ 2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ *
          (((Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1)).card : ℝ) * C_grid) := h1
      _ ≤ 2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ *
            (((2 * K₀ + 7) * (N : ℝ)) * C_grid) := by gcongr
      _ = _ := by field_simp [hN_pos.ne']
  have hsumB : C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        ∫ om, |posUpgradedGridVal T N Z' r x om ^ 2 - Z' ((N : ℝ) ^ 2 * r) x om ^ 2| ∂μ ≤
      (2 * K₀ + 7) * (C₀ ^ 2 * (Real.sqrt (4 * C_tm) * Real.sqrt (2 * C_grid + 2 * C_val) *
        (N : ℝ) ^ (-(3 / 8 : ℝ)))) := by
    have hle := Finset.sum_le_sum fun x hx ↦ (hx_termB x hx).2
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C₀ ^ 2 * (N : ℝ)⁻¹)
    calc _ ≤ C₀ ^ 2 * (N : ℝ)⁻¹ * (((DiscreteHeat.latticeBox L).card : ℝ) *
          (Real.sqrt (4 * C_tm) * Real.sqrt (2 * C_grid + 2 * C_val) *
            (N : ℝ) ^ (-(3 / 8 : ℝ)))) := h1
      _ ≤ C₀ ^ 2 * (N : ℝ)⁻¹ * (((2 * K₀ + 7) * (N : ℝ)) *
          (Real.sqrt (4 * C_tm) * Real.sqrt (2 * C_grid + 2 * C_val) *
            (N : ℝ) ^ (-(3 / 8 : ℝ)))) := by gcongr
      _ = _ := by field_simp [hN_pos.ne']
  linarith only [hsumA, hsumG, hsumB]

theorem tendsto_shePosQuadMartingale_sub_rescaledQuadBox_diff_L1
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    {ε : ℝ} (hε : 0 < ε) (hεT : ε < T)
    (hErr : HasMicroscopicErrorVanishingOn ε T P D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCE : 0 ≤ C_E)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    (N₀ : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      (∀ z : ℝ, K₀ ≤ |z| → φ z = 0 ∧ deriv (deriv φ) z = 0) ∧
      ∀ t ∈ Icc ε T,
        Tendsto (fun N : ℕ ↦ ∫ om,
          |shePosQuadMartingale α lam ε
              (patchedNarrowTimeInterpUpgraded hT (Z' N) N₀ N) φ t om -
            ((rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om -
                rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) ε om) ^ 2 -
              (rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) t om -
                rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) ε om))| ∂P N)
          atTop (𝓝 0) := by
  obtain ⟨K₀, hK₀, hout₂, hlin⟩ :=
    tendsto_shePosLinearMartingale_sub_rescaledHeatMartBox_diff_L2
      hα hT hSemi hε hεT hErr hMom hCD Good Z' D' E' hU_ev N₀ hφ hsupp
  obtain ⟨_, C₀, C₁, _, _, _, hC₀, hC₁, _, _, _, _, hbd, hlip, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  obtain ⟨C_val, C_sp, C_tm, hCval, hCsp, hCtm, hZ'_L2⟩ :=
    narrowWedge_Z'_L2_bounds hα hT hSemi hMom Good Z' D' E' hU_ev hε hεT hK₀
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (aemeasurable_semimartingale_point hSemi)
  let N_am := max N₀ N₁
  have hZ_am : ∀ N : ℕ, N_am ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N) :=
    fun N hN ↦ hN₁ N ((le_max_right _ _).trans hN)
  obtain ⟨M_lin, _, hMlin_nn, _, hMart_unif⟩ :=
    patchedNarrowTimeInterp_pos_martingale_unif_bounds hT hZ_am hMom hε hεT α lam hφ hsupp
  obtain ⟨κ₂, hκ₂, C₂', hC₂', hM4_ev⟩ := hMom 2 (by omega)
  let C_p4 : ℝ := C₂' * ((ε / 2) ^ 2)⁻¹ * Real.exp (4 * κ₂ * (K₀ + 3))
  have hCp4 : 0 ≤ C_p4 := by dsimp only [C_p4]; positivity
  refine ⟨K₀, hK₀, hout₂, fun t ht ↦ ?_⟩
  have hcov_err := tendsto_pos_upgraded_cov_L1_zero hT hMom hε hεT hErr hCE
    Good Z' D' E' hU_ev hφ hsupp ht
  let C_grid : ℝ := 2 * C_val + 8 * C_tm
  let A_q : ℝ := (2 * K₀ + 7) *
    (C₀ ^ 2 * Real.sqrt (24 * C_tm + 3 * C_sp) * Real.sqrt (10 * C_grid))
  let B_q : ℝ := (2 * K₀ + 7) * (2 * C₀ * C₁ * C_grid)
  let D_q : ℝ := (2 * K₀ + 7) *
    (C₀ ^ 2 * Real.sqrt (4 * C_tm) * Real.sqrt (2 * C_grid + 2 * C_val))
  have h_err_eq : ∀ N : ℕ, (2 * K₀ + 7) *
      (C₀ ^ 2 * (Real.sqrt (24 * C_tm + 3 * C_sp) * Real.sqrt (10 * C_grid) *
        (N : ℝ) ^ (-(1 / 4 : ℝ))) +
        2 * C₀ * C₁ * C_grid * (N : ℝ)⁻¹ +
        C₀ ^ 2 * (Real.sqrt (4 * C_tm) * Real.sqrt (2 * C_grid + 2 * C_val) *
          (N : ℝ) ^ (-(3 / 8 : ℝ)))) =
      A_q * (N : ℝ) ^ (-(1 / 4 : ℝ)) + B_q * (N : ℝ)⁻¹ +
        D_q * (N : ℝ) ^ (-(3 / 8 : ℝ)) :=
    fun N ↦ by dsimp only [A_q, B_q, D_q]; ring
  let errQ : ℕ → ℝ := fun N ↦
    A_q * (N : ℝ) ^ (-(1 / 4 : ℝ)) + B_q * (N : ℝ)⁻¹ + D_q * (N : ℝ) ^ (-(3 / 8 : ℝ))
  have herrQ_nn : ∀ N : ℕ, 0 ≤ errQ N := fun N ↦ by
    dsimp only [errQ, A_q, B_q, D_q, C_grid]; positivity
  have herrQ_lim : Tendsto errQ atTop (𝓝 0) := by
    have h14 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h38 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(3 / 8 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop
    simpa [errQ] using ((h14.const_mul A_q).add (h1.const_mul B_q)).add (h38.const_mul D_q)
  have hlin_t := hlin t ht
  let d_lin : ℕ → ℝ := fun N ↦ ∫ om,
    (shePosLinearMartingale α ε (patchedNarrowTimeInterpUpgraded hT (Z' N) N₀ N) φ t om -
      (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om -
        rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) ε om)) ^ 2 ∂P N
  let N_thr : ℕ := max N_am (Nat.ceil (2 * T / ε))
  have h_ev : ∀ᶠ N : ℕ in atTop,
      ∫ om, |shePosQuadMartingale α lam ε
          (patchedNarrowTimeInterpUpgraded hT (Z' N) N₀ N) φ t om -
        ((rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om -
            rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) ε om) ^ 2 -
          (rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) t om -
            rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) ε om))| ∂P N ≤
        2 * Real.sqrt (d_lin N) * Real.sqrt (1 + M_lin) + d_lin N +
        lam ^ 2 * ((T - ε) * errQ N) +
        ∫ om, |∫ r in ε..t,
          microscopicCovErrorPairing N φ
            (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| ∂P N := by
    filter_upwards [eventually_ge_atTop N_thr, hU_ev, hZ'_L2, hMart_unif, hM4_ev] with
      N hNthr ⟨hN, hU⟩ ⟨_, h_val, h_sp, h_tm⟩ hMartN hM4
    have hNam : N_am ≤ N := (le_max_left _ _).trans hNthr
    have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hNam
    have hN_ceil : 2 * T / ε ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hNthr)
    have haN_half : posStartTime T N ≤ ε / 2 := posStartTime_le_half hT hε hN_ceil
    have hstep_half : (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ ε / 2 :=
      posTimeStep_le_half hT hε hN_ceil
    have haN_le_ε : posStartTime T N ≤ ε := haN_half.trans (by linarith)
    have haN_pos := posStartTime_pos hT N
    have haN_lt := posStartTime_lt hT N
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    let Z'c := patchedNarrowTimeInterpUpgraded hT (Z' N) N₀ N
    let M_she : Ω N → ℝ := shePosLinearMartingale α ε Z'c φ t
    let M_disc : Ω N → ℝ := fun om ↦
      rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om -
      rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) ε om
    have hm_Z'c : Measurable Z'c := measurable_patchedNarrowTimeInterp_upgraded hT hU N₀
    have hm_Mshe : AEMeasurable M_she (P N) :=
      ((continuous_shePosLinearMartingale α ε hφ hsupp ⟨hε, ht.1, ht.2⟩).measurable.comp
        hm_Z'c).aemeasurable
    have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hε.le.trans ht.1, ht.2⟩
    have hε0 : ε ∈ Icc (0 : ℝ) T := ⟨hε.le, hεT.le⟩
    have hMt2 := (rescaledHeatMartBox_memLp_and_martingale hU φ K₀).1 t ht0
    have hMε2 := (rescaledHeatMartBox_memLp_and_martingale hU φ K₀).1 ε hε0
    have hMdisc2 : MemLp M_disc 2 (P N) := hMt2.sub hMε2
    have hm_Mdisc : AEMeasurable M_disc (P N) := hMdisc2.aestronglyMeasurable.aemeasurable
    have hae_Z'c_aux := patchedNarrowTimeInterpUpgraded_ae_eq hT hU (fun _ ↦ Z N) rfl N₀
    have hpatch_eq : patchedNarrowTimeInterp hT (fun _ ↦ Z N) N₀ N =
        patchedNarrowTimeInterp hT Z N_am N := by
      ext om s y
      simp only [patchedNarrowTimeInterp_def, hN₀, hNam, ↓reduceIte]
    have hae_Mshe : M_she =ᵐ[P N]
        shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N_am N) φ t :=
      hae_Z'c_aux.mono fun om hom ↦ by
        dsimp only [M_she, Z'c]
        rw [shePosLinearMartingale_of_mem α ε _ φ ⟨hε, ht.1, ht.2⟩,
          shePosLinearMartingale_of_mem α ε _ φ ⟨hε, ht.1, ht.2⟩]
        have hom' : patchedNarrowTimeInterpUpgraded hT (Z' N) N₀ N om =
            patchedNarrowTimeInterp hT Z N_am N om := by rw [hom, hpatch_eq]
        simp only [hom']
    have hMshe4 : Integrable (fun om ↦ |M_she om| ^ 4) (P N) ∧
        ∫ om, |M_she om| ^ 4 ∂P N ≤ M_lin := by
      have h4 := (hMartN t ht).1
      have hae4 : (fun om ↦ |shePosLinearMartingale α ε
          (patchedNarrowTimeInterp hT Z N_am N) φ t om| ^ 4) =ᵐ[P N]
          fun om ↦ |M_she om| ^ 4 := hae_Mshe.mono fun om hom ↦ by dsimp only; rw [hom]
      exact ⟨h4.congr hae4, (integral_congr_ae hae4.symm).trans_le (hMartN t ht).2.1⟩
    have hMshe2 : Integrable (fun om ↦ |M_she om| ^ 2) (P N) ∧
        ∫ om, |M_she om| ^ 2 ∂P N ≤ 1 + M_lin := by
      have hpt2 : ∀ om, |M_she om| ^ 2 ≤ 1 + |M_she om| ^ 4 := fun om ↦ by
        have hid : 1 + |M_she om| ^ 4 - |M_she om| ^ 2 =
            (|M_she om| ^ 2 - 1 / 2) ^ 2 + 3 / 4 := by ring
        linarith only [sq_nonneg (|M_she om| ^ 2 - 1 / 2), hid]
      have hmaj : Integrable (fun om ↦ 1 + |M_she om| ^ 4) (P N) :=
        (integrable_const 1).add hMshe4.1
      have hi2 : Integrable (fun om ↦ |M_she om| ^ 2) (P N) :=
        hmaj.mono' ((continuous_abs.measurable.comp_aemeasurable hm_Mshe).pow_const
          2).aestronglyMeasurable (.of_forall fun om ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt2 om)
      refine ⟨hi2, (integral_mono hi2 hmaj hpt2).trans ?_⟩
      rw [integral_add (integrable_const 1) hMshe4.1, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
      linarith [hMshe4.2]
    have hdiff2 : Integrable (fun om ↦ |M_she om - M_disc om| ^ 2) (P N) := by
      simpa only [sq_abs, Pi.sub_apply] using
        ((memLp_two_iff_integrable_sq hm_Mshe.aestronglyMeasurable).mpr
          (by simpa only [sq_abs] using hMshe2.1) |>.sub hMdisc2).integrable_sq
    have hmul_M : Integrable (fun om ↦ |(M_she om - M_disc om) * M_she om|) (P N) ∧
        ∫ om, |(M_she om - M_disc om) * M_she om| ∂P N ≤
          Real.sqrt (d_lin N) * Real.sqrt (1 + M_lin) :=
      integral_mul_le_L2_L2 (hm_Mshe.sub hm_Mdisc) hm_Mshe hdiff2 hMshe2.1
        (le_of_eq (integral_congr_ae (.of_forall fun _ ↦ sq_abs _))) hMshe2.2
    let F_q : ℝ → Ω N → ℝ := fun r om ↦
      (if hr : r ∈ Icc ε T then
        lineSpatialPairing (fun y ↦ Z'c om ⟨r, hε.trans_le hr.1, hr.2⟩ y ^ 2)
          (fun y ↦ φ y ^ 2) else 0) -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * r) x om ^ 2
    have hFq_jm : Measurable (fun p : Icc ε T × Ω N ↦ F_q p.1.1 p.2) := by
      have h_eq : (fun p : Icc ε T × Ω N ↦ F_q p.1.1 p.2) =
          fun p : Icc ε T × Ω N ↦
            lineSpatialPairing (fun y ↦ Z'c p.2 ⟨p.1.1, hε.trans_le p.1.2.1, p.1.2.2⟩ y ^ 2)
              (fun y ↦ φ y ^ 2) -
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * p.1.1) x p.2 ^ 2 := by
        ext ⟨r, om⟩; dsimp only [F_q]; rw [dite_eq_left r.2]
      rw [h_eq]
      have hc_ev : Continuous (fun q : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × Icc ε T ↦
          lineSpatialPairing (fun y ↦ q.1 ⟨q.2.1, hε.trans_le q.2.2.1, q.2.2.2⟩ y ^ 2)
            (fun y ↦ φ y ^ 2)) := by
        let sqMap : C(ℝ, ℝ) := ⟨fun y : ℝ ↦ y ^ 2, continuous_pow 2⟩
        let constSqQ :
            C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × Icc ε T → C(Unit, C(ℝ, ℝ)) :=
          fun q ↦ ContinuousMap.const Unit
            (sqMap.comp (q.1 ⟨q.2.1, hε.trans_le q.2.2.1, q.2.2.2⟩))
        have hsq : Continuous constSqQ := by
          refine ContinuousMap.continuous_of_continuous_uncurry constSqQ ?_
          change Continuous (fun p :
              (C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × Icc ε T) × Unit ↦
            sqMap.comp (p.1.1 ⟨p.1.2.1, hε.trans_le p.1.2.2.1, p.1.2.2.2⟩))
          have hincl : Continuous (fun q : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × Icc ε T ↦
              (q.1, (⟨q.2.1, hε.trans_le q.2.2.1, q.2.2.2⟩ : Ioc (0 : ℝ) T))) :=
            continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
          exact ((ContinuousMap.continuous_postcomp sqMap).comp
            (continuous_eval.comp hincl)).comp continuous_fst
        exact (continuous_lineSpatialPairing_eval (X := Unit) () (hφ.continuous.pow 2)
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -K₀) (b := K₀))
            fun z hz ↦ by
              rw [mem_Icc]; by_contra! hnot
              have hK : K₀ ≤ |z| := by
                rcases lt_or_ge z (-K₀) with h | h
                · exact le_trans (by linarith) (neg_le_abs z)
                · exact le_trans (by linarith [hnot h]) (le_abs_self z)
              exact hz (by simp [(hout₂ z hK).1]))).comp hsq
      have hm1 : Measurable (fun p : Icc ε T × Ω N ↦
          lineSpatialPairing (fun y ↦ Z'c p.2 ⟨p.1.1, hε.trans_le p.1.2.1, p.1.2.2⟩ y ^ 2)
            (fun y ↦ φ y ^ 2)) :=
        hc_ev.measurable.comp ((hm_Z'c.comp measurable_snd).prodMk measurable_fst)
      have hscale : Measurable (fun p : Icc ε T × Ω N ↦
          ((⟨(N : ℝ) ^ 2 * p.1.1, mul_nonneg (sq_nonneg _) (hε.le.trans p.1.2.1),
            mul_le_mul_of_nonneg_left p.1.2.2 (sq_nonneg _)⟩ :
            Icc (0 : ℝ) ((N : ℝ) ^ 2 * T)), p.2)) := by
        have hc : Continuous (fun r : Icc ε T ↦
            (⟨(N : ℝ) ^ 2 * r.1, mul_nonneg (sq_nonneg _) (hε.le.trans r.2.1),
              mul_le_mul_of_nonneg_left r.2.2 (sq_nonneg _)⟩ :
              Icc (0 : ℝ) ((N : ℝ) ^ 2 * T))) :=
          (continuous_const.mul continuous_subtype_val).subtype_mk _
        exact (hc.measurable.comp measurable_fst).prodMk measurable_snd
      have hm2_x : ∀ x : ℤ, Measurable (fun p : Icc ε T × Ω N ↦
          φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * p.1.1) x p.2 ^ 2) := fun x ↦ by
        have hcomp : Measurable (fun p : Icc ε T × Ω N ↦ Z' N ((N : ℝ) ^ 2 * p.1.1) x p.2) :=
          (jointMeasurable_Z'_of_upgraded hU (mul_nonneg (sq_nonneg _) hT.le)
            le_rfl le_rfl x).comp hscale
        exact (hcomp.pow_const 2).const_mul _
      have hm2 : Measurable (fun p : Icc ε T × Ω N ↦
          (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * p.1.1) x p.2 ^ 2) :=
        (Finset.measurable_fun_sum _ fun x _ ↦ hm2_x x).const_mul _
      exact hm1.sub hm2
    have hFq_cad : ∀ om, IsCadlag (fun r : Icc ε T ↦ F_q r.1 om) := fun om ↦ by
      have heq : (fun r : Icc ε T ↦ F_q r.1 om) =
          fun r : Icc ε T ↦
            lineSpatialPairing (fun y ↦ Z'c om ⟨r.1, hε.trans_le r.2.1, r.2.2⟩ y ^ 2)
              (fun y ↦ φ y ^ 2) -
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * r.1) x om ^ 2 := by
        ext r; dsimp only [F_q]; rw [dite_eq_left r.2]
      rw [heq]
      have hZ'c_sq : Continuous (fun r : Icc ε T ↦
          lineSpatialPairing (fun y ↦ Z'c om ⟨r.1, hε.trans_le r.2.1, r.2.2⟩ y ^ 2)
            (fun y ↦ φ y ^ 2)) := by
        let sqMap : C(ℝ, ℝ) := ⟨fun y : ℝ ↦ y ^ 2, continuous_pow 2⟩
        let constSqR2 : Icc ε T → C(Unit, C(ℝ, ℝ)) := fun r ↦
          ContinuousMap.const Unit (sqMap.comp (Z'c om ⟨r.1, hε.trans_le r.2.1, r.2.2⟩))
        have hsq : Continuous constSqR2 := by
          refine ContinuousMap.continuous_of_continuous_uncurry constSqR2 ?_
          change Continuous (fun p : Icc ε T × Unit ↦
            sqMap.comp (Z'c om ⟨p.1.1, hε.trans_le p.1.2.1, p.1.2.2⟩))
          have hincl : Continuous (fun r : Icc ε T ↦
              (⟨r.1, hε.trans_le r.2.1, r.2.2⟩ : Ioc (0 : ℝ) T)) :=
            continuous_subtype_val.subtype_mk _
          exact ((ContinuousMap.continuous_postcomp sqMap).comp
            ((Z'c om).continuous.comp hincl)).comp continuous_fst
        exact (continuous_lineSpatialPairing_eval (X := Unit) () (hφ.continuous.pow 2)
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -K₀) (b := K₀))
            fun z hz ↦ by
              rw [mem_Icc]; by_contra! hnot
              have hK : K₀ ≤ |z| := by
                rcases lt_or_ge z (-K₀) with h | h
                · exact le_trans (by linarith) (neg_le_abs z)
                · exact le_trans (by linarith [hnot h]) (le_abs_self z)
              exact hz (by simp [(hout₂ z hK).1]))).comp hsq
      refine hZ'c_sq.isCadlag.sub (isCadlag_const_mul _ (isCadlag_finset_sum _ fun x _ ↦
        isCadlag_const_mul _ ?_))
      have hcad_Z := isCadlag_restrict_Icc (Icc_subset_Icc hε.le le_rfl)
        (fun r ↦ Z' N ((N : ℝ) ^ 2 * r) x om)
        (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl
          (fun u ↦ Z' N u x om) (hU.Z'_cad om x))
      have hsq_eq : (fun r : Icc ε T ↦ Z' N ((N : ℝ) ^ 2 * r.1) x om ^ 2) =
          (fun s : Icc ε T ↦ Z' N ((N : ℝ) ^ 2 * s.1) x om) *
            fun s : Icc ε T ↦ Z' N ((N : ℝ) ^ 2 * s.1) x om :=
        funext fun _ ↦ sq _
      rw [hsq_eq]; exact hcad_Z.mul hcad_Z
    have hFq_L1 : ∀ r ∈ Icc ε T,
        Integrable (fun om ↦ |F_q r om| ^ 1) (P N) ∧
        ∫ om, |F_q r om| ^ 1 ∂P N ≤ errQ N := fun r hr ↦ by
      have hstep := lineSpatialPairing_pos_sq_sub_riemann_L1_le hT hN hU hε hK₀ hC₀ hC₁ hCval
        hCsp hCtm hφ.continuous (fun z hz ↦ (hout₂ z hz).1) (fun z ↦ (hbd z).1) hlip
        haN_half hstep_half h_val h_sp h_tm N₀ hN₀ hr
      have heq_r : (fun om ↦ |F_q r om| ^ 1) = fun om ↦ |lineSpatialPairing
          (fun y ↦ Z'c om ⟨r, hε.trans_le hr.1, hr.2⟩ y ^ 2) (fun y ↦ φ y ^ 2) -
          (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * r) x om ^ 2| := by
        ext om; dsimp only [F_q]; rw [dite_eq_left hr, pow_one]
      rw [heq_r]
      exact ⟨hstep.1, hstep.2.trans_eq (h_err_eq N)⟩
    have hFq_int_bd := measurable_and_integral_intervalIntegral_abs_pow_le (q := 1) hεT.le
      le_rfl hFq_jm hFq_cad (fun r hr ↦ (hFq_L1 r hr).1) (herrQ_nn N)
      (fun r hr ↦ (hFq_L1 r hr).2)
    have hdiff_pt : ∀ om,
        |shePosQuadMartingale α lam ε Z'c φ t om -
          (M_disc om ^ 2 -
            (rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) t om -
              rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) ε om))| ≤
        2 * |(M_she om - M_disc om) * M_she om| + |M_she om - M_disc om| ^ 2 +
          lam ^ 2 * (∫ r in ε..T, |F_q r om|) +
          |∫ r in ε..t,
            microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| :=
      fun om ↦ by
        have hsub_cov := rescaledCovIntegralBox_sub_eq hN hU hK₀
          (fun z hz ↦ (hout₂ z hz).1) hε0 ht0 om
        have hM_alg : M_she om ^ 2 - M_disc om ^ 2 =
            2 * ((M_she om - M_disc om) * M_she om) - (M_she om - M_disc om) ^ 2 := by ring
        have hii_cov1 : IntervalIntegrable (fun r ↦
            lineSpatialPairing (if hr : r ∈ Ioc (0 : ℝ) T then
              fun y ↦ Z'c om ⟨r, hr⟩ y ^ 2 else 0) (fun y ↦ φ y ^ 2)) volume ε t := by
          let sqMap : C(ℝ, ℝ) := ⟨fun y : ℝ ↦ y ^ 2, continuous_pow 2⟩
          have hc_sq : Continuous (fun r : Icc ε T ↦
              lineSpatialPairing (if hr : r.1 ∈ Ioc (0 : ℝ) T then
                fun y ↦ Z'c om ⟨r.1, hr⟩ y ^ 2 else 0) (fun y ↦ φ y ^ 2)) := by
            have heq : (fun r : Icc ε T ↦ lineSpatialPairing
                (if hr : r.1 ∈ Ioc (0 : ℝ) T then fun y ↦ Z'c om ⟨r.1, hr⟩ y ^ 2 else 0)
                (fun y ↦ φ y ^ 2)) = fun r : Icc ε T ↦
                  lineSpatialPairing (fun y ↦ Z'c om ⟨r.1, hε.trans_le r.2.1, r.2.2⟩ y ^ 2)
                    (fun y ↦ φ y ^ 2) := by
              ext r; rw [dite_eq_left ⟨hε.trans_le r.2.1, r.2.2⟩]
            rw [heq]
            let constSqR : Icc ε T → C(Unit, C(ℝ, ℝ)) := fun r ↦
              ContinuousMap.const Unit (sqMap.comp (Z'c om ⟨r.1, hε.trans_le r.2.1, r.2.2⟩))
            have hsq : Continuous constSqR := by
              have hincl : Continuous (fun r : Icc ε T ↦
                  (⟨r.1, hε.trans_le r.2.1, r.2.2⟩ : Ioc (0 : ℝ) T)) :=
                continuous_subtype_val.subtype_mk _
              exact ContinuousMap.continuous_of_continuous_uncurry constSqR
                (((ContinuousMap.continuous_postcomp sqMap).comp
                  ((Z'c om).continuous.comp hincl)).comp continuous_fst)
            exact (continuous_lineSpatialPairing_eval (X := Unit) () (hφ.continuous.pow 2)
              (HasCompactSupport.of_support_subset_isCompact
                (isCompact_Icc (a := -K₀) (b := K₀)) fun z hz ↦ by
                  rw [mem_Icc]; by_contra! hnot
                  have hK : K₀ ≤ |z| := by
                    rcases lt_or_ge z (-K₀) with h | h
                    · exact le_trans (by linarith) (neg_le_abs z)
                    · exact le_trans (by linarith [hnot h]) (le_abs_self z)
                  exact hz (by simp [(hout₂ z hK).1]))).comp hsq
          exact DiscreteHeat.intervalIntegrable_of_isCadlag hc_sq.isCadlag ⟨le_rfl, hεT.le⟩ ht
        have hii_cov2 : IntervalIntegrable (fun r ↦
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * r) x om ^ 2) volume ε t := by
          have hcad2 : IsCadlag (fun r : Icc ε T ↦
              (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
                φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * r.1) x om ^ 2) := by
            refine isCadlag_const_mul _ (isCadlag_finset_sum _ fun x _ ↦
              isCadlag_const_mul _ ?_)
            have hcad_Z := isCadlag_restrict_Icc (Icc_subset_Icc hε.le le_rfl)
              (fun r ↦ Z' N ((N : ℝ) ^ 2 * r) x om)
              (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl
                (fun u ↦ Z' N u x om) (hU.Z'_cad om x))
            have hsq_eq : (fun r : Icc ε T ↦ Z' N ((N : ℝ) ^ 2 * r.1) x om ^ 2) =
                (fun s : Icc ε T ↦ Z' N ((N : ℝ) ^ 2 * s.1) x om) *
                  fun s : Icc ε T ↦ Z' N ((N : ℝ) ^ 2 * s.1) x om :=
              funext fun _ ↦ sq _
            rw [hsq_eq]; exact hcad_Z.mul hcad_Z
          exact DiscreteHeat.intervalIntegrable_of_isCadlag hcad2 ⟨le_rfl, hεT.le⟩ ht
        have hFq_ii_εT : IntervalIntegrable (fun r ↦ |F_q r om|) volume ε T :=
          (DiscreteHeat.intervalIntegrable_of_isCadlag (hFq_cad om)
            ⟨le_rfl, hεT.le⟩ ⟨hεT.le, le_rfl⟩).abs
        have hsplit : shePosQuadMartingale α lam ε Z'c φ t om -
              (M_disc om ^ 2 -
                (rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) t om -
                  rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) ε om)) =
            (2 * ((M_she om - M_disc om) * M_she om) - (M_she om - M_disc om) ^ 2) -
              lam ^ 2 * (∫ r in ε..t, F_q r om) +
              ∫ r in ε..t,
                microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om) := by
          rw [shePosQuadMartingale_of_mem α lam ε Z'c φ ⟨hε, ht.1, ht.2⟩ om]
          change M_she om ^ 2 - lam ^ 2 * _ - _ = _
          rw [hsub_cov]
          have hsub_eq : (∫ r in ε..t, F_q r om) =
              (∫ r in ε..t, lineSpatialPairing
                (if hr : r ∈ Ioc (0 : ℝ) T then fun y ↦ Z'c om ⟨r, hr⟩ y ^ 2 else 0)
                (fun y ↦ φ y ^ 2)) -
              ∫ r in ε..t, (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
                φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * r) x om ^ 2 := by
            have hFq_eq : (fun r : ℝ ↦ if hr : r ∈ Icc ε T then F_q r om else 0) =
                fun r ↦
                  (if hr : r ∈ Icc ε T then lineSpatialPairing
                    (if hr' : r ∈ Ioc (0 : ℝ) T then fun y ↦ Z'c om ⟨r, hr'⟩ y ^ 2 else 0)
                    (fun y ↦ φ y ^ 2) else 0) -
                  (if hr : r ∈ Icc ε T then (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
                    φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * r) x om ^ 2 else 0) := by
              ext r; dsimp only [F_q]
              split_ifs with h1 h2
              · simp
              · exact False.elim (h2 ⟨hε.trans_le h1.1, h1.2⟩)
              · simp
            have hint_sub : ∫ r in ε..t, F_q r om =
                ∫ r in ε..t, if hr : r ∈ Icc ε T then F_q r om else 0 := by
              refine intervalIntegral.integral_congr fun r hr ↦ ?_
              rw [Set.uIcc_of_le ht.1] at hr
              have h1 : r ∈ Icc ε T := ⟨hr.1, hr.2.trans ht.2⟩
              simp only [h1, ↓reduceDIte]
            have hint1 : ∫ r in ε..t, lineSpatialPairing
                (if hr : r ∈ Ioc (0 : ℝ) T then fun y ↦ Z'c om ⟨r, hr⟩ y ^ 2 else 0)
                (fun y ↦ φ y ^ 2) =
                ∫ r in ε..t, if hr : r ∈ Icc ε T then lineSpatialPairing
                  (if hr' : r ∈ Ioc (0 : ℝ) T then fun y ↦ Z'c om ⟨r, hr'⟩ y ^ 2 else 0)
                  (fun y ↦ φ y ^ 2) else 0 := by
              refine intervalIntegral.integral_congr fun r hr ↦ ?_
              rw [Set.uIcc_of_le ht.1] at hr
              have h1 : r ∈ Icc ε T := ⟨hr.1, hr.2.trans ht.2⟩
              have h2 : r ∈ Ioc (0 : ℝ) T := ⟨hε.trans_le hr.1, hr.2.trans ht.2⟩
              simp only [h1, h2, ↓reduceDIte]
            have hint2 : ∫ r in ε..t, (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
                φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * r) x om ^ 2 =
                ∫ r in ε..t, if hr : r ∈ Icc ε T then
                  (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
                    φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' N ((N : ℝ) ^ 2 * r) x om ^ 2 else 0 := by
              refine intervalIntegral.integral_congr fun r hr ↦ ?_
              rw [Set.uIcc_of_le ht.1] at hr
              have h1 : r ∈ Icc ε T := ⟨hr.1, hr.2.trans ht.2⟩
              simp only [h1, ↓reduceDIte]
            rw [hint_sub, hFq_eq, hint1, hint2]
            exact intervalIntegral.integral_sub
              (hii_cov1.congr fun r hr ↦ by
                rw [Set.uIoc_of_le ht.1] at hr
                have h1 : r ∈ Icc ε T := ⟨hr.1.le, hr.2.trans ht.2⟩
                have h2 : r ∈ Ioc (0 : ℝ) T := ⟨hε.trans hr.1, hr.2.trans ht.2⟩
                simp only [h1, h2, ↓reduceDIte])
              (hii_cov2.congr fun r hr ↦ by
                rw [Set.uIoc_of_le ht.1] at hr
                have h1 : r ∈ Icc ε T := ⟨hr.1.le, hr.2.trans ht.2⟩
                simp only [h1, ↓reduceDIte])
          rw [hsub_eq]
          linear_combination hM_alg
        rw [hsplit]
        have hF_mono : |∫ r in ε..t, F_q r om| ≤ ∫ r in ε..T, |F_q r om| := by
          refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
          rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hεT.le]
          exact setIntegral_mono_set hFq_ii_εT.1 (.of_forall fun _ ↦ abs_nonneg _)
            (Ioc_subset_Ioc_right ht.2).eventuallySubset
        have htri1 : |(2 * ((M_she om - M_disc om) * M_she om) - (M_she om - M_disc om) ^ 2) -
              lam ^ 2 * (∫ r in ε..t, F_q r om) +
              ∫ r in ε..t,
                microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| ≤
            2 * |(M_she om - M_disc om) * M_she om| + |M_she om - M_disc om| ^ 2 +
              lam ^ 2 * |∫ r in ε..t, F_q r om| +
              |∫ r in ε..t,
                microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| := by
          have ha : |2 * ((M_she om - M_disc om) * M_she om) - (M_she om - M_disc om) ^ 2| ≤
              2 * |(M_she om - M_disc om) * M_she om| + |M_she om - M_disc om| ^ 2 := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_of_nonneg (by norm_num), sq_abs, abs_sq]
          have hb : |(2 * ((M_she om - M_disc om) * M_she om) - (M_she om - M_disc om) ^ 2) -
                lam ^ 2 * (∫ r in ε..t, F_q r om)| ≤
              2 * |(M_she om - M_disc om) * M_she om| + |M_she om - M_disc om| ^ 2 +
                lam ^ 2 * |∫ r in ε..t, F_q r om| := by
            refine (abs_sub _ _).trans (add_le_add ha ?_)
            rw [abs_mul, abs_of_nonneg (sq_nonneg lam)]
          exact (abs_add_le _ _).trans (add_le_add hb le_rfl)
        linarith only [htri1, mul_le_mul_of_nonneg_left hF_mono (sq_nonneg lam)]
    have hm_lhs : AEMeasurable (fun om ↦
        |shePosQuadMartingale α lam ε Z'c φ t om -
          (M_disc om ^ 2 -
            (rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) t om -
              rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) ε om))|) (P N) := by
      have hm_sq : Measurable (shePosQuadMartingale α lam ε Z'c φ t) :=
        (continuous_shePosQuadMartingale α lam ε hφ hsupp ⟨hε, ht.1, ht.2⟩).measurable.comp
          hm_Z'c
      have hm_cov : AEMeasurable (fun om ↦
          rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) t om -
            rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) ε om) (P N) :=
        (hm_Mdisc.pow_const 2).sub
          (((rescaledQuadBox_diff_isAeMartingaleOn hU φ K₀ hε.le hεT.le).1 t
            ht).aestronglyMeasurable.aemeasurable) |>.congr
            (.of_forall fun om ↦ by simp only [M_disc, Pi.sub_apply]; ring)
      exact continuous_abs.measurable.comp_aemeasurable
        (hm_sq.aemeasurable.sub ((hm_Mdisc.pow_const 2).sub hm_cov))
    have hcov_N := covErrorPairing_L2_le_of_upgraded_on_Icc hN hCE hT hU hK₀ hC₀
      (fun z hz ↦ (hout₂ z hz).1) (fun z ↦ (hbd z).1) (half_pos hε).le (by linarith) hCp4
      (fun _ hr _ hx ↦
        pos_z_rpow4_bd_of_upgraded hN hU (half_pos hε) hK₀ hκ₂ hC₂' hM4 hr hx)
      ht
    have hcov1 : Integrable (fun om ↦ |∫ r in ε..t,
        microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)|) (P N) := by
      have hmaj1 : Integrable (fun om ↦ 1 + |∫ r in ε..t,
          microscopicCovErrorPairing N φ
            (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| ^ 2) (P N) :=
        (integrable_const 1).add hcov_N.2.1
      refine hmaj1.mono' (continuous_abs.measurable.comp_aemeasurable
        hcov_N.1).aestronglyMeasurable (.of_forall fun om ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      nlinarith [sq_nonneg (|∫ r in ε..t,
        microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| - 1 / 2)]
    have hFq1 : Integrable (fun om ↦ (∫ r in ε..T, |F_q r om|)) (P N) ∧
        (∫ om, (∫ r in ε..T, |F_q r om|) ∂P N) ≤ (T - ε) * errQ N := by
      have h1 : Integrable (fun om ↦ (∫ r in ε..T, |F_q r om|)) (P N) := by
        simpa only [pow_one] using hFq_int_bd.2.1
      have h2 := hFq_int_bd.2.2
      norm_num at h2
      exact ⟨h1, h2⟩
    have hiA : Integrable (fun om ↦ 2 * |(M_she om - M_disc om) * M_she om|) (P N) :=
      hmul_M.1.const_mul 2
    have hiB : Integrable (fun om ↦ |M_she om - M_disc om| ^ 2) (P N) := hdiff2
    have hiC : Integrable (fun om ↦ lam ^ 2 * (∫ r in ε..T, |F_q r om|)) (P N) :=
      hFq1.1.const_mul _
    have hmaj : Integrable (fun om ↦
        2 * |(M_she om - M_disc om) * M_she om| + |M_she om - M_disc om| ^ 2 +
          lam ^ 2 * (∫ r in ε..T, |F_q r om|) +
          |∫ r in ε..t,
            microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)|) (P N) :=
      ((hiA.add hiB).add hiC).add hcov1
    have hint : Integrable (fun om ↦
        |shePosQuadMartingale α lam ε Z'c φ t om -
          (M_disc om ^ 2 -
            (rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) t om -
              rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) ε om))|) (P N) :=
      hmaj.mono' hm_lhs.aestronglyMeasurable (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hdiff_pt om)
    have hmulA := integral_const_mul (μ := P N) 2
      (fun om ↦ |(M_she om - M_disc om) * M_she om|)
    have hmulC := integral_const_mul (μ := P N) (lam ^ 2)
      (fun om ↦ (∫ r in ε..T, |F_q r om|))
    have hdiff_eq : ∫ om, |M_she om - M_disc om| ^ 2 ∂P N = d_lin N :=
      integral_congr_ae (.of_forall fun _ ↦ sq_abs _)
    have hFq_m := mul_le_mul_of_nonneg_left hFq1.2 (sq_nonneg lam)
    refine (integral_mono hint hmaj hdiff_pt).trans ?_
    calc (∫ om, (2 * |(M_she om - M_disc om) * M_she om| + |M_she om - M_disc om| ^ 2 +
          lam ^ 2 * (∫ r in ε..T, |F_q r om|) +
          |∫ r in ε..t,
            microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)|) ∂P N)
        = (∫ om, (2 * |(M_she om - M_disc om) * M_she om| + |M_she om - M_disc om| ^ 2 +
              lam ^ 2 * (∫ r in ε..T, |F_q r om|)) ∂P N) +
            (∫ om, |∫ r in ε..t,
              microscopicCovErrorPairing N φ
                (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| ∂P N) :=
          integral_add ((hiA.add hiB).add hiC) hcov1
      _ = ((∫ om, (2 * |(M_she om - M_disc om) * M_she om| +
              |M_she om - M_disc om| ^ 2) ∂P N) +
              (∫ om, lam ^ 2 * (∫ r in ε..T, |F_q r om|) ∂P N)) +
            (∫ om, |∫ r in ε..t,
              microscopicCovErrorPairing N φ
                (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| ∂P N) := by
          congr 1; exact integral_add (hiA.add hiB) hiC
      _ = (((∫ om, 2 * |(M_she om - M_disc om) * M_she om| ∂P N) +
              (∫ om, |M_she om - M_disc om| ^ 2 ∂P N)) +
            (∫ om, lam ^ 2 * (∫ r in ε..T, |F_q r om|) ∂P N)) +
            (∫ om, |∫ r in ε..t,
              microscopicCovErrorPairing N φ
                (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| ∂P N) := by
          congr 2; exact integral_add hiA hiB
      _ = ((2 * ∫ om, |(M_she om - M_disc om) * M_she om| ∂P N) +
              (∫ om, |M_she om - M_disc om| ^ 2 ∂P N)) +
            (lam ^ 2 * (∫ om, (∫ r in ε..T, |F_q r om|) ∂P N)) +
            (∫ om, |∫ r in ε..t,
              microscopicCovErrorPairing N φ
                (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| ∂P N) := by
          rw [hmulA, hmulC]
      _ ≤ 2 * Real.sqrt (d_lin N) * Real.sqrt (1 + M_lin) + d_lin N +
            lam ^ 2 * ((T - ε) * errQ N) +
            (∫ om, |∫ r in ε..t,
              microscopicCovErrorPairing N φ
                (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| ∂P N) := by
          linarith only [hmul_M.2, hdiff_eq, hFq_m]
  have h_rhs : Tendsto (fun N : ℕ ↦
      2 * Real.sqrt (d_lin N) * Real.sqrt (1 + M_lin) + d_lin N +
      lam ^ 2 * ((T - ε) * errQ N) +
      ∫ om, |∫ r in ε..t,
        microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| ∂P N)
      atTop (𝓝 0) := by
    have hsqrt_d : Tendsto (fun N ↦ Real.sqrt (d_lin N)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using hlin_t.sqrt
    have h1 : Tendsto (fun N ↦ 2 * Real.sqrt (d_lin N) * Real.sqrt (1 + M_lin) + d_lin N)
        atTop (𝓝 0) := by
      simpa using (((hsqrt_d.const_mul 2).mul_const (Real.sqrt (1 + M_lin))).add hlin_t)
    have h2 : Tendsto (fun N ↦ lam ^ 2 * ((T - ε) * errQ N)) atTop (𝓝 0) := by
      simpa using (herrQ_lim.const_mul (T - ε)).const_mul (lam ^ 2)
    simpa using ((h1.add h2).add hcov_err)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    h_ev h_rhs

end PosQuadMartingaleProximity

/-- `rescaledCovIntegralBox` vanishes at initial time $t = 0$. -/
@[simp] lemma rescaledCovIntegralBox_zero_time {Ω : Type*} (lam : ℝ) (N : ℕ) (φ : ℝ → ℝ)
    (K₀ : ℝ) (Z' : ℝ → ℤ → Ω → ℝ) (E' : ℝ → ℤ → ℤ → Ω → ℝ) (om : Ω) :
    rescaledCovIntegralBox lam N φ K₀ Z' E' 0 om = 0 := by
  simp [rescaledCovIntegralBox_def]

end ProbabilityTheory.MicroscopicLimit
