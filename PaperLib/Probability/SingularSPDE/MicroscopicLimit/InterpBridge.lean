module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.WeakPairing

/-!
# Upgraded Weak-Pairing Increment Bounds and Interpolation Bridge

Establishes the martingale term $L^2$ bound `mart_L2_le`, the combined upgraded weak-pairing
increment $L^2$ estimate `microscopic_weak_pairing_L2_le_of_upgraded`, time-shifted sequence
wrappers, and the $L^2$ spatial linear-interpolation comparison
`spatialLinearInterp_pairing_sub_L2`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section WeakPairingBridge

/-- Rescaled martingale pairing term on `DiscreteHeat.latticeBox L` over `[0, τa]`. -/
noncomputable def weakPairingMart {Ω : Type*} (α : ℝ) (N : ℕ) (τa : ℝ) (φ : ℝ → ℝ)
    (Z' D' : ℝ → ℤ → Ω → ℝ) (L : ℕ) (om : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
    φ ((x : ℝ) / (N : ℝ)) *
      (microscopicHeatMartingale α Z' D' τa x om - microscopicHeatMartingale α Z' D' 0 x om)

/-- Definitional formula for `weakPairingMart`. -/
@[simp] lemma weakPairingMart_def {Ω : Type*} (α : ℝ) (N : ℕ) (τa : ℝ) (φ : ℝ → ℝ)
    (Z' D' : ℝ → ℤ → Ω → ℝ) (L : ℕ) (om : Ω) :
    weakPairingMart α N τa φ Z' D' L om =
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) *
          (microscopicHeatMartingale α Z' D' τa x om - microscopicHeatMartingale α Z' D' 0 x om) :=
  rfl

/-- $L^2$ bound for the rescaled martingale pairing term `weakPairingMart`. -/
lemma mart_L2_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T a : ℝ} (ha : 0 < a) (haT : a ≤ T)
    {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {β κ₁ B_N M_Q C_φ : ℝ} (hβ : 0 < β) (hκβ : 2 * κ₁ < β)
    (hBN : 0 ≤ B_N) (hMQ : 0 ≤ M_Q) (_hCφ : 0 ≤ C_φ)
    (hZ_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ)
    (hZ_bd_N : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂μ ≤
        B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)))
    (hZ_bd_unif : ∀ s ∈ Ioc (0 : ℝ) a, √s * ((N : ℝ)⁻¹ * ∑' x : ℤ,
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ) ≤ M_Q)
    {φ : ℝ → ℝ} (hφ_bd : ∀ z, |φ z| ≤ C_φ * Real.exp (-β * |z|)) (L : ℕ) :
    let τa := (N : ℝ) ^ 2 * a
    let C_cov := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
    Integrable (fun om ↦ weakPairingMart α N τa φ Z' D' L om ^ 2) μ ∧
    ∫ om, weakPairingMart α N τa φ Z' D' L om ^ 2 ∂μ ≤
      2 * C_cov * C_φ ^ 2 * M_Q * √a := by
  intro τa C_cov
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hτa_nn : 0 ≤ τa := mul_nonneg hN2_pos.le ha.le
  have hτa_pos : 0 < τa := mul_pos hN2_pos ha
  have hτa_TN : τa ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left haT hN2_pos.le
  have hC_cov_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
  let S := DiscreteHeat.latticeBox L
  let K : ℝ → ℤ → ℝ := fun _ x ↦ (N : ℝ)⁻¹ * φ ((x : ℝ) / (N : ℝ))
  let K' : ℝ → ℤ → ℝ := fun _ _ ↦ 0
  have hK : ∀ y ∈ S, ∀ u ∈ Icc (0 : ℝ) τa,
      HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc 0 τa) u :=
    fun y _ _ _ ↦ hasDerivWithinAt_const _ _ _
  have hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc 0 τa) :=
    fun _ _ ↦ continuousOn_const
  have hZ_bd : (∀ u ∈ Icc (0 : ℝ) τa, ∀ x ∈ S, Integrable (fun om ↦ |Z' u x om| ^ 2) μ) ∧
      ∃ B ≥ (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) τa, ∀ x ∈ S, ∫ om, |Z' u x om| ^ 2 ∂μ ≤ B := by
    constructor
    · intro u hu x _
      have hs : u / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
        ⟨div_nonneg hu.1 hN2_pos.le, (div_le_iff₀ hN2_pos).mpr
          (hu.2.trans (hτa_TN.trans_eq (mul_comm _ _)))⟩
      simpa only [mul_div_cancel₀ _ hN2_pos.ne'] using hZ_int (u / (N : ℝ) ^ 2) hs x
    · rcases S.eq_empty_or_nonempty with hSe | hSne
      · refine ⟨0, le_rfl, fun _ _ x hx ↦ ?_⟩
        rw [hSe] at hx; exact absurd hx (Finset.notMem_empty x)
      · refine ⟨S.sup' hSne (fun x ↦ B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))),
          le_trans (mul_nonneg hBN (Real.exp_pos _).le)
            (Finset.le_sup' (fun x : ℤ ↦ B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)))
              hSne.choose_spec),
          fun u hu x hx ↦ ?_⟩
        have hs : u / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
          ⟨div_nonneg hu.1 hN2_pos.le, (div_le_iff₀ hN2_pos).mpr
            (hu.2.trans (hτa_TN.trans_eq (mul_comm _ _)))⟩
        have hbd := hZ_bd_N (u / (N : ℝ) ^ 2) hs x
        rw [mul_div_cancel₀ _ hN2_pos.ne'] at hbd
        exact hbd.trans (Finset.le_sup'
          (fun x : ℤ ↦ B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) hx)
  have hsq := integral_pathwiseKernelIntegral_sq_le_of_upgraded hN hCE hU hτa_nn le_rfl hτa_TN
    S K K' hK hK' hZ_bd
  have hmart_eq : ∀ om, DiscreteHeat.pathwiseKernelIntegral 0 τa S K K'
      (fun t y ↦ microscopicHeatMartingale α Z' D' t y om -
        microscopicHeatMartingale α Z' D' 0 y om) =
      weakPairingMart α N τa φ Z' D' L om := fun om ↦ by
    rw [DiscreteHeat.pathwiseKernelIntegral_def]
    simp only [sub_self, sub_zero, K', zero_mul, intervalIntegral.integral_zero, K, mul_assoc,
      ← Finset.mul_sum, weakPairingMart_def]
    rfl
  simp only [hmart_eq, sq_abs] at hsq
  let V : ℝ → Ω → ℝ := fun u om ↦
    C_cov * (N : ℝ)⁻¹ * ∑ x ∈ S, (((N : ℝ)⁻¹ * φ ((x : ℝ) / (N : ℝ))) * Z' u x om) ^ 2
  have hV_nn : ∀ u om, 0 ≤ V u om := fun u om ↦
    mul_nonneg (mul_nonneg hC_cov_nn (inv_nonneg.mpr hN_pos.le))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hZ_jm : ∀ x : ℤ, Measurable (fun p : Icc (0 : ℝ) τa × Ω ↦ Z' p.1.1 x p.2) := fun x ↦
    jointMeasurable_Z'_of_upgraded hU hτa_nn le_rfl hτa_TN x
  have hV_jm : Measurable (fun p : Icc (0 : ℝ) τa × Ω ↦ V p.1.1 p.2) :=
    (Finset.measurable_sum S fun x _ ↦
      (measurable_const.mul (hZ_jm x)).pow_const 2).const_mul _
  have hV_cad : ∀ om, IsCadlag (fun u : Icc (0 : ℝ) τa ↦ V u.1 om) := fun om ↦
    isCadlag_const_mul _ (isCadlag_finset_sum S fun x _ ↦
      (isCadlag_const_mul _ (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl hτa_TN)
        (fun u ↦ Z' u x om) (hU.Z'_cad om x))).continuous_comp (continuous_pow 2))
  obtain ⟨B_box, hB_box_nn, hB_box⟩ := hZ_bd.2
  have hφ_bd_box : ∃ Mφ ≥ (0 : ℝ), ∀ x ∈ S, |K 0 x| ≤ Mφ := by
    refine ⟨∑ x ∈ S, |K 0 x|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x hx ↦ ?_⟩
    exact Finset.single_le_sum (f := fun y ↦ |K 0 y|) (fun _ _ ↦ abs_nonneg _) hx
  obtain ⟨Mφ, hMφ_nn, hMφ⟩ := hφ_bd_box
  have hV_int : Integrable (fun om ↦ ∫ u in (0 : ℝ)..τa, V u om) μ := by
    have h1 := measurable_and_integral_intervalIntegral_abs_pow_le hτa_nn (q := 1) le_rfl
      hV_jm hV_cad
      (fun u hu ↦ by
        have heq : (fun om ↦ |V u om| ^ 1) = fun om ↦
            C_cov * (N : ℝ)⁻¹ * ∑ x ∈ S, (K 0 x) ^ 2 * |Z' u x om| ^ 2 := by
          ext om
          rw [pow_one, abs_of_nonneg (hV_nn u om)]
          dsimp only [V, K]
          congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_pow, sq_abs]
        rw [heq]
        exact (integrable_finsetSum S fun x hx ↦
          (hZ_bd.1 u hu x hx).const_mul _).const_mul _)
      (B := C_cov * (N : ℝ)⁻¹ * (S.card * (Mφ ^ 2 * B_box)))
      (by positivity)
      (fun u hu ↦ by
        have heq : (fun om ↦ |V u om| ^ 1) = fun om ↦
            C_cov * (N : ℝ)⁻¹ * ∑ x ∈ S, (K 0 x) ^ 2 * |Z' u x om| ^ 2 := by
          ext om
          rw [pow_one, abs_of_nonneg (hV_nn u om)]
          dsimp only [V, K]
          congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_pow, sq_abs]
        rw [heq, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [integral_finsetSum S fun x hx ↦ (hZ_bd.1 u hu x hx).const_mul _]
        calc ∑ x ∈ S, ∫ om, (K 0 x) ^ 2 * |Z' u x om| ^ 2 ∂μ
            = ∑ x ∈ S, (K 0 x) ^ 2 * ∫ om, |Z' u x om| ^ 2 ∂μ := by
              refine Finset.sum_congr rfl fun x _ ↦ integral_const_mul _ _
          _ ≤ ∑ x ∈ S, Mφ ^ 2 * B_box := by
              refine Finset.sum_le_sum fun x hx ↦ mul_le_mul ?_ (hB_box u hu x hx)
                (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
              rw [← sq_abs (K 0 x)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hMφ x hx) 2
          _ = S.card * (Mφ ^ 2 * B_box) := by rw [Finset.sum_const, nsmul_eq_mul])
    refine h1.2.1.congr (.of_forall fun om ↦ ?_)
    dsimp only
    rw [pow_one]
    exact intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le hτa_nn]
      exact .of_forall fun u _ ↦ abs_of_nonneg (hV_nn u om))
  let clamp : ℝ → Icc (0 : ℝ) τa := fun u ↦
    ⟨min τa (max 0 u), le_min hτa_nn (le_max_left 0 u), min_le_left τa _⟩
  have hclamp_m : Measurable clamp :=
    ((continuous_const (y := τa)).min ((continuous_const (y := (0 : ℝ))).max
      continuous_id)).subtype_mk _ |>.measurable
  let G : ℝ × Ω → ℝ≥0∞ := fun p ↦
    if p.1 ∈ Ioo (0 : ℝ) τa then ENNReal.ofReal (V (clamp p.1).1 p.2) else 0
  have hG_m : Measurable G := by
    refine Measurable.ite (measurableSet_Ioo.preimage measurable_fst) ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp ?_
    refine (Finset.measurable_sum S fun x _ ↦ ?_).const_mul _
    exact (measurable_const.mul ((hZ_jm x).comp (hclamp_m.prodMap measurable_id))).pow_const 2
  have hV_tonelli : ∫⁻ om, ENNReal.ofReal (∫ u in (0 : ℝ)..τa, V u om) ∂μ ≤
      ∫⁻ u in Ioo (0 : ℝ) τa, ∫⁻ om, ENNReal.ofReal (V u om) ∂μ ∂volume := by
    have h1 : ∫⁻ om, ENNReal.ofReal (∫ u in (0 : ℝ)..τa, V u om) ∂μ ≤
        ∫⁻ om, ∫⁻ u, G (u, om) ∂volume ∂μ := by
      refine lintegral_mono fun om ↦ ?_
      rw [intervalIntegral.integral_of_le hτa_nn, integral_Ioc_eq_integral_Ioo]
      by_cases hg : IntegrableOn (fun u ↦ V u om) (Ioo 0 τa) volume
      · rw [ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun _ ↦ hV_nn _ _),
          ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun u ↦ ?_
        by_cases hu : u ∈ Ioo (0 : ℝ) τa
        · simp only [Set.indicator_of_mem hu, G, hu, ↓reduceIte, clamp, max_eq_right hu.1.le,
            min_eq_right hu.2.le, le_rfl]
        · simp only [Set.indicator_of_notMem hu, G, hu, ↓reduceIte, le_rfl]
      · rw [integral_undef hg, ENNReal.ofReal_zero]; exact zero_le
    refine h1.trans ?_
    rw [lintegral_lintegral_swap
      (show AEMeasurable (Function.uncurry fun om u ↦ G (u, om)) (μ.prod volume) from
        (hG_m.comp measurable_swap).aemeasurable)]
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun u ↦ ?_
    by_cases hu : u ∈ Ioo (0 : ℝ) τa
    · simp only [Set.indicator_of_mem hu]
      refine lintegral_mono fun om ↦ ?_
      simp only [G, hu, ↓reduceIte, clamp, max_eq_right hu.1.le, min_eq_right hu.2.le, le_rfl]
    · simp only [Set.indicator_of_notMem hu, G, hu, ↓reduceIte, lintegral_zero, le_rfl]
  have hu_bd : ∀ u ∈ Ioo (0 : ℝ) τa,
      ∫⁻ om, ENNReal.ofReal (V u om) ∂μ ≤
        ENNReal.ofReal ((C_cov * C_φ ^ 2 * M_Q) * (N : ℝ)⁻¹ * u ^ (-(1 / 2 : ℝ))) :=
    fun u hu ↦ by
      have hu_Icc : u ∈ Icc (0 : ℝ) τa := ⟨hu.1.le, hu.2.le⟩
      have hVu_int : Integrable (fun om ↦ V u om) μ := by
        have heq : (fun om ↦ V u om) = fun om ↦
            C_cov * (N : ℝ)⁻¹ * ∑ x ∈ S, (K 0 x) ^ 2 * |Z' u x om| ^ 2 := by
          ext om; dsimp only [V, K]; congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [mul_pow, sq_abs]
        rw [heq]
        exact (integrable_finsetSum S fun x hx ↦ (hZ_bd.1 u hu_Icc x hx).const_mul _).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hVu_int (.of_forall fun _ ↦ hV_nn _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      let s : ℝ := u / (N : ℝ) ^ 2
      have hs_pos : 0 < s := div_pos hu.1 hN2_pos
      have hs_le : s ≤ a := (div_le_iff₀ hN2_pos).mpr (hu.2.le.trans (mul_comm _ _ |>.le))
      have hs_Ioc : s ∈ Ioc (0 : ℝ) a := ⟨hs_pos, hs_le⟩
      have hs_Icc : s ∈ Icc (0 : ℝ) T := ⟨hs_pos.le, hs_le.trans haT⟩
      have hu_eq : u = (N : ℝ) ^ 2 * s := (mul_div_cancel₀ u hN2_pos.ne').symm
      have hterm_int : ∀ x : ℤ, Integrable (fun om ↦ Z' u x om ^ 2) μ := fun x ↦ by
        rw [hu_eq]
        simpa only [sq_abs] using hZ_int s hs_Icc x
      have hV_int_val : ∫ om, V u om ∂μ = C_cov * ((N : ℝ)⁻¹) ^ 2 *
          ((N : ℝ)⁻¹ * ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) ^ 2 * ∫ om, Z' u x om ^ 2 ∂μ) := by
        have heq : (fun om ↦ V u om) = fun om ↦ C_cov * ((N : ℝ)⁻¹) ^ 2 *
            ((N : ℝ)⁻¹ * ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' u x om ^ 2) := by
          ext om; dsimp only [V]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
        rw [heq, integral_const_mul, integral_const_mul,
          integral_finsetSum S fun x _ ↦ (hterm_int x).const_mul _]
        congr 2; refine Finset.sum_congr rfl fun x _ ↦ integral_const_mul _ _
      have hsumm_exp : Summable (fun x : ℤ ↦
          Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' u x om ^ 2 ∂μ) := by
        have hc_pos : 0 < (β - 2 * κ₁) / (N : ℝ) := div_pos (by linarith) hN_pos
        refine Summable.of_nonneg_of_le
          (fun x ↦ mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _))
          (fun x ↦ ?_) ((summable_exp_neg_abs_int' hc_pos).mul_left B_N)
        have h1 : ∫ om, Z' u x om ^ 2 ∂μ ≤ B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) := by
          rw [hu_eq]
          simpa only [sq_abs] using hZ_bd_N s hs_Icc x
        calc Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' u x om ^ 2 ∂μ
            ≤ Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
                (B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = B_N * (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
                Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) := by ring
          _ = B_N * Real.exp (-((β - 2 * κ₁) / (N : ℝ)) * |(x : ℝ)|) := by
              rw [← Real.exp_add]; congr 2; ring
      have hφ_sq : ∀ x : ℤ, φ ((x : ℝ) / (N : ℝ)) ^ 2 ≤
          C_φ ^ 2 * Real.exp (-β * |(x : ℝ)| / (N : ℝ)) := fun x ↦ by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hφ_bd ((x : ℝ) / (N : ℝ))) 2
        rw [sq_abs, mul_pow, ← Real.exp_nat_mul, abs_div, abs_of_pos hN_pos] at h1
        have h2 : Real.exp (↑(2 : ℕ) * (-β * (|(x : ℝ)| / (N : ℝ)))) ≤
            Real.exp (-β * |(x : ℝ)| / (N : ℝ)) := Real.exp_le_exp.mpr (by
          have hn : 0 ≤ β * |(x : ℝ)| / (N : ℝ) := by positivity
          rw [show (↑(2 : ℕ) : ℝ) * (-β * (|(x : ℝ)| / (N : ℝ))) =
            -2 * (β * |(x : ℝ)| / (N : ℝ)) by push_cast; ring,
            show -β * |(x : ℝ)| / (N : ℝ) = -(β * |(x : ℝ)| / (N : ℝ)) by ring]
          linarith)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      have hbox_le : (N : ℝ)⁻¹ * ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) ^ 2 * ∫ om, Z' u x om ^ 2 ∂μ ≤
          C_φ ^ 2 * (M_Q / √s) := by
        have hsum_le : ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) ^ 2 * ∫ om, Z' u x om ^ 2 ∂μ ≤
            C_φ ^ 2 * ∑' x : ℤ,
              Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' u x om ^ 2 ∂μ := by
          calc ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) ^ 2 * ∫ om, Z' u x om ^ 2 ∂μ
              ≤ ∑ x ∈ S, C_φ ^ 2 *
                  (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' u x om ^ 2 ∂μ) := by
                refine Finset.sum_le_sum fun x _ ↦ ?_
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right (hφ_sq x) (integral_nonneg fun _ ↦ sq_nonneg _)
            _ = C_φ ^ 2 * ∑ x ∈ S,
                  Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' u x om ^ 2 ∂μ :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ C_φ ^ 2 * ∑' x : ℤ,
                  Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' u x om ^ 2 ∂μ := by
                gcongr
                exact hsumm_exp.sum_le_tsum S fun x _ ↦
                  mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
        have h_unif := hZ_bd_unif s hs_Ioc
        rw [← hu_eq] at h_unif
        have h_unif2 : (N : ℝ)⁻¹ * ∑' x : ℤ,
            Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' u x om ^ 2 ∂μ ≤ M_Q / √s :=
          (le_div_iff₀ (Real.sqrt_pos.mpr hs_pos)).mpr (by linarith)
        calc (N : ℝ)⁻¹ * ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) ^ 2 * ∫ om, Z' u x om ^ 2 ∂μ
            ≤ (N : ℝ)⁻¹ * (C_φ ^ 2 * ∑' x : ℤ,
                Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' u x om ^ 2 ∂μ) := by gcongr
          _ = C_φ ^ 2 * ((N : ℝ)⁻¹ * ∑' x : ℤ,
                Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' u x om ^ 2 ∂μ) := by ring
          _ ≤ C_φ ^ 2 * (M_Q / √s) := by gcongr
      have hsqrt_s : √s = √u / (N : ℝ) := by
        dsimp only [s]
        rw [Real.sqrt_div hu.1.le, Real.sqrt_sq hN_pos.le]
      rw [hV_int_val]
      calc C_cov * ((N : ℝ)⁻¹) ^ 2 *
            ((N : ℝ)⁻¹ * ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) ^ 2 * ∫ om, Z' u x om ^ 2 ∂μ)
          ≤ C_cov * ((N : ℝ)⁻¹) ^ 2 * (C_φ ^ 2 * (M_Q / √s)) := by gcongr
        _ = (C_cov * C_φ ^ 2 * M_Q) * (N : ℝ)⁻¹ * u ^ (-(1 / 2 : ℝ)) := by
            rw [hsqrt_s, Real.sqrt_eq_rpow, Real.rpow_neg hu.1.le]
            have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
            field_simp [hNne]
  have hrpow_int : ∫⁻ u in Ioo (0 : ℝ) τa,
      ENNReal.ofReal ((C_cov * C_φ ^ 2 * M_Q) * (N : ℝ)⁻¹ * u ^ (-(1 / 2 : ℝ))) ∂volume =
      ENNReal.ofReal (2 * C_cov * C_φ ^ 2 * M_Q * √a) := by
    have h_ii : IntervalIntegrable (fun u : ℝ ↦ (C_cov * C_φ ^ 2 * M_Q) * (N : ℝ)⁻¹ *
        u ^ (-(1 / 2 : ℝ))) volume 0 τa :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
    have h_ion : IntegrableOn (fun u : ℝ ↦
        (C_cov * C_φ ^ 2 * M_Q) * (N : ℝ)⁻¹ * u ^ (-(1 / 2 : ℝ))) (Ioo 0 τa) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hτa_nn).mp h_ii
    rw [← ofReal_integral_eq_lintegral_ofReal h_ion
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg hu.1.le _))]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτa_nn,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))),
      Real.zero_rpow (by norm_num), sub_zero]
    have h_pow : τa ^ (-(1 / 2 : ℝ) + 1) = (N : ℝ) * √a := by
      rw [show (-(1 / 2 : ℝ) + 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      dsimp only [τa]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le]
    rw [h_pow]
    have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp [hNne]; norm_num
  have hV_bd_enn : ∫⁻ om, ENNReal.ofReal (∫ u in (0 : ℝ)..τa, V u om) ∂μ ≤
      ENNReal.ofReal (2 * C_cov * C_φ ^ 2 * M_Q * √a) := by
    calc ∫⁻ om, ENNReal.ofReal (∫ u in (0 : ℝ)..τa, V u om) ∂μ
        ≤ ∫⁻ u in Ioo (0 : ℝ) τa, ∫⁻ om, ENNReal.ofReal (V u om) ∂μ ∂volume := hV_tonelli
      _ ≤ ∫⁻ u in Ioo (0 : ℝ) τa,
            ENNReal.ofReal ((C_cov * C_φ ^ 2 * M_Q) * (N : ℝ)⁻¹ * u ^ (-(1 / 2 : ℝ))) ∂volume :=
          setLIntegral_mono' measurableSet_Ioo fun u hu ↦ hu_bd u hu
      _ = ENNReal.ofReal (2 * C_cov * C_φ ^ 2 * M_Q * √a) := hrpow_int
  have hV_bd : ∫ om, (∫ u in (0 : ℝ)..τa, V u om) ∂μ ≤ 2 * C_cov * C_φ ^ 2 * M_Q * √a := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rwa [ofReal_integral_eq_lintegral_ofReal hV_int
      (.of_forall fun om ↦ intervalIntegral.integral_nonneg hτa_nn fun _ _ ↦ hV_nn _ _)]
  exact ⟨hsq.1, hsq.2.trans hV_bd⟩

/-- Combined $L^2$ weak-pairing increment estimate on `[0, a]` from `IsUpgradedMicroscopicHeat`:
if $\varphi \in C^2(\mathbb{R})$ satisfies
$|\varphi(z)|, |\varphi''(z)| \le C_\varphi e^{-\beta |z|}$
with $2\kappa_1 < \beta$, then the rescaled sum
$N^{-1} \sum_{x \in \mathbb{Z}} \varphi(x/N)\,(Z'(N^2 a, x) - Z'(0, x))$ is in $L^2(\mu)$ with
second moment bounded by `C_wp * √a`. -/
theorem microscopic_weak_pairing_L2_le_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T a : ℝ} (hα : 0 ≤ α) (ha : 0 < a) (haT : a ≤ T)
    {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (_hCD : 0 ≤ C_D) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {β κ₁ B_N M_Q C_φ : ℝ} (hβ : 0 < β) (hκ₁ : 0 ≤ κ₁) (hκβ : 2 * κ₁ < β)
    (hBN : 0 ≤ B_N) (hMQ : 0 ≤ M_Q) (hCφ : 0 ≤ C_φ)
    (hZ_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ)
    (hZ_bd_N : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂μ ≤
        B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)))
    (hZ_bd_unif : ∀ s ∈ Ioc (0 : ℝ) a, √s * ((N : ℝ)⁻¹ * ∑' x : ℤ,
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ) ≤ M_Q)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ z, HasDerivAt φ (φ' z) z) (hφ'' : ∀ z, HasDerivAt φ' (φ'' z) z)
    (hφ_bd : ∀ z, |φ z| ≤ C_φ * Real.exp (-β * |z|))
    (hφ''_bd : ∀ z, |φ'' z| ≤ C_φ * Real.exp (-β * |z|)) :
    let τa := (N : ℝ) ^ 2 * a
    let C_cov := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
    let C_lap := 2 * (α * Real.exp β * C_φ) ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T
    let C_dr := 2 * (C_D * C_φ) ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T
    let C_mart := 2 * C_cov * C_φ ^ 2 * M_Q
    (∀ᵐ om ∂μ, Summable (fun x : ℤ ↦ |φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om)|)) ∧
    Integrable (fun om ↦ ((N : ℝ)⁻¹ * ∑' x : ℤ,
      φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om)) ^ 2) μ ∧
    ∫ om, ((N : ℝ)⁻¹ * ∑' x : ℤ,
      φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om)) ^ 2 ∂μ ≤
        3 * (C_lap + C_dr + C_mart) * √a := by
  intro τa C_cov C_lap C_dr C_mart
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hτa_nn : 0 ≤ τa := mul_nonneg hN2_pos.le ha.le
  have hτa_TN : τa ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left haT hN2_pos.le
  have ha_Icc : a ∈ Icc (0 : ℝ) T := ⟨ha.le, haT⟩
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, ha.le.trans haT⟩
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hf_m : ∀ x : ℤ, AEMeasurable (fun om ↦ Z' τa x om - Z' 0 x om) μ := fun x ↦
    (((hU.Z'_sm τa ⟨hτa_nn, hτa_TN⟩ x).measurable.mono (𝒢.le τa) le_rfl).sub
      ((hU.Z'_sm 0 ⟨le_rfl, mul_nonneg hN2_pos.le (ha.le.trans haT)⟩ x).measurable.mono
        (𝒢.le 0) le_rfl)).aemeasurable
  have hf_int : ∀ x : ℤ, Integrable (fun om ↦ |Z' τa x om - Z' 0 x om| ^ 2) μ := fun x ↦ by
    have h1 := hZ_int a ha_Icc x
    have h0 : Integrable (fun om ↦ |Z' 0 x om| ^ 2) μ := by
      simpa only [mul_zero] using hZ_int 0 h0_Icc x
    have hdom := (h1.add h0).const_mul (2 : ℝ)
    have hm : AEStronglyMeasurable (fun om ↦ |Z' τa x om - Z' 0 x om| ^ 2) μ :=
      ((continuous_abs.measurable.comp_aemeasurable (hf_m x)).pow_const 2).aestronglyMeasurable
    refine hdom.mono' hm (.of_forall fun om ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    rw [sq_abs, sq_abs, sq_abs]
    nlinarith [sq_nonneg (Z' τa x om + Z' 0 x om)]
  have hf_bd : ∀ x : ℤ, ∫ om, |Z' τa x om - Z' 0 x om| ^ 2 ∂μ ≤
      (4 * B_N) * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) := fun x ↦ by
    have h1 := hZ_bd_N a ha_Icc x
    have h0 : ∫ om, |Z' 0 x om| ^ 2 ∂μ ≤ B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) := by
      simpa only [mul_zero] using hZ_bd_N 0 h0_Icc x
    have hi1 := hZ_int a ha_Icc x
    have hi0 : Integrable (fun om ↦ |Z' 0 x om| ^ 2) μ := by
      simpa only [mul_zero] using hZ_int 0 h0_Icc x
    calc ∫ om, |Z' τa x om - Z' 0 x om| ^ 2 ∂μ
        ≤ ∫ om, 2 * (|Z' τa x om| ^ 2 + |Z' 0 x om| ^ 2) ∂μ :=
          integral_mono (hf_int x) ((hi1.add hi0).const_mul 2) fun om ↦ by
            rw [sq_abs, sq_abs, sq_abs]; nlinarith [sq_nonneg (Z' τa x om + Z' 0 x om)]
      _ = 2 * (∫ om, |Z' τa x om| ^ 2 ∂μ + ∫ om, |Z' 0 x om| ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_add hi1 hi0]
      _ ≤ 2 * (B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) +
            B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) := by gcongr
      _ = (4 * B_N) * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) := by ring
  obtain ⟨hsumm_ae, _, hSinf_int_unscaled, htail_0⟩ :=
    l2_tsum_weighted_tail_zero hN hβ hκ₁ hκβ (mul_nonneg (by norm_num) hBN) hCφ
      hf_m hf_bd hf_int hφ_bd
  have hSinf_int : Integrable (fun om ↦ ((N : ℝ)⁻¹ * ∑' x : ℤ,
      φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om)) ^ 2) μ := by
    have heq : (fun om ↦ ((N : ℝ)⁻¹ * ∑' x : ℤ,
        φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om)) ^ 2) =
        fun om ↦ ((N : ℝ)⁻¹) ^ 2 * (∑' x : ℤ,
          φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om)) ^ 2 := by
      ext om; rw [mul_pow]
    rw [heq]; exact hSinf_int_unscaled.const_mul _
  refine ⟨hsumm_ae, hSinf_int, ?_⟩
  have hQ_all := fun L ↦ weakPairingQBox_props ha haT hN hU hβ hκβ hZ_int hZ_bd_N hZ_bd_unif L
  have h_lap := fun L ↦ intLap_L2_le hα ha haT hN hU hβ hMQ hCφ
    (fun L' ↦ (hQ_all L').1) (fun L' ↦ (hQ_all L').2.1)
    (fun L' ↦ (hQ_all L').2.2.1) (fun L' ↦ (hQ_all L').2.2.2) hφ' hφ'' hφ''_bd L
  have h_bdy := bdy_L2_tendsto_zero ha haT hN hU hβ hκ₁ hκβ hBN hCφ hZ_int hZ_bd_N hφ_bd
  have h_mart := fun L ↦ mart_L2_le ha haT hN hCE hU hβ hκβ hBN hMQ hCφ
    hZ_int hZ_bd_N hZ_bd_unif hφ_bd L
  let S_box : ℕ → Ω → ℝ := fun L om ↦
    (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
      φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om)
  let S_inf : Ω → ℝ := fun om ↦
    (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om)
  have hZ_ii : ∀ om (x : ℤ), IntervalIntegrable (fun u ↦ Z' u x om) volume 0 τa := fun om x ↦
    DiscreteHeat.intervalIntegrable_of_isCadlag
      (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl hτa_TN) (fun u ↦ Z' u x om)
        (hU.Z'_cad om x)) ⟨le_rfl, hτa_nn⟩ ⟨hτa_nn, le_rfl⟩
  have hD_ii : ∀ om (x : ℤ), IntervalIntegrable (fun u ↦ D' u x om) volume 0 τa := fun om x ↦ by
    have htot := hU.drift_int om x τa ⟨hτa_nn, hτa_TN⟩
    have h_l : IntervalIntegrable
        (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x) volume 0 τa := by
      simp only [DiscreteHeat.discreteLaplacian_def]
      exact (((hZ_ii om (x + 1)).add (hZ_ii om (x - 1))).sub
        ((hZ_ii om x).const_mul 2)).const_mul (α / 2)
    have heq : (fun u ↦ D' u x om) = fun u ↦
        ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om) -
          (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x := by ext u; ring
    rw [heq]; exact htot.sub h_l
  have h_decomp : ∀ (L : ℕ) (om : Ω),
      S_box L om = weakPairingIntLap α N τa φ Z' L om + weakPairingBdy α N τa φ Z' L om +
        weakPairingDrift N τa φ D' L om + weakPairingMart α N τa φ Z' D' L om :=
    fun L om ↦ by
      have hM0 : ∀ x : ℤ, microscopicHeatMartingale α Z' D' 0 x om = 0 := fun x ↦ by
        simp [microscopicHeatMartingale_def]
      have hZ_diff : ∀ x : ℤ, Z' τa x om - Z' 0 x om =
          (∫ u in (0 : ℝ)..τa, (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x) +
          (∫ u in (0 : ℝ)..τa, D' u x om) +
          (microscopicHeatMartingale α Z' D' τa x om -
            microscopicHeatMartingale α Z' D' 0 x om) := fun x ↦ by
        rw [hM0 x, sub_zero, microscopicHeatMartingale_def]
        simp_rw [intDiscreteLaplacian_eq_discreteLaplacian]
        have h_l : IntervalIntegrable
            (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x) volume 0 τa := by
          simp only [DiscreteHeat.discreteLaplacian_def]
          exact (((hZ_ii om (x + 1)).add (hZ_ii om (x - 1))).sub
            ((hZ_ii om x).const_mul 2)).const_mul (α / 2)
        rw [intervalIntegral.integral_add h_l (hD_ii om x)]
        ring
      have h_lap_sum :
          ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) *
            (∫ u in (0 : ℝ)..τa, (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x) =
          (∑ x ∈ DiscreteHeat.latticeBox L, ∫ u in (0 : ℝ)..τa,
            (α / 2) * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
              Z' u x om) +
          (α / 2) *
            (weakPairingBdyTerm N τa φ Z' (-(L : ℤ)) (-(L : ℤ) - 1) om -
              weakPairingBdyTerm N τa φ Z' (-(L : ℤ) - 1) (-(L : ℤ)) om +
              weakPairingBdyTerm N τa φ Z' (L : ℤ) ((L : ℤ) + 1) om -
              weakPairingBdyTerm N τa φ Z' ((L : ℤ) + 1) (L : ℤ) om) := by
        have h1 : ∀ x : ℤ, φ ((x : ℝ) / (N : ℝ)) *
            (∫ u in (0 : ℝ)..τa, (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x) =
            (α / 2) * (φ ((x : ℝ) / (N : ℝ)) *
              DiscreteHeat.discreteLaplacian (fun y ↦ ∫ u in (0 : ℝ)..τa, Z' u y om) x) :=
          fun x ↦ by
            simp_rw [intervalIntegral.integral_const_mul, DiscreteHeat.discreteLaplacian_def]
            rw [intervalIntegral.integral_sub ((hZ_ii om (x + 1)).add (hZ_ii om (x - 1)))
                  ((hZ_ii om x).const_mul 2),
              intervalIntegral.integral_add (hZ_ii om (x + 1)) (hZ_ii om (x - 1)),
              intervalIntegral.integral_const_mul]
            ring
        have h2 : ∀ x : ℤ, ∫ u in (0 : ℝ)..τa,
            (α / 2) * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
              Z' u x om =
            (α / 2) * (DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
              ∫ u in (0 : ℝ)..τa, Z' u x om) := fun x ↦ by
            rw [show (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian
                (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x * Z' u x om) =
                fun u ↦ ((α / 2) * DiscreteHeat.discreteLaplacian
                  (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) * Z' u x om by ext u; ring,
              intervalIntegral.integral_const_mul]
            ring
        simp_rw [h1, h2, ← Finset.mul_sum, DiscreteHeat.latticeBox_def,
          sum_Icc_mul_discreteLaplacian L (fun y ↦ φ ((y : ℝ) / (N : ℝ)))
            (fun y ↦ ∫ u in (0 : ℝ)..τa, Z' u y om),
          weakPairingBdyTerm_def]
        ring
      dsimp only [S_box]
      simp_rw [hZ_diff, mul_add, Finset.sum_add_distrib]
      rw [h_lap_sum]
      simp_rw [← intervalIntegral.integral_const_mul]
      simp only [weakPairingIntLap_def, weakPairingBdy_def, weakPairingDrift_def,
        weakPairingMart_def]
      ring
  have hMart_m : ∀ L : ℕ, Measurable (weakPairingMart α N τa φ Z' D' L) := fun L ↦ by
    refine (Finset.measurable_sum _ fun x _ ↦ measurable_const.mul ?_).const_mul _
    exact (((hU.M'_sm τa ⟨hτa_nn, hτa_TN⟩ x).measurable.mono (𝒢.le τa) le_rfl).sub
      ((hU.M'_sm 0 ⟨le_rfl, mul_nonneg hN2_pos.le (ha.le.trans haT)⟩ x).measurable.mono
        (𝒢.le 0) le_rfl))
  have hSbox_m : ∀ L : ℕ, Measurable (S_box L) := fun L ↦ by
    refine (Finset.measurable_sum _ fun x _ ↦ measurable_const.mul ?_).const_mul _
    exact (((hU.Z'_sm τa ⟨hτa_nn, hτa_TN⟩ x).measurable.mono (𝒢.le τa) le_rfl).sub
      ((hU.Z'_sm 0 ⟨le_rfl, mul_nonneg hN2_pos.le (ha.le.trans haT)⟩ x).measurable.mono
        (𝒢.le 0) le_rfl))
  have hDrift_m : ∀ L : ℕ, Measurable (weakPairingDrift N τa φ D' L) := fun L ↦ by
    have heq : weakPairingDrift N τa φ D' L = fun om ↦
        S_box L om - weakPairingIntLap α N τa φ Z' L om - weakPairingBdy α N τa φ Z' L om -
          weakPairingMart α N τa φ Z' D' L om := by
      ext om; rw [h_decomp L om]; ring
    rw [heq]
    have hbt : ∀ y z, Measurable (weakPairingBdyTerm N τa φ Z' y z) := fun y z ↦
      measurable_const.mul (measurable_intervalIntegral_Z'_of_upgraded hU hτa_nn hτa_TN z)
    have hBdy_m : Measurable (weakPairingBdy α N τa φ Z' L) :=
      ((((hbt _ _).sub (hbt _ _)).add (hbt _ _)).sub (hbt _ _)).const_mul _
    exact (((hSbox_m L).sub (h_lap L).1).sub hBdy_m).sub (hMart_m L)
  have h_dr := fun L ↦ drift_L2_le ha haT hN hU hβ hMQ hCφ
    (fun L' ↦ (hQ_all L').1) (fun L' ↦ (hQ_all L').2.1)
    (fun L' ↦ (hQ_all L').2.2.1) (fun L' ↦ (hQ_all L').2.2.2) hφ_bd L (hDrift_m L)
  have h_main_le : ∀ L : ℕ,
      Integrable (fun om ↦
        (weakPairingIntLap α N τa φ Z' L om + weakPairingDrift N τa φ D' L om +
          weakPairingMart α N τa φ Z' D' L om) ^ 2) μ ∧
      ∫ om, (weakPairingIntLap α N τa φ Z' L om + weakPairingDrift N τa φ D' L om +
          weakPairingMart α N τa φ Z' D' L om) ^ 2 ∂μ ≤
        3 * (C_lap + C_dr + C_mart) * √a := fun L ↦ by
    have h12_i : Integrable (fun om ↦ weakPairingIntLap α N τa φ Z' L om ^ 2 +
        weakPairingDrift N τa φ D' L om ^ 2) μ := (h_lap L).2.1.add (h_dr L).1
    have h123_i : Integrable (fun om ↦ (weakPairingIntLap α N τa φ Z' L om ^ 2 +
        weakPairingDrift N τa φ D' L om ^ 2) +
        weakPairingMart α N τa φ Z' D' L om ^ 2) μ := h12_i.add (h_mart L).1
    have hi_main : Integrable (fun om ↦
        (weakPairingIntLap α N τa φ Z' L om + weakPairingDrift N τa φ D' L om +
          weakPairingMart α N τa φ Z' D' L om) ^ 2) μ := by
      have hdom := h123_i.const_mul (3 : ℝ)
      refine hdom.mono'
        (((((h_lap L).1.add (hDrift_m L)).add (hMart_m L)).pow_const 2).aestronglyMeasurable)
        (.of_forall fun om ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (weakPairingIntLap α N τa φ Z' L om - weakPairingDrift N τa φ D' L om),
        sq_nonneg (weakPairingIntLap α N τa φ Z' L om - weakPairingMart α N τa φ Z' D' L om),
        sq_nonneg (weakPairingDrift N τa φ D' L om - weakPairingMart α N τa φ Z' D' L om)]
    refine ⟨hi_main, ?_⟩
    have h3pt : ∀ om, (weakPairingIntLap α N τa φ Z' L om +
        weakPairingDrift N τa φ D' L om + weakPairingMart α N τa φ Z' D' L om) ^ 2 ≤
        3 * (weakPairingIntLap α N τa φ Z' L om ^ 2 +
          weakPairingDrift N τa φ D' L om ^ 2 +
          weakPairingMart α N τa φ Z' D' L om ^ 2) := fun om ↦ by
      nlinarith [sq_nonneg (weakPairingIntLap α N τa φ Z' L om - weakPairingDrift N τa φ D' L om),
        sq_nonneg (weakPairingIntLap α N τa φ Z' L om - weakPairingMart α N τa φ Z' D' L om),
        sq_nonneg (weakPairingDrift N τa φ D' L om - weakPairingMart α N τa φ Z' D' L om)]
    calc ∫ om, (weakPairingIntLap α N τa φ Z' L om + weakPairingDrift N τa φ D' L om +
            weakPairingMart α N τa φ Z' D' L om) ^ 2 ∂μ
        ≤ ∫ om, 3 * (weakPairingIntLap α N τa φ Z' L om ^ 2 +
            weakPairingDrift N τa φ D' L om ^ 2 +
            weakPairingMart α N τa φ Z' D' L om ^ 2) ∂μ :=
          integral_mono hi_main (h123_i.const_mul 3) h3pt
      _ = 3 * (∫ om, weakPairingIntLap α N τa φ Z' L om ^ 2 ∂μ +
            ∫ om, weakPairingDrift N τa φ D' L om ^ 2 ∂μ +
            ∫ om, weakPairingMart α N τa φ Z' D' L om ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_add h12_i (h_mart L).1,
            integral_add (h_lap L).2.1 (h_dr L).1]
      _ ≤ 3 * (C_lap * √a + C_dr * √a + C_mart * √a) := by
          gcongr
          · exact (h_lap L).2.2
          · exact (h_dr L).2
          · exact (h_mart L).2
      _ = 3 * (C_lap + C_dr + C_mart) * √a := by ring
  have h_young : ∀ ε : ℝ, 0 < ε → ∀ X Y : ℝ,
      (X + Y) ^ 2 ≤ (1 + ε) * X ^ 2 + (1 + ε⁻¹) * Y ^ 2 := fun ε hε X Y ↦ by
    have hsq : 0 ≤ (√ε * X - (√ε)⁻¹ * Y) ^ 2 := sq_nonneg _
    have hsqe : √ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hsne : √ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hcalc : (√ε * X - (√ε)⁻¹ * Y) ^ 2 = ε * X ^ 2 + ε⁻¹ * Y ^ 2 - 2 * X * Y := by
      rw [sub_sq, mul_pow, mul_pow, hsqe, inv_pow, hsqe]
      have hcancel : √ε * (√ε)⁻¹ = 1 := mul_inv_cancel₀ hsne
      calc ε * X ^ 2 - 2 * (√ε * X) * ((√ε)⁻¹ * Y) + ε⁻¹ * Y ^ 2
          = ε * X ^ 2 + ε⁻¹ * Y ^ 2 - 2 * (√ε * (√ε)⁻¹) * X * Y := by ring
        _ = ε * X ^ 2 + ε⁻¹ * Y ^ 2 - 2 * X * Y := by rw [hcancel]; ring
    linarith
  have hSbox_tight : ∀ ε : ℝ, 0 < ε → ∀ L : ℕ,
      Integrable (fun om ↦ S_box L om ^ 2) μ ∧
      ∫ om, S_box L om ^ 2 ∂μ ≤
        (1 + ε) * (3 * (C_lap + C_dr + C_mart) * √a) +
          (1 + ε⁻¹) * ∫ om, weakPairingBdy α N τa φ Z' L om ^ 2 ∂μ :=
    fun ε hε L ↦ by
      have hi1 := (h_main_le L).1.const_mul (1 + ε)
      have hi2 := (h_bdy.1 L).const_mul (1 + ε⁻¹)
      have hpt : ∀ om, S_box L om ^ 2 ≤
          (1 + ε) * (weakPairingIntLap α N τa φ Z' L om + weakPairingDrift N τa φ D' L om +
            weakPairingMart α N τa φ Z' D' L om) ^ 2 +
          (1 + ε⁻¹) * weakPairingBdy α N τa φ Z' L om ^ 2 := fun om ↦ by
        rw [h_decomp L om]
        have heq : weakPairingIntLap α N τa φ Z' L om + weakPairingBdy α N τa φ Z' L om +
            weakPairingDrift N τa φ D' L om + weakPairingMart α N τa φ Z' D' L om =
            (weakPairingIntLap α N τa φ Z' L om + weakPairingDrift N τa φ D' L om +
              weakPairingMart α N τa φ Z' D' L om) + weakPairingBdy α N τa φ Z' L om := by ring
        rw [heq]; exact h_young ε hε _ _
      have hint2 : Integrable (fun om ↦ S_box L om ^ 2) μ := by
        refine (hi1.add hi2).mono' ((hSbox_m L).pow_const 2).aestronglyMeasurable
          (.of_forall fun om ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt om
      refine ⟨hint2, ?_⟩
      calc ∫ om, S_box L om ^ 2 ∂μ
          ≤ ∫ om, ((1 + ε) * (weakPairingIntLap α N τa φ Z' L om +
              weakPairingDrift N τa φ D' L om + weakPairingMart α N τa φ Z' D' L om) ^ 2 +
              (1 + ε⁻¹) * weakPairingBdy α N τa φ Z' L om ^ 2) ∂μ :=
            integral_mono hint2 (hi1.add hi2) hpt
        _ = (1 + ε) * ∫ om, (weakPairingIntLap α N τa φ Z' L om +
              weakPairingDrift N τa φ D' L om + weakPairingMart α N τa φ Z' D' L om) ^ 2 ∂μ +
              (1 + ε⁻¹) * ∫ om, weakPairingBdy α N τa φ Z' L om ^ 2 ∂μ := by
            rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        _ ≤ (1 + ε) * (3 * (C_lap + C_dr + C_mart) * √a) +
              (1 + ε⁻¹) * ∫ om, weakPairingBdy α N τa φ Z' L om ^ 2 ∂μ := by
            have hml := (h_main_le L).2
            gcongr
  let K : ℝ := 3 * (C_lap + C_dr + C_mart) * √a
  have hT_nn : 0 ≤ T := ha.le.trans haT
  have hK_nn : 0 ≤ K := by dsimp only [K, C_lap, C_dr, C_mart, C_cov]; positivity
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min 1 ((δ / 4) / (3 * (K + 1)))
  have hε_pos : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have h_bdy_tend : Tendsto (fun L ↦ (1 + ε) * (1 + ε⁻¹) *
      ∫ om, weakPairingBdy α N τa φ Z' L om ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using h_bdy.2.const_mul ((1 + ε) * (1 + ε⁻¹))
  have htail_scaled : Tendsto (fun L ↦ (1 + ε⁻¹) *
      ∫ om, (S_box L om - S_inf om) ^ 2 ∂μ) atTop (𝓝 0) := by
    have heq : (fun L ↦ (1 + ε⁻¹) * ∫ om, (S_box L om - S_inf om) ^ 2 ∂μ) =
        fun L ↦ (1 + ε⁻¹) * (((N : ℝ)⁻¹) ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om) -
          ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om)) ^ 2 ∂μ) := by
      ext L
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun om ↦ ?_)
      dsimp only [S_box, S_inf]; ring
    rw [heq]
    simpa only [mul_zero] using (htail_0.const_mul (((N : ℝ)⁻¹) ^ 2)).const_mul (1 + ε⁻¹)
  have h_ev1 := h_bdy_tend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < δ / 4))
  have h_ev2 := htail_scaled.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < δ / 4))
  obtain ⟨L, hL1, hL2⟩ := (h_ev1.and h_ev2).exists
  have h_diff_int : Integrable (fun om ↦ (S_box L om - S_inf om) ^ 2) μ := by
    have h_sb := (hSbox_tight ε hε_pos L).1
    have h_dom := (h_sb.add hSinf_int).const_mul (2 : ℝ)
    have h_sm : AEMeasurable (fun om ↦ (S_box L om - S_inf om) ^ 2) μ := by
      have heq_s : (fun om ↦ (S_box L om - S_inf om) ^ 2) = fun om ↦ ((N : ℝ)⁻¹) ^ 2 *
          (∑ x ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om) -
            ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * (Z' τa x om - Z' 0 x om)) ^ 2 := by
        ext om; dsimp only [S_box, S_inf]; ring
      rw [heq_s]
      refine AEMeasurable.const_mul (AEMeasurable.pow_const ?_ 2) _
      refine (Finset.aemeasurable_fun_sum _ fun x _ ↦
        (hf_m x).const_mul _).sub (AEMeasurable.tsum fun x ↦ (hf_m x).const_mul _)
    refine h_dom.mono' h_sm.aestronglyMeasurable (.of_forall fun om ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (S_box L om + S_inf om)]
  have h_inf_le_L : ∫ om, S_inf om ^ 2 ∂μ ≤
      (1 + ε) * (∫ om, S_box L om ^ 2 ∂μ) +
        (1 + ε⁻¹) * (∫ om, (S_box L om - S_inf om) ^ 2 ∂μ) := by
    have h_sb := (hSbox_tight ε hε_pos L).1
    have hpt : ∀ om, S_inf om ^ 2 ≤
        (1 + ε) * S_box L om ^ 2 + (1 + ε⁻¹) * (S_box L om - S_inf om) ^ 2 := fun om ↦ by
      calc S_inf om ^ 2 = (S_box L om + (S_inf om - S_box L om)) ^ 2 := by ring
        _ ≤ (1 + ε) * S_box L om ^ 2 + (1 + ε⁻¹) * (S_inf om - S_box L om) ^ 2 :=
            h_young ε hε_pos _ _
        _ = (1 + ε) * S_box L om ^ 2 + (1 + ε⁻¹) * (S_box L om - S_inf om) ^ 2 := by ring
    have hi1 := h_sb.const_mul (1 + ε)
    have hi2 := h_diff_int.const_mul (1 + ε⁻¹)
    calc ∫ om, S_inf om ^ 2 ∂μ
        ≤ ∫ om, ((1 + ε) * S_box L om ^ 2 +
            (1 + ε⁻¹) * (S_box L om - S_inf om) ^ 2) ∂μ :=
          integral_mono hSinf_int (hi1.add hi2) hpt
      _ = (1 + ε) * (∫ om, S_box L om ^ 2 ∂μ) +
            (1 + ε⁻¹) * (∫ om, (S_box L om - S_inf om) ^ 2 ∂μ) := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  have h1eps_K : (1 + ε) ^ 2 * K ≤ K + δ / 4 := by
    have h_sq_diff : (1 + ε) ^ 2 - 1 ≤ 3 * ε := by nlinarith [hε_pos, hε_le1]
    have h_mul : ((1 + ε) ^ 2 - 1) * K ≤ 3 * ε * K :=
      mul_le_mul_of_nonneg_right h_sq_diff hK_nn
    have hε_bd : 3 * ε * K ≤ δ / 4 := by
      have hε_le2 : ε ≤ (δ / 4) / (3 * (K + 1)) := min_le_right _ _
      have hK1 : K + 1 ≠ 0 := by linarith
      calc 3 * ε * K ≤ 3 * ((δ / 4) / (3 * (K + 1))) * K := by gcongr
        _ = (δ / 4) * (K / (K + 1)) := by field_simp [hK1]
        _ ≤ (δ / 4) * 1 := by
            gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
        _ = δ / 4 := mul_one _
    linarith
  have hL_bd := (hSbox_tight ε hε_pos L).2
  calc ∫ om, S_inf om ^ 2 ∂μ
      ≤ (1 + ε) * (∫ om, S_box L om ^ 2 ∂μ) +
          (1 + ε⁻¹) * (∫ om, (S_box L om - S_inf om) ^ 2 ∂μ) := h_inf_le_L
    _ ≤ (1 + ε) * ((1 + ε) * K + (1 + ε⁻¹) * ∫ om, weakPairingBdy α N τa φ Z' L om ^ 2 ∂μ) +
          (1 + ε⁻¹) * (∫ om, (S_box L om - S_inf om) ^ 2 ∂μ) := by gcongr
    _ = (1 + ε) ^ 2 * K + (1 + ε) * (1 + ε⁻¹) *
          ∫ om, weakPairingBdy α N τa φ Z' L om ^ 2 ∂μ +
          (1 + ε⁻¹) * (∫ om, (S_box L om - S_inf om) ^ 2 ∂μ) := by ring
    _ ≤ (K + δ / 4) + δ / 4 + δ / 4 := add_le_add (add_le_add h1eps_K hL1.le) hL2.le
    _ ≤ K + δ := by linarith

end WeakPairingBridge

end ProbabilityTheory.MicroscopicLimit
