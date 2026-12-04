module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NarrowTilt

/-!
# Truncated Tilt Noise Bound for Microscopic Narrow-Wedge SHE

Proves `narrowWedge_tilt_noise_sum_le`, the uniform-in-`(N, R)` truncated-tilt Walsh martingale
noise $\ell^2$ bound.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff

namespace ProbabilityTheory.MicroscopicLimit

section NarrowWedgeTiltedNoise

/-- Uniform-in-`(N, R)` truncated-tilt Walsh martingale noise $\ell^2$ bound. -/
lemma narrowWedge_tilt_noise_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T r γ β R : ℝ} (hα : 0 < α) (hT : 0 < T) (hr : r ∈ Ioc (0 : ℝ) T)
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R_m : ℕ} (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R_m)
    (hZ_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ)
    (hZ_bd_N : ∃ β₀ < β, ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) T, ∀ y : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) y om| ^ 2 ∂μ ≤
        B * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ)))
    (hae_duhamel : ∀ᵐ om ∂μ, ∃ Cω : ℝ, 0 ≤ Cω ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |microscopicHeatMartingale α Z' D' τ y om| ≤
          Cω * Real.exp ((β / (N : ℝ) + 1) * |(y : ℝ)|)))
    (hQ_aesm : AEStronglyMeasurable (fun s : ℝ ↦ √s * ((N : ℝ)⁻¹ * ∑' y : ℤ,
      Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
        ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ))
      (volume.restrict (Ioc 0 T))) :
    let M' := microscopicHeatMartingale α Z' D'
    let Noise_N : ℤ → Ω → ℝ := fun x om ↦
      (M' ((N : ℝ) ^ 2 * r) x om - M' 0 x om) +
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * r), ∑' y : ℤ,
        (α / 2) * DiscreteHeat.discreteLaplacian
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r - u)) (x - y) *
          (M' u y om - M' 0 y om)
    let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R_m : ℝ) + 1)
    let L : ℝ := max γ β
    let A_noise : ℝ := C_cov * 2 * √(2 / α) * Real.exp (α * L ^ 2 * Real.cosh (2 * L) * T)
    let Q : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑' y : ℤ,
      Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
        ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ
    (∀ x : ℤ, AEMeasurable (Noise_N x) μ) ∧
      ∑' x : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ *
          Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ)))) *
          ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂μ ≤
        ENNReal.ofReal (A_noise * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) := by
  intro M' Noise_N C_cov L A_noise Q
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let τ : ℝ := (N : ℝ) ^ 2 * r
  have hτ_nn : 0 ≤ τ := mul_nonneg (sq_nonneg _) hr.1.le
  have hτ_TN : τ ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)
  let K_x : ℤ → ℝ → ℤ → ℝ :=
    fun x u y ↦ DiscreteHeat.discreteHeatKernel α (τ - u) (x - y)
  let K'_x : ℤ → ℝ → ℤ → ℝ := fun x u y ↦
    -((α / 2) * DiscreteHeat.discreteLaplacian
      (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y))
  let M_shift : ℝ → ℤ → Ω → ℝ := fun u y om ↦ M' u y om - M' 0 y om
  let W_L : ℤ → ℕ → Ω → ℝ := fun x Lb om ↦
    DiscreteHeat.pathwiseKernelIntegral 0 τ (DiscreteHeat.latticeBox Lb)
      (K_x x) (K'_x x) (fun u y ↦ M_shift u y om)
  have h_deriv : ∀ (x y : ℤ) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) τ),
      HasDerivWithinAt (fun s ↦ K_x x s y) (K'_x x u y) (Icc 0 τ) u := fun x y u hu ↦
    DiscreteHeat.hasDerivWithinAt_discreteHeatKernel_sub hα hu (x - y)
  have h_cont : ∀ (x y : ℤ), ContinuousOn (fun u ↦ K'_x x u y) (Icc 0 τ) := fun x y ↦ by
    refine ContinuousOn.neg (ContinuousOn.const_mul ?_ (α / 2))
    refine (((DiscreteHeat.continuous_discreteLaplacian_discreteHeatFourier α
      (x - y)).comp ((continuous_const (y := τ)).sub continuous_id)).continuousOn).congr
        fun u hu ↦ ?_
    simp only [Function.comp_apply, Pi.sub_apply, id_eq]
    rw [show DiscreteHeat.discreteHeatKernel α (τ - u) =
        DiscreteHeat.discreteHeatFourier α (τ - u) from
      funext (DiscreteHeat.discreteHeatKernel_eq_discreteHeatFourier
        hα (sub_nonneg.mpr hu.2))]
  obtain ⟨β₀, hβ₀_lt, B_N, hB_N_nn, hZ_bd_N'⟩ := hZ_bd_N
  have hZ_bd_box : ∀ (S : Finset ℤ),
      (∀ u ∈ Icc (0 : ℝ) τ, ∀ y ∈ S, Integrable (fun om ↦ |Z' u y om| ^ 2) μ) ∧
      ∃ B ≥ (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) τ, ∀ y ∈ S,
        ∫ om, |Z' u y om| ^ 2 ∂μ ≤ B := by
    intro S
    refine ⟨fun u hu y _ ↦ ?_, ?_⟩
    · have hs : u / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
        ⟨div_nonneg hu.1 (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr
          (hu.2.trans (hτ_TN.trans_eq (mul_comm _ _)))⟩
      simpa [mul_div_cancel₀ _ (pow_ne_zero 2 hN_ne)] using hZ_int (u / (N : ℝ) ^ 2) hs y
    · rcases S.eq_empty_or_nonempty with rfl | hSne
      · exact ⟨0, le_rfl, fun _ _ y hy ↦ absurd hy (Finset.notMem_empty y)⟩
      · refine ⟨S.sup' hSne (fun y ↦ B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))),
          le_trans (mul_nonneg hB_N_nn (Real.exp_pos _).le)
            (Finset.le_sup' (fun y : ℤ ↦ B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ)))
              hSne.choose_spec),
          fun u hu y hy ↦ ?_⟩
        have hs : u / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
          ⟨div_nonneg hu.1 (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr
            (hu.2.trans (hτ_TN.trans_eq (mul_comm _ _)))⟩
        have hbd := hZ_bd_N' (u / (N : ℝ) ^ 2) hs y
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hN_ne)] at hbd
        exact hbd.trans (Finset.le_sup'
          (fun y : ℤ ↦ B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) hy)
  have hL2_box : ∀ (x : ℤ) (Lb : ℕ),
      Integrable (fun om ↦ |W_L x Lb om| ^ 2) μ ∧
      ∫ om, |W_L x Lb om| ^ 2 ∂μ ≤
        ∫ om, (∫ u in (0 : ℝ)..τ, C_cov * (N : ℝ)⁻¹ *
          ∑ y ∈ DiscreteHeat.latticeBox Lb, (K_x x u y * Z' u y om) ^ 2) ∂μ := fun x Lb ↦
    integral_pathwiseKernelIntegral_sq_le_of_upgraded hN hCE hU hτ_nn le_rfl hτ_TN
      (DiscreteHeat.latticeBox Lb) (K_x x) (K'_x x)
      (fun y _ u hu ↦ h_deriv x y u hu) (fun y _ ↦ h_cont x y) (hZ_bd_box _)
  have hae_tend : ∀ x : ℤ,
      ∀ᵐ om ∂μ, Tendsto (fun Lb ↦ W_L x Lb om) atTop (𝓝 (Noise_N x om)) :=
    fun x ↦ by
      filter_upwards [hae_duhamel] with om ⟨Cω, hCω, hM_bd⟩
      have hm_cad : ∀ y : ℤ,
          IsCadlag (fun t : Icc (0 : ℝ) τ ↦ M_shift t.1 y om) := fun y ↦
        (isCadlag_restrict_Icc_nt (Icc_subset_Icc le_rfl hτ_TN) (fun t ↦ M' t y om)
          (hU.M'_cad om y)).sub IsCadlag.const
      have hm_bd : ∀ u ∈ Icc (0 : ℝ) τ, ∀ y : ℤ,
          |M_shift u y om - M_shift 0 y om| ≤
            (2 * Cω) * Real.exp ((β / (N : ℝ) + 1) * |(y : ℝ)|) :=
        fun u hu y ↦ by
          have h1 := hM_bd u ⟨hu.1, hu.2.trans hτ_TN⟩ y
          have h0 := hM_bd 0 ⟨le_rfl, mul_nonneg (sq_nonneg _) hT.le⟩ y
          calc |M_shift u y om - M_shift 0 y om|
              = |M' u y om - M' 0 y om| := by simp [M_shift]
            _ ≤ |M' u y om| + |M' 0 y om| := abs_sub _ _
            _ ≤ Cω * Real.exp ((β / (N : ℝ) + 1) * |(y : ℝ)|) +
                Cω * Real.exp ((β / (N : ℝ) + 1) * |(y : ℝ)|) := add_le_add h1 h0
            _ = _ := by ring
      simpa [W_L, M_shift, Noise_N, K_x, K'_x, τ, sub_self, sub_zero] using
        pathwiseKernelIntegral_tendsto_duhamel_noise hα hτ_nn (by positivity)
          (by positivity : 0 ≤ β / (N : ℝ) + 1) hm_cad hm_bd x
  have hM_jm : ∀ y : ℤ,
      Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ M' p.1.1 y p.2) := fun y ↦
    jointMeasurable_of_isCadlag_adapted hτ_nn
      (fun u hu ↦ (hU.M'_sm u ⟨hu.1, hu.2.trans hτ_TN⟩ y).measurable)
      (fun om ↦ isCadlag_restrict_Icc_nt (Icc_subset_Icc le_rfl hτ_TN)
        (fun t ↦ M' t y om) (hU.M'_cad om y))
  have hW_m : ∀ (x : ℤ) (Lb : ℕ), Measurable (W_L x Lb) := fun x Lb ↦ by
    have hsum_eq : W_L x Lb = fun om ↦ ∑ y ∈ DiscreteHeat.latticeBox Lb,
        (K_x x τ y * M_shift τ y om - ∫ u in (0 : ℝ)..τ, K'_x x u y * M_shift u y om) := by
      ext om
      dsimp only [W_L]
      rw [DiscreteHeat.pathwiseKernelIntegral_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [M_shift]
    rw [hsum_eq]
    refine Finset.measurable_sum _ fun y _ ↦ ?_
    have hm1 : Measurable (fun om ↦ K_x x τ y * M_shift τ y om) :=
      measurable_const.mul (((hU.M'_sm τ ⟨hτ_nn, hτ_TN⟩ y).measurable.mono
        ((ℱ.ambientNullAugmentation μ).rightCont.le τ) le_rfl).sub
        ((hU.M'_sm 0 ⟨le_rfl, mul_nonneg (sq_nonneg _) hT.le⟩ y).measurable.mono
          ((ℱ.ambientNullAugmentation μ).rightCont.le 0) le_rfl))
    have hm2 : Measurable (fun om ↦ ∫ u in (0 : ℝ)..τ, K'_x x u y * M_shift u y om) := by
      refine measurable_intervalIntegral_of_jointMeasurable hτ_nn ?_
      have hK'_m : Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ K'_x x p.1.1 y) :=
        (continuousOn_iff_continuous_domRestrict.mp (h_cont x y)).measurable.comp measurable_fst
      have hM0_m : Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ M' 0 y p.2) :=
        ((hU.M'_sm 0 ⟨le_rfl, mul_nonneg (sq_nonneg _) hT.le⟩ y).measurable.mono
          ((ℱ.ambientNullAugmentation μ).rightCont.le 0) le_rfl).comp measurable_snd
      exact hK'_m.mul ((hM_jm y).sub hM0_m)
    exact hm1.sub hm2
  have hNoise_aem : ∀ x : ℤ, AEMeasurable (Noise_N x) μ := fun x ↦
    aemeasurable_of_tendsto_metrizable_ae' (fun Lb ↦ (hW_m x Lb).aemeasurable) (hae_tend x)
  refine ⟨hNoise_aem, ?_⟩
  have hC_cov_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
  have hK_jm : ∀ (x y : ℤ), Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ K_x x p.1.1 y) :=
    fun x y ↦
      (continuousOn_iff_continuous_domRestrict.mp (fun u hu ↦
        (h_deriv x y u hu).continuousWithinAt)).measurable.comp measurable_fst
  have hZ_jm : ∀ y : ℤ,
      Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ Z' p.1.1 y p.2) := fun y ↦
    jointMeasurable_Z'_of_upgraded hU hτ_nn le_rfl hτ_TN y
  have hZ_sq_int : ∀ (x : ℤ) (Lb : ℕ),
      Integrable (fun om ↦ ∫ u in (0 : ℝ)..τ, C_cov * (N : ℝ)⁻¹ *
        ∑ y ∈ DiscreteHeat.latticeBox Lb, (K_x x u y * Z' u y om) ^ 2) μ := fun x Lb ↦ by
    let f : ℝ → Ω → ℝ := fun u om ↦
      C_cov * (N : ℝ)⁻¹ * ∑ y ∈ DiscreteHeat.latticeBox Lb, (K_x x u y * Z' u y om) ^ 2
    have hf_jm : Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ f p.1.1 p.2) :=
      (Finset.measurable_sum _ fun y _ ↦
        ((hK_jm x y).mul (hZ_jm y)).pow_const 2).const_mul _
    have hf_cad : ∀ om, IsCadlag (fun u : Icc (0 : ℝ) τ ↦ f u.1 om) := fun om ↦ by
      dsimp only [f]
      refine isCadlag_const_mul_nt _ (isCadlag_finset_sum_nt _ fun y _ ↦ ?_)
      have hKc : ContinuousOn (fun u ↦ K_x x u y) (Icc 0 τ) := fun u hu ↦
        (h_deriv x y u hu).continuousWithinAt
      have hKc' : Continuous (fun u : Icc (0 : ℝ) τ ↦ K_x x u.1 y) :=
        continuousOn_iff_continuous_domRestrict.mp hKc
      have hc1 : IsCadlag (fun u : Icc (0 : ℝ) τ ↦ K_x x u y) :=
        ⟨fun u ↦ hKc'.continuousAt.continuousWithinAt,
          fun u ↦ ⟨K_x x u.1 y,
            hKc'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
      exact (hc1.mul (isCadlag_restrict_Icc_nt (Icc_subset_Icc le_rfl hτ_TN)
        (fun t ↦ Z' t y om) (hU.Z'_cad om y))).continuous_comp (continuous_pow 2)
    have hK_bd : ∀ y ∈ DiscreteHeat.latticeBox Lb, ∃ Ck ≥ (0 : ℝ),
        ∀ u ∈ Icc (0 : ℝ) τ, |K_x x u y| ≤ Ck := fun y _ ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
        (fun u hu ↦ (h_deriv x y u hu).continuousWithinAt.abs)
      exact ⟨max M 0, le_max_right _ _,
        fun u hu ↦ (hM ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
    have hZ_bd_box2 := hZ_bd_box (DiscreteHeat.latticeBox Lb)
    obtain ⟨B_box, _hB_box_nn, hB_box⟩ := hZ_bd_box2.2
    have hK_max : ∃ CK ≥ (0 : ℝ), ∀ y ∈ DiscreteHeat.latticeBox Lb,
        ∀ u ∈ Icc (0 : ℝ) τ, |K_x x u y| ≤ CK := by
      choose Ck hCk0 hCk using hK_bd
      refine ⟨∑ y ∈ (DiscreteHeat.latticeBox Lb).attach, Ck y.1 y.2,
        Finset.sum_nonneg fun y _ ↦ hCk0 y.1 y.2,
        fun y hy u hu ↦ (hCk y hy u hu).trans ?_⟩
      exact Finset.single_le_sum
        (f := fun z : {z : ℤ // z ∈ DiscreteHeat.latticeBox Lb} ↦ Ck z.1 z.2)
        (fun z _ ↦ hCk0 z.1 z.2) (Finset.mem_attach _ ⟨y, hy⟩)
    obtain ⟨CK, hCK0, hCK⟩ := hK_max
    have h_term_int : ∀ u ∈ Icc (0 : ℝ) τ, ∀ y ∈ DiscreteHeat.latticeBox Lb,
        Integrable (fun om ↦ (K_x x u y * Z' u y om) ^ 2) μ := fun u hu y hy ↦ by
      have hmZ : Measurable (fun om ↦ (K_x x u y * Z' u y om) ^ 2) :=
        (((hU.Z'_sm u ⟨hu.1, hu.2.trans hτ_TN⟩ y).measurable.mono
          ((ℱ.ambientNullAugmentation μ).rightCont.le u) le_rfl).const_mul
            (K_x x u y)).pow_const 2
      refine ((hZ_bd_box2.1 u hu y hy).const_mul (CK ^ 2)).mono hmZ.aestronglyMeasurable
        (.of_forall fun om ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg CK) (sq_nonneg _)),
        mul_pow, ← sq_abs (K_x x u y), ← sq_abs (Z' u y om)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
        rw [abs_of_nonneg hCK0, abs_abs]; exact hCK y hy u hu)) (sq_nonneg _)
    have hm_int := measurable_and_integral_intervalIntegral_abs_pow_le hτ_nn (q := 1) le_rfl
      (f := f) hf_jm hf_cad
      (fun u hu ↦ by
        have heq_f : (fun om ↦ |f u om| ^ 1) = f u := by
          ext om
          rw [pow_one, abs_of_nonneg (mul_nonneg (mul_nonneg hC_cov_nn (inv_nonneg.mpr hN_pos.le))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        rw [heq_f]
        exact (integrable_finsetSum _ fun y hy ↦ h_term_int u hu y hy).const_mul _)
      (hB_nn := by positivity)
      (B := C_cov * (N : ℝ)⁻¹ * (CK ^ 2 * ((DiscreteHeat.latticeBox Lb).card : ℝ) * B_box))
      (fun u hu ↦ by
        have heq_f : ∀ om, |f u om| ^ 1 = f u om := fun om ↦ by
          rw [pow_one, abs_of_nonneg (mul_nonneg (mul_nonneg hC_cov_nn (inv_nonneg.mpr hN_pos.le))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        simp_rw [heq_f, f, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_cov_nn (inv_nonneg.mpr hN_pos.le))
        rw [integral_finsetSum _ fun y hy ↦ h_term_int u hu y hy]
        calc ∑ y ∈ DiscreteHeat.latticeBox Lb, ∫ om, (K_x x u y * Z' u y om) ^ 2 ∂μ
            ≤ ∑ y ∈ DiscreteHeat.latticeBox Lb, CK ^ 2 * B_box :=
              Finset.sum_le_sum fun y hy ↦ by
                have heq : (fun om ↦ (K_x x u y * Z' u y om) ^ 2) =
                    fun om ↦ K_x x u y ^ 2 * |Z' u y om| ^ 2 := by
                  ext om; rw [mul_pow, sq_abs]
                rw [heq, integral_const_mul]
                exact mul_le_mul (sq_le_sq.mpr (by rw [abs_of_nonneg hCK0]; exact hCK y hy u hu))
                  (hB_box u hu y hy) (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          _ = CK ^ 2 * ((DiscreteHeat.latticeBox Lb).card : ℝ) * B_box := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring)
    refine hm_int.2.1.congr (.of_forall fun om ↦ ?_)
    dsimp only; rw [pow_one]
    exact intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le hτ_nn]
      exact .of_forall fun u _ ↦ abs_of_nonneg (mul_nonneg
        (mul_nonneg hC_cov_nn (inv_nonneg.mpr hN_pos.le))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  let clamp : ℝ → Icc (0 : ℝ) τ := fun u ↦
    ⟨min τ (max 0 u), le_min hτ_nn (le_max_left 0 u), min_le_left τ _⟩
  have hclamp_m : Measurable clamp :=
    ((continuous_const (y := τ)).min ((continuous_const (y := (0 : ℝ))).max
      continuous_id)).subtype_mk _ |>.measurable
  let F : ℤ → ℤ → ℝ × Ω → ℝ≥0∞ := fun x y p ↦
    if p.1 ∈ Ioo (0 : ℝ) τ then
      ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ * (K_x x (clamp p.1).1 y * Z' (clamp p.1).1 y p.2) ^ 2)
    else 0
  have hF_m : ∀ x y : ℤ, Measurable (F x y) := fun x y ↦ by
    refine Measurable.ite (measurableSet_Ioo.preimage measurable_fst) ?_ measurable_const
    have h1 : Measurable (fun p : ℝ × Ω ↦ K_x x (clamp p.1).1 y) :=
      (hK_jm x y).comp (hclamp_m.prodMap measurable_id)
    have h2 : Measurable (fun p : ℝ × Ω ↦ Z' (clamp p.1).1 y p.2) :=
      (hZ_jm y).comp (hclamp_m.prodMap measurable_id)
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul ((h1.mul h2).pow_const 2))
  have hNoise_le_F : ∀ x : ℤ,
      ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂μ ≤
        ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := fun x ↦ by
    have hae_lim : ∀ᵐ om ∂μ, ENNReal.ofReal (|Noise_N x om| ^ 2) =
        liminf (fun Lb ↦ ENNReal.ofReal (|W_L x Lb om| ^ 2)) atTop := by
      filter_upwards [hae_tend x] with om hom
      exact (((ENNReal.continuous_ofReal.comp (continuous_pow 2)).comp
        continuous_abs).continuousAt.tendsto.comp hom).liminf_eq.symm
    have hfatou : ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂μ ≤
        liminf (fun Lb ↦ ∫⁻ om, ENNReal.ofReal (|W_L x Lb om| ^ 2) ∂μ) atTop := by
      rw [lintegral_congr_ae hae_lim]
      exact lintegral_liminf_le' fun Lb ↦
        (ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp (hW_m x Lb)).pow_const 2)).aemeasurable
    refine hfatou.trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun Lb ↦ ?_).frequently)
    have h1 : ∫⁻ om, ENNReal.ofReal (|W_L x Lb om| ^ 2) ∂μ =
        ENNReal.ofReal (∫ om, |W_L x Lb om| ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hL2_box x Lb).1
        (.of_forall fun _ ↦ sq_nonneg _)).symm
    have h2 : ENNReal.ofReal (∫ om, |W_L x Lb om| ^ 2 ∂μ) ≤
        ENNReal.ofReal (∫ om, (∫ u in (0 : ℝ)..τ, C_cov * (N : ℝ)⁻¹ *
          ∑ y ∈ DiscreteHeat.latticeBox Lb, (K_x x u y * Z' u y om) ^ 2) ∂μ) :=
      ENNReal.ofReal_le_ofReal (hL2_box x Lb).2
    have h3 : ENNReal.ofReal (∫ om, (∫ u in (0 : ℝ)..τ, C_cov * (N : ℝ)⁻¹ *
          ∑ y ∈ DiscreteHeat.latticeBox Lb, (K_x x u y * Z' u y om) ^ 2) ∂μ) =
        ∫⁻ om, ENNReal.ofReal (∫ u in (0 : ℝ)..τ, C_cov * (N : ℝ)⁻¹ *
          ∑ y ∈ DiscreteHeat.latticeBox Lb, (K_x x u y * Z' u y om) ^ 2) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal (hZ_sq_int x Lb)
        (.of_forall fun om ↦ intervalIntegral.integral_nonneg hτ_nn fun u _ ↦
          mul_nonneg (mul_nonneg hC_cov_nn (inv_nonneg.mpr hN_pos.le))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [h1]
    refine h2.trans (h3.trans_le (lintegral_mono fun om ↦ ?_))
    have hint_u : IntegrableOn (fun u ↦ C_cov * (N : ℝ)⁻¹ *
          ∑ y ∈ DiscreteHeat.latticeBox Lb, (K_x x u y * Z' u y om) ^ 2) (Ioo 0 τ) volume := by
      let g : ℝ → ℝ := fun u ↦ C_cov * (N : ℝ)⁻¹ *
        ∑ y ∈ DiscreteHeat.latticeBox Lb, (K_x x u y * Z' u y om) ^ 2
      have hf_cad : IsCadlag (fun u : Icc (0 : ℝ) τ ↦ g u.1) := by
        refine isCadlag_const_mul_nt _ (isCadlag_finset_sum_nt _ fun y _ ↦ ?_)
        have hKc : ContinuousOn (fun u ↦ K_x x u y) (Icc 0 τ) := fun u hu ↦
          (h_deriv x y u hu).continuousWithinAt
        have hKc' : Continuous (fun u : Icc (0 : ℝ) τ ↦ K_x x u.1 y) :=
          continuousOn_iff_continuous_domRestrict.mp hKc
        have hc1 : IsCadlag (fun u : Icc (0 : ℝ) τ ↦ K_x x u.1 y) :=
          ⟨fun u ↦ hKc'.continuousAt.continuousWithinAt,
            fun u ↦ ⟨K_x x u.1 y,
              hKc'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
        exact (hc1.mul (isCadlag_restrict_Icc_nt (Icc_subset_Icc le_rfl hτ_TN)
          (fun t ↦ Z' t y om) (hU.Z'_cad om y))).continuous_comp (continuous_pow 2)
      have hii := DiscreteHeat.intervalIntegrable_of_isCadlag (f := g) hf_cad
        ⟨le_rfl, hτ_nn⟩ ⟨hτ_nn, le_rfl⟩
      exact hii.1.mono_set Ioo_subset_Ioc_self
    calc ENNReal.ofReal (∫ u in (0 : ℝ)..τ, C_cov * (N : ℝ)⁻¹ *
            ∑ y ∈ DiscreteHeat.latticeBox Lb, (K_x x u y * Z' u y om) ^ 2)
        = ∫⁻ u in Ioo (0 : ℝ) τ, ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ *
            ∑ y ∈ DiscreteHeat.latticeBox Lb, (K_x x u y * Z' u y om) ^ 2) ∂volume := by
          rw [intervalIntegral.integral_of_le hτ_nn, integral_Ioc_eq_integral_Ioo,
            ← ofReal_integral_eq_lintegral_ofReal hint_u
              (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦
                mul_nonneg (mul_nonneg hC_cov_nn (inv_nonneg.mpr hN_pos.le))
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      _ ≤ ∫⁻ u in Ioo (0 : ℝ) τ, ∑' y : ℤ, F x y (u, om) ∂volume := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
          have hclamp_eq : (clamp u).1 = u := by
            simp [clamp, max_eq_right hu.1.le, min_eq_right hu.2.le]
          have hbox : ∑ y ∈ DiscreteHeat.latticeBox Lb,
                ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ * (K_x x u y * Z' u y om) ^ 2) ≤
              ∑' y : ℤ, F x y (u, om) := by
            have heq_f : ∀ y ∈ DiscreteHeat.latticeBox Lb,
                ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ * (K_x x u y * Z' u y om) ^ 2) =
                  F x y (u, om) := fun y _ ↦ by
              have hu' : 0 < u ∧ u < τ := hu
              simp [F, hu', hclamp_eq]
            rw [Finset.sum_congr rfl heq_f]
            exact sum_le_tsum (DiscreteHeat.latticeBox Lb)
          refine (le_of_eq ?_).trans hbox
          rw [Finset.mul_sum]
          exact ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)
      _ ≤ ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume := setLIntegral_le_lintegral _ _
  let w : ℤ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))))
  have hsum1 : ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂μ ≤
      ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ :=
    tsum_le_tsum fun x ↦ mul_le_mul_of_nonneg_left (hNoise_le_F x) zero_le
  have hswap :
      ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ =
      ∫⁻ u, ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ∂volume := by
    have hm_x : ∀ x : ℤ,
        Measurable (fun om ↦ ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume) :=
      fun x ↦ ((Measurable.tsum fun y ↦ hF_m x y).const_mul (w x)).lintegral_prod_left'
    have hm_tot :
        Measurable (fun p : Ω × ℝ ↦ ∑' x : ℤ, w x * ∑' y : ℤ, F x y (p.2, p.1)) :=
      Measurable.tsum fun x ↦
        (Measurable.tsum fun y ↦ (hF_m x y).comp measurable_swap).const_mul (w x)
    calc ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ
        = ∑' x : ℤ, ∫⁻ om, ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          refine tsum_congr fun x ↦ ?_
          rw [← lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun om ↦ ?_
          rw [← lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ om, ∑' x : ℤ, ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          rw [← lintegral_tsum fun x ↦ (hm_x x).aemeasurable]
      _ = ∫⁻ om, ∫⁻ u, ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          refine lintegral_congr fun om ↦ ?_
          have hm_u : ∀ x : ℤ,
              Measurable (fun u ↦ w x * ∑' y : ℤ, F x y (u, om)) := fun x ↦
            measurable_const.mul (Measurable.tsum fun y ↦
              (hF_m x y).comp (measurable_id.prodMk measurable_const))
          rw [← lintegral_tsum fun x ↦ (hm_u x).aemeasurable]
      _ = ∫⁻ u, ∫⁻ om, ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om) ∂μ ∂volume :=
          lintegral_lintegral_swap hm_tot.aemeasurable
      _ = ∫⁻ u, ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ∂volume := by
          refine lintegral_congr fun u ↦ ?_
          have heq_om : (fun om ↦ ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om)) =
              fun om ↦ ∑' y : ℤ, ∑' x : ℤ, w x * F x y (u, om) := by
            ext om
            simp_rw [← ENNReal.tsum_mul_left]
            exact tsum_comm
          have hm_yx : ∀ y x : ℤ, Measurable (fun om ↦ w x * F x y (u, om)) := fun y x ↦
            measurable_const.mul ((hF_m x y).comp (measurable_const.prodMk measurable_id))
          rw [heq_om, lintegral_tsum fun y ↦ (Measurable.tsum fun x ↦ hm_yx y x).aemeasurable]
          refine tsum_congr fun y ↦ ?_
          rw [lintegral_tsum fun x ↦ (hm_yx y x).aemeasurable]
          refine tsum_congr fun x ↦ ?_
          exact lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top
  have hgb : 0 ≤ γ + β := add_nonneg hγ hβ
  have hsum_diff : Summable fun y : ℤ ↦ Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
    have hc : 0 < (β - β₀) / (N : ℝ) := div_pos (sub_pos.mpr hβ₀_lt) hN_pos
    simpa [neg_div, mul_div_assoc, neg_mul] using
      (summable_exp_neg_abs_int' hc).congr fun y ↦ by congr 1; ring
  have hQ_summ : ∀ s ∈ Icc (0 : ℝ) T, Summable fun y : ℤ ↦
      Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
        ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ := fun s hs ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ ↦ sq_nonneg _)) (fun y ↦ ?_)
      (hsum_diff.mul_left (Real.exp ((γ + β) * R) * B_N))
    have hbd := hZ_bd_N' s hs y
    simp_rw [sq_abs] at hbd
    have hphi :=
      exp_phiTrunc_le_exp_R (γ := γ) (β := β) (R := R) (u := |(y : ℝ)| / (N : ℝ)) hgb
    have hexp : Real.exp ((γ + β) * R) * Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
          (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
        Real.exp ((γ + β) * R) * B_N * Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
      rw [show Real.exp ((γ + β) * R) * Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
            (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
          Real.exp ((γ + β) * R) * B_N *
            (Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
              Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) by
          ring,
        ← Real.exp_add,
        show -β * (|(y : ℝ)| / (N : ℝ)) + β₀ * |(y : ℝ)| / (N : ℝ) =
          -(β - β₀) * |(y : ℝ)| / (N : ℝ) by ring]
    exact (mul_le_mul hphi hbd (integral_nonneg fun _ ↦ sq_nonneg _)
      (by positivity)).trans_eq hexp
  have hQ_ub : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ Q s ∧
      Q s ≤ Real.exp ((γ + β) * R) * B_N * (N : ℝ)⁻¹ *
        ∑' y : ℤ, Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := fun s hs ↦ by
    refine ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (tsum_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)), ?_⟩
    have hts := (hQ_summ s hs).tsum_le_tsum (fun y ↦ by
      have hbd := hZ_bd_N' s hs y
      simp_rw [sq_abs] at hbd
      have hphi := exp_phiTrunc_le_exp_R (γ := γ) (β := β) (R := R)
        (u := |(y : ℝ)| / (N : ℝ)) hgb
      have hexp : Real.exp ((γ + β) * R) * Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
            (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
          Real.exp ((γ + β) * R) * B_N * Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
        rw [show Real.exp ((γ + β) * R) * Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
              (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
            Real.exp ((γ + β) * R) * B_N *
              (Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
                Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) by
            ring,
          ← Real.exp_add,
          show -β * (|(y : ℝ)| / (N : ℝ)) + β₀ * |(y : ℝ)| / (N : ℝ) =
            -(β - β₀) * |(y : ℝ)| / (N : ℝ) by ring]
      exact (mul_le_mul hphi hbd (integral_nonneg fun _ ↦ sq_nonneg _)
        (by positivity)).trans_eq hexp) (hsum_diff.mul_left _)
    rw [tsum_mul_left] at hts
    exact (mul_le_mul_of_nonneg_left hts (inv_nonneg.mpr hN_pos.le)).trans_eq (by ring)
  have h_u_bd : ∀ u : ℝ,
      ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ≤
        if u ∈ Ioo (0 : ℝ) τ then
          ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
            ENNReal.ofReal (A_noise * Q (u / (N : ℝ) ^ 2) * (√(r - u / (N : ℝ) ^ 2))⁻¹)
        else 0 := fun u ↦ by
    by_cases hu : u ∈ Ioo (0 : ℝ) τ
    · simp only [hu, ↓reduceIte]
      have hclamp_eq : (clamp u).1 = u := by
        simp [clamp, max_eq_right hu.1.le, min_eq_right hu.2.le]
      have hu_s : u / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
        ⟨div_nonneg hu.1.le (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr
          (hu.2.le.trans (hτ_TN.trans_eq (mul_comm _ _)))⟩
      have hr'_pos : 0 < r - u / (N : ℝ) ^ 2 := by
        rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hN_pos)]
        exact hu.2.trans_eq (mul_comm _ _)
      have hr'_le : r - u / (N : ℝ) ^ 2 ≤ T :=
        (sub_le_self r (div_nonneg hu.1.le (sq_nonneg _))).trans hr.2
      have h_om : ∀ x y : ℤ, ∫⁻ om, F x y (u, om) ∂μ =
          ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ * K_x x u y ^ 2) *
            ENNReal.ofReal (∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) :=
        fun x y ↦ by
          have hint_Z :
              Integrable (fun om ↦ Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2) μ := by
            have hz := hZ_int (u / (N : ℝ) ^ 2) hu_s y
            simpa [sq_abs] using hz
          have heq_om : (fun om ↦ F x y (u, om)) = fun om ↦
              ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ * K_x x u y ^ 2) *
                ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2) := by
            ext om
            have hu_eq : (N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2) = u :=
              mul_div_cancel₀ _ (pow_ne_zero 2 hN_ne)
            simp only [F, hu, ↓reduceIte, hclamp_eq, hu_eq]
            rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
          rw [heq_om, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal hint_Z (.of_forall fun _ ↦ sq_nonneg _)]
      have hK_tsum : ∀ y : ℤ, (N : ℝ) * ∑' x : ℤ,
            Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y ^ 2 ≤
          2 * √(2 / α) * Real.exp (α * L ^ 2 * Real.cosh (2 * L) * T) *
            (√(r - u / (N : ℝ) ^ 2))⁻¹ *
            Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) := fun y ↦ by
        have hker := tsum_discreteHeatKernel_sq_mul_exp_phiTrunc_le (R := R) hα hr'_pos
          hγ hβ hN y
        have heq_τ : (N : ℝ) ^ 2 * (r - u / (N : ℝ) ^ 2) = τ - u := by
          dsimp only [τ]; field_simp [hN_ne]
        simp_rw [K_x, heq_τ] at hker ⊢
        refine hker.trans ?_
        gcongr
      have hK_summ : ∀ y : ℤ, Summable fun x : ℤ ↦
          Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y ^ 2 := fun y ↦ by
        have hτu : 0 ≤ τ - u := sub_nonneg.mpr hu.2.le
        have hker_sum : Summable fun x : ℤ ↦
            DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) :=
          ((Equiv.subRight y).summable_iff).mpr
            (DiscreteHeat.summable_discreteHeatKernel α (τ - u))
        refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          (fun x ↦ ?_) (hker_sum.mul_left (Real.exp ((γ + β) * R)))
        have hphi : phiTrunc γ β R (|(x : ℝ)| / (N : ℝ)) ≤ (γ + β) * R := by
          have h1 :=
            phiTrunc_le_neg (γ := γ) (β := β) (R := R) (u := |(x : ℝ)| / (N : ℝ)) hgb
          have h2 : 0 ≤ β * (|(x : ℝ)| / (N : ℝ)) := by positivity
          linarith
        have h1 : Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) ≤
            Real.exp ((γ + β) * R) :=
          Real.exp_le_exp.mpr hphi
        have h2 : K_x x u y ^ 2 ≤ K_x x u y := by
          have hk0 := DiscreteHeat.discreteHeatKernel_nonneg α (τ - u) (x - y)
          have hk1 : DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) ≤ 1 := by
            simpa [DiscreteHeat.tsum_discreteHeatKernel hα hτu] using
              (DiscreteHeat.summable_discreteHeatKernel α (τ - u)).le_tsum (x - y)
                fun z _ ↦ DiscreteHeat.discreteHeatKernel_nonneg α (τ - u) z
          nlinarith [hk0, hk1]
        exact mul_le_mul h1 h2 (sq_nonneg _) (Real.exp_pos _).le
      have hx_le : ∀ y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ≤
          ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
            ENNReal.ofReal (A_noise * (√(r - u / (N : ℝ) ^ 2))⁻¹) *
            ENNReal.ofReal ((N : ℝ)⁻¹ *
              Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) := fun y ↦ by
        simp_rw [h_om]
        have hrew : ∀ x : ℤ, w x * (ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ * K_x x u y ^ 2) *
              ENNReal.ofReal (∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ)) =
            ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ *
              (Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y ^ 2)) *
              ENNReal.ofReal ((N : ℝ)⁻¹ *
                ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) := fun x ↦ by
          dsimp only [w]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        simp_rw [hrew, ENNReal.tsum_mul_right]
        have hts_x : ∑' x : ℤ, ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ *
              (Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y ^ 2)) ≤
            ENNReal.ofReal (A_noise * ((N : ℝ) ^ 2)⁻¹ * (√(r - u / (N : ℝ) ^ 2))⁻¹ *
              Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ)))) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ((hK_summ y).mul_left _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left]
          have hk := hK_tsum y
          have hle : C_cov * (N : ℝ)⁻¹ * ∑' x : ℤ,
              Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y ^ 2 =
              C_cov * ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑' x : ℤ,
                Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y ^ 2) := by
            field_simp [hN_ne]
          rw [hle]
          calc C_cov * ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑' x : ℤ,
                  Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y ^ 2)
              ≤ C_cov * ((N : ℝ) ^ 2)⁻¹ *
                  (2 * √(2 / α) * Real.exp (α * L ^ 2 * Real.cosh (2 * L) * T) *
                    (√(r - u / (N : ℝ) ^ 2))⁻¹ *
                    Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ)))) := by gcongr
            _ = A_noise * ((N : ℝ) ^ 2)⁻¹ * (√(r - u / (N : ℝ) ^ 2))⁻¹ *
                  Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) := by
                dsimp only [A_noise]; ring
        refine (mul_le_mul_of_nonneg_right hts_x zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      refine (tsum_le_tsum hx_le).trans_eq ?_
      rw [ENNReal.tsum_mul_left]
      have hts_y : ∑' y : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ *
            Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
            ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) =
          ENNReal.ofReal (Q (u / (N : ℝ) ^ 2)) := by
        have heq_y : ∀ y : ℤ, (N : ℝ)⁻¹ *
              Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ =
            (N : ℝ)⁻¹ * (Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) :=
          fun y ↦ mul_assoc _ _ _
        simp_rw [heq_y]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ by positivity)
          ((hQ_summ (u / (N : ℝ) ^ 2) hu_s).mul_left _), tsum_mul_left]
      rw [hts_y, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    · simp only [hu, ↓reduceIte]
      have hnot : ¬(0 < u ∧ u < τ) := hu
      have hzero : ∀ (y x : ℤ), ∫⁻ om, F x y (u, om) ∂μ = 0 :=
        fun y x ↦ by simp [F, hnot]
      simp [hzero]
  refine hsum1.trans (hswap.le.trans ((lintegral_mono h_u_bd).trans ?_))
  have hQ_aesm_Ioo : AEStronglyMeasurable (fun s ↦ Q s * (√(r - s))⁻¹)
      (volume.restrict (Ioo 0 r)) := by
    have hsub : Ioo (0 : ℝ) r ⊆ Ioc 0 T := fun s hs ↦ ⟨hs.1, hs.2.le.trans hr.2⟩
    have h1 : AEStronglyMeasurable (fun s : ℝ ↦ √s * Q s) (volume.restrict (Ioo 0 r)) :=
      hQ_aesm.mono_set hsub
    have h2 : AEStronglyMeasurable (fun s : ℝ ↦ (√s)⁻¹ * (√s * Q s))
        (volume.restrict (Ioo 0 r)) :=
      (Real.continuous_sqrt.measurable.inv.aestronglyMeasurable).mul h1
    have h3 : AEStronglyMeasurable Q (volume.restrict (Ioo 0 r)) := by
      refine h2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsq : √s ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
      field_simp [hsq]
    exact h3.mul ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable.inv
      |>.aestronglyMeasurable)
  let M_Q_bound : ℝ := Real.exp ((γ + β) * R) * B_N * (N : ℝ)⁻¹ *
    ∑' y : ℤ, Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ))
  have hQ_int : IntegrableOn (fun s ↦ Q s * (√(r - s))⁻¹) (Ioo 0 r) volume := by
    refine ((integrableOn_inv_sqrt_sub hr.1.le).const_mul M_Q_bound).mono' hQ_aesm_Ioo ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans hr.2⟩
    have hQ_bd := hQ_ub s hsIcc
    rw [Real.norm_of_nonneg (mul_nonneg hQ_bd.1 (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
    exact mul_le_mul_of_nonneg_right hQ_bd.2 (inv_nonneg.mpr (Real.sqrt_nonneg _))
  let φ : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) r).indicator fun s ↦
    ENNReal.ofReal (A_noise * (Q s * (√(r - s))⁻¹))
  have hφ_aem : AEMeasurable φ volume := by
    refine (aemeasurable_indicator_iff measurableSet_Ioo).mpr ?_
    exact (hQ_aesm_Ioo.const_mul A_noise).aemeasurable.ennreal_ofReal
  have heq_φ : (fun u : ℝ ↦ if u ∈ Ioo (0 : ℝ) τ then
        ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
          ENNReal.ofReal (A_noise * Q (u / (N : ℝ) ^ 2) * (√(r - u / (N : ℝ) ^ 2))⁻¹)
      else 0) = fun u ↦ ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * φ (u / (N : ℝ) ^ 2) := by
    ext u
    have hmem : u ∈ Ioo (0 : ℝ) τ ↔ u / (N : ℝ) ^ 2 ∈ Ioo (0 : ℝ) r := by
      simp only [mem_Ioo, τ, div_pos_iff_of_pos_right (sq_pos_of_pos hN_pos),
        div_lt_iff₀ (sq_pos_of_pos hN_pos), mul_comm r ((N : ℝ) ^ 2)]
    by_cases hu : u ∈ Ioo (0 : ℝ) τ
    · simp only [hu, ↓reduceIte, φ, Set.indicator_of_mem (hmem.mp hu), mul_assoc]
    · simp only [hu, ↓reduceIte, φ, Set.indicator_of_notMem (hmem.not.mp hu), mul_zero]
  rw [heq_φ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hc_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hsmul : volume = ENNReal.ofReal ((N : ℝ) ^ 2) •
      Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume := by
    simpa [abs_of_pos hc_pos] using (Real.smul_map_volume_mul_left hc_pos.ne').symm
  have hac_div : Measure.map (fun u : ℝ ↦ ((N : ℝ) ^ 2)⁻¹ * u) volume ≪ volume := by
    rw [Real.map_volume_mul_left (inv_ne_zero hc_pos.ne')]
    exact Measure.smul_absolutelyContinuous
  have hm_div : AEMeasurable (fun u ↦ φ (u / (N : ℝ) ^ 2)) volume := by
    have hqmp : MeasureTheory.QuasiMeasurePreserving
        (fun u : ℝ ↦ ((N : ℝ) ^ 2)⁻¹ * u) volume volume :=
      ⟨(measurable_const.mul measurable_id).aemeasurable, hac_div⟩
    convert hφ_aem.comp_quasiMeasurePreserving hqmp using 1
    ext u; simp [div_eq_inv_mul]
  have hmap_aem : AEMeasurable (fun u ↦ φ (u / (N : ℝ) ^ 2))
      (Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume) := by
    have hac_mul : Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume ≪ volume := by
      rw [Real.map_volume_mul_left hc_pos.ne']
      exact Measure.smul_absolutelyContinuous
    exact hm_div.mono_ac hac_mul
  refine le_of_eq ?_
  calc ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * ∫⁻ u, φ (u / (N : ℝ) ^ 2) ∂volume
      = ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
          ∫⁻ u, φ (u / (N : ℝ) ^ 2) ∂(ENNReal.ofReal ((N : ℝ) ^ 2) •
            Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume) := by rw [← hsmul]
    _ = ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * (ENNReal.ofReal ((N : ℝ) ^ 2) *
          ∫⁻ u, φ (u / (N : ℝ) ^ 2)
            ∂(Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume)) := by
        rw [lintegral_smul_measure]; simp only [smul_eq_mul]
    _ = (ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * ENNReal.ofReal ((N : ℝ) ^ 2)) *
          ∫⁻ s, φ (((N : ℝ) ^ 2 * s) / (N : ℝ) ^ 2) ∂volume := by
        rw [mul_assoc, lintegral_map' hmap_aem (measurable_const.mul measurable_id).aemeasurable]
    _ = ∫⁻ s, φ s ∂volume := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
          ENNReal.ofReal_one, one_mul]
        refine lintegral_congr fun s ↦ ?_
        rw [mul_div_cancel_left₀ _ hc_pos.ne']
    _ = ∫⁻ s in Ioo (0 : ℝ) r,
          ENNReal.ofReal (A_noise * (Q s * (√(r - s))⁻¹)) ∂volume :=
        lintegral_indicator measurableSet_Ioo _
    _ = ENNReal.ofReal (A_noise * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) := by
        have hA_nn : 0 ≤ A_noise := by dsimp only [A_noise]; positivity
        rw [← ofReal_integral_eq_lintegral_ofReal (hQ_int.const_mul A_noise) ?_,
          integral_const_mul]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact mul_nonneg hA_nn (mul_nonneg (hQ_ub s ⟨hs.1.le, hs.2.le.trans hr.2⟩).1
          (inv_nonneg.mpr (Real.sqrt_nonneg _)))

end NarrowWedgeTiltedNoise

/-- `microscopicDriftPairing` vanishes when the test function $\varphi = 0$. -/
@[simp] lemma microscopicDriftPairing_zero_test (N : ℕ) (d : ℤ → ℝ) :
    microscopicDriftPairing N 0 d = 0 := by
  simp [microscopicDriftPairing_def]

end ProbabilityTheory.MicroscopicLimit
