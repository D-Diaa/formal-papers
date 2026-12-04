module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.PosMartBridge

/-!
# Positive-Time Narrow-Wedge Error Vanishing Bridge

Proves `L^4` drift-error bounds and `L^2` covariance-error bounds on `[ε, T]` for upgraded
microscopic heat solutions under `HasMicroscopicNarrowWedgeMomentBounds`, together with `L^2` and
`L^1` error convergence under `HasMicroscopicErrorVanishingOn ε T`.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section PosErrorBounds

private lemma Z'_boxTrunc_pos_aemeasurable_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (L : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (x : ℤ) :
    AEMeasurable (fun om ↦
      if x ∈ DiscreteHeat.latticeBox L then Z' ((N : ℝ) ^ 2 * r) x om else 0) μ := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  by_cases hx : x ∈ DiscreteHeat.latticeBox L
  · simp only [hx, ↓reduceIte]
    have hrN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) hr.1, mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)⟩
    exact ((hU.Z'_sm _ hrN x).measurable.mono (𝒢.le _) le_rfl).aemeasurable
  · simp only [hx, ↓reduceIte]; exact aemeasurable_const

private lemma Z'_boxTrunc_pos_pow4_le_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {N : ℕ} {K₀ C_p4 : ℝ} (hCp4 : 0 ≤ C_p4)
    (Z' : ℝ → ℤ → Ω → ℝ) {r : ℝ}
    (hZ'_p4 : ∀ x : ℤ, |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ) →
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂μ ≤ C_p4)
    (x : ℤ) :
    Integrable (fun om ↦
      |if x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2)
        then Z' ((N : ℝ) ^ 2 * r) x om else 0| ^ 4) μ ∧
    ∫ om, |if x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2)
        then Z' ((N : ℝ) ^ 2 * r) x om else 0| ^ 4 ∂μ ≤ C_p4 := by
  by_cases hx : x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2)
  · simp only [hx, ↓reduceIte]
    rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx
    exact hZ'_p4 x (abs_le.mpr ⟨by omega, by omega⟩)
  · simp only [hx, ↓reduceIte, abs_zero, zero_pow (by norm_num : 4 ≠ 0)]
    exact ⟨integrable_zero _ _ μ, by simpa using hCp4⟩

private lemma abs_sum_latticeBox_L4_le_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {N : ℕ} (hN : 1 ≤ N) {K₀ C_p4 : ℝ} (hK₀ : 1 ≤ K₀)
    (hCp4 : 0 ≤ C_p4) {u : ℤ → Ω → ℝ} (hum : ∀ x : ℤ, AEMeasurable (u x) μ)
    (hu4 : ∀ x : ℤ,
      Integrable (fun om ↦ |u x om| ^ 4) μ ∧ ∫ om, |u x om| ^ 4 ∂μ ≤ C_p4) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    Integrable (fun om ↦ (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 4) μ ∧
    ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 4 ∂μ ≤
      ((2 * K₀ + 7) * (N : ℝ)) ^ 4 * C_p4 := by
  intro L
  let S := DiscreteHeat.latticeBox L
  have hsq := abs_sum_latticeBox_sq_L2_le hN hK₀ hCp4 hum hu4
  have hpt : ∀ om : Ω, (∑ x ∈ S, |u x om|) ^ 4 ≤
      (S.card : ℝ) ^ 2 * (∑ x ∈ S, u x om ^ 2) ^ 2 := fun om ↦ by
    have hcs : (∑ x ∈ S, |u x om|) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, u x om ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun x ↦ |u x om|)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using h
    calc (∑ x ∈ S, |u x om|) ^ 4 = ((∑ x ∈ S, |u x om|) ^ 2) ^ 2 := by ring
      _ ≤ ((S.card : ℝ) * ∑ x ∈ S, u x om ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
      _ = (S.card : ℝ) ^ 2 * (∑ x ∈ S, u x om ^ 2) ^ 2 := by ring
  have hm1 : AEMeasurable (fun om ↦ ∑ x ∈ S, |u x om|) μ :=
    Finset.aemeasurable_fun_sum S fun x _ ↦ continuous_abs.measurable.comp_aemeasurable (hum x)
  have hmaj : Integrable (fun om ↦ (S.card : ℝ) ^ 2 * (∑ x ∈ S, u x om ^ 2) ^ 2) μ :=
    hsq.2.1.const_mul _
  have hint4 : Integrable (fun om ↦ (∑ x ∈ S, |u x om|) ^ 4) μ :=
    hmaj.mono' (hm1.pow_const 4).aestronglyMeasurable (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) 4)]
      exact hpt om)
  have hcard : (S.card : ℝ) ≤ (2 * K₀ + 7) * (N : ℝ) := latticeBox_card_le hK₀ hN
  refine ⟨hint4, ?_⟩
  calc ∫ om, (∑ x ∈ S, |u x om|) ^ 4 ∂μ
      ≤ ∫ om, (S.card : ℝ) ^ 2 * (∑ x ∈ S, u x om ^ 2) ^ 2 ∂μ :=
        integral_mono hint4 hmaj hpt
    _ = (S.card : ℝ) ^ 2 * ∫ om, (∑ x ∈ S, u x om ^ 2) ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ ((2 * K₀ + 7) * (N : ℝ)) ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p4) := by
        refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hsq.2.2
          (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    _ = ((2 * K₀ + 7) * (N : ℝ)) ^ 4 * C_p4 := by ring

lemma driftPairing_L4_le_of_upgraded_on_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hT : 0 < T)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {φ : ℝ → ℝ} {K₀ C₀ : ℝ} (hK₀ : 1 ≤ K₀) (hC₀ : 0 ≤ C₀)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) (hφ_bd : ∀ z : ℝ, |φ z| ≤ C₀)
    {ε₀ ε C_p4 : ℝ} (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε) (hCp4 : 0 ≤ C_p4)
    (hZ'_p4 : ∀ r ∈ Icc ε₀ T, ∀ x : ℤ,
      |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ) →
        Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) μ ∧
        ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂μ ≤ C_p4)
    {t : ℝ} (ht : t ∈ Icc ε T) :
    let Y : Ω → ℝ := fun om ↦ ∫ r in ε..t,
      microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)
    AEMeasurable Y μ ∧ Integrable (fun om ↦ |Y om| ^ 4) μ ∧
      ∫ om, |Y om| ^ 4 ∂μ ≤ (C_D * C₀ * (2 * K₀ + 7) * T) ^ 4 * C_p4 := by
  intro Y
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN0 : N ≠ 0 := by omega
  let S := DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2)
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hε0 : ε ∈ Icc (0 : ℝ) T := ⟨hε₀.trans hε, ht.1.trans ht.2⟩
  have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hε₀.trans (hε.trans ht.1), ht.2⟩
  have hS_trunc : ∀ x : ℤ, x ∉ S → φ ((x : ℝ) / (N : ℝ)) = 0 :=
    fun x hx ↦ phi_eq_zero_of_notMem_box (by linarith) hsupp hN hx
  have hD_ii_on : ∀ om, IntervalIntegrable
      (fun r ↦ microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)) volume ε t :=
    fun om ↦ by
      have heq_d : (fun r ↦ microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)) =
          fun r ↦ (N : ℝ) * ∑ x ∈ S,
            φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om := by
        ext r
        rw [microscopicDriftPairing_def]; simp only [hN0, ↓reduceIte]
        rw [tsum_eq_sum (s := S) fun x hx ↦ by rw [hS_trunc x hx, zero_mul]]
      rw [heq_d]
      have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
        ⟨mul_nonneg (sq_nonneg _) ht0.1, mul_le_mul_of_nonneg_left ht0.2 (sq_nonneg _)⟩
      have hεN : (N : ℝ) ^ 2 * ε ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * t) :=
        ⟨mul_nonneg (sq_nonneg _) hε0.1, mul_le_mul_of_nonneg_left ht.1 (sq_nonneg _)⟩
      have hres_x : ∀ x : ℤ,
          IntervalIntegrable (fun u ↦ D' u x om) volume 0 ((N : ℝ) ^ 2 * t) := fun x ↦ by
        have hL_cad : IsCadlag (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦
            (α / 2) * DiscreteHeat.discreteLaplacian (Z' u.1 · om) x) := by
          simp only [DiscreteHeat.discreteLaplacian_def]
          exact isCadlag_const_mul (α / 2)
            (((hU.Z'_cad om (x + 1)).add (hU.Z'_cad om (x - 1))).sub
              (isCadlag_const_mul 2 (hU.Z'_cad om x)))
        have hiL : IntervalIntegrable
            (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x)
            volume 0 ((N : ℝ) ^ 2 * t) :=
          DiscreteHeat.intervalIntegrable_of_isCadlag
            (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl htN.2)
              (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x) hL_cad)
            ⟨le_rfl, htN.1⟩ ⟨htN.1, le_rfl⟩
        have hiSum := hU.drift_int om x ((N : ℝ) ^ 2 * t) htN
        have heq_diff : (fun u ↦ D' u x om) = fun u ↦
            ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om) -
              (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x := by ext u; ring
        rw [heq_diff]; exact hiSum.sub hiL
      have hsum_ii : IntervalIntegrable (∑ x ∈ S, fun r ↦
          φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om) volume ε t :=
        IntervalIntegrable.sum _ fun x _ ↦ by
          have hcomp0 := (hres_x x).comp_mul_left (c := (N : ℝ) ^ 2)
          rw [zero_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_pos.ne')] at hcomp0
          exact (hcomp0.mono_set (by
            rw [Set.uIcc_of_le ht0.1, Set.uIcc_of_le ht.1]
            exact Icc_subset_Icc hε0.1 le_rfl)).const_mul _
      have hsum_ii' : IntervalIntegrable (fun r ↦
          ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om) volume ε t := by
        convert hsum_ii using 1; ext r; simp only [Finset.sum_apply]
      exact hsum_ii'.const_mul _
  have hY_eq : Y = fun om ↦
      ((N : ℝ)⁻¹ * ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * t) x om -
        (N : ℝ)⁻¹ * ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * ε) x om -
        (α / 2) * ∫ r in ε..t, (N : ℝ)⁻¹ * ∑ x ∈ S,
          ((N : ℝ) ^ 2 *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' ((N : ℝ) ^ 2 * r) x om) -
      (rescaledHeatMartBox α N φ K₀ Z' D' t om -
        rescaledHeatMartBox α N φ K₀ Z' D' ε om) := by
    ext om
    have hdec_t := rescaledHeatMartBox_eq_discrete_decomp hN hU hK₀ hsupp ht0 om
    have hdec_ε := rescaledHeatMartBox_eq_discrete_decomp hN hU hK₀ hsupp hε0 om
    have hi_lap : IntervalIntegrable (fun r ↦ (N : ℝ)⁻¹ * ∑ x ∈ S,
        ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
          Z' ((N : ℝ) ^ 2 * r) x om) volume 0 T := by
      have hsum : IntervalIntegrable (∑ x ∈ S, fun r ↦
          ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' ((N : ℝ) ^ 2 * r) x om) volume 0 T :=
        IntervalIntegrable.sum _ fun x _ ↦ IntervalIntegrable.const_mul (by
          have hcad : IsCadlag (fun r : Icc (0 : ℝ) T ↦ Z' ((N : ℝ) ^ 2 * r.1) x om) :=
            isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl (Z' · x om) (hU.Z'_cad om x)
          exact DiscreteHeat.intervalIntegrable_of_isCadlag hcad ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩) _
      have hsum' : IntervalIntegrable (fun r ↦ ∑ x ∈ S,
          ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' ((N : ℝ) ^ 2 * r) x om) volume 0 T := by
        convert hsum using 1; ext r; simp only [Finset.sum_apply]
      exact hsum'.const_mul _
    have hi_dr : IntervalIntegrable (fun r ↦
        microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)) volume 0 t := by
      have heq_d : (fun r ↦ microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)) =
          fun r ↦ (N : ℝ) * ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om := by
        ext r; rw [microscopicDriftPairing_def]; simp only [hN0, ↓reduceIte]
        rw [tsum_eq_sum (s := S) fun x hx ↦ by rw [hS_trunc x hx, zero_mul]]
      rw [heq_d]
      have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
        ⟨mul_nonneg (sq_nonneg _) ht0.1, mul_le_mul_of_nonneg_left ht0.2 (sq_nonneg _)⟩
      have hres_x : ∀ x : ℤ,
          IntervalIntegrable (fun u ↦ D' u x om) volume 0 ((N : ℝ) ^ 2 * t) := fun x ↦ by
        have hL_cad : IsCadlag (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦
            (α / 2) * DiscreteHeat.discreteLaplacian (Z' u.1 · om) x) := by
          simp only [DiscreteHeat.discreteLaplacian_def]
          exact isCadlag_const_mul (α / 2)
            (((hU.Z'_cad om (x + 1)).add (hU.Z'_cad om (x - 1))).sub
              (isCadlag_const_mul 2 (hU.Z'_cad om x)))
        have hiL : IntervalIntegrable
            (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x)
            volume 0 ((N : ℝ) ^ 2 * t) :=
          DiscreteHeat.intervalIntegrable_of_isCadlag
            (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl htN.2)
              (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x) hL_cad)
            ⟨le_rfl, htN.1⟩ ⟨htN.1, le_rfl⟩
        have hiSum := hU.drift_int om x ((N : ℝ) ^ 2 * t) htN
        have heq_diff : (fun u ↦ D' u x om) = fun u ↦
            ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om) -
              (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x := by ext u; ring
        rw [heq_diff]; exact hiSum.sub hiL
      have hsum_ii : IntervalIntegrable (∑ x ∈ S, fun r ↦
          φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om) volume 0 t :=
        IntervalIntegrable.sum _ fun x _ ↦ by
          have hcomp := (hres_x x).comp_mul_left (c := (N : ℝ) ^ 2)
          rw [zero_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_pos.ne')] at hcomp
          exact hcomp.const_mul _
      have hsum_ii' : IntervalIntegrable (fun r ↦
          ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om) volume 0 t := by
        convert hsum_ii using 1; ext r; simp only [Finset.sum_apply]
      exact hsum_ii'.const_mul _
    have hsplit_d : ∫ r in ε..t, microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om) =
        (∫ r in (0 : ℝ)..t, microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)) -
        (∫ r in (0 : ℝ)..ε, microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)) := by
      have hi_ε : IntervalIntegrable (fun r ↦
          microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)) volume 0 ε :=
        hi_dr.mono_set (by
          rw [Set.uIcc_of_le ht0.1, Set.uIcc_of_le hε0.1]; exact Icc_subset_Icc_right ht.1)
      have hi_εt := hD_ii_on om
      exact (intervalIntegral.integral_add_adjacent_intervals hi_ε hi_εt).symm ▸ by ring
    have hsplit_l : ∫ r in ε..t, (N : ℝ)⁻¹ * ∑ x ∈ S,
          ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' ((N : ℝ) ^ 2 * r) x om =
        (∫ r in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ x ∈ S,
          ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' ((N : ℝ) ^ 2 * r) x om) -
        (∫ r in (0 : ℝ)..ε, (N : ℝ)⁻¹ * ∑ x ∈ S,
          ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' ((N : ℝ) ^ 2 * r) x om) := by
      have hi_0ε : IntervalIntegrable (fun r ↦ (N : ℝ)⁻¹ * ∑ x ∈ S,
          ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' ((N : ℝ) ^ 2 * r) x om) volume 0 ε := hi_lap.mono_set (by
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le hε0.1]; exact Icc_subset_Icc le_rfl hε0.2)
      have hi_εt : IntervalIntegrable (fun r ↦ (N : ℝ)⁻¹ * ∑ x ∈ S,
          ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' ((N : ℝ) ^ 2 * r) x om) volume ε t := hi_lap.mono_set (by
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le ht.1]; exact Icc_subset_Icc hε0.1 ht0.2)
      exact (intervalIntegral.integral_add_adjacent_intervals hi_0ε hi_εt).symm ▸ by ring
    dsimp only [Y]; rw [hsplit_d, hsplit_l]; linarith [hdec_t, hdec_ε]
  have hYm : Measurable Y := by
    rw [hY_eq]
    have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) ht0.1, mul_le_mul_of_nonneg_left ht0.2 (sq_nonneg _)⟩
    have hεN : (N : ℝ) ^ 2 * ε ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) hε0.1, mul_le_mul_of_nonneg_left hε0.2 (sq_nonneg _)⟩
    have hm1 : Measurable (fun om ↦ (N : ℝ)⁻¹ * ∑ x ∈ S,
        φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * t) x om) :=
      measurable_const.mul (Finset.measurable_sum _ fun x _ ↦
        measurable_const.mul ((hU.Z'_sm _ htN x).measurable.mono (𝒢.le _) le_rfl))
    have hm2 : Measurable (fun om ↦ (N : ℝ)⁻¹ * ∑ x ∈ S,
        φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * ε) x om) :=
      measurable_const.mul (Finset.measurable_sum _ fun x _ ↦
        measurable_const.mul ((hU.Z'_sm _ hεN x).measurable.mono (𝒢.le _) le_rfl))
    have hincl : Continuous (fun r : Icc ε T ↦
        (⟨r.1, hε0.1.trans r.2.1, r.2.2⟩ : Icc (0 : ℝ) T)) :=
      continuous_subtype_val.subtype_mk _
    have hm3 : Measurable (fun om ↦ ∫ r in ε..t, (N : ℝ)⁻¹ * ∑ x ∈ S,
        ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
          Z' ((N : ℝ) ^ 2 * r) x om) :=
      measurable_intervalIntegral_of_joint (ht.1.trans ht.2)
        ((measurable_const.mul (Finset.measurable_sum _ fun x _ ↦ measurable_const.mul
          (measurable_rescaled_Z'_joint hT.le hU x))).comp
            ((hincl.measurable.comp measurable_fst).prodMk measurable_snd))
        ⟨ht.1, ht.2⟩
    exact ((hm1.sub hm2).sub (measurable_const.mul hm3)).sub
      ((rescaledHeatMartBox_measurable hU φ K₀ ht0).sub
        (rescaledHeatMartBox_measurable hU φ K₀ hε0))
  let F : ℝ → Ω → ℝ := fun r om ↦ ∑ x ∈ S, |Z' ((N : ℝ) ^ 2 * r) x om|
  have hF_m : Measurable (fun p : Icc (0 : ℝ) T × Ω ↦ F p.1.1 p.2) :=
    Finset.measurable_sum _ fun x _ ↦
      continuous_abs.measurable.comp (measurable_rescaled_Z'_joint hT.le hU x)
  have hF_cad : ∀ om, IsCadlag (fun r : Icc (0 : ℝ) T ↦ F r.1 om) := fun om ↦
    isCadlag_finset_sum S fun x _ ↦
      (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl (Z' · x om)
        (hU.Z'_cad om x)).continuous_comp continuous_abs
  let Z0 : ℝ → ℤ → Ω → ℝ := fun r x om ↦
    if x ∈ S then Z' ((N : ℝ) ^ 2 * r) x om else 0
  have hF4 : ∀ r ∈ Icc ε t,
      Integrable (fun om ↦ |F r om| ^ 4) μ ∧
      ∫ om, |F r om| ^ 4 ∂μ ≤ ((2 * K₀ + 7) * (N : ℝ)) ^ 4 * C_p4 := fun r hr ↦ by
    have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hε0.1.trans hr.1, hr.2.trans ht.2⟩
    have hr_ε0 : r ∈ Icc ε₀ T := ⟨hε.trans hr.1, hr.2.trans ht.2⟩
    have hsum := abs_sum_latticeBox_L4_le_pos hN hK₀ hCp4
      (Z'_boxTrunc_pos_aemeasurable_aux hU (Nat.ceil (K₀ * (N : ℝ)) + 2) hr0)
      (Z'_boxTrunc_pos_pow4_le_aux hCp4 Z' (hZ'_p4 r hr_ε0))
    have hFeq : ∀ om, |F r om| ^ 4 = (∑ x ∈ S, |Z0 r x om|) ^ 4 := fun om ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      congr 1; exact Finset.sum_congr rfl fun x hx ↦ by simp [Z0, hx]
    have hsum1 := hsum.1
    rw [show DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2) = S from rfl] at hsum1
    have hsum2 := hsum.2
    rw [show DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2) = S from rfl] at hsum2
    refine ⟨?_, ?_⟩
    · simpa only [Z0, ← hFeq] using hsum1
    · simpa only [Z0, ← hFeq] using hsum2
  have hincl_t : Continuous (fun u : Icc ε t ↦
      (⟨u.1, hε0.1.trans u.2.1, u.2.2.trans ht.2⟩ : Icc (0 : ℝ) T)) :=
    continuous_subtype_val.subtype_mk _
  have hF_t4 := measurable_and_integral_intervalIntegral_abs_pow_le ht.1 (q := 4) (by omega)
    (hF_m.comp ((hincl_t.measurable.comp measurable_fst).prodMk measurable_snd))
    (fun om ↦ isCadlag_restrict_Icc (Icc_subset_Icc hε0.1 ht.2) (F · om) (hF_cad om))
    (fun r hr ↦ (hF4 r hr).1) (by positivity) (fun r hr ↦ (hF4 r hr).2)
  let M_D : ℝ := C_D * C₀ * (N : ℝ)⁻¹
  have hMD_nn : 0 ≤ M_D := by dsimp only [M_D]; positivity
  have hY_pt : ∀ om, |Y om| ≤ M_D * ∫ r in ε..t, |F r om| := fun om ↦ by
    have hD_pt : ∀ r ∈ Icc ε t,
        |microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)| ≤ M_D * |F r om| :=
      fun r hr ↦ by
        have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hε0.1.trans hr.1, hr.2.trans ht.2⟩
        have hrN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
          ⟨mul_nonneg (sq_nonneg _) hr0.1, mul_le_mul_of_nonneg_left hr0.2 (sq_nonneg _)⟩
        rw [microscopicDriftPairing_def]; simp only [hN0, ↓reduceIte]
        rw [tsum_eq_sum (s := S) (fun x hx ↦ by rw [hS_trunc x hx, zero_mul])]
        rw [abs_mul, abs_of_pos hN_pos]
        calc (N : ℝ) * |∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om|
            ≤ (N : ℝ) * ∑ x ∈ S, |φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hN_pos.le
          _ ≤ (N : ℝ) * ∑ x ∈ S,
                (C₀ * C_D * ((N : ℝ) ^ 2)⁻¹) * |Z' ((N : ℝ) ^ 2 * r) x om| := by
              gcongr with x
              rw [abs_mul, mul_assoc, mul_assoc]
              exact mul_le_mul (hφ_bd _)
                (by simpa [mul_assoc] using hU.D'_bd om x _ hrN) (abs_nonneg _) hC₀
          _ = M_D * F r om := by
              rw [← Finset.mul_sum]; dsimp only [M_D, F]; field_simp [hN_pos.ne']
          _ = M_D * |F r om| := by
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    have hiF : IntervalIntegrable (fun r ↦ M_D * |F r om|) volume ε t :=
      ((DiscreteHeat.intervalIntegrable_of_isCadlag (isCadlag_restrict_Icc
        (Icc_subset_Icc hε0.1 ht.2) (F · om) (hF_cad om))
        ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩).abs).const_mul M_D
    calc |Y om|
        ≤ ∫ r in ε..t, |microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)| :=
          intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht.1
      _ ≤ ∫ r in ε..t, M_D * |F r om| :=
          intervalIntegral.integral_mono_on ht.1 (hD_ii_on om).abs hiF fun r hr ↦ hD_pt r hr
      _ = M_D * ∫ r in ε..t, |F r om| := intervalIntegral.integral_const_mul _ _
  have hY4_pt : ∀ om, |Y om| ^ 4 ≤ M_D ^ 4 * (∫ r in ε..t, |F r om|) ^ 4 := fun om ↦ by
    calc |Y om| ^ 4 ≤ (M_D * ∫ r in ε..t, |F r om|) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (hY_pt om) 4
      _ = M_D ^ 4 * (∫ r in ε..t, |F r om|) ^ 4 := by ring
  have hint4 : Integrable (fun om ↦ |Y om| ^ 4) μ :=
    (hF_t4.2.1.const_mul _).mono'
      (((continuous_abs.measurable.comp hYm).pow_const 4).aestronglyMeasurable)
      (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hY4_pt om)
  refine ⟨hYm.aemeasurable, hint4, ?_⟩
  have hbd_int : (t - ε) ^ 4 ≤ T ^ 4 :=
    pow_le_pow_left₀ (sub_nonneg.mpr ht.1) (by linarith [hε0.1, ht.2]) 4
  calc ∫ om, |Y om| ^ 4 ∂μ
      ≤ ∫ om, M_D ^ 4 * (∫ r in ε..t, |F r om|) ^ 4 ∂μ :=
        integral_mono hint4 (hF_t4.2.1.const_mul _) hY4_pt
    _ = M_D ^ 4 * ∫ om, (∫ r in ε..t, |F r om|) ^ 4 ∂μ := integral_const_mul _ _
    _ ≤ M_D ^ 4 * ((t - ε) ^ (4 - 1) * (t - ε) * (((2 * K₀ + 7) * (N : ℝ)) ^ 4 * C_p4)) :=
        mul_le_mul_of_nonneg_left hF_t4.2.2 (by positivity)
    _ = M_D ^ 4 * ((t - ε) ^ 4 * ((2 * K₀ + 7) * (N : ℝ)) ^ 4 * C_p4) := by
        congr 1; rw [show 4 - 1 = 3 by rfl]; ring
    _ ≤ M_D ^ 4 * (T ^ 4 * ((2 * K₀ + 7) * (N : ℝ)) ^ 4 * C_p4) := by gcongr
    _ = (C_D * C₀ * (2 * K₀ + 7) * T) ^ 4 * C_p4 := by
        dsimp only [M_D]; field_simp [hN_pos.ne']

lemma covErrorPairing_L2_le_of_upgraded_on_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCE : 0 ≤ C_E) (hT : 0 < T)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {φ : ℝ → ℝ} {K₀ C₀ : ℝ} (hK₀ : 1 ≤ K₀) (hC₀ : 0 ≤ C₀)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) (hφ_bd : ∀ z : ℝ, |φ z| ≤ C₀)
    {ε₀ ε C_p4 : ℝ} (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε) (hCp4 : 0 ≤ C_p4)
    (hZ'_p4 : ∀ r ∈ Icc ε₀ T, ∀ x : ℤ,
      |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ) →
        Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) μ ∧
        ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂μ ≤ C_p4)
    {t : ℝ} (ht : t ∈ Icc ε T) :
    let Y : Ω → ℝ := fun om ↦ ∫ r in ε..t,
      microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)
    AEMeasurable Y μ ∧ Integrable (fun om ↦ |Y om| ^ 2) μ ∧
      ∫ om, |Y om| ^ 2 ∂μ ≤
        (C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (2 * K₀ + 7) * T) ^ 2 * C_p4 := by
  intro Y
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN0 : N ≠ 0 := by omega
  let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  let S := DiscreteHeat.latticeBox L
  have hε0 : ε ∈ Icc (0 : ℝ) T := ⟨hε₀.trans hε, ht.1.trans ht.2⟩
  have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hε₀.trans (hε.trans ht.1), ht.2⟩
  have hY_eq : Y = fun om ↦
      ((rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2 -
        rescaledCovIntegralBox lam N φ K₀ Z' E' t om) -
        (rescaledHeatMartBox α N φ K₀ Z' D' ε om ^ 2 -
        rescaledCovIntegralBox lam N φ K₀ Z' E' ε om) -
        (rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2 -
        rescaledHeatMartBox α N φ K₀ Z' D' ε om ^ 2)) * (-1 : ℝ) -
      lam ^ 2 * ∫ r in ε..t, (N : ℝ)⁻¹ * ∑ x ∈ S,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2 := by
    ext om
    have hcov := rescaledCovIntegralBox_sub_eq hN hU hK₀ hsupp hε0 ht0 om
    linarith
  have hYm : Measurable Y := by
    rw [hY_eq]
    have hincl : Continuous (fun r : Icc ε T ↦
        (⟨r.1, hε0.1.trans r.2.1, r.2.2⟩ : Icc (0 : ℝ) T)) :=
      continuous_subtype_val.subtype_mk _
    have hm_diag : Measurable (fun om ↦ ∫ r in ε..t, (N : ℝ)⁻¹ * ∑ x ∈ S,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2) :=
      measurable_intervalIntegral_of_joint (ht.1.trans ht.2)
        ((measurable_const.mul (Finset.measurable_sum _ fun x _ ↦ measurable_const.mul
          ((measurable_rescaled_Z'_joint hT.le hU x).pow_const 2))).comp
            ((hincl.measurable.comp measurable_fst).prodMk measurable_snd))
        ⟨ht.1, ht.2⟩
    have hm_b : Measurable (fun om ↦
        (rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2 -
          rescaledCovIntegralBox lam N φ K₀ Z' E' t om) -
        (rescaledHeatMartBox α N φ K₀ Z' D' ε om ^ 2 -
          rescaledCovIntegralBox lam N φ K₀ Z' E' ε om) -
        (rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2 -
          rescaledHeatMartBox α N φ K₀ Z' D' ε om ^ 2)) :=
      ((rescaledQuadBox_measurable hU φ K₀ ht0).sub
        (rescaledQuadBox_measurable hU φ K₀ hε0)).sub
          (((rescaledHeatMartBox_measurable hU φ K₀ ht0).pow_const 2).sub
            ((rescaledHeatMartBox_measurable hU φ K₀ hε0).pow_const 2))
    exact (hm_b.mul measurable_const).sub (measurable_const.mul hm_diag)
  let F : ℝ → Ω → ℝ := fun r om ↦ ∑ x ∈ S, Z' ((N : ℝ) ^ 2 * r) x om ^ 2
  have hF_m : Measurable (fun p : Icc ε T × Ω ↦ F p.1.1 p.2) := by
    have hincl : Continuous (fun r : Icc ε T ↦
        (⟨r.1, hε0.1.trans r.2.1, r.2.2⟩ : Icc (0 : ℝ) T)) :=
      continuous_subtype_val.subtype_mk _
    exact (Finset.measurable_sum _ fun x _ ↦
      (measurable_rescaled_Z'_joint hT.le hU x).pow_const 2).comp
        ((hincl.measurable.comp measurable_fst).prodMk measurable_snd)
  have hF_cad : ∀ om, IsCadlag (fun r : Icc ε T ↦ F r.1 om) := fun om ↦
    isCadlag_restrict_Icc (Icc_subset_Icc hε0.1 le_rfl) (F · om)
      (isCadlag_finset_sum S fun x _ ↦
        (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl (Z' · x om)
          (hU.Z'_cad om x)).continuous_comp (continuous_pow 2))
  have hS_trunc : ∀ x : ℤ, x ∉ S → φ ((x : ℝ) / (N : ℝ)) = 0 :=
    fun x hx ↦ phi_eq_zero_of_notMem_box (by linarith) hsupp hN hx
  let Z0 : ℝ → ℤ → Ω → ℝ := fun r x om ↦
    if x ∈ S then Z' ((N : ℝ) ^ 2 * r) x om else 0
  have hF2 : ∀ r ∈ Icc ε T,
      Integrable (fun om ↦ |F r om| ^ 2) μ ∧
      ∫ om, |F r om| ^ 2 ∂μ ≤ ((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p4 := fun r hr ↦ by
    have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hε0.1.trans hr.1, hr.2⟩
    have hr_ε0 : r ∈ Icc ε₀ T := ⟨hε.trans hr.1, hr.2⟩
    have hsum := abs_sum_latticeBox_sq_L2_le hN hK₀ hCp4
      (Z'_boxTrunc_pos_aemeasurable_aux hU L hr0)
      (Z'_boxTrunc_pos_pow4_le_aux hCp4 Z' (hZ'_p4 r hr_ε0))
    have hFeq : ∀ om, |F r om| ^ 2 = (∑ x ∈ S, Z0 r x om ^ 2) ^ 2 := fun om ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      congr 1; exact Finset.sum_congr rfl fun x hx ↦ by simp [Z0, hx]
    have hsum2 := hsum.2
    rw [show DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2) = S from rfl] at hsum2
    simpa only [Z0, ← hFeq] using hsum2
  have hF_sq := measurable_and_integral_intervalIntegral_sq_le (ht.1.trans ht.2) hF_m hF_cad
    (by positivity) hF2 ⟨ht.1, ht.2⟩
  let M_E : ℝ := C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (N : ℝ)⁻¹
  have hME_nn : 0 ≤ M_E := by dsimp only [M_E]; positivity
  have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) ht0.1, mul_le_mul_of_nonneg_left ht0.2 (sq_nonneg _)⟩
  have hεN : (N : ℝ) ^ 2 * ε ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * t) :=
    ⟨mul_nonneg (sq_nonneg _) hε0.1, mul_le_mul_of_nonneg_left ht.1 (sq_nonneg _)⟩
  have hY_pt : ∀ om, |Y om| ≤ M_E * ∫ r in ε..t, F r om := fun om ↦ by
    have hE_ii : IntervalIntegrable
        (fun r ↦ microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)) volume ε t := by
      have heq_e : (fun r ↦ microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)) =
          fun r ↦ ∑ x ∈ S, ∑ y ∈ S,
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
              E' ((N : ℝ) ^ 2 * r) x y om := by
        ext r
        rw [microscopicCovErrorPairing_def]; simp only [hN0, ↓reduceIte]
        rw [tsum_eq_sum (s := S ×ˢ S) fun p hp ↦ by
          rw [Finset.mem_product, not_and_or] at hp
          rcases hp with hx | hy
          · rw [hS_trunc p.1 hx, zero_mul, zero_mul]
          · rw [hS_trunc p.2 hy, mul_zero, zero_mul]]
        exact Finset.sum_product' (s := S) (t := S) (f := fun x y ↦
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om)
      have hi_E : ∀ x y : ℤ,
          IntervalIntegrable (fun u ↦ E' u x y om) volume 0 ((N : ℝ) ^ 2 * t) := fun x y ↦ by
        by_cases hxy : x = y
        · subst hxy
          have hcad_Z2 : IsCadlag (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z' u.1 x om ^ 2) :=
            (hU.Z'_cad om x).continuous_comp (continuous_pow 2)
          have hi_diag0 : IntervalIntegrable (fun u ↦ Z' u x om ^ 2) volume
              0 ((N : ℝ) ^ 2 * t) :=
            DiscreteHeat.intervalIntegrable_of_isCadlag
              (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl htN.2)
                (fun u ↦ Z' u x om ^ 2) hcad_Z2)
              ⟨le_rfl, htN.1⟩ ⟨htN.1, le_rfl⟩
          have hi_diag := hi_diag0.const_mul (lam ^ 2 * (N : ℝ)⁻¹)
          have heq : (fun u ↦ E' u x x om) = fun u ↦
              microscopicCovDensity lam N Z' E' u x x om -
                lam ^ 2 * (N : ℝ)⁻¹ * Z' u x om ^ 2 := by
            ext u; simp [microscopicCovDensity_def]
          rw [heq]; exact (hU.cov_int om x x _ htN).sub hi_diag
        · have heq : (fun u ↦ E' u x y om) =
              fun u ↦ microscopicCovDensity lam N Z' E' u x y om := by
            ext u; simp [microscopicCovDensity_def, hxy]
          rw [heq]; exact hU.cov_int om x y _ htN
      rw [heq_e]
      have hsum_ii : IntervalIntegrable (∑ x ∈ S, ∑ y ∈ S, fun r ↦
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
            E' ((N : ℝ) ^ 2 * r) x y om) volume ε t :=
        IntervalIntegrable.sum _ fun x _ ↦ IntervalIntegrable.sum _ fun y _ ↦ by
          have hi_E_sub : IntervalIntegrable (fun u ↦ E' u x y om) volume
              ((N : ℝ) ^ 2 * ε) ((N : ℝ) ^ 2 * t) :=
            (hi_E x y).mono_set (by
              rw [Set.uIcc_of_le htN.1,
                Set.uIcc_of_le (mul_le_mul_of_nonneg_left ht.1 (sq_nonneg _))]
              exact Icc_subset_Icc hεN.1 le_rfl)
          have hcomp := hi_E_sub.comp_mul_left (c := (N : ℝ) ^ 2)
          rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_pos.ne'),
            mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_pos.ne')] at hcomp
          exact hcomp.const_mul _
      have heq2 : (fun r ↦ ∑ x ∈ S, ∑ y ∈ S,
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
            E' ((N : ℝ) ^ 2 * r) x y om) =
          ∑ x ∈ S, ∑ y ∈ S, fun r ↦
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
              E' ((N : ℝ) ^ 2 * r) x y om := by ext r; simp only [Finset.sum_apply]
      rw [heq2]; exact hsum_ii
    have hE_pt : ∀ r ∈ Icc ε t,
        |microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)| ≤ M_E * F r om :=
      fun r hr ↦ by
        have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hε0.1.trans hr.1, hr.2.trans ht.2⟩
        have hrN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
          ⟨mul_nonneg (sq_nonneg _) hr0.1, mul_le_mul_of_nonneg_left hr0.2 (sq_nonneg _)⟩
        rw [microscopicCovErrorPairing_def]; simp only [hN0, ↓reduceIte]
        rw [tsum_eq_sum (s := S ×ˢ S) fun p hp ↦ by
          rw [Finset.mem_product, not_and_or] at hp
          rcases hp with hx | hy
          · rw [hS_trunc p.1 hx, zero_mul, zero_mul]
          · rw [hS_trunc p.2 hy, mul_zero, zero_mul]]
        rw [Finset.sum_product' (s := S) (t := S) (f := fun x y ↦
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om)]
        have hsum_abs : |∑ x ∈ S, ∑ y ∈ S,
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om| ≤
            C₀ ^ 2 * ∑ x ∈ S, ∑ y ∈ S, |E' ((N : ℝ) ^ 2 * r) x y om| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [abs_mul, abs_mul]
          refine mul_le_mul ?_ le_rfl (abs_nonneg _) (sq_nonneg C₀)
          rw [sq]; exact mul_le_mul (hφ_bd _) (hφ_bd _) (abs_nonneg _) hC₀
        have hE_tight : ∑ x ∈ S, ∑ y ∈ S, |E' ((N : ℝ) ^ 2 * r) x y om| ≤
            C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * F r om := by
          have h1 : ∀ x ∈ S, ∀ y ∈ S, |E' ((N : ℝ) ^ 2 * r) x y om| ≤
              if |x - y| ≤ (R : ℤ) then
                C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
                  (Z' ((N : ℝ) ^ 2 * r) x om ^ 2 + Z' ((N : ℝ) ^ 2 * r) y om ^ 2) else 0 :=
            fun x _ y _ ↦ by
              by_cases hR : |x - y| ≤ (R : ℤ)
              · simp only [hR, ↓reduceIte]
                calc |E' ((N : ℝ) ^ 2 * r) x y om|
                    ≤ C_E * (N : ℝ)⁻¹ * |Z' ((N : ℝ) ^ 2 * r) x om| *
                        |Z' ((N : ℝ) ^ 2 * r) y om| := hU.E'_bd om x y _ hrN
                  _ ≤ C_E * (N : ℝ)⁻¹ * ((1 / 2 : ℝ) *
                        (Z' ((N : ℝ) ^ 2 * r) x om ^ 2 + Z' ((N : ℝ) ^ 2 * r) y om ^ 2)) := by
                      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                      nlinarith [sq_nonneg (|Z' ((N : ℝ) ^ 2 * r) x om| -
                        |Z' ((N : ℝ) ^ 2 * r) y om|),
                        sq_abs (Z' ((N : ℝ) ^ 2 * r) x om),
                        sq_abs (Z' ((N : ℝ) ^ 2 * r) y om)]
                  _ = _ := by ring
              · simp only [hR, ↓reduceIte, hU.E'_range om x y (lt_of_not_ge hR) _ hrN,
                  abs_zero, le_rfl]
          refine (Finset.sum_le_sum fun x hx ↦
            Finset.sum_le_sum fun y hy ↦ h1 x hx y hy).trans ?_
          have hterm : ∀ x y : ℤ, (if |x - y| ≤ (R : ℤ) then
                C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
                  (Z' ((N : ℝ) ^ 2 * r) x om ^ 2 + Z' ((N : ℝ) ^ 2 * r) y om ^ 2) else 0) =
              C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
                ((if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) x om ^ 2 else 0) +
                 (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0)) :=
            fun x y ↦ by split_ifs <;> ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
          have hcard : ∀ z : ℤ,
              ((S.filter (fun w ↦ |z - w| ≤ (R : ℤ))).card : ℝ) ≤ 2 * (R : ℝ) + 1 :=
            fun z ↦ by
              have hsub : S.filter (fun w ↦ |z - w| ≤ (R : ℤ)) ⊆
                  Finset.Icc (z - (R : ℤ)) (z + (R : ℤ)) := by
                intro w hw; rw [Finset.mem_filter] at hw; rw [Finset.mem_Icc]
                have h := abs_le.mp hw.2; omega
              have hle : (S.filter (fun w ↦ |z - w| ≤ (R : ℤ))).card ≤ 2 * R + 1 :=
                (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
              exact_mod_cast hle
          have hsum1 : ∑ x ∈ S, ∑ y ∈ S,
                (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) x om ^ 2 else 0) ≤
              (2 * (R : ℝ) + 1) * F r om := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard x) (sq_nonneg _)
          have hsum2 : ∑ x ∈ S, ∑ y ∈ S,
                (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0) ≤
              (2 * (R : ℝ) + 1) * F r om := by
            rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
            have heq_f : ∑ x ∈ S,
                  (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0) =
                ∑ x ∈ S.filter (fun x ↦ |y - x| ≤ (R : ℤ)),
                  Z' ((N : ℝ) ^ 2 * r) y om ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [abs_sub_comm]
            rw [heq_f, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard y) (sq_nonneg _)
          calc C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
                ((∑ x ∈ S, ∑ y ∈ S,
                    if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) x om ^ 2 else 0) +
                 ∑ x ∈ S, ∑ y ∈ S,
                    if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0)
              ≤ C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
                  ((2 * (R : ℝ) + 1) * F r om + (2 * (R : ℝ) + 1) * F r om) := by gcongr
            _ = C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * F r om := by ring
        calc |∑ x ∈ S, ∑ y ∈ S,
              φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om|
            ≤ C₀ ^ 2 * (C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * F r om) :=
              hsum_abs.trans (mul_le_mul_of_nonneg_left hE_tight (sq_nonneg C₀))
          _ = M_E * F r om := by dsimp only [M_E]; ring
    have hiF : IntervalIntegrable (fun r ↦ M_E * F r om) volume ε t :=
      (DiscreteHeat.intervalIntegrable_of_isCadlag (isCadlag_restrict_Icc
        (Icc_subset_Icc le_rfl ht.2) (F · om) (hF_cad om))
        ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩).const_mul M_E
    calc |Y om|
        ≤ ∫ r in ε..t, |microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)| :=
          intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht.1
      _ ≤ ∫ r in ε..t, M_E * F r om :=
          intervalIntegral.integral_mono_on ht.1 hE_ii.abs hiF fun r hr ↦ hE_pt r hr
      _ = M_E * ∫ r in ε..t, F r om := intervalIntegral.integral_const_mul _ _
  have hY2_pt : ∀ om, |Y om| ^ 2 ≤ M_E ^ 2 * (∫ r in ε..t, F r om) ^ 2 := fun om ↦ by
    calc |Y om| ^ 2 ≤ (M_E * ∫ r in ε..t, F r om) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hY_pt om) 2
      _ = M_E ^ 2 * (∫ r in ε..t, F r om) ^ 2 := by ring
  have hint2 : Integrable (fun om ↦ |Y om| ^ 2) μ :=
    (hF_sq.2.1.const_mul _).mono'
      (((continuous_abs.measurable.comp hYm).pow_const 2).aestronglyMeasurable)
      (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hY2_pt om)
  refine ⟨hYm.aemeasurable, hint2, ?_⟩
  have hT_bd : (T - ε) ^ 2 ≤ T ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (ht.1.trans ht.2)) (by linarith [hε0.1]) 2
  calc ∫ om, |Y om| ^ 2 ∂μ
      ≤ ∫ om, M_E ^ 2 * (∫ r in ε..t, F r om) ^ 2 ∂μ :=
        integral_mono hint2 (hF_sq.2.1.const_mul _) hY2_pt
    _ = M_E ^ 2 * ∫ om, (∫ r in ε..t, F r om) ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ M_E ^ 2 * ((T - ε) ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p4)) :=
        mul_le_mul_of_nonneg_left hF_sq.2.2 (by positivity)
    _ ≤ M_E ^ 2 * (T ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p4)) := by gcongr
    _ = (C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (2 * K₀ + 7) * T) ^ 2 * C_p4 := by
        dsimp only [M_E]; field_simp [hN_pos.ne']

private lemma measureReal_mono_ae_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t := by
  simp only [measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

lemma pos_z_rpow4_bd_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ}
    {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {ε₀ K₀ κ₂ C₂ : ℝ} (hε₀ : 0 < ε₀) (hK₀ : 1 ≤ K₀) (hκ₂ : 0 ≤ κ₂) (hC₂ : 0 ≤ C₂)
    (hM4 : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z ((N : ℝ) ^ 2 * r) x om| ^ (2 * 2)) μ ∧
      ∫ om, |Z ((N : ℝ) ^ 2 * r) x om| ^ (2 * 2) ∂μ ≤
        C₂ * ((r + ((N : ℝ) ^ 2)⁻¹) ^ 2)⁻¹ *
          Real.exp (2 * ((2 : ℕ) : ℝ) * κ₂ * |(x : ℝ)| / (N : ℝ)))
    {r : ℝ} (hr : r ∈ Icc ε₀ T) {x : ℤ}
    (hx : |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ)) :
    Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) μ ∧
    ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂μ ≤
      C₂ * (ε₀ ^ 2)⁻¹ * Real.exp (4 * κ₂ * (K₀ + 3)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgood : ∀ᵐ om ∂μ, om ∈ Good := mem_ae_iff.mpr hU.good_null
  have hae : (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) =ᵐ[μ]
      fun om ↦ |Z ((N : ℝ) ^ 2 * r) x om| ^ 4 :=
    hgood.mono fun om hom ↦ by dsimp only; rw [hU.Z'_eq _ _ om hom]
  have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hε₀.le.trans hr.1, hr.2⟩
  have hm := hM4 r hr0 x
  have hi : Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) μ := hm.1.congr hae.symm
  have hceil : (Nat.ceil (K₀ * (N : ℝ)) : ℝ) < K₀ * (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hxR : |(x : ℝ)| ≤ K₀ * (N : ℝ) + 3 := by
    rw [← Int.cast_abs]
    have hx' : ((|x| : ℤ) : ℝ) ≤ (Nat.ceil (K₀ * (N : ℝ)) : ℝ) + 2 := by exact_mod_cast hx
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hxN : |(x : ℝ)| / (N : ℝ) ≤ K₀ + 3 := (div_le_iff₀ hN_pos).mpr (by nlinarith)
  have hexp : 2 * ((2 : ℕ) : ℝ) * κ₂ * |(x : ℝ)| / (N : ℝ) ≤ 4 * κ₂ * (K₀ + 3) := by
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num]
    calc 4 * κ₂ * |(x : ℝ)| / (N : ℝ) = 4 * κ₂ * (|(x : ℝ)| / (N : ℝ)) := by ring
      _ ≤ 4 * κ₂ * (K₀ + 3) := by gcongr
  have hinv_le : ((r + ((N : ℝ) ^ 2)⁻¹) ^ 2)⁻¹ ≤ (ε₀ ^ 2)⁻¹ := by
    have h1 : 0 < ε₀ ^ 2 := sq_pos_of_pos hε₀
    have h2 : ε₀ ^ 2 ≤ (r + ((N : ℝ) ^ 2)⁻¹) ^ 2 :=
      pow_le_pow_left₀ hε₀.le (by linarith [hr.1, inv_nonneg.mpr (sq_nonneg (N : ℝ))]) 2
    exact (inv_le_inv₀ (h1.trans_le h2) h1).mpr h2
  refine ⟨hi, (integral_congr_ae hae).trans_le ?_⟩
  have h4m := hm.2
  rw [show 2 * 2 = 4 by norm_num] at h4m
  exact h4m.trans (mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hC₂)
    (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity))

lemma tendsto_pos_upgraded_drift_L2_zero {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)} {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    {ε : ℝ} (hε : 0 < ε) (_hεT : ε < T)
    (hErr : HasMicroscopicErrorVanishingOn ε T P D E)
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc ε T) :
    Tendsto (fun N : ℕ ↦ ∫ om, |∫ r in ε..t,
      microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)| ^ 2 ∂P N)
      atTop (𝓝 0) := by
  obtain ⟨K₀, C₀, _, _, _, hK₀, hC₀, _, _, _, hout, _, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  obtain ⟨κ₂, hκ₂, C₂, hC₂, hM4_ev⟩ := hMom 2 (by omega)
  let C_p4 : ℝ := C₂ * ((ε / 2) ^ 2)⁻¹ * Real.exp (4 * κ₂ * (K₀ + 3))
  have hCp4 : 0 ≤ C_p4 := by dsimp only [C_p4]; positivity
  let Y : ∀ N, Ω N → ℝ := fun N om ↦
    ∫ r in ε..t, microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)
  let X : ∀ N, Ω N → ℝ := fun N om ↦ Y N om ^ 2
  have hX_bd : ∀ᶠ N in atTop,
      AEMeasurable (X N) (P N) ∧ Integrable (fun om ↦ |X N om| ^ 2) (P N) ∧
      ∫ om, |X N om| ^ 2 ∂P N ≤ ((C_D * C₀ * (2 * K₀ + 7) * T) ^ 4 * C_p4) := by
    filter_upwards [hU_ev, hM4_ev] with N ⟨hN, hU⟩ hM4
    have hZ'_p4 : ∀ r ∈ Icc (ε / 2) T, ∀ x : ℤ,
        |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ) →
        Integrable (fun om ↦ |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 4) (P N) ∧
        ∫ om, |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂P N ≤ C_p4 :=
      fun _ hr _ hx ↦ pos_z_rpow4_bd_of_upgraded hN hU (half_pos hε) hK₀ hκ₂ hC₂ hM4 hr hx
    have hdr := driftPairing_L4_le_of_upgraded_on_Icc hN hCD hT hU hK₀ hC₀
      (fun z hz ↦ (hout z hz).1) (fun z ↦ (hbd z).1)
      (half_pos hε).le (by linarith) hCp4 hZ'_p4 ht
    have hX4 : (fun om ↦ |X N om| ^ 2) = fun om ↦ |Y N om| ^ 4 := by
      ext om; dsimp only [X]
      rw [abs_of_nonneg (sq_nonneg (Y N om)), ← sq_abs (Y N om), ← pow_mul]
    exact ⟨hdr.1.pow_const 2, by rw [hX4]; exact hdr.2.1, by rw [hX4]; exact hdr.2.2⟩
  have hX_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ (P N).real {om | δ < |X N om|}) atTop (𝓝 0) := fun δ hδ ↦ by
    have hvan := hErr.drift_vanish φ hφ hsupp (√δ) (Real.sqrt_pos.mpr hδ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hvan
    filter_upwards [hU_ev] with N ⟨_, hU⟩
    have hgood : ∀ᵐ om ∂P N, om ∈ Good N := mem_ae_iff.mpr hU.good_null
    have hD_ae : ∀ᵐ om ∂P N, ∀ τ x, D' N τ x om = D N τ x om :=
      hgood.mono fun om h τ x ↦ hU.D'_eq τ x om h
    refine measureReal_mono_ae_pos ?_
    filter_upwards [hD_ae] with om hom hlt
    have hlt' : δ < Y N om ^ 2 := by
      simpa only [mem_ofPred_eq, X, abs_of_nonneg (sq_nonneg (Y N om))] using hlt
    have hsq : √δ < |Y N om| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt hδ.le hlt'
    have heq_D : Y N om = ∫ r in ε..t,
        microscopicDriftPairing N φ (fun x ↦ D N ((N : ℝ) ^ 2 * r) x om) := by
      dsimp only [Y]; congr 1; ext r; congr 1; ext x; exact hom _ x
    exact ⟨t, ht, by simpa only [heq_D] using hsq⟩
  have hlim := tendsto_integral_abs_zero_of_tendsto_prob_zero_sq_bd
    (hX_bd.mono fun _ h ↦ h.1) hX_prob (by positivity) (hX_bd.mono fun _ h ↦ h.2)
  refine hlim.congr fun N ↦ integral_congr_ae (.of_forall fun om ↦ ?_)
  dsimp only [X]; rw [abs_of_nonneg (sq_nonneg _), sq_abs]

lemma tendsto_pos_upgraded_cov_L1_zero {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)} {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    {ε : ℝ} (hε : 0 < ε) (_hεT : ε < T)
    (hErr : HasMicroscopicErrorVanishingOn ε T P D E)
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCE : 0 ≤ C_E)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc ε T) :
    Tendsto (fun N : ℕ ↦ ∫ om, |∫ r in ε..t,
      microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| ∂P N)
      atTop (𝓝 0) := by
  obtain ⟨K₀, C₀, _, _, _, hK₀, hC₀, _, _, _, hout, _, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  obtain ⟨κ₂, hκ₂, C₂, hC₂, hM4_ev⟩ := hMom 2 (by omega)
  let C_p4 : ℝ := C₂ * ((ε / 2) ^ 2)⁻¹ * Real.exp (4 * κ₂ * (K₀ + 3))
  have hCp4 : 0 ≤ C_p4 := by dsimp only [C_p4]; positivity
  let Y : ∀ N, Ω N → ℝ := fun N om ↦ ∫ r in ε..t,
    microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)
  have hY_bd : ∀ᶠ N in atTop,
      AEMeasurable (Y N) (P N) ∧ Integrable (fun om ↦ |Y N om| ^ 2) (P N) ∧
      ∫ om, |Y N om| ^ 2 ∂P N ≤
        ((C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (2 * K₀ + 7) * T) ^ 2 * C_p4) := by
    filter_upwards [hU_ev, hM4_ev] with N ⟨hN, hU⟩ hM4
    exact covErrorPairing_L2_le_of_upgraded_on_Icc hN hCE hT hU hK₀ hC₀
      (fun z hz ↦ (hout z hz).1) (fun z ↦ (hbd z).1) (half_pos hε).le (by linarith) hCp4
      (fun _ hr _ hx ↦ pos_z_rpow4_bd_of_upgraded hN hU (half_pos hε) hK₀ hκ₂ hC₂ hM4 hr hx)
      ht
  have hY_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ (P N).real {om | δ < |Y N om|}) atTop (𝓝 0) := fun δ hδ ↦ by
    have hvan := hErr.cov_vanish φ hφ hsupp δ hδ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hvan
    filter_upwards [hU_ev] with N ⟨_, hU⟩
    have hgood : ∀ᵐ om ∂P N, om ∈ Good N := mem_ae_iff.mpr hU.good_null
    have hE_ae : ∀ᵐ om ∂P N, ∀ τ x y, E' N τ x y om = E N τ x y om :=
      hgood.mono fun om h τ x y ↦ hU.E'_eq τ x y om h
    refine measureReal_mono_ae_pos ?_
    filter_upwards [hE_ae] with om hom hlt
    have heq_E : Y N om = ∫ r in ε..t,
        microscopicCovErrorPairing N φ (fun x y ↦ E N ((N : ℝ) ^ 2 * r) x y om) := by
      dsimp only [Y]; congr 1; ext r; congr 1; ext x y; exact hom _ x y
    exact ⟨t, ht, by simpa only [heq_E] using hlt⟩
  exact tendsto_integral_abs_zero_of_tendsto_prob_zero_sq_bd
    (hY_bd.mono fun _ h ↦ h.1) hY_prob (by positivity) (hY_bd.mono fun _ h ↦ h.2)

end PosErrorBounds

/-- `rescaledCovIntegralBox` vanishes at lattice scale $N = 0$. -/
@[simp] lemma rescaledCovIntegralBox_zero_scale {Ω : Type*} (lam : ℝ) (φ : ℝ → ℝ) (K₀ : ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) (E' : ℝ → ℤ → ℤ → Ω → ℝ) (t : ℝ) (om : Ω) :
    rescaledCovIntegralBox lam 0 φ K₀ Z' E' t om = 0 := by
  simp [rescaledCovIntegralBox_def]

end ProbabilityTheory.MicroscopicLimit
