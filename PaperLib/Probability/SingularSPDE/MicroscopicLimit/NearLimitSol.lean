module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NearSolution
public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NearMartingale
public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.CoordMartingale

/-!
# Time-Grid Ceiling Helpers and Discrete Martingale Proximity

Defines the time-grid ceiling index `gridCeilIdx` and grid time `gridCeilTime` on the uniform
`N^3 + 1` mesh of `[0, T]`, establishes measurability of `patchedNearTimeInterpUpgraded` with
respect to `rescaledFiltration` at `gridCeilTime T N s`, and proves $L^2$ and $L^1$ proximity
lemmas (`tendsto_rescaledHeatMartBox_gridCeil_sub_L2` and
`tendsto_rescaledQuadBox_gridCeil_sub_L1`) between `s` and `gridCeilTime T N s` for the
box-truncated rescaled heat martingale and its compensated quadratic process.
-/

@[expose] public section

open Filter MeasureTheory Set Real PaperLib.ProbabilityTheory.MicroscopicLimit
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section GridCeilHelpers

/-- Smallest time-grid index on the uniform `N^3 + 1` mesh of `[0, T]` with grid time `≥ s`. -/
noncomputable def gridCeilIdx (T : ℝ) (N : ℕ) (s : ℝ) : ℕ :=
  Nat.ceil ((s / T) * ((N ^ 3 + 1 : ℕ) : ℝ))

/-- Grid time corresponding to `gridCeilIdx T N s`. -/
noncomputable def gridCeilTime (T : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  timeGridPt 0 T (N ^ 3 + 1) (gridCeilIdx T N s)

lemma gridCeilIdx_le {T s : ℝ} (hT : 0 < T) (N : ℕ) (hs : s ≤ T) :
    gridCeilIdx T N s ≤ N ^ 3 + 1 := by
  dsimp only [gridCeilIdx]
  refine Nat.ceil_le.mpr ?_
  have hdiv : s / T ≤ 1 := (div_le_one hT).mpr hs
  nlinarith [Nat.cast_nonneg (α := ℝ) (N ^ 3 + 1)]

lemma gridCeilTime_mem_Icc {T s : ℝ} (hT : 0 < T) (N : ℕ) (hs : s ≤ T) :
    gridCeilTime T N s ∈ Icc (0 : ℝ) T :=
  timeGridPt_mem_Icc hT.le (by omega) (gridCeilIdx_le hT N hs)

lemma le_gridCeilTime {T s : ℝ} (hT : 0 < T) (N : ℕ) :
    s ≤ gridCeilTime T N s := by
  have hM : (0 : ℝ) < ((N ^ 3 + 1 : ℕ) : ℝ) := by positivity
  have hceil : (s / T) * ((N ^ 3 + 1 : ℕ) : ℝ) ≤ (gridCeilIdx T N s : ℝ) := Nat.le_ceil _
  dsimp only [gridCeilTime]
  rw [timeGridPt_def, zero_add, sub_zero]
  have hmul := mul_le_mul_of_nonneg_right hceil (div_nonneg hT.le hM.le)
  have heq : (s / T) * ((N ^ 3 + 1 : ℕ) : ℝ) * (T / ((N ^ 3 + 1 : ℕ) : ℝ)) = s := by
    field_simp [hT.ne', hM.ne']
  linarith

lemma gridCeilTime_sub_le {T s : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (hs0 : 0 ≤ s) :
    gridCeilTime T N s - s ≤ T / ((N : ℝ) ^ 3) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM_pos : (0 : ℝ) < ((N ^ 3 + 1 : ℕ) : ℝ) := by positivity
  have hceil_lt : (gridCeilIdx T N s : ℝ) < (s / T) * ((N ^ 3 + 1 : ℕ) : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (div_nonneg hs0 hT.le) hM_pos.le)
  have hgrid_lt : gridCeilTime T N s < s + T / ((N ^ 3 + 1 : ℕ) : ℝ) := by
    dsimp only [gridCeilTime]
    rw [timeGridPt_def, zero_add, sub_zero]
    have hmul := mul_lt_mul_of_pos_right hceil_lt (div_pos hT hM_pos)
    have heq : ((s / T) * ((N ^ 3 + 1 : ℕ) : ℝ) + 1) * (T / ((N ^ 3 + 1 : ℕ) : ℝ)) =
        s + T / ((N ^ 3 + 1 : ℕ) : ℝ) := by
      field_simp [hT.ne', hM_pos.ne']
    linarith
  have hstep : T / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ T / ((N : ℝ) ^ 3) := by
    refine div_le_div_of_nonneg_left hT.le (pow_pos hN_pos 3) ?_
    push_cast; linarith
  linarith

private lemma hatWeight_eq_zero_of_ge_one' {a b : ℝ} (hab : a < b) {M k : ℕ} (hM : 1 ≤ M)
    {t : ℝ} (ht : (b - a) / (M : ℝ) ≤ |t - timeGridPt a b M k|) :
    hatWeight a b M k t = 0 := by
  have hh_pos : 0 < (b - a) / (M : ℝ) :=
    div_pos (sub_pos.mpr hab) (by exact_mod_cast (by omega : 0 < M))
  rw [hatWeight_def]
  have h1 : 1 ≤ |t - timeGridPt a b M k| / ((b - a) / (M : ℝ)) := (one_le_div hh_pos).mpr ht
  exact max_eq_left (by linarith)

lemma hatWeight_eq_zero_of_gridCeilIdx_lt {T : ℝ} (hT : 0 < T) (N : ℕ) {s r : ℝ}
    (hrs : r ≤ s) {k : ℕ} (hk : gridCeilIdx T N s < k) :
    hatWeight 0 T (N ^ 3 + 1) k r = 0 := by
  refine hatWeight_eq_zero_of_ge_one' hT (by omega : 1 ≤ N ^ 3 + 1) ?_
  have hM_pos : (0 : ℝ) < ((N ^ 3 + 1 : ℕ) : ℝ) := by positivity
  have hh_pos : 0 < (T - 0) / ((N ^ 3 + 1 : ℕ) : ℝ) := div_pos (sub_pos.mpr hT) hM_pos
  have hk_ge : ((gridCeilIdx T N s : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgap : (T - 0) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤
      timeGridPt 0 T (N ^ 3 + 1) k - gridCeilTime T N s := by
    dsimp only [gridCeilTime]
    rw [timeGridPt_sub_timeGridPt]
    nlinarith
  have hrs' : r ≤ gridCeilTime T N s := hrs.trans (le_gridCeilTime hT N)
  have hle : (T - 0) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ timeGridPt 0 T (N ^ 3 + 1) k - r := by
    linarith
  exact hle.trans (by rw [abs_sub_comm]; exact le_abs_self _)

lemma measurable_patchedNearTimeInterpUpgraded_eval
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (N₀ : ℕ) {s : ℝ} (_hs : s ≤ T) (r : Icc (0 : ℝ) T) (hrs : r.1 ≤ s) (x : ℝ) :
    let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
    Measurable[rescaledFiltration N 𝒢 (gridCeilTime T N s)]
      (fun om ↦ patchedNearTimeInterpUpgraded T Z' N₀ N om r x) := by
  intro 𝒢
  by_cases hN : N₀ ≤ N
  · have heq : (fun om ↦ patchedNearTimeInterpUpgraded T Z' N₀ N om r x) =
        fun om ↦ ∑ k : Fin ((N ^ 3 + 1) + 1),
          if k.1 ≤ gridCeilIdx T N s then
            hatWeight 0 T (N ^ 3 + 1) k.1 r.1 *
              spatialLinearInterp N
                (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om) x
          else 0 := by
      ext om
      change (if N₀ ≤ N then
        piecewiseTimeInterp 0 T (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om)) else 0) r x = _
      rw [ite_eq_left hN, piecewiseTimeInterp_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · rw [hatWeight_eq_zero_of_gridCeilIdx_lt hT N hrs (not_le.mp hk), zero_mul]
    rw [heq]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    split_ifs with hk
    · refine Measurable.const_mul ?_ _
      by_cases hN0 : N = 0
      · subst hN0; simp [measurable_const]
      · simp_rw [spatialLinearInterp_apply_of_ne_zero hN0]
        have htk : (N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1 ∈
            Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := by
          have ht := timeGridPt_mem_Icc hT.le (by omega : 1 ≤ N ^ 3 + 1)
            (Nat.le_of_lt_succ k.2)
          exact ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
        have htk_le : timeGridPt 0 T (N ^ 3 + 1) k.1 ≤ gridCeilTime T N s :=
          timeGridPt_mono hT.le (N ^ 3 + 1) hk
        have hZm : ∀ z : ℤ,
            Measurable[rescaledFiltration N 𝒢 (gridCeilTime T N s)]
              (fun om ↦ Z' ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) z om) := fun z ↦
          (hU.Z'_sm _ htk z).measurable.mono
            (𝒢.mono (mul_le_mul_of_nonneg_left htk_le (sq_nonneg _))) le_rfl
        exact ((hZm _).const_mul _).add ((hZm _).const_mul _)
    · exact measurable_const
  · have heq : (fun om ↦ patchedNearTimeInterpUpgraded T Z' N₀ N om r x) = fun _ ↦ 0 := by
      ext om
      change (if N₀ ≤ N then
        piecewiseTimeInterp 0 T (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om)) else 0) r x = 0
      simp [hN]
    rw [heq]; exact measurable_const

end GridCeilHelpers

section DiscreteGridCeilProximity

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

private lemma measurable_Z'_box_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (K₀ : ℝ) :
    Measurable (fun p : Icc (0 : ℝ) T × Ω ↦
      ∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
        |Z' ((N : ℝ) ^ 2 * p.1.1) x p.2|) := by
  let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  have _ := hN
  refine Finset.measurable_sum _ fun x _ ↦ continuous_abs.measurable.comp ?_
  let scale : Icc (0 : ℝ) T × Ω → Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) × Ω := fun p ↦
    (⟨(N : ℝ) ^ 2 * p.1.1, mul_nonneg (sq_nonneg _) p.1.2.1,
      mul_le_mul_of_nonneg_left p.1.2.2 (sq_nonneg _)⟩, p.2)
  have hscale : Measurable scale := by
    have hc : Continuous (fun r : Icc (0 : ℝ) T ↦
        (⟨(N : ℝ) ^ 2 * r.1, mul_nonneg (sq_nonneg _) r.2.1,
          mul_le_mul_of_nonneg_left r.2.2 (sq_nonneg _)⟩ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T))) :=
      (continuous_const.mul continuous_subtype_val).subtype_mk _
    exact (hc.measurable.comp measurable_fst).prodMk measurable_snd
  exact (jointMeasurable_Z'_of_upgraded hU (mul_nonneg (sq_nonneg _) hT)
    le_rfl le_rfl x).comp hscale

private lemma measurable_Z'_box_sq_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (K₀ : ℝ) :
    Measurable (fun p : Icc (0 : ℝ) T × Ω ↦
      ∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
        Z' ((N : ℝ) ^ 2 * p.1.1) x p.2 ^ 2) := by
  have _ := hN
  refine Finset.measurable_sum _ fun x _ ↦ ?_
  let scale : Icc (0 : ℝ) T × Ω → Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) × Ω := fun p ↦
    (⟨(N : ℝ) ^ 2 * p.1.1, mul_nonneg (sq_nonneg _) p.1.2.1,
      mul_le_mul_of_nonneg_left p.1.2.2 (sq_nonneg _)⟩, p.2)
  have hscale : Measurable scale := by
    have hc : Continuous (fun r : Icc (0 : ℝ) T ↦
        (⟨(N : ℝ) ^ 2 * r.1, mul_nonneg (sq_nonneg _) r.2.1,
          mul_le_mul_of_nonneg_left r.2.2 (sq_nonneg _)⟩ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T))) :=
      (continuous_const.mul continuous_subtype_val).subtype_mk _
    exact (hc.measurable.comp measurable_fst).prodMk measurable_snd
  exact ((jointMeasurable_Z'_of_upgraded hU (mul_nonneg (sq_nonneg _) hT)
    le_rfl le_rfl x).comp hscale).pow_const 2

private lemma rescaledHeatMartBox_sub_eq_decomp
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {φ : ℝ → ℝ} {K₀ C₀ C₂ : ℝ} (hK₀ : 1 ≤ K₀) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (_hCD : 0 ≤ C_D) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    (hφ_bd : ∀ z : ℝ, |φ z| ≤ C₀)
    (hda : ∀ z : ℝ, HasDerivAt φ (deriv φ z) z ∧ HasDerivAt (deriv φ) (deriv (deriv φ) z) z)
    (hφ2_bd : ∀ z : ℝ, |deriv (deriv φ) z| ≤ C₂)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t) (om : Ω) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    |rescaledHeatMartBox α N φ K₀ Z' D' t om -
        rescaledHeatMartBox α N φ K₀ Z' D' s om| ≤
      C₀ * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          |Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om| +
        (|α| * C₂ + C_D * C₀) * (N : ℝ)⁻¹ * ∫ r in s..t,
          ∑ x ∈ DiscreteHeat.latticeBox L, |Z' ((N : ℝ) ^ 2 * r) x om| := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN0 : N ≠ 0 := by omega
  let F : ℝ → ℝ := fun r ↦ ∑ x ∈ DiscreteHeat.latticeBox L, |Z' ((N : ℝ) ^ 2 * r) x om|
  let G_lap : ℝ → ℝ := fun r ↦ (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
    ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
      Z' ((N : ℝ) ^ 2 * r) x om
  let G_dr : ℝ → ℝ := fun r ↦ microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)
  have hS_trunc : ∀ x : ℤ, x ∉ DiscreteHeat.latticeBox L → φ ((x : ℝ) / (N : ℝ)) = 0 :=
    fun x hx ↦ phi_eq_zero_of_notMem_box (zero_le_one.trans hK₀) hsupp hN hx
  have hF_cad : IsCadlag (fun r : Icc (0 : ℝ) T ↦ F r.1) :=
    isCadlag_finset_sum _ fun x _ ↦
      (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl (Z' · x om)
        (hU.Z'_cad om x)).continuous_comp continuous_abs
  have hGlap_cad : IsCadlag (fun r : Icc (0 : ℝ) T ↦ G_lap r.1) :=
    isCadlag_const_mul _ (isCadlag_finset_sum _ fun x _ ↦
      isCadlag_const_mul _ (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl (Z' · x om)
        (hU.Z'_cad om x)))
  have hGdr_ii : ∀ u ∈ Icc (0 : ℝ) T, IntervalIntegrable G_dr volume 0 u := fun u hu ↦ by
    have heq_d : G_dr = fun r ↦ (N : ℝ) * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om := by
      ext r; dsimp only [G_dr]; rw [microscopicDriftPairing_def]; simp only [hN0, ↓reduceIte]
      rw [tsum_eq_sum (s := DiscreteHeat.latticeBox L) fun x hx ↦ by rw [hS_trunc x hx, zero_mul]]
    rw [heq_d]
    have huN : (N : ℝ) ^ 2 * u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) hu.1, mul_le_mul_of_nonneg_left hu.2 (sq_nonneg _)⟩
    have h0N : (0 : ℝ) ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := ⟨le_rfl, huN.1.trans huN.2⟩
    have h_res : ∀ x : ℤ, IntervalIntegrable (fun v ↦ D' v x om) volume 0 ((N : ℝ) ^ 2 * u) :=
      fun x ↦ by
        have hL_cad : IsCadlag (fun v : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦
            (α / 2) * DiscreteHeat.discreteLaplacian (Z' v.1 · om) x) := by
          simp only [DiscreteHeat.discreteLaplacian_def]
          exact isCadlag_const_mul (α / 2)
            (((hU.Z'_cad om (x + 1)).add (hU.Z'_cad om (x - 1))).sub
              (isCadlag_const_mul 2 (hU.Z'_cad om x)))
        have hiL : IntervalIntegrable
            (fun v ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' v · om) x)
            volume 0 ((N : ℝ) ^ 2 * u) :=
          DiscreteHeat.intervalIntegrable_of_isCadlag hL_cad h0N huN
        have hiSum := hU.drift_int om x ((N : ℝ) ^ 2 * u) huN
        have heq_diff : (fun v ↦ D' v x om) = fun v ↦
            ((α / 2) * DiscreteHeat.discreteLaplacian (Z' v · om) x + D' v x om) -
              (α / 2) * DiscreteHeat.discreteLaplacian (Z' v · om) x := by ext v; ring
        rw [heq_diff]; exact hiSum.sub hiL
    have hsum_ii : IntervalIntegrable (∑ x ∈ DiscreteHeat.latticeBox L, fun r ↦
        φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om) volume 0 u :=
      IntervalIntegrable.sum _ fun x _ ↦ by
        have hcomp := (h_res x).comp_mul_left (c := (N : ℝ) ^ 2)
        rw [zero_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_ne)] at hcomp
        exact hcomp.const_mul _
    have h0 : IntervalIntegrable (fun r ↦
        ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om)
        volume 0 u := by
      have heq : (fun r ↦ ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om) =
          ∑ x ∈ DiscreteHeat.latticeBox L, fun r ↦
            φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om := by
        ext r; simp only [Finset.sum_apply]
      rw [heq]; exact hsum_ii
    exact h0.const_mul _
  have hdec_t := rescaledHeatMartBox_eq_discrete_decomp hN hU hK₀ hsupp ht om
  have hdec_s := rescaledHeatMartBox_eq_discrete_decomp hN hU hK₀ hsupp hs om
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hlap_sub := intervalIntegral.integral_interval_sub_left
    (DiscreteHeat.intervalIntegrable_of_isCadlag hGlap_cad h0T ht)
    (DiscreteHeat.intervalIntegrable_of_isCadlag hGlap_cad h0T hs)
  have hdr_sub := intervalIntegral.integral_interval_sub_left (hGdr_ii t ht) (hGdr_ii s hs)
  have hsplit : rescaledHeatMartBox α N φ K₀ Z' D' t om -
        rescaledHeatMartBox α N φ K₀ Z' D' s om =
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * (Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om) -
        (α / 2) * (∫ r in s..t, G_lap r) - ∫ r in s..t, G_dr r := by
    rw [hdec_t, hdec_s]
    have hsum_sub : (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * t) x om -
        (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * s) x om =
        (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * (Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congr_arg _ (Finset.sum_congr rfl fun x _ ↦ by ring)
    dsimp only [L, G_lap, G_dr]
    rw [← hsum_sub, ← hlap_sub, ← hdr_sub]; ring
  have hB : |(N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
      φ ((x : ℝ) / (N : ℝ)) * (Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om)| ≤
      C₀ * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        |Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le), mul_comm C₀, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (inv_nonneg.mpr hN_pos.le)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hφ_bd _) (abs_nonneg _)
  have hF_ii : IntervalIntegrable F volume s t :=
    DiscreteHeat.intervalIntegrable_of_isCadlag hF_cad hs ht
  have hGlap_ii : IntervalIntegrable G_lap volume s t :=
    DiscreteHeat.intervalIntegrable_of_isCadlag hGlap_cad hs ht
  have hGdr_ii_st : IntervalIntegrable G_dr volume s t :=
    (hGdr_ii s hs).symm.trans (hGdr_ii t ht)
  have hGlap_pt : ∀ r ∈ Icc s t, |G_lap r| ≤ 2 * C₂ * (N : ℝ)⁻¹ * F r := fun r _ ↦ by
    dsimp only [G_lap, F]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le), mul_comm (2 * C₂), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (inv_nonneg.mpr hN_pos.le)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (discreteLaplacian_phi_abs_le hC₂ hda hφ2_bd hN x)
      (abs_nonneg _)
  have hGdr_pt : ∀ r ∈ Icc s t, |G_dr r| ≤ C_D * C₀ * (N : ℝ)⁻¹ * F r := fun r hr ↦ by
    have hrN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) (hs.1.trans hr.1),
        mul_le_mul_of_nonneg_left (hr.2.trans ht.2) (sq_nonneg _)⟩
    dsimp only [G_dr, F]
    rw [microscopicDriftPairing_def]; simp only [hN0, ↓reduceIte]
    rw [tsum_eq_sum (s := DiscreteHeat.latticeBox L) fun x hx ↦ by rw [hS_trunc x hx, zero_mul]]
    rw [abs_mul, abs_of_pos hN_pos]
    calc (N : ℝ) * |∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om|
        ≤ (N : ℝ) * ∑ x ∈ DiscreteHeat.latticeBox L,
            |φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hN_pos.le
      _ ≤ (N : ℝ) * ∑ x ∈ DiscreteHeat.latticeBox L,
            (C₀ * C_D * ((N : ℝ) ^ 2)⁻¹) * |Z' ((N : ℝ) ^ 2 * r) x om| := by
          gcongr with x
          rw [abs_mul, mul_assoc, mul_assoc]
          exact mul_le_mul (hφ_bd _)
            (by simpa [mul_assoc] using hU.D'_bd om x _ hrN) (abs_nonneg _) hC₀
      _ = C_D * C₀ * (N : ℝ)⁻¹ * F r := by
          rw [← Finset.mul_sum]; dsimp only [F]; field_simp [hN_ne]
  have hL : |(α / 2) * ∫ r in s..t, G_lap r| ≤ |α| * C₂ * (N : ℝ)⁻¹ * ∫ r in s..t, F r := by
    rw [abs_mul]
    calc |α / 2| * |∫ r in s..t, G_lap r|
        ≤ |α / 2| * ∫ r in s..t, |G_lap r| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hst)
            (abs_nonneg _)
      _ ≤ |α / 2| * ∫ r in s..t, (2 * C₂ * (N : ℝ)⁻¹ * F r) := by
          refine mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on hst hGlap_ii.abs (hF_ii.const_mul _) hGlap_pt)
            (abs_nonneg _)
      _ = |α| * C₂ * (N : ℝ)⁻¹ * ∫ r in s..t, F r := by
          rw [intervalIntegral.integral_const_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
          ring
  have hD : |∫ r in s..t, G_dr r| ≤ C_D * C₀ * (N : ℝ)⁻¹ * ∫ r in s..t, F r := by
    calc |∫ r in s..t, G_dr r|
        ≤ ∫ r in s..t, |G_dr r| := intervalIntegral.abs_integral_le_integral_abs hst
      _ ≤ ∫ r in s..t, (C_D * C₀ * (N : ℝ)⁻¹ * F r) :=
          intervalIntegral.integral_mono_on hst hGdr_ii_st.abs (hF_ii.const_mul _) hGdr_pt
      _ = C_D * C₀ * (N : ℝ)⁻¹ * ∫ r in s..t, F r := intervalIntegral.integral_const_mul _ _
  have htri : |rescaledHeatMartBox α N φ K₀ Z' D' t om -
        rescaledHeatMartBox α N φ K₀ Z' D' s om| ≤
      |(N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) * (Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om)| +
      |(α / 2) * ∫ r in s..t, G_lap r| + |∫ r in s..t, G_dr r| := by
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith [htri, hB, hL, hD]

private lemma rescaledHeatMartBox_sub_L2_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {φ : ℝ → ℝ} {K₀ C₀ C₂ : ℝ} (hK₀ : 1 ≤ K₀) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    (hφ_bd : ∀ z : ℝ, |φ z| ≤ C₀)
    (hda : ∀ z : ℝ, HasDerivAt φ (deriv φ z) z ∧ HasDerivAt (deriv φ) (deriv (deriv φ) z) z)
    (hφ2_bd : ∀ z : ℝ, |deriv (deriv φ) z| ≤ C₂)
    {C_val C_st : ℝ} (hCval : 0 ≤ C_val) (hCst : 0 ≤ C_st)
    (h_val : ∀ r ∈ Icc (0 : ℝ) T,
      ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
        Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ ∧
        ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂μ ≤ C_val)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t)
    (h_st : ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂μ ≤ C_st) :
    Integrable (fun om ↦
      (rescaledHeatMartBox α N φ K₀ Z' D' t om -
        rescaledHeatMartBox α N φ K₀ Z' D' s om) ^ 2) μ ∧
    ∫ om, (rescaledHeatMartBox α N φ K₀ Z' D' t om -
        rescaledHeatMartBox α N φ K₀ Z' D' s om) ^ 2 ∂μ ≤
      2 * (C₀ * (2 * K₀ + 7)) ^ 2 * C_st +
        2 * (((|α| * C₂ + C_D * C₀) * (2 * K₀ + 7)) ^ 2 * (t - s) ^ 2 * C_val) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  let S := DiscreteHeat.latticeBox L
  let F : ℝ → Ω → ℝ := fun r om ↦ ∑ x ∈ S, |Z' ((N : ℝ) ^ 2 * r) x om|
  have hF_cad : ∀ om, IsCadlag (fun r : Icc s t ↦ F r.1 om) := fun om ↦
    isCadlag_restrict_Icc (Icc_subset_Icc hs.1 ht.2) (F · om) (isCadlag_finset_sum _ fun x _ ↦
      (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl (Z' · x om)
        (hU.Z'_cad om x)).continuous_comp continuous_abs)
  have hincl : Measurable (fun p : Icc s t × Ω ↦
      ((⟨p.1.1, ⟨hs.1.trans p.1.2.1, p.1.2.2.trans ht.2⟩⟩ : Icc 0 T), p.2)) :=
    Measurable.prodMk (Measurable.subtype_mk (measurable_subtype_coe.comp measurable_fst))
      measurable_snd
  have hF_m : Measurable (fun p : Icc s t × Ω ↦ F p.1.1 p.2) :=
    (measurable_Z'_box_sum hT.le hN hU K₀).comp hincl
  have hF2 : ∀ r ∈ Icc s t, Integrable (fun om ↦ |F r om| ^ 2) μ ∧
      ∫ om, |F r om| ^ 2 ∂μ ≤ ((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_val := fun r hr ↦ by
    have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    have hbd := abs_sum_latticeBox_L2_le_of_mem hN hK₀ hCval
      (fun x _ ↦ aemeasurable_Z'_of_upgraded hU hr0 x) (fun x hx ↦ h_val r hr0 x hx)
    have heq : (fun om ↦ |F r om| ^ 2) = fun om ↦ (∑ x ∈ S, |Z' ((N : ℝ) ^ 2 * r) x om|) ^ 2 := by
      ext om; rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    rw [heq]; exact ⟨hbd.2.1, hbd.2.2⟩
  have hF_ii := measurable_and_integral_intervalIntegral_abs_pow_le (μ := μ) hst (q := 2) (by omega)
    hF_m hF_cad (fun r hr ↦ (hF2 r hr).1) (by positivity) (fun r hr ↦ (hF2 r hr).2)
  have hst_bd := abs_sum_latticeBox_L2_le_of_mem hN hK₀ hCst
    (fun x _ ↦ (aemeasurable_Z'_of_upgraded hU ht x).sub (aemeasurable_Z'_of_upgraded hU hs x))
    h_st
  let c₁ : ℝ := C₀ * (N : ℝ)⁻¹
  let c₂ : ℝ := (|α| * C₂ + C_D * C₀) * (N : ℝ)⁻¹
  have hpt : ∀ om, (rescaledHeatMartBox α N φ K₀ Z' D' t om -
        rescaledHeatMartBox α N φ K₀ Z' D' s om) ^ 2 ≤
      2 * (c₁ ^ 2 * (∑ x ∈ S, |Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om|) ^ 2) +
      2 * (c₂ ^ 2 * (∫ r in s..t, |F r om|) ^ 2) := fun om ↦ by
    have hsub := rescaledHeatMartBox_sub_eq_decomp hN hU hK₀ hC₀ hC₂ hCD hsupp hφ_bd hda hφ2_bd
      hs ht hst om
    dsimp only at hsub
    have heq_F : (∫ r in s..t, |F r om|) =
        ∫ r in s..t, ∑ x ∈ S, |Z' ((N : ℝ) ^ 2 * r) x om| :=
      intervalIntegral.integral_congr fun r _ ↦
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    dsimp only [S, L] at heq_F
    rw [← heq_F] at hsub
    have hpow : (rescaledHeatMartBox α N φ K₀ Z' D' t om -
        rescaledHeatMartBox α N φ K₀ Z' D' s om) ^ 2 ≤
        (c₁ * ∑ x ∈ S, |Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om| +
          c₂ * ∫ r in s..t, |F r om|) ^ 2 := by
      rw [← sq_abs (_ - _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsub.trans (le_of_eq (by ring))) 2
    have hid : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
      linarith [sq_nonneg (a - b)]
    refine hpow.trans ((hid _ _).trans_eq ?_); ring
  have hi1 : Integrable (fun om ↦
      2 * (c₁ ^ 2 * (∑ x ∈ S, |Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om|) ^ 2)) μ :=
    (hst_bd.2.1.const_mul _).const_mul 2
  have hi2 : Integrable (fun om ↦ 2 * (c₂ ^ 2 * (∫ r in s..t, |F r om|) ^ 2)) μ :=
    (hF_ii.2.1.const_mul _).const_mul 2
  have hmaj : Integrable (fun om ↦
      2 * (c₁ ^ 2 * (∑ x ∈ S, |Z' ((N : ℝ) ^ 2 * t) x om - Z' ((N : ℝ) ^ 2 * s) x om|) ^ 2) +
      2 * (c₂ ^ 2 * (∫ r in s..t, |F r om|) ^ 2)) μ := hi1.add hi2
  have hm_lhs : MemLp (fun om ↦ rescaledHeatMartBox α N φ K₀ Z' D' t om -
      rescaledHeatMartBox α N φ K₀ Z' D' s om) 2 μ :=
    ((rescaledHeatMartBox_memLp_and_martingale hU φ K₀).1 t ht).sub
      ((rescaledHeatMartBox_memLp_and_martingale hU φ K₀).1 s hs)
  have hint := hm_lhs.integrable_sq
  refine ⟨hint, (integral_mono hint hmaj hpt).trans ?_⟩
  rw [integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have h1 : c₁ ^ 2 * ∫ om, (∑ x ∈ S, |Z' ((N : ℝ) ^ 2 * t) x om -
      Z' ((N : ℝ) ^ 2 * s) x om|) ^ 2 ∂μ ≤ (C₀ * (2 * K₀ + 7)) ^ 2 * C_st := by
    calc c₁ ^ 2 * ∫ om, (∑ x ∈ S, |Z' ((N : ℝ) ^ 2 * t) x om -
          Z' ((N : ℝ) ^ 2 * s) x om|) ^ 2 ∂μ
        ≤ c₁ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_st) :=
          mul_le_mul_of_nonneg_left hst_bd.2.2 (by positivity)
      _ = (C₀ * (2 * K₀ + 7)) ^ 2 * C_st := by dsimp only [c₁]; field_simp [hN_pos.ne']
  have h2 : c₂ ^ 2 * ∫ om, (∫ r in s..t, |F r om|) ^ 2 ∂μ ≤
      ((|α| * C₂ + C_D * C₀) * (2 * K₀ + 7)) ^ 2 * (t - s) ^ 2 * C_val := by
    calc c₂ ^ 2 * ∫ om, (∫ r in s..t, |F r om|) ^ 2 ∂μ
        ≤ c₂ ^ 2 * ((t - s) ^ (2 - 1) * (t - s) *
            (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_val)) :=
          mul_le_mul_of_nonneg_left hF_ii.2.2 (by positivity)
      _ = ((|α| * C₂ + C_D * C₀) * (2 * K₀ + 7)) ^ 2 * (t - s) ^ 2 * C_val := by
          dsimp only [c₂]; norm_num; field_simp [hN_pos.ne']
  linarith [h1, h2]

private lemma rescaledHeatMartBox_L2_le
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (hout : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) :
    ∃ M_disc : ℝ, 0 ≤ M_disc ∧
      ∀ᶠ N : ℕ in atTop, ∀ r ∈ Icc (0 : ℝ) T,
        Integrable (fun om ↦ rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) r om ^ 2) (P N) ∧
        ∫ om, rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) r om ^ 2 ∂P N ≤ M_disc := by
  obtain ⟨_, C₀, _, C₂, _, _, hC₀, _, hC₂, _, _, hda, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  obtain ⟨C_val, _, _, hCval, _, _, hZ'_L2⟩ :=
    near_Z'_L2_bounds hα hT hSemi hMom hInit Good Z' D' E' hU_ev hK₀
  let M_disc : ℝ := 2 * (C₀ * (2 * K₀ + 7)) ^ 2 * (4 * C_val) +
    2 * (((|α| * C₂ + C_D * C₀) * (2 * K₀ + 7)) ^ 2 * T ^ 2 * C_val)
  refine ⟨M_disc, by dsimp only [M_disc]; positivity, ?_⟩
  filter_upwards [hU_ev, hZ'_L2] with N ⟨hN, hU⟩ ⟨_, h_val, _, _⟩ r hr
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hM0 : ∀ om, rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) 0 om = 0 := fun om ↦ by
    simp [rescaledHeatMartBox_def, microscopicHeatMartingale_def]
  have h_st : ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      Integrable (fun om ↦ |Z' N ((N : ℝ) ^ 2 * r) x om - Z' N ((N : ℝ) ^ 2 * 0) x om| ^ 2)
        (P N) ∧
      ∫ om, |Z' N ((N : ℝ) ^ 2 * r) x om - Z' N ((N : ℝ) ^ 2 * 0) x om| ^ 2 ∂P N ≤ 4 * C_val :=
    fun x hx ↦ by
      have hr2 := h_val r hr x hx
      have h02 := h_val 0 h0T x hx
      have hm := (aemeasurable_Z'_of_upgraded hU hr x).sub (aemeasurable_Z'_of_upgraded hU h0T x)
      have hpt : ∀ om, |Z' N ((N : ℝ) ^ 2 * r) x om - Z' N ((N : ℝ) ^ 2 * 0) x om| ^ 2 ≤
          2 * |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 2 + 2 * |Z' N ((N : ℝ) ^ 2 * 0) x om| ^ 2 :=
        fun om ↦ by
          have htri : |Z' N ((N : ℝ) ^ 2 * r) x om - Z' N ((N : ℝ) ^ 2 * 0) x om| ≤
              |Z' N ((N : ℝ) ^ 2 * r) x om| + |Z' N ((N : ℝ) ^ 2 * 0) x om| := abs_sub _ _
          have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 2
          linarith [sq_nonneg (|Z' N ((N : ℝ) ^ 2 * r) x om| - |Z' N ((N : ℝ) ^ 2 * 0) x om|)]
      have hint : Integrable (fun om ↦
          |Z' N ((N : ℝ) ^ 2 * r) x om - Z' N ((N : ℝ) ^ 2 * 0) x om| ^ 2) (P N) :=
        ((hr2.1.const_mul 2).add (h02.1.const_mul 2)).mono'
          ((continuous_abs.measurable.comp_aemeasurable hm).pow_const 2).aestronglyMeasurable
          (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
      have hi_add : Integrable (fun om ↦ 2 * |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 2 +
          2 * |Z' N ((N : ℝ) ^ 2 * 0) x om| ^ 2) (P N) :=
        (hr2.1.const_mul 2).add (h02.1.const_mul 2)
      refine ⟨hint, (integral_mono hint hi_add hpt).trans ?_⟩
      have hadd := integral_add (hr2.1.const_mul 2) (h02.1.const_mul 2)
      simp only [integral_const_mul] at hadd
      exact hadd.le.trans (by linarith [hr2.2, h02.2])
  have hres := rescaledHeatMartBox_sub_L2_le hT hN hCD hU hK₀ hC₀ hC₂ hout (fun z ↦ (hbd z).1)
    (fun z ↦ ⟨(hda z).1, (hda z).2.1⟩) (fun z ↦ (hbd z).2.2.1) hCval (by positivity) h_val
    h0T hr hr.1 h_st
  simp_rw [hM0, sub_zero] at hres
  refine ⟨hres.1, hres.2.trans ?_⟩
  dsimp only [M_disc]
  have hr2 : (r - 0) ^ 2 ≤ T ^ 2 := by
    rw [sub_zero]; exact pow_le_pow_left₀ hr.1 hr.2 2
  gcongr
  · exact hr.1
  · exact hr.2

lemma tendsto_rescaledHeatMartBox_gridCeil_sub_L2
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (hout : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    Tendsto (fun N : ℕ ↦ ∫ om,
      (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) (gridCeilTime T N s) om -
        rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) s om) ^ 2 ∂P N) atTop (𝓝 0) := by
  obtain ⟨_, C₀, _, C₂, _, _, hC₀, _, hC₂, _, _, hda, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  obtain ⟨C_val, _, C_tm, hCval, _, hCtm, hZ'_L2⟩ :=
    near_Z'_L2_bounds hα hT hSemi hMom hInit Good Z' D' E' hU_ev hK₀
  let rhs : ℕ → ℝ := fun N ↦
    2 * (C₀ * (2 * K₀ + 7)) ^ 2 * (C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ))) +
      2 * (((|α| * C₂ + C_D * C₀) * (2 * K₀ + 7)) ^ 2 * (T / (N : ℝ) ^ 3) ^ 2 * C_val)
  have h_ev : ∀ᶠ N : ℕ in atTop, ∫ om,
      (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) (gridCeilTime T N s) om -
        rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) s om) ^ 2 ∂P N ≤ rhs N := by
    filter_upwards [hU_ev, hZ'_L2] with N ⟨hN, hU⟩ ⟨_, h_val, _, h_tm⟩
    have hsN := gridCeilTime_mem_Icc hT N hs.2
    have hle := le_gridCeilTime hT N (s := s)
    have hdt := gridCeilTime_sub_le hT hN hs.1
    have hres := rescaledHeatMartBox_sub_L2_le hT hN hCD hU hK₀ hC₀ hC₂ hout (fun z ↦ (hbd z).1)
      (fun z ↦ ⟨(hda z).1, (hda z).2.1⟩) (fun z ↦ (hbd z).2.2.1) hCval (by positivity) h_val
      hs hsN hle (h_tm s (gridCeilTime T N s) hs.1 hle hsN.2 hdt)
    refine hres.2.trans ?_
    have hdt2 : (gridCeilTime T N s - s) ^ 2 ≤ (T / (N : ℝ) ^ 3) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hle) hdt 2
    dsimp only [rhs]; gcongr
  have hrhs_tend : Tendsto rhs atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ ↦ (T / (N : ℝ) ^ 3) ^ 2) atTop (𝓝 0) := by
      have h3 : Tendsto (fun N : ℕ ↦ T / (N : ℝ) ^ 3) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by omega : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa using h3.pow 2
    simpa [rhs] using ((h1.const_mul C_tm).const_mul _).add
      ((h2.const_mul _).mul_const C_val |>.const_mul 2)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    h_ev hrhs_tend

private lemma microscopicCovErrorPairing_abs_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {α lam T : ℝ} {N : ℕ}
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCE : 0 ≤ C_E) {Good : Set Ω}
    {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    (hN : 1 ≤ N)
    (hU : IsUpgradedMicroscopicHeat α lam T N P ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {φ : ℝ → ℝ} {C₀ K₀ : ℝ} (hC₀ : 0 ≤ C₀) (hbd : ∀ z, |φ z| ≤ C₀)
    (hK₀ : 1 ≤ K₀) (hout : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    {r : ℝ} (hrN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T)) (om : Ω) :
    |microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)| ≤
      C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (N : ℝ)⁻¹ *
        ∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
          Z' ((N : ℝ) ^ 2 * r) x om ^ 2 := by
  let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  let S := DiscreteHeat.latticeBox L
  let G : ℝ := ∑ x ∈ S, Z' ((N : ℝ) ^ 2 * r) x om ^ 2
  have hS_trunc : ∀ x : ℤ, x ∉ S → φ ((x : ℝ) / (N : ℝ)) = 0 :=
    fun x hx ↦ phi_eq_zero_of_notMem_box (zero_le_one.trans hK₀) hout hN hx
  have hN0 : N ≠ 0 := by omega
  rw [microscopicCovErrorPairing_def]; simp only [hN0, ↓reduceIte]
  have hts : ∑' p : ℤ × ℤ, φ ((p.1 : ℝ) / (N : ℝ)) * φ ((p.2 : ℝ) / (N : ℝ)) *
        E' ((N : ℝ) ^ 2 * r) p.1 p.2 om =
      ∑ x ∈ S, ∑ y ∈ S, φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
        E' ((N : ℝ) ^ 2 * r) x y om := by
    calc ∑' p : ℤ × ℤ, φ ((p.1 : ℝ) / (N : ℝ)) * φ ((p.2 : ℝ) / (N : ℝ)) *
          E' ((N : ℝ) ^ 2 * r) p.1 p.2 om
        = ∑ p ∈ S ×ˢ S, φ ((p.1 : ℝ) / (N : ℝ)) * φ ((p.2 : ℝ) / (N : ℝ)) *
            E' ((N : ℝ) ^ 2 * r) p.1 p.2 om :=
          tsum_eq_sum fun p hp ↦ by
            rw [Finset.mem_product, not_and_or] at hp
            rcases hp with hx | hy
            · rw [hS_trunc p.1 hx, zero_mul, zero_mul]
            · rw [hS_trunc p.2 hy, mul_zero, zero_mul]
      _ = _ := Finset.sum_product' S S (fun x y ↦
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om)
  rw [hts]
  have hsum_abs : |∑ x ∈ S, ∑ y ∈ S, φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
        E' ((N : ℝ) ^ 2 * r) x y om| ≤
      C₀ ^ 2 * ∑ x ∈ S, ∑ y ∈ S, |E' ((N : ℝ) ^ 2 * r) x y om| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := mul_le_mul (hbd ((x : ℝ) / (N : ℝ))) (hbd ((y : ℝ) / (N : ℝ)))
      (abs_nonneg _) hC₀
    linarith [show C₀ * C₀ = C₀ ^ 2 by ring]
  have hcard : ∀ z : ℤ,
      ((S.filter (fun w ↦ |z - w| ≤ (R : ℤ))).card : ℝ) ≤ 2 * (R : ℝ) + 1 := fun z ↦ by
    have hsub : S.filter (fun w ↦ |z - w| ≤ (R : ℤ)) ⊆
        Finset.Icc (z - (R : ℤ)) (z + (R : ℤ)) := fun w hw ↦ by
      rw [Finset.mem_filter] at hw; rw [Finset.mem_Icc]
      have h := abs_le.mp hw.2; omega
    have hle_c : (S.filter (fun w ↦ |z - w| ≤ (R : ℤ))).card ≤ 2 * R + 1 :=
      (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
    exact_mod_cast hle_c
  have hE_tight : ∑ x ∈ S, ∑ y ∈ S, |E' ((N : ℝ) ^ 2 * r) x y om| ≤
      C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * G := by
    have hxy : ∀ x y : ℤ, |E' ((N : ℝ) ^ 2 * r) x y om| ≤
        if |x - y| ≤ (R : ℤ) then
          C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
            (Z' ((N : ℝ) ^ 2 * r) x om ^ 2 + Z' ((N : ℝ) ^ 2 * r) y om ^ 2)
        else 0 := fun x y ↦ by
      by_cases hxy_le : |x - y| ≤ (R : ℤ)
      · simp only [hxy_le, ↓reduceIte]
        have h1 := hU.E'_bd om x y _ hrN
        have h2 : |Z' ((N : ℝ) ^ 2 * r) x om| * |Z' ((N : ℝ) ^ 2 * r) y om| ≤
            (1 / 2 : ℝ) * (Z' ((N : ℝ) ^ 2 * r) x om ^ 2 +
              Z' ((N : ℝ) ^ 2 * r) y om ^ 2) := by
          nlinarith [sq_nonneg (|Z' ((N : ℝ) ^ 2 * r) x om| -
            |Z' ((N : ℝ) ^ 2 * r) y om|),
            sq_abs (Z' ((N : ℝ) ^ 2 * r) x om),
            sq_abs (Z' ((N : ℝ) ^ 2 * r) y om)]
        calc |E' ((N : ℝ) ^ 2 * r) x y om|
            ≤ C_E * (N : ℝ)⁻¹ * |Z' ((N : ℝ) ^ 2 * r) x om| *
                |Z' ((N : ℝ) ^ 2 * r) y om| := h1
          _ = C_E * (N : ℝ)⁻¹ *
                (|Z' ((N : ℝ) ^ 2 * r) x om| * |Z' ((N : ℝ) ^ 2 * r) y om|) := by ring
          _ ≤ C_E * (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * (Z' ((N : ℝ) ^ 2 * r) x om ^ 2 +
                Z' ((N : ℝ) ^ 2 * r) y om ^ 2)) := by gcongr
          _ = _ := by ring
      · simp only [hxy_le, ↓reduceIte]
        rw [hU.E'_range om x y (lt_of_not_ge hxy_le) _ hrN, abs_zero]
    refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hxy x y).trans ?_
    have hterm : ∀ x y : ℤ, (if |x - y| ≤ (R : ℤ) then
          C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
            (Z' ((N : ℝ) ^ 2 * r) x om ^ 2 + Z' ((N : ℝ) ^ 2 * r) y om ^ 2)
          else 0) =
        C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
          ((if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) x om ^ 2 else 0) +
           (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0)) :=
      fun x y ↦ by split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsum1 : ∑ x ∈ S, ∑ y ∈ S,
          (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) x om ^ 2 else 0) ≤
        (2 * (R : ℝ) + 1) * G := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard x) (sq_nonneg _)
    have hsum2 : ∑ x ∈ S, ∑ y ∈ S,
          (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0) ≤
        (2 * (R : ℝ) + 1) * G := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
      have heq_f : ∑ x ∈ S,
            (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0) =
          ∑ x ∈ S.filter (fun x ↦ |y - x| ≤ (R : ℤ)),
            Z' ((N : ℝ) ^ 2 * r) y om ^ 2 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ by rw [abs_sub_comm]
      rw [heq_f, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard y) (sq_nonneg _)
    calc C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
          ((∑ x ∈ S, ∑ y ∈ S,
              if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) x om ^ 2 else 0) +
           (∑ x ∈ S, ∑ y ∈ S,
              if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0))
        ≤ C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
            ((2 * (R : ℝ) + 1) * G + (2 * (R : ℝ) + 1) * G) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
      _ = _ := by ring
  calc _ ≤ C₀ ^ 2 * ∑ x ∈ S, ∑ y ∈ S, |E' ((N : ℝ) ^ 2 * r) x y om| := hsum_abs
    _ ≤ C₀ ^ 2 * (C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * G) :=
        mul_le_mul_of_nonneg_left hE_tight (sq_nonneg _)
    _ = C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (N : ℝ)⁻¹ * G := by ring

private lemma rescaledCovIntegralBox_sub_abs_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {α lam T : ℝ} {N : ℕ}
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCE : 0 ≤ C_E) {Good : Set Ω}
    {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    (hN : 1 ≤ N)
    (hU : IsUpgradedMicroscopicHeat α lam T N P ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {φ : ℝ → ℝ} {C₀ K₀ : ℝ} (hC₀ : 0 ≤ C₀) (hbd : ∀ z, |φ z| ≤ C₀)
    (hK₀ : 1 ≤ K₀) (hout : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    {s s_N : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hsN : s_N ∈ Icc (0 : ℝ) T) (hle : s ≤ s_N)
    (om : Ω) :
    |rescaledCovIntegralBox lam N φ K₀ Z' E' s_N om -
        rescaledCovIntegralBox lam N φ K₀ Z' E' s om| ≤
      (lam ^ 2 * C₀ ^ 2 + C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2) * (N : ℝ)⁻¹ *
        ∫ r in s..s_N, |∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
          Z' ((N : ℝ) ^ 2 * r) x om ^ 2| := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  let S := DiscreteHeat.latticeBox L
  let G : ℝ → ℝ := fun r ↦ ∑ x ∈ S, Z' ((N : ℝ) ^ 2 * r) x om ^ 2
  have hS_trunc : ∀ x : ℤ, x ∉ S → φ ((x : ℝ) / (N : ℝ)) = 0 :=
    fun x hx ↦ phi_eq_zero_of_notMem_box (zero_le_one.trans hK₀) hout hN hx
  have hG_cad : IsCadlag (fun r : Icc s s_N ↦ G r.1) :=
    isCadlag_restrict_Icc (Icc_subset_Icc hs.1 hsN.2) G (isCadlag_finset_sum _ fun x _ ↦ by
      have hc := isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl (Z' · x om) (hU.Z'_cad om x)
      have hsq : (fun r : Icc (0 : ℝ) T ↦ Z' ((N : ℝ) ^ 2 * r.1) x om ^ 2) =
          (fun r ↦ Z' ((N : ℝ) ^ 2 * r.1) x om) * (fun r ↦ Z' ((N : ℝ) ^ 2 * r.1) x om) :=
        funext fun _ ↦ sq _
      rw [hsq]; exact hc.mul hc)
  have heq_G : (∫ r in s..s_N, |G r|) = ∫ r in s..s_N, G r :=
    intervalIntegral.integral_congr fun r _ ↦
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [heq_G]
  have hii_G : IntervalIntegrable G volume s s_N :=
    DiscreteHeat.intervalIntegrable_of_isCadlag hG_cad ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  have hii_diag : IntervalIntegrable (fun r ↦ (N : ℝ)⁻¹ * ∑ x ∈ S,
      φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2) volume s s_N := by
    have hcad_d : IsCadlag (fun r : Icc s s_N ↦ (N : ℝ)⁻¹ * ∑ x ∈ S,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r.1) x om ^ 2) :=
      isCadlag_const_mul _ (isCadlag_finset_sum _ fun x _ ↦ isCadlag_const_mul _ (by
        have hc := isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl (Z' · x om) (hU.Z'_cad om x)
        have hsq : (fun r : Icc (0 : ℝ) T ↦ Z' ((N : ℝ) ^ 2 * r.1) x om ^ 2) =
            (fun r ↦ Z' ((N : ℝ) ^ 2 * r.1) x om) *
              (fun r ↦ Z' ((N : ℝ) ^ 2 * r.1) x om) := funext fun _ ↦ sq _
        exact isCadlag_restrict_Icc (Icc_subset_Icc hs.1 hsN.2)
          (fun r ↦ Z' ((N : ℝ) ^ 2 * r) x om ^ 2) (by rw [hsq]; exact hc.mul hc)))
    exact DiscreteHeat.intervalIntegrable_of_isCadlag hcad_d ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  have hii_E : IntervalIntegrable (fun r ↦
      microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)) volume s s_N := by
    have hN0 : N ≠ 0 := by omega
    have heq_e : (fun r ↦ microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)) =
        ∑ x ∈ S, ∑ y ∈ S, fun r ↦
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om := by
      ext r; simp only [Finset.sum_apply]; rw [microscopicCovErrorPairing_def]
      simp only [hN0, ↓reduceIte]
      calc ∑' p : ℤ × ℤ, φ ((p.1 : ℝ) / (N : ℝ)) * φ ((p.2 : ℝ) / (N : ℝ)) *
            E' ((N : ℝ) ^ 2 * r) p.1 p.2 om
          = ∑ p ∈ S ×ˢ S, φ ((p.1 : ℝ) / (N : ℝ)) * φ ((p.2 : ℝ) / (N : ℝ)) *
              E' ((N : ℝ) ^ 2 * r) p.1 p.2 om :=
            tsum_eq_sum fun p hp ↦ by
              rw [Finset.mem_product, not_and_or] at hp
              rcases hp with hx | hy
              · rw [hS_trunc p.1 hx, zero_mul, zero_mul]
              · rw [hS_trunc p.2 hy, mul_zero, zero_mul]
        _ = _ := Finset.sum_product' S S (fun x y ↦
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om)
    have hsN_N : (N : ℝ) ^ 2 * s ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) hs.1, mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)⟩
    have htN_N : (N : ℝ) ^ 2 * s_N ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) hsN.1, mul_le_mul_of_nonneg_left hsN.2 (sq_nonneg _)⟩
    have h_est : ∀ x y : ℤ, IntervalIntegrable (fun u ↦ E' u x y om) volume
        ((N : ℝ) ^ 2 * s) ((N : ℝ) ^ 2 * s_N) := fun x y ↦ by
      have hic := (hU.cov_int om x y _ hsN_N).symm.trans (hU.cov_int om x y _ htN_N)
      by_cases hxy : x = y
      · subst hxy
        have hcad_z2 : IsCadlag (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z' u.1 x om ^ 2) := by
          have heq : (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z' u.1 x om ^ 2) =
              (fun u ↦ Z' u.1 x om) * fun u ↦ Z' u.1 x om := funext fun _ ↦ sq _
          rw [heq]; exact (hU.Z'_cad om x).mul (hU.Z'_cad om x)
        have hid := (DiscreteHeat.intervalIntegrable_of_isCadlag
          (f := fun u ↦ Z' u x om ^ 2) hcad_z2 hsN_N htN_N).const_mul (lam ^ 2 * (N : ℝ)⁻¹)
        have heqd : (fun u ↦ E' u x x om) = fun u ↦
            microscopicCovDensity lam N Z' E' u x x om -
              lam ^ 2 * (N : ℝ)⁻¹ * Z' u x om ^ 2 := by
          ext u; simp [microscopicCovDensity_def]
        rw [heqd]; exact hic.sub hid
      · have heqd : (fun u ↦ E' u x y om) = fun u ↦
            microscopicCovDensity lam N Z' E' u x y om := by
          ext u; simp [microscopicCovDensity_def, hxy]
        rw [heqd]; exact hic
    rw [heq_e]
    exact IntervalIntegrable.sum _ fun x _ ↦ IntervalIntegrable.sum _ fun y _ ↦ by
      have hc := (h_est x y).comp_mul_left (c := (N : ℝ) ^ 2)
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_pos.ne'),
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_pos.ne')] at hc
      exact hc.const_mul _
  have hdiag_pt : ∀ r ∈ Icc s s_N, |(N : ℝ)⁻¹ * ∑ x ∈ S,
      φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2| ≤
      C₀ ^ 2 * (N : ℝ)⁻¹ * G r := fun r _ ↦ by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
    rw [mul_comm (C₀ ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    have hφ2 : φ ((x : ℝ) / (N : ℝ)) ^ 2 ≤ C₀ ^ 2 := by
      rw [← sq_abs (φ _)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd _) 2
    exact mul_le_mul_of_nonneg_right hφ2 (sq_nonneg _)
  have hE_pt : ∀ r ∈ Icc s s_N,
      |microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)| ≤
      C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (N : ℝ)⁻¹ * G r := fun r hr ↦
    microscopicCovErrorPairing_abs_le hCE hN hU hC₀ hbd hK₀ hout
      ⟨mul_nonneg (sq_nonneg _) (hs.1.trans hr.1),
        mul_le_mul_of_nonneg_left (hr.2.trans hsN.2) (sq_nonneg _)⟩ om
  have h1 : |lam ^ 2 * ∫ r in s..s_N, (N : ℝ)⁻¹ * ∑ x ∈ S,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2| ≤
      lam ^ 2 * C₀ ^ 2 * (N : ℝ)⁻¹ * ∫ r in s..s_N, G r := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg lam)]
    calc lam ^ 2 * |∫ r in s..s_N, _|
        ≤ lam ^ 2 * ∫ r in s..s_N, |_| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hle)
            (sq_nonneg lam)
      _ ≤ lam ^ 2 * ∫ r in s..s_N, (C₀ ^ 2 * (N : ℝ)⁻¹ * G r) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on hle hii_diag.abs (hii_G.const_mul _) hdiag_pt)
            (sq_nonneg lam)
      _ = lam ^ 2 * C₀ ^ 2 * (N : ℝ)⁻¹ * ∫ r in s..s_N, G r := by
          rw [intervalIntegral.integral_const_mul]; ring
  have h2 : |∫ r in s..s_N, microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)| ≤
      C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (N : ℝ)⁻¹ * ∫ r in s..s_N, G r :=
    (intervalIntegral.abs_integral_le_integral_abs hle).trans
      ((intervalIntegral.integral_mono_on hle hii_E.abs (hii_G.const_mul _) hE_pt).trans_eq
        (intervalIntegral.integral_const_mul _ _))
  rw [rescaledCovIntegralBox_sub_eq hN hU hK₀ hout hs hsN om]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

lemma tendsto_rescaledQuadBox_gridCeil_sub_L1
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCE : 0 ≤ C_E)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (hout : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    Tendsto (fun N : ℕ ↦ ∫ om,
      |(rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) (gridCeilTime T N s) om ^ 2 -
          rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) (gridCeilTime T N s) om) -
        (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) s om ^ 2 -
          rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) s om)| ∂P N) atTop (𝓝 0) := by
  obtain ⟨_, C₀, _, _, _, _, hC₀, _, _, _, _, _, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  obtain ⟨C_val, _, _, hCval, _, _, hZ'_L2⟩ :=
    near_Z'_L2_bounds hα hT hSemi hMom hInit Good Z' D' E' hU_ev hK₀
  obtain ⟨M_disc, hMdisc_nn, hMdisc_ev⟩ :=
    rescaledHeatMartBox_L2_le hα hT hSemi hMom hInit hCD Good Z' D' E' hU_ev hφ hsupp hK₀ hout
  have hm_tend := tendsto_rescaledHeatMartBox_gridCeil_sub_L2 hα hT hSemi hMom hInit hCD
    Good Z' D' E' hU_ev hφ hsupp hK₀ hout hs
  let d_m : ℕ → ℝ := fun N ↦ ∫ om,
    (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) (gridCeilTime T N s) om -
      rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) s om) ^ 2 ∂P N
  let M_cov : ℝ := (lam ^ 2 * C₀ ^ 2 + C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2) * (2 * K₀ + 7) * C_val
  have h_ev : ∀ᶠ N : ℕ in atTop, ∫ om,
      |(rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) (gridCeilTime T N s) om ^ 2 -
          rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) (gridCeilTime T N s) om) -
        (rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) s om ^ 2 -
          rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) s om)| ∂P N ≤
      Real.sqrt (d_m N) * Real.sqrt (4 * M_disc) + M_cov * (T / (N : ℝ) ^ 3) := by
    filter_upwards [hU_ev, hZ'_L2, hMdisc_ev] with N ⟨hN, hU⟩ ⟨_, h_val, _, _⟩ hMd
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    let S := DiscreteHeat.latticeBox L
    let s_N : ℝ := gridCeilTime T N s
    have hsN : s_N ∈ Icc (0 : ℝ) T := gridCeilTime_mem_Icc hT N hs.2
    have hle : s ≤ s_N := le_gridCeilTime hT N
    have hdt := gridCeilTime_sub_le hT hN hs.1
    let M1 := rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) s_N
    let M0 := rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) s
    let A1 := rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) s_N
    let A0 := rescaledCovIntegralBox lam N φ K₀ (Z' N) (E' N) s
    have hm_M1 := (rescaledHeatMartBox_memLp_and_martingale hU φ K₀).1 s_N hsN
    have hm_M0 := (rescaledHeatMartBox_memLp_and_martingale hU φ K₀).1 s hs
    have hdiff2 : Integrable (fun om ↦ |M1 om - M0 om| ^ 2) (P N) := by
      simpa only [Pi.sub_apply, sq_abs] using (hm_M1.sub hm_M0).integrable_sq
    have hsum2 : Integrable (fun om ↦ |M1 om + M0 om| ^ 2) (P N) ∧
        ∫ om, |M1 om + M0 om| ^ 2 ∂P N ≤ 4 * M_disc := by
      have hi : Integrable (fun om ↦ |M1 om + M0 om| ^ 2) (P N) := by
        simpa only [Pi.add_apply, sq_abs] using (hm_M1.add hm_M0).integrable_sq
      have hpt : ∀ om, |M1 om + M0 om| ^ 2 ≤ 2 * M1 om ^ 2 + 2 * M0 om ^ 2 := fun om ↦ by
        rw [sq_abs]; linarith [sq_nonneg (M1 om - M0 om)]
      have hi_add : Integrable (fun om ↦ 2 * M1 om ^ 2 + 2 * M0 om ^ 2) (P N) :=
        ((hMd s_N hsN).1.const_mul 2).add ((hMd s hs).1.const_mul 2)
      refine ⟨hi, (integral_mono hi hi_add hpt).trans ?_⟩
      have hadd := integral_add ((hMd s_N hsN).1.const_mul 2) ((hMd s hs).1.const_mul 2)
      simp only [integral_const_mul] at hadd
      exact hadd.le.trans (by linarith [(hMd s_N hsN).2, (hMd s hs).2])
    have hM_mul : Integrable (fun om ↦ |(M1 om - M0 om) * (M1 om + M0 om)|) (P N) ∧
        ∫ om, |(M1 om - M0 om) * (M1 om + M0 om)| ∂P N ≤
          Real.sqrt (d_m N) * Real.sqrt (4 * M_disc) := by
      have hlp_d : MemLp (fun om ↦ |M1 om - M0 om|) (ENNReal.ofReal 2) (P N) := by
        rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
        exact (memLp_two_iff_integrable_sq
          (continuous_abs.comp_aestronglyMeasurable
            (hm_M1.sub hm_M0).aestronglyMeasurable)).mpr hdiff2
      have hlp_s : MemLp (fun om ↦ |M1 om + M0 om|) (ENNReal.ofReal 2) (P N) := by
        rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
        exact (memLp_two_iff_integrable_sq
          (continuous_abs.comp_aestronglyMeasurable
            (hm_M1.add hm_M0).aestronglyMeasurable)).mpr hsum2.1
      have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ abs_nonneg _) hlp_d hlp_s
      simp only [← abs_mul, Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
      refine ⟨((hm_M1.sub hm_M0).integrable_mul (hm_M1.add hm_M0)).abs, hh.trans ?_⟩
      have hd_eq : ∫ om, |M1 om - M0 om| ^ 2 ∂P N = d_m N :=
        integral_congr_ae (.of_forall fun _ ↦ sq_abs _)
      rw [hd_eq]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum2.2) (Real.sqrt_nonneg _)
    let G : ℝ → Ω N → ℝ := fun r om ↦ ∑ x ∈ S, Z' N ((N : ℝ) ^ 2 * r) x om ^ 2
    have hG_cad : ∀ om, IsCadlag (fun r : Icc s s_N ↦ G r.1 om) := fun om ↦
      isCadlag_restrict_Icc (Icc_subset_Icc hs.1 hsN.2) (G · om) (isCadlag_finset_sum _ fun x _ ↦
        by
          have hc := isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl (Z' N · x om)
            (hU.Z'_cad om x)
          have hsq : (fun r : Icc (0 : ℝ) T ↦ Z' N ((N : ℝ) ^ 2 * r.1) x om ^ 2) =
              (fun r ↦ Z' N ((N : ℝ) ^ 2 * r.1) x om) *
                (fun r ↦ Z' N ((N : ℝ) ^ 2 * r.1) x om) := funext fun _ ↦ sq _
          rw [hsq]
          exact hc.mul hc)
    have hincl : Measurable (fun p : Icc s s_N × Ω N ↦
        ((⟨p.1.1, ⟨hs.1.trans p.1.2.1, p.1.2.2.trans hsN.2⟩⟩ : Icc 0 T), p.2)) :=
      Measurable.prodMk (Measurable.subtype_mk (measurable_subtype_coe.comp measurable_fst))
        measurable_snd
    have hG_m : Measurable (fun p : Icc s s_N × Ω N ↦ G p.1.1 p.2) :=
      (measurable_Z'_box_sq_sum hT.le hN hU K₀).comp hincl
    have hG1 : ∀ r ∈ Icc s s_N, Integrable (fun om ↦ |G r om| ^ 1) (P N) ∧
        ∫ om, |G r om| ^ 1 ∂P N ≤ (2 * K₀ + 7) * (N : ℝ) * C_val := fun r hr ↦ by
      have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hs.1.trans hr.1, hr.2.trans hsN.2⟩
      have hi1 : ∀ x ∈ S, Integrable (fun om ↦ Z' N ((N : ℝ) ^ 2 * r) x om ^ 2) (P N) :=
        fun x hx ↦ by simpa only [sq_abs] using (h_val r hr0 x hx).1
      have hsum_i := integrable_finsetSum S hi1
      have heq1 : (fun om ↦ |G r om| ^ 1) = G r := by
        ext om; rw [pow_one, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [heq1]
      refine ⟨hsum_i, ?_⟩
      rw [integral_finsetSum S hi1]
      calc ∑ x ∈ S, ∫ om, Z' N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N
          ≤ ∑ _x ∈ S, C_val := Finset.sum_le_sum fun x hx ↦ by
            simpa only [sq_abs] using (h_val r hr0 x hx).2
        _ = (S.card : ℝ) * C_val := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * K₀ + 7) * (N : ℝ) * C_val :=
            mul_le_mul_of_nonneg_right (latticeBox_card_le hK₀ hN) hCval
    have hG_ii := measurable_and_integral_intervalIntegral_abs_pow_le (μ := P N) hle (q := 1)
      (by omega) hG_m hG_cad (fun r hr ↦ (hG1 r hr).1) (by positivity) (fun r hr ↦ (hG1 r hr).2)
    have hA_pt : ∀ om, |A1 om - A0 om| ≤
        (lam ^ 2 * C₀ ^ 2 + C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2) * (N : ℝ)⁻¹ *
          ∫ r in s..s_N, |G r om| := fun om ↦
      rescaledCovIntegralBox_sub_abs_le hCE hN hU hC₀ (fun z ↦ (hbd z).1) hK₀ hout hs hsN hle om
    have hdiff_pt : ∀ om, |(M1 om ^ 2 - A1 om) - (M0 om ^ 2 - A0 om)| ≤
        |(M1 om - M0 om) * (M1 om + M0 om)| +
          (lam ^ 2 * C₀ ^ 2 + C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2) * (N : ℝ)⁻¹ *
            (∫ r in s..s_N, |G r om|) := fun om ↦ by
      have hid : (M1 om ^ 2 - A1 om) - (M0 om ^ 2 - A0 om) =
          (M1 om - M0 om) * (M1 om + M0 om) - (A1 om - A0 om) := by ring
      rw [hid]; exact (abs_sub _ _).trans (add_le_add le_rfl (hA_pt om))
    have hm_A1 : AEMeasurable A1 (P N) :=
      ((hm_M1.aestronglyMeasurable.aemeasurable.pow_const 2).sub
        ((rescaledQuadBox_isAeMartingaleOn hU φ K₀).1 s_N hsN).aemeasurable).congr
        (.of_forall fun om ↦ by simp [A1])
    have hm_A0 : AEMeasurable A0 (P N) :=
      ((hm_M0.aestronglyMeasurable.aemeasurable.pow_const 2).sub
        ((rescaledQuadBox_isAeMartingaleOn hU φ K₀).1 s hs).aemeasurable).congr
        (.of_forall fun om ↦ by simp [A0])
    have hm_lhs : AEMeasurable
        (fun om ↦ |(M1 om ^ 2 - A1 om) - (M0 om ^ 2 - A0 om)|) (P N) :=
      continuous_abs.measurable.comp_aemeasurable
        (((hm_M1.aestronglyMeasurable.aemeasurable.pow_const 2).sub hm_A1).sub
          ((hm_M0.aestronglyMeasurable.aemeasurable.pow_const 2).sub hm_A0))
    have hG1_int : Integrable (fun om ↦ ∫ r in s..s_N, |G r om|) (P N) := by
      simpa only [pow_one] using hG_ii.2.1
    have hG1_bd : ∫ om, (∫ r in s..s_N, |G r om|) ∂P N ≤
        (s_N - s) * ((2 * K₀ + 7) * (N : ℝ) * C_val) := by
      have h2 := hG_ii.2.2; norm_num at h2; exact h2
    let cA : ℝ := (lam ^ 2 * C₀ ^ 2 + C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2) * (N : ℝ)⁻¹
    have hiM : Integrable (fun om ↦ |(M1 om - M0 om) * (M1 om + M0 om)|) (P N) := hM_mul.1
    have hmaj : Integrable (fun om ↦
        |(M1 om - M0 om) * (M1 om + M0 om)| + cA * (∫ r in s..s_N, |G r om|)) (P N) :=
      hiM.add (hG1_int.const_mul cA)
    have hint : Integrable (fun om ↦ |(M1 om ^ 2 - A1 om) - (M0 om ^ 2 - A0 om)|) (P N) :=
      hmaj.mono' hm_lhs.aestronglyMeasurable (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hdiff_pt om)
    refine (integral_mono hint hmaj hdiff_pt).trans ?_
    rw [integral_add hiM (hG1_int.const_mul cA), integral_const_mul]
    have hA_bd : cA * ∫ om, (∫ r in s..s_N, |G r om|) ∂P N ≤ M_cov * (T / (N : ℝ) ^ 3) :=
      calc cA * ∫ om, (∫ r in s..s_N, |G r om|) ∂P N
          ≤ cA * ((s_N - s) * ((2 * K₀ + 7) * (N : ℝ) * C_val)) :=
            mul_le_mul_of_nonneg_left hG1_bd (by dsimp only [cA]; positivity)
        _ = M_cov * (s_N - s) := by
            dsimp only [cA, M_cov]
            calc (lam ^ 2 * C₀ ^ 2 + C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2) * (N : ℝ)⁻¹ *
                  ((s_N - s) * ((2 * K₀ + 7) * (N : ℝ) * C_val))
                = (lam ^ 2 * C₀ ^ 2 + C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2) * (2 * K₀ + 7) *
                    C_val * (s_N - s) * ((N : ℝ)⁻¹ * (N : ℝ)) := by ring
              _ = _ := by rw [inv_mul_cancel₀ hN_pos.ne', mul_one]
        _ ≤ M_cov * (T / (N : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hdt (by dsimp only [M_cov]; positivity)
    exact add_le_add hM_mul.2 hA_bd
  have hrhs_tend : Tendsto (fun N : ℕ ↦
      Real.sqrt (d_m N) * Real.sqrt (4 * M_disc) + M_cov * (T / (N : ℝ) ^ 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ Real.sqrt (d_m N)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hm_tend.sqrt
    have h2 : Tendsto (fun N : ℕ ↦ T / (N : ℝ) ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by omega : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have h12 := (h1.mul_const (Real.sqrt (4 * M_disc))).add (h2.const_mul M_cov)
    rwa [zero_mul, mul_zero, add_zero] at h12
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    h_ev hrhs_tend

end DiscreteGridCeilProximity

/-- `gridCeilIdx` equals $0$ at initial time $s = 0$. -/
@[simp] lemma gridCeilIdx_zero (T : ℝ) (N : ℕ) : gridCeilIdx T N 0 = 0 := by
  simp [gridCeilIdx]

/-- `gridCeilTime` equals $0$ at initial time $s = 0$. -/
@[simp] lemma gridCeilTime_zero (T : ℝ) (N : ℕ) : gridCeilTime T N 0 = 0 := by
  simp [gridCeilTime, timeGridPt_def]

end ProbabilityTheory.MicroscopicLimit
