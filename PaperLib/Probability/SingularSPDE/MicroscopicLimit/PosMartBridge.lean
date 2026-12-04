module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NearLimitSol
public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.PosSpaceTime

/-!
# Positive-Time Narrow-Wedge Martingale Bridge

Provides `posStartTime`, `gridPosCeilTime`, `patchedNarrowTimeInterpUpgraded`, `coordPosFiltration`
measurability of `shePosLinearMartingale` and `shePosQuadMartingale`, uniform `L^2`/`L^4` moments of
`patchedNarrowTimeInterp` on `[ε, T]`, and upgraded space-time / error-vanishing estimates on
`[ε / 2, T]`.
-/

@[expose] public section

open Filter MeasureTheory Set Real PaperLib.ProbabilityTheory.MicroscopicLimit
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section PosGridCeilHelpers

/-- Positive starting time `T / (N + 2)` of the narrow-wedge grid. -/
noncomputable def posStartTime (T : ℝ) (N : ℕ) : ℝ := T / ((N : ℝ) + 2)

lemma posStartTime_pos {T : ℝ} (hT : 0 < T) (N : ℕ) : 0 < posStartTime T N :=
  div_pos hT (by positivity)

lemma posStartTime_lt {T : ℝ} (hT : 0 < T) (N : ℕ) : posStartTime T N < T :=
  div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) N])

lemma posStartTime_le_half {T ε : ℝ} (_hT : 0 < T) (hε : 0 < ε) {N : ℕ}
    (hN : 2 * T / ε ≤ (N : ℝ)) : posStartTime T N ≤ ε / 2 := by
  have h1 : 2 * T ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp hN
  have h2 : T ≤ (ε / 2) * ((N : ℝ) + 2) := by linarith
  exact (div_le_iff₀ (by positivity)).mpr h2

lemma posTimeStep_le_half {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) {N : ℕ}
    (hN : 2 * T / ε ≤ (N : ℝ)) :
    (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ ε / 2 := by
  have h1 : T ≤ (ε / 2) * (N : ℝ) := by linarith [(div_le_iff₀ hε).mp hN]
  have hN_le : (N : ℝ) ≤ ((N ^ 3 + 1 : ℕ) : ℝ) := by
    have : N ≤ N ^ 3 + 1 := by
      rcases eq_or_ne N 0 with rfl | hne
      · omega
      · have := Nat.le_self_pow (by omega : 3 ≠ 0) N; omega
    exact_mod_cast this
  rw [div_le_iff₀ (by positivity)]
  calc T - posStartTime T N ≤ T := by linarith [posStartTime_pos hT N]
    _ ≤ (ε / 2) * (N : ℝ) := h1
    _ ≤ (ε / 2) * ((N ^ 3 + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hN_le (by positivity)

/-- Smallest time-grid index on the uniform `N^3 + 1` mesh of `[posStartTime T N, T]` with
grid time `≥ s`. -/
noncomputable def gridPosCeilIdx (T : ℝ) (N : ℕ) (s : ℝ) : ℕ :=
  Nat.ceil (((s - posStartTime T N) / (T - posStartTime T N)) * ((N ^ 3 + 1 : ℕ) : ℝ))

/-- Grid time corresponding to `gridPosCeilIdx T N s`. -/
noncomputable def gridPosCeilTime (T : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  timeGridPt (posStartTime T N) T (N ^ 3 + 1) (gridPosCeilIdx T N s)

lemma gridPosCeilIdx_le {T s : ℝ} (hT : 0 < T) (N : ℕ) (hs : s ≤ T) :
    gridPosCeilIdx T N s ≤ N ^ 3 + 1 := by
  dsimp only [gridPosCeilIdx]
  refine Nat.ceil_le.mpr ?_
  have hden : 0 < T - posStartTime T N := sub_pos.mpr (posStartTime_lt hT N)
  have hdiv : (s - posStartTime T N) / (T - posStartTime T N) ≤ 1 :=
    (div_le_one hden).mpr (by linarith)
  nlinarith [Nat.cast_nonneg (α := ℝ) (N ^ 3 + 1)]

lemma gridPosCeilTime_mem_Icc {T s : ℝ} (hT : 0 < T) (N : ℕ) (hs : s ≤ T) :
    gridPosCeilTime T N s ∈ Icc (posStartTime T N) T :=
  timeGridPt_mem_Icc (posStartTime_lt hT N).le (by omega) (gridPosCeilIdx_le hT N hs)

lemma le_gridPosCeilTime {T s : ℝ} (hT : 0 < T) (N : ℕ) :
    s ≤ gridPosCeilTime T N s := by
  have hden : 0 < T - posStartTime T N := sub_pos.mpr (posStartTime_lt hT N)
  have hM : (0 : ℝ) < ((N ^ 3 + 1 : ℕ) : ℝ) := by positivity
  have hceil : ((s - posStartTime T N) / (T - posStartTime T N)) * ((N ^ 3 + 1 : ℕ) : ℝ) ≤
      (gridPosCeilIdx T N s : ℝ) := Nat.le_ceil _
  dsimp only [gridPosCeilTime]
  rw [timeGridPt_def]
  have hmul := mul_le_mul_of_nonneg_right hceil (div_nonneg hden.le hM.le)
  have heq : ((s - posStartTime T N) / (T - posStartTime T N)) * ((N ^ 3 + 1 : ℕ) : ℝ) *
      ((T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ)) = s - posStartTime T N := by
    field_simp [hden.ne', hM.ne']
  linarith

lemma gridPosCeilTime_sub_le {T s : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    (hs0 : posStartTime T N ≤ s) :
    gridPosCeilTime T N s - s ≤ T / ((N : ℝ) ^ 3) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hden : 0 < T - posStartTime T N := sub_pos.mpr (posStartTime_lt hT N)
  have hM_pos : (0 : ℝ) < ((N ^ 3 + 1 : ℕ) : ℝ) := by positivity
  have hceil_lt : (gridPosCeilIdx T N s : ℝ) <
      ((s - posStartTime T N) / (T - posStartTime T N)) * ((N ^ 3 + 1 : ℕ) : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (div_nonneg (sub_nonneg.mpr hs0) hden.le) hM_pos.le)
  have hgrid_lt : gridPosCeilTime T N s <
      s + (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) := by
    dsimp only [gridPosCeilTime]
    rw [timeGridPt_def]
    have hmul := mul_lt_mul_of_pos_right hceil_lt (div_pos hden hM_pos)
    have heq : (((s - posStartTime T N) / (T - posStartTime T N)) *
        ((N ^ 3 + 1 : ℕ) : ℝ) + 1) *
        ((T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ)) =
        (s - posStartTime T N) + (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) := by
      field_simp [hden.ne', hM_pos.ne']
    linarith
  have hstep : (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ T / ((N : ℝ) ^ 3) := by
    calc (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ)
        ≤ T / ((N ^ 3 + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [posStartTime_pos hT N]) hM_pos.le
      _ ≤ T / ((N : ℝ) ^ 3) := by
          refine div_le_div_of_nonneg_left hT.le (pow_pos hN_pos 3) ?_
          push_cast; linarith
  linarith

private lemma hatWeight_pos_eq_zero_of_ge_one {a b : ℝ} (hab : a < b) {M k : ℕ} (hM : 1 ≤ M)
    {t : ℝ} (ht : (b - a) / (M : ℝ) ≤ |t - timeGridPt a b M k|) :
    hatWeight a b M k t = 0 := by
  have hh_pos : 0 < (b - a) / (M : ℝ) :=
    div_pos (sub_pos.mpr hab) (by exact_mod_cast (by omega : 0 < M))
  rw [hatWeight_def]
  have h1 : 1 ≤ |t - timeGridPt a b M k| / ((b - a) / (M : ℝ)) := (one_le_div hh_pos).mpr ht
  exact max_eq_left (by linarith)

lemma hatWeight_eq_zero_of_gridPosCeilIdx_lt {T : ℝ} (hT : 0 < T) (N : ℕ) {s r : ℝ}
    (hrs : r ≤ s) {k : ℕ} (hk : gridPosCeilIdx T N s < k) :
    hatWeight (posStartTime T N) T (N ^ 3 + 1) k r = 0 := by
  refine hatWeight_pos_eq_zero_of_ge_one (posStartTime_lt hT N) (by omega : 1 ≤ N ^ 3 + 1) ?_
  have hM_pos : (0 : ℝ) < ((N ^ 3 + 1 : ℕ) : ℝ) := by positivity
  have hden : 0 < T - posStartTime T N := sub_pos.mpr (posStartTime_lt hT N)
  have hh_pos : 0 < (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) := div_pos hden hM_pos
  have hk_ge : ((gridPosCeilIdx T N s : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgap : (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤
      timeGridPt (posStartTime T N) T (N ^ 3 + 1) k - gridPosCeilTime T N s := by
    dsimp only [gridPosCeilTime]
    rw [timeGridPt_sub_timeGridPt]
    nlinarith
  have hrs' : r ≤ gridPosCeilTime T N s := hrs.trans (le_gridPosCeilTime hT N)
  have hle : (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤
      timeGridPt (posStartTime T N) T (N ^ 3 + 1) k - r := by linarith
  exact hle.trans (by rw [abs_sub_comm]; exact le_abs_self _)

/-- Positive-time interpolated upgraded continuous path realization of `Z'`. -/
noncomputable def patchedNarrowTimeInterpUpgraded {Ω : Type*} {T : ℝ} (hT : 0 < T)
    (Z' : ℝ → ℤ → Ω → ℝ) (N₀ N : ℕ) (om : Ω) : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
  if N₀ ≤ N then
    piecewiseTimeInterpPos (posStartTime_pos hT N) (posStartTime_lt hT N) (N ^ 3 + 1)
      (fun k ↦ spatialLinearInterp N
        (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om))
  else 0

lemma patchedNarrowTimeInterpUpgraded_def {Ω : Type*} {T : ℝ} (hT : 0 < T)
    (Z' : ℝ → ℤ → Ω → ℝ) (N₀ N : ℕ) (om : Ω) :
    patchedNarrowTimeInterpUpgraded hT Z' N₀ N om =
      if N₀ ≤ N then
        piecewiseTimeInterpPos (posStartTime_pos hT N) (posStartTime_lt hT N) (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om))
      else 0 := rfl

@[simp]
lemma patchedNarrowTimeInterpUpgraded_of_not_le {Ω : Type*} {T : ℝ} (hT : 0 < T)
    (Z' : ℝ → ℤ → Ω → ℝ) {N₀ N : ℕ} (hN : ¬ N₀ ≤ N) (om : Ω) :
    patchedNarrowTimeInterpUpgraded hT Z' N₀ N om = 0 := by
  rw [patchedNarrowTimeInterpUpgraded_def, ite_eq_right hN]

lemma patchedNarrowTimeInterpUpgraded_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (Z_seq : ℕ → ℝ → ℤ → Ω → ℝ) (hZN : Z_seq N = Z) (N₀ : ℕ) :
    patchedNarrowTimeInterpUpgraded hT Z' N₀ N =ᵐ[μ] patchedNarrowTimeInterp hT Z_seq N₀ N := by
  have hgood : ∀ᵐ om ∂μ, om ∈ Good := mem_ae_iff.mpr hU.good_null
  filter_upwards [hgood] with om hom
  rw [patchedNarrowTimeInterpUpgraded_def, patchedNarrowTimeInterp_def]
  split_ifs with hN
  · congr 1; funext k; congr 1; funext x; rw [hZN]; exact hU.Z'_eq _ x om hom
  · rfl

lemma measurable_patchedNarrowTimeInterp_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (N₀ : ℕ) :
    Measurable (patchedNarrowTimeInterpUpgraded hT Z' N₀ N) := by
  by_cases hN : N₀ ≤ N
  · refine ContinuousMap.measurable_iff_eval.mpr fun t ↦
      ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_
    have haN_pos := posStartTime_pos hT N
    have haN_lt := posStartTime_lt hT N
    have heq : (fun om ↦ patchedNarrowTimeInterpUpgraded hT Z' N₀ N om t x) = fun om ↦
        piecewiseTimeInterp (posStartTime T N) T (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om))
          ⟨max (posStartTime T N) t.1, le_max_left _ _, max_le haN_lt.le t.2.2⟩ x := by
      ext om
      rw [patchedNarrowTimeInterpUpgraded_def, ite_eq_left hN, piecewiseTimeInterpPos_def]
      rfl
    rw [heq]
    simp_rw [piecewiseTimeInterp_apply]
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.const_mul ?_ _
    by_cases hN0 : N = 0
    · subst hN0; simp [measurable_const]
    · simp_rw [spatialLinearInterp_apply_of_ne_zero hN0]
      have htk : (N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1 ∈
          Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := by
        have ht := timeGridPt_mem_Icc haN_lt.le (by omega : 1 ≤ N ^ 3 + 1)
          (Nat.le_of_lt_succ k.2)
        exact ⟨mul_nonneg (sq_nonneg _) (haN_pos.le.trans ht.1),
          mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
      let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
      have hZm : ∀ z : ℤ, Measurable
          (fun om ↦ Z' ((N : ℝ) ^ 2 *
            timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) z om) := fun z ↦
        (hU.Z'_sm _ htk z).measurable.mono (𝒢.le _) le_rfl
      exact ((hZm _).const_mul _).add ((hZm _).const_mul _)
  · have h_eq : patchedNarrowTimeInterpUpgraded hT Z' N₀ N = fun _ ↦ 0 :=
      funext fun om ↦ by rw [patchedNarrowTimeInterpUpgraded_def, ite_eq_right hN]
    rw [h_eq]; exact measurable_const

lemma measurable_patchedNarrowTimeInterpUpgraded_eval
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (N₀ : ℕ) {s : ℝ} (hs0 : posStartTime T N ≤ s) (_hs : s ≤ T)
    (r : Ioc (0 : ℝ) T) (hrs : r.1 ≤ s) (x : ℝ) :
    let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
    Measurable[rescaledFiltration N 𝒢 (gridPosCeilTime T N s)]
      (fun om ↦ patchedNarrowTimeInterpUpgraded hT Z' N₀ N om r x) := by
  intro 𝒢
  by_cases hN : N₀ ≤ N
  · have haN_pos := posStartTime_pos hT N
    have haN_lt := posStartTime_lt hT N
    let r' : ℝ := max (posStartTime T N) r.1
    have hr'_le : r' ≤ s := max_le hs0 hrs
    have heq : (fun om ↦ patchedNarrowTimeInterpUpgraded hT Z' N₀ N om r x) =
        fun om ↦ ∑ k : Fin ((N ^ 3 + 1) + 1),
          if k.1 ≤ gridPosCeilIdx T N s then
            hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1 r' *
              spatialLinearInterp N
                (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om) x
          else 0 := by
      ext om
      rw [patchedNarrowTimeInterpUpgraded_def, ite_eq_left hN, piecewiseTimeInterpPos_def]
      change piecewiseTimeInterp (posStartTime T N) T (N ^ 3 + 1)
        (fun k ↦ spatialLinearInterp N
          (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om))
        ⟨r', le_max_left _ _, max_le haN_lt.le r.2.2⟩ x = _
      rw [piecewiseTimeInterp_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · rw [hatWeight_eq_zero_of_gridPosCeilIdx_lt hT N hr'_le (not_le.mp hk), zero_mul]
    rw [heq]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    split_ifs with hk
    · refine Measurable.const_mul ?_ _
      by_cases hN0 : N = 0
      · subst hN0; simp [measurable_const]
      · simp_rw [spatialLinearInterp_apply_of_ne_zero hN0]
        have htk : (N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1 ∈
            Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := by
          have ht := timeGridPt_mem_Icc haN_lt.le (by omega : 1 ≤ N ^ 3 + 1)
            (Nat.le_of_lt_succ k.2)
          exact ⟨mul_nonneg (sq_nonneg _) (haN_pos.le.trans ht.1),
            mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
        have htk_le : timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1 ≤
            gridPosCeilTime T N s :=
          timeGridPt_mono haN_lt.le (N ^ 3 + 1) hk
        have hZm : ∀ z : ℤ,
            Measurable[rescaledFiltration N 𝒢 (gridPosCeilTime T N s)]
              (fun om ↦ Z' ((N : ℝ) ^ 2 *
                timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) z om) := fun z ↦
          (hU.Z'_sm _ htk z).measurable.mono
            (𝒢.mono (mul_le_mul_of_nonneg_left htk_le (sq_nonneg _))) le_rfl
        exact ((hZm _).const_mul _).add ((hZm _).const_mul _)
    · exact measurable_const
  · have heq : (fun om ↦ patchedNarrowTimeInterpUpgraded hT Z' N₀ N om r x) = fun _ ↦ 0 := by
      ext om; rw [patchedNarrowTimeInterpUpgraded_def, ite_eq_right hN]; rfl
    rw [heq]; exact measurable_const

end PosGridCeilHelpers

section PosCoordAdapted

private noncomputable def clampPos {T : ℝ} (t : ℝ) (ht : 0 < t) :
    C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun f ↦
  f.comp ⟨fun s ↦ ⟨min s.1 t, lt_min s.2.1 ht, min_le_of_left_le s.2.2⟩,
    (continuous_subtype_val.min continuous_const).subtype_mk _⟩

private lemma measurable_of_eval_coordPos {T : ℝ} {X Y : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    [RegularSpace Y]
    {t : ℝ} {g : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → C(X, Y)}
    (hg : ∀ x : X, Measurable[coordPosFiltration T t] (fun f ↦ g f x)) :
    Measurable[coordPosFiltration T t] g :=
  (@ContinuousMap.measurable_iff_eval X Y _ _ _ _ _ _ _ _
    (C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (coordPosFiltration T t) g).mpr hg

private lemma measurable_clampPos {T t : ℝ} (ht : 0 < t) :
    Measurable[coordPosFiltration T t] (clampPos (T := T) t ht) := by
  refine measurable_of_eval_coordPos fun s ↦ ?_
  refine measurable_of_eval_coordPos fun x ↦ ?_
  let s' : Ioc (0 : ℝ) T := ⟨min s.1 t, lt_min s.2.1 ht, min_le_of_left_le s.2.2⟩
  have hle : s'.1 ≤ t := min_le_right _ _
  exact (coordPosFiltration_eval_measurable s' x).mono ((coordPosFiltration T).mono hle) le_rfl

private lemma shePosLinearMartingale_clampPos {T : ℝ} (α ε : ℝ) {φ : ℝ → ℝ}
    {t : ℝ} (h : 0 < ε ∧ ε ≤ t ∧ t ≤ T) (f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    shePosLinearMartingale α ε (id : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t
        (clampPos t (h.1.trans_le h.2.1) f) =
      shePosLinearMartingale α ε id φ t f := by
  rw [shePosLinearMartingale_of_mem α ε id φ h, shePosLinearMartingale_of_mem α ε id φ h]
  dsimp only [id_eq]
  have hpt : ∀ {r : ℝ} (hr : r ∈ Icc ε t),
      clampPos (T := T) t (h.1.trans_le h.2.1) f ⟨r, h.1.trans_le hr.1, hr.2.trans h.2.2⟩ =
        f ⟨r, h.1.trans_le hr.1, hr.2.trans h.2.2⟩ := fun hr ↦ by
    dsimp only [clampPos, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr 1; ext; exact min_eq_left hr.2
  have h1 : clampPos (T := T) t (h.1.trans_le h.2.1) f ⟨t, h.1.trans_le h.2.1, h.2.2⟩ =
      f ⟨t, h.1.trans_le h.2.1, h.2.2⟩ := hpt ⟨h.2.1, le_rfl⟩
  have h2 : clampPos (T := T) t (h.1.trans_le h.2.1) f ⟨ε, h.1, h.2.1.trans h.2.2⟩ =
      f ⟨ε, h.1, h.2.1.trans h.2.2⟩ := hpt ⟨le_rfl, h.2.1⟩
  rw [h1, h2]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le h.2.1] at hs
  have hs_ioc : s ∈ Ioc (0 : ℝ) T := ⟨h.1.trans_le hs.1, hs.2.trans h.2.2⟩
  simp_rw [dite_eq_left hs_ioc]
  rw [hpt hs]

private lemma shePosQuadMartingale_clampPos {T : ℝ} (α lam ε : ℝ) {φ : ℝ → ℝ}
    {t : ℝ} (h : 0 < ε ∧ ε ≤ t ∧ t ≤ T) (f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    shePosQuadMartingale α lam ε (id : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t
        (clampPos t (h.1.trans_le h.2.1) f) =
      shePosQuadMartingale α lam ε id φ t f := by
  rw [shePosQuadMartingale_of_mem α lam ε id φ h, shePosQuadMartingale_of_mem α lam ε id φ h,
    shePosLinearMartingale_clampPos α ε h f]
  dsimp only [id_eq]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le h.2.1] at hs
  have hs_ioc : s ∈ Ioc (0 : ℝ) T := ⟨h.1.trans_le hs.1, hs.2.trans h.2.2⟩
  simp_rw [dite_eq_left hs_ioc]
  have hpt : clampPos (T := T) t (h.1.trans_le h.2.1) f ⟨s, hs_ioc⟩ = f ⟨s, hs_ioc⟩ := by
    dsimp only [clampPos, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr 1; ext; exact min_eq_left hs.2
  simp_rw [hpt]

/-- Coordinate-filtration measurability of `shePosLinearMartingale α ε id φ t`. -/
lemma measurable_coordPosFiltration_shePosLinearMartingale {T : ℝ} (α ε : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (h : 0 < ε ∧ ε ≤ t ∧ t ≤ T) :
    Measurable[coordPosFiltration T t]
      (shePosLinearMartingale α ε (id : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t) := by
  have heq : shePosLinearMartingale α ε (id : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t =
      (shePosLinearMartingale α ε id φ t) ∘ clampPos t (h.1.trans_le h.2.1) := by
    ext f; exact (shePosLinearMartingale_clampPos α ε h f).symm
  rw [heq]
  exact (continuous_shePosLinearMartingale α ε hφ hsupp h).measurable.comp
    (measurable_clampPos (h.1.trans_le h.2.1))

/-- Coordinate-filtration measurability of `shePosQuadMartingale α lam ε id φ t`. -/
lemma measurable_coordPosFiltration_shePosQuadMartingale {T : ℝ} (α lam ε : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (h : 0 < ε ∧ ε ≤ t ∧ t ≤ T) :
    Measurable[coordPosFiltration T t]
      (shePosQuadMartingale α lam ε (id : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t) := by
  have heq : shePosQuadMartingale α lam ε (id : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t =
      (shePosQuadMartingale α lam ε id φ t) ∘ clampPos t (h.1.trans_le h.2.1) := by
    ext f; exact (shePosQuadMartingale_clampPos α lam ε h f).symm
  rw [heq]
  exact (continuous_shePosQuadMartingale α lam ε hφ hsupp h).measurable.comp
    (measurable_clampPos (h.1.trans_le h.2.1))

end PosCoordAdapted

section PosUniformMoments

/-- Uniform-in-`N` `L^{2p}` bound for `patchedNarrowTimeInterp hT Z N₀ N` on `[ε, T]`
for any `0 < ε < T` under `HasMicroscopicNarrowWedgeMomentBounds`. -/
lemma patchedNarrowTimeInterp_pow_integral_le_on_Icc {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)}
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    {ε : ℝ} (hε : 0 < ε) (_hεT : ε < T) (p : ℕ) (hp : 1 ≤ p) :
    ∃ κ C : ℝ, 0 ≤ κ ∧ 0 ≤ C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ε ≤ t.1 →
        Integrable (fun om ↦ |patchedNarrowTimeInterp hT Z N₀ N om t x| ^ (2 * p)) (P N) ∧
        ∫ om, |patchedNarrowTimeInterp hT Z N₀ N om t x| ^ (2 * p) ∂P N ≤
          C * Real.exp (2 * (p : ℝ) * κ * (|x| + 1)) := by
  obtain ⟨κ, hκ, C₀, hC₀, hMom_ev⟩ := hMom p hp
  let C : ℝ := C₀ * ((ε / 2) ^ p)⁻¹
  have hC : 0 ≤ C := mul_nonneg hC₀ (by positivity)
  refine ⟨κ, C, hκ, hC, ?_⟩
  let N_thr : ℕ := max N₀ (max 1 (Nat.ceil (2 * T / ε)))
  filter_upwards [hMom_ev, eventually_ge_atTop N_thr] with N hMN hN t x ht_ge
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_ceil : 2 * T / ε ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let aN : ℝ := posStartTime T N
  have haN_pos : 0 < aN := posStartTime_pos hT N
  have haN_lt : aN < T := posStartTime_lt hT N
  have haN_half : aN ≤ ε / 2 := posStartTime_le_half hT hε hN_ceil
  have hstep_half : (T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ ε / 2 :=
    posTimeStep_le_half hT hε hN_ceil
  have ht_ge_aN : aN ≤ t.1 := haN_half.trans (by linarith)
  let M : ℕ := N ^ 3 + 1
  have hM : 1 ≤ M := by omega
  obtain ⟨j, hj, ht_cell⟩ := exists_timeGridPt_mem_Icc haN_lt hM ⟨ht_ge_aN, t.2.2⟩
  let h : ℝ := (T - aN) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr haN_lt) (by positivity)
  let θ : ℝ := (t.1 - timeGridPt aN T M j) / h
  have ht_gap : timeGridPt aN T M (j + 1) - timeGridPt aN T M j = h := by
    rw [timeGridPt_sub_timeGridPt]; push_cast; ring
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht_cell.1) hh_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hh_pos).mpr (by linarith [ht_cell.2, ht_gap])
  have heq : (fun om ↦ patchedNarrowTimeInterp hT Z N₀ N om t x) =
      fun om ↦ (1 - θ) * spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M j) · om) x +
        θ * spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M (j + 1)) · om) x := by
    ext om
    rw [patchedNarrowTimeInterp_of_le hT Z hN₀ om]
    change (piecewiseTimeInterpPos haN_pos haN_lt M
      (fun k ↦ spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M k.1) · om)) t) x = _
    rw [piecewiseTimeInterpPos_apply_of_le haN_pos haN_lt M _ ht_ge_aN]
    exact piecewiseTimeInterp_apply_of_mem_Icc haN_lt hM _ hj ht_cell x
  have hm_grid : ∀ k : ℕ, k ≤ M → ε / 2 ≤ timeGridPt aN T M k →
      AEMeasurable (fun om ↦
        spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M k) · om) x) (P N) ∧
      Integrable (fun om ↦
        |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M k) · om) x| ^ (2 * p)) (P N) ∧
      ∫ om, |spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M k) · om) x| ^ (2 * p)
          ∂P N ≤ C * Real.exp (2 * (p : ℝ) * κ * (|x| + 1)) := fun k hk hk_ge ↦ by
    have hk_sub := timeGridPt_mem_Icc haN_lt.le hM hk
    have hk_mem : timeGridPt aN T M k ∈ Icc (0 : ℝ) T :=
      ⟨haN_pos.le.trans hk_sub.1, hk_sub.2⟩
    refine abs_spatialLinearInterp_pow_integral_le hN1 (by omega : 1 ≤ 2 * p)
      (fun z ↦ hZ_am N hN₀ _ hk_mem z) hC (by positivity) (fun z ↦ ?_) x
    have hbd := hMN (timeGridPt aN T M k) hk_mem z
    refine ⟨by simpa only [Real.norm_eq_abs] using hbd.1, ?_⟩
    have hinv_le : ((timeGridPt aN T M k + ((N : ℝ) ^ 2)⁻¹) ^ p)⁻¹ ≤ ((ε / 2) ^ p)⁻¹ := by
      have hpos1 : 0 < (timeGridPt aN T M k + ((N : ℝ) ^ 2)⁻¹) ^ p :=
        pow_pos (add_pos_of_nonneg_of_pos hk_mem.1 (inv_pos.mpr (sq_pos_of_pos hN_pos))) p
      have hpos2 : 0 < (ε / 2) ^ p := pow_pos (half_pos hε) p
      rw [inv_le_inv₀ hpos1 hpos2]
      exact pow_le_pow_left₀ (half_pos hε).le (by linarith [inv_pos.mpr (sq_pos_of_pos hN_pos)]) p
    calc ∫ om, |Z N ((N : ℝ) ^ 2 * timeGridPt aN T M k) z om| ^ (2 * p) ∂P N
        ≤ C₀ * ((timeGridPt aN T M k + ((N : ℝ) ^ 2)⁻¹) ^ p)⁻¹ *
            Real.exp (2 * (p : ℝ) * κ * |(z : ℝ)| / (N : ℝ)) := hbd.2
      _ ≤ C₀ * ((ε / 2) ^ p)⁻¹ * Real.exp (2 * (p : ℝ) * κ * |(z : ℝ)| / (N : ℝ)) := by
            gcongr
      _ = C * Real.exp (2 * (p : ℝ) * κ * |(z : ℝ)| / (N : ℝ)) := rfl
  have hj_ge : ε / 2 ≤ timeGridPt aN T M j := by linarith [ht_ge, ht_cell.2, ht_gap, hstep_half]
  have hjp1_ge : ε / 2 ≤ timeGridPt aN T M (j + 1) := by linarith [hj_ge, ht_cell.1, ht_cell.2]
  have h0 := hm_grid j (by omega) hj_ge
  have h1 := hm_grid (j + 1) (by omega) hjp1_ge
  have hm_eval : AEMeasurable (fun om ↦ patchedNarrowTimeInterp hT Z N₀ N om t x) (P N) := by
    rw [heq]; exact (h0.1.const_mul _).add (h1.1.const_mul _)
  have hpt : ∀ om : Ω N, |patchedNarrowTimeInterp hT Z N₀ N om t x| ^ (2 * p) ≤
      (1 - θ) * |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M j) · om) x| ^ (2 * p) +
        θ * |spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M (j + 1)) · om) x| ^
          (2 * p) := fun om ↦ by
    rw [congr_fun heq om]; exact abs_convex_pow_le (by omega) hθ0 hθ1 _ _
  have hmaj : Integrable (fun om ↦
      (1 - θ) * |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M j) · om) x| ^ (2 * p) +
        θ * |spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M (j + 1)) · om) x| ^
          (2 * p)) (P N) :=
    (h0.2.1.const_mul _).add (h1.2.1.const_mul _)
  have hint : Integrable (fun om ↦ |patchedNarrowTimeInterp hT Z N₀ N om t x| ^ (2 * p)) (P N) :=
    hmaj.mono'
      (((continuous_abs.measurable.comp_aemeasurable hm_eval).pow_const
        (2 * p)).aestronglyMeasurable)
      (Eventually.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) (2 * p))]
        exact hpt om)
  refine ⟨hint, ?_⟩
  calc ∫ om, |patchedNarrowTimeInterp hT Z N₀ N om t x| ^ (2 * p) ∂P N
      ≤ ∫ om, ((1 - θ) * |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M j) · om) x| ^ (2 * p) +
          θ * |spatialLinearInterp N
            (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M (j + 1)) · om) x| ^ (2 * p)) ∂P N :=
        integral_mono hint hmaj hpt
    _ = (1 - θ) * ∫ om, |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M j) · om) x| ^ (2 * p) ∂P N +
        θ * ∫ om, |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M (j + 1)) · om) x| ^ (2 * p) ∂P N := by
        rw [integral_add (h0.2.1.const_mul _) (h1.2.1.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (1 - θ) * (C * Real.exp (2 * (p : ℝ) * κ * (|x| + 1))) +
          θ * (C * Real.exp (2 * (p : ℝ) * κ * (|x| + 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left h0.2.2 (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left h1.2.2 hθ0)
    _ = C * Real.exp (2 * (p : ℝ) * κ * (|x| + 1)) := by ring

/-- Uniform-in-`N` `L^4` bound for `shePosLinearMartingale α ε (patchedNarrowTimeInterp ... N) φ t`
and `L^2` bound for `shePosQuadMartingale α lam ε (patchedNarrowTimeInterp ... N) φ t`. -/
theorem patchedNarrowTimeInterp_pos_martingale_unif_bounds
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    {ε : ℝ} (hε : 0 < ε) (hεT : ε < T)
    (α lam : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∃ M_lin M_quad : ℝ, 0 ≤ M_lin ∧ 0 ≤ M_quad ∧
      ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc ε T,
        Integrable (fun om ↦
          |shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 4) (P N) ∧
        (∫ om, |shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 4 ∂P N ≤
          M_lin) ∧
        Integrable (fun om ↦
          |shePosQuadMartingale α lam ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 2) (P N) ∧
        ∫ om, |shePosQuadMartingale α lam ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 2 ∂P N ≤
          M_quad := by
  obtain ⟨K₀, C₀, _, C₂, _, hK₀, hC₀, _, hC₂, _, hout, _, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  obtain ⟨κ₂, C_p4, hκ₂, hC_p4, hZc4_ev⟩ :=
    patchedNarrowTimeInterp_pow_integral_le_on_Icc hT hZ_am hMom hε hεT 2 (by omega)
  let C_box : ℝ := C_p4 * Real.exp (4 * κ₂ * (K₀ + 1))
  have hCbox_nn : 0 ≤ C_box := by dsimp only [C_box]; positivity
  let M_space : ℝ := C₀ ^ 4 * (2 * K₀) ^ 4 * C_box
  let M_time2 : ℝ := C₂ ^ 4 * (T - ε) ^ 4 * (2 * K₀) ^ 4 * C_box
  let M_lin : ℝ := 27 * (M_space + M_space + (|α| / 2) ^ 4 * M_time2)
  let M_sq_int : ℝ := (C₀ ^ 2) ^ 2 * (T - ε) ^ 2 * (2 * K₀) ^ 2 * C_box
  let M_quad : ℝ := 2 * (M_lin + lam ^ 4 * M_sq_int)
  refine ⟨M_lin, M_quad, by positivity, by positivity, ?_⟩
  let rMap : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → C(Icc ε T, C(ℝ, ℝ)) := restrictPosToIcc hε
  have hrMap_c : Continuous rMap := ContinuousMap.continuous_precomp _
  have hevalT_c : ∀ (t : ℝ) (ht : t ∈ Icc ε T),
      Continuous (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f ⟨t, hε.trans_le ht.1, ht.2⟩) :=
    fun t ht ↦ continuous_eval.comp (continuous_id.prodMk continuous_const)
  let sqSpace : C(C(ℝ, ℝ), C(ℝ, ℝ)) :=
    ⟨ContinuousMap.comp ⟨fun y : ℝ ↦ y ^ 2, continuous_pow 2⟩,
      ContinuousMap.continuous_postcomp _⟩
  let sqPath : C(C(Icc ε T, C(ℝ, ℝ)), C(Icc ε T, C(ℝ, ℝ))) :=
    ⟨ContinuousMap.comp sqSpace, ContinuousMap.continuous_postcomp _⟩
  have h_abs_add3 : ∀ a b c : ℝ, |a - b - c| ^ 4 ≤ 27 * (|a| ^ 4 + |b| ^ 4 + |c| ^ 4) := by
    intro a b c
    have htri : |a - b - c| ≤ |a| + |b| + |c| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 4
    have h2' : (|a| + |b| + |c|) ^ 2 ≤ 3 * (|a| ^ 2 + |b| ^ 2 + |c| ^ 2) := by
      nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|a| - |c|), sq_nonneg (|b| - |c|)]
    have h4 : (|a| + |b| + |c|) ^ 4 ≤ 9 * (|a| ^ 2 + |b| ^ 2 + |c| ^ 2) ^ 2 := by
      calc (|a| + |b| + |c|) ^ 4 = ((|a| + |b| + |c|) ^ 2) ^ 2 := by ring
        _ ≤ (3 * (|a| ^ 2 + |b| ^ 2 + |c| ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h2' 2
        _ = 9 * (|a| ^ 2 + |b| ^ 2 + |c| ^ 2) ^ 2 := by ring
    have hsq : (|a| ^ 2 + |b| ^ 2 + |c| ^ 2) ^ 2 ≤ 3 * (|a| ^ 4 + |b| ^ 4 + |c| ^ 4) := by
      nlinarith [sq_nonneg (|a| ^ 2 - |b| ^ 2), sq_nonneg (|a| ^ 2 - |c| ^ 2),
        sq_nonneg (|b| ^ 2 - |c| ^ 2)]
    linarith
  have h_abs_sub2 : ∀ a b : ℝ, |a - b| ^ 2 ≤ 2 * (|a| ^ 2 + |b| ^ 2) := fun a b ↦ by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) (abs_sub a b) 2
    nlinarith [sq_nonneg (|a| - |b|)]
  filter_upwards [hZc4_ev] with N hN t ht
  have hZc_am : AEMeasurable (patchedNarrowTimeInterp hT Z N₀ N) (P N) :=
    aemeasurable_patchedNarrowTimeInterp hT hZ_am N
  have hZr_am : AEMeasurable (rMap ∘ patchedNarrowTimeInterp hT Z N₀ N) (P N) :=
    hrMap_c.measurable.comp_aemeasurable hZc_am
  have hbox_4 : ∀ (s : Icc ε T) (x : ℝ), |x| ≤ K₀ →
      Integrable (fun om ↦ |(rMap ∘ patchedNarrowTimeInterp hT Z N₀ N) om s x| ^ 4) (P N) ∧
      ∫ om, |(rMap ∘ patchedNarrowTimeInterp hT Z N₀ N) om s x| ^ 4 ∂P N ≤ C_box := by
    intro s x hx
    have h4 := hN ⟨s.1, hε.trans_le s.2.1, s.2.2⟩ x s.2.1
    have h_int4 : Integrable (fun om ↦
        |(rMap ∘ patchedNarrowTimeInterp hT Z N₀ N) om s x| ^ 4) (P N) := by
      simpa only [Function.comp_apply, rMap, restrictPosToIcc_apply,
        show 2 * 2 = 4 by norm_num] using h4.1
    have h_bd4 : ∫ om, |(rMap ∘ patchedNarrowTimeInterp hT Z N₀ N) om s x| ^ 4 ∂P N ≤
        C_p4 * Real.exp (4 * κ₂ * (|x| + 1)) := by
      simpa only [Function.comp_apply, rMap, restrictPosToIcc_apply,
        show 2 * 2 = 4 by norm_num,
        show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num] using h4.2
    exact ⟨h_int4, h_bd4.trans (by dsimp only [C_box]; gcongr)⟩
  have ht_eval_am :
      AEMeasurable (fun om ↦ patchedNarrowTimeInterp hT Z N₀ N om ⟨t, hε.trans_le ht.1, ht.2⟩)
        (P N) :=
    (hevalT_c t ht).measurable.comp_aemeasurable hZc_am
  have hε_mem : ε ∈ Icc ε T := ⟨le_rfl, hεT.le⟩
  have hε_eval_am :
      AEMeasurable (fun om ↦ patchedNarrowTimeInterp hT Z N₀ N om ⟨ε, hε, hεT.le⟩) (P N) :=
    (hevalT_c ε hε_mem).measurable.comp_aemeasurable hZc_am
  have h_pt := memLp4_lineSpatialPairing_of_pow4_bd ht_eval_am hK₀ hC₀ hφ.continuous
    (fun z hz ↦ (hout z hz).1) (fun z ↦ (hbd z).1) hCbox_nn fun x hx ↦
      hbox_4 ⟨t, ht⟩ x hx
  have h_pε := memLp4_lineSpatialPairing_of_pow4_bd hε_eval_am hK₀ hC₀ hφ.continuous
    (fun z hz ↦ (hout z hz).1) (fun z ↦ (hbd z).1) hCbox_nn fun x hx ↦
      hbox_4 ⟨ε, hε_mem⟩ x hx
  have h_ptime := memLp_k_time_lineSpatialPairing_of_pow_bd (Or.inr rfl) hεT.le hZr_am
    hK₀ hC₂ h2.continuous (fun z hz ↦ (hout z hz).2.2.1) (fun z ↦ (hbd z).2.2.1)
    hCbox_nn hbox_4 t ht
  let Ysq : Ω N → C(Icc ε T, C(ℝ, ℝ)) := sqPath ∘ rMap ∘ patchedNarrowTimeInterp hT Z N₀ N
  have hYsq_am : AEMeasurable Ysq (P N) := sqPath.continuous.measurable.comp_aemeasurable hZr_am
  have hYsq_val : ∀ om s x, Ysq om s x =
      patchedNarrowTimeInterp hT Z N₀ N om ⟨s.1, hε.trans_le s.2.1, s.2.2⟩ x ^ 2 :=
    fun _ _ _ ↦ rfl
  have hbox_sq2 : ∀ (s : Icc ε T) (x : ℝ), |x| ≤ K₀ →
      Integrable (fun om ↦ |Ysq om s x| ^ 2) (P N) ∧
      ∫ om, |Ysq om s x| ^ 2 ∂P N ≤ C_box := fun s x hx ↦ by
    simpa only [hYsq_val, abs_pow, ← pow_mul, Function.comp_apply, rMap, restrictPosToIcc_apply]
      using hbox_4 s x hx
  have h_psq := memLp_k_time_lineSpatialPairing_of_pow_bd (Or.inl rfl) hεT.le hYsq_am
    hK₀ (sq_nonneg C₀) (hφ.continuous.pow 2)
    (fun z hz ↦ by simp [(hout z hz).1])
    (fun z ↦ by
      dsimp only [Pi.pow_apply]; rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd z).1 2)
    hCbox_nn hbox_sq2 t ht
  have hM_am :
      AEMeasurable (shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N₀ N) φ t) (P N) :=
    ((measurable_coordPosFiltration_shePosLinearMartingale α ε hφ hsupp ⟨hε, ht.1, ht.2⟩).mono
      ((coordPosFiltration T).le t) le_rfl).comp_aemeasurable hZc_am
  have hQ_am :
      AEMeasurable (shePosQuadMartingale α lam ε (patchedNarrowTimeInterp hT Z N₀ N) φ t)
        (P N) :=
    ((measurable_coordPosFiltration_shePosQuadMartingale α lam ε hφ hsupp ⟨hε, ht.1, ht.2⟩).mono
      ((coordPosFiltration T).le t) le_rfl).comp_aemeasurable hZc_am
  let A_t : Ω N → ℝ :=
    fun om ↦ lineSpatialPairing (patchedNarrowTimeInterp hT Z N₀ N om ⟨t, hε.trans_le ht.1, ht.2⟩)
      φ
  let A_ε : Ω N → ℝ :=
    fun om ↦ lineSpatialPairing (patchedNarrowTimeInterp hT Z N₀ N om ⟨ε, hε, hεT.le⟩) φ
  let B_t : Ω N → ℝ := fun om ↦ ∫ s in ε..t,
    lineSpatialPairing
      (if hs : s ∈ Icc ε T then (rMap ∘ patchedNarrowTimeInterp hT Z N₀ N) om ⟨s, hs⟩ else 0)
      (deriv (deriv φ))
  let C_t : Ω N → ℝ := fun om ↦ ∫ s in ε..t,
    lineSpatialPairing (if hs : s ∈ Icc ε T then Ysq om ⟨s, hs⟩ else 0) (φ ^ 2)
  have hB_eq : ∀ om, (∫ s in ε..t, lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then patchedNarrowTimeInterp hT Z N₀ N om ⟨s, hs⟩ else 0)
      (deriv (deriv φ))) = B_t om := fun om ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs1 : s ∈ Ioc (0 : ℝ) T := ⟨hε.trans_le hs.1, hs.2.trans ht.2⟩
    have hs2 : s ∈ Icc ε T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [dite_eq_left hs1, dite_eq_left hs2]; rfl
  have hC_eq : ∀ om, (∫ s in ε..t, lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then
        fun x ↦ patchedNarrowTimeInterp hT Z N₀ N om ⟨s, hs⟩ x ^ 2 else 0)
      (fun x ↦ φ x ^ 2)) = C_t om := fun om ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs1 : s ∈ Ioc (0 : ℝ) T := ⟨hε.trans_le hs.1, hs.2.trans ht.2⟩
    have hs2 : s ∈ Icc ε T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [dite_eq_left hs1, dite_eq_left hs2]; rfl
  have hAt_int : Integrable (fun om ↦ |A_t om| ^ 4) (P N) := h_pt.2.1
  have hAε_int : Integrable (fun om ↦ |A_ε om| ^ 4) (P N) := h_pε.2.1
  have hBt_int : Integrable (fun om ↦ |B_t om| ^ 4) (P N) := h_ptime.2.1
  have hCt_int : Integrable (fun om ↦ |C_t om| ^ 2) (P N) := h_psq.2.1
  have hM_pt : ∀ om : Ω N,
      |shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 4 ≤
      27 * (|A_t om| ^ 4 + |A_ε om| ^ 4 + (|α| / 2) ^ 4 * |B_t om| ^ 4) := fun om ↦ by
    rw [shePosLinearMartingale_of_mem _ _ _ _ ⟨hε, ht.1, ht.2⟩, hB_eq om]
    refine (h_abs_add3 (A_t om) (A_ε om) ((α / 2) * B_t om)).trans_eq ?_
    congr 2; rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num, mul_pow]
  have hM_maj : Integrable (fun om ↦
      27 * (|A_t om| ^ 4 + |A_ε om| ^ 4 + (|α| / 2) ^ 4 * |B_t om| ^ 4)) (P N) :=
    ((hAt_int.add hAε_int).add (hBt_int.const_mul _)).const_mul 27
  have hM_int : Integrable
      (fun om ↦ |shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 4)
        (P N) :=
    hM_maj.mono'
      (((continuous_abs.measurable.comp_aemeasurable hM_am).pow_const 4).aestronglyMeasurable)
      (Eventually.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hM_pt om)
  have hM_bd :
      (∫ om, |shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 4 ∂P N) ≤
        M_lin := by
    calc ∫ om, |shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 4 ∂P N
        ≤ ∫ om, 27 * (|A_t om| ^ 4 + |A_ε om| ^ 4 + (|α| / 2) ^ 4 * |B_t om| ^ 4) ∂P N :=
          integral_mono hM_int hM_maj hM_pt
      _ = 27 * ∫ om, (|A_t om| ^ 4 + |A_ε om| ^ 4 + (|α| / 2) ^ 4 * |B_t om| ^ 4) ∂P N :=
          integral_const_mul _ _
      _ = 27 * (∫ om, |A_t om| ^ 4 ∂P N + ∫ om, |A_ε om| ^ 4 ∂P N +
            (|α| / 2) ^ 4 * ∫ om, |B_t om| ^ 4 ∂P N) := by
          congr 1
          have hAt0 : Integrable (fun om ↦ |A_t om| ^ 4 + |A_ε om| ^ 4) (P N) :=
            hAt_int.add hAε_int
          have hBtm : Integrable (fun om ↦ (|α| / 2) ^ 4 * |B_t om| ^ 4) (P N) :=
            hBt_int.const_mul _
          rw [integral_add hAt0 hBtm, integral_add hAt_int hAε_int, integral_const_mul]
      _ ≤ 27 * (M_space + M_space + (|α| / 2) ^ 4 * M_time2) := by
          gcongr
          · exact h_pt.2.2
          · exact h_pε.2.2
          · exact h_ptime.2.2
      _ = M_lin := rfl
  have hQ_pt : ∀ om : Ω N,
      |shePosQuadMartingale α lam ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 2 ≤
      2 * (|shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 4 +
        lam ^ 4 * |C_t om| ^ 2) := fun om ↦ by
    rw [shePosQuadMartingale_of_mem _ _ _ _ _ ⟨hε, ht.1, ht.2⟩, hC_eq om]
    refine (h_abs_sub2 (shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om ^ 2)
      (lam ^ 2 * C_t om)).trans_eq ?_
    congr 2
    · rw [abs_pow, ← pow_mul]
    · have hlam4 : |lam| ^ 4 = lam ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [abs_mul, abs_pow, mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, hlam4]
  have hQ_maj : Integrable (fun om ↦
      2 * (|shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 4 +
        lam ^ 4 * |C_t om| ^ 2)) (P N) :=
    (hM_int.add (hCt_int.const_mul _)).const_mul 2
  have hQ_int : Integrable (fun om ↦
      |shePosQuadMartingale α lam ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 2) (P N) :=
    hQ_maj.mono'
      (((continuous_abs.measurable.comp_aemeasurable hQ_am).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hQ_pt om)
  have hQ_bd :
      ∫ om, |shePosQuadMartingale α lam ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 2 ∂P N ≤
        M_quad := by
    calc ∫ om, |shePosQuadMartingale α lam ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 2 ∂P N
        ≤ ∫ om, 2 * (|shePosLinearMartingale α ε
            (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 4 + lam ^ 4 * |C_t om| ^ 2) ∂P N :=
          integral_mono hQ_int hQ_maj hQ_pt
      _ = 2 * ∫ om, (|shePosLinearMartingale α ε
            (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 4 + lam ^ 4 * |C_t om| ^ 2) ∂P N :=
          integral_const_mul _ _
      _ = 2 * ((∫ om,
              |shePosLinearMartingale α ε (patchedNarrowTimeInterp hT Z N₀ N) φ t om| ^ 4 ∂P N) +
            lam ^ 4 * ∫ om, |C_t om| ^ 2 ∂P N) := by
          congr 1
          rw [integral_add hM_int (hCt_int.const_mul _), integral_const_mul]
      _ ≤ 2 * (M_lin + lam ^ 4 * M_sq_int) := by
          gcongr; exact h_psq.2.2
      _ = M_quad := rfl
  exact ⟨hM_int, hM_bd, hQ_int, hQ_bd⟩

end PosUniformMoments

section PosUpgradedBoundsAndError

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

private lemma integral_sq_transfer_rpow32_box {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {K₀ κ B : ℝ}
    (hK₀ : 0 ≤ K₀) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    {Good : Set Ω} (hG_null : μ Goodᶜ = 0)
    {f g : Ω → ℝ} (hg_m : AEMeasurable g μ)
    (heq : ∀ om ∈ Good, f om = g om)
    (hf32 : Integrable (fun om ↦ |f om| ^ 32) μ)
    {x : ℤ} (hx : x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2))
    (hf_bd : ∫ om, |f om| ^ 32 ∂μ ≤ B * Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ))) :
    Integrable (fun om ↦ |g om| ^ 2) μ ∧
      ∫ om, |g om| ^ 2 ∂μ ≤ B ^ (1 / 16 : ℝ) * Real.exp (2 * κ * (K₀ + 3)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hgood : ∀ᵐ om ∂μ, om ∈ Good := mem_ae_iff.mpr hG_null
  have hae : f =ᵐ[μ] g := hgood.mono heq
  have hae32 : (fun om ↦ |f om| ^ 32) =ᵐ[μ] fun om ↦ |g om| ^ 32 :=
    hae.mono fun om hom ↦ by dsimp only; rw [hom]
  have hg32 : Integrable (fun om ↦ |g om| ^ 32) μ := hf32.congr hae32
  have hceil : (Nat.ceil (K₀ * (N : ℝ)) : ℝ) < K₀ * (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hK₀ (Nat.cast_nonneg N))
  rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx
  have h1 : -((Nat.ceil (K₀ * (N : ℝ)) + 2 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
  have h2 : (x : ℝ) ≤ ((Nat.ceil (K₀ * (N : ℝ)) + 2 : ℕ) : ℝ) := by exact_mod_cast hx.2
  push_cast at h1 h2
  have hx_abs : |(x : ℝ)| ≤ K₀ * (N : ℝ) + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hxN : |(x : ℝ)| / (N : ℝ) ≤ K₀ + 3 := (div_le_iff₀ hN_pos).mpr (by nlinarith)
  have hexp : 32 * κ * |(x : ℝ)| / (N : ℝ) ≤ 32 * κ * (K₀ + 3) := by
    calc 32 * κ * |(x : ℝ)| / (N : ℝ) = 32 * κ * (|(x : ℝ)| / (N : ℝ)) := by ring
      _ ≤ 32 * κ * (K₀ + 3) := mul_le_mul_of_nonneg_left hxN (mul_nonneg (by norm_num) hκ)
  let B' : ℝ := B * Real.exp (32 * κ * (K₀ + 3))
  have hB' : 0 ≤ B' := mul_nonneg hB (Real.exp_pos _).le
  have hg_bd : ∫ om, |g om| ^ 32 ∂μ ≤ B' :=
    (integral_congr_ae hae32.symm).trans_le
      (hf_bd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hB))
  have hsq := integral_sq_le_of_integral_pow32 hg_m hg32 hB' hg_bd
  refine ⟨hsq.1, hsq.2.trans_eq ?_⟩
  have hexp16 : (Real.exp (32 * κ * (K₀ + 3))) ^ (1 / 16 : ℝ) =
      Real.exp (2 * κ * (K₀ + 3)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
  dsimp only [B']
  rw [Real.mul_rpow hB (Real.exp_pos _).le, hexp16]

/-- Uniform-in-`N` positive-time upgraded `L^2` value, spatial-increment, and
temporal-increment bounds on `[ε / 2, T]` for `0 < ε < T`. -/
lemma narrowWedge_Z'_L2_bounds {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {ε : ℝ} (hε : 0 < ε) (hεT : ε < T) {K₀ : ℝ} (hK₀ : 1 ≤ K₀) :
    ∃ (C_val C_sp C_tm : ℝ), 0 ≤ C_val ∧ 0 ≤ C_sp ∧ 0 ≤ C_tm ∧
      ∀ᶠ N : ℕ in atTop,
        1 ≤ N ∧
        (∀ r ∈ Icc (ε / 2) T,
          ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
          Integrable (fun om ↦ |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 2) (P N) ∧
          ∫ om, |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂P N ≤ C_val) ∧
        (∀ r ∈ Icc (ε / 2) T,
          ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
          Integrable (fun om ↦
            |Z' N ((N : ℝ) ^ 2 * r) (x + 1) om - Z' N ((N : ℝ) ^ 2 * r) x om| ^ 2) (P N) ∧
          ∫ om, |Z' N ((N : ℝ) ^ 2 * r) (x + 1) om -
              Z' N ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂P N ≤
            C_sp * (N : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        (∀ r₁ r₂ : ℝ, ε / 2 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ T →
          r₂ - r₁ ≤ T / ((N : ℝ) ^ 3) →
          ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
            Integrable (fun om ↦
              |Z' N ((N : ℝ) ^ 2 * r₂) x om - Z' N ((N : ℝ) ^ 2 * r₁) x om| ^ 2) (P N) ∧
            ∫ om, |Z' N ((N : ℝ) ^ 2 * r₂) x om -
                Z' N ((N : ℝ) ^ 2 * r₁) x om| ^ 2 ∂P N ≤
              C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
  obtain ⟨κ, A_sp, A_tm, B_tm, C_32, hκ, hAsp, hAtm, hBtm, hC32, hSpTm_ev⟩ :=
    PaperLib.ProbabilityTheory.MicroscopicLimit.eventually_narrowWedge_spaceTime_bounds
      hα hT hSemi hMom (half_pos hε) (by linarith)
  let C_val : ℝ := C_32 ^ (1 / 16 : ℝ) * Real.exp (2 * κ * (K₀ + 3))
  let C_sp : ℝ := (2 * A_sp) ^ (1 / 16 : ℝ) * Real.exp (2 * κ * (K₀ + 4))
  let C_tm : ℝ := (A_tm * T ^ 4 + B_tm) ^ (1 / 16 : ℝ) * Real.exp (2 * κ * (K₀ + 3))
  refine ⟨C_val, C_sp, C_tm, by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [hU_ev, hSpTm_ev] with N ⟨hN, hU⟩ ⟨_, h_val, h_sp, h_tm⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hgood : ∀ᵐ om ∂P N, om ∈ Good N := mem_ae_iff.mpr hU.good_null
  have hbox_abs : ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      |(x : ℝ)| / (N : ℝ) ≤ K₀ + 3 := fun x hx ↦ by
    have hceil : (Nat.ceil (K₀ * (N : ℝ)) : ℝ) < K₀ * (N : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx
    have h1 : -((Nat.ceil (K₀ * (N : ℝ)) + 2 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
    have h2 : (x : ℝ) ≤ ((Nat.ceil (K₀ * (N : ℝ)) + 2 : ℕ) : ℝ) := by exact_mod_cast hx.2
    push_cast at h1 h2
    have hx_abs : |(x : ℝ)| ≤ K₀ * (N : ℝ) + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (div_le_iff₀ hN_pos).mpr (by nlinarith)
  refine ⟨hN, fun r hr x hx ↦ ?_, fun r hr x hx ↦ ?_,
      fun r₁ r₂ hr1 hr12 hr2 hdt x hx ↦ ?_⟩
  · have hr0 : r ∈ Icc (0 : ℝ) T := ⟨(half_pos hε).le.trans hr.1, hr.2⟩
    exact integral_sq_transfer_rpow32_box hN (by positivity) hκ hC32 hU.good_null
      (aemeasurable_Z'_of_upgraded hU hr0 x) (fun om hom ↦ (hU.Z'_eq _ _ om hom).symm)
      (h_val r hr x).1 hx (h_val r hr x).2
  · have hr0 : r ∈ Icc (0 : ℝ) T := ⟨(half_pos hε).le.trans hr.1, hr.2⟩
    have hm_g : AEMeasurable
        (fun om ↦ Z' N ((N : ℝ) ^ 2 * r) (x + 1) om - Z' N ((N : ℝ) ^ 2 * r) x om) (P N) :=
      (aemeasurable_Z'_of_upgraded hU hr0 (x + 1)).sub (aemeasurable_Z'_of_upgraded hU hr0 x)
    have hae : (fun om ↦ |Z N ((N : ℝ) ^ 2 * r) (x + 1) om -
          Z N ((N : ℝ) ^ 2 * r) x om| ^ 32) =ᵐ[P N]
        fun om ↦ |Z' N ((N : ℝ) ^ 2 * r) (x + 1) om -
          Z' N ((N : ℝ) ^ 2 * r) x om| ^ 32 :=
      hgood.mono fun om hom ↦ by
        dsimp only; rw [hU.Z'_eq _ _ om hom, hU.Z'_eq _ _ om hom]
    have hg32 : Integrable (fun om ↦ |Z' N ((N : ℝ) ^ 2 * r) (x + 1) om -
        Z' N ((N : ℝ) ^ 2 * r) x om| ^ 32) (P N) := (h_sp r hr x (x + 1)).1.congr hae
    have hdiff_id : |((x + 1 : ℤ) : ℝ) - (x : ℝ)| = 1 := by push_cast; norm_num
    have hxp1_N : |((x + 1 : ℤ) : ℝ)| / (N : ℝ) ≤ K₀ + 4 := by
      have htri : |((x + 1 : ℤ) : ℝ)| ≤ |(x : ℝ)| + 1 := by
        push_cast; exact (abs_add_le (x : ℝ) 1).trans_eq (by norm_num)
      calc |((x + 1 : ℤ) : ℝ)| / (N : ℝ)
          ≤ (|(x : ℝ)| + 1) / (N : ℝ) := div_le_div_of_nonneg_right htri hN_pos.le
        _ = |(x : ℝ)| / (N : ℝ) + (N : ℝ)⁻¹ := by ring
        _ ≤ (K₀ + 3) + 1 := add_le_add (hbox_abs x hx) (inv_le_one_of_one_le₀ hN_ge1)
        _ = K₀ + 4 := by ring
    have hexp_sum : Real.exp (32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)) +
          Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)) ≤
        2 * Real.exp (32 * κ * (K₀ + 4)) := by
      have hx_N : |(x : ℝ)| / (N : ℝ) ≤ K₀ + 4 := (hbox_abs x hx).trans (by linarith)
      have h1 : 32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ) ≤ 32 * κ * (K₀ + 4) := by
        calc 32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)
            = 32 * κ * (|((x + 1 : ℤ) : ℝ)| / (N : ℝ)) := by ring
          _ ≤ 32 * κ * (K₀ + 4) := by gcongr
      have h2 : 32 * κ * |(x : ℝ)| / (N : ℝ) ≤ 32 * κ * (K₀ + 4) := by
        calc 32 * κ * |(x : ℝ)| / (N : ℝ) = 32 * κ * (|(x : ℝ)| / (N : ℝ)) := by ring
          _ ≤ 32 * κ * (K₀ + 4) := by gcongr
      linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
    let B : ℝ := 2 * A_sp * ((N : ℝ) ^ (-8 : ℝ)) * Real.exp (32 * κ * (K₀ + 4))
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have h32_bd : ∫ om, |Z' N ((N : ℝ) ^ 2 * r) (x + 1) om -
        Z' N ((N : ℝ) ^ 2 * r) x om| ^ 32 ∂P N ≤ B := by
      refine (integral_congr_ae hae.symm).trans_le ((h_sp r hr x (x + 1)).2.trans ?_)
      rw [hdiff_id, one_div, inv_pow, ← Real.rpow_natCast (N : ℝ) 8,
        ← Real.rpow_neg hN_pos.le]
      calc A_sp * (N : ℝ) ^ (-((8 : ℕ) : ℝ)) *
            (Real.exp (32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)) +
              Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)))
          ≤ A_sp * (N : ℝ) ^ (-((8 : ℕ) : ℝ)) * (2 * Real.exp (32 * κ * (K₀ + 4))) :=
            mul_le_mul_of_nonneg_left hexp_sum (by positivity)
        _ = B := by rw [show -((8 : ℕ) : ℝ) = (-8 : ℝ) by norm_num]; dsimp only [B]; ring
    have h2 := integral_sq_le_of_integral_pow32 hm_g hg32 hB h32_bd
    refine ⟨h2.1, h2.2.trans_eq ?_⟩
    have hB_eq : B = (2 * A_sp * Real.exp (32 * κ * (K₀ + 4))) * (N : ℝ) ^ (-8 : ℝ) := by
      dsimp only [B]; ring
    have hexp16 : (Real.exp (32 * κ * (K₀ + 4))) ^ (1 / 16 : ℝ) =
        Real.exp (2 * κ * (K₀ + 4)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
    rw [hB_eq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN_pos.le,
      Real.mul_rpow (by positivity) (by positivity), hexp16,
      show (-8 : ℝ) * (1 / 16 : ℝ) = -(1 / 2 : ℝ) by norm_num]
  · have hsp : A_tm * (r₂ - r₁) ^ 4 + B_tm * ((N : ℝ) ^ 13)⁻¹ ≤
        (A_tm * T ^ 4 + B_tm) * ((N : ℝ) ^ 12)⁻¹ := by
      have hpow4 : (r₂ - r₁) ^ 4 ≤ T ^ 4 * ((N : ℝ) ^ 12)⁻¹ := by
        calc (r₂ - r₁) ^ 4 ≤ (T / ((N : ℝ) ^ 3)) ^ 4 :=
              pow_le_pow_left₀ (sub_nonneg.mpr hr12) hdt 4
          _ = T ^ 4 * ((N : ℝ) ^ 12)⁻¹ := by ring
      have h13 : ((N : ℝ) ^ 13)⁻¹ ≤ ((N : ℝ) ^ 12)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hN_ge1 (by omega : 12 ≤ 13))
      calc A_tm * (r₂ - r₁) ^ 4 + B_tm * ((N : ℝ) ^ 13)⁻¹
          ≤ A_tm * (T ^ 4 * ((N : ℝ) ^ 12)⁻¹) + B_tm * ((N : ℝ) ^ 12)⁻¹ := by gcongr
        _ = (A_tm * T ^ 4 + B_tm) * ((N : ℝ) ^ 12)⁻¹ := by ring
    have hr1_0 : 0 ≤ r₁ := (half_pos hε).le.trans hr1
    have hr2_0 : 0 ≤ r₂ := hr1_0.trans hr12
    have h2 := integral_sq_transfer_rpow32_box hN (by positivity) hκ
      (by positivity : 0 ≤ (A_tm * T ^ 4 + B_tm) * ((N : ℝ) ^ 12)⁻¹) hU.good_null
      ((aemeasurable_Z'_of_upgraded hU ⟨hr2_0, hr2⟩ x).sub
        (aemeasurable_Z'_of_upgraded hU ⟨hr1_0, hr12.trans hr2⟩ x))
      (fun om hom ↦ by
        dsimp only [Pi.sub_apply]
        rw [hU.Z'_eq _ _ om hom, hU.Z'_eq _ _ om hom])
      (h_tm r₁ r₂ hr1 hr12 hr2 x).1 hx ((h_tm r₁ r₂ hr1 hr12 hr2 x).2.trans
        (mul_le_mul_of_nonneg_right hsp (Real.exp_pos _).le))
    refine ⟨h2.1, h2.2.trans_eq ?_⟩
    have hrp : (((N : ℝ) ^ 12)⁻¹) ^ (1 / 16 : ℝ) = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast (N : ℝ) 12, ← Real.rpow_neg hN_pos.le,
        ← Real.rpow_mul hN_pos.le]
      congr 1; norm_num
    rw [Real.mul_rpow (by positivity) (by positivity), hrp]
    dsimp only [C_tm]; ring

/-- Positive-time grid linear interpolant of upgraded lattice field `Z'`. -/
noncomputable def posUpgradedGridVal {Ω : Type*} (T : ℝ) (N : ℕ)
    (Z' : ℝ → ℤ → Ω → ℝ) (r : ℝ) (x : ℤ) (om : Ω) : ℝ :=
  ∑ k : Fin ((N ^ 3 + 1) + 1),
    hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1 r *
      Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) x om

lemma posUpgradedGridVal_joint_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {ε : ℝ} (_hε : 0 < ε) (_hεT : ε ≤ T) (x : ℤ) :
    Measurable (fun p : Icc ε T × Ω ↦ posUpgradedGridVal T N Z' p.1.1 x p.2) := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have haN_pos := posStartTime_pos hT N
  have haN_lt := posStartTime_lt hT N
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hw : Measurable (fun p : Icc ε T × Ω ↦
      hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1 p.1.1) :=
    ((continuous_hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1).comp
      continuous_subtype_val).measurable.comp measurable_fst
  have hk_mem : (N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1 ∈
      Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := by
    have ht := timeGridPt_mem_Icc haN_lt.le (by omega : 1 ≤ N ^ 3 + 1) (Nat.le_of_lt_succ k.2)
    exact ⟨mul_nonneg (sq_nonneg _) (haN_pos.le.trans ht.1),
      mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  exact hw.mul (((hU.Z'_sm _ hk_mem x).measurable.mono (𝒢.le _) le_rfl).comp measurable_snd)

lemma piecewiseTimeInterpPos_spatialLinearInterp_eq_gridVal {Ω : Type*} {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 1 ≤ N) (Z' : ℝ → ℤ → Ω → ℝ) (om : Ω) (r : Ioc (0 : ℝ) T)
    (hr : posStartTime T N ≤ r.1) :
    piecewiseTimeInterpPos (posStartTime_pos hT N) (posStartTime_lt hT N) (N ^ 3 + 1)
      (fun k ↦ spatialLinearInterp N
        (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om)) r =
      spatialLinearInterp N (posUpgradedGridVal T N Z' r.1 · om) := by
  have haN_pos := posStartTime_pos hT N
  have haN_lt := posStartTime_lt hT N
  let aN := posStartTime T N
  have hM : 1 ≤ N ^ 3 + 1 := by omega
  have hN0 : N ≠ 0 := by omega
  have hr_icc : r.1 ∈ Icc aN T := ⟨hr, r.2.2⟩
  obtain ⟨j, hj, hr_cell⟩ := exists_timeGridPt_mem_Icc haN_lt hM hr_icc
  rw [piecewiseTimeInterpPos_apply_of_le haN_pos haN_lt _ _ hr,
    piecewiseTimeInterp_eq_of_mem_Icc haN_lt hM _ hj hr_cell]
  ext y
  rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    smul_eq_mul, smul_eq_mul, spatialLinearInterp_apply_of_ne_zero hN0,
    spatialLinearInterp_apply_of_ne_zero hN0, spatialLinearInterp_apply_of_ne_zero hN0]
  have hsum_eq : ∀ z : ℤ, posUpgradedGridVal T N Z' r.1 z om =
      (1 - (r.1 - timeGridPt aN T (N ^ 3 + 1) j) /
          ((T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ))) *
        Z' ((N : ℝ) ^ 2 * timeGridPt aN T (N ^ 3 + 1) j) z om +
      ((r.1 - timeGridPt aN T (N ^ 3 + 1) j) /
          ((T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ))) *
        Z' ((N : ℝ) ^ 2 * timeGridPt aN T (N ^ 3 + 1) (j + 1)) z om := fun z ↦ by
    have hp := piecewiseTimeInterp_apply_of_mem_Icc haN_lt hM
      (fun k ↦ ContinuousMap.const ℝ
        (Z' ((N : ℝ) ^ 2 * timeGridPt aN T (N ^ 3 + 1) k.1) z om)) hj
      (t := ⟨r.1, hr_icc⟩) hr_cell 0
    rw [piecewiseTimeInterp_apply] at hp
    dsimp only [posUpgradedGridVal]
    simpa only [ContinuousMap.const_apply] using hp
  rw [hsum_eq _, hsum_eq _]; ring

lemma lineSpatialPairing_piecewiseTimeInterpPos {Ω : Type*} {T : ℝ} (hT : 0 < T)
    {N : ℕ} (Z' : ℝ → ℤ → Ω → ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) (r : Ioc (0 : ℝ) T) (hr : posStartTime T N ≤ r.1)
    (om : Ω) :
    lineSpatialPairing
      (piecewiseTimeInterpPos (posStartTime_pos hT N) (posStartTime_lt hT N) (N ^ 3 + 1)
        (fun k ↦ spatialLinearInterp N
          (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om)) r) ψ =
      ∑ k : Fin ((N ^ 3 + 1) + 1),
        hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1 r.1 *
          lineSpatialPairing (spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om)) ψ := by
  have haN_pos := posStartTime_pos hT N
  have haN_lt := posStartTime_lt hT N
  let aN := posStartTime T N
  let f : Fin ((N ^ 3 + 1) + 1) → C(ℝ, ℝ) := fun k ↦
    spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * timeGridPt aN T (N ^ 3 + 1) k.1) · om)
  have hint : ∀ k : Fin ((N ^ 3 + 1) + 1),
      Integrable (fun y : ℝ ↦ hatWeight aN T (N ^ 3 + 1) k.1 r.1 * (f k y * ψ y)) volume :=
    fun k ↦ (((f k).continuous.mul hψ).const_mul _).integrable_of_hasCompactSupport
      (hsupp.mul_left.mul_left)
  have hpt : (fun y : ℝ ↦ piecewiseTimeInterpPos haN_pos haN_lt (N ^ 3 + 1) f r y * ψ y) =
      fun y : ℝ ↦ ∑ k : Fin ((N ^ 3 + 1) + 1),
        hatWeight aN T (N ^ 3 + 1) k.1 r.1 * (f k y * ψ y) := by
    ext y
    rw [piecewiseTimeInterpPos_apply_of_le haN_pos haN_lt (N ^ 3 + 1) f hr,
      piecewiseTimeInterp_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_int : Integrable (fun y : ℝ ↦ ∑ k : Fin ((N ^ 3 + 1) + 1),
      hatWeight aN T (N ^ 3 + 1) k.1 r.1 * (f k y * ψ y)) volume :=
    integrable_finsetSum Finset.univ fun k _ ↦ hint k
  have heval_sum : ∫ y : ℝ, ∑ k : Fin ((N ^ 3 + 1) + 1),
      hatWeight aN T (N ^ 3 + 1) k.1 r.1 * (f k y * ψ y) =
      ∑ k : Fin ((N ^ 3 + 1) + 1),
        ∫ y : ℝ, hatWeight aN T (N ^ 3 + 1) k.1 r.1 * (f k y * ψ y) :=
    integral_finsetSum Finset.univ fun k _ ↦ hint k
  rw [lineSpatialPairing_def, hpt, heval_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, lineSpatialPairing_def]

private lemma continuous_finset_sum_pos {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma lineSpatialPairing_pos_cadlag_grid {Ω : Type*} {T : ℝ} (hT : 0 < T)
    {N : ℕ} (Z' : ℝ → ℤ → Ω → ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) (_hεT : ε ≤ T)
    (haN : posStartTime T N ≤ ε) (om : Ω) :
    IsCadlag (fun r : Icc ε T ↦
      lineSpatialPairing
        (piecewiseTimeInterpPos (posStartTime_pos hT N) (posStartTime_lt hT N) (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om))
          ⟨r.1, hε.trans_le r.2.1, r.2.2⟩) ψ) := by
  have heq : (fun r : Icc ε T ↦
      lineSpatialPairing
        (piecewiseTimeInterpPos (posStartTime_pos hT N) (posStartTime_lt hT N) (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om))
          ⟨r.1, hε.trans_le r.2.1, r.2.2⟩) ψ) =
      fun r : Icc ε T ↦ ∑ k : Fin ((N ^ 3 + 1) + 1),
        hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1 r.1 *
          lineSpatialPairing (spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om)) ψ := by
    ext r
    exact lineSpatialPairing_piecewiseTimeInterpPos hT Z' ψ hψ hsupp
      ⟨r.1, hε.trans_le r.2.1, r.2.2⟩ (haN.trans r.2.1) om
  rw [heq]
  exact Continuous.isCadlag (continuous_finset_sum_pos Finset.univ _ fun k _ ↦
    ((continuous_hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1).comp
      continuous_subtype_val).mul continuous_const)

lemma lineSpatialPairing_pos_joint_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ)
    {ε : ℝ} (hε : 0 < ε) (_hεT : ε ≤ T) (haN : posStartTime T N ≤ ε) :
    Measurable (fun p : Icc ε T × Ω ↦
      lineSpatialPairing
        (piecewiseTimeInterpPos (posStartTime_pos hT N) (posStartTime_lt hT N) (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · p.2))
          ⟨p.1.1, hε.trans_le p.1.2.1, p.1.2.2⟩) ψ) := by
  have heq : (fun p : Icc ε T × Ω ↦
      lineSpatialPairing
        (piecewiseTimeInterpPos (posStartTime_pos hT N) (posStartTime_lt hT N) (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · p.2))
          ⟨p.1.1, hε.trans_le p.1.2.1, p.1.2.2⟩) ψ) =
      fun p : Icc ε T × Ω ↦ ∑ k : Fin ((N ^ 3 + 1) + 1),
        hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1 p.1.1 *
          lineSpatialPairing (spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · p.2)) ψ := by
    ext p
    exact lineSpatialPairing_piecewiseTimeInterpPos hT Z' ψ hψ hsupp
      ⟨p.1.1, hε.trans_le p.1.2.1, p.1.2.2⟩ (haN.trans p.1.2.1) p.2
  rw [heq]
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have haN_pos := posStartTime_pos hT N
  have haN_lt := posStartTime_lt hT N
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hw : Measurable (fun p : Icc ε T × Ω ↦
      hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1 p.1.1) :=
    ((continuous_hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1).comp
      continuous_subtype_val).measurable.comp measurable_fst
  have hm_f : Measurable (fun om ↦ spatialLinearInterp N
      (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om)) := by
    refine ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_
    have hN0 : N ≠ 0 := by omega
    simp_rw [spatialLinearInterp_apply_of_ne_zero hN0]
    have htk : (N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1 ∈
        Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := by
      have ht := timeGridPt_mem_Icc haN_lt.le (by omega : 1 ≤ N ^ 3 + 1) (Nat.le_of_lt_succ k.2)
      exact ⟨mul_nonneg (sq_nonneg _) (haN_pos.le.trans ht.1),
        mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
    have hZm : ∀ z : ℤ, Measurable (fun om ↦
        Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) z om) := fun z ↦
      (hU.Z'_sm _ htk z).measurable.mono (𝒢.le _) le_rfl
    exact ((hZm _).const_mul _).add ((hZm _).const_mul _)
  have hc_mp : Continuous (fun f : C(ℝ, ℝ) ↦ lineSpatialPairing f ψ) := by
    have hconst : Continuous (fun f : C(ℝ, ℝ) ↦ ContinuousMap.const Unit f) :=
      ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
    exact (continuous_lineSpatialPairing_eval (X := Unit) () hψ hsupp).comp hconst
  exact hw.mul ((hc_mp.measurable.comp hm_f).comp measurable_snd)

lemma posZ'Grid_sub_Z'_L2_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {ε C_tm : ℝ} (hε : 0 < ε) (_hCtm : 0 ≤ C_tm) (x : ℤ)
    (haN : posStartTime T N ≤ ε / 2)
    (hstep : (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ ε / 2)
    (h_tm : ∀ r₁ r₂ : ℝ, ε / 2 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ T →
      r₂ - r₁ ≤ T / ((N : ℝ) ^ 3) →
      Integrable (fun om ↦
        |Z' ((N : ℝ) ^ 2 * r₂) x om - Z' ((N : ℝ) ^ 2 * r₁) x om| ^ 2) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * r₂) x om - Z' ((N : ℝ) ^ 2 * r₁) x om| ^ 2 ∂μ ≤
        C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    {r : ℝ} (hr : r ∈ Icc ε T) :
    Integrable (fun om ↦
      |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ ∧
    ∫ om, |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂μ ≤
      4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
  let aN := posStartTime T N
  have haN_pos := posStartTime_pos hT N
  have haN_lt := posStartTime_lt hT N
  have hM : 1 ≤ N ^ 3 + 1 := by omega
  have hr_aN : r ∈ Icc aN T := ⟨haN.trans (by linarith [hr.1]), hr.2⟩
  obtain ⟨j, hj, hr_cell⟩ := exists_timeGridPt_mem_Icc haN_lt hM hr_aN
  let t₁ := timeGridPt aN T (N ^ 3 + 1) j
  let t₂ := timeGridPt aN T (N ^ 3 + 1) (j + 1)
  have ht₁_sub := timeGridPt_mem_Icc haN_lt.le hM (by omega : j ≤ N ^ 3 + 1)
  have ht₂_sub := timeGridPt_mem_Icc haN_lt.le hM (by omega : j + 1 ≤ N ^ 3 + 1)
  have ht_gap : t₂ - t₁ = (T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ) := by
    dsimp only [t₁, t₂]; rw [timeGridPt_sub_timeGridPt]; push_cast; ring
  have ht₁_ge : ε / 2 ≤ t₁ := by linarith [hr.1, hr_cell.2, ht_gap, hstep]
  have ht₂_ge : ε / 2 ≤ t₂ := by linarith [ht₁_ge, hr_cell.1, hr_cell.2]
  have hr_ge : ε / 2 ≤ r := by linarith [hr.1]
  have hgap : t₂ - t₁ ≤ T / ((N : ℝ) ^ 3) := by
    rw [ht_gap]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    calc (T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ T / ((N ^ 3 + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [haN_pos]) (by positivity)
      _ ≤ T / ((N : ℝ) ^ 3) := by
          refine div_le_div_of_nonneg_left hT.le (pow_pos hN_pos 3) ?_
          push_cast; linarith
  have hpt_eq : ∀ om : Ω, posUpgradedGridVal T N Z' r x om =
      (1 - (r - t₁) / ((T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ))) * Z' ((N : ℝ) ^ 2 * t₁) x om +
      ((r - t₁) / ((T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ))) * Z' ((N : ℝ) ^ 2 * t₂) x om :=
    fun om ↦ by
      have hp := piecewiseTimeInterp_apply_of_mem_Icc haN_lt hM
        (fun k ↦ ContinuousMap.const ℝ
          (Z' ((N : ℝ) ^ 2 * timeGridPt aN T (N ^ 3 + 1) k.1) x om)) hj
        (t := ⟨r, hr_aN⟩) hr_cell 0
      rw [piecewiseTimeInterp_apply] at hp; dsimp only [posUpgradedGridVal]
      simpa only [ContinuousMap.const_apply] using hp
  have hh_pos : 0 < (T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ) :=
    div_pos (sub_pos.mpr haN_lt) (by positivity)
  have hθ_nn : 0 ≤ (r - t₁) / ((T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hr_cell.1) hh_pos.le
  have hθ_le : (r - t₁) / ((T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one hh_pos]; linarith [hr_cell.2, ht_gap]
  have hpt_bd : ∀ om : Ω,
      |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ≤
        2 * |Z' ((N : ℝ) ^ 2 * r) x om - Z' ((N : ℝ) ^ 2 * t₁) x om| ^ 2 +
        2 * |Z' ((N : ℝ) ^ 2 * t₂) x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 := fun om ↦ by
    let θ := (r - t₁) / ((T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ))
    have hsub : posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om =
        (1 - θ) * (Z' ((N : ℝ) ^ 2 * t₁) x om - Z' ((N : ℝ) ^ 2 * r) x om) +
        θ * (Z' ((N : ℝ) ^ 2 * t₂) x om - Z' ((N : ℝ) ^ 2 * r) x om) := by
      rw [hpt_eq om]; ring
    have htri : |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ≤
        |Z' ((N : ℝ) ^ 2 * r) x om - Z' ((N : ℝ) ^ 2 * t₁) x om| +
        |Z' ((N : ℝ) ^ 2 * t₂) x om - Z' ((N : ℝ) ^ 2 * r) x om| := by
      rw [hsub]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ_le), abs_sub_comm]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      · rw [abs_mul, abs_of_nonneg hθ_nn]
        exact mul_le_of_le_one_left (abs_nonneg _) hθ_le
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) htri 2,
      sq_nonneg (|Z' ((N : ℝ) ^ 2 * r) x om - Z' ((N : ℝ) ^ 2 * t₁) x om| -
        |Z' ((N : ℝ) ^ 2 * t₂) x om - Z' ((N : ℝ) ^ 2 * r) x om|)]
  have hm_grid : AEMeasurable (fun om ↦ posUpgradedGridVal T N Z' r x om) μ :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ by
      have hk := timeGridPt_mem_Icc haN_lt.le hM (Nat.le_of_lt_succ k.2)
      exact (aemeasurable_Z'_of_upgraded hU ⟨haN_pos.le.trans hk.1, hk.2⟩ x).const_mul _
  have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hε.le.trans hr.1, hr.2⟩
  have hm_diff : AEStronglyMeasurable (fun om ↦
      |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ :=
    ((continuous_abs.measurable.comp_aemeasurable
      (hm_grid.sub (aemeasurable_Z'_of_upgraded hU hr0 x))).pow_const 2).aestronglyMeasurable
  have hb1 := h_tm t₁ r ht₁_ge hr_cell.1 hr.2 (by linarith [hr_cell.2, hgap])
  have hb2 := h_tm r t₂ hr_ge hr_cell.2 ht₂_sub.2 (by linarith [hr_cell.1, hgap])
  have hmaj : Integrable (fun om ↦
      2 * |Z' ((N : ℝ) ^ 2 * r) x om - Z' ((N : ℝ) ^ 2 * t₁) x om| ^ 2 +
      2 * |Z' ((N : ℝ) ^ 2 * t₂) x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ :=
    (hb1.1.const_mul 2).add (hb2.1.const_mul 2)
  have hint : Integrable (fun om ↦
      |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ :=
    hmaj.mono' hm_diff (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_bd om)
  refine ⟨hint, (integral_mono hint hmaj hpt_bd).trans ?_⟩
  rw [integral_add (hb1.1.const_mul 2) (hb2.1.const_mul 2),
    integral_const_mul, integral_const_mul]
  linarith [hb1.2, hb2.2]

lemma posUpgradedGridVal_L2_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {ε C_val C_tm : ℝ} (hε : 0 < ε) (_hCval : 0 ≤ C_val) (hCtm : 0 ≤ C_tm) (x : ℤ)
    (haN : posStartTime T N ≤ ε / 2)
    (hstep : (T - posStartTime T N) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ ε / 2)
    (h_val : ∀ r ∈ Icc (ε / 2) T,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂μ ≤ C_val)
    (h_tm : ∀ r₁ r₂ : ℝ, ε / 2 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ T →
      r₂ - r₁ ≤ T / ((N : ℝ) ^ 3) →
      Integrable (fun om ↦
        |Z' ((N : ℝ) ^ 2 * r₂) x om - Z' ((N : ℝ) ^ 2 * r₁) x om| ^ 2) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * r₂) x om - Z' ((N : ℝ) ^ 2 * r₁) x om| ^ 2 ∂μ ≤
        C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    {r : ℝ} (hr : r ∈ Icc ε T) :
    Integrable (fun om ↦ |posUpgradedGridVal T N Z' r x om| ^ 2) μ ∧
    ∫ om, |posUpgradedGridVal T N Z' r x om| ^ 2 ∂μ ≤ 2 * C_val + 8 * C_tm := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd := posZ'Grid_sub_Z'_L2_le hT hN hU hε hCtm x haN hstep h_tm hr
  have hv := h_val r ⟨by linarith [hr.1], hr.2⟩
  have haN_pos := posStartTime_pos hT N
  have haN_lt := posStartTime_lt hT N
  have hm_grid : AEMeasurable (fun om ↦ posUpgradedGridVal T N Z' r x om) μ :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ by
      have hk := timeGridPt_mem_Icc haN_lt.le (by omega : 1 ≤ N ^ 3 + 1) (Nat.le_of_lt_succ k.2)
      exact (aemeasurable_Z'_of_upgraded hU ⟨haN_pos.le.trans hk.1, hk.2⟩ x).const_mul _
  have hm_sq : AEStronglyMeasurable (fun om ↦ |posUpgradedGridVal T N Z' r x om| ^ 2) μ :=
    ((continuous_abs.measurable.comp_aemeasurable hm_grid).pow_const 2).aestronglyMeasurable
  have hpt : ∀ om, |posUpgradedGridVal T N Z' r x om| ^ 2 ≤
      2 * |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 +
      2 * |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 := fun om ↦ by
    have htri : |posUpgradedGridVal T N Z' r x om| ≤ |Z' ((N : ℝ) ^ 2 * r) x om| +
        |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| := by
      have hid := abs_add_le (Z' ((N : ℝ) ^ 2 * r) x om)
        (posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om)
      simpa only [add_sub_cancel] using hid
    have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 2
    nlinarith only [hpow, sq_nonneg (|Z' ((N : ℝ) ^ 2 * r) x om| -
      |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om|)]
  have hmaj : Integrable (fun om ↦ 2 * |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 +
      2 * |posUpgradedGridVal T N Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ :=
    (hv.1.const_mul 2).add (hd.1.const_mul 2)
  have hint := hmaj.mono' hm_sq (.of_forall fun om ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
  have hrp_le1 : (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  refine ⟨hint, (integral_mono hint hmaj hpt).trans ?_⟩
  rw [integral_add (hv.1.const_mul 2) (hd.1.const_mul 2),
    integral_const_mul, integral_const_mul]
  nlinarith [hv.2, hd.2, mul_le_mul_of_nonneg_left hrp_le1 hCtm]

end PosUpgradedBoundsAndError

end ProbabilityTheory.MicroscopicLimit
