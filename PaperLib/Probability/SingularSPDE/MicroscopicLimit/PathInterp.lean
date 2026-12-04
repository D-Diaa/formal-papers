module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.BoxProximity
public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.PathTightness

/-!
# Patched Continuous Space-Time Interpolants and Tightness

Defines the patched piecewise-linear space-time path approximations `patchedNearTimeInterp`
in $C([0, T], C(\mathbb{R}))$ and `patchedNarrowTimeInterp` in $C((0, T], C(\mathbb{R}))$,
establishes their almost-sure Borel measurability, proves sequential tightness and existence of
weakly convergent subsequences via `PathTightness`, and records compact-box proximity in
probability to the microscopic càdlàg trajectories.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

open PaperLib.ProbabilityTheory.MicroscopicLimit

namespace ProbabilityTheory.MicroscopicLimit

section Helpers

lemma aemeasurable_semimartingale_point
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} {P : ∀ N : ℕ, Measure (Ω N)}
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N) := by
  obtain ⟨_, _, hfd⟩ := hSemi.field_drift
  filter_upwards [hfd] with N hN s hs z
  have hτ : (N : ℝ) ^ 2 * s ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) hs.1, mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)⟩
  obtain ⟨⟨U, hUm, hUae⟩, _⟩ := (hN z).2.1 ((N : ℝ) ^ 2 * s) hτ
  exact (hUm.mono ((ℱ N).le _) le_rfl).aemeasurable.congr hUae.symm

lemma step_inv13_le_cstep_mul {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) ^ 13)⁻¹ ≤
      (2 / (b - a)) ^ 4 * ((b - a) / ((N ^ 3 + 1 : ℕ) : ℝ)) ^ 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hden_le : ((N ^ 3 + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 3 := by
    push_cast
    linarith [one_le_pow₀ hN_ge1 (n := 3)]
  have hden_pos : (0 : ℝ) < ((N ^ 3 + 1 : ℕ) : ℝ) := by positivity
  have hdiv_ge : (b - a) / (2 * (N : ℝ) ^ 3) ≤ (b - a) / ((N ^ 3 + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hba_pos.le hden_pos hden_le
  have hpow4 : ((b - a) / (2 * (N : ℝ) ^ 3)) ^ 4 ≤
      ((b - a) / ((N ^ 3 + 1 : ℕ) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hdiv_ge 4
  have h12 : ((N : ℝ) ^ 13)⁻¹ ≤ ((N : ℝ) ^ 12)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hN_ge1 (by omega : 12 ≤ 13))
  have heq : (2 / (b - a)) ^ 4 * ((b - a) / (2 * (N : ℝ) ^ 3)) ^ 4 = ((N : ℝ) ^ 12)⁻¹ := by
    field_simp [hN_pos.ne', hba_pos.ne']
  exact h12.trans (heq.symm.trans_le (mul_le_mul_of_nonneg_left hpow4 (by positivity)))

lemma exists_boxModulus_threshold {C₀ A_st a b K ε : ℝ}
    (hC₀ : 0 ≤ C₀) (hAst : 0 ≤ A_st) (hab : a < b) (_hK : 0 < K) (hε : 0 < ε) :
    ∃ M₀ L : ℝ, 0 < M₀ ∧ 0 < L ∧
      C₀ / M₀ ^ 32 + 8 * (max ((b - a) ^ 4) ((2 * K) ^ 8) * A_st) / L ^ 32 ≤ ε := by
  let B : ℝ := 8 * (max ((b - a) ^ 4) ((2 * K) ^ 8) * A_st)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (by norm_num) (mul_nonneg (le_max_of_le_left (by positivity)) hAst)
  let M₀ : ℝ := max 1 ((2 * (C₀ + 1)) / ε)
  let L : ℝ := max 1 ((2 * (B + 1)) / ε)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hM₀_pow : M₀ ≤ M₀ ^ 32 := le_self_pow₀ hM₀_ge1 (by norm_num)
  have hL_pow : L ≤ L ^ 32 := le_self_pow₀ hL_ge1 (by norm_num)
  have h1 : C₀ / M₀ ^ 32 ≤ ε / 2 := by
    have hM₀_ge : 2 * (C₀ + 1) / ε ≤ M₀ := le_max_right _ _
    have hC₀_le : C₀ ≤ (ε / 2) * M₀ := by
      have := (div_le_iff₀ hε).mp hM₀_ge
      linarith
    calc C₀ / M₀ ^ 32 ≤ C₀ / M₀ := div_le_div_of_nonneg_left hC₀ hM₀_pos hM₀_pow
      _ ≤ ((ε / 2) * M₀) / M₀ := div_le_div_of_nonneg_right hC₀_le hM₀_pos.le
      _ = ε / 2 := by field_simp [hM₀_pos.ne']
  have h2 : B / L ^ 32 ≤ ε / 2 := by
    have hL_ge : 2 * (B + 1) / ε ≤ L := le_max_right _ _
    have hB_le : B ≤ (ε / 2) * L := by
      have := (div_le_iff₀ hε).mp hL_ge
      linarith
    calc B / L ^ 32 ≤ B / L := div_le_div_of_nonneg_left hB hL_pos hL_pow
      _ ≤ ((ε / 2) * L) / L := div_le_div_of_nonneg_right hB_le hL_pos.le
      _ = ε / 2 := by field_simp [hL_pos.ne']
  refine ⟨M₀, L, hM₀_pos, hL_pos, ?_⟩
  dsimp only [B] at h2
  linarith

private lemma pow32_63_64_ge_half : (1 / 2 : ℝ) ≤ (63 / 64 : ℝ) ^ (32 : ℝ) := by
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 64 : ℝ) by norm_num) 32
  have hnat : (1 / 2 : ℝ) ≤ (63 / 64 : ℝ) ^ (32 : ℕ) := by
    rw [show (63 / 64 : ℝ) = 1 + -(1 / 64 : ℝ) by norm_num]; linarith
  simpa only [Real.rpow_ofNat] using hnat

private lemma two_rpow_neg2_lt_63_64_pow32 :
    (2 : ℝ) ^ (2 - (4 : ℝ)) < (63 / 64 : ℝ) ^ (32 : ℝ) := by
  have h2 : (2 : ℝ) ^ (2 - (4 : ℝ)) = 1 / 4 := by
    rw [show (2 - (4 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    norm_num
  linarith [pow32_63_64_ge_half]

private lemma boxModulus_geom32_le {a b K C₀ A_st M₀ L : ℝ} (hAst : 0 ≤ A_st)
    (hL : 0 < L) :
    C₀ / M₀ ^ (32 : ℝ) +
      4 * (max ((b - a) ^ (4 : ℝ)) ((2 * K) ^ (8 : ℝ)) * A_st) /
        (L ^ (32 : ℝ) * (1 - (2 : ℝ) ^ (2 - (4 : ℝ)) / (63 / 64 : ℝ) ^ (32 : ℝ))) ≤
    C₀ / M₀ ^ 32 + 8 * (max ((b - a) ^ 4) ((2 * K) ^ 8) * A_st) / L ^ 32 := by
  have h2 : (2 : ℝ) ^ (2 - (4 : ℝ)) = 1 / 4 := by
    rw [show (2 - (4 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    norm_num
  have hden_ge : 1 / 2 ≤ 1 - (1 / 4 : ℝ) / (63 / 64 : ℝ) ^ 32 := by
    have hpow := pow32_63_64_ge_half
    rw [Real.rpow_ofNat] at hpow
    have hdiv : (1 / 4 : ℝ) / (63 / 64 : ℝ) ^ 32 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hmax_nn : 0 ≤ max ((b - a) ^ 4) ((2 * K) ^ 8) * A_st :=
    mul_nonneg (le_max_of_le_left (by positivity)) hAst
  simp only [Real.rpow_ofNat]
  rw [h2]
  have hmain :
      4 * (max ((b - a) ^ 4) ((2 * K) ^ 8) * A_st) /
        (L ^ 32 * (1 - (1 / 4 : ℝ) / (63 / 64 : ℝ) ^ 32)) ≤
      8 * (max ((b - a) ^ 4) ((2 * K) ^ 8) * A_st) / L ^ 32 := by
    have hden_pos : 0 < L ^ 32 * (1 - (1 / 4 : ℝ) / (63 / 64 : ℝ) ^ 32) :=
      mul_pos (pow_pos hL 32) (by linarith)
    have hL32_pos : 0 < L ^ 32 := pow_pos hL 32
    rw [div_le_div_iff₀ hden_pos hL32_pos]
    have hmul : (1 / 2 : ℝ) * (8 * (max ((b - a) ^ 4) ((2 * K) ^ 8) * A_st) * L ^ 32) ≤
        (1 - (1 / 4 : ℝ) / (63 / 64 : ℝ) ^ 32) *
          (8 * (max ((b - a) ^ 4) ((2 * K) ^ 8) * A_st) * L ^ 32) :=
      mul_le_mul_of_nonneg_right hden_ge (by positivity)
    linarith
  linarith

end Helpers

section NearStationaryPatched

/-- Patched continuous piecewise-linear space-time interpolation on $[0, T]$ returning $0$ for
$N < N_0$ and `piecewiseTimeInterp 0 T (N ^ 3 + 1)` of rescaled spatial linear interpolations for
$N \ge N_0$. -/
noncomputable def patchedNearTimeInterp {Ω : ℕ → Type*} (T : ℝ)
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (N₀ N : ℕ) (om : Ω N) :
    C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
  if N₀ ≤ N then
    piecewiseTimeInterp 0 T (N ^ 3 + 1)
      (fun k ↦ spatialLinearInterp N
        (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om))
  else 0

/-- Definitional formula for `patchedNearTimeInterp`. -/
@[simp] lemma patchedNearTimeInterp_def {Ω : ℕ → Type*} (T : ℝ)
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (N₀ N : ℕ) (om : Ω N) :
    patchedNearTimeInterp T Z N₀ N om =
      if N₀ ≤ N then
        piecewiseTimeInterp 0 T (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om))
      else 0 := rfl

/-- Evaluation of `patchedNearTimeInterp` when `N₀ ≤ N`. -/
lemma patchedNearTimeInterp_of_le {Ω : ℕ → Type*} {T : ℝ}
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) {N₀ N : ℕ} (hN : N₀ ≤ N) (om : Ω N) :
    patchedNearTimeInterp T Z N₀ N om =
      piecewiseTimeInterp 0 T (N ^ 3 + 1)
        (fun k ↦ spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om)) :=
  ite_eq_left hN

/-- Almost-sure Borel measurability of `patchedNearTimeInterp` into $C([0, T], C(\mathbb{R}))$
whenever all grid-node values are a.e.-measurable for $N \ge N_0$. -/
theorem aemeasurable_patchedNearTimeInterp
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)}
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N)) (N : ℕ) :
    AEMeasurable (patchedNearTimeInterp T Z N₀ N) (P N) := by
  by_cases hN : N₀ ≤ N
  · have heq : patchedNearTimeInterp T Z N₀ N =
        fun om ↦ piecewiseTimeInterp 0 T (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om)) :=
      funext (patchedNearTimeInterp_of_le Z hN)
    rw [heq]
    refine aemeasurable_piecewiseTimeInterp (N ^ 3 + 1) N fun k z ↦ ?_
    exact hZ_am N hN _ (timeGridPt_mem_Icc hT.le (by omega) (Nat.le_of_lt_succ k.2)) z
  · have heq : patchedNearTimeInterp T Z N₀ N = fun _ ↦ 0 := funext fun om ↦ by
      simp [patchedNearTimeInterp_def, hN]
    rw [heq]
    exact measurable_const.aemeasurable

/-- Full-sequence tightness in $C([0, T], C(\mathbb{R}))$ of the laws of `patchedNearTimeInterp`
under the near-stationary microscopic SHE hypotheses. -/
theorem isTight_patchedNearTimeInterp
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N)) :
    IsTightMeasureSet {μ | ∃ N : ℕ,
      (((P N).map (patchedNearTimeInterp T Z N₀ N)) :
        Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) = μ} := by
  obtain ⟨κ, A_sp, A_tm, B_tm, C_32, hκ, hAsp, hAtm, hBtm, hC32, hSpTm_ev⟩ :=
    PaperLib.ProbabilityTheory.MicroscopicLimit.eventually_nearStationary_spaceTime_bounds
      hα hT hSemi hMom hInit
  let Zc := patchedNearTimeInterp T Z N₀
  have hZc_am : ∀ N, AEMeasurable (Zc N) (P N) :=
    aemeasurable_patchedNearTimeInterp hT hZ_am
  refine isTightMeasureSet_of_exhaustion_stages (nearStatBoxIncl T)
    (continuous_nearStatBoxIncl T) (isClosedEmbedding_restrictSeq_nearStat T) hZc_am ?_
  intro ε hε n
  let K : ℝ := (n : ℝ) + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  let c_step : ℝ := (2 / (T - 0)) ^ 4
  have hc_step : 0 ≤ c_step := by positivity
  let C₀ : ℝ := 2 ^ 33 * C_32 * Real.exp (32 * κ * (K + 2))
  let A_st : ℝ := 2 ^ 94 * (A_tm + B_tm * c_step + A_sp) * Real.exp (32 * κ * (K + 2))
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hAst : 0 ≤ A_st := by dsimp only [A_st]; positivity
  obtain ⟨M₀, L, hM₀, hL, hML_le⟩ :=
    exists_boxModulus_threshold hC₀ hAst hT hK (by positivity : 0 < ε * (1 / 2 : ℝ) ^ (n + 1))
  rw [sub_zero] at hML_le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hSpTm_ev
  refine ⟨max (max N₀ 1) N₁, boxModulusSet hT hK M₀ (fun k ↦ L * (63 / 64 : ℝ) ^ k),
    isCompact_boxModulusSet_geom hT hK M₀ L (63 / 64) (by norm_num) (by norm_num),
    fun N hN ↦ ?_⟩
  have hN_geN0 : N₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN_ge1 : 1 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  obtain ⟨_, h_val, h_sp, h_tm⟩ := hN₁ N ((le_max_right _ _).trans hN)
  let M : ℕ := N ^ 3 + 1
  have hM : 1 ≤ M := by omega
  let curryH : C(Icc (0 : ℝ) T × ℝ, ℝ) ≃ₜ C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
    @Homeomorph.curry (Icc (0 : ℝ) T) ℝ ℝ _ _ _ _ inferInstance
  let fIncl : C(NearStatBox T n, Icc (0 : ℝ) T × ℝ) :=
    ⟨nearStatBoxIncl T n, continuous_nearStatBoxIncl T n⟩
  let W : Ω N → C(NearStatBox T n, ℝ) := fun om ↦
    restrictSeq (nearStatBoxIncl T) (continuous_nearStatBoxIncl T) (curryH.symm (Zc N om)) n
  have hW_am : AEMeasurable W (P N) := by
    have hW_eq_comp :
        W = (fun g : C(Icc (0 : ℝ) T × ℝ, ℝ) ↦ g.comp fIncl) ∘ curryH.symm ∘ Zc N := by
      funext om; exact restrictSeq_def _ _ _ _
    rw [hW_eq_comp]
    exact ((ContinuousMap.continuous_precomp fIncl).comp curryH.symm.continuous).measurable
      |>.comp_aemeasurable (hZc_am N)
  have hW_eq : ∀ om (q : NearStatBox T n), W om q = Zc N om q.1 q.2.1 := fun om q ↦ by
    dsimp only [W, curryH]
    rw [restrictSeq_def, ContinuousMap.comp_apply]
    dsimp only [ContinuousMap.coe_mk]
    rw [nearStatBoxIncl_def]
    rfl
  let U : ℝ → ℤ → Ω N → ℝ := fun s z om ↦ Z N ((N : ℝ) ^ 2 * s) z om
  have hgrid : ∀ k : Fin (M + 1), timeGridPt 0 T M k.1 ∈ Icc (0 : ℝ) T := fun k ↦
    timeGridPt_mem_Icc hT.le hM (Nat.le_of_lt_succ k.2)
  have hU_m : ∀ k : Fin (M + 1), ∀ z : ℤ,
      AEMeasurable (U (timeGridPt 0 T M k.1) z) (P N) := fun k z ↦
    hZ_am N hN_geN0 _ (hgrid k) z
  have h_step : ((N : ℝ) ^ 13)⁻¹ ≤ c_step * ((T - 0) / (M : ℝ)) ^ 4 :=
    step_inv13_le_cstep_mul hT hN_ge1
  have h_val_int : ∀ k : Fin (M + 1), ∀ z : ℤ,
      Integrable (fun om ↦ |U (timeGridPt 0 T M k.1) z om| ^ 32) (P N) :=
    fun k z ↦ (h_val _ (hgrid k) z).1
  have h_val_bd : ∀ k : Fin (M + 1), ∀ z : ℤ,
      ∫ om, |U (timeGridPt 0 T M k.1) z om| ^ 32 ∂P N ≤
        C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) :=
    fun k z ↦ (h_val _ (hgrid k) z).2
  have h_sp_int : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
      Integrable (fun om ↦
        |U (timeGridPt 0 T M k.1) z' om -
          U (timeGridPt 0 T M k.1) z om| ^ 32) (P N) :=
    fun k z z' ↦ (h_sp _ (hgrid k) z z').1
  have h_sp_bd : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
      ∫ om, |U (timeGridPt 0 T M k.1) z' om -
          U (timeGridPt 0 T M k.1) z om| ^ 32 ∂P N ≤
        A_sp * (|(z' : ℝ) - (z : ℝ)| / (N : ℝ)) ^ 8 *
          (Real.exp (32 * κ * |(z' : ℝ)| / (N : ℝ)) +
            Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ))) :=
    fun k z z' ↦ (h_sp _ (hgrid k) z z').2
  have h_tm_int : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
      Integrable (fun om ↦
        |U (timeGridPt 0 T M k₂.1) z om -
          U (timeGridPt 0 T M k₁.1) z om| ^ 32) (P N) :=
    fun k₁ k₂ hk z ↦ (h_tm _ _ (hgrid k₁).1 (timeGridPt_mono hT.le M hk) (hgrid k₂).2 z).1
  have h_tm_bd : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
      ∫ om, |U (timeGridPt 0 T M k₂.1) z om -
          U (timeGridPt 0 T M k₁.1) z om| ^ 32 ∂P N ≤
        (A_tm * (timeGridPt 0 T M k₂.1 - timeGridPt 0 T M k₁.1) ^ 4 +
          B_tm * ((N : ℝ) ^ 13)⁻¹) *
          Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) :=
    fun k₁ k₂ hk z ↦ (h_tm _ _ (hgrid k₁).1 (timeGridPt_mono hT.le M hk) (hgrid k₂).2 z).2
  have hZc_eq : ∀ om, Zc N om = piecewiseTimeInterp 0 T M
      (fun k ↦ spatialLinearInterp N
        (U (timeGridPt 0 T M k.1) · om)) :=
    fun om ↦ patchedNearTimeInterp_of_le Z hN_geN0 om
  have hbox_pt : ∀ q₁ q₂ : NearStatBox T n,
      Integrable (fun om ↦ |W om q₁| ^ 32) (P N) ∧
      ∫ om, |W om q₁| ^ 32 ∂P N ≤ C₀ ∧
      Integrable (fun om ↦ |W om q₂ - W om q₁| ^ 32) (P N) ∧
      ∫ om, |W om q₂ - W om q₁| ^ 32 ∂P N ≤
        A_st * (|q₂.1.1 - q₁.1.1| ^ 4 + |q₂.2.1 - q₁.2.1| ^ 8) := fun q₁ q₂ ↦ by
    let w : ℤ → ℝ := fun z ↦ Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ))
    let W_bd : ℝ := Real.exp (32 * κ * (K + 1))
    have hw_nn : ∀ z : ℤ, 0 ≤ w z := fun z ↦ (Real.exp_pos _).le
    have hw_bd : ∀ z : ℤ, |(z : ℝ)| / (N : ℝ) ≤ K + 1 → w z ≤ W_bd := fun z hz ↦ by
      refine Real.exp_le_exp.mpr ?_
      simpa only [w, mul_div_assoc] using mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 32 * κ)
    have h_step' : B_tm * ((N : ℝ) ^ 13)⁻¹ ≤ (B_tm * c_step) * ((T - 0) / (M : ℝ)) ^ (4 : ℝ) := by
      rw [Real.rpow_ofNat, mul_assoc]
      exact mul_le_mul_of_nonneg_left h_step hBtm
    have h_val_int' : ∀ k : Fin (M + 1), ∀ z : ℤ,
        Integrable (fun om ↦ |U (timeGridPt 0 T M k.1) z om| ^ (32 : ℝ)) (P N) :=
      fun k z ↦ by simpa only [Real.rpow_ofNat] using h_val_int k z
    have h_val_bd' : ∀ k : Fin (M + 1), ∀ z : ℤ,
        ∫ om, |U (timeGridPt 0 T M k.1) z om| ^ (32 : ℝ) ∂P N ≤ C_32 * w z :=
      fun k z ↦ by simpa only [Real.rpow_ofNat] using h_val_bd k z
    have h_sp_int' : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
        Integrable (fun om ↦
          |U (timeGridPt 0 T M k.1) z' om - U (timeGridPt 0 T M k.1) z om| ^ (32 : ℝ)) (P N) :=
      fun k z z' ↦ by simpa only [Real.rpow_ofNat] using h_sp_int k z z'
    have h_sp_bd' : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
        ∫ om, |U (timeGridPt 0 T M k.1) z' om - U (timeGridPt 0 T M k.1) z om| ^ (32 : ℝ) ∂P N ≤
          A_sp * (|(z' : ℝ) - (z : ℝ)| / (N : ℝ)) ^ (8 : ℝ) * (w z' + w z) :=
      fun k z z' ↦ by simpa only [Real.rpow_ofNat] using h_sp_bd k z z'
    have h_tm_int' : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
        Integrable (fun om ↦
          |U (timeGridPt 0 T M k₂.1) z om - U (timeGridPt 0 T M k₁.1) z om| ^ (32 : ℝ)) (P N) :=
      fun k₁ k₂ hk z ↦ by simpa only [Real.rpow_ofNat] using h_tm_int k₁ k₂ hk z
    have h_tm_bd' : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
        ∫ om, |U (timeGridPt 0 T M k₂.1) z om - U (timeGridPt 0 T M k₁.1) z om| ^ (32 : ℝ) ∂P N ≤
          (A_tm * (timeGridPt 0 T M k₂.1 - timeGridPt 0 T M k₁.1) ^ (4 : ℝ) +
            B_tm * ((N : ℝ) ^ 13)⁻¹) * w z :=
      fun k₁ k₂ hk z ↦ by simpa only [Real.rpow_ofNat] using h_tm_bd k₁ k₂ hk z
    have hres := integral_piecewiseTimeInterp_spacetime_rpow_le (U := U) hT hM hN_ge1 hU_m
      (p := 32) (α := 4) (β := 8) (ε_step := B_tm * ((N : ℝ) ^ 13)⁻¹)
      (c_step := B_tm * c_step) (K := K) (W := W_bd)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hAsp hAtm hC32 (mul_nonneg hBtm hc_step) h_step' hw_nn hw_bd
      h_val_int' h_val_bd' h_sp_int' h_sp_bd' h_tm_int' h_tm_bd'
      q₁.1 q₂.1 q₁.2.2 q₂.2.2
    simp only [Real.rpow_ofNat] at hres
    simp_rw [hW_eq, hZc_eq]
    have hW_le : W_bd ≤ Real.exp (32 * κ * (K + 2)) := by
      refine Real.exp_le_exp.mpr ?_
      gcongr
      linarith
    have hC₀_dom : 4 * C_32 * W_bd ≤ C₀ := by
      dsimp only [C₀]
      calc 4 * C_32 * W_bd
          ≤ 2 ^ 33 * C_32 * W_bd := by gcongr; norm_num
        _ ≤ 2 ^ 33 * C_32 * Real.exp (32 * κ * (K + 2)) := by gcongr
    have hAst_dom :
        (2 : ℝ) ^ 32 *
          max (8 * (3 : ℝ) ^ 4)
            (max ((2 : ℝ) ^ (2 * (32 : ℝ) - (8 : ℝ) + 3)) (16 * (3 : ℝ) ^ 8)) *
          (A_tm + B_tm * c_step + A_sp) * W_bd ≤ A_st := by
      dsimp only [A_st]
      have hconst_le :
          (2 : ℝ) ^ 32 *
            max (8 * (3 : ℝ) ^ 4)
              (max ((2 : ℝ) ^ (2 * (32 : ℝ) - (8 : ℝ) + 3)) (16 * (3 : ℝ) ^ 8)) ≤
            2 ^ 94 := by
        rw [show (2 : ℝ) * (32 : ℝ) - (8 : ℝ) + 3 = ((59 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have hA_nn : 0 ≤ A_tm + B_tm * c_step + A_sp := by positivity
      calc (2 : ℝ) ^ 32 *
            max (8 * (3 : ℝ) ^ 4)
              (max ((2 : ℝ) ^ (2 * (32 : ℝ) - (8 : ℝ) + 3)) (16 * (3 : ℝ) ^ 8)) *
            (A_tm + B_tm * c_step + A_sp) * W_bd
          ≤ 2 ^ 94 * (A_tm + B_tm * c_step + A_sp) * W_bd := by gcongr
        _ ≤ 2 ^ 94 * (A_tm + B_tm * c_step + A_sp) * Real.exp (32 * κ * (K + 2)) := by gcongr
    have hdt_nn : 0 ≤ |q₂.1.1 - q₁.1.1| ^ 4 + |q₂.2.1 - q₁.2.1| ^ 8 := by positivity
    exact ⟨hres.1, hres.2.1.trans hC₀_dom, hres.2.2.1,
      hres.2.2.2.trans (mul_le_mul_of_nonneg_right hAst_dom hdt_nn)⟩
  have hpr := (probReal_boxModulusSet_geom_compl_le hT hK hW_am (p := 32) (α := 4) (β := 8)
    (by norm_num) (by norm_num) (by norm_num) hC₀ hAst hM₀ hL (r := 63 / 64) (by norm_num)
    two_rpow_neg2_lt_63_64_pow32
    (fun q ↦ by simpa only [Real.rpow_ofNat] using (hbox_pt q q).1)
    (fun q ↦ by simpa only [Real.rpow_ofNat] using (hbox_pt q q).2.1)
    (fun q₁ q₂ ↦ by simpa only [Real.rpow_ofNat] using (hbox_pt q₁ q₂).2.2.1)
    (fun q₁ q₂ ↦ by simpa only [Real.rpow_ofNat] using (hbox_pt q₁ q₂).2.2.2)).trans
    (boxModulus_geom32_le hAst hL)
  rw [sub_zero] at hpr
  exact hpr.trans hML_le

/-- Existence of a weakly convergent subsequence on $C([0, T], C(\mathbb{R}))$ for the laws of
`patchedNearTimeInterp`, together with compact-box proximity to `YPath` in probability. -/
theorem exists_subseq_tendsto_patchedNearTimeInterp
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)} {YPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace 0 T}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    (hPath : HasMicroscopicPathRealizationOn 0 T P Z YPath) :
    ∃ (N₀ : ℕ) (Zc : ∀ N : ℕ, Ω N → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
      (μN : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
      (ν : ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
      (φ : ℕ → ℕ),
      (∀ N, Zc N = patchedNearTimeInterp T Z N₀ N) ∧
      (∀ N, AEMeasurable (Zc N) (P N)) ∧
      (∀ N, (μN N : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) = (P N).map (Zc N)) ∧
      StrictMono φ ∧
      Tendsto (μN ∘ φ) atTop (𝓝 ν) ∧
      (∀ K δ : ℝ, 0 < K → 0 < δ →
        Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc (0 : ℝ) T) (x : ℝ), |x| ≤ K ∧
          δ < |Zc N om t x - YPath N om t x|}) atTop (𝓝 0)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (aemeasurable_semimartingale_point hSemi)
  let Zc := patchedNearTimeInterp T Z N₀
  have hZc_am : ∀ N, AEMeasurable (Zc N) (P N) :=
    aemeasurable_patchedNearTimeInterp hT hN₀
  let μN : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun N ↦
    ⟨(P N).map (Zc N), (Measure.isProbabilityMeasure_map_iff (hZc_am N)).mpr inferInstance⟩
  have htight : IsTightMeasureSet
      {x | ∃ N : ℕ, (μN N : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) = x} :=
    isTight_patchedNearTimeInterp hα hT hSemi hMom hInit hN₀
  obtain ⟨ν, φ, hφ, hlim⟩ := exists_subseq_tendsto_of_isTightMeasureSet μN htight
  obtain ⟨κ₁₆, hκ₁₆, C₁₆, hC₁₆, hMom32⟩ := hMom 16 (by omega)
  have hMom32' : ∀ᶠ N in atTop, ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * s) x om| ^ 32) (P N) ∧
      ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂P N ≤
        C₁₆ * Real.exp (32 * κ₁₆ * |(x : ℝ)| / (N : ℝ)) := by
    filter_upwards [hMom32] with N hN s hs x
    simpa only [show (2 * 16 : ℕ) = 32 by norm_num,
      show (2 : ℝ) * (16 : ℕ) = 32 by norm_num] using hN s hs x
  refine ⟨N₀, Zc, μN, ν, φ, fun _ ↦ rfl, hZc_am, fun _ ↦ rfl, hφ, hlim,
    fun K δ hK hδ ↦ ?_⟩
  have hbox := tendsto_probReal_piecewiseTimeInterp_box hT le_rfl hT le_rfl hSemi
    hPath.eq_interp hκ₁₆ hC₁₆ hMom32' hK hδ
  refine hbox.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  congr 2; ext om
  simp only [Zc, patchedNearTimeInterp_of_le Z hN om]

end NearStationaryPatched

section NarrowWedgePatched

/-- Positive-time patched continuous piecewise-linear space-time interpolation on $(0, T]$ returning
$0$ for $N < N_0$ and `piecewiseTimeInterpPos (T / (N + 2)) T (N ^ 3 + 1)` of rescaled spatial
linear interpolations for $N \ge N_0$. -/
noncomputable def patchedNarrowTimeInterp {Ω : ℕ → Type*} {T : ℝ} (hT : 0 < T)
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (N₀ N : ℕ) (om : Ω N) :
    C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
  if N₀ ≤ N then
    piecewiseTimeInterpPos (div_pos hT (by positivity : (0 : ℝ) < (N : ℝ) + 2))
      (div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) N])) (N ^ 3 + 1)
      (fun k ↦ spatialLinearInterp N
        (Z N ((N : ℝ) ^ 2 * timeGridPt (T / ((N : ℝ) + 2)) T (N ^ 3 + 1) k.1) · om))
  else 0

/-- Definitional formula for `patchedNarrowTimeInterp`. -/
@[simp] lemma patchedNarrowTimeInterp_def {Ω : ℕ → Type*} {T : ℝ} (hT : 0 < T)
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (N₀ N : ℕ) (om : Ω N) :
    patchedNarrowTimeInterp hT Z N₀ N om =
      if N₀ ≤ N then
        piecewiseTimeInterpPos (div_pos hT (by positivity : (0 : ℝ) < (N : ℝ) + 2))
          (div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) N])) (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z N ((N : ℝ) ^ 2 * timeGridPt (T / ((N : ℝ) + 2)) T (N ^ 3 + 1) k.1) · om))
      else 0 := rfl

/-- Evaluation of `patchedNarrowTimeInterp` when `N₀ ≤ N`. -/
lemma patchedNarrowTimeInterp_of_le {Ω : ℕ → Type*} {T : ℝ} (hT : 0 < T)
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) {N₀ N : ℕ} (hN : N₀ ≤ N) (om : Ω N) :
    patchedNarrowTimeInterp hT Z N₀ N om =
      piecewiseTimeInterpPos (div_pos hT (by positivity : (0 : ℝ) < (N : ℝ) + 2))
        (div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) N])) (N ^ 3 + 1)
        (fun k ↦ spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt (T / ((N : ℝ) + 2)) T (N ^ 3 + 1) k.1) · om)) :=
  ite_eq_left hN

/-- Almost-sure Borel measurability of `patchedNarrowTimeInterp` into $C((0, T], C(\mathbb{R}))$
whenever all grid-node values are a.e.-measurable for $N \ge N_0$. -/
theorem aemeasurable_patchedNarrowTimeInterp
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)}
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N)) (N : ℕ) :
    AEMeasurable (patchedNarrowTimeInterp hT Z N₀ N) (P N) := by
  by_cases hN : N₀ ≤ N
  · have heq : patchedNarrowTimeInterp hT Z N₀ N =
        fun om ↦ piecewiseTimeInterpPos
          (div_pos hT (by positivity : (0 : ℝ) < (N : ℝ) + 2))
          (div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) N])) (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z N ((N : ℝ) ^ 2 * timeGridPt (T / ((N : ℝ) + 2)) T (N ^ 3 + 1) k.1) · om)) :=
      funext (patchedNarrowTimeInterp_of_le hT Z hN)
    rw [heq]
    refine aemeasurable_piecewiseTimeInterpPos _ _ (N ^ 3 + 1) N fun k z ↦ ?_
    have haN_lt : T / ((N : ℝ) + 2) < T :=
      div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hk_mem : timeGridPt (T / ((N : ℝ) + 2)) T (N ^ 3 + 1) k.1 ∈
        Icc (T / ((N : ℝ) + 2)) T :=
      timeGridPt_mem_Icc haN_lt.le (by omega) (Nat.le_of_lt_succ k.2)
    have haN_nn : 0 ≤ T / ((N : ℝ) + 2) := by positivity
    exact hZ_am N hN _ ⟨haN_nn.trans hk_mem.1, hk_mem.2⟩ z
  · have heq : patchedNarrowTimeInterp hT Z N₀ N = fun _ ↦ 0 := funext fun om ↦ by
      simp [patchedNarrowTimeInterp_def, hN]
    rw [heq]
    exact measurable_const.aemeasurable

/-- Full-sequence tightness in $C((0, T], C(\mathbb{R}))$ of the laws of
`patchedNarrowTimeInterp` under the narrow-wedge microscopic SHE hypotheses. -/
theorem isTight_patchedNarrowTimeInterp
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N)) :
    IsTightMeasureSet {μ | ∃ N : ℕ,
      (((P N).map (patchedNarrowTimeInterp hT Z N₀ N)) :
        Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) = μ} := by
  let Zc := patchedNarrowTimeInterp hT Z N₀
  have hZc_am : ∀ N, AEMeasurable (Zc N) (P N) :=
    aemeasurable_patchedNarrowTimeInterp hT hZ_am
  have hpol : PolishSpace C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := polishSpace_narrowWedgeCont hT
  refine isTightMeasureSet_of_exhaustion_stages (narrowWedgeBoxIncl hT)
    (continuous_narrowWedgeBoxIncl hT) (isClosedEmbedding_restrictSeq_narrowWedge hT) hZc_am ?_
  intro ε_prob hε_prob n
  let ε : ℝ := T / ((n : ℝ) + 2)
  have hε : 0 < ε := div_pos hT (by positivity)
  have hεT : ε < T := div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrMin : 0 < ε / 2 := half_pos hε
  have hrMin_le : ε / 2 ≤ T := le_trans (by linarith) hεT.le
  obtain ⟨κ, A_sp, A_tm, B_tm, C_32, hκ, hAsp, hAtm, hBtm, hC32, hSpTm_ev⟩ :=
    PaperLib.ProbabilityTheory.MicroscopicLimit.eventually_narrowWedge_spaceTime_bounds
      hα hT hSemi hMom hrMin hrMin_le
  let K : ℝ := (n : ℝ) + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  let c_step : ℝ := (2 / (T - ε / 2)) ^ 4
  have hc_step : 0 ≤ c_step := by positivity
  let C₀ : ℝ := 2 ^ 33 * C_32 * Real.exp (32 * κ * (K + 2))
  let A_st : ℝ := 2 ^ 94 * (A_tm + B_tm * c_step + A_sp) * Real.exp (32 * κ * (K + 2))
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hAst : 0 ≤ A_st := by dsimp only [A_st]; positivity
  obtain ⟨M₀, L, hM₀, hL, hML_le⟩ :=
    exists_boxModulus_threshold hC₀ hAst hεT hK
      (by positivity : 0 < ε_prob * (1 / 2 : ℝ) ^ (n + 1))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hSpTm_ev
  let N_thr : ℕ := max (max N₀ (max N₁ (2 * (n + 2)))) (Nat.ceil (2 * T / ε) + 1)
  refine ⟨N_thr, boxModulusSet hεT hK M₀ (fun k ↦ L * (63 / 64 : ℝ) ^ k),
    isCompact_boxModulusSet_geom hεT hK M₀ L (63 / 64) (by norm_num) (by norm_num),
    fun N hN ↦ ?_⟩
  have hN_geN0 : N₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN_geN1 : N₁ ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hN_ge2n : 2 * (n + 2) ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hN_geCeil : Nat.ceil (2 * T / ε) + 1 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hN_ge1, h_val, h_sp, h_tm⟩ := hN₁ N hN_geN1
  let aN : ℝ := T / ((N : ℝ) + 2)
  have haN_pos : 0 < aN := div_pos hT (by positivity)
  have haN_lt : aN < T := div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have haN_le_half : aN ≤ ε / 2 := by
    have h2n : (2 * ((n : ℝ) + 2)) ≤ (N : ℝ) + 2 := by
      have h' : ((2 * (n + 2) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2n
      push_cast at h'
      linarith
    calc aN = T / ((N : ℝ) + 2) := rfl
      _ ≤ T / (2 * ((n : ℝ) + 2)) :=
          div_le_div_of_nonneg_left hT.le (by positivity) h2n
      _ = ε / 2 := by dsimp only [ε]; rw [mul_comm 2, div_mul_eq_div_div]
  have haN_le_ε : aN ≤ ε := haN_le_half.trans (by linarith)
  let M : ℕ := N ^ 3 + 1
  have hM : 1 ≤ M := by omega
  have hgap_half : (T - aN) / (M : ℝ) ≤ ε / 2 := by
    have h1 : 2 * T / ε ≤ (N : ℝ) :=
      (Nat.le_ceil (2 * T / ε)).trans (by exact_mod_cast (by omega : Nat.ceil (2 * T / ε) ≤ N))
    have h2 : T ≤ (ε / 2) * (N : ℝ) := by
      have := (div_le_iff₀ hε).mp h1
      linarith
    have hN_le_M : (N : ℝ) ≤ (M : ℝ) := by
      have : N ≤ M := by
        dsimp only [M]
        nlinarith [Nat.le_self_pow (by omega : 3 ≠ 0) N]
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    calc T - aN ≤ T := by linarith [haN_pos]
      _ ≤ (ε / 2) * (N : ℝ) := h2
      _ ≤ (ε / 2) * (M : ℝ) := mul_le_mul_of_nonneg_left hN_le_M (by positivity)
  let Utilde : ℝ → ℤ → Ω N → ℝ :=
    fun s z om ↦ Z N ((N : ℝ) ^ 2 * max s (ε / 2)) z om
  have hmax_mem : ∀ s : ℝ, s ≤ T → max s (ε / 2) ∈ Icc (ε / 2) T := fun s hs ↦
    ⟨le_max_right _ _, max_le hs hrMin_le⟩
  have hmax_0T : ∀ s : ℝ, s ≤ T → max s (ε / 2) ∈ Icc (0 : ℝ) T := fun s hs ↦
    ⟨hrMin.le.trans (hmax_mem s hs).1, (hmax_mem s hs).2⟩
  have hgrid_leT : ∀ k : Fin (M + 1), timeGridPt aN T M k.1 ≤ T := fun k ↦
    (timeGridPt_mem_Icc haN_lt.le hM (Nat.le_of_lt_succ k.2)).2
  have hU_m : ∀ k : Fin (M + 1), ∀ z : ℤ,
      AEMeasurable (Utilde (timeGridPt aN T M k.1) z) (P N) := fun k z ↦
    hZ_am N hN_geN0 _ (hmax_0T _ (hgrid_leT k)) z
  have hc_step_le : ((N : ℝ) ^ 13)⁻¹ ≤ c_step * ((T - aN) / (M : ℝ)) ^ 4 := by
    have h1 := step_inv13_le_cstep_mul (show aN < T from haN_lt) hN_ge1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left zero_le_two (by linarith : 0 < T - ε / 2)
        (by linarith [haN_le_half])) 4
  have h_val_int : ∀ k : Fin (M + 1), ∀ z : ℤ,
      Integrable (fun om ↦ |Utilde (timeGridPt aN T M k.1) z om| ^ 32) (P N) :=
    fun k z ↦ (h_val _ (hmax_mem _ (hgrid_leT k)) z).1
  have h_val_bd : ∀ k : Fin (M + 1), ∀ z : ℤ,
      ∫ om, |Utilde (timeGridPt aN T M k.1) z om| ^ 32 ∂P N ≤
        C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) :=
    fun k z ↦ (h_val _ (hmax_mem _ (hgrid_leT k)) z).2
  have h_sp_int : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
      Integrable (fun om ↦
        |Utilde (timeGridPt aN T M k.1) z' om -
          Utilde (timeGridPt aN T M k.1) z om| ^ 32) (P N) :=
    fun k z z' ↦ (h_sp _ (hmax_mem _ (hgrid_leT k)) z z').1
  have h_sp_bd : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
      ∫ om, |Utilde (timeGridPt aN T M k.1) z' om -
          Utilde (timeGridPt aN T M k.1) z om| ^ 32 ∂P N ≤
        A_sp * (|(z' : ℝ) - (z : ℝ)| / (N : ℝ)) ^ 8 *
          (Real.exp (32 * κ * |(z' : ℝ)| / (N : ℝ)) +
            Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ))) :=
    fun k z z' ↦ (h_sp _ (hmax_mem _ (hgrid_leT k)) z z').2
  have hmax_mono : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 →
      max (timeGridPt aN T M k₁.1) (ε / 2) ≤ max (timeGridPt aN T M k₂.1) (ε / 2) :=
    fun k₁ k₂ hk ↦ max_le_max (timeGridPt_mono haN_lt.le M hk) le_rfl
  have hmax_sub_le : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 →
      max (timeGridPt aN T M k₂.1) (ε / 2) - max (timeGridPt aN T M k₁.1) (ε / 2) ≤
        timeGridPt aN T M k₂.1 - timeGridPt aN T M k₁.1 := fun k₁ k₂ hk ↦ by
    have hle := timeGridPt_mono haN_lt.le M hk
    rcases le_total (timeGridPt aN T M k₁.1) (ε / 2) with h1 | h1 <;>
      rcases le_total (timeGridPt aN T M k₂.1) (ε / 2) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; linarith
    · rw [max_eq_right h1, max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_right h2]; linarith
    · rw [max_eq_left h1, max_eq_left h2]
  have h_tm_int : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
      Integrable (fun om ↦
        |Utilde (timeGridPt aN T M k₂.1) z om -
          Utilde (timeGridPt aN T M k₁.1) z om| ^ 32) (P N) := fun k₁ k₂ hk z ↦
    (h_tm _ _ (hmax_mem _ (hgrid_leT k₁)).1 (hmax_mono k₁ k₂ hk)
      (hmax_mem _ (hgrid_leT k₂)).2 z).1
  have h_tm_bd : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
      ∫ om, |Utilde (timeGridPt aN T M k₂.1) z om -
          Utilde (timeGridPt aN T M k₁.1) z om| ^ 32 ∂P N ≤
        (A_tm * (timeGridPt aN T M k₂.1 - timeGridPt aN T M k₁.1) ^ 4 +
          B_tm * ((N : ℝ) ^ 13)⁻¹) *
          Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) := fun k₁ k₂ hk z ↦ by
    have h1 := (h_tm _ _ (hmax_mem _ (hgrid_leT k₁)).1 (hmax_mono k₁ k₂ hk)
      (hmax_mem _ (hgrid_leT k₂)).2 z).2
    refine h1.trans ?_
    have hd_nn : 0 ≤ max (timeGridPt aN T M k₂.1) (ε / 2) -
        max (timeGridPt aN T M k₁.1) (ε / 2) := sub_nonneg.mpr (hmax_mono k₁ k₂ hk)
    have hpow := pow_le_pow_left₀ hd_nn (hmax_sub_le k₁ k₂ hk) 4
    gcongr
  let ZcPos_clamp : Ω N → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦
    piecewiseTimeInterpPos haN_pos haN_lt M
      (fun k ↦ spatialLinearInterp N (Utilde (timeGridPt aN T M k.1) · om))
  have hZc_agree : ∀ om (t : Ioc (0 : ℝ) T), t.1 ∈ Icc ε T →
      Zc N om t = ZcPos_clamp om t := fun om t ht ↦ by
    have ht_ge_aN : aN ≤ t.1 := haN_le_ε.trans ht.1
    have h_l : Zc N om t = piecewiseTimeInterp aN T M
        (fun k ↦ spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T M k.1) · om))
        ⟨t.1, ht_ge_aN, ht.2⟩ := by
      dsimp only [Zc]
      rw [patchedNarrowTimeInterp_of_le hT Z hN_geN0 om]
      exact piecewiseTimeInterpPos_apply_of_le haN_pos haN_lt M _ ht_ge_aN
    have h_r : ZcPos_clamp om t = piecewiseTimeInterp aN T M
        (fun k ↦ spatialLinearInterp N (Utilde (timeGridPt aN T M k.1) · om))
        ⟨t.1, ht_ge_aN, ht.2⟩ :=
      piecewiseTimeInterpPos_apply_of_le haN_pos haN_lt M _ ht_ge_aN
    rw [h_l, h_r]
    obtain ⟨j, hj, ht_cell⟩ := exists_timeGridPt_mem_Icc haN_lt (by omega : 1 ≤ M)
      ⟨ht_ge_aN, ht.2⟩
    have hgap_j : timeGridPt aN T M (j + 1) - timeGridPt aN T M j = (T - aN) / (M : ℝ) := by
      rw [timeGridPt_sub_timeGridPt]; push_cast; ring
    have hj_ge : ε / 2 ≤ timeGridPt aN T M j := by linarith [ht.1, ht_cell.2, hgap_j, hgap_half]
    have hjp1_ge : ε / 2 ≤ timeGridPt aN T M (j + 1) :=
      hj_ge.trans (timeGridPt_mono haN_lt.le M (Nat.le_succ j))
    ext x
    rw [piecewiseTimeInterp_apply_of_mem_Icc haN_lt hM _ hj ht_cell x,
      piecewiseTimeInterp_apply_of_mem_Icc haN_lt hM _ hj ht_cell x]
    have hU_j : Utilde (timeGridPt aN T M j) = Z N ((N : ℝ) ^ 2 * timeGridPt aN T M j) := by
      funext z om'; dsimp only [Utilde]; rw [max_eq_left hj_ge]
    have hU_jp1 : Utilde (timeGridPt aN T M (j + 1)) =
        Z N ((N : ℝ) ^ 2 * timeGridPt aN T M (j + 1)) := by
      funext z om'; dsimp only [Utilde]; rw [max_eq_left hjp1_ge]
    simp only [hU_j, hU_jp1]
  let curryH : C(Ioc (0 : ℝ) T × ℝ, ℝ) ≃ₜ C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
    @Homeomorph.curry (Ioc (0 : ℝ) T) ℝ ℝ _ _ _ _ inferInstance
  let fIncl : C(NarrowWedgeBox T n, Ioc (0 : ℝ) T × ℝ) :=
    ⟨narrowWedgeBoxIncl hT n, continuous_narrowWedgeBoxIncl hT n⟩
  let W : Ω N → C(NarrowWedgeBox T n, ℝ) := fun om ↦
    restrictSeq (narrowWedgeBoxIncl hT) (continuous_narrowWedgeBoxIncl hT)
      (curryH.symm (Zc N om)) n
  have hW_am : AEMeasurable W (P N) := by
    have hW_eq_comp :
        W = (fun g : C(Ioc (0 : ℝ) T × ℝ, ℝ) ↦ g.comp fIncl) ∘ curryH.symm ∘ Zc N := by
      funext om; exact restrictSeq_def _ _ _ _
    rw [hW_eq_comp]
    exact ((ContinuousMap.continuous_precomp fIncl).comp curryH.symm.continuous).measurable
      |>.comp_aemeasurable (hZc_am N)
  have hW_eq : ∀ om (q : NarrowWedgeBox T n),
      W om q =
        ZcPos_clamp om ⟨q.1.1, lt_of_lt_of_le hε q.1.2.1, q.1.2.2⟩ q.2.1 := fun om q ↦ by
    have h1 : W om q = Zc N om ⟨q.1.1, lt_of_lt_of_le hε q.1.2.1, q.1.2.2⟩ q.2.1 := by
      dsimp only [W, curryH]
      rw [restrictSeq_def, ContinuousMap.comp_apply]
      dsimp only [ContinuousMap.coe_mk]
      rw [narrowWedgeBoxIncl_def]
      rfl
    rw [h1, hZc_agree om ⟨q.1.1, lt_of_lt_of_le hε q.1.2.1, q.1.2.2⟩ q.1.2]
  have hbox_pt : ∀ q₁ q₂ : NarrowWedgeBox T n,
      Integrable (fun om ↦ |W om q₁| ^ 32) (P N) ∧
      ∫ om, |W om q₁| ^ 32 ∂P N ≤ C₀ ∧
      Integrable (fun om ↦ |W om q₂ - W om q₁| ^ 32) (P N) ∧
      ∫ om, |W om q₂ - W om q₁| ^ 32 ∂P N ≤
        A_st * (|q₂.1.1 - q₁.1.1| ^ 4 + |q₂.2.1 - q₁.2.1| ^ 8) := fun q₁ q₂ ↦ by
    let w : ℤ → ℝ := fun z ↦ Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ))
    let W_bd : ℝ := Real.exp (32 * κ * (K + 1))
    have hw_nn : ∀ z : ℤ, 0 ≤ w z := fun z ↦ (Real.exp_pos _).le
    have hw_bd : ∀ z : ℤ, |(z : ℝ)| / (N : ℝ) ≤ K + 1 → w z ≤ W_bd := fun z hz ↦ by
      refine Real.exp_le_exp.mpr ?_
      simpa only [w, mul_div_assoc] using mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 32 * κ)
    have hc_step_le' :
        B_tm * ((N : ℝ) ^ 13)⁻¹ ≤ (B_tm * c_step) * ((T - aN) / (M : ℝ)) ^ (4 : ℝ) := by
      rw [Real.rpow_ofNat, mul_assoc]
      exact mul_le_mul_of_nonneg_left hc_step_le hBtm
    have h_val_int' : ∀ k : Fin (M + 1), ∀ z : ℤ,
        Integrable (fun om ↦ |Utilde (timeGridPt aN T M k.1) z om| ^ (32 : ℝ)) (P N) :=
      fun k z ↦ by simpa only [Real.rpow_ofNat] using h_val_int k z
    have h_val_bd' : ∀ k : Fin (M + 1), ∀ z : ℤ,
        ∫ om, |Utilde (timeGridPt aN T M k.1) z om| ^ (32 : ℝ) ∂P N ≤ C_32 * w z :=
      fun k z ↦ by simpa only [Real.rpow_ofNat] using h_val_bd k z
    have h_sp_int' : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
        Integrable (fun om ↦
          |Utilde (timeGridPt aN T M k.1) z' om -
            Utilde (timeGridPt aN T M k.1) z om| ^ (32 : ℝ)) (P N) :=
      fun k z z' ↦ by simpa only [Real.rpow_ofNat] using h_sp_int k z z'
    have h_sp_bd' : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
        ∫ om, |Utilde (timeGridPt aN T M k.1) z' om -
            Utilde (timeGridPt aN T M k.1) z om| ^ (32 : ℝ) ∂P N ≤
          A_sp * (|(z' : ℝ) - (z : ℝ)| / (N : ℝ)) ^ (8 : ℝ) * (w z' + w z) :=
      fun k z z' ↦ by simpa only [Real.rpow_ofNat] using h_sp_bd k z z'
    have h_tm_int' : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
        Integrable (fun om ↦
          |Utilde (timeGridPt aN T M k₂.1) z om -
            Utilde (timeGridPt aN T M k₁.1) z om| ^ (32 : ℝ)) (P N) :=
      fun k₁ k₂ hk z ↦ by simpa only [Real.rpow_ofNat] using h_tm_int k₁ k₂ hk z
    have h_tm_bd' : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
        ∫ om, |Utilde (timeGridPt aN T M k₂.1) z om -
            Utilde (timeGridPt aN T M k₁.1) z om| ^ (32 : ℝ) ∂P N ≤
          (A_tm * (timeGridPt aN T M k₂.1 - timeGridPt aN T M k₁.1) ^ (4 : ℝ) +
            B_tm * ((N : ℝ) ^ 13)⁻¹) * w z :=
      fun k₁ k₂ hk z ↦ by simpa only [Real.rpow_ofNat] using h_tm_bd k₁ k₂ hk z
    have hres := integral_piecewiseTimeInterpPos_spacetime_rpow_le haN_pos haN_le_ε hεT
      hM hN_ge1 hU_m
      (p := 32) (α := 4) (β := 8) (ε_step := B_tm * ((N : ℝ) ^ 13)⁻¹)
      (c_step := B_tm * c_step) (K := K) (W := W_bd)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hAsp hAtm hC32 (mul_nonneg hBtm hc_step) hc_step_le' hw_nn hw_bd
      h_val_int' h_val_bd' h_sp_int' h_sp_bd' h_tm_int' h_tm_bd'
      ⟨q₁.1.1, lt_of_lt_of_le hε q₁.1.2.1, q₁.1.2.2⟩
      ⟨q₂.1.1, lt_of_lt_of_le hε q₂.1.2.1, q₂.1.2.2⟩ q₁.1.2 q₂.1.2 q₁.2.2 q₂.2.2
    simp only [Real.rpow_ofNat] at hres
    simp_rw [hW_eq]
    have hW_le : W_bd ≤ Real.exp (32 * κ * (K + 2)) := by
      refine Real.exp_le_exp.mpr ?_
      gcongr
      linarith
    have hC₀_dom : 4 * C_32 * W_bd ≤ C₀ := by
      dsimp only [C₀]
      calc 4 * C_32 * W_bd
          ≤ 2 ^ 33 * C_32 * W_bd := by gcongr; norm_num
        _ ≤ 2 ^ 33 * C_32 * Real.exp (32 * κ * (K + 2)) := by gcongr
    have hAst_dom :
        (2 : ℝ) ^ 32 *
          max (8 * (3 : ℝ) ^ 4)
            (max ((2 : ℝ) ^ (2 * (32 : ℝ) - (8 : ℝ) + 3)) (16 * (3 : ℝ) ^ 8)) *
          (A_tm + B_tm * c_step + A_sp) * W_bd ≤ A_st := by
      dsimp only [A_st]
      have hconst_le :
          (2 : ℝ) ^ 32 *
            max (8 * (3 : ℝ) ^ 4)
              (max ((2 : ℝ) ^ (2 * (32 : ℝ) - (8 : ℝ) + 3)) (16 * (3 : ℝ) ^ 8)) ≤
            2 ^ 94 := by
        rw [show (2 : ℝ) * (32 : ℝ) - (8 : ℝ) + 3 = ((59 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have hA_nn : 0 ≤ A_tm + B_tm * c_step + A_sp := by positivity
      calc (2 : ℝ) ^ 32 *
            max (8 * (3 : ℝ) ^ 4)
              (max ((2 : ℝ) ^ (2 * (32 : ℝ) - (8 : ℝ) + 3)) (16 * (3 : ℝ) ^ 8)) *
            (A_tm + B_tm * c_step + A_sp) * W_bd
          ≤ 2 ^ 94 * (A_tm + B_tm * c_step + A_sp) * W_bd := by gcongr
        _ ≤ 2 ^ 94 * (A_tm + B_tm * c_step + A_sp) * Real.exp (32 * κ * (K + 2)) := by gcongr
    have hdt_nn : 0 ≤ |q₂.1.1 - q₁.1.1| ^ 4 + |q₂.2.1 - q₁.2.1| ^ 8 := by positivity
    exact ⟨hres.1, hres.2.1.trans hC₀_dom, hres.2.2.1,
      hres.2.2.2.trans (mul_le_mul_of_nonneg_right hAst_dom hdt_nn)⟩
  have hpr := (probReal_boxModulusSet_geom_compl_le hεT hK hW_am (p := 32) (α := 4) (β := 8)
    (by norm_num) (by norm_num) (by norm_num) hC₀ hAst hM₀ hL (r := 63 / 64) (by norm_num)
    two_rpow_neg2_lt_63_64_pow32
    (fun q ↦ by simpa only [Real.rpow_ofNat] using (hbox_pt q q).1)
    (fun q ↦ by simpa only [Real.rpow_ofNat] using (hbox_pt q q).2.1)
    (fun q₁ q₂ ↦ by simpa only [Real.rpow_ofNat] using (hbox_pt q₁ q₂).2.2.1)
    (fun q₁ q₂ ↦ by simpa only [Real.rpow_ofNat] using (hbox_pt q₁ q₂).2.2.2)).trans
    (boxModulus_geom32_le hAst hL)
  exact hpr.trans hML_le

/-- Existence of a weakly convergent subsequence on $C((0, T], C(\mathbb{R}))$ for the laws of
`patchedNarrowTimeInterp`, together with compact-box proximity on every $[\varepsilon, T]$ to
`YPath`. -/
theorem exists_subseq_tendsto_patchedNarrowTimeInterp
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {YPath : ∀ N : ℕ, Ω N → LinePosSkorokhodSpace T}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hPath : HasMicroscopicPosPathRealization T P Z YPath) :
    ∃ (N₀ : ℕ) (Zc : ∀ N : ℕ, Ω N → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
      (μN : ℕ → ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
      (ν : ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
      (φ : ℕ → ℕ),
      (∀ N, Zc N = patchedNarrowTimeInterp hT Z N₀ N) ∧
      (∀ N, AEMeasurable (Zc N) (P N)) ∧
      (∀ N, (μN N : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) = (P N).map (Zc N)) ∧
      StrictMono φ ∧
      Tendsto (μN ∘ φ) atTop (𝓝 ν) ∧
      (∀ (ε : ℝ) (hε : 0 < ε), ε < T → ∀ K δ : ℝ, 0 < K → 0 < δ →
        Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc ε T) (x : ℝ), |x| ≤ K ∧
          δ < |Zc N om ⟨t.1, hε.trans_le t.2.1, t.2.2⟩ x -
            (YPath N om).restrictIcc hε t x|}) atTop (𝓝 0)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (aemeasurable_semimartingale_point hSemi)
  let Zc := patchedNarrowTimeInterp hT Z N₀
  have hZc_am : ∀ N, AEMeasurable (Zc N) (P N) :=
    aemeasurable_patchedNarrowTimeInterp hT hN₀
  have hpol : PolishSpace C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := polishSpace_narrowWedgeCont hT
  let μN : ℕ → ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun N ↦
    ⟨(P N).map (Zc N), (Measure.isProbabilityMeasure_map_iff (hZc_am N)).mpr inferInstance⟩
  have htight : IsTightMeasureSet
      {x | ∃ N : ℕ, (μN N : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) = x} :=
    isTight_patchedNarrowTimeInterp hα hT hSemi hMom hN₀
  obtain ⟨ν, φ, hφ, hlim⟩ := exists_subseq_tendsto_of_isTightMeasureSet μN htight
  refine ⟨N₀, Zc, μN, ν, φ, fun _ ↦ rfl, hZc_am, fun _ ↦ rfl, hφ, hlim,
    fun ε hε hεT K δ hK hδ ↦ ?_⟩
  have hbox := tendsto_probReal_piecewiseTimeInterpPos_box hT hSemi hMom hPath.eq_interp
    hε hεT hK hδ
  refine hbox.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  congr 2; ext om
  simp only [Zc, patchedNarrowTimeInterp_of_le hT Z hN om]

end NarrowWedgePatched

end ProbabilityTheory.MicroscopicLimit
