module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.CompactPaths

import PaperLib.Probability.SingularSPDE.MicroscopicLimit.IntervalBounds

/-!
# Time-Grid Increment Bounds and Compact-Box Proximity in Probability

Establishes uniform-in-`N` $L^p$ (`1 ≤ p`) temporal and combined space-time increment bounds with
arbitrary Hölder exponents $(\alpha, \beta)$ and spatial weights for `piecewiseTimeInterp` and
`piecewiseTimeInterpPos`, shows almost-sure measurability via countable grid modifications, and
proves compact-box proximity in probability to lattice càdlàg paths via
`exists_interval_osc_bound_of_upgraded`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

open ProbabilityTheory ProbabilityTheory.MicroscopicLimit

namespace PaperLib.ProbabilityTheory.MicroscopicLimit

section TimeIncrementBounds

private lemma floor_add_one_abs_div_le {N : ℕ} (hN : 1 ≤ N) {K x : ℝ} (hx : |x| ≤ K) :
    ∀ y ∈ ({⌊(N : ℝ) * x⌋, ⌊(N : ℝ) * x⌋ + 1} : Finset ℤ), |(y : ℝ)| / (N : ℝ) ≤ K + 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNx : |(N : ℝ) * x| ≤ (N : ℝ) * K := by
    rw [abs_mul, abs_of_nonneg hN_pos.le]; exact mul_le_mul_of_nonneg_left hx hN_pos.le
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  have hlo : -(|(N : ℝ) * x| + 1) ≤ (y : ℝ) := by
    rcases hy with rfl | rfl <;>
      [skip; push_cast] <;>
      linarith [Int.sub_one_lt_floor ((N : ℝ) * x), neg_abs_le ((N : ℝ) * x)]
  have hhi : (y : ℝ) ≤ |(N : ℝ) * x| + 1 := by
    rcases hy with rfl | rfl <;>
      [skip; push_cast] <;>
      linarith [Int.floor_le ((N : ℝ) * x), le_abs_self ((N : ℝ) * x)]
  rw [div_le_iff₀ hN_pos]
  nlinarith [abs_le.mpr ⟨hlo, hhi⟩, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]

private lemma abs_convex_rpow_le {p : ℝ} (hp : 0 ≤ p) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a b : ℝ) : |(1 - θ) * a + θ * b| ^ p ≤ |a| ^ p + |b| ^ p := by
  have hmax : |(1 - θ) * a + θ * b| ≤ max |a| |b| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
    nlinarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have hp_le := Real.rpow_le_rpow (abs_nonneg _) hmax hp
  rcases max_choice |a| |b| with h | h <;> rw [h] at hp_le
  · exact hp_le.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · exact hp_le.trans (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))

private lemma abs_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
  have hle : |a + b| ≤ 2 * max |a| |b| := by
    refine (abs_add_le a b).trans ?_; linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  calc |a + b| ^ p
      ≤ (2 * max |a| |b|) ^ p := Real.rpow_le_rpow (abs_nonneg _) hle hp
    _ = (2 : ℝ) ^ p * (max |a| |b|) ^ p :=
        Real.mul_rpow (by norm_num) (le_trans (abs_nonneg _) (le_max_left _ _))
    _ ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
        rcases max_choice |a| |b| with h | h <;> rw [h]
        · exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
        · exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)

private lemma max_four_rpow_le {p : ℝ} (hp : 0 ≤ p) {m a b c d : ℝ}
    (hm0 : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : m ≤ max (max a b) (max c d)) :
    m ^ p ≤ (a ^ p + b ^ p) + (c ^ p + d ^ p) := by
  refine (Real.rpow_le_rpow hm0 hm hp).trans ?_
  have ha0 := Real.rpow_nonneg ha p; have hb0 := Real.rpow_nonneg hb p
  have hc0 := Real.rpow_nonneg hc p; have hd0 := Real.rpow_nonneg hd p
  rcases max_choice (max a b) (max c d) with h | h <;> rw [h]
  · rcases max_choice a b with hab | hab <;> rw [hab] <;> linarith
  · rcases max_choice c d with hcd | hcd <;> rw [hcd] <;> linarith

private lemma integral_four_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} {B : ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (hb₁ : ∫ om, f₁ om ∂μ ≤ B) (hb₂ : ∫ om, f₂ om ∂μ ≤ B)
    (hb₃ : ∫ om, f₃ om ∂μ ≤ B) (hb₄ : ∫ om, f₄ om ∂μ ≤ B) :
    ∫ om, ((f₁ om + f₂ om) + (f₃ om + f₄ om)) ∂μ ≤ 4 * B := by
  have h12 : ∫ om, (f₁ om + f₂ om) ∂μ = ∫ om, f₁ om ∂μ + ∫ om, f₂ om ∂μ := integral_add h₁ h₂
  have h34 : ∫ om, (f₃ om + f₄ om) ∂μ = ∫ om, f₃ om ∂μ + ∫ om, f₄ om ∂μ := integral_add h₃ h₄
  have h1234 : ∫ om, ((f₁ om + f₂ om) + (f₃ om + f₄ om)) ∂μ =
      ∫ om, (f₁ om + f₂ om) ∂μ + ∫ om, (f₃ om + f₄ om) ∂μ :=
    integral_add (h₁.add h₂) (h₃.add h₄)
  linarith

private lemma rpow_le_rpow_of_le_one_nonneg {r p α : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp : 0 < p) (hαp : α ≤ p) : r ^ p ≤ r ^ α := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rw [Real.zero_rpow hp.ne']; exact Real.rpow_nonneg le_rfl _
  · exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hαp

private lemma aemeasurable_spatialLinearInterp_eval' {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {U : ℤ → Ω → ℝ}
    (hU : ∀ x : ℤ, AEMeasurable (U x) μ) (x : ℝ) :
    AEMeasurable (fun om ↦ spatialLinearInterp N (U · om) x) μ := by
  by_cases hN : N = 0
  · subst hN; simp [aemeasurable_const]
  · simp_rw [spatialLinearInterp_apply_of_ne_zero hN]
    exact ((hU _).const_mul _).add ((hU _).const_mul _)

private lemma integral_spatialLinearInterp_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {U : ℤ → Ω → ℝ}
    (hU_m : ∀ x : ℤ, AEMeasurable (U x) μ)
    {p C_p K W : ℝ} (hp : 1 ≤ p) (hCp : 0 ≤ C_p)
    {w : ℤ → ℝ} (hw : ∀ x : ℤ, |(x : ℝ)| / (N : ℝ) ≤ K + 1 → w x ≤ W)
    (h_int : ∀ x : ℤ, Integrable (fun om ↦ |U x om| ^ p) μ)
    (h_bd : ∀ x : ℤ, ∫ om, |U x om| ^ p ∂μ ≤ C_p * w x)
    {x : ℝ} (hx : |x| ≤ K) :
    Integrable (fun om ↦ |spatialLinearInterp N (U · om) x| ^ p) μ ∧
    ∫ om, |spatialLinearInterp N (U · om) x| ^ p ∂μ ≤ 2 * C_p * W := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  let m : ℤ := ⌊(N : ℝ) * x⌋
  have hm_bd := floor_add_one_abs_div_le hN hx
  have hpt : ∀ om, |spatialLinearInterp N (U · om) x| ^ p ≤
      |U m om| ^ p + |U (m + 1) om| ^ p := fun om ↦ by
    have hmax : _ ≤ max |U m om| |U (m + 1) om| := abs_spatialLinearInterp_le_max hN (U · om) x
    have hp_le := Real.rpow_le_rpow (abs_nonneg _) hmax hp0
    rcases max_choice |U m om| |U (m + 1) om| with h | h <;> rw [h] at hp_le
    · exact hp_le.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact hp_le.trans (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
  have hmeas : AEStronglyMeasurable (fun om ↦ |spatialLinearInterp N (U · om) x| ^ p) μ :=
    ((continuous_abs.measurable.comp_aemeasurable
      (aemeasurable_spatialLinearInterp_eval' hU_m x)).pow_const p).aestronglyMeasurable
  have hint_sum : Integrable (fun om ↦ |U m om| ^ p + |U (m + 1) om| ^ p) μ :=
    (h_int m).add (h_int (m + 1))
  have hint : Integrable (fun om ↦ |spatialLinearInterp N (U · om) x| ^ p) μ :=
    hint_sum.mono' hmeas (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt om)
  refine ⟨hint, (integral_mono hint hint_sum hpt).trans ?_⟩
  rw [integral_add (h_int m) (h_int (m + 1))]
  have hbm := (h_bd m).trans (mul_le_mul_of_nonneg_left (hw m (hm_bd m (by simp [m]))) hCp)
  have hbmp1 := (h_bd (m + 1)).trans
    (mul_le_mul_of_nonneg_left (hw (m + 1) (hm_bd (m + 1) (by simp [m]))) hCp)
  linarith

private lemma integral_spatialLinearInterp_space_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {U : ℤ → Ω → ℝ}
    (hU_m : ∀ x : ℤ, AEMeasurable (U x) μ)
    {p β A_sp K W : ℝ} (hp : 1 ≤ p) (hβ₀ : 0 ≤ β) (hβp : β ≤ p) (hAsp : 0 ≤ A_sp)
    {w : ℤ → ℝ} (hw_nn : ∀ x : ℤ, 0 ≤ w x)
    (hw_bd : ∀ x : ℤ, |(x : ℝ)| / (N : ℝ) ≤ K + 1 → w x ≤ W)
    (h_int : ∀ x x' : ℤ, Integrable (fun om ↦ |U x' om - U x om| ^ p) μ)
    (h_bd : ∀ x x' : ℤ, ∫ om, |U x' om - U x om| ^ p ∂μ ≤
      A_sp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ β * (w x' + w x))
    {x₁ x₂ : ℝ} (hx₁ : |x₁| ≤ K) (hx₂ : |x₂| ≤ K) :
    Integrable (fun om ↦
      |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ p) μ ∧
    ∫ om,
        |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ p ∂μ ≤
      max ((2 : ℝ) ^ (2 * p - β + 2)) (8 * (3 : ℝ) ^ β) * A_sp * W * |x₂ - x₁| ^ β := by
  wlog hle : x₁ ≤ x₂ generalizing x₁ x₂
  · have h := this hx₂ hx₁ (le_of_not_ge hle)
    rw [abs_sub_comm x₁ x₂] at h
    simpa only [abs_sub_comm (spatialLinearInterp N _ x₁) (spatialLinearInterp N _ x₂)] using h
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : 0 ≤ p := hp_pos.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm1_bd := floor_add_one_abs_div_le hN hx₁
  have hm2_bd := floor_add_one_abs_div_le hN hx₂
  have hmeas : AEStronglyMeasurable (fun om ↦
      |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ p) μ :=
    ((continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_spatialLinearInterp_eval' hU_m x₂).sub
        (aemeasurable_spatialLinearInterp_eval' hU_m x₁))).pow_const p).aestronglyMeasurable
  set m₁ := ⌊(N : ℝ) * x₁⌋
  set m₂ := ⌊(N : ℝ) * x₂⌋
  have hw10 : w m₁ ≤ W := hw_bd m₁ (hm1_bd m₁ (by simp [m₁]))
  have hw11 : w (m₁ + 1) ≤ W := hw_bd (m₁ + 1) (hm1_bd (m₁ + 1) (by simp [m₁]))
  have hw20 : w m₂ ≤ W := hw_bd m₂ (hm2_bd m₂ (by simp [m₂]))
  have hw21 : w (m₂ + 1) ≤ W := hw_bd (m₂ + 1) (hm2_bd (m₂ + 1) (by simp [m₂]))
  have hW_nn : 0 ≤ W := le_trans (hw_nn m₁) hw10
  have hcases := fun om ↦ abs_spatialLinearInterp_sub_cases hN (U · om) hle
  have hcases0 := abs_spatialLinearInterp_sub_cases hN (fun _ ↦ 0) hle
  have hdx_nn : 0 ≤ (N : ℝ) * (x₂ - x₁) := mul_nonneg hN_pos.le (sub_nonneg.mpr hle)
  have hcancel : ((N : ℝ) * (x₂ - x₁)) ^ β * ((N : ℝ)⁻¹) ^ β = |x₂ - x₁| ^ β := by
    rw [← Real.mul_rpow hdx_nn (inv_nonneg.mpr hN_pos.le),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    congr 1; field_simp [hN_pos.ne']
  have hbd_step : ∀ y : ℤ, w y ≤ W → w (y + 1) ≤ W →
      ∫ om, |U (y + 1) om - U y om| ^ p ∂μ ≤ 2 * A_sp * ((N : ℝ)⁻¹) ^ β * W := by
    intro y hy0 hy1
    refine (h_bd y (y + 1)).trans ?_
    have hdiff1 : |((y + 1 : ℤ) : ℝ) - (y : ℝ)| = 1 := by push_cast; norm_num
    rw [hdiff1, one_div]
    calc A_sp * ((N : ℝ)⁻¹) ^ β * (w (y + 1) + w y)
        ≤ A_sp * ((N : ℝ)⁻¹) ^ β * (2 * W) := by gcongr; linarith
      _ = 2 * A_sp * ((N : ℝ)⁻¹) ^ β * W := by ring
  by_cases hm_eq : m₂ = m₁
  · have hdx_le1 : (N : ℝ) * (x₂ - x₁) ≤ 1 := (hcases0.1 hm_eq).1
    have hpt : ∀ om,
        |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ p ≤
          ((N : ℝ) * (x₂ - x₁)) ^ p * |U (m₁ + 1) om - U m₁ om| ^ p := fun om ↦ by
      exact (Real.rpow_le_rpow (abs_nonneg _) ((hcases om).1 hm_eq).2 hp0).trans_eq
        (Real.mul_rpow hdx_nn (abs_nonneg _))
    have hrhs_int : Integrable (fun om ↦
        ((N : ℝ) * (x₂ - x₁)) ^ p * |U (m₁ + 1) om - U m₁ om| ^ p) μ :=
      (h_int m₁ (m₁ + 1)).const_mul _
    have hint : Integrable (fun om ↦
        |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ p) μ :=
      hrhs_int.mono' hmeas (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt om)
    refine ⟨hint, (integral_mono hint hrhs_int hpt).trans ?_⟩
    rw [integral_const_mul]
    have hbd1 := hbd_step m₁ hw10 hw11
    have hpow_le := rpow_le_rpow_of_le_one_nonneg hdx_nn hdx_le1 hp_pos hβp
    have h2_le : (2 : ℝ) ≤ max ((2 : ℝ) ^ (2 * p - β + 2)) (8 * (3 : ℝ) ^ β) := by
      refine le_trans ?_ (le_max_left _ _)
      have h2ge : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (2 * p - β + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      linarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    calc ((N : ℝ) * (x₂ - x₁)) ^ p * ∫ om, |U (m₁ + 1) om - U m₁ om| ^ p ∂μ
        ≤ ((N : ℝ) * (x₂ - x₁)) ^ β * (2 * A_sp * ((N : ℝ)⁻¹) ^ β * W) :=
          mul_le_mul hpow_le hbd1
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg hdx_nn _)
      _ = 2 * (A_sp * W * (((N : ℝ) * (x₂ - x₁)) ^ β * ((N : ℝ)⁻¹) ^ β)) := by ring
      _ ≤ max ((2 : ℝ) ^ (2 * p - β + 2)) (8 * (3 : ℝ) ^ β) *
            (A_sp * W * |x₂ - x₁| ^ β) := by
          rw [hcancel]
          exact mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = _ := by ring
  · by_cases hm_p1 : m₂ = m₁ + 1
    · have hdx_le2 : (N : ℝ) * (x₂ - x₁) ≤ 2 := (hcases0.2.1 hm_p1).1
      have hpt : ∀ om,
          |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ p ≤
            (2 : ℝ) ^ p * ((N : ℝ) * (x₂ - x₁)) ^ p *
              (|U (m₁ + 2) om - U (m₁ + 1) om| ^ p + |U (m₁ + 1) om - U m₁ om| ^ p) :=
        fun om ↦ by
          have h2 := (Real.rpow_le_rpow (abs_nonneg _) ((hcases om).2.1 hm_p1).2 hp0).trans_eq
            (Real.mul_rpow hdx_nn (by positivity))
          have hadd := abs_add_rpow_le hp0
            |U (m₁ + 2) om - U (m₁ + 1) om| |U (m₁ + 1) om - U m₁ om|
          rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _),
            abs_of_nonneg (by positivity)] at hadd
          calc _ ≤ ((N : ℝ) * (x₂ - x₁)) ^ p *
                  (|U (m₁ + 2) om - U (m₁ + 1) om| + |U (m₁ + 1) om - U m₁ om|) ^ p := h2
            _ ≤ ((N : ℝ) * (x₂ - x₁)) ^ p * ((2 : ℝ) ^ p * _) :=
                mul_le_mul_of_nonneg_left hadd (Real.rpow_nonneg hdx_nn _)
            _ = _ := by ring
      have hrhs_int : Integrable (fun om ↦ (2 : ℝ) ^ p * ((N : ℝ) * (x₂ - x₁)) ^ p *
          (|U (m₁ + 2) om - U (m₁ + 1) om| ^ p + |U (m₁ + 1) om - U m₁ om| ^ p)) μ :=
        ((h_int (m₁ + 1) (m₁ + 2)).add (h_int m₁ (m₁ + 1))).const_mul _
      have hint : Integrable (fun om ↦
          |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ p) μ :=
        hrhs_int.mono' hmeas (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt om)
      refine ⟨hint, (integral_mono hint hrhs_int hpt).trans ?_⟩
      rw [integral_const_mul, integral_add (h_int (m₁ + 1) (m₁ + 2)) (h_int m₁ (m₁ + 1))]
      have hm2p1_w : w (m₁ + 1 + 1) ≤ W := by
        simpa [hm_p1, show m₁ + 1 + 1 = m₁ + 2 by ring] using hw21
      have hbd1 := hbd_step m₁ hw10 hw11
      have hbd2 : ∫ om, |U (m₁ + 2) om - U (m₁ + 1) om| ^ p ∂μ ≤
          2 * A_sp * ((N : ℝ)⁻¹) ^ β * W := by
        simpa only [show m₁ + 1 + 1 = m₁ + 2 by ring] using hbd_step (m₁ + 1) hw11 hm2p1_w
      have hpow_le : ((N : ℝ) * (x₂ - x₁)) ^ p ≤
          (2 : ℝ) ^ (p - β) * ((N : ℝ) * (x₂ - x₁)) ^ β := by
        have hdiv := rpow_le_rpow_of_le_one_nonneg
          (by positivity : 0 ≤ (N : ℝ) * (x₂ - x₁) / 2) (by linarith) hp_pos hβp
        rw [Real.div_rpow hdx_nn (by norm_num), Real.div_rpow hdx_nn (by norm_num),
          div_le_div_iff₀ (by positivity) (by positivity)] at hdiv
        have hsub : (2 : ℝ) ^ (p - β) * (2 : ℝ) ^ β = (2 : ℝ) ^ p := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
        rw [← hsub] at hdiv
        exact le_of_mul_le_mul_right (hdiv.trans_eq (by ring)) (by positivity)
      have h2exp : (2 : ℝ) ^ p * (2 : ℝ) ^ (p - β) * 4 = (2 : ℝ) ^ (2 * p - β + 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      calc (2 : ℝ) ^ p * ((N : ℝ) * (x₂ - x₁)) ^ p *
            (∫ om, |U (m₁ + 2) om - U (m₁ + 1) om| ^ p ∂μ +
              ∫ om, |U (m₁ + 1) om - U m₁ om| ^ p ∂μ)
          ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ (p - β) * ((N : ℝ) * (x₂ - x₁)) ^ β) *
              (4 * A_sp * ((N : ℝ)⁻¹) ^ β * W) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
              (by linarith) (add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)
        _ = ((2 : ℝ) ^ p * (2 : ℝ) ^ (p - β) * 4) * A_sp * W *
              (((N : ℝ) * (x₂ - x₁)) ^ β * ((N : ℝ)⁻¹) ^ β) := by ring
        _ = (2 : ℝ) ^ (2 * p - β + 2) * (A_sp * W * |x₂ - x₁| ^ β) := by rw [h2exp, hcancel]; ring
        _ ≤ max ((2 : ℝ) ^ (2 * p - β + 2)) (8 * (3 : ℝ) ^ β) *
              (A_sp * W * |x₂ - x₁| ^ β) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = _ := by ring
    · have hm_le : m₁ ≤ m₂ := Int.floor_mono (mul_le_mul_of_nonneg_left hle hN_pos.le)
      have hm_ge : m₁ + 2 ≤ m₂ := by omega
      have hdx_gt : (N : ℝ)⁻¹ < x₂ - x₁ := (hcases0.2.2 hm_ge).1
      have hpair_bd : ∀ a b : ℤ, a ∈ ({m₂, m₂ + 1} : Finset ℤ) →
          b ∈ ({m₁, m₁ + 1} : Finset ℤ) →
          |(a : ℝ) - (b : ℝ)| / (N : ℝ) ≤ 3 * (x₂ - x₁) := fun a b ha hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        have ha_le : (a : ℝ) ≤ (m₂ : ℝ) + 1 := by
          rcases ha with rfl | rfl <;> [linarith; (push_cast; linarith)]
        have ha_ge : (m₂ : ℝ) ≤ (a : ℝ) := by
          rcases ha with rfl | rfl <;> [linarith; (push_cast; linarith)]
        have hb_le : (b : ℝ) ≤ (m₁ : ℝ) + 1 := by
          rcases hb with rfl | rfl <;> [linarith; (push_cast; linarith)]
        have hb_ge : (m₁ : ℝ) ≤ (b : ℝ) := by
          rcases hb with rfl | rfl <;> [linarith; (push_cast; linarith)]
        have hab_nn : 0 ≤ (a : ℝ) - (b : ℝ) := by
          have : (m₁ : ℝ) + 2 ≤ (m₂ : ℝ) := by exact_mod_cast hm_ge
          linarith
        rw [abs_of_nonneg hab_nn, div_le_iff₀ hN_pos]
        have hm2_le : (m₂ : ℝ) ≤ (N : ℝ) * x₂ := Int.floor_le _
        have hx1_lt : (N : ℝ) * x₁ < (m₁ : ℝ) + 1 := Int.lt_floor_add_one _
        have h1ltN : 1 ≤ (N : ℝ) * (x₂ - x₁) := by
          nlinarith [mul_inv_cancel₀ hN_pos.ne', mul_lt_mul_of_pos_left hdx_gt hN_pos]
        linarith
      have hterm_bd : ∀ a b : ℤ, a ∈ ({m₂, m₂ + 1} : Finset ℤ) →
          b ∈ ({m₁, m₁ + 1} : Finset ℤ) →
          ∫ om, |U a om - U b om| ^ p ∂μ ≤
            2 * (3 : ℝ) ^ β * A_sp * W * |x₂ - x₁| ^ β := fun a b ha hb ↦ by
        refine (h_bd b a).trans ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        have hwa : w a ≤ W := by rcases ha with rfl | rfl <;> [exact hw20; exact hw21]
        have hwb : w b ≤ W := by rcases hb with rfl | rfl <;> [exact hw10; exact hw11]
        have hd : (|(a : ℝ) - (b : ℝ)| / (N : ℝ)) ^ β ≤ (3 * |x₂ - x₁|) ^ β := by
          refine Real.rpow_le_rpow (by positivity) ?_ hβ₀
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          exact hpair_bd a b (by simpa using ha) (by simpa using hb)
        calc A_sp * (|(a : ℝ) - (b : ℝ)| / (N : ℝ)) ^ β * (w a + w b)
            ≤ A_sp * (3 * |x₂ - x₁|) ^ β * (2 * W) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hd hAsp) (by linarith)
                (add_nonneg (hw_nn a) (hw_nn b)) (by positivity)
          _ = 2 * (3 : ℝ) ^ β * A_sp * W * |x₂ - x₁| ^ β := by
              rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]; ring
      have hpt : ∀ om,
          |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ p ≤
            (|U m₂ om - U m₁ om| ^ p + |U m₂ om - U (m₁ + 1) om| ^ p) +
            (|U (m₂ + 1) om - U m₁ om| ^ p + |U (m₂ + 1) om - U (m₁ + 1) om| ^ p) :=
        fun om ↦ max_four_rpow_le hp0 (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
          (abs_nonneg _) (abs_nonneg _) ((hcases om).2.2 hm_ge).2
      have hrhs_int : Integrable (fun om ↦
          (|U m₂ om - U m₁ om| ^ p + |U m₂ om - U (m₁ + 1) om| ^ p) +
          (|U (m₂ + 1) om - U m₁ om| ^ p + |U (m₂ + 1) om - U (m₁ + 1) om| ^ p)) μ :=
        ((h_int m₁ m₂).add (h_int (m₁ + 1) m₂)).add
          ((h_int m₁ (m₂ + 1)).add (h_int (m₁ + 1) (m₂ + 1)))
      have hint : Integrable (fun om ↦
          |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ p) μ :=
        hrhs_int.mono' hmeas (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt om)
      refine ⟨hint, (integral_mono hint hrhs_int hpt).trans ?_⟩
      have hsum4 := integral_four_add_le (h_int m₁ m₂) (h_int (m₁ + 1) m₂)
        (h_int m₁ (m₂ + 1)) (h_int (m₁ + 1) (m₂ + 1))
        (hterm_bd m₂ m₁ (by simp) (by simp)) (hterm_bd m₂ (m₁ + 1) (by simp) (by simp))
        (hterm_bd (m₂ + 1) m₁ (by simp) (by simp)) (hterm_bd (m₂ + 1) (m₁ + 1) (by simp) (by simp))
      calc _ ≤ (8 * (3 : ℝ) ^ β) * (A_sp * W * |x₂ - x₁| ^ β) := by linarith
        _ ≤ max ((2 : ℝ) ^ (2 * p - β + 2)) (8 * (3 : ℝ) ^ β) *
              (A_sp * W * |x₂ - x₁| ^ β) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = _ := by ring

/-- Spatial-interpolation preservation of an `L^p` temporal increment bound on `[-K, K]` with
spatial weight `w`. -/
lemma integral_spatialLinearInterp_time_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {U₁ U₂ : ℤ → Ω → ℝ}
    (hU₁_m : ∀ x : ℤ, AEMeasurable (U₁ x) μ)
    (hU₂_m : ∀ x : ℤ, AEMeasurable (U₂ x) μ)
    {p C_tm K W : ℝ} (hp : 1 ≤ p) (hCtm : 0 ≤ C_tm)
    {w : ℤ → ℝ} (hw : ∀ x : ℤ, |(x : ℝ)| / (N : ℝ) ≤ K + 1 → w x ≤ W)
    (h_int : ∀ x : ℤ, Integrable (fun om ↦ |U₂ x om - U₁ x om| ^ p) μ)
    (h_bd : ∀ x : ℤ, ∫ om, |U₂ x om - U₁ x om| ^ p ∂μ ≤ C_tm * w x)
    {x : ℝ} (hx : |x| ≤ K) :
    Integrable (fun om ↦
      |spatialLinearInterp N (U₂ · om) x - spatialLinearInterp N (U₁ · om) x| ^ p) μ ∧
    ∫ om,
        |spatialLinearInterp N (U₂ · om) x - spatialLinearInterp N (U₁ · om) x| ^ p ∂μ ≤
      2 * C_tm * W := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hN0 : N ≠ 0 := by omega
  let m : ℤ := ⌊(N : ℝ) * x⌋
  have hm_bd := floor_add_one_abs_div_le hN hx
  have hpt : ∀ om,
      |spatialLinearInterp N (U₂ · om) x - spatialLinearInterp N (U₁ · om) x| ^ p ≤
        |U₂ m om - U₁ m om| ^ p + |U₂ (m + 1) om - U₁ (m + 1) om| ^ p := fun om ↦ by
    have hα : 0 ≤ Int.fract ((N : ℝ) * x) := Int.fract_nonneg _
    have h1α : Int.fract ((N : ℝ) * x) ≤ 1 := (Int.fract_lt_one _).le
    rw [spatialLinearInterp_apply_of_ne_zero hN0, spatialLinearInterp_apply_of_ne_zero hN0]
    have heq : (1 - Int.fract ((N : ℝ) * x)) * U₂ m om +
          Int.fract ((N : ℝ) * x) * U₂ (m + 1) om -
        ((1 - Int.fract ((N : ℝ) * x)) * U₁ m om +
          Int.fract ((N : ℝ) * x) * U₁ (m + 1) om) =
        (1 - Int.fract ((N : ℝ) * x)) * (U₂ m om - U₁ m om) +
          Int.fract ((N : ℝ) * x) * (U₂ (m + 1) om - U₁ (m + 1) om) := by ring
    rw [heq]
    exact abs_convex_rpow_le hp0 hα h1α (U₂ m om - U₁ m om) (U₂ (m + 1) om - U₁ (m + 1) om)
  have hmeas_sli : AEMeasurable (fun om ↦
      spatialLinearInterp N (U₂ · om) x - spatialLinearInterp N (U₁ · om) x) μ :=
    (aemeasurable_spatialLinearInterp_eval' hU₂_m x).sub
      (aemeasurable_spatialLinearInterp_eval' hU₁_m x)
  have hmeas : AEStronglyMeasurable (fun om ↦
      |spatialLinearInterp N (U₂ · om) x - spatialLinearInterp N (U₁ · om) x| ^ p) μ :=
    ((continuous_abs.measurable.comp_aemeasurable hmeas_sli).pow_const p).aestronglyMeasurable
  have hint_sum : Integrable (fun om ↦
      |U₂ m om - U₁ m om| ^ p + |U₂ (m + 1) om - U₁ (m + 1) om| ^ p) μ :=
    (h_int m).add (h_int (m + 1))
  have hint : Integrable (fun om ↦
      |spatialLinearInterp N (U₂ · om) x - spatialLinearInterp N (U₁ · om) x| ^ p) μ :=
    hint_sum.mono' hmeas (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt om)
  refine ⟨hint, (integral_mono hint hint_sum hpt).trans ?_⟩
  rw [integral_add (h_int m) (h_int (m + 1))]
  have hbd_m : ∫ om, |U₂ m om - U₁ m om| ^ p ∂μ ≤ C_tm * W :=
    (h_bd m).trans (mul_le_mul_of_nonneg_left (hw m (hm_bd m (by simp [m]))) hCtm)
  have hbd_mp1 : ∫ om, |U₂ (m + 1) om - U₁ (m + 1) om| ^ p ∂μ ≤ C_tm * W :=
    (h_bd (m + 1)).trans (mul_le_mul_of_nonneg_left (hw (m + 1) (hm_bd (m + 1) (by simp [m]))) hCtm)
  linarith

private lemma aemeasurable_piecewiseTimeInterp_eval {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a b : ℝ} {M N : ℕ} {U : ℝ → ℤ → Ω → ℝ}
    (hU_m : ∀ k : Fin (M + 1), ∀ z : ℤ, AEMeasurable (U (timeGridPt a b M k.1) z) μ)
    (t : Icc a b) (x : ℝ) :
    AEMeasurable (fun om ↦ piecewiseTimeInterp a b M
      (fun k ↦ spatialLinearInterp N (U (timeGridPt a b M k.1) · om)) t x) μ := by
  simp_rw [piecewiseTimeInterp_apply]
  have hterm : ∀ k : Fin (M + 1),
      AEMeasurable (fun om ↦ hatWeight a b M k.1 t.1 *
        spatialLinearInterp N (U (timeGridPt a b M k.1) · om) x) μ := fun k ↦
    (aemeasurable_spatialLinearInterp_eval' (hU_m k) x).const_mul _
  exact Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin (M + 1))) fun k _ ↦ hterm k

/-- Uniform-in-`N` `L^p` temporal increment bound on `piecewiseTimeInterp` over `[a, b]` with
temporal Hölder exponent `α` (`0 ≤ α ≤ p`) and spatial weight `w`. -/
lemma integral_piecewiseTimeInterp_time_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a b : ℝ} (hab : a < b) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {U : ℝ → ℤ → Ω → ℝ}
    (hU_m : ∀ k : Fin (M + 1), ∀ z : ℤ, AEMeasurable (U (timeGridPt a b M k.1) z) μ)
    {p α A_tm ε_step c_step K W : ℝ}
    (hp : 1 ≤ p) (hα₀ : 0 ≤ α) (hαp : α ≤ p)
    (hAtm : 0 ≤ A_tm) (hc_step : 0 ≤ c_step)
    (h_step : ε_step ≤ c_step * ((b - a) / (M : ℝ)) ^ α)
    {w : ℤ → ℝ} (hw_nn : ∀ z : ℤ, 0 ≤ w z)
    (hw_bd : ∀ z : ℤ, |(z : ℝ)| / (N : ℝ) ≤ K + 1 → w z ≤ W)
    (h_tm_int : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
      Integrable (fun om ↦
        |U (timeGridPt a b M k₂.1) z om - U (timeGridPt a b M k₁.1) z om| ^ p) μ)
    (h_tm_bd : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
      ∫ om, |U (timeGridPt a b M k₂.1) z om - U (timeGridPt a b M k₁.1) z om| ^ p ∂μ ≤
        (A_tm * (timeGridPt a b M k₂.1 - timeGridPt a b M k₁.1) ^ α + ε_step) * w z)
    {t₁ t₂ : Icc a b} {x : ℝ} (hx : |x| ≤ K) :
    let Zc : Ω → C(Icc a b, C(ℝ, ℝ)) := fun om ↦ piecewiseTimeInterp a b M
      (fun k ↦ spatialLinearInterp N (U (timeGridPt a b M k.1) · om))
    Integrable (fun om ↦ |Zc om t₂ x - Zc om t₁ x| ^ p) μ ∧
    ∫ om, |Zc om t₂ x - Zc om t₁ x| ^ p ∂μ ≤
      max ((2 : ℝ) ^ (p + 2)) (8 * (3 : ℝ) ^ α) * (A_tm + c_step) * W * |t₂.1 - t₁.1| ^ α := by
  wlog hle : t₁.1 ≤ t₂.1 generalizing t₁ t₂
  · have h := this (t₁ := t₂) (t₂ := t₁) (le_of_not_ge hle)
    rw [abs_sub_comm t₁.1 t₂.1] at h
    simpa only [abs_sub_comm (piecewiseTimeInterp a b M _ t₁ x)
      (piecewiseTimeInterp a b M _ t₂ x)] using h
  intro Zc
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : 0 ≤ p := hp_pos.le
  have hK : 0 ≤ K := le_trans (abs_nonneg x) hx
  have hW_nn : 0 ≤ W :=
    le_trans (hw_nn 0) (hw_bd 0 (by simp; linarith))
  rcases eq_or_lt_of_le hle with heq_t | hlt_t
  · have hst : t₁ = t₂ := Subtype.ext heq_t
    subst hst
    refine ⟨by simp [Real.zero_rpow hp_pos.ne'], ?_⟩
    simp only [sub_self, abs_zero, Real.zero_rpow hp_pos.ne', integral_zero]
    have hmax0 : (0 : ℝ) ≤ max ((2 : ℝ) ^ (p + 2)) (8 * (3 : ℝ) ^ α) :=
      le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
    exact mul_nonneg (mul_nonneg (mul_nonneg hmax0 (add_nonneg hAtm hc_step)) hW_nn)
      (Real.rpow_nonneg le_rfl _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hM_pos
  have hmeas_pair : ∀ t : Icc a b, AEMeasurable (fun om ↦ Zc om t x) μ :=
    fun t ↦ aemeasurable_piecewiseTimeInterp_eval hU_m t x
  have hmeas_diff : AEStronglyMeasurable (fun om ↦ |Zc om t₂ x - Zc om t₁ x| ^ p) μ :=
    ((continuous_abs.measurable.comp_aemeasurable
      ((hmeas_pair t₂).sub (hmeas_pair t₁))).pow_const p).aestronglyMeasurable
  have hnode_bd : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ dt : ℝ, 0 ≤ dt →
      (timeGridPt a b M k₂.1 - timeGridPt a b M k₁.1) ^ α ≤ dt ^ α →
      ε_step ≤ c_step * dt ^ α →
      Integrable (fun om ↦
        |spatialLinearInterp N (U (timeGridPt a b M k₂.1) · om) x -
          spatialLinearInterp N (U (timeGridPt a b M k₁.1) · om) x| ^ p) μ ∧
      ∫ om, |spatialLinearInterp N (U (timeGridPt a b M k₂.1) · om) x -
          spatialLinearInterp N (U (timeGridPt a b M k₁.1) · om) x| ^ p ∂μ ≤
        2 * (A_tm + c_step) * W * dt ^ α := by
    intro k₁ k₂ hk dt hdt hpt_le hinv_le
    have hC_nn : 0 ≤ (A_tm + c_step) * dt ^ α :=
      mul_nonneg (add_nonneg hAtm hc_step) (Real.rpow_nonneg hdt _)
    have hres := integral_spatialLinearInterp_time_rpow_le hN (hU_m k₁) (hU_m k₂)
      hp hC_nn hw_bd (h_tm_int k₁ k₂ hk) (fun z ↦ (h_tm_bd k₁ k₂ hk z).trans (by
        refine mul_le_mul_of_nonneg_right ?_ (hw_nn z)
        calc A_tm * (timeGridPt a b M k₂.1 - timeGridPt a b M k₁.1) ^ α + ε_step
            ≤ A_tm * dt ^ α + c_step * dt ^ α := add_le_add
              (mul_le_mul_of_nonneg_left hpt_le hAtm) hinv_le
          _ = (A_tm + c_step) * dt ^ α := by ring)) hx
    exact ⟨hres.1, hres.2.trans_eq (by ring)⟩
  obtain ⟨j₁, hj₁, ht₁⟩ := exists_timeGridPt_mem_Icc hab hM t₁.2
  obtain ⟨j₂, hj₂, ht₂⟩ := exists_timeGridPt_mem_Icc hab hM t₂.2
  have hj_le : j₁ ≤ j₂ := by
    by_contra! hj_gt
    have h1 : timeGridPt a b M (j₂ + 1) ≤ timeGridPt a b M j₁ :=
      timeGridPt_mono hab.le M hj_gt
    linarith [ht₁.1, ht₂.2]
  let f : Ω → Fin (M + 1) → C(ℝ, ℝ) :=
    fun om k ↦ spatialLinearInterp N (U (timeGridPt a b M k.1) · om)
  have hgap_k : ∀ k : ℕ, timeGridPt a b M (k + 1) - timeGridPt a b M k = h := fun k ↦ by
    rw [timeGridPt_sub_timeGridPt]; push_cast; ring
  have hcell : ∀ {j : ℕ} (hj : j < M) {u₁ u₂ : Icc a b}, u₁.1 ≤ u₂.1 →
      u₁.1 ∈ Icc (timeGridPt a b M j) (timeGridPt a b M (j + 1)) →
      u₂.1 ∈ Icc (timeGridPt a b M j) (timeGridPt a b M (j + 1)) →
      Integrable (fun om ↦ |Zc om u₂ x - Zc om u₁ x| ^ p) μ ∧
      ∫ om, |Zc om u₂ x - Zc om u₁ x| ^ p ∂μ ≤
        2 * (A_tm + c_step) * W * |u₂.1 - u₁.1| ^ α := by
    intro j hj u₁ u₂ hu_le hu₁ hu₂
    let kj : Fin (M + 1) := ⟨j, by omega⟩
    let kjp1 : Fin (M + 1) := ⟨j + 1, by omega⟩
    have hratio_nn : 0 ≤ (u₂.1 - u₁.1) / h := div_nonneg (sub_nonneg.mpr hu_le) hh_pos.le
    have hratio_le1 : (u₂.1 - u₁.1) / h ≤ 1 := by
      rw [div_le_one hh_pos]; linarith [hu₁.1, hu₂.2, hgap_k j]
    have hdiff_eq : ∀ om, Zc om u₂ x - Zc om u₁ x =
        ((u₂.1 - u₁.1) / h) * (f om kjp1 x - f om kj x) := fun om ↦ by
      dsimp only [Zc, f]
      rw [piecewiseTimeInterp_apply_of_mem_Icc hab hM _ hj hu₁ x,
        piecewiseTimeInterp_apply_of_mem_Icc hab hM _ hj hu₂ x]
      change (1 - (u₂.1 - timeGridPt a b M j) / h) * f om kj x +
            ((u₂.1 - timeGridPt a b M j) / h) * f om kjp1 x -
          ((1 - (u₁.1 - timeGridPt a b M j) / h) * f om kj x +
            ((u₁.1 - timeGridPt a b M j) / h) * f om kjp1 x) =
        ((u₂.1 - u₁.1) / h) * (f om kjp1 x - f om kj x)
      ring
    have hpt_eq : (fun om ↦ |Zc om u₂ x - Zc om u₁ x| ^ p) =
        fun om ↦ ((u₂.1 - u₁.1) / h) ^ p * |f om kjp1 x - f om kj x| ^ p := by
      ext om
      rw [hdiff_eq om, abs_mul, abs_of_nonneg hratio_nn, Real.mul_rpow hratio_nn (abs_nonneg _)]
    have hnb := hnode_bd kj kjp1 (by dsimp [kj, kjp1]; omega) h hh_pos.le (by rw [hgap_k j]) h_step
    refine ⟨by rw [hpt_eq]; exact hnb.1.const_mul _, ?_⟩
    rw [hpt_eq, integral_const_mul]
    have hpow_le := rpow_le_rpow_of_le_one_nonneg hratio_nn hratio_le1 hp_pos hαp
    have hcancel : ((u₂.1 - u₁.1) / h) ^ α * h ^ α = |u₂.1 - u₁.1| ^ α := by
      rw [← Real.mul_rpow hratio_nn hh_pos.le, abs_of_nonneg (sub_nonneg.mpr hu_le)]
      congr 1; field_simp [hh_pos.ne']
    calc ((u₂.1 - u₁.1) / h) ^ p * ∫ om, |f om kjp1 x - f om kj x| ^ p ∂μ
        ≤ ((u₂.1 - u₁.1) / h) ^ α * (2 * (A_tm + c_step) * W * h ^ α) :=
          mul_le_mul hpow_le hnb.2
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg hratio_nn _)
      _ = 2 * (A_tm + c_step) * W * |u₂.1 - u₁.1| ^ α := by rw [← hcancel]; ring
  by_cases hj_eq : j₂ = j₁
  · subst hj_eq
    have hc := hcell hj₁ hle ht₁ ht₂
    refine ⟨hc.1, hc.2.trans ?_⟩
    have h2_le : (2 : ℝ) ≤ max ((2 : ℝ) ^ (p + 2)) (8 * (3 : ℝ) ^ α) := by
      refine le_trans ?_ (le_max_left _ _)
      have : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (p + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      linarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    have hrhs_nn : 0 ≤ (A_tm + c_step) * W * |t₂.1 - t₁.1| ^ α := by positivity
    calc 2 * (A_tm + c_step) * W * |t₂.1 - t₁.1| ^ α
        = 2 * ((A_tm + c_step) * W * |t₂.1 - t₁.1| ^ α) := by ring
      _ ≤ max ((2 : ℝ) ^ (p + 2)) (8 * (3 : ℝ) ^ α) *
            ((A_tm + c_step) * W * |t₂.1 - t₁.1| ^ α) :=
          mul_le_mul_of_nonneg_right h2_le hrhs_nn
      _ = _ := by ring
  · by_cases hj_p1 : j₂ = j₁ + 1
    · subst hj_p1
      let smid : Icc a b := ⟨timeGridPt a b M (j₁ + 1), timeGridPt_mem_Icc hab.le hM (by omega)⟩
      have hc1 := hcell hj₁ (u₁ := t₁) (u₂ := smid) ht₁.2 ht₁
        ⟨timeGridPt_mono hab.le M (by omega), le_rfl⟩
      have hc2 := hcell hj₂ (u₁ := smid) (u₂ := t₂) ht₂.1
        ⟨le_rfl, timeGridPt_mono hab.le M (by omega)⟩ ht₂
      have hpt : ∀ om, |Zc om t₂ x - Zc om t₁ x| ^ p ≤
          (2 : ℝ) ^ p * (|Zc om t₂ x - Zc om smid x| ^ p +
            |Zc om smid x - Zc om t₁ x| ^ p) := fun om ↦ by
        rw [show Zc om t₂ x - Zc om t₁ x =
          (Zc om t₂ x - Zc om smid x) + (Zc om smid x - Zc om t₁ x) by ring]
        exact abs_add_rpow_le hp0 _ _
      have hrhs_int : Integrable (fun om ↦ (2 : ℝ) ^ p *
          (|Zc om t₂ x - Zc om smid x| ^ p + |Zc om smid x - Zc om t₁ x| ^ p)) μ :=
        (hc2.1.add hc1.1).const_mul _
      have hint : Integrable (fun om ↦ |Zc om t₂ x - Zc om t₁ x| ^ p) μ :=
        hrhs_int.mono' hmeas_diff (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt om)
      refine ⟨hint, (integral_mono hint hrhs_int hpt).trans ?_⟩
      rw [integral_const_mul, integral_add hc2.1 hc1.1]
      have hsum_α : |t₂.1 - smid.1| ^ α + |smid.1 - t₁.1| ^ α ≤ 2 * |t₂.1 - t₁.1| ^ α := by
        have h1 : |t₂.1 - smid.1| ^ α ≤ |t₂.1 - t₁.1| ^ α := Real.rpow_le_rpow (abs_nonneg _)
          (by rw [abs_of_nonneg (sub_nonneg.mpr ht₂.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [ht₁.2]) hα₀
        have h2 : |smid.1 - t₁.1| ^ α ≤ |t₂.1 - t₁.1| ^ α := Real.rpow_le_rpow (abs_nonneg _)
          (by rw [abs_of_nonneg (sub_nonneg.mpr ht₁.2), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [ht₂.1]) hα₀
        linarith
      have h2_eq : (2 : ℝ) ^ p * 4 = (2 : ℝ) ^ (p + 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      calc (2 : ℝ) ^ p * (∫ om, |Zc om t₂ x - Zc om smid x| ^ p ∂μ +
            ∫ om, |Zc om smid x - Zc om t₁ x| ^ p ∂μ)
          ≤ (2 : ℝ) ^ p * (2 * (A_tm + c_step) * W * |t₂.1 - smid.1| ^ α +
              2 * (A_tm + c_step) * W * |smid.1 - t₁.1| ^ α) := by gcongr; exacts [hc2.2, hc1.2]
        _ = (2 : ℝ) ^ p * 2 * (A_tm + c_step) * W *
              (|t₂.1 - smid.1| ^ α + |smid.1 - t₁.1| ^ α) := by ring
        _ ≤ (2 : ℝ) ^ p * 2 * (A_tm + c_step) * W * (2 * |t₂.1 - t₁.1| ^ α) := by
            have : 0 ≤ (2 : ℝ) ^ p * 2 * (A_tm + c_step) * W := by positivity
            gcongr
        _ = (2 : ℝ) ^ (p + 2) * ((A_tm + c_step) * W * |t₂.1 - t₁.1| ^ α) := by
            rw [← h2_eq]; ring
        _ ≤ max ((2 : ℝ) ^ (p + 2)) (8 * (3 : ℝ) ^ α) *
              ((A_tm + c_step) * W * |t₂.1 - t₁.1| ^ α) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = _ := by ring
    · have hj_ge : j₁ + 2 ≤ j₂ := by omega
      have hdt_ge_h : h ≤ t₂.1 - t₁.1 := by
        have hsub := timeGridPt_sub_timeGridPt a b M (j₁ + 1) j₂
        have hj_diff : (1 : ℝ) ≤ (j₂ : ℝ) - ((j₁ + 1 : ℕ) : ℝ) := by
          have : ((j₁ + 1 : ℕ) : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hj_ge
          linarith
        have hgap : timeGridPt a b M (j₁ + 1) + h ≤ timeGridPt a b M j₂ := by
          dsimp only [h] at hsub ⊢; nlinarith [hh_pos]
        linarith [ht₁.2, ht₂.1]
      have hdt_le3 : ∀ a_k b_k : Fin (M + 1),
          a_k.1 ∈ ({j₂, j₂ + 1} : Finset ℕ) → b_k.1 ∈ ({j₁, j₁ + 1} : Finset ℕ) →
          b_k.1 ≤ a_k.1 ∧ timeGridPt a b M a_k.1 - timeGridPt a b M b_k.1 ≤ 3 * (t₂.1 - t₁.1) := by
        intro a_k b_k ha_k hb_k
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_k hb_k
        refine ⟨by omega, ?_⟩
        have h1 : timeGridPt a b M a_k.1 ≤ timeGridPt a b M (j₂ + 1) :=
          timeGridPt_mono hab.le M (by omega)
        have h2 : timeGridPt a b M j₁ ≤ timeGridPt a b M b_k.1 :=
          timeGridPt_mono hab.le M (by omega)
        linarith [ht₁.2, ht₂.1, hgap_k j₁, hgap_k j₂]
      let k10 : Fin (M + 1) := ⟨j₁, by omega⟩; let k11 : Fin (M + 1) := ⟨j₁ + 1, by omega⟩
      let k20 : Fin (M + 1) := ⟨j₂, by omega⟩; let k21 : Fin (M + 1) := ⟨j₂ + 1, by omega⟩
      have hnb_pair : ∀ a_k b_k : Fin (M + 1),
          a_k.1 ∈ ({j₂, j₂ + 1} : Finset ℕ) → b_k.1 ∈ ({j₁, j₁ + 1} : Finset ℕ) →
          Integrable (fun om ↦ |f om a_k x - f om b_k x| ^ p) μ ∧
          ∫ om, |f om a_k x - f om b_k x| ^ p ∂μ ≤
            2 * (3 : ℝ) ^ α * (A_tm + c_step) * W * |t₂.1 - t₁.1| ^ α := fun a_k b_k ha hb ↦ by
        obtain ⟨hble, hdiff_le⟩ := hdt_le3 a_k b_k ha hb
        have hres := hnode_bd b_k a_k hble (3 * |t₂.1 - t₁.1|) (by positivity)
          (Real.rpow_le_rpow (sub_nonneg.mpr (timeGridPt_mono hab.le M hble))
            (hdiff_le.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hle)])) hα₀)
          (h_step.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh_pos.le
            (by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith) hα₀) hc_step))
        exact ⟨hres.1, hres.2.trans_eq (by rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]; ring)⟩
      have hpt : ∀ om, |Zc om t₂ x - Zc om t₁ x| ^ p ≤
          (|f om k20 x - f om k10 x| ^ p + |f om k20 x - f om k11 x| ^ p) +
          (|f om k21 x - f om k10 x| ^ p + |f om k21 x - f om k11 x| ^ p) := fun om ↦ by
        let θ₁ := (t₁.1 - timeGridPt a b M j₁) / h
        let θ₂ := (t₂.1 - timeGridPt a b M j₂) / h
        have hθ1_nn : 0 ≤ θ₁ := div_nonneg (sub_nonneg.mpr ht₁.1) hh_pos.le
        have hθ1_le1 : θ₁ ≤ 1 := (div_le_one hh_pos).mpr (by linarith [ht₁.2, hgap_k j₁])
        have hθ2_nn : 0 ≤ θ₂ := div_nonneg (sub_nonneg.mpr ht₂.1) hh_pos.le
        have hθ2_le1 : θ₂ ≤ 1 := (div_le_one hh_pos).mpr (by linarith [ht₂.2, hgap_k j₂])
        rw [show Zc om t₂ x - Zc om t₁ x =
            (1 - θ₂) * ((1 - θ₁) * (f om k20 x - f om k10 x) + θ₁ * (f om k20 x - f om k11 x)) +
            θ₂ * ((1 - θ₁) * (f om k21 x - f om k10 x) + θ₁ * (f om k21 x - f om k11 x)) by
          dsimp only [Zc, f]
          rw [piecewiseTimeInterp_apply_of_mem_Icc hab hM _ hj₁ ht₁ x,
            piecewiseTimeInterp_apply_of_mem_Icc hab hM _ hj₂ ht₂ x]
          change (1 - θ₂) * f om k20 x + θ₂ * f om k21 x -
            ((1 - θ₁) * f om k10 x + θ₁ * f om k11 x) = _; ring]
        exact (abs_convex_rpow_le hp0 hθ2_nn hθ2_le1 _ _).trans (add_le_add
          (abs_convex_rpow_le hp0 hθ1_nn hθ1_le1 _ _)
          (abs_convex_rpow_le hp0 hθ1_nn hθ1_le1 _ _))
      have h11 := hnb_pair k20 k10 (by simp [k20]) (by simp [k10])
      have h12 := hnb_pair k20 k11 (by simp [k20]) (by simp [k11])
      have h21 := hnb_pair k21 k10 (by simp [k21]) (by simp [k10])
      have h22 := hnb_pair k21 k11 (by simp [k21]) (by simp [k11])
      have hrhs_int := (h11.1.add h12.1).add (h21.1.add h22.1)
      have hint : Integrable (fun om ↦ |Zc om t₂ x - Zc om t₁ x| ^ p) μ :=
        hrhs_int.mono' hmeas_diff (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt om)
      refine ⟨hint, (integral_mono hint hrhs_int hpt).trans ?_⟩
      have hsum4 := integral_four_add_le h11.1 h12.1 h21.1 h22.1 h11.2 h12.2 h21.2 h22.2
      calc _ ≤ (8 * (3 : ℝ) ^ α) * ((A_tm + c_step) * W * |t₂.1 - t₁.1| ^ α) :=
            hsum4.trans_eq (by ring)
        _ ≤ max ((2 : ℝ) ^ (p + 2)) (8 * (3 : ℝ) ^ α) *
              ((A_tm + c_step) * W * |t₂.1 - t₁.1| ^ α) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = _ := by ring

/-- Uniform-in-`N` `L^p` moment and space-time increment bounds on `piecewiseTimeInterp` over
`Icc a b × Icc (-K) K` with temporal exponent `α`, spatial exponent `β`, and spatial weight
`w`. -/
lemma integral_piecewiseTimeInterp_spacetime_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a b : ℝ} (hab : a < b) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {U : ℝ → ℤ → Ω → ℝ}
    (hU_m : ∀ k : Fin (M + 1), ∀ z : ℤ, AEMeasurable (U (timeGridPt a b M k.1) z) μ)
    {p α β A_sp A_tm C_p ε_step c_step K W : ℝ}
    (hp : 1 ≤ p) (hα₀ : 0 ≤ α) (hαp : α ≤ p) (hβ₀ : 0 ≤ β) (hβp : β ≤ p)
    (hAsp : 0 ≤ A_sp) (hAtm : 0 ≤ A_tm) (hCp : 0 ≤ C_p) (hc_step : 0 ≤ c_step)
    (h_step : ε_step ≤ c_step * ((b - a) / (M : ℝ)) ^ α)
    {w : ℤ → ℝ} (hw_nn : ∀ z : ℤ, 0 ≤ w z)
    (hw_bd : ∀ z : ℤ, |(z : ℝ)| / (N : ℝ) ≤ K + 1 → w z ≤ W)
    (h_val_int : ∀ k : Fin (M + 1), ∀ z : ℤ,
      Integrable (fun om ↦ |U (timeGridPt a b M k.1) z om| ^ p) μ)
    (h_val_bd : ∀ k : Fin (M + 1), ∀ z : ℤ,
      ∫ om, |U (timeGridPt a b M k.1) z om| ^ p ∂μ ≤ C_p * w z)
    (h_sp_int : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
      Integrable (fun om ↦
        |U (timeGridPt a b M k.1) z' om - U (timeGridPt a b M k.1) z om| ^ p) μ)
    (h_sp_bd : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
      ∫ om, |U (timeGridPt a b M k.1) z' om - U (timeGridPt a b M k.1) z om| ^ p ∂μ ≤
        A_sp * (|(z' : ℝ) - (z : ℝ)| / (N : ℝ)) ^ β * (w z' + w z))
    (h_tm_int : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
      Integrable (fun om ↦
        |U (timeGridPt a b M k₂.1) z om - U (timeGridPt a b M k₁.1) z om| ^ p) μ)
    (h_tm_bd : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
      ∫ om, |U (timeGridPt a b M k₂.1) z om - U (timeGridPt a b M k₁.1) z om| ^ p ∂μ ≤
        (A_tm * (timeGridPt a b M k₂.1 - timeGridPt a b M k₁.1) ^ α + ε_step) * w z)
    (t₁ t₂ : Icc a b) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Icc (-K) K) (hx₂ : x₂ ∈ Icc (-K) K) :
    let Zc : Ω → C(Icc a b, C(ℝ, ℝ)) := fun om ↦ piecewiseTimeInterp a b M
      (fun k ↦ spatialLinearInterp N (U (timeGridPt a b M k.1) · om))
    Integrable (fun om ↦ |Zc om t₁ x₁| ^ p) μ ∧
    ∫ om, |Zc om t₁ x₁| ^ p ∂μ ≤ 4 * C_p * W ∧
    Integrable (fun om ↦ |Zc om t₂ x₂ - Zc om t₁ x₁| ^ p) μ ∧
    ∫ om, |Zc om t₂ x₂ - Zc om t₁ x₁| ^ p ∂μ ≤
      (2 : ℝ) ^ p *
        max (8 * (3 : ℝ) ^ α) (max ((2 : ℝ) ^ (2 * p - β + 3)) (16 * (3 : ℝ) ^ β)) *
        (A_tm + c_step + A_sp) * W * (|t₂.1 - t₁.1| ^ α + |x₂ - x₁| ^ β) := by
  intro Zc
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hx1_abs : |x₁| ≤ K := abs_le.mpr ⟨hx₁.1, hx₁.2⟩
  have hx2_abs : |x₂| ≤ K := abs_le.mpr ⟨hx₂.1, hx₂.2⟩
  have hK : 0 ≤ K := le_trans (abs_nonneg x₁) hx1_abs
  have hW_nn : 0 ≤ W := le_trans (hw_nn 0) (hw_bd 0 (by simp; linarith))
  have hh_pos : 0 < (b - a) / (M : ℝ) :=
    div_pos (sub_pos.mpr hab) (by exact_mod_cast (by omega : 0 < M))
  have hj_gap : ∀ j : ℕ, timeGridPt a b M (j + 1) - timeGridPt a b M j = (b - a) / (M : ℝ) :=
    fun j ↦ by rw [timeGridPt_sub_timeGridPt]; push_cast; ring
  have hpt_val : ∀ (t : Icc a b) {x : ℝ}, |x| ≤ K →
      Integrable (fun om ↦ |Zc om t x| ^ p) μ ∧ ∫ om, |Zc om t x| ^ p ∂μ ≤ 4 * C_p * W := by
    intro t x hx
    obtain ⟨j, hj, ht⟩ := exists_timeGridPt_mem_Icc hab hM t.2
    let kj : Fin (M + 1) := ⟨j, by omega⟩; let kjp1 : Fin (M + 1) := ⟨j + 1, by omega⟩
    let θ := (t.1 - timeGridPt a b M j) / ((b - a) / (M : ℝ))
    have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
    have hθ_le1 : θ ≤ 1 := (div_le_one hh_pos).mpr (by linarith [ht.2, hj_gap j])
    have hpt : ∀ om, |Zc om t x| ^ p ≤
        |spatialLinearInterp N (U (timeGridPt a b M kj.1) · om) x| ^ p +
          |spatialLinearInterp N (U (timeGridPt a b M kjp1.1) · om) x| ^ p := fun om ↦ by
      dsimp only [Zc]; rw [piecewiseTimeInterp_apply_of_mem_Icc hab hM _ hj ht x]
      exact abs_convex_rpow_le hp0 hθ_nn hθ_le1 _ _
    have hmeas : AEStronglyMeasurable (fun om ↦ |Zc om t x| ^ p) μ :=
      ((continuous_abs.measurable.comp_aemeasurable
        (aemeasurable_piecewiseTimeInterp_eval hU_m t x)).pow_const p).aestronglyMeasurable
    have h1 := integral_spatialLinearInterp_rpow_le hN (hU_m kj) hp hCp hw_bd
      (h_val_int kj) (h_val_bd kj) hx
    have h2 := integral_spatialLinearInterp_rpow_le hN (hU_m kjp1) hp hCp hw_bd
      (h_val_int kjp1) (h_val_bd kjp1) hx
    have hsum_int : Integrable (fun om ↦
        |spatialLinearInterp N (U (timeGridPt a b M kj.1) · om) x| ^ p +
        |spatialLinearInterp N (U (timeGridPt a b M kjp1.1) · om) x| ^ p) μ := h1.1.add h2.1
    have hint : Integrable (fun om ↦ |Zc om t x| ^ p) μ :=
      hsum_int.mono' hmeas (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt om)
    refine ⟨hint, (integral_mono hint hsum_int hpt).trans ?_⟩
    rw [integral_add h1.1 h2.1]; linarith [h1.2, h2.2]
  have hsp_t : ∀ t : Icc a b,
      Integrable (fun om ↦ |Zc om t x₂ - Zc om t x₁| ^ p) μ ∧
      ∫ om, |Zc om t x₂ - Zc om t x₁| ^ p ∂μ ≤
        2 * max ((2 : ℝ) ^ (2 * p - β + 2)) (8 * (3 : ℝ) ^ β) * A_sp * W * |x₂ - x₁| ^ β := by
    intro t
    obtain ⟨j, hj, ht⟩ := exists_timeGridPt_mem_Icc hab hM t.2
    let kj : Fin (M + 1) := ⟨j, by omega⟩; let kjp1 : Fin (M + 1) := ⟨j + 1, by omega⟩
    let θ := (t.1 - timeGridPt a b M j) / ((b - a) / (M : ℝ))
    have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
    have hθ_le1 : θ ≤ 1 := (div_le_one hh_pos).mpr (by linarith [ht.2, hj_gap j])
    let d1 := fun om ↦ spatialLinearInterp N (U (timeGridPt a b M kj.1) · om) x₂ -
      spatialLinearInterp N (U (timeGridPt a b M kj.1) · om) x₁
    let d2 := fun om ↦ spatialLinearInterp N (U (timeGridPt a b M kjp1.1) · om) x₂ -
      spatialLinearInterp N (U (timeGridPt a b M kjp1.1) · om) x₁
    have hpt : ∀ om, |Zc om t x₂ - Zc om t x₁| ^ p ≤ |d1 om| ^ p + |d2 om| ^ p := fun om ↦ by
      have heq : Zc om t x₂ - Zc om t x₁ = (1 - θ) * d1 om + θ * d2 om := by
        dsimp only [Zc, d1, d2]
        rw [piecewiseTimeInterp_apply_of_mem_Icc hab hM _ hj ht x₂,
          piecewiseTimeInterp_apply_of_mem_Icc hab hM _ hj ht x₁]; ring
      rw [heq]; exact abs_convex_rpow_le hp0 hθ_nn hθ_le1 (d1 om) (d2 om)
    have hmeas : AEStronglyMeasurable (fun om ↦ |Zc om t x₂ - Zc om t x₁| ^ p) μ :=
      ((continuous_abs.measurable.comp_aemeasurable
        ((aemeasurable_piecewiseTimeInterp_eval hU_m t x₂).sub
          (aemeasurable_piecewiseTimeInterp_eval hU_m t x₁))).pow_const p).aestronglyMeasurable
    have h1 := integral_spatialLinearInterp_space_rpow_le hN (hU_m kj) hp hβ₀ hβp hAsp hw_nn
      hw_bd (h_sp_int kj) (h_sp_bd kj) hx1_abs hx2_abs
    have h2 := integral_spatialLinearInterp_space_rpow_le hN (hU_m kjp1) hp hβ₀ hβp hAsp hw_nn
      hw_bd (h_sp_int kjp1) (h_sp_bd kjp1) hx1_abs hx2_abs
    have hsum_int : Integrable (fun om ↦ |d1 om| ^ p + |d2 om| ^ p) μ := h1.1.add h2.1
    have hint : Integrable (fun om ↦ |Zc om t x₂ - Zc om t x₁| ^ p) μ :=
      hsum_int.mono' hmeas (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt om)
    refine ⟨hint, (integral_mono hint hsum_int hpt).trans ?_⟩
    dsimp only [d1, d2]; rw [integral_add h1.1 h2.1]; linarith [h1.2, h2.2]
  have hval := hpt_val t₁ hx1_abs
  have htm := integral_piecewiseTimeInterp_time_rpow_le hab hM hN hU_m hp hα₀ hαp
    hAtm hc_step h_step hw_nn hw_bd h_tm_int h_tm_bd (t₁ := t₁) (t₂ := t₂) hx2_abs
  have hsp := hsp_t t₁
  have hpt : ∀ om, |Zc om t₂ x₂ - Zc om t₁ x₁| ^ p ≤
      (2 : ℝ) ^ p * (|Zc om t₂ x₂ - Zc om t₁ x₂| ^ p +
        |Zc om t₁ x₂ - Zc om t₁ x₁| ^ p) := fun om ↦ by
    rw [show Zc om t₂ x₂ - Zc om t₁ x₁ =
      (Zc om t₂ x₂ - Zc om t₁ x₂) + (Zc om t₁ x₂ - Zc om t₁ x₁) by ring]
    exact abs_add_rpow_le hp0 _ _
  have hmeas_full : AEStronglyMeasurable (fun om ↦ |Zc om t₂ x₂ - Zc om t₁ x₁| ^ p) μ :=
    ((continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_piecewiseTimeInterp_eval hU_m t₂ x₂).sub
        (aemeasurable_piecewiseTimeInterp_eval hU_m t₁ x₁))).pow_const p).aestronglyMeasurable
  have hrhs_int : Integrable (fun om ↦ (2 : ℝ) ^ p *
      (|Zc om t₂ x₂ - Zc om t₁ x₂| ^ p + |Zc om t₁ x₂ - Zc om t₁ x₁| ^ p)) μ :=
    (htm.1.add hsp.1).const_mul _
  have hint_full : Integrable (fun om ↦ |Zc om t₂ x₂ - Zc om t₁ x₁| ^ p) μ :=
    hrhs_int.mono' hmeas_full (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt om)
  refine ⟨hval.1, hval.2, hint_full, (integral_mono hint_full hrhs_int hpt).trans ?_⟩
  rw [integral_const_mul, integral_add htm.1 hsp.1]
  let Cmax : ℝ := max (8 * (3 : ℝ) ^ α) (max ((2 : ℝ) ^ (2 * p - β + 3)) (16 * (3 : ℝ) ^ β))
  have hCtm_le : max ((2 : ℝ) ^ (p + 2)) (8 * (3 : ℝ) ^ α) ≤ Cmax :=
    max_le (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (le_trans (le_max_left _ _) (le_max_right _ _))) (le_max_left _ _)
  have hCsp_le : 2 * max ((2 : ℝ) ^ (2 * p - β + 2)) (8 * (3 : ℝ) ^ β) ≤ Cmax := by
    have h2p_eq : 2 * (2 : ℝ) ^ (2 * p - β + 2) = (2 : ℝ) ^ (2 * p - β + 3) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [mul_max_of_nonneg _ _ (by norm_num), h2p_eq, show (2 : ℝ) * (8 * (3 : ℝ) ^ β) =
      16 * (3 : ℝ) ^ β by ring]
    exact le_max_right _ _
  have htm_bd' : ∫ om, |Zc om t₂ x₂ - Zc om t₁ x₂| ^ p ∂μ ≤
      Cmax * (A_tm + c_step + A_sp) * W * |t₂.1 - t₁.1| ^ α := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul hCtm_le (le_add_of_nonneg_right hAsp) (add_nonneg hAtm hc_step) (by positivity))
      (by positivity : 0 ≤ W * |t₂.1 - t₁.1| ^ α)
    exact (htm.2.trans_eq (by ring)).trans (h1.trans_eq (by ring))
  have hsp_bd' : ∫ om, |Zc om t₁ x₂ - Zc om t₁ x₁| ^ p ∂μ ≤
      Cmax * (A_tm + c_step + A_sp) * W * |x₂ - x₁| ^ β := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul hCsp_le (by linarith : A_sp ≤ A_tm + c_step + A_sp) hAsp (by positivity))
      (by positivity : 0 ≤ W * |x₂ - x₁| ^ β)
    exact (hsp.2.trans_eq (by ring)).trans (h1.trans_eq (by ring))
  calc (2 : ℝ) ^ p * (∫ om, |Zc om t₂ x₂ - Zc om t₁ x₂| ^ p ∂μ +
        ∫ om, |Zc om t₁ x₂ - Zc om t₁ x₁| ^ p ∂μ)
      ≤ (2 : ℝ) ^ p * (Cmax * (A_tm + c_step + A_sp) * W * |t₂.1 - t₁.1| ^ α +
          Cmax * (A_tm + c_step + A_sp) * W * |x₂ - x₁| ^ β) := by gcongr
    _ = (2 : ℝ) ^ p * Cmax * (A_tm + c_step + A_sp) * W *
          (|t₂.1 - t₁.1| ^ α + |x₂ - x₁| ^ β) := by ring

/-- Positive-time uniform-in-`N` `L^p` moment and space-time increment bounds on
`piecewiseTimeInterpPos` over `Icc ε T × Icc (-K) K` with temporal exponent `α`, spatial exponent
`β`, and spatial weight `w`, when the grid floor satisfies `a ≤ ε`. -/
lemma integral_piecewiseTimeInterpPos_spacetime_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a T ε : ℝ} (ha : 0 < a) (haε : a ≤ ε) (hεT : ε < T)
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {U : ℝ → ℤ → Ω → ℝ}
    (hU_m : ∀ k : Fin (M + 1), ∀ z : ℤ, AEMeasurable (U (timeGridPt a T M k.1) z) μ)
    {p α β A_sp A_tm C_p ε_step c_step K W : ℝ}
    (hp : 1 ≤ p) (hα₀ : 0 ≤ α) (hαp : α ≤ p) (hβ₀ : 0 ≤ β) (hβp : β ≤ p)
    (hAsp : 0 ≤ A_sp) (hAtm : 0 ≤ A_tm) (hCp : 0 ≤ C_p) (hc_step : 0 ≤ c_step)
    (h_step : ε_step ≤ c_step * ((T - a) / (M : ℝ)) ^ α)
    {w : ℤ → ℝ} (hw_nn : ∀ z : ℤ, 0 ≤ w z)
    (hw_bd : ∀ z : ℤ, |(z : ℝ)| / (N : ℝ) ≤ K + 1 → w z ≤ W)
    (h_val_int : ∀ k : Fin (M + 1), ∀ z : ℤ,
      Integrable (fun om ↦ |U (timeGridPt a T M k.1) z om| ^ p) μ)
    (h_val_bd : ∀ k : Fin (M + 1), ∀ z : ℤ,
      ∫ om, |U (timeGridPt a T M k.1) z om| ^ p ∂μ ≤ C_p * w z)
    (h_sp_int : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
      Integrable (fun om ↦
        |U (timeGridPt a T M k.1) z' om - U (timeGridPt a T M k.1) z om| ^ p) μ)
    (h_sp_bd : ∀ k : Fin (M + 1), ∀ z z' : ℤ,
      ∫ om, |U (timeGridPt a T M k.1) z' om - U (timeGridPt a T M k.1) z om| ^ p ∂μ ≤
        A_sp * (|(z' : ℝ) - (z : ℝ)| / (N : ℝ)) ^ β * (w z' + w z))
    (h_tm_int : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
      Integrable (fun om ↦
        |U (timeGridPt a T M k₂.1) z om - U (timeGridPt a T M k₁.1) z om| ^ p) μ)
    (h_tm_bd : ∀ k₁ k₂ : Fin (M + 1), k₁.1 ≤ k₂.1 → ∀ z : ℤ,
      ∫ om, |U (timeGridPt a T M k₂.1) z om - U (timeGridPt a T M k₁.1) z om| ^ p ∂μ ≤
        (A_tm * (timeGridPt a T M k₂.1 - timeGridPt a T M k₁.1) ^ α + ε_step) * w z)
    (t₁ t₂ : Ioc (0 : ℝ) T) (ht₁ : t₁.1 ∈ Icc ε T) (ht₂ : t₂.1 ∈ Icc ε T)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (-K) K) (hx₂ : x₂ ∈ Icc (-K) K) :
    let ZcPos : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦
      piecewiseTimeInterpPos ha (haε.trans_lt hεT) M
        (fun k ↦ spatialLinearInterp N (U (timeGridPt a T M k.1) · om))
    Integrable (fun om ↦ |ZcPos om t₁ x₁| ^ p) μ ∧
    ∫ om, |ZcPos om t₁ x₁| ^ p ∂μ ≤ 4 * C_p * W ∧
    Integrable (fun om ↦ |ZcPos om t₂ x₂ - ZcPos om t₁ x₁| ^ p) μ ∧
    ∫ om, |ZcPos om t₂ x₂ - ZcPos om t₁ x₁| ^ p ∂μ ≤
      (2 : ℝ) ^ p *
        max (8 * (3 : ℝ) ^ α) (max ((2 : ℝ) ^ (2 * p - β + 3)) (16 * (3 : ℝ) ^ β)) *
        (A_tm + c_step + A_sp) * W * (|t₂.1 - t₁.1| ^ α + |x₂ - x₁| ^ β) := by
  intro ZcPos
  have haT : a < T := haε.trans_lt hεT
  let s₁ : Icc a T := ⟨t₁.1, haε.trans ht₁.1, t₁.2.2⟩
  let s₂ : Icc a T := ⟨t₂.1, haε.trans ht₂.1, t₂.2.2⟩
  have heq₁ : ∀ om, ZcPos om t₁ =
      piecewiseTimeInterp a T M
        (fun k ↦ spatialLinearInterp N (U (timeGridPt a T M k.1) · om)) s₁ :=
    fun om ↦ piecewiseTimeInterpPos_apply_of_le ha haT M _ (haε.trans ht₁.1)
  have heq₂ : ∀ om, ZcPos om t₂ =
      piecewiseTimeInterp a T M
        (fun k ↦ spatialLinearInterp N (U (timeGridPt a T M k.1) · om)) s₂ :=
    fun om ↦ piecewiseTimeInterpPos_apply_of_le ha haT M _ (haε.trans ht₂.1)
  have hres := integral_piecewiseTimeInterp_spacetime_rpow_le haT hM hN hU_m
    hp hα₀ hαp hβ₀ hβp hAsp hAtm hCp hc_step h_step hw_nn hw_bd h_val_int h_val_bd
    h_sp_int h_sp_bd h_tm_int h_tm_bd s₁ s₂ hx₁ hx₂
  simpa only [heq₁, heq₂] using hres

end TimeIncrementBounds

section CompactBoxProximity

private lemma upgraded_Z_ae_eq' {Ω : Type*} [MeasurableSpace Ω]
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R) :
    ∀ᵐ om ∂μ, ∀ τ x, Z' τ x om = Z τ x om := by
  have hsub : {om | ¬∀ τ x, Z' τ x om = Z τ x om} ⊆ Goodᶜ := fun om hom hG ↦
    hom fun τ x ↦ hU.Z'_eq τ x om hG
  exact ae_iff.mpr (measure_mono_null hsub hU.good_null)

private lemma ae_transfer_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {q : ℕ} {B : ℝ} (heq : f =ᵐ[μ] g)
    (hf_int : Integrable (fun om ↦ |f om| ^ q) μ) (hf_bd : ∫ om, |f om| ^ q ∂μ ≤ B) :
    Integrable (fun om ↦ |g om| ^ q) μ ∧ ∫ om, |g om| ^ q ∂μ ≤ B := by
  have hpow : (fun om ↦ |f om| ^ q) =ᵐ[μ] (fun om ↦ |g om| ^ q) :=
    heq.mono fun om (hom : f om = g om) ↦ by dsimp only; rw [hom]
  exact ⟨hf_int.congr hpow, (integral_congr_ae hpow.symm).trans_le hf_bd⟩

/-- Almost-sure Borel measurability of `piecewiseTimeInterp` into `C(Icc a b, C(ℝ, ℝ))` from
almost-everywhere measurable lattice values at the grid nodes. -/
lemma aemeasurable_piecewiseTimeInterp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : ℝ} (M N : ℕ) {U : Fin (M + 1) → ℤ → Ω → ℝ}
    (hU : ∀ (k : Fin (M + 1)) (z : ℤ), AEMeasurable (U k z) μ) :
    AEMeasurable (fun om ↦ piecewiseTimeInterp a b M
      (fun k ↦ spatialLinearInterp N (U k · om))) μ := by
  let V : Fin (M + 1) → ℤ → Ω → ℝ := fun k z ↦ (hU k z).mk (U k z)
  have hV_m : ∀ k z, Measurable (V k z) := fun k z ↦ (hU k z).measurable_mk
  have hall : ∀ᵐ om ∂μ, ∀ p : Fin (M + 1) × ℤ, U p.1 p.2 om = V p.1 p.2 om :=
    ae_all_iff.mpr fun p ↦ (hU p.1 p.2).ae_eq_mk
  let W : Ω → C(Icc a b, C(ℝ, ℝ)) := fun om ↦
    piecewiseTimeInterp a b M (fun k ↦ spatialLinearInterp N (V k · om))
  have hW_m : Measurable W := by
    refine ContinuousMap.measurable_iff_eval.mpr fun t ↦
      ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_
    change Measurable (fun om ↦ piecewiseTimeInterp a b M
      (fun k ↦ spatialLinearInterp N (V k · om)) t x)
    simp_rw [piecewiseTimeInterp_apply]
    refine Finset.measurable_sum (Finset.univ : Finset (Fin (M + 1))) fun k _ ↦
      Measurable.const_mul ?_ _
    by_cases hN : N = 0
    · subst hN; simp [measurable_const]
    · simp_rw [spatialLinearInterp_apply_of_ne_zero hN]
      exact ((hV_m k _).const_mul _).add ((hV_m k _).const_mul _)
  refine hW_m.aemeasurable.congr (hall.mono fun om hom ↦ ?_)
  dsimp only [W]; congr 1; funext k; congr 1; funext z; exact (hom (k, z)).symm

/-- Almost-sure Borel measurability of `piecewiseTimeInterpPos` into `C(Ioc 0 b, C(ℝ, ℝ))`
from almost-everywhere measurable lattice values at the grid nodes. -/
lemma aemeasurable_piecewiseTimeInterpPos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (M N : ℕ) {U : Fin (M + 1) → ℤ → Ω → ℝ}
    (hU : ∀ (k : Fin (M + 1)) (z : ℤ), AEMeasurable (U k z) μ) :
    AEMeasurable (fun om ↦ piecewiseTimeInterpPos ha hab M
      (fun k ↦ spatialLinearInterp N (U k · om))) μ := by
  let V : Fin (M + 1) → ℤ → Ω → ℝ := fun k z ↦ (hU k z).mk (U k z)
  have hV_m : ∀ k z, Measurable (V k z) := fun k z ↦ (hU k z).measurable_mk
  have hall : ∀ᵐ om ∂μ, ∀ p : Fin (M + 1) × ℤ, U p.1 p.2 om = V p.1 p.2 om :=
    ae_all_iff.mpr fun p ↦ (hU p.1 p.2).ae_eq_mk
  let W : Ω → C(Ioc (0 : ℝ) b, C(ℝ, ℝ)) := fun om ↦
    piecewiseTimeInterpPos ha hab M (fun k ↦ spatialLinearInterp N (V k · om))
  have hW_m : Measurable W := by
    refine ContinuousMap.measurable_iff_eval.mpr fun t ↦
      ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_
    change Measurable (fun om ↦ piecewiseTimeInterp a b M
      (fun k ↦ spatialLinearInterp N (V k · om))
      ⟨max a t.1, le_max_left _ _, max_le hab.le t.2.2⟩ x)
    simp_rw [piecewiseTimeInterp_apply]
    refine Finset.measurable_sum (Finset.univ : Finset (Fin (M + 1))) fun k _ ↦
      Measurable.const_mul ?_ _
    by_cases hN : N = 0
    · subst hN; simp [measurable_const]
    · simp_rw [spatialLinearInterp_apply_of_ne_zero hN]
      exact ((hV_m k _).const_mul _).add ((hV_m k _).const_mul _)
  refine hW_m.aemeasurable.congr (hall.mono fun om hom ↦ ?_)
  dsimp only [W]; congr 2; funext k; congr 1; funext z; exact (hom (k, z)).symm

private noncomputable def boxOscConst (α lam C_D C_xi C_E : ℝ) (R : ℕ) : ℝ :=
  let q : ℕ := 2 * 2 ^ 4
  let C_d : ℝ := (3 : ℝ) ^ q * ((|α| / 2) ^ q + (|α| / 2) ^ q + (|α| + C_D) ^ q)
  let C_M : ℝ := (3 : ℝ) ^ q * (2 + C_d)
  let C_sup : ℝ := (3 : ℝ) ^ q * (1 + C_d + ((q : ℝ) / ((q : ℝ) - 1)) ^ q * C_M)
  let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
  let C_ros : ℝ := DiscreteHeat.discreteRosenthalConst 4 * ((2 ^ 4 : ℝ) ^ (2 ^ 4)) *
      C_cov ^ (2 ^ 4) + DiscreteHeat.discreteRosenthalConst 4 * C_xi ^ q * C_sup
  (2 : ℝ) ^ q * (C_d + ((q : ℝ) / ((q : ℝ) - 1)) ^ q * C_ros)

private lemma boxOscConst_nonneg (α lam : ℝ) {C_D C_xi C_E : ℝ}
    (hCD : 0 ≤ C_D) (hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E) (R : ℕ) :
    0 ≤ boxOscConst α lam C_D C_xi C_E R := by
  have := (DiscreteHeat.discreteRosenthalConst_pos 4).le; dsimp only [boxOscConst]; positivity

private lemma probReal_piecewiseTimeInterp_box_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b a' b' s₀ : ℝ} (hs₀ : 0 ≤ s₀) (ha : a ≤ a') (ha'b' : a' < b') (hb' : b' ≤ b)
    (hb : b ≤ T) (M : ℕ) (hM : 1 ≤ M)
    (hb_len : (N : ℝ) ^ 2 * ((b - a) / (M : ℝ)) ≤ 1)
    (hs₀_cell : ∀ j < M, a' ≤ timeGridPt a b M (j + 1) → s₀ ≤ timeGridPt a b M j)
    {YPath : Ω → LineSkorokhodSpace a' b'}
    (hY_eq : ∀ᵐ om ∂μ, ∀ t : Icc a' b',
      YPath om t = spatialLinearInterp N (Z ((N : ℝ) ^ 2 * t.1) · om))
    {K δ B : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hB0 : 0 ≤ B)
    (hZ'_int : ∀ u ∈ Icc ((N : ℝ) ^ 2 * s₀) ((N : ℝ) ^ 2 * b),
      ∀ y : ℤ, |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 3 →
        Integrable (fun om ↦ |Z' u y om| ^ 32) μ)
    (hZ'_bd : ∀ u ∈ Icc ((N : ℝ) ^ 2 * s₀) ((N : ℝ) ^ 2 * b),
      ∀ y : ℤ, |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 3 →
        ∫ om, |Z' u y om| ^ 32 ∂μ ≤ B) :
    μ.real {om | ∃ (t : Icc a' b') (x : ℝ), |x| ≤ K ∧
      δ < |piecewiseTimeInterp a b M
        (fun k ↦ spatialLinearInterp N (Z ((N : ℝ) ^ 2 * timeGridPt a b M k.1) · om))
        ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩ x - YPath om t x|} ≤
      (M : ℝ) * (2 * ((Nat.ceil (K * (N : ℝ)) : ℤ) : ℝ) + 5) *
        ((2 / δ) ^ 32 * boxOscConst α lam C_D C_xi C_E R *
          (((N : ℝ) ^ 2 * ((b - a) / (M : ℝ))) ^ 32 + ((N : ℝ) ^ 16)⁻¹) * B) := by
  let C_osc : ℝ := boxOscConst α lam C_D C_xi C_E R
  have hC_osc_nn : 0 ≤ C_osc := boxOscConst_nonneg α lam hCD hCxi hCE R
  have hab : a < b := ha.trans_lt (ha'b'.trans_le hb')
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let L : ℤ := (Nat.ceil (K * (N : ℝ)) : ℤ) + 2
  let J : Finset ℕ := (Finset.range M).filter (fun j ↦ a' ≤ timeGridPt a b M (j + 1))
  let Ys : Finset ℤ := Finset.Icc (-L) L
  have hex : ∀ p ∈ J ×ˢ Ys, ∃ oscZ : Ω → ℝ,
      Measurable oscZ ∧ (∀ om, 0 ≤ oscZ om) ∧
      (∀ᵐ om ∂μ, ∀ u ∈ Icc ((N : ℝ) ^ 2 * timeGridPt a b M p.1)
          ((N : ℝ) ^ 2 * timeGridPt a b M (p.1 + 1)),
        |Z' u p.2 om - Z' ((N : ℝ) ^ 2 * timeGridPt a b M p.1) p.2 om| ≤ oscZ om) ∧
      Integrable (fun om ↦ oscZ om ^ 32) μ ∧
      ∫ om, oscZ om ^ 32 ∂μ ≤
        C_osc * (((N : ℝ) ^ 2 * ((b - a) / (M : ℝ))) ^ 32 + ((N : ℝ) ^ 16)⁻¹) * B := by
    rintro ⟨j, y⟩ hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hjM, hja'⟩, hy_lo, hy_hi⟩
    have hs₀_j : s₀ ≤ timeGridPt a b M j := hs₀_cell j hjM hja'
    have h_mono : timeGridPt a b M j ≤ timeGridPt a b M (j + 1) :=
      timeGridPt_mono hab.le M (Nat.le_succ j)
    have hjp1_b : timeGridPt a b M (j + 1) ≤ b :=
      (timeGridPt_mem_Icc hab.le hM hjM).2
    have hgap : timeGridPt a b M (j + 1) - timeGridPt a b M j = (b - a) / (M : ℝ) := by
      rw [timeGridPt_sub_timeGridPt]; push_cast; ring
    have ha_j : 0 ≤ (N : ℝ) ^ 2 * timeGridPt a b M j :=
      mul_nonneg (sq_nonneg _) (hs₀.trans hs₀_j)
    have hb_j : (N : ℝ) ^ 2 * timeGridPt a b M (j + 1) ≤ (N : ℝ) ^ 2 * T :=
      mul_le_mul_of_nonneg_left (hjp1_b.trans hb) (sq_nonneg _)
    have hlen_j : (N : ℝ) ^ 2 * timeGridPt a b M (j + 1) -
        (N : ℝ) ^ 2 * timeGridPt a b M j ≤ 1 := by
      rw [← mul_sub, hgap]; exact hb_len
    have hz_mem : ∀ u ∈ Icc ((N : ℝ) ^ 2 * timeGridPt a b M j)
          ((N : ℝ) ^ 2 * timeGridPt a b M (j + 1)),
        u ∈ Icc ((N : ℝ) ^ 2 * s₀) ((N : ℝ) ^ 2 * b) := fun u hu ↦
      ⟨(mul_le_mul_of_nonneg_left hs₀_j (sq_nonneg _)).trans hu.1,
        hu.2.trans (mul_le_mul_of_nonneg_left hjp1_b (sq_nonneg _))⟩
    have hz_abs : ∀ z ∈ ({y - 1, y, y + 1} : Finset ℤ),
        |z| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 3 := by
      dsimp only [L] at hy_lo hy_hi; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact abs_le.mpr ⟨by omega, by omega⟩
    have hq_eq : 2 * 2 ^ 4 = (32 : ℕ) := by norm_num
    obtain ⟨oscZ, hm, hnn, hae, hint, hbd⟩ := exists_interval_osc_bound_of_upgraded hN hCD hCxi
      hCE hU (mul_le_mul_of_nonneg_left h_mono (sq_nonneg _)) ha_j hb_j hlen_j y 4
      (fun u hu z hz ↦ by simpa only [hq_eq] using hZ'_int u (hz_mem u hu) z (hz_abs z hz))
      hB0 (fun u hu z hz ↦ by simpa only [hq_eq] using hZ'_bd u (hz_mem u hu) z (hz_abs z hz))
    refine ⟨oscZ, hm, hnn, hae, by simpa only [hq_eq] using hint, ?_⟩
    rw [← mul_sub, hgap] at hbd
    rw [← hq_eq, show (16 : ℕ) = 2 ^ 4 by norm_num]; exact hbd
  classical
  let osc : ℕ × ℤ → Ω → ℝ := fun p ↦ if hp : p ∈ J ×ˢ Ys then (hex p hp).choose else 0
  have hosc_nn : ∀ p ∈ J ×ˢ Ys, ∀ om, 0 ≤ osc p om := fun p hp ↦ by
    simp only [osc, hp, ↓reduceDIte]; exact (hex p hp).choose_spec.2.1
  have hosc_int : ∀ p ∈ J ×ˢ Ys, Integrable (fun om ↦ osc p om ^ 32) μ := fun p hp ↦ by
    simp only [osc, hp, ↓reduceDIte]; exact (hex p hp).choose_spec.2.2.2.1
  have hosc_bd : ∀ p ∈ J ×ˢ Ys, ∫ om, osc p om ^ 32 ∂μ ≤
      C_osc * (((N : ℝ) ^ 2 * ((b - a) / (M : ℝ))) ^ 32 + ((N : ℝ) ^ 16)⁻¹) * B :=
    fun p hp ↦ by simp only [osc, hp, ↓reduceDIte]; exact (hex p hp).choose_spec.2.2.2.2
  have hball_ae : ∀ᵐ om ∂μ, ∀ p ∈ J ×ˢ Ys,
      ∀ u ∈ Icc ((N : ℝ) ^ 2 * timeGridPt a b M p.1)
          ((N : ℝ) ^ 2 * timeGridPt a b M (p.1 + 1)),
        |Z' u p.2 om - Z' ((N : ℝ) ^ 2 * timeGridPt a b M p.1) p.2 om| ≤ osc p om :=
    (ae_ball_iff (J ×ˢ Ys).finite_toSet.countable).mpr fun p hp ↦ by
      have hp' : p ∈ J ×ˢ Ys := hp
      simp only [osc, hp', ↓reduceDIte]; exact (hex p hp').choose_spec.2.2.1
  let GoodEq : Set Ω := {om | (∀ τ y, Z' τ y om = Z τ y om) ∧
    (∀ t : Icc a' b', YPath om t = spatialLinearInterp N (Z ((N : ℝ) ^ 2 * t.1) · om)) ∧
    (∀ p ∈ J ×ˢ Ys, ∀ u ∈ Icc ((N : ℝ) ^ 2 * timeGridPt a b M p.1)
        ((N : ℝ) ^ 2 * timeGridPt a b M (p.1 + 1)),
      |Z' u p.2 om - Z' ((N : ℝ) ^ 2 * timeGridPt a b M p.1) p.2 om| ≤ osc p om)}
  have hGood_null : μ GoodEqᶜ = 0 :=
    ae_iff.mp ((upgraded_Z_ae_eq' hU).and (hY_eq.and hball_ae))
  let Bad : ℕ × ℤ → Set Ω := fun p ↦ {om | δ / 2 < osc p om}
  let S : Set Ω := {om | ∃ (t : Icc a' b') (x : ℝ), |x| ≤ K ∧
    δ < |piecewiseTimeInterp a b M
      (fun k ↦ spatialLinearInterp N (Z ((N : ℝ) ^ 2 * timeGridPt a b M k.1) · om))
      ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩ x - YPath om t x|}
  have hsub : S ⊆ GoodEqᶜ ∪ ⋃ p ∈ J ×ˢ Ys, Bad p := by
    intro om homS
    by_cases hG : om ∈ GoodEq
    · refine Or.inr ?_; simp only [mem_iUnion]; by_contra! hnoBad
      rcases homS with ⟨t, x, hx, hgt⟩
      have ht_ab : t.1 ∈ Icc a b := ⟨ha.trans t.2.1, t.2.2.trans hb'⟩
      obtain ⟨j, hjM, ht_cell⟩ := exists_timeGridPt_mem_Icc hab hM ht_ab
      have hj_mem : j ∈ J := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hjM, t.2.1.trans ht_cell.2⟩
      have hfl_mem : ∀ y ∈ ({⌊(N : ℝ) * x⌋, ⌊(N : ℝ) * x⌋ + 1} : Finset ℤ), y ∈ Ys :=
        fun y hy ↦ by
          rw [Finset.mem_Icc]; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          have hNx : |(N : ℝ) * x| ≤ (N : ℝ) * K := by
            rw [abs_mul, abs_of_nonneg hN_pos.le]; exact mul_le_mul_of_nonneg_left hx hN_pos.le
          have hL1 : (N : ℝ) * K ≤ (Nat.ceil (K * (N : ℝ)) : ℝ) := by
            rw [mul_comm]; exact Nat.le_ceil _
          have hlo : -((L : ℤ) : ℝ) ≤ (y : ℝ) := by
            dsimp only [L]; rcases hy with rfl | rfl <;> [skip; push_cast] <;>
              (push_cast; linarith [Int.sub_one_lt_floor ((N : ℝ) * x), neg_abs_le ((N : ℝ) * x)])
          have hhi : (y : ℝ) ≤ ((L : ℤ) : ℝ) := by
            dsimp only [L]; rcases hy with rfl | rfl <;> [skip; push_cast] <;>
              (push_cast; linarith [Int.floor_le ((N : ℝ) * x), le_abs_self ((N : ℝ) * x)])
          exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      have hosc_Z : ∀ y ∈ ({⌊(N : ℝ) * x⌋, ⌊(N : ℝ) * x⌋ + 1} : Finset ℤ),
          |Z ((N : ℝ) ^ 2 * timeGridPt a b M j) y om - Z ((N : ℝ) ^ 2 * t.1) y om| ≤ δ ∧
          |Z ((N : ℝ) ^ 2 * timeGridPt a b M (j + 1)) y om -
            Z ((N : ℝ) ^ 2 * t.1) y om| ≤ δ := fun y hy ↦ by
        have hp_mem : (j, y) ∈ J ×ˢ Ys := Finset.mem_product.mpr ⟨hj_mem, hfl_mem y hy⟩
        have hosc_le : osc (j, y) om ≤ δ / 2 := not_lt.mp (fun h ↦ hnoBad (j, y) hp_mem h)
        have ht_bd := hG.2.2 (j, y) hp_mem ((N : ℝ) ^ 2 * t.1)
          ⟨mul_le_mul_of_nonneg_left ht_cell.1 (sq_nonneg _),
            mul_le_mul_of_nonneg_left ht_cell.2 (sq_nonneg _)⟩
        have hjp1_bd := hG.2.2 (j, y) hp_mem ((N : ℝ) ^ 2 * timeGridPt a b M (j + 1))
          ⟨mul_le_mul_of_nonneg_left (timeGridPt_mono hab.le M (Nat.le_succ j)) (sq_nonneg _),
            le_rfl⟩
        rw [hG.1, hG.1] at ht_bd hjp1_bd
        rw [abs_sub_comm (Z ((N : ℝ) ^ 2 * timeGridPt a b M j) y om)]
        refine ⟨ht_bd.trans (by linarith),
          (abs_sub_le _ (Z ((N : ℝ) ^ 2 * timeGridPt a b M j) y om) _).trans ?_⟩
        rw [abs_sub_comm (Z ((N : ℝ) ^ 2 * timeGridPt a b M j) y om)]; linarith
      have hconv_le : ∀ {θ u v : ℝ}, 0 ≤ θ → θ ≤ 1 → |u| ≤ δ → |v| ≤ δ →
          |(1 - θ) * u + θ * v| ≤ δ := fun {θ u v} h0 h1 hu hv ↦ by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg h0]; nlinarith
      have hsli_bd : ∀ k_t : ℝ,
          (∀ y ∈ ({⌊(N : ℝ) * x⌋, ⌊(N : ℝ) * x⌋ + 1} : Finset ℤ),
            |Z k_t y om - Z ((N : ℝ) ^ 2 * t.1) y om| ≤ δ) →
          |spatialLinearInterp N (Z k_t · om) x -
            spatialLinearInterp N (Z ((N : ℝ) ^ 2 * t.1) · om) x| ≤ δ := fun k_t hk ↦ by
        rw [spatialLinearInterp_apply_of_ne_zero hN0, spatialLinearInterp_apply_of_ne_zero hN0,
          show (1 - Int.fract ((N : ℝ) * x)) * Z k_t ⌊(N : ℝ) * x⌋ om +
                Int.fract ((N : ℝ) * x) * Z k_t (⌊(N : ℝ) * x⌋ + 1) om -
              ((1 - Int.fract ((N : ℝ) * x)) * Z ((N : ℝ) ^ 2 * t.1) ⌊(N : ℝ) * x⌋ om +
                Int.fract ((N : ℝ) * x) * Z ((N : ℝ) ^ 2 * t.1) (⌊(N : ℝ) * x⌋ + 1) om) =
              (1 - Int.fract ((N : ℝ) * x)) *
                (Z k_t ⌊(N : ℝ) * x⌋ om - Z ((N : ℝ) ^ 2 * t.1) ⌊(N : ℝ) * x⌋ om) +
              Int.fract ((N : ℝ) * x) *
                (Z k_t (⌊(N : ℝ) * x⌋ + 1) om -
                  Z ((N : ℝ) ^ 2 * t.1) (⌊(N : ℝ) * x⌋ + 1) om) by ring]
        exact hconv_le (Int.fract_nonneg _) (Int.fract_lt_one _).le
          (hk _ (by simp)) (hk _ (by simp))
      have hd1 := hsli_bd ((N : ℝ) ^ 2 * timeGridPt a b M j) fun y hy ↦ (hosc_Z y hy).1
      have hd2 := hsli_bd ((N : ℝ) ^ 2 * timeGridPt a b M (j + 1)) fun y hy ↦ (hosc_Z y hy).2
      have htot : |piecewiseTimeInterp a b M
          (fun k ↦ spatialLinearInterp N (Z ((N : ℝ) ^ 2 * timeGridPt a b M k.1) · om))
          ⟨t.1, ht_ab⟩ x - YPath om t x| ≤ δ := by
        rw [hG.2.1 t, piecewiseTimeInterp_apply_of_mem_Icc hab hM _ hjM ht_cell x]
        let h : ℝ := (b - a) / (M : ℝ)
        have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by exact_mod_cast (by omega : 0 < M))
        have hj_gap : timeGridPt a b M (j + 1) - timeGridPt a b M j = h := by
          rw [timeGridPt_sub_timeGridPt]; push_cast; ring
        let θ : ℝ := (t.1 - timeGridPt a b M j) / h
        have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht_cell.1) hh_pos.le
        have hθ_le1 : θ ≤ 1 := (div_le_one hh_pos).mpr (by linarith [ht_cell.2])
        change |(1 - θ) * spatialLinearInterp N
            (Z ((N : ℝ) ^ 2 * timeGridPt a b M j) · om) x +
          θ * spatialLinearInterp N
            (Z ((N : ℝ) ^ 2 * timeGridPt a b M (j + 1)) · om) x -
          spatialLinearInterp N (Z ((N : ℝ) ^ 2 * t.1) · om) x| ≤ δ
        rw [show (1 - θ) * spatialLinearInterp N (Z ((N : ℝ) ^ 2 * timeGridPt a b M j) · om) x +
              θ * spatialLinearInterp N (Z ((N : ℝ) ^ 2 * timeGridPt a b M (j + 1)) · om) x -
              spatialLinearInterp N (Z ((N : ℝ) ^ 2 * t.1) · om) x =
            (1 - θ) * (spatialLinearInterp N (Z ((N : ℝ) ^ 2 * timeGridPt a b M j) · om) x -
                spatialLinearInterp N (Z ((N : ℝ) ^ 2 * t.1) · om) x) +
              θ * (spatialLinearInterp N (Z ((N : ℝ) ^ 2 * timeGridPt a b M (j + 1)) · om) x -
                spatialLinearInterp N (Z ((N : ℝ) ^ 2 * t.1) · om) x) by ring]
        exact hconv_le hθ_nn hθ_le1 hd1 hd2
      exact hgt.not_ge htot
    · exact Or.inl hG
  have hbad_le : ∀ p ∈ J ×ˢ Ys, μ.real (Bad p) ≤ (2 / δ) ^ 32 * C_osc *
      (((N : ℝ) ^ 2 * ((b - a) / (M : ℝ))) ^ 32 + ((N : ℝ) ^ 16)⁻¹) * B := fun p hp ↦ by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (.of_forall fun om ↦ pow_nonneg (hosc_nn p hp om) 32) (hosc_int p hp) ((δ / 2) ^ 32)
    have hmeas_le := measureReal_mono (μ := μ) (show Bad p ⊆ {om | (δ / 2) ^ 32 ≤ osc p om ^ 32}
      from fun om hom ↦ pow_le_pow_left₀ (by positivity) (show δ / 2 < osc p om from hom).le 32)
    have hpow_pos : (0 : ℝ) < (δ / 2) ^ 32 := by positivity
    have hle1 : (δ / 2) ^ 32 * μ.real (Bad p) ≤
        C_osc * (((N : ℝ) ^ 2 * ((b - a) / (M : ℝ))) ^ 32 + ((N : ℝ) ^ 16)⁻¹) * B :=
      (mul_le_mul_of_nonneg_left hmeas_le hpow_pos.le).trans (hmk.trans (hosc_bd p hp))
    refine ((le_div_iff₀' hpow_pos).mpr hle1).trans_eq ?_; field_simp [hδ.ne']
  have hcardJ : (J.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range M)
  have hcardYs : (Ys.card : ℝ) = 2 * ((Nat.ceil (K * (N : ℝ)) : ℤ) : ℝ) + 5 := by
    have hL_nn : 0 ≤ L := by dsimp [L]; positivity
    have hcard_int : (Ys.card : ℤ) = 2 * L + 1 := by
      dsimp only [Ys]; rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
    have : (Ys.card : ℝ) = (2 * L + 1 : ℝ) := by exact_mod_cast hcard_int
    dsimp only [L] at this; push_cast at this ⊢; linarith
  have hGood_real : μ.real GoodEqᶜ = 0 := by rw [Measure.real_def, hGood_null, ENNReal.toReal_zero]
  calc μ.real S
      ≤ μ.real (GoodEqᶜ ∪ ⋃ p ∈ J ×ˢ Ys, Bad p) := measureReal_mono hsub
    _ ≤ μ.real GoodEqᶜ + μ.real (⋃ p ∈ J ×ˢ Ys, Bad p) := measureReal_union_le _ _
    _ ≤ 0 + ∑ p ∈ J ×ˢ Ys, μ.real (Bad p) :=
        add_le_add hGood_real.le (measureReal_biUnion_finset_le (J ×ˢ Ys) Bad)
    _ ≤ ((J ×ˢ Ys).card : ℝ) * ((2 / δ) ^ 32 * C_osc *
          (((N : ℝ) ^ 2 * ((b - a) / (M : ℝ))) ^ 32 + ((N : ℝ) ^ 16)⁻¹) * B) := by
        rw [zero_add, ← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hbad_le
    _ ≤ (M : ℝ) * (2 * ((Nat.ceil (K * (N : ℝ)) : ℤ) : ℝ) + 5) *
          ((2 / δ) ^ 32 * C_osc *
            (((N : ℝ) ^ 2 * ((b - a) / (M : ℝ))) ^ 32 + ((N : ℝ) ^ 16)⁻¹) * B) := by
        rw [Finset.card_product, Nat.cast_mul, hcardYs]; gcongr

private lemma tendsto_const_mul_pow12_inv (C : ℝ) :
    Tendsto (fun N : ℕ ↦ C * ((N : ℝ) ^ 12)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 12) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 12 ≠ 0)).comp tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)

private lemma lattice_abs_div_le_add_four {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK : 0 < K)
    {y : ℤ} (hy : |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 3) :
    |(y : ℝ)| / (N : ℝ) ≤ K + 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hy_r : |(y : ℝ)| ≤ (Nat.ceil (K * (N : ℝ)) : ℝ) + 3 := by exact_mod_cast hy
  have hceil_lt : (Nat.ceil (K * (N : ℝ)) : ℝ) < K * (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ hN_pos]; nlinarith

private lemma box_rate_mul_pow12_inv_le {N : ℕ} (hN : 1 ≤ N) {K δ C_osc len gapN B : ℝ}
    (hK : 0 < K) (hδ : 0 < δ) (hC_osc : 0 ≤ C_osc) (hB : 0 ≤ B)
    (hgap_nn : 0 ≤ gapN) (hgap_le : gapN ≤ len * (N : ℝ)⁻¹) :
    ((N ^ 3 + 1 : ℕ) : ℝ) * (2 * ((Nat.ceil (K * (N : ℝ)) : ℤ) : ℝ) + 5) *
        ((2 / δ) ^ 32 * C_osc * (gapN ^ 32 + ((N : ℝ) ^ 16)⁻¹) * B) ≤
      2 * (2 * K + 7) * (2 / δ) ^ 32 * C_osc * (len ^ 32 + 1) * B * ((N : ℝ) ^ 12)⁻¹ := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
  have hM_le : ((N ^ 3 + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 3 := by
    push_cast; linarith [one_le_pow₀ hN_ge1 (n := 3)]
  have hY_le : 2 * ((Nat.ceil (K * (N : ℝ)) : ℤ) : ℝ) + 5 ≤ (2 * K + 7) * (N : ℝ) := by
    have hceil_lt : ((Nat.ceil (K * (N : ℝ)) : ℤ) : ℝ) < K * (N : ℝ) + 1 := by
      exact_mod_cast Nat.ceil_lt_add_one (by positivity : 0 ≤ K * (N : ℝ))
    linarith
  have hlen_le : gapN ^ 32 ≤ len ^ 32 * ((N : ℝ) ^ 16)⁻¹ := by
    have hinv_le : ((N : ℝ) ^ 32)⁻¹ ≤ ((N : ℝ) ^ 16)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr; norm_num)
    calc gapN ^ 32
        ≤ (len * (N : ℝ)⁻¹) ^ 32 := pow_le_pow_left₀ hgap_nn hgap_le 32
      _ ≤ len ^ 32 * ((N : ℝ) ^ 16)⁻¹ := by rw [mul_pow, inv_pow]; gcongr
  have hfac1 : ((N ^ 3 + 1 : ℕ) : ℝ) * (2 * ((Nat.ceil (K * (N : ℝ)) : ℤ) : ℝ) + 5) ≤
      2 * (2 * K + 7) * (N : ℝ) ^ 4 :=
    (mul_le_mul hM_le hY_le (by positivity) (by positivity)).trans_eq (by ring)
  have hfac2 : (2 / δ) ^ 32 * C_osc * (gapN ^ 32 + ((N : ℝ) ^ 16)⁻¹) * B ≤
      (2 / δ) ^ 32 * C_osc * (len ^ 32 + 1) * B * ((N : ℝ) ^ 16)⁻¹ :=
    (by gcongr : (2 / δ) ^ 32 * C_osc * (gapN ^ 32 + ((N : ℝ) ^ 16)⁻¹) * B ≤
      (2 / δ) ^ 32 * C_osc * (len ^ 32 * ((N : ℝ) ^ 16)⁻¹ + ((N : ℝ) ^ 16)⁻¹) * B).trans_eq
      (by ring)
  exact (mul_le_mul hfac1 hfac2 (by positivity) (by positivity)).trans_eq
    (by field_simp [hN_pos.ne'])

/-- Compact-box proximity in probability on `[a, b]` between `piecewiseTimeInterp` at grid size
`N ^ 3 + 1` and `YPath N`. -/
theorem tendsto_probReal_piecewiseTimeInterp_box
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T a b : ℝ} (hT : 0 < T) (ha0 : 0 ≤ a) (hab : a < b) (hbT : b ≤ T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    {YPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace a b}
    (hY_eq : ∀ᶠ N in atTop, ∀ᵐ om ∂P N, ∀ t : Icc a b,
      YPath N om t = spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * t.1) · om))
    {κ C_32 : ℝ} (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    (hMom32 : ∀ᶠ N in atTop, ∀ s ∈ Icc a b, ∀ x : ℤ,
      Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * s) x om| ^ 32) (P N) ∧
      ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂P N ≤
        C_32 * Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)))
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc a b) (x : ℝ), |x| ≤ K ∧
      δ < |piecewiseTimeInterp a b (N ^ 3 + 1)
        (fun k ↦ spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt a b (N ^ 3 + 1) k.1) · om)) t x -
        YPath N om t x|}) atTop (𝓝 0) := by
  obtain ⟨C_D, C_xi, C_E, R, hCD, hCxi, hCE, hU_ev⟩ :=
    eventually_exists_upgraded_microscopicHeat hT hSemi
  let C_osc : ℝ := boxOscConst α lam C_D C_xi C_E R
  let B : ℝ := C_32 * Real.exp (32 * κ * (K + 4))
  let C_tot : ℝ := 2 * (2 * K + 7) * (2 / δ) ^ 32 * C_osc * ((b - a) ^ 32 + 1) * B
  have hB0 : 0 ≤ B := mul_nonneg hC32 (Real.exp_pos _).le
  have hC_osc_nn : 0 ≤ C_osc := boxOscConst_nonneg α lam hCD hCxi hCE R
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_const_mul_pow12_inv C_tot)
  filter_upwards [hU_ev, hY_eq, hMom32, eventually_ge_atTop (Nat.ceil (b - a) + 1)] with
    N ⟨hN, Good, Z', D', E', hU⟩ hYN hM32 hN_ceil
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hba_le : b - a ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (b - a) ≤ N))
  have hb_len : (N : ℝ) ^ 2 * ((b - a) / ((N ^ 3 + 1 : ℕ) : ℝ)) ≤ 1 := by
    push_cast; rw [mul_div_assoc', div_le_one (by positivity)]; nlinarith [sq_nonneg (N : ℝ)]
  have hZZ' := upgraded_Z_ae_eq' hU
  have hZ'_bd : ∀ u ∈ Icc ((N : ℝ) ^ 2 * a) ((N : ℝ) ^ 2 * b),
      ∀ y : ℤ, |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 3 →
        Integrable (fun om ↦ |Z' u y om| ^ 32) (P N) ∧
        ∫ om, |Z' u y om| ^ 32 ∂P N ≤ B := fun u hu y hy ↦ by
    let s : ℝ := u / (N : ℝ) ^ 2
    have horig := hM32 s ⟨(le_div_iff₀' (sq_pos_of_pos hN_pos)).mpr hu.1,
      (div_le_iff₀' (sq_pos_of_pos hN_pos)).mpr hu.2⟩ y
    rw [show (N : ℝ) ^ 2 * s = u by dsimp only [s]; field_simp [hN_pos.ne']] at horig
    have htr := ae_transfer_moment_le (hZZ'.mono fun om hom ↦ (hom u y).symm) horig.1 horig.2
    refine ⟨htr.1, htr.2.trans ?_⟩
    dsimp only [B]; gcongr
    rw [show 32 * κ * |(y : ℝ)| / (N : ℝ) = 32 * κ * (|(y : ℝ)| / (N : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (lattice_abs_div_le_add_four hN hK hy) (by positivity)
  let gapN : ℝ := (N : ℝ) ^ 2 * ((b - a) / ((N ^ 3 + 1 : ℕ) : ℝ))
  have hbox := probReal_piecewiseTimeInterp_box_le hN hCD hCxi hCE hU ha0 le_rfl hab le_rfl
    hbT (N ^ 3 + 1) (by omega) hb_len (fun j _ _ ↦ by
      rw [timeGridPt_def]; have hba := sub_nonneg.mpr hab.le
      linarith [(by positivity : (0 : ℝ) ≤ (j : ℝ) * ((b - a) / ((N ^ 3 + 1 : ℕ) : ℝ)))])
    hYN hK hδ hB0 (fun u hu y hy ↦ (hZ'_bd u hu y hy).1) (fun u hu y hy ↦ (hZ'_bd u hu y hy).2)
  refine hbox.trans (box_rate_mul_pow12_inv_le hN hK hδ hC_osc_nn hB0 (by positivity) ?_)
  have hden : (N : ℝ) ^ 3 ≤ ((N ^ 3 + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact (by dsimp only [gapN]; gcongr :
    gapN ≤ (N : ℝ) ^ 2 * ((b - a) / (N : ℝ) ^ 3)).trans_eq (by field_simp [hN_pos.ne'])

private lemma probReal_piecewiseTimeInterpPos_box_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {α lam T : ℝ} (hT : 0 < T)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {N : ℕ} (hN : 1 ≤ N)
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N P ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {YPath : Ω → LinePosSkorokhodSpace T}
    (hYN : ∀ᵐ om ∂P, ∀ t : Ioc (0 : ℝ) T,
      YPath om t = spatialLinearInterp N (Z ((N : ℝ) ^ 2 * t.1) · om))
    {κ₁₆ C₁₆ : ℝ} (hκ₁₆ : 0 ≤ κ₁₆) (hC₁₆ : 0 ≤ C₁₆)
    (hM32 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z ((N : ℝ) ^ 2 * t) x om| ^ (2 * 16)) P ∧
      ∫ om, |Z ((N : ℝ) ^ 2 * t) x om| ^ (2 * 16) ∂P ≤
        C₁₆ * ((t + ((N : ℝ) ^ 2)⁻¹) ^ 16)⁻¹ *
          Real.exp (2 * (16 : ℕ) * κ₁₆ * |(x : ℝ)| / (N : ℝ)))
    {ε K δ : ℝ} (hε : 0 < ε) (hεT : ε < T) (hK : 0 < K) (hδ : 0 < δ)
    (hNN₀ : Nat.ceil T + Nat.ceil (T / ε) + Nat.ceil (2 * T / ε) + 2 ≤ N) :
    (P.real {om | ∃ (t : Icc ε T) (x : ℝ), |x| ≤ K ∧
      δ < |piecewiseTimeInterpPos (by positivity : 0 < T / ((N : ℝ) + 2))
          (div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) N])) (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N (Z ((N : ℝ) ^ 2 *
            timeGridPt (T / ((N : ℝ) + 2)) T (N ^ 3 + 1) k.1) · om))
          ⟨t.1, hε.trans_le t.2.1, t.2.2⟩ x -
        (YPath om).restrictIcc hε t x|}) ≤
      2 * (2 * K + 7) * (2 / δ) ^ 32 * boxOscConst α lam C_D C_xi C_E R * (T ^ 32 + 1) *
        (C₁₆ * ((ε / 2) ^ 16)⁻¹ * Real.exp (32 * κ₁₆ * (K + 4))) *
        ((N : ℝ) ^ 12)⁻¹ := by
  let C_osc : ℝ := boxOscConst α lam C_D C_xi C_E R
  have hC_osc_nn : 0 ≤ C_osc := boxOscConst_nonneg α lam hCD hCxi hCE R
  let B : ℝ := C₁₆ * ((ε / 2) ^ 16)⁻¹ * Real.exp (32 * κ₁₆ * (K + 4))
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let aN : ℝ := T / ((N : ℝ) + 2)
  have haN_pos : 0 < aN := div_pos hT (by positivity)
  have haN_lt : aN < T := div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have haN_le_ε : aN ≤ ε := by
    dsimp only [aN]; rw [div_le_iff₀ (by positivity)]
    have h1 : T / ε ≤ (N : ℝ) := (Nat.le_ceil (T / ε)).trans (by exact_mod_cast (by omega : _ ≤ N))
    have h2 : T ≤ ε * (N : ℝ) := (div_le_iff₀ hε).mp h1 |>.trans_eq (mul_comm _ _)
    nlinarith [hε.le]
  have hT_le_N : T ≤ (N : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast (by omega : _ ≤ N))
  have hb_len : (N : ℝ) ^ 2 * ((T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ)) ≤ 1 := by
    push_cast; rw [mul_div_assoc', div_le_one (by positivity)]
    nlinarith [haN_pos, sq_nonneg (N : ℝ)]
  have hs₀_cell : ∀ j < N ^ 3 + 1, ε ≤ timeGridPt aN T (N ^ 3 + 1) (j + 1) →
      ε / 2 ≤ timeGridPt aN T (N ^ 3 + 1) j := fun j _ hjε ↦ by
    have h1 : 2 * T / ε ≤ (N : ℝ) :=
      (Nat.le_ceil (2 * T / ε)).trans (by exact_mod_cast (by omega : _ ≤ N))
    have h2 : T ≤ (ε / 2) * (N : ℝ) := by have := (div_le_iff₀ hε).mp h1; linarith
    have hN_le_N3 : (N : ℝ) ≤ ((N ^ 3 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ N ^ 3 + 1 by nlinarith [Nat.le_self_pow (by omega : 3 ≠ 0) N])
    have hgap_half : (T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact (by linarith [haN_pos] : T - aN ≤ T).trans
        (h2.trans (mul_le_mul_of_nonneg_left hN_le_N3 (by positivity)))
    have hgap : timeGridPt aN T (N ^ 3 + 1) (j + 1) - timeGridPt aN T (N ^ 3 + 1) j =
        (T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ) := by rw [timeGridPt_sub_timeGridPt]; push_cast; ring
    linarith
  have hZZ' := upgraded_Z_ae_eq' hU
  have hZ'_bd : ∀ u ∈ Icc ((N : ℝ) ^ 2 * (ε / 2)) ((N : ℝ) ^ 2 * T),
      ∀ y : ℤ, |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 3 →
        Integrable (fun om ↦ |Z' u y om| ^ 32) P ∧ ∫ om, |Z' u y om| ^ 32 ∂P ≤ B :=
    fun u hu y hy ↦ by
      let s : ℝ := u / (N : ℝ) ^ 2
      have hs : s ∈ Icc (0 : ℝ) T :=
        ⟨le_trans (half_pos hε).le ((le_div_iff₀' (sq_pos_of_pos hN_pos)).mpr hu.1),
          (div_le_iff₀' (sq_pos_of_pos hN_pos)).mpr hu.2⟩
      have horig := hM32 s hs y
      rw [show (N : ℝ) ^ 2 * s = u by dsimp only [s]; field_simp [hN_pos.ne']] at horig
      have h216 : (2 * 16 : ℕ) = 32 := by norm_num
      have htr := ae_transfer_moment_le (hZZ'.mono fun om hom ↦ (hom u y).symm)
        (by simpa only [h216] using horig.1)
        (by simpa only [h216, show (2 : ℝ) * (16 : ℕ) = 32 by norm_num] using horig.2)
      refine ⟨htr.1, htr.2.trans ?_⟩
      have hinv_le : ((s + ((N : ℝ) ^ 2)⁻¹) ^ 16)⁻¹ ≤ ((ε / 2) ^ 16)⁻¹ := by
        have hs_pos : 0 < s + ((N : ℝ) ^ 2)⁻¹ := by
          linarith [half_pos hε, inv_pos.mpr (sq_pos_of_pos hN_pos), hs.1]
        have hs_lo : ε / 2 ≤ s := (le_div_iff₀' (sq_pos_of_pos hN_pos)).mpr hu.1
        rw [inv_le_inv₀ (pow_pos hs_pos 16) (pow_pos (half_pos hε) 16)]
        exact pow_le_pow_left₀ (half_pos hε).le
          (by linarith [inv_pos.mpr (sq_pos_of_pos hN_pos)]) 16
      have hexp_le : Real.exp (32 * κ₁₆ * |(y : ℝ)| / (N : ℝ)) ≤ Real.exp (32 * κ₁₆ * (K + 4)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [show 32 * κ₁₆ * |(y : ℝ)| / (N : ℝ) = 32 * κ₁₆ * (|(y : ℝ)| / (N : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left (lattice_abs_div_le_add_four hN hK hy) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hC₁₆) hexp_le (Real.exp_pos _).le
        (by positivity)
  have hY_sub : ∀ᵐ om ∂P, ∀ t : Icc ε T,
      (YPath om).restrictIcc hε t = spatialLinearInterp N (Z ((N : ℝ) ^ 2 * t.1) · om) :=
    hYN.mono fun om hom t ↦ hom ⟨t.1, hε.trans_le t.2.1, t.2.2⟩
  let gapN : ℝ := (N : ℝ) ^ 2 * ((T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ))
  have hbox := probReal_piecewiseTimeInterp_box_le hN hCD hCxi hCE hU (half_pos hε).le
    haN_le_ε hεT le_rfl le_rfl (N ^ 3 + 1) (by omega) hb_len hs₀_cell hY_sub hK hδ hB0
    (fun u hu y hy ↦ (hZ'_bd u hu y hy).1) (fun u hu y hy ↦ (hZ'_bd u hu y hy).2)
  refine (le_trans (le_of_eq ?_) hbox).trans
    (box_rate_mul_pow12_inv_le hN hK hδ hC_osc_nn hB0 (by positivity) ?_)
  · congr 2; ext om
    refine exists_congr fun t ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [piecewiseTimeInterpPos_apply_of_le haN_pos haN_lt (N ^ 3 + 1) _ (haN_le_ε.trans t.2.1)]
  · have hden : (N : ℝ) ^ 3 ≤ ((N ^ 3 + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (by dsimp only [gapN]; gcongr; linarith [haN_pos] :
      gapN ≤ (N : ℝ) ^ 2 * (T / (N : ℝ) ^ 3)).trans_eq (by field_simp [hN_pos.ne'])

/-- Positive-time compact-box proximity in probability on every `[ε, T]` (`0 < ε < T`) between
`piecewiseTimeInterpPos` (with grid floor `T / (N + 2)` and grid size `N ^ 3 + 1`) and
`YPath N`. -/
theorem tendsto_probReal_piecewiseTimeInterpPos_box
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    {YPath : ∀ N : ℕ, Ω N → LinePosSkorokhodSpace T}
    (hY_eq : ∀ᶠ N in atTop, ∀ᵐ om ∂P N, ∀ t : Ioc (0 : ℝ) T,
      YPath N om t = spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * t.1) · om))
    {ε K δ : ℝ} (hε : 0 < ε) (hεT : ε < T) (hK : 0 < K) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc ε T) (x : ℝ), |x| ≤ K ∧
      δ < |piecewiseTimeInterpPos (by positivity : 0 < T / ((N : ℝ) + 2))
          (div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) N])) (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N (Z N ((N : ℝ) ^ 2 *
            timeGridPt (T / ((N : ℝ) + 2)) T (N ^ 3 + 1) k.1) · om))
          ⟨t.1, hε.trans_le t.2.1, t.2.2⟩ x -
        (YPath N om).restrictIcc hε t x|}) atTop (𝓝 0) := by
  obtain ⟨C_D, C_xi, C_E, R, hCD, hCxi, hCE, hU_ev⟩ :=
    eventually_exists_upgraded_microscopicHeat hT hSemi
  obtain ⟨κ₁₆, hκ₁₆, C₁₆, hC₁₆, hMom32_ev⟩ := hMom 16 (by omega)
  let C_tot : ℝ := 2 * (2 * K + 7) * (2 / δ) ^ 32 * boxOscConst α lam C_D C_xi C_E R *
    (T ^ 32 + 1) * (C₁₆ * ((ε / 2) ^ 16)⁻¹ * Real.exp (32 * κ₁₆ * (K + 4)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_const_mul_pow12_inv C_tot)
  filter_upwards [hU_ev, hY_eq, hMom32_ev, eventually_ge_atTop
    (Nat.ceil T + Nat.ceil (T / ε) + Nat.ceil (2 * T / ε) + 2)] with
    N ⟨hN, Good, Z', D', E', hU⟩ hYN hM32 hNN₀
  exact probReal_piecewiseTimeInterpPos_box_le hT hN hCD hCxi hCE hU hYN hκ₁₆ hC₁₆ hM32
    hε hεT hK hδ hNN₀

end CompactBoxProximity

/-- `microscopicMacroEval` reverses sign under negation of the lattice field. -/
@[simp] lemma microscopicMacroEval_neg (N : ℕ) (Z : ℝ → ℤ → ℝ) (t x : ℝ) :
    microscopicMacroEval N (-Z) t x = -microscopicMacroEval N Z t x := by
  by_cases hN : N = 0
  · subst hN; simp [microscopicMacroEval_def]
  · simp [microscopicMacroEval_def, spatialLinearInterp_apply_of_ne_zero hN]; ring

end PaperLib.ProbabilityTheory.MicroscopicLimit
