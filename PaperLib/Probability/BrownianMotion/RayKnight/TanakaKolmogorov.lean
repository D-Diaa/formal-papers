module

public import PaperLib.Probability.BrownianMotion.RayKnight.TanakaFormula

import PaperLib.Probability.StochasticCalculus.ItoIntegral.BurkholderDavisGundy
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Euclidean

/-!
# Sixth-Moment BDG Bounds and Jointly Continuous Tanaka Modification

This module establishes sixth-moment Burkholder–Davis–Gundy spatial and temporal increment bounds
for `ProbabilityTheory.tanakaPreLocalTime` and applies two-parameter Kolmogorov–Chentsov continuity
(`p = 6`, `q = 3 > 2`) to construct an everywhere jointly continuous modification
`Y : ℝ → ℝ≥0 → Ω → ℝ` approximated in `L²(P)` along dyadic scales by `tanakaSmoothOcc`.

## Main declarations

* `ProbabilityTheory.exists_tanakaModification`: existence of a Borel-measurable, everywhere jointly
  continuous field `Y : ℝ → ℝ≥0 → Ω → ℝ` on `(Ω, P)` that is the `L²(P)` dyadic limit of
  `tanakaSmoothOcc W (2⁻¹ ^ n) x t`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma pow_six_nonneg (x : ℝ) : 0 ≤ x ^ 6 := by positivity

private lemma pow_six_add_le (a b : ℝ) : (a + b) ^ 6 ≤ 32 * a ^ 6 + 32 * b ^ 6 := by
  have h2_le : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h3 : ((a + b) ^ 2) ^ 3 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (sq_nonneg _) h2_le 3
  have hid : 4 * ((a ^ 2) ^ 3 + (b ^ 2) ^ 3) - (a ^ 2 + b ^ 2) ^ 3 =
      3 * (a ^ 2 + b ^ 2) * (a ^ 2 - b ^ 2) ^ 2 := by ring
  have hnn : 0 ≤ 3 * (a ^ 2 + b ^ 2) * (a ^ 2 - b ^ 2) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith [show (a + b) ^ 6 = ((a + b) ^ 2) ^ 3 by ring,
    show (2 * (a ^ 2 + b ^ 2)) ^ 3 = 8 * (a ^ 2 + b ^ 2) ^ 3 by ring,
    show 32 * a ^ 6 + 32 * b ^ 6 = 8 * (4 * ((a ^ 2) ^ 3 + (b ^ 2) ^ 3)) by ring]

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  constructor
  · by_cases hb : 0 ≤ b
    · rw [max_eq_left hb]; linarith [le_max_left a 0, neg_abs_le (a - b)]
    · rw [max_eq_right (le_of_not_ge hb)]; linarith [le_max_right a 0, abs_nonneg (a - b)]
  · by_cases ha : 0 ≤ a
    · rw [max_eq_left ha]; linarith [le_max_left b 0, le_abs_self (a - b)]
    · rw [max_eq_right (le_of_not_ge ha)]; linarith [le_max_right b 0, abs_nonneg (a - b)]

private lemma brownianIntegrable_of_measurable_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} [IsFiniteMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hWp : IsStronglyPredictable ℱ W) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ y, |φ y| ≤ C) :
    BrownianIntegrable ℱ P (fun s ω ↦ φ (W s ω)) := by
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ φ (W s ω)) :=
    (hφ.comp hWp.measurable).stronglyMeasurable
  refine ⟨hpred, fun T ↦ ?_⟩
  exact MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable C
    (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC (W p.1 p.2))

private lemma brownianIntegrable_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {H K : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    BrownianIntegrable ℱ P (H - K) := by
  have hadd := hH.add (hK.const_mul (-1))
  convert hadd using 1
  ext s ω; simp [sub_eq_add_neg]

private lemma aestronglyMeasurable_quadVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) P :=
  (hH.memLp T).integrable_sq.integral_prod_right.aestronglyMeasurable.congr
    (.of_forall fun _ ↦ by rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]; rfl)

private lemma nnvolume_Ioc_eq (a b : ℝ≥0) :
    nnvolume (Ioc a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
  rw [nnvolume_def,
    (NNReal.isEmbedding_coe.measurableEmbedding
      (NNReal.range_coe ▸ measurableSet_Ici)).comap_apply]
  have himg : ((↑) : ℝ≥0 → ℝ) '' Ioc a b = Ioc (a : ℝ) (b : ℝ) := by
    ext z; simp only [mem_image, mem_Ioc]; constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨hu1, hu2⟩
    · rintro ⟨hz1, hz2⟩; exact ⟨⟨z, (a.coe_nonneg).trans hz1.le⟩, ⟨hz1, hz2⟩, rfl⟩
  rw [himg, Real.volume_Ioc]

private lemma integral_pow_six_itoIntegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hWf : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (W · ω))
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0)
    (hQ_int : Integrable (fun ω ↦ (∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ 3) P) :
    Integrable (fun ω ↦ (hWf.itoIntegral H T ω) ^ 6) P ∧
    ∫ ω, (hWf.itoIntegral H T ω) ^ 6 ∂P ≤
      brownianBdgConst 6 * ∫ ω, (∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ 3 ∂P := by
  have := (hWf.hasLaw_eval 0).isProbabilityMeasure
  have hQ_eq : (fun ω ↦ (∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ ((6 : ℝ) / 2)) =
      fun ω ↦ (∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ 3 := funext fun ω ↦ by
    rw [show (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hQ_rpow : Integrable (fun ω ↦
      (∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ ((6 : ℝ) / 2)) P := hQ_eq.symm ▸ hQ_int
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |hWf.itoIntegral H t ω|) '' Icc 0 T)
  have hS_lp : MemLp S (ENNReal.ofReal 6) P :=
    hWf.memLp_sSup_abs_itoIntegral_ofReal (.of_forall hW_cont) hH T (by norm_num) hQ_rpow
  have hae_le : ∀ᵐ ω ∂P, |hWf.itoIntegral H T ω| ≤ S ω := by
    filter_upwards [hWf.ae_continuous_itoIntegral (.of_forall hW_cont) hH] with ω hc
    exact le_csSup (isCompact_Icc.image hc.abs).bddAbove ⟨T, ⟨zero_le, le_rfl⟩, rfl⟩
  have hS6_int : Integrable (fun ω ↦ (S ω) ^ (6 : ℝ)) P := by
    have hn := hS_lp.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    refine hn.congr ?_
    filter_upwards [hae_le] with ω hle
    have hnn : 0 ≤ S ω := (abs_nonneg _).trans hle
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6), Real.norm_of_nonneg hnn]
  have hM_aem : AEStronglyMeasurable (fun ω ↦ (hWf.itoIntegral H T ω) ^ 6) P :=
    (hWf.memLp_itoIntegral (.of_forall hW_cont) hH T).aestronglyMeasurable.pow 6
  have hae_pow : ∀ᵐ ω ∂P, (hWf.itoIntegral H T ω) ^ 6 ≤ (S ω) ^ (6 : ℝ) := by
    filter_upwards [hae_le] with ω hle
    have h6 : (hWf.itoIntegral H T ω) ^ 6 = |hWf.itoIntegral H T ω| ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]
    rw [h6, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 6
  have hM6_int : Integrable (fun ω ↦ (hWf.itoIntegral H T ω) ^ 6) P :=
    hS6_int.mono' hM_aem (hae_pow.mono fun ω h ↦ by
      rwa [Real.norm_of_nonneg (pow_six_nonneg _)])
  refine ⟨hM6_int, ?_⟩
  calc ∫ ω, (hWf.itoIntegral H T ω) ^ 6 ∂P
      ≤ ∫ ω, (S ω) ^ (6 : ℝ) ∂P := integral_mono_ae hM6_int hS6_int hae_pow
    _ ≤ brownianBdgConst 6 * ∫ ω,
          (∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ ((6 : ℝ) / 2) ∂P :=
        hWf.integral_rpow_sSup_abs_itoIntegral_le (.of_forall hW_cont) hH T (by norm_num) hQ_rpow
    _ = _ := by rw [hQ_eq]

private lemma integral_pow_six_tanakaPreLocalTime_space_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hWf : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (W · ω))
    (hW_meas : ∀ t, Measurable (W t)) (hWp : IsStronglyPredictable ℱ W)
    {R : ℝ} {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (-R) R) (hx₂ : x₂ ∈ Icc (-R) R)
    {t T : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω ↦
      (tanakaPreLocalTime hWf x₁ t ω - tanakaPreLocalTime hWf x₂ t ω) ^ 6) P ∧
    ∫ ω, (tanakaPreLocalTime hWf x₁ t ω - tanakaPreLocalTime hWf x₂ t ω) ^ 6 ∂P ≤
      (1048576 * R ^ 3 + 98304 * brownianBdgConst 6 * (Real.sqrt (T : ℝ)) ^ 3) *
        |x₁ - x₂| ^ 3 := by
  have := (hWf.hasLaw_eval 0).isProbabilityMeasure
  have hord : ∀ {a b : ℝ}, a ≤ b → a ∈ Icc (-R) R → b ∈ Icc (-R) R →
      Integrable (fun ω ↦
        (tanakaPreLocalTime hWf a t ω - tanakaPreLocalTime hWf b t ω) ^ 6) P ∧
      ∫ ω, (tanakaPreLocalTime hWf a t ω - tanakaPreLocalTime hWf b t ω) ^ 6 ∂P ≤
        (1048576 * R ^ 3 + 98304 * brownianBdgConst 6 * (Real.sqrt (T : ℝ)) ^ 3) *
          (b - a) ^ 3 := by
    intro a b hab ha hb
    have hbi_a : BrownianIntegrable ℱ P (fun s ω' ↦ (Ioi a).indicator (1 : ℝ → ℝ) (W s ω')) :=
      brownianIntegrable_of_measurable_bdd hWp (measurable_const.indicator measurableSet_Ioi)
        (C := 1) fun y ↦ by by_cases hy : y ∈ Ioi a <;> simp [hy]
    have hbi_b : BrownianIntegrable ℱ P (fun s ω' ↦ (Ioi b).indicator (1 : ℝ → ℝ) (W s ω')) :=
      brownianIntegrable_of_measurable_bdd hWp (measurable_const.indicator measurableSet_Ioi)
        (C := 1) fun y ↦ by by_cases hy : y ∈ Ioi b <;> simp [hy]
    let H : ℝ≥0 → Ω → ℝ := fun s ω' ↦ (Ioc a b).indicator 1 (W s ω')
    have hsub_eq : ((fun s ω' ↦ (Ioi a).indicator (1 : ℝ → ℝ) (W s ω')) -
        fun s ω' ↦ (Ioi b).indicator (1 : ℝ → ℝ) (W s ω')) = H := by
      ext s ω'; simp only [Pi.sub_apply, H]
      by_cases h1 : a < W s ω'
      · by_cases h2 : W s ω' ≤ b
        · simp [mem_Ioi.mpr h1, mem_Ioc.mpr ⟨h1, h2⟩, not_lt.mpr h2]
        · have hb' : b < W s ω' := not_le.mp h2
          simp [mem_Ioi.mpr h1, mem_Ioi.mpr hb', h2]
      · have hnot_b : ¬ b < W s ω' := fun h ↦ h1 (hab.trans_lt h)
        simp [h1, hnot_b]
    have hbi_H : BrownianIntegrable ℱ P H := by
      rw [← hsub_eq]; exact brownianIntegrable_sub hbi_a hbi_b
    obtain ⟨hQ_int, hQ_le⟩ := integral_cube_indicator_Ioc_le hWf hW_cont hW_meas hWp hab t
    obtain ⟨hM_int, hM_le⟩ := integral_pow_six_itoIntegral_le hWf hW_cont hbi_H t hQ_int
    let D : Ω → ℝ := fun ω ↦ (2 * max (W t ω - a) 0 - 2 * max (-a) 0) -
      (2 * max (W t ω - b) 0 - 2 * max (-b) 0)
    have hD_bdd : ∀ ω, |D ω| ≤ 4 * (b - a) := fun ω ↦ by
      dsimp [D]
      have h1 : |max (W t ω - a) 0 - max (W t ω - b) 0| ≤ b - a := by
        refine (abs_max_zero_sub_le _ _).trans_eq ?_
        rw [show (W t ω - a) - (W t ω - b) = b - a by ring, abs_of_nonneg (sub_nonneg.mpr hab)]
      have h2 : |max (-a) 0 - max (-b) 0| ≤ b - a := by
        refine (abs_max_zero_sub_le _ _).trans_eq ?_
        rw [show (-a) - (-b) = b - a by ring, abs_of_nonneg (sub_nonneg.mpr hab)]
      calc |(2 * max (W t ω - a) 0 - 2 * max (-a) 0) -
              (2 * max (W t ω - b) 0 - 2 * max (-b) 0)|
          = |2 * (max (W t ω - a) 0 - max (W t ω - b) 0) - 2 * (max (-a) 0 - max (-b) 0)| := by
            ring_nf
        _ ≤ |2 * (max (W t ω - a) 0 - max (W t ω - b) 0)| +
              |2 * (max (-a) 0 - max (-b) 0)| := abs_sub _ _
        _ = 2 * |max (W t ω - a) 0 - max (W t ω - b) 0| +
              2 * |max (-a) 0 - max (-b) 0| := by simp [abs_mul]
        _ ≤ 4 * (b - a) := by linarith
    have hba_2R : b - a ≤ 2 * R := by linarith [ha.1, hb.2]
    have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
    have hD6_bdd : ∀ ω, (D ω) ^ 6 ≤ 32768 * R ^ 3 * (b - a) ^ 3 := fun ω ↦ by
      have h1 : (D ω) ^ 6 ≤ (4 * (b - a)) ^ 6 := by
        have habs : (D ω) ^ 6 = |D ω| ^ 6 := by
          rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]
        rw [habs]; exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd ω) 6
      have h2 : (b - a) ^ 3 ≤ (2 * R) ^ 3 := pow_le_pow_left₀ hba_nn hba_2R 3
      calc (D ω) ^ 6 ≤ 4096 * (b - a) ^ 3 * (b - a) ^ 3 := by linarith
        _ ≤ 4096 * (2 * R) ^ 3 * (b - a) ^ 3 := by gcongr
        _ = 32768 * R ^ 3 * (b - a) ^ 3 := by ring
    have hD_meas : Measurable D := by
      dsimp [D]
      have hc : Continuous (fun y : ℝ ↦ (2 * max (y - a) 0 - 2 * max (-a) 0) -
          (2 * max (y - b) 0 - 2 * max (-b) 0)) := by continuity
      exact hc.measurable.comp (hW_meas t)
    have hD6_int : Integrable (fun ω ↦ (D ω) ^ 6) P :=
      Integrable.of_bound (hD_meas.pow_const 6).aestronglyMeasurable
        (32768 * R ^ 3 * (b - a) ^ 3) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_six_nonneg _)]; exact hD6_bdd ω)
    have hae : (fun ω ↦ (tanakaPreLocalTime hWf a t ω - tanakaPreLocalTime hWf b t ω) ^ 6) =ᵐ[P]
        fun ω ↦ (D ω + (-2 * hWf.itoIntegral H t ω)) ^ 6 := by
      have hsub := (hWf.itoIntegral_sub_indist (.of_forall hW_cont) hbi_a hbi_b).ae_eq_eval t
      filter_upwards [hsub] with ω hω
      have hω' : hWf.itoIntegral H t ω =
          hWf.itoIntegral (fun s ω' ↦ (Ioi a).indicator 1 (W s ω')) t ω -
          hWf.itoIntegral (fun s ω' ↦ (Ioi b).indicator 1 (W s ω')) t ω := by
        simpa [hsub_eq] using hω
      simp only [tanakaPreLocalTime_def]; dsimp [D]; rw [hω']; ring
    have hpt : ∀ ω, (D ω + (-2 * hWf.itoIntegral H t ω)) ^ 6 ≤
        32 * (D ω) ^ 6 + 2048 * (hWf.itoIntegral H t ω) ^ 6 := fun ω ↦
      (pow_six_add_le _ _).trans_eq (by ring)
    have hdom : Integrable (fun ω ↦ 32 * (D ω) ^ 6 + 2048 * (hWf.itoIntegral H t ω) ^ 6) P :=
      (hD6_int.const_mul 32).add (hM_int.const_mul 2048)
    have hsum_int : Integrable (fun ω ↦ (D ω + (-2 * hWf.itoIntegral H t ω)) ^ 6) P :=
      hdom.mono' ((hD_meas.aestronglyMeasurable.add
        ((hWf.memLp_itoIntegral (.of_forall hW_cont) hbi_H t).aestronglyMeasurable.const_mul
          (-2))).pow 6)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_six_nonneg _)]; exact hpt ω)
    refine ⟨hsum_int.congr hae.symm, ?_⟩
    have hsqrt_le : (Real.sqrt (t : ℝ)) ^ 3 ≤ (Real.sqrt (T : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr ht)) 3
    have hbdg_nn : 0 ≤ brownianBdgConst 6 :=
      (brownianBdgConst_pos (p := 6) (by norm_num)).le
    calc ∫ ω, (tanakaPreLocalTime hWf a t ω - tanakaPreLocalTime hWf b t ω) ^ 6 ∂P
        = ∫ ω, (D ω + (-2 * hWf.itoIntegral H t ω)) ^ 6 ∂P := integral_congr_ae hae
      _ ≤ ∫ ω, (32 * (D ω) ^ 6 + 2048 * (hWf.itoIntegral H t ω) ^ 6) ∂P :=
          integral_mono hsum_int hdom hpt
      _ = 32 * (∫ ω, (D ω) ^ 6 ∂P) + 2048 * (∫ ω, (hWf.itoIntegral H t ω) ^ 6 ∂P) := by
          rw [integral_add (hD6_int.const_mul 32) (hM_int.const_mul 2048),
            integral_const_mul, integral_const_mul]
      _ ≤ 32 * (32768 * R ^ 3 * (b - a) ^ 3) +
            2048 * (brownianBdgConst 6 * (48 * (Real.sqrt (T : ℝ)) ^ 3 * (b - a) ^ 3)) := by
          have hD_int_le : ∫ ω, (D ω) ^ 6 ∂P ≤ 32768 * R ^ 3 * (b - a) ^ 3 := by
            calc ∫ ω, (D ω) ^ 6 ∂P
                ≤ ∫ _ : Ω, 32768 * R ^ 3 * (b - a) ^ 3 ∂P :=
                  integral_mono hD6_int (integrable_const _) hD6_bdd
              _ = 32768 * R ^ 3 * (b - a) ^ 3 := by simp
          have hM_le' : ∫ ω, (hWf.itoIntegral H t ω) ^ 6 ∂P ≤
              brownianBdgConst 6 * (48 * (Real.sqrt (T : ℝ)) ^ 3 * (b - a) ^ 3) :=
            hM_le.trans (mul_le_mul_of_nonneg_left (hQ_le.trans (by gcongr)) hbdg_nn)
          linarith
      _ = _ := by ring
  rcases le_total x₁ x₂ with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hord hle hx₁ hx₂
  · obtain ⟨hint, hle'⟩ := hord hle hx₂ hx₁
    have hsym : (fun ω ↦ (tanakaPreLocalTime hWf x₁ t ω - tanakaPreLocalTime hWf x₂ t ω) ^ 6) =
        fun ω ↦ (tanakaPreLocalTime hWf x₂ t ω - tanakaPreLocalTime hWf x₁ t ω) ^ 6 :=
      funext fun _ ↦ by ring
    rw [hsym, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ⟨hint, hle'⟩

private lemma integral_pow_six_tanakaPreLocalTime_time_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hWf : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (W · ω))
    (hW_meas : ∀ t, Measurable (W t)) (hWp : IsStronglyPredictable ℱ W)
    (x : ℝ) (t₁ t₂ : ℝ≥0) :
    Integrable (fun ω ↦
      (tanakaPreLocalTime hWf x t₁ ω - tanakaPreLocalTime hWf x t₂ ω) ^ 6) P ∧
    ∫ ω, (tanakaPreLocalTime hWf x t₁ ω - tanakaPreLocalTime hWf x t₂ ω) ^ 6 ∂P ≤
      (2048 * stdGaussianAbsMoment 6 + 2048 * brownianBdgConst 6) *
        |(t₁ : ℝ) - (t₂ : ℝ)| ^ 3 := by
  have := (hWf.hasLaw_eval 0).isProbabilityMeasure
  have hord : ∀ {s₁ s₂ : ℝ≥0}, s₁ ≤ s₂ →
      Integrable (fun ω ↦
        (tanakaPreLocalTime hWf x s₂ ω - tanakaPreLocalTime hWf x s₁ ω) ^ 6) P ∧
      ∫ ω, (tanakaPreLocalTime hWf x s₂ ω - tanakaPreLocalTime hWf x s₁ ω) ^ 6 ∂P ≤
        (2048 * stdGaussianAbsMoment 6 + 2048 * brownianBdgConst 6) *
          ((s₂ : ℝ) - (s₁ : ℝ)) ^ 3 := by
    intro s₁ s₂ hs
    let H₀ : ℝ≥0 → Ω → ℝ := fun s ω' ↦ (Ioi x).indicator (1 : ℝ → ℝ) (W s ω')
    let H₁ : ℝ≥0 → Ω → ℝ := fun s ω' ↦ if s ≤ s₁ then H₀ s ω' else 0
    let K : ℝ≥0 → Ω → ℝ := H₀ - H₁
    have hbi₀ : BrownianIntegrable ℱ P H₀ :=
      brownianIntegrable_of_measurable_bdd hWp (measurable_const.indicator measurableSet_Ioi)
        (C := 1) fun y ↦ by by_cases hy : y ∈ Ioi x <;> simp [hy]
    have hbi₁ : BrownianIntegrable ℱ P H₁ := hbi₀.ite_le_const s₁
    have hbi_K : BrownianIntegrable ℱ P K := brownianIntegrable_sub hbi₀ hbi₁
    have hQ_bdd : ∀ ω, 0 ≤ ∫ s in Ioc 0 s₂, (K s ω) ^ 2 ∂nnvolume ∧
        ∫ s in Ioc 0 s₂, (K s ω) ^ 2 ∂nnvolume ≤ (s₂ : ℝ) - (s₁ : ℝ) := fun ω ↦ by
      refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
      have hK_le : ∀ s ∈ Ioc 0 s₂, (K s ω) ^ 2 ≤ (Ioc s₁ s₂).indicator (1 : ℝ≥0 → ℝ) s := by
        intro s hs_mem
        dsimp [K, H₁, H₀]
        by_cases hs1 : s ≤ s₁
        · have hnot : s ∉ Ioc s₁ s₂ := fun h ↦ not_lt_of_ge hs1 h.1
          simp [hs1, hnot]
        · have hmem : s ∈ Ioc s₁ s₂ := ⟨not_le.mp hs1, hs_mem.2⟩
          rw [ite_eq_right hs1, sub_zero, indicator_of_mem hmem, Pi.one_apply]
          by_cases hx : W s ω ∈ Ioi x <;> simp [hx]
      have hmK : Measurable (fun s ↦ (K s ω) ^ 2) := by
        have hm0 : Measurable (fun s ↦ H₀ s ω) :=
          (measurable_const.indicator measurableSet_Ioi).comp (hW_cont ω).measurable
        exact (hm0.sub (Measurable.ite measurableSet_Iic hm0 measurable_const)).pow_const 2
      have hfin0 : nnvolume (Ioc 0 s₂) ≠ ⊤ := by
        rw [nnvolume_Ioc_eq]; exact ENNReal.ofReal_ne_top
      have hint_K : IntegrableOn (fun s ↦ (K s ω) ^ 2) (Ioc 0 s₂) nnvolume :=
        Integrable.mono' (integrableOn_const (hs := hfin0) (C := 1)) hmK.aestronglyMeasurable
          (.of_forall fun s ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            dsimp [K, H₁, H₀]
            by_cases hs1 : s ≤ s₁ <;> by_cases hx : W s ω ∈ Ioi x <;> simp [hs1, hx])
      have hint_ind : IntegrableOn ((Ioc s₁ s₂).indicator (1 : ℝ≥0 → ℝ)) (Ioc 0 s₂) nnvolume :=
        Integrable.mono' (integrableOn_const (hs := hfin0) (C := 1))
          (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
          (.of_forall fun s ↦ by by_cases h : s ∈ Ioc s₁ s₂ <;> simp [h])
      calc ∫ s in Ioc 0 s₂, (K s ω) ^ 2 ∂nnvolume
          ≤ ∫ s in Ioc 0 s₂, (Ioc s₁ s₂).indicator (1 : ℝ≥0 → ℝ) s ∂nnvolume :=
            setIntegral_mono_on hint_K hint_ind measurableSet_Ioc hK_le
        _ = (s₂ : ℝ) - (s₁ : ℝ) := by
            rw [setIntegral_indicator measurableSet_Ioc,
              inter_eq_right.mpr (Ioc_subset_Ioc_left zero_le)]
            simp only [Pi.one_apply]
            rw [setIntegral_const, Measure.real, nnvolume_Ioc_eq s₁ s₂,
              ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)),
              smul_eq_mul, mul_one]
    have hQ3_int : Integrable (fun ω ↦ (∫ s in Ioc 0 s₂, (K s ω) ^ 2 ∂nnvolume) ^ 3) P :=
      Integrable.of_bound ((aestronglyMeasurable_quadVar hbi_K s₂).pow 3)
        (((s₂ : ℝ) - (s₁ : ℝ)) ^ 3) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (hQ_bdd ω).1 3)]
          exact pow_le_pow_left₀ (hQ_bdd ω).1 (hQ_bdd ω).2 3)
    obtain ⟨hM_int, hM_le⟩ := integral_pow_six_itoIntegral_le hWf hW_cont hbi_K s₂ hQ3_int
    let D : Ω → ℝ := fun ω ↦ 2 * (max (W s₂ ω - x) 0 - max (W s₁ ω - x) 0)
    have hD_bdd : ∀ ω, (D ω) ^ 6 ≤ 64 * |W s₂ ω - W s₁ ω| ^ (6 : ℝ) := fun ω ↦ by
      have h1 : |D ω| ≤ 2 * |W s₂ ω - W s₁ ω| := by
        dsimp [D]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left
          ((abs_max_zero_sub_le _ _).trans_eq (by ring_nf)) zero_le_two
      have habs : (D ω) ^ 6 = |D ω| ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]
      rw [habs, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 6).trans_eq (by ring)
    have hW6_int : Integrable (fun ω ↦ |W s₂ ω - W s₁ ω| ^ (6 : ℝ)) P := by
      have hlaw := hWf.hasLaw_sub s₂ s₁
      have hg := hlaw.map_eq ▸
        integrable_abs_rpow_gaussianReal (nndist s₂.1 s₁.1) (p := 6) (by norm_num)
      exact (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg
    have hD_meas : Measurable D := by
      dsimp [D]
      exact (continuous_const.mul
        (((continuous_fst.sub continuous_const).max continuous_const).sub
          ((continuous_snd.sub continuous_const).max continuous_const))).measurable.comp
        ((hW_meas s₂).prodMk (hW_meas s₁))
    have hD6_int : Integrable (fun ω ↦ (D ω) ^ 6) P :=
      (hW6_int.const_mul 64).mono' (hD_meas.pow_const 6).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_six_nonneg _)]; exact hD_bdd ω)
    have hae : (fun ω ↦ (tanakaPreLocalTime hWf x s₂ ω - tanakaPreLocalTime hWf x s₁ ω) ^ 6) =ᵐ[P]
        fun ω ↦ (D ω + (-2 * hWf.itoIntegral K s₂ ω)) ^ 6 := by
      filter_upwards [(hWf.itoIntegral_sub_indist (.of_forall hW_cont) hbi₀ hbi₁).ae_eq_eval s₂,
        (hWf.itoIntegral_indicator_Iic_indist (.of_forall hW_cont) hbi₀ s₁).ae_eq_eval s₂]
        with ω hsub hind
      have hind' : hWf.itoIntegral H₁ s₂ ω = hWf.itoIntegral H₀ s₁ ω := by
        simpa [H₁, min_eq_right hs] using hind
      have hsub' : hWf.itoIntegral K s₂ ω =
          hWf.itoIntegral H₀ s₂ ω - hWf.itoIntegral H₀ s₁ ω := by
        rw [← hind']; exact hsub
      simp only [tanakaPreLocalTime_def]; dsimp [D, H₀] at hsub' ⊢; rw [hsub']; ring
    have hpt : ∀ ω, (D ω + (-2 * hWf.itoIntegral K s₂ ω)) ^ 6 ≤
        32 * (D ω) ^ 6 + 2048 * (hWf.itoIntegral K s₂ ω) ^ 6 := fun ω ↦
      (pow_six_add_le _ _).trans_eq (by ring)
    have hdom : Integrable (fun ω ↦ 32 * (D ω) ^ 6 + 2048 * (hWf.itoIntegral K s₂ ω) ^ 6) P :=
      (hD6_int.const_mul 32).add (hM_int.const_mul 2048)
    have hsum_int : Integrable (fun ω ↦ (D ω + (-2 * hWf.itoIntegral K s₂ ω)) ^ 6) P :=
      hdom.mono' ((hD_meas.aestronglyMeasurable.add
        ((hWf.memLp_itoIntegral (.of_forall hW_cont) hbi_K s₂).aestronglyMeasurable.const_mul
          (-2))).pow 6)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_six_nonneg _)]; exact hpt ω)
    refine ⟨hsum_int.congr hae.symm, ?_⟩
    have hdist : dist s₁ s₂ = (s₂ : ℝ) - (s₁ : ℝ) := by
      change |(s₁ : ℝ) - (s₂ : ℝ)| = _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs))]
    have hD_int_le : ∫ ω, (D ω) ^ 6 ∂P ≤ 64 * stdGaussianAbsMoment 6 * ((s₂ : ℝ) - s₁) ^ 3 := by
      calc ∫ ω, (D ω) ^ 6 ∂P
          ≤ ∫ ω, 64 * |W s₂ ω - W s₁ ω| ^ (6 : ℝ) ∂P :=
            integral_mono hD6_int (hW6_int.const_mul 64) hD_bdd
        _ = 64 * stdGaussianAbsMoment 6 * ((s₂ : ℝ) - s₁) ^ 3 := by
            rw [integral_const_mul,
              hWf.toIsPreBrownianReal.integral_abs_sub_rpow (by norm_num) s₁ s₂,
              hdist, show (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
    have hM_int_le : ∫ ω, (hWf.itoIntegral K s₂ ω) ^ 6 ∂P ≤
        brownianBdgConst 6 * ((s₂ : ℝ) - s₁) ^ 3 := by
      have hQ_int_le : ∫ ω, (∫ s in Ioc 0 s₂, (K s ω) ^ 2 ∂nnvolume) ^ 3 ∂P ≤
          ((s₂ : ℝ) - s₁) ^ 3 := by
        calc ∫ ω, (∫ s in Ioc 0 s₂, (K s ω) ^ 2 ∂nnvolume) ^ 3 ∂P
            ≤ ∫ _ : Ω, ((s₂ : ℝ) - s₁) ^ 3 ∂P :=
              integral_mono hQ3_int (integrable_const _) fun ω ↦
                pow_le_pow_left₀ (hQ_bdd ω).1 (hQ_bdd ω).2 3
          _ = ((s₂ : ℝ) - s₁) ^ 3 := by simp
      exact hM_le.trans (mul_le_mul_of_nonneg_left hQ_int_le
        (brownianBdgConst_pos (p := 6) (by norm_num)).le)
    calc ∫ ω, (tanakaPreLocalTime hWf x s₂ ω - tanakaPreLocalTime hWf x s₁ ω) ^ 6 ∂P
        = ∫ ω, (D ω + (-2 * hWf.itoIntegral K s₂ ω)) ^ 6 ∂P := integral_congr_ae hae
      _ ≤ ∫ ω, (32 * (D ω) ^ 6 + 2048 * (hWf.itoIntegral K s₂ ω) ^ 6) ∂P :=
          integral_mono hsum_int hdom hpt
      _ = 32 * (∫ ω, (D ω) ^ 6 ∂P) + 2048 * (∫ ω, (hWf.itoIntegral K s₂ ω) ^ 6 ∂P) := by
          rw [integral_add (hD6_int.const_mul 32) (hM_int.const_mul 2048),
            integral_const_mul, integral_const_mul]
      _ ≤ _ := by linarith
  rcases le_total t₁ t₂ with hle | hle
  · obtain ⟨hint, hle'⟩ := hord hle
    have hsym : (fun ω ↦ (tanakaPreLocalTime hWf x t₁ ω - tanakaPreLocalTime hWf x t₂ ω) ^ 6) =
        fun ω ↦ (tanakaPreLocalTime hWf x t₂ ω - tanakaPreLocalTime hWf x t₁ ω) ^ 6 :=
      funext fun _ ↦ by ring
    rw [hsym, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
    exact ⟨hint, hle'⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
    exact hord hle

/-- **Two-parameter Kolmogorov–Chentsov Tanaka modification**: for any standard pre-Brownian motion
`W` with everywhere continuous paths starting at `0` and measurable evaluations, there exists a
field `Y : ℝ → ℝ≥0 → Ω → ℝ` with Borel-measurable space-time evaluations and everywhere jointly
continuous trajectories `(x, t) ↦ Y x t ω` such that `tanakaSmoothOcc W (2⁻¹ ^ n) x t` converges to
`Y x t` in `L²(P)` (with uniform bound `32 + 8 * t`) for every `(x, t) ∈ ℝ × ℝ≥0`. -/
theorem exists_tanakaModification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hW_cont : ∀ ω, Continuous (W · ω))
    (hW_zero : ∀ ω, W 0 ω = 0) (hW_meas : ∀ t, Measurable (W t)) :
    ∃ Y : ℝ → ℝ≥0 → Ω → ℝ,
      (∀ x t, Measurable (Y x t)) ∧
      (∀ ω, Continuous (fun p : ℝ × ℝ≥0 ↦ Y p.1 p.2 ω)) ∧
      (∀ n x t, Integrable (fun ω ↦ (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω) ^ 2) P) ∧
      (∀ n x t, ∫ ω, (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω) ^ 2 ∂P ≤
        32 + 8 * (t : ℝ)) ∧
      (∀ x t, Tendsto (fun n : ℕ ↦
        ∫ ω, (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω) ^ 2 ∂P) atTop (𝓝 0)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hsmW : ∀ t, StronglyMeasurable (W t) := fun t ↦ (hW_meas t).stronglyMeasurable
  let ℱ := Filtration.natural W hsmW
  have hWf : IsFilteredPreBrownianReal ℱ W P := hW.isFilteredPreBrownianReal_natural hsmW
  have hWp : IsStronglyPredictable ℱ W :=
    (Filtration.stronglyAdapted_natural hsmW).isStronglyPredictable_of_continuous hW_cont
  let X : (Fin 2 → ℝ) → Ω → ℝ := fun u ω ↦ tanakaPreLocalTime hWf (u 0) (u 1).toNNReal ω
  have hX_aem (u : Fin 2 → ℝ) : AEMeasurable (X u) P := by
    simp only [X, tanakaPreLocalTime_def]
    have hbi : BrownianIntegrable ℱ P (fun s ω' ↦ (Ioi (u 0)).indicator (1 : ℝ → ℝ) (W s ω')) :=
      brownianIntegrable_of_measurable_bdd hWp (measurable_const.indicator measurableSet_Ioi)
        (C := 1) fun y ↦ by by_cases hy : y ∈ Ioi (u 0) <;> simp [hy]
    have hm1 : Measurable (fun ω ↦ 2 * max (W (u 1).toNNReal ω - u 0) 0 - 2 * max (-u 0) 0) :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).sub
        continuous_const).measurable.comp (hW_meas (u 1).toNNReal)
    exact hm1.aemeasurable.sub
      ((hWf.memLp_itoIntegral (.of_forall hW_cont) hbi
        (u 1).toNNReal).aestronglyMeasurable.aemeasurable.const_mul 2)
  have hcube : ∀ R : ℕ, 1 ≤ R → ∃ M_R : ℝ≥0, IsAEKolmogorovProcess
      (fun u : Fin 2 → Icc (-(R : ℝ)) (R : ℝ) ↦ X (fun i ↦ (u i).1)) P 6 3 M_R := by
    intro R _
    let C₁ : ℝ := 1048576 * (R : ℝ) ^ 3 +
      98304 * brownianBdgConst 6 * (Real.sqrt ((R : ℝ≥0) : ℝ)) ^ 3
    let C₂ : ℝ := 2048 * stdGaussianAbsMoment 6 + 2048 * brownianBdgConst 6
    let M : ℝ := 32 * C₁ + 32 * C₂
    have hbdg6 : 0 < brownianBdgConst 6 := brownianBdgConst_pos (p := 6) (by norm_num)
    have hstd6 : 0 ≤ stdGaussianAbsMoment 6 := stdGaussianAbsMoment_nonneg 6
    have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    refine ⟨M.toNNReal, ?_⟩
    let Xc : (Fin 2 → Icc (-(R : ℝ)) (R : ℝ)) → Ω → ℝ := fun u ↦ X (fun i ↦ (u i).1)
    let Xm : (Fin 2 → Icc (-(R : ℝ)) (R : ℝ)) → Ω → ℝ :=
      fun u ↦ (hX_aem (fun i ↦ (u i).1)).mk (Xc u)
    have hmod : ∀ u, Xc u =ᵐ[P] Xm u := fun u ↦ (hX_aem (fun i ↦ (u i).1)).ae_eq_mk
    refine ⟨Xm, IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun u ↦ (hX_aem (fun i ↦ (u i).1)).measurable_mk) (fun u v ↦ ?_)
      (by norm_num) (by norm_num), hmod⟩
    have ht_le : ((u 1).1).toNNReal ≤ (R : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast, Real.coe_toNNReal']
      exact max_le (u 1).2.2 (Nat.cast_nonneg R)
    obtain ⟨hi1, hle1⟩ := integral_pow_six_tanakaPreLocalTime_space_le hWf hW_cont hW_meas hWp
      (u 0).2 (v 0).2 ht_le
    obtain ⟨hi2, hle2⟩ := integral_pow_six_tanakaPreLocalTime_time_le hWf hW_cont hW_meas hWp
      (v 0).1 ((u 1).1).toNNReal ((v 1).1).toNNReal
    have hd0 : |(u 0).1 - (v 0).1| ≤ dist u v := dist_le_pi_dist u v 0
    have hd1 : |(((u 1).1).toNNReal : ℝ) - (((v 1).1).toNNReal : ℝ)| ≤ dist u v := by
      simp only [Real.coe_toNNReal']
      exact (abs_max_zero_sub_le _ _).trans (dist_le_pi_dist u v 1)
    have hpt : ∀ ω, (Xc u ω - Xc v ω) ^ 6 ≤
        32 * (tanakaPreLocalTime hWf (u 0).1 ((u 1).1).toNNReal ω -
          tanakaPreLocalTime hWf (v 0).1 ((u 1).1).toNNReal ω) ^ 6 +
        32 * (tanakaPreLocalTime hWf (v 0).1 ((u 1).1).toNNReal ω -
          tanakaPreLocalTime hWf (v 0).1 ((v 1).1).toNNReal ω) ^ 6 := fun ω ↦ by
      dsimp [Xc, X]
      rw [show tanakaPreLocalTime hWf (u 0).1 ((u 1).1).toNNReal ω -
          tanakaPreLocalTime hWf (v 0).1 ((v 1).1).toNNReal ω =
        (tanakaPreLocalTime hWf (u 0).1 ((u 1).1).toNNReal ω -
          tanakaPreLocalTime hWf (v 0).1 ((u 1).1).toNNReal ω) +
        (tanakaPreLocalTime hWf (v 0).1 ((u 1).1).toNNReal ω -
          tanakaPreLocalTime hWf (v 0).1 ((v 1).1).toNNReal ω) by ring]
      exact pow_six_add_le _ _
    have hdom := (hi1.const_mul 32).add (hi2.const_mul 32)
    have hXc_aem : AEStronglyMeasurable (fun ω ↦ (Xc u ω - Xc v ω) ^ 6) P :=
      (((hX_aem (fun i ↦ (u i).1)).aestronglyMeasurable.sub
        (hX_aem (fun i ↦ (v i).1)).aestronglyMeasurable).pow 6)
    have hXc_int : Integrable (fun ω ↦ (Xc u ω - Xc v ω) ^ 6) P :=
      hdom.mono' hXc_aem
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_six_nonneg _)]; exact hpt ω)
    have hXc_le : ∫ ω, (Xc u ω - Xc v ω) ^ 6 ∂P ≤ M * dist u v ^ 3 := by
      calc ∫ ω, (Xc u ω - Xc v ω) ^ 6 ∂P
          ≤ 32 * (C₁ * |(u 0).1 - (v 0).1| ^ 3) +
              32 * (C₂ * |(((u 1).1).toNNReal : ℝ) - (((v 1).1).toNNReal : ℝ)| ^ 3) := by
            have := integral_mono hXc_int hdom hpt
            dsimp only [Pi.add_apply] at this
            rw [integral_add (hi1.const_mul 32) (hi2.const_mul 32),
              integral_const_mul, integral_const_mul] at this
            linarith
        _ ≤ 32 * (C₁ * dist u v ^ 3) + 32 * (C₂ * dist u v ^ 3) := by gcongr
        _ = M * dist u v ^ 3 := by dsimp [M]; ring
    have hae_edist : (fun ω ↦ edist (Xm u ω) (Xm v ω) ^ (6 : ℝ)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal ((Xc u ω - Xc v ω) ^ 6) := by
      filter_upwards [hmod u, hmod v] with ω hu hv
      rw [← hu, ← hv, edist_dist, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (6 : ℕ) = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]
    calc ∫⁻ ω, edist (Xm u ω) (Xm v ω) ^ (6 : ℝ) ∂P
        = ENNReal.ofReal (∫ ω, (Xc u ω - Xc v ω) ^ 6 ∂P) := by
          rw [lintegral_congr_ae hae_edist,
            ← ofReal_integral_eq_lintegral_ofReal hXc_int
              (.of_forall fun _ ↦ pow_six_nonneg _)]
      _ ≤ ENNReal.ofReal (M * dist u v ^ 3) := ENNReal.ofReal_le_ofReal hXc_le
      _ = (M.toNNReal : ℝ≥0∞) * edist u v ^ (3 : ℝ) := by
          rw [ENNReal.ofReal_mul hM_nn, ENNReal.ofReal_pow dist_nonneg 3, ← edist_dist,
            ← ENNReal.rpow_natCast]
          rfl
  obtain ⟨Y_pi, hY_mod, hY_meas, hY_cont, _, _, _⟩ :=
    exists_measurable_locallyHolder_modification_pi_real (d := 2) (p := 6) (q := 3)
      (by norm_num) hcube
  refine ⟨fun x t ω ↦ Y_pi ![x, (t : ℝ)] ω, fun x t ↦ hY_meas ![x, (t : ℝ)], ?_, ?_, ?_, ?_⟩
  · intro ω
    have hemb : Continuous (fun p : ℝ × ℝ≥0 ↦ (![p.1, (p.2 : ℝ)] : Fin 2 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i <;> fun_prop
    exact (hY_cont ω).comp hemb
  · intro n x t
    have hε_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hmod_xt : (fun ω ↦ Y_pi ![x, (t : ℝ)] ω) =ᵐ[P] tanakaPreLocalTime hWf x t := by
      simpa [X, Real.toNNReal_coe] using (hY_mod ![x, (t : ℝ)]).symm
    refine (integral_sq_tanakaSmoothOcc_sub_le hWf hW_cont hW_zero hWp
      hε_pos x t).1.congr ?_
    filter_upwards [hmod_xt] with ω hω
    simpa only using congrArg (fun z ↦ (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - z) ^ 2) hω.symm
  · intro n x t
    have hε_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hmod_xt : (fun ω ↦ Y_pi ![x, (t : ℝ)] ω) =ᵐ[P] tanakaPreLocalTime hWf x t := by
      simpa [X, Real.toNNReal_coe] using (hY_mod ![x, (t : ℝ)]).symm
    have hcongr : ∫ ω, (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y_pi ![x, (t : ℝ)] ω) ^ 2 ∂P =
        ∫ ω, (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - tanakaPreLocalTime hWf x t ω) ^ 2 ∂P :=
      integral_congr_ae (hmod_xt.mono fun ω hω ↦
        congrArg (fun z ↦ (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - z) ^ 2) hω)
    rw [hcongr]
    have hle := (integral_sq_tanakaSmoothOcc_sub_le hWf hW_cont hW_zero hWp hε_pos x t).2
    have hpow_le : ((2 : ℝ)⁻¹ ^ n) ^ 2 ≤ 1 := by
      have h1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)]
    have hprod_le : ∫ p, (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W p.1 p.2 - x) -
        (Ioi x).indicator 1 (W p.1 p.2)) ^ 2 ∂((timeMeasure t).prod P) ≤ (t : ℝ) := by
      have hsmW' : StronglyMeasurable (Function.uncurry W) := hWp.mono ℱ.predictable_le_prod
      have hm1 : Measurable (fun y : ℝ ↦ (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (y - x) -
          (Ioi x).indicator 1 y) ^ 2) :=
        ((((contDiff_one_tanakaDeriv hε_pos).continuous.comp
          (continuous_id.sub continuous_const)).measurable).sub
          (measurable_const.indicator measurableSet_Ioi)).pow_const 2
      have hbdd : ∀ p : ℝ≥0 × Ω, (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W p.1 p.2 - x) -
          (Ioi x).indicator 1 (W p.1 p.2)) ^ 2 ≤ 1 := fun p ↦ by
        have hm := tanakaDeriv_mem_Icc hε_pos (W p.1 p.2 - x)
        by_cases hy : W p.1 p.2 ∈ Ioi x <;> simp only [indicator_of_mem, indicator_of_notMem,
          hy, not_false_eq_true, Pi.one_apply] <;> nlinarith [hm.1, hm.2]
      have hint_f : Integrable (fun p : ℝ≥0 × Ω ↦ (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W p.1 p.2 - x) -
          (Ioi x).indicator 1 (W p.1 p.2)) ^ 2) ((timeMeasure t).prod P) :=
        Integrable.of_bound (hm1.comp hsmW'.measurable).aestronglyMeasurable 1
          (.of_forall fun p ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbdd p)
      calc ∫ p, (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W p.1 p.2 - x) -
              (Ioi x).indicator 1 (W p.1 p.2)) ^ 2 ∂((timeMeasure t).prod P)
          ≤ ∫ _ : ℝ≥0 × Ω, (1 : ℝ) ∂((timeMeasure t).prod P) :=
            integral_mono hint_f (integrable_const 1) hbdd
        _ = (t : ℝ) := by
            rw [integral_const, smul_eq_mul, mul_one, Measure.real, ← univ_prod_univ,
              Measure.prod_prod, measure_univ (μ := P), mul_one, timeMeasure_def,
              Measure.restrict_apply_univ, ← nnvolume_def, nnvolume_Ioc_eq, NNReal.coe_zero,
              sub_zero, ENNReal.toReal_ofReal t.coe_nonneg]
    linarith
  · intro x t
    have hmod_xt : (fun ω ↦ Y_pi ![x, (t : ℝ)] ω) =ᵐ[P] tanakaPreLocalTime hWf x t := by
      simpa [X, Real.toNNReal_coe] using (hY_mod ![x, (t : ℝ)]).symm
    refine (tendsto_integral_sq_tanakaSmoothOcc_dyadic hWf hW_cont hW_zero hWp x t).congr'
      (.of_forall fun n ↦ integral_congr_ae (hmod_xt.mono fun ω hω ↦
        congrArg (fun z ↦ (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - z) ^ 2) hω.symm))

end ProbabilityTheory

end
end
