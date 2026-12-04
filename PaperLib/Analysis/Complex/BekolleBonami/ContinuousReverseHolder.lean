module

public import PaperLib.Analysis.Complex.BekolleBonami.ReverseHolder
public import PaperLib.Analysis.Complex.BekolleBonami.GridGeometry

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Continuous Reverse Hölder Inequality, Self-Improvement, and Restriction Bridges

Bridges dyadic and continuous Békollé–Bonami theory on `Metric.ball (0 : ℂ) 1` and `Ω : Set ℂ`:

1. **Oscillation & restriction bridges**: pointwise-to-a.e. and continuous-to-dyadic hyperbolic
   oscillation bridges (`7 * L` via `Complex.hyperbolicDist_le_dyadicHyperbolicDist`), plus
   subset and a.e. restriction bridges for continuous and dyadic $B_1$, $B_p$, and $B$ classes.
2. **Single-square dyadic cover (`α = a`)**: `carlesonSquare a len ⊆ dyadicSquare a m 0` with
   `diskArea (dyadicSquare a m 0) ≤ 8 * diskArea (carlesonSquare a len)`.
3. **Continuous Reverse Hölder, self-improvement, and openness**: `α`-independence of the dyadic
   bounds yields the continuous reverse Hölder inequality, `w ^ r ∈ B_p(ball 0 1)` for
   `r ∈ [1, q]`, $B_{p - \varepsilon}$ openness for `1 < p`, and restricted self-improvement.
4. **Non-vacuity witnesses**: `fun _ ↦ 1` and `z ↦ ENNReal.ofReal ‖z‖⁻¹` (`B_1` but not BHO).
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Auxiliary measure and oscillation helpers -/

private lemma diskArea_restrict_ball : diskArea.restrict (ball (0 : ℂ) 1) = diskArea := by
  rw [diskArea_def, Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]

private lemma diskArea_ball_eq_one : diskArea (ball (0 : ℂ) 1) = 1 := by
  rw [← carlesonSquare_len_one 0, diskArea_carlesonSquare zero_le_one le_rfl]; norm_num

private lemma diskArea_ae_mem_ball : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 := by
  simpa only [diskArea_restrict_ball] using
    (ae_restrict_mem isOpen_ball.measurableSet :
      ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1), z ∈ ball (0 : ℂ) 1)

private lemma ae_rpow_pos_lt_top {μ : Measure ℂ} {w : ℂ → ℝ≥0∞}
    (hw : ∀ᵐ z ∂μ, 0 < w z ∧ w z < ∞) (r : ℝ) :
    ∀ᵐ z ∂μ, 0 < w z ^ r ∧ w z ^ r < ∞ :=
  hw.mono fun _ ⟨hz0, hztop⟩ ↦ ⟨ENNReal.rpow_pos hz0 hztop.ne, by
    rcases le_or_gt 0 r with hr | hr
    · exact ENNReal.rpow_lt_top_of_nonneg hr hztop.ne
    · rw [← neg_neg r, ENNReal.rpow_neg]
      exact ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hz0 hztop.ne)⟩

private lemma lintegral_pos_of_ae_pos {E : Set ℂ} (hE_pos : 0 < diskArea E)
    {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w diskArea) (hw_pos : ∀ᵐ z ∂diskArea, 0 < w z) :
    0 < ∫⁻ z in E, w z ∂diskArea := by
  by_contra! h0; rw [nonpos_iff_eq_zero] at h0
  have hfalse : ∀ᵐ z ∂diskArea.restrict E, False := by
    filter_upwards [(lintegral_eq_zero_iff' hw_meas.restrict).mp h0,
      ae_mono Measure.restrict_le_self hw_pos] with z hz0 hzpos using hzpos.ne' hz0
  exact hE_pos.ne' (by simpa [ae_iff] using hfalse)

private lemma lintegral_rpow_avg_mono {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {f : ℂ → ℝ≥0∞} (hf : AEMeasurable f μ) {q r : ℝ} (hq0 : 0 < q) (hqr : q ≤ r) :
    (∫⁻ z, f z ^ q ∂μ) ^ (1 / q) ≤ (∫⁻ z, f z ^ r ∂μ) ^ (1 / r) := by
  rcases eq_or_lt_of_le hqr with rfl | hlt; · rfl
  let a : ℝ := r / q
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (.conjExponent ((one_lt_div hq0).mpr hlt))
    (hf.pow_const q) (aemeasurable_const : AEMeasurable (fun _ : ℂ ↦ (1 : ℝ≥0∞)) μ)
  change _ ≤ _ * (∫⁻ _, (1 : ℝ≥0∞) ^ _ ∂μ) ^ (1 / _) at hholder
  simp only [Pi.mul_apply, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one] at hholder
  simp_rw [show ∀ z, (f z ^ q) ^ (r / q) = f z ^ r from fun z ↦ by
    rw [← ENNReal.rpow_mul]; congr 1; field_simp [hq0.ne']] at hholder
  have hle := ENNReal.rpow_le_rpow hholder (one_div_nonneg.mpr hq0.le)
  rwa [← ENNReal.rpow_mul, show (1 / a) * (1 / q) = 1 / r by
    dsimp [a]; field_simp [hq0.ne', (hq0.trans hlt).ne']] at hle

/-! ### Oscillation bridges -/

/-- Pointwise bounded hyperbolic oscillation on measurable `Ω` implies a.e. oscillation on `Ω`. -/
theorem HasBddHypOscOnWith.hasAEBddHypOscOnWith {Ω : Set ℂ} (hΩ : MeasurableSet Ω) {L : ℝ}
    {w : ℂ → ℝ≥0∞} (hw : HasBddHypOscOnWith Ω L w) : HasAEBddHypOscOnWith Ω L w := by
  rw [hasBddHypOscOnWith_iff] at hw; rcases hw with ⟨hL0, hfin, hosc⟩
  have hmem : ∀ᵐ z ∂diskArea.restrict Ω, z ∈ Ω ∩ ball (0 : ℂ) 1 :=
    (ae_restrict_mem hΩ).and (ae_mono Measure.restrict_le_self diskArea_ae_mem_ball)
  rw [hasAEBddHypOscOnWith_iff]; refine ⟨hL0, hmem.mono hfin, ?_⟩
  filter_upwards [hmem] with z hz; filter_upwards [hmem] with ζ hζ; exact hosc z hz ζ hζ

/-- Qualitative pointwise bounded hyperbolic oscillation on measurable `Ω` implies a.e. BHO. -/
theorem HasBddHypOscOn.hasAEBddHypOscOn {Ω : Set ℂ} (hΩ : MeasurableSet Ω) {w : ℂ → ℝ≥0∞}
    (hw : HasBddHypOscOn Ω w) : HasAEBddHypOscOn Ω w :=
  let ⟨L, hL⟩ := hw; ⟨L, hL.hasAEBddHypOscOnWith hΩ⟩

/-- Almost-everywhere BHO on `Ω` with constant `L` implies a.e. dyadic BHO with `7 * L`. -/
theorem HasAEBddHypOscOnWith.hasAEDyadicBddHypOscOnWith {Ω : Set ℂ} {L : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : HasAEBddHypOscOnWith Ω L w) (α : ℝ) :
    HasAEDyadicBddHypOscOnWith α Ω (7 * L) w := by
  rw [hasAEBddHypOscOnWith_iff] at hw; rcases hw with ⟨hL0, hfin, hosc⟩
  have hball : ∀ᵐ z ∂diskArea.restrict Ω, z ∈ ball (0 : ℂ) 1 :=
    ae_mono Measure.restrict_le_self diskArea_ae_mem_ball
  rw [hasAEDyadicBddHypOscOnWith_iff]; refine ⟨mul_nonneg (by norm_num) hL0, hfin, ?_⟩
  filter_upwards [hball, hosc] with z hz hosc_z; filter_upwards [hball, hosc_z] with ζ hζ hbd
  have hd := hyperbolicDist_le_dyadicHyperbolicDist α hz hζ
  have hnn : 0 ≤ dyadicHyperbolicDist α z ζ := dyadicHyperbolicDist_nonneg α z ζ
  have h1 : 1 + TauCeti.hyperbolicDist z ζ ≤ 7 * (1 + dyadicHyperbolicDist α z ζ) := by linarith
  exact hbd.trans ((mul_le_mul_of_nonneg_left h1 hL0).trans_eq (by ring))

/-- Pointwise BHO on `Ω` with constant `L` implies pointwise dyadic BHO with `7 * L`. -/
theorem HasBddHypOscOnWith.hasDyadicBddHypOscOnWith {Ω : Set ℂ} {L : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : HasBddHypOscOnWith Ω L w) (α : ℝ) :
    HasDyadicBddHypOscOnWith α Ω (7 * L) w := by
  rw [hasBddHypOscOnWith_iff] at hw; rcases hw with ⟨hL0, hfin, hosc⟩
  rw [hasDyadicBddHypOscOnWith_iff]
  refine ⟨mul_nonneg (by norm_num) hL0, hfin, fun z hz ζ hζ ↦ ?_⟩
  have hd := hyperbolicDist_le_dyadicHyperbolicDist α hz.2 hζ.2
  have hnn : 0 ≤ dyadicHyperbolicDist α z ζ := dyadicHyperbolicDist_nonneg α z ζ
  have h1 : 1 + TauCeti.hyperbolicDist z ζ ≤ 7 * (1 + dyadicHyperbolicDist α z ζ) := by linarith
  exact (hosc z hz ζ hζ).trans ((mul_le_mul_of_nonneg_left h1 hL0).trans_eq (by ring))

/-- Qualitative a.e. BHO on `Ω` implies a.e. dyadic BHO on `Ω` for every rotation `α`. -/
theorem HasAEBddHypOscOn.hasAEDyadicBddHypOscOn {Ω : Set ℂ} {w : ℂ → ℝ≥0∞}
    (hw : HasAEBddHypOscOn Ω w) (α : ℝ) : HasAEDyadicBddHypOscOn α Ω w :=
  let ⟨L, hL⟩ := hw; ⟨7 * L, hL.hasAEDyadicBddHypOscOnWith α⟩

/-- Qualitative pointwise BHO on `Ω` implies pointwise dyadic BHO on `Ω` for every `α`. -/
theorem HasBddHypOscOn.hasDyadicBddHypOscOn {Ω : Set ℂ} {w : ℂ → ℝ≥0∞}
    (hw : HasBddHypOscOn Ω w) (α : ℝ) : HasDyadicBddHypOscOn α Ω w :=
  let ⟨L, hL⟩ := hw; ⟨7 * L, hL.hasDyadicBddHypOscOnWith α⟩

/-- A.e. bounded hyperbolic oscillation with constant `L` scales by `|c|` under `w ^ c`. -/
theorem HasAEBddHypOscOnWith.rpow {Ω : Set ℂ} {L : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : HasAEBddHypOscOnWith Ω L w) (c : ℝ) :
    HasAEBddHypOscOnWith Ω (|c| * L) (fun z ↦ w z ^ c) := by
  rw [hasAEBddHypOscOnWith_iff] at hw ⊢; rcases hw with ⟨hL0, hfin, hosc⟩
  refine ⟨mul_nonneg (abs_nonneg c) hL0, ae_rpow_pos_lt_top hfin c, ?_⟩
  filter_upwards [hfin, hosc] with z ⟨hz0, hztop⟩ hosc_z
  filter_upwards [hfin, hosc_z] with ζ ⟨hζ0, hζtop⟩ hbd
  rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    Real.log_rpow (ENNReal.toReal_pos hz0.ne' hztop.ne),
    Real.log_rpow (ENNReal.toReal_pos hζ0.ne' hζtop.ne), ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm

/-- Qualitative a.e. bounded hyperbolic oscillation is preserved under arbitrary real powers. -/
theorem HasAEBddHypOscOn.rpow {Ω : Set ℂ} {w : ℂ → ℝ≥0∞}
    (hw : HasAEBddHypOscOn Ω w) (c : ℝ) : HasAEBddHypOscOn Ω (fun z ↦ w z ^ c) :=
  let ⟨L, hL⟩ := hw; ⟨|c| * L, hL.rpow c⟩

/-! ### Restriction bridges and characteristic inequalities -/

private lemma lintegral_inter_le_of_ae_eq {S Ω₁ Ω₂ : Set ℂ} (hsub : S ∩ Ω₁ ⊆ S ∩ Ω₂)
    {W w : ℂ → ℝ≥0∞} (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) :
    ∫⁻ z in S ∩ Ω₁, w z ∂diskArea ≤ ∫⁻ z in S ∩ Ω₂, W z ∂diskArea := by
  rw [lintegral_congr_ae (ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl) hw_eq.symm)]
  exact lintegral_mono_set hsub

private lemma sq_inter_ball_sub (S Ω : Set ℂ) (hS : S ⊆ ball (0 : ℂ) 1) :
    S ∩ Ω ⊆ S ∩ ball (0 : ℂ) 1 :=
  Set.subset_inter Set.inter_subset_left (Set.inter_subset_left.trans hS)

private lemma restrict_le_ball (Ω : Set ℂ) :
    diskArea.restrict Ω ≤ diskArea.restrict (ball (0 : ℂ) 1) := by
  rw [diskArea_restrict_ball]; exact Measure.restrict_le_self

private lemma bekolleBonamiMaximal_le_of_ae_eq {Ω₁ Ω₂ : Set ℂ} {W w : ℂ → ℝ≥0∞}
    (hsub : ∀ a len, carlesonSquare a len ∩ Ω₁ ⊆ carlesonSquare a len ∩ Ω₂)
    (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) (z : ℂ) :
    bekolleBonamiMaximal Ω₁ w z ≤ bekolleBonamiMaximal Ω₂ W z := by
  rw [bekolleBonamiMaximal_def, bekolleBonamiMaximal_def]
  exact iSup₂_le fun a len ↦ iSup₂_le fun h0 h1 ↦ iSup_le fun hz ↦
    le_iSup₂_of_le a len <| le_iSup₂_of_le h0 h1 <| le_iSup_of_le hz <|
      mul_le_mul' le_rfl (lintegral_inter_le_of_ae_eq (hsub a len) hw_eq)

private lemma dyadicBekolleBonamiMaximal_le_of_ae_eq (α : ℝ) {Ω₁ Ω₂ : Set ℂ} {W w : ℂ → ℝ≥0∞}
    (hΩ : ∀ n k, k < 2 ^ n → dyadicSquare α n k ∩ Ω₁ ⊆ dyadicSquare α n k ∩ Ω₂)
    (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) (z : ℂ) :
    dyadicBekolleBonamiMaximal α Ω₁ w z ≤ dyadicBekolleBonamiMaximal α Ω₂ W z := by
  rw [dyadicBekolleBonamiMaximal_def, dyadicBekolleBonamiMaximal_def]
  exact iSup₂_le fun n k ↦ iSup₂_le fun hk hzk ↦
    le_iSup₂_of_le n k <| le_iSup₂_of_le hk (hΩ n k hk hzk) <|
      mul_le_mul' le_rfl (lintegral_inter_le_of_ae_eq (hΩ n k hk) hw_eq)

private lemma bekolleBonamiChar_le_of_ae_eq {Ω₁ Ω₂ : Set ℂ} {p : ℝ} (hp : 1 ≤ p)
    {W w : ℂ → ℝ≥0∞}
    (hsub : ∀ a len, carlesonSquare a len ∩ Ω₁ ⊆ carlesonSquare a len ∩ Ω₂)
    (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) :
    bekolleBonamiChar Ω₁ p w ≤ bekolleBonamiChar Ω₂ p W := by
  rw [bekolleBonamiChar_def, bekolleBonamiChar_def]
  refine iSup₂_le fun a len ↦ iSup₂_le fun h0 h1 ↦ le_iSup₂_of_le a len <| le_iSup₂_of_le h0 h1 ?_
  have hw_rpow : (fun z ↦ W z ^ (-1 / (p - 1))) =ᵐ[diskArea.restrict Ω₁]
      fun z ↦ w z ^ (-1 / (p - 1)) := hw_eq.mono fun _ h ↦ congrArg (· ^ _) h
  exact mul_le_mul' (mul_le_mul' le_rfl (lintegral_inter_le_of_ae_eq (hsub a len) hw_eq))
    (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (lintegral_inter_le_of_ae_eq (hsub a len) hw_rpow))
      (sub_nonneg.mpr hp))

private lemma dyadicBekolleBonamiChar_le_of_ae_eq (α : ℝ) {Ω₁ Ω₂ : Set ℂ} {p : ℝ} (hp : 1 ≤ p)
    {W w : ℂ → ℝ≥0∞} (hsub : ∀ n k, dyadicSquare α n k ∩ Ω₁ ⊆ dyadicSquare α n k ∩ Ω₂)
    (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) :
    dyadicBekolleBonamiChar α Ω₁ p w ≤ dyadicBekolleBonamiChar α Ω₂ p W := by
  rw [dyadicBekolleBonamiChar_def, dyadicBekolleBonamiChar_def]
  refine iSup₂_le fun n k ↦ iSup_le fun hk ↦ le_iSup₂_of_le n k <| le_iSup_of_le hk ?_
  have hw_rpow : (fun z ↦ W z ^ (-1 / (p - 1))) =ᵐ[diskArea.restrict Ω₁]
      fun z ↦ w z ^ (-1 / (p - 1)) := hw_eq.mono fun _ h ↦ congrArg (· ^ _) h
  exact mul_le_mul' (mul_le_mul' le_rfl (lintegral_inter_le_of_ae_eq (hsub n k) hw_eq))
    (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (lintegral_inter_le_of_ae_eq (hsub n k) hw_rpow))
      (sub_nonneg.mpr hp))

private lemma bekolleBonamiB1Char_le_of_ae_eq {Ω₁ Ω₂ : Set ℂ} {W w : ℂ → ℝ≥0∞}
    (hle : diskArea.restrict Ω₁ ≤ diskArea.restrict Ω₂)
    (hsub : ∀ a len, carlesonSquare a len ∩ Ω₁ ⊆ carlesonSquare a len ∩ Ω₂)
    (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) :
    bekolleBonamiB1Char Ω₁ w ≤ bekolleBonamiB1Char Ω₂ W := by
  rw [bekolleBonamiB1Char_def, bekolleBonamiB1Char_def]
  refine le_sInf fun C hC ↦ sInf_le ?_
  change ∀ᵐ z ∂diskArea.restrict Ω₁, bekolleBonamiMaximal Ω₁ w z ≤ C * w z
  filter_upwards [ae_mono hle hC, hw_eq] with z hz hzw
  rw [← hzw]
  exact (bekolleBonamiMaximal_le_of_ae_eq hsub hw_eq z).trans hz

private lemma dyadicBekolleBonamiB1Char_le_of_ae_eq (α : ℝ) {Ω₁ Ω₂ : Set ℂ} {W w : ℂ → ℝ≥0∞}
    (hle : diskArea.restrict Ω₁ ≤ diskArea.restrict Ω₂)
    (hsub : ∀ n k, k < 2 ^ n → dyadicSquare α n k ∩ Ω₁ ⊆ dyadicSquare α n k ∩ Ω₂)
    (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) :
    dyadicBekolleBonamiB1Char α Ω₁ w ≤ dyadicBekolleBonamiB1Char α Ω₂ W := by
  rw [dyadicBekolleBonamiB1Char_def, dyadicBekolleBonamiB1Char_def]
  refine le_sInf fun C hC ↦ sInf_le ?_
  change ∀ᵐ z ∂diskArea.restrict Ω₁, dyadicBekolleBonamiMaximal α Ω₁ w z ≤ C * w z
  filter_upwards [ae_mono hle hC, hw_eq] with z hz hzw
  rw [← hzw]
  exact (dyadicBekolleBonamiMaximal_le_of_ae_eq α hsub hw_eq z).trans hz

/-- Monotonicity of `bekolleBonamiChar` with respect to subset inclusion (`1 ≤ p`). -/
theorem bekolleBonamiChar_le_of_subset {Ω₁ Ω₂ : Set ℂ} (hΩ : Ω₁ ⊆ Ω₂) {p : ℝ} (hp : 1 ≤ p)
    (w : ℂ → ℝ≥0∞) : bekolleBonamiChar Ω₁ p w ≤ bekolleBonamiChar Ω₂ p w :=
  bekolleBonamiChar_le_of_ae_eq hp (fun _ _ ↦ Set.inter_subset_inter_right _ hΩ) EventuallyEq.rfl

/-- Restricting a weight on `ball 0 1` to any subset `Ω` via `W =ᵐ[diskArea.restrict Ω] w` does
not increase `bekolleBonamiChar` (`1 ≤ p`). -/
theorem bekolleBonamiChar_le_ball_of_ae_eq {Ω : Set ℂ} {p : ℝ} (hp : 1 ≤ p) {W w : ℂ → ℝ≥0∞}
    (hw_eq : W =ᵐ[diskArea.restrict Ω] w) :
    bekolleBonamiChar Ω p w ≤ bekolleBonamiChar (ball (0 : ℂ) 1) p W :=
  bekolleBonamiChar_le_of_ae_eq hp (fun _ _ ↦ sq_inter_ball_sub _ _ carlesonSquare_subset_ball)
    hw_eq

/-- Monotonicity of `bekolleBonamiB1Char` with respect to subset inclusion. -/
theorem bekolleBonamiB1Char_le_of_subset {Ω₁ Ω₂ : Set ℂ} (hΩ : Ω₁ ⊆ Ω₂) (w : ℂ → ℝ≥0∞) :
    bekolleBonamiB1Char Ω₁ w ≤ bekolleBonamiB1Char Ω₂ w :=
  bekolleBonamiB1Char_le_of_ae_eq (Measure.restrict_mono hΩ le_rfl)
    (fun _ _ ↦ Set.inter_subset_inter_right _ hΩ) EventuallyEq.rfl

/-- Restricting a weight on `ball 0 1` to any subset `Ω` via `W =ᵐ[diskArea.restrict Ω] w` does
not increase `bekolleBonamiB1Char`. -/
theorem bekolleBonamiB1Char_le_ball_of_ae_eq {Ω : Set ℂ} {W w : ℂ → ℝ≥0∞}
    (hw_eq : W =ᵐ[diskArea.restrict Ω] w) :
    bekolleBonamiB1Char Ω w ≤ bekolleBonamiB1Char (ball (0 : ℂ) 1) W :=
  bekolleBonamiB1Char_le_of_ae_eq (restrict_le_ball Ω)
    (fun _ _ ↦ sq_inter_ball_sub _ _ carlesonSquare_subset_ball) hw_eq

/-- Monotonicity of `dyadicBekolleBonamiChar` with respect to subset inclusion (`1 ≤ p`). -/
theorem dyadicBekolleBonamiChar_le_of_subset (α : ℝ) {Ω₁ Ω₂ : Set ℂ} (hΩ : Ω₁ ⊆ Ω₂) {p : ℝ}
    (hp : 1 ≤ p) (w : ℂ → ℝ≥0∞) :
    dyadicBekolleBonamiChar α Ω₁ p w ≤ dyadicBekolleBonamiChar α Ω₂ p w :=
  dyadicBekolleBonamiChar_le_of_ae_eq α hp (fun _ _ ↦ Set.inter_subset_inter_right _ hΩ)
    EventuallyEq.rfl

/-- Restricting a weight on `ball 0 1` to any subset `Ω` via `W =ᵐ[diskArea.restrict Ω] w` does
not increase `dyadicBekolleBonamiChar` (`1 ≤ p`). -/
theorem dyadicBekolleBonamiChar_le_ball_of_ae_eq (α : ℝ) {Ω : Set ℂ} {p : ℝ} (hp : 1 ≤ p)
    {W w : ℂ → ℝ≥0∞} (hw_eq : W =ᵐ[diskArea.restrict Ω] w) :
    dyadicBekolleBonamiChar α Ω p w ≤ dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p W :=
  dyadicBekolleBonamiChar_le_of_ae_eq α hp
    (fun _ _ ↦ sq_inter_ball_sub _ _ carlesonSquare_subset_ball) hw_eq

/-- Monotonicity of `dyadicBekolleBonamiB1Char` with respect to subset inclusion. -/
theorem dyadicBekolleBonamiB1Char_le_of_subset (α : ℝ) {Ω₁ Ω₂ : Set ℂ} (hΩ : Ω₁ ⊆ Ω₂)
    (w : ℂ → ℝ≥0∞) :
    dyadicBekolleBonamiB1Char α Ω₁ w ≤ dyadicBekolleBonamiB1Char α Ω₂ w :=
  dyadicBekolleBonamiB1Char_le_of_ae_eq α (Measure.restrict_mono hΩ le_rfl)
    (fun _ _ _ ↦ Set.inter_subset_inter_right _ hΩ) EventuallyEq.rfl

/-- Restricting a weight on `ball 0 1` to any subset `Ω` via `W =ᵐ[diskArea.restrict Ω] w` does
not increase `dyadicBekolleBonamiB1Char`. -/
theorem dyadicBekolleBonamiB1Char_le_ball_of_ae_eq (α : ℝ) {Ω : Set ℂ} {W w : ℂ → ℝ≥0∞}
    (hw_eq : W =ᵐ[diskArea.restrict Ω] w) :
    dyadicBekolleBonamiB1Char α Ω w ≤ dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) W :=
  dyadicBekolleBonamiB1Char_le_of_ae_eq α (restrict_le_ball Ω)
    (fun _ _ _ ↦ sq_inter_ball_sub _ _ carlesonSquare_subset_ball) hw_eq

/-- Every dyadic $B_{1,\mathcal{D}(\alpha),\Omega}$ characteristic is bounded above by the
continuous $B_{1,\Omega}$ characteristic. -/
theorem dyadicBekolleBonamiB1Char_le_bekolleBonamiB1Char (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) :
    dyadicBekolleBonamiB1Char α Ω w ≤ bekolleBonamiB1Char Ω w := by
  rw [dyadicBekolleBonamiB1Char_def, bekolleBonamiB1Char_def]
  refine le_sInf fun C hC ↦ sInf_le ?_
  change ∀ᵐ z ∂diskArea.restrict Ω, dyadicBekolleBonamiMaximal α Ω w z ≤ C * w z
  filter_upwards [hC] with z hz
  refine le_trans ?_ hz
  rw [dyadicBekolleBonamiMaximal_def, bekolleBonamiMaximal_def]
  refine iSup₂_le fun n k ↦ iSup₂_le fun _ hzk ↦ ?_
  rw [dyadicSquare_def]
  exact le_iSup₂_of_le (α + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n) <|
    le_iSup₂_of_le (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) <|
      le_iSup_of_le hzk.1 le_rfl

private lemma isBekolleBonamiB1_of_le_ae_eq {Ω₁ Ω₂ : Set ℂ} {W w : ℂ → ℝ≥0∞}
    (hW : IsBekolleBonamiB1 Ω₂ W) (hle : diskArea.restrict Ω₁ ≤ diskArea.restrict Ω₂)
    (hsub : ∀ a len, carlesonSquare a len ∩ Ω₁ ⊆ carlesonSquare a len ∩ Ω₂)
    (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) : IsBekolleBonamiB1 Ω₁ w := by
  rw [isBekolleBonamiB1_iff] at hW ⊢; rcases hW with ⟨hfin, hint, C, hC⟩
  refine ⟨?_, ?_, C, ?_⟩
  · filter_upwards [ae_mono hle hfin, hw_eq] with z hz hzw; rwa [← hzw]
  · rw [lintegral_congr_ae hw_eq.symm]; exact (lintegral_mono' hle le_rfl).trans_lt hint
  · filter_upwards [ae_mono hle hC, hw_eq] with z hz hzw
    rw [← hzw]; exact (bekolleBonamiMaximal_le_of_ae_eq hsub hw_eq z).trans hz

private lemma isBekolleBonamiBp_of_le_ae_eq {Ω₁ Ω₂ : Set ℂ} {p : ℝ} {W w : ℂ → ℝ≥0∞}
    (hW : IsBekolleBonamiBp Ω₂ p W) (hle : diskArea.restrict Ω₁ ≤ diskArea.restrict Ω₂)
    (hsub : ∀ a len, carlesonSquare a len ∩ Ω₁ ⊆ carlesonSquare a len ∩ Ω₂)
    (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) : IsBekolleBonamiBp Ω₁ p w := by
  rw [isBekolleBonamiBp_iff] at hW ⊢; rcases hW with ⟨hp, hfin, hint, hchar⟩
  refine ⟨hp, ?_, ?_, (bekolleBonamiChar_le_of_ae_eq hp.le hsub hw_eq).trans_lt hchar⟩
  · filter_upwards [ae_mono hle hfin, hw_eq] with z hz hzw; rwa [← hzw]
  · rw [lintegral_congr_ae hw_eq.symm]; exact (lintegral_mono' hle le_rfl).trans_lt hint

/-- Restricting an `IsBekolleBonamiB1` weight on `Ω₂` to `Ω₁ ⊆ Ω₂` (with a.e. congruence). -/
theorem IsBekolleBonamiB1.restrict_subset_of_ae_eq {Ω₁ Ω₂ : Set ℂ} {W w : ℂ → ℝ≥0∞}
    (hW : IsBekolleBonamiB1 Ω₂ W) (hΩ : Ω₁ ⊆ Ω₂) (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) :
    IsBekolleBonamiB1 Ω₁ w :=
  isBekolleBonamiB1_of_le_ae_eq hW (Measure.restrict_mono hΩ le_rfl)
    (fun _ _ ↦ Set.inter_subset_inter_right _ hΩ) hw_eq

/-- Restricting an `IsBekolleBonamiB1` weight to any subset `Ω₁ ⊆ Ω₂`. -/
theorem IsBekolleBonamiB1.restrict_subset {Ω₁ Ω₂ : Set ℂ} {w : ℂ → ℝ≥0∞}
    (hw : IsBekolleBonamiB1 Ω₂ w) (hΩ : Ω₁ ⊆ Ω₂) : IsBekolleBonamiB1 Ω₁ w :=
  hw.restrict_subset_of_ae_eq hΩ EventuallyEq.rfl

/-- Restricting an `IsBekolleBonamiB1` weight on `ball 0 1` to any set `Ω` via
`W =ᵐ[diskArea.restrict Ω] w`. -/
theorem IsBekolleBonamiB1.restrict_ball_of_ae_eq {Ω : Set ℂ} {W w : ℂ → ℝ≥0∞}
    (hW : IsBekolleBonamiB1 (ball (0 : ℂ) 1) W) (hw_eq : W =ᵐ[diskArea.restrict Ω] w) :
    IsBekolleBonamiB1 Ω w :=
  isBekolleBonamiB1_of_le_ae_eq hW (restrict_le_ball Ω)
    (fun _ _ ↦ sq_inter_ball_sub _ _ carlesonSquare_subset_ball) hw_eq

/-- Restricting an `IsBekolleBonamiBp` weight on `Ω₂` to `Ω₁ ⊆ Ω₂` (with a.e. congruence). -/
theorem IsBekolleBonamiBp.restrict_subset_of_ae_eq {Ω₁ Ω₂ : Set ℂ} {p : ℝ} {W w : ℂ → ℝ≥0∞}
    (hW : IsBekolleBonamiBp Ω₂ p W) (hΩ : Ω₁ ⊆ Ω₂) (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) :
    IsBekolleBonamiBp Ω₁ p w :=
  isBekolleBonamiBp_of_le_ae_eq hW (Measure.restrict_mono hΩ le_rfl)
    (fun _ _ ↦ Set.inter_subset_inter_right _ hΩ) hw_eq

/-- Restricting an `IsBekolleBonamiBp` weight to any subset `Ω₁ ⊆ Ω₂`. -/
theorem IsBekolleBonamiBp.restrict_subset {Ω₁ Ω₂ : Set ℂ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : IsBekolleBonamiBp Ω₂ p w) (hΩ : Ω₁ ⊆ Ω₂) : IsBekolleBonamiBp Ω₁ p w :=
  hw.restrict_subset_of_ae_eq hΩ EventuallyEq.rfl

/-- Restricting an `IsBekolleBonamiBp` weight on `ball 0 1` to any set `Ω` via
`W =ᵐ[diskArea.restrict Ω] w`. -/
theorem IsBekolleBonamiBp.restrict_ball_of_ae_eq {Ω : Set ℂ} {p : ℝ} {W w : ℂ → ℝ≥0∞}
    (hW : IsBekolleBonamiBp (ball (0 : ℂ) 1) p W) (hw_eq : W =ᵐ[diskArea.restrict Ω] w) :
    IsBekolleBonamiBp Ω p w :=
  isBekolleBonamiBp_of_le_ae_eq hW (restrict_le_ball Ω)
    (fun _ _ ↦ sq_inter_ball_sub _ _ carlesonSquare_subset_ball) hw_eq

/-- Restricting an `IsBekolleBonami` weight on `Ω₂` to `Ω₁ ⊆ Ω₂` (with a.e. congruence). -/
theorem IsBekolleBonami.restrict_subset_of_ae_eq {Ω₁ Ω₂ : Set ℂ} {p : ℝ} {W w : ℂ → ℝ≥0∞}
    (hW : IsBekolleBonami Ω₂ p W) (hΩ : Ω₁ ⊆ Ω₂) (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) :
    IsBekolleBonami Ω₁ p w := by
  rw [isBekolleBonami_def] at hW ⊢; rcases hW with ⟨hp1, hcases⟩; refine ⟨hp1, ?_⟩
  split_ifs at hcases ⊢ with hp_eq
  exacts [hcases.restrict_subset_of_ae_eq hΩ hw_eq, hcases.restrict_subset_of_ae_eq hΩ hw_eq]

/-- Restricting an `IsBekolleBonami` weight to any subset `Ω₁ ⊆ Ω₂`. -/
theorem IsBekolleBonami.restrict_subset {Ω₁ Ω₂ : Set ℂ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : IsBekolleBonami Ω₂ p w) (hΩ : Ω₁ ⊆ Ω₂) : IsBekolleBonami Ω₁ p w :=
  hw.restrict_subset_of_ae_eq hΩ EventuallyEq.rfl

/-- Restricting an `IsBekolleBonami` weight on `ball 0 1` to any set `Ω` via
`W =ᵐ[diskArea.restrict Ω] w`. -/
theorem IsBekolleBonami.restrict_ball_of_ae_eq {Ω : Set ℂ} {p : ℝ} {W w : ℂ → ℝ≥0∞}
    (hW : IsBekolleBonami (ball (0 : ℂ) 1) p W) (hw_eq : W =ᵐ[diskArea.restrict Ω] w) :
    IsBekolleBonami Ω p w := by
  rw [isBekolleBonami_def] at hW ⊢; rcases hW with ⟨hp1, hcases⟩; refine ⟨hp1, ?_⟩
  split_ifs at hcases ⊢ with hp_eq
  exacts [hcases.restrict_ball_of_ae_eq hw_eq, hcases.restrict_ball_of_ae_eq hw_eq]

/-- Restricting an `IsDyadicBekolleBonamiB1` weight on `Ω₂` to `Ω₁ ⊆ Ω₂` (with a.e. congruence). -/
theorem IsDyadicBekolleBonamiB1.restrict_subset_of_ae_eq {α : ℝ} {Ω₁ Ω₂ : Set ℂ}
    {W w : ℂ → ℝ≥0∞} (hW : IsDyadicBekolleBonamiB1 α Ω₂ W) (hΩ : Ω₁ ⊆ Ω₂)
    (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) : IsDyadicBekolleBonamiB1 α Ω₁ w := by
  rw [isDyadicBekolleBonamiB1_iff] at hW ⊢; rcases hW with ⟨hfin, hint, C, hC⟩
  have hle := Measure.restrict_mono (μ := diskArea) hΩ le_rfl
  refine ⟨?_, ?_, C, ?_⟩
  · filter_upwards [ae_mono hle hfin, hw_eq] with z hz hzw; rwa [← hzw]
  · rw [lintegral_congr_ae hw_eq.symm]; exact (lintegral_mono_set hΩ).trans_lt hint
  · filter_upwards [ae_mono hle hC, hw_eq] with z hz hzw
    rw [← hzw]
    exact (dyadicBekolleBonamiMaximal_le_of_ae_eq α
      (fun _ _ _ ↦ Set.inter_subset_inter_right _ hΩ) hw_eq z).trans hz

/-- Restricting an `IsDyadicBekolleBonamiB1` weight to any subset `Ω₁ ⊆ Ω₂`. -/
theorem IsDyadicBekolleBonamiB1.restrict_subset {α : ℝ} {Ω₁ Ω₂ : Set ℂ} {w : ℂ → ℝ≥0∞}
    (hw : IsDyadicBekolleBonamiB1 α Ω₂ w) (hΩ : Ω₁ ⊆ Ω₂) : IsDyadicBekolleBonamiB1 α Ω₁ w :=
  hw.restrict_subset_of_ae_eq hΩ EventuallyEq.rfl

/-- Restricting an `IsDyadicBekolleBonamiBp` weight on `Ω₂` to `Ω₁ ⊆ Ω₂` (with a.e. congruence). -/
theorem IsDyadicBekolleBonamiBp.restrict_subset_of_ae_eq {α : ℝ} {Ω₁ Ω₂ : Set ℂ} {p : ℝ}
    {W w : ℂ → ℝ≥0∞} (hW : IsDyadicBekolleBonamiBp α Ω₂ p W) (hΩ : Ω₁ ⊆ Ω₂)
    (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) : IsDyadicBekolleBonamiBp α Ω₁ p w := by
  rw [isDyadicBekolleBonamiBp_iff] at hW ⊢; rcases hW with ⟨hp, hfin, hint, hchar⟩
  have hle := Measure.restrict_mono (μ := diskArea) hΩ le_rfl
  refine ⟨hp, ?_, ?_, (dyadicBekolleBonamiChar_le_of_ae_eq α hp.le
    (fun _ _ ↦ Set.inter_subset_inter_right _ hΩ) hw_eq).trans_lt hchar⟩
  · filter_upwards [ae_mono hle hfin, hw_eq] with z hz hzw; rwa [← hzw]
  · rw [lintegral_congr_ae hw_eq.symm]; exact (lintegral_mono_set hΩ).trans_lt hint

/-- Restricting an `IsDyadicBekolleBonamiBp` weight to any subset `Ω₁ ⊆ Ω₂`. -/
theorem IsDyadicBekolleBonamiBp.restrict_subset {α : ℝ} {Ω₁ Ω₂ : Set ℂ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : IsDyadicBekolleBonamiBp α Ω₂ p w) (hΩ : Ω₁ ⊆ Ω₂) :
    IsDyadicBekolleBonamiBp α Ω₁ p w :=
  hw.restrict_subset_of_ae_eq hΩ EventuallyEq.rfl

/-- Restricting an `IsDyadicBekolleBonami` weight on `Ω₂` to `Ω₁ ⊆ Ω₂` (with a.e. congruence). -/
theorem IsDyadicBekolleBonami.restrict_subset_of_ae_eq {α : ℝ} {Ω₁ Ω₂ : Set ℂ} {p : ℝ}
    {W w : ℂ → ℝ≥0∞} (hW : IsDyadicBekolleBonami α Ω₂ p W) (hΩ : Ω₁ ⊆ Ω₂)
    (hw_eq : W =ᵐ[diskArea.restrict Ω₁] w) : IsDyadicBekolleBonami α Ω₁ p w := by
  rw [isDyadicBekolleBonami_def] at hW ⊢; rcases hW with ⟨hp1, hcases⟩; refine ⟨hp1, ?_⟩
  split_ifs at hcases ⊢ with hp_eq
  exacts [hcases.restrict_subset_of_ae_eq hΩ hw_eq, hcases.restrict_subset_of_ae_eq hΩ hw_eq]

/-- Restricting an `IsDyadicBekolleBonami` weight to any subset `Ω₁ ⊆ Ω₂`. -/
theorem IsDyadicBekolleBonami.restrict_subset {α : ℝ} {Ω₁ Ω₂ : Set ℂ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : IsDyadicBekolleBonami α Ω₂ p w) (hΩ : Ω₁ ⊆ Ω₂) : IsDyadicBekolleBonami α Ω₁ p w :=
  hw.restrict_subset_of_ae_eq hΩ EventuallyEq.rfl

/-! ### Single-square dyadic cover (`α = a`) -/

/-- Every Carleson square `carlesonSquare a len` with `0 < len ≤ 1` is covered by the rotated
dyadic square `dyadicSquare a m 0` at generation `m` satisfying `2⁻¹ ^ (m + 1) < len ≤ 2⁻¹ ^ m`,
with area comparison `diskArea (dyadicSquare a m 0) ≤ 8 * diskArea (carlesonSquare a len)`. -/
theorem exists_carlesonSquare_subset_dyadicSquare (a : ℝ) {len : ℝ} (hlen0 : 0 < len)
    (hlen1 : len ≤ 1) :
    ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) < len ∧ len ≤ (2 : ℝ)⁻¹ ^ m ∧
      carlesonSquare a len ⊆ dyadicSquare a m 0 ∧
      diskArea (dyadicSquare a m 0) ≤ 8 * diskArea (carlesonSquare a len) := by
  classical
  have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) < len := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hlen0 (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨n, lt_of_le_of_lt
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)) hn⟩
  let m : ℕ := Nat.find hex
  have hm_lo : (2 : ℝ)⁻¹ ^ (m + 1) < len := Nat.find_spec hex
  have hm_hi : len ≤ (2 : ℝ)⁻¹ ^ m := by
    rcases eq_or_ne m 0 with h0 | hpos
    · simpa [h0] using hlen1
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hm']; exact not_lt.mp (Nat.find_min hex (by omega))
  have hm_sub : carlesonSquare a len ⊆ dyadicSquare a m 0 := by
    intro z hz
    rw [dyadicSquare_def, Nat.cast_zero, zero_div, add_zero, mem_carlesonSquare_iff]
    rw [mem_carlesonSquare_iff] at hz
    refine ⟨hz.1, ?_, hz.2.2.trans hm_hi⟩
    obtain ⟨t, ht, htz⟩ := mem_circleArc_iff.mp hz.2.1
    exact mem_circleArc_iff.mpr ⟨t, ⟨ht.1, ht.2.trans_le (by linarith)⟩, htz⟩
  have hm_area : diskArea (dyadicSquare a m 0) ≤ 8 * diskArea (carlesonSquare a len) := by
    set L : ℝ := (2 : ℝ)⁻¹ ^ m
    have hL0 : 0 < L := by positivity
    have hL1 : L ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hL2 : L < 2 * len := by
      have : L / 2 < len := by dsimp [L]; rw [div_eq_mul_inv, ← pow_succ]; exact hm_lo
      linarith
    rw [dyadicSquare_def, Nat.cast_zero, zero_div, add_zero,
      diskArea_carlesonSquare hL0.le hL1, diskArea_carlesonSquare hlen0.le hlen1,
      show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show L * (1 - (1 - L) ^ 2) = L ^ 2 * (2 - L) by ring,
      show len * (1 - (1 - len) ^ 2) = len ^ 2 * (2 - len) by ring]
    have hsq : L ^ 2 ≤ 4 * len ^ 2 := by nlinarith [hL0, hL2]
    have h2L : 2 - L ≤ 2 := by linarith
    have h2len : 1 ≤ 2 - len := by linarith
    nlinarith [sq_nonneg len]
  exact ⟨m, hm_lo, hm_hi, hm_sub, hm_area⟩

/-! ### Continuous Reverse Hölder, Self-Improvement, and Openness (`ball 0 1`) -/

/-- Dual-weight characteristic identity for continuous Békollé–Bonami weights (`1 < p`):
`[w ^ (-1 / (p - 1))]_{B_{p/(p-1), Ω}} = [w]_{B_{p, Ω}} ^ (1 / (p - 1))`. -/
theorem bekolleBonamiChar_dual (Ω : Set ℂ) {p : ℝ} (hp : 1 < p) (w : ℂ → ℝ≥0∞) :
    bekolleBonamiChar Ω (p / (p - 1)) (fun z ↦ w z ^ (-1 / (p - 1))) =
      (bekolleBonamiChar Ω p w) ^ (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hinv_pos : 0 < 1 / (p - 1) := div_pos one_pos hp1
  have hq_sub : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp; ring
  have hexp : ∀ z : ℂ, (w z ^ (-1 / (p - 1))) ^ (-1 / (p / (p - 1) - 1)) = w z := fun z ↦ by
    rw [hq_sub, ← ENNReal.rpow_mul,
      show (-1 / (p - 1)) * (-1 / (1 / (p - 1))) = 1 by field_simp, ENNReal.rpow_one]
  let F : ℝ → ℝ → ℝ≥0∞ := fun a len ↦
    ((diskArea (carlesonSquare a len))⁻¹ * ∫⁻ z in carlesonSquare a len ∩ Ω, w z ∂diskArea) *
      ((diskArea (carlesonSquare a len))⁻¹ *
        ∫⁻ ζ in carlesonSquare a len ∩ Ω, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)
  have hterm : ∀ a len, (((diskArea (carlesonSquare a len))⁻¹ *
        ∫⁻ z in carlesonSquare a len ∩ Ω, w z ^ (-1 / (p - 1)) ∂diskArea) *
      ((diskArea (carlesonSquare a len))⁻¹ * ∫⁻ ζ in carlesonSquare a len ∩ Ω,
        (w ζ ^ (-1 / (p - 1))) ^ (-1 / (p / (p - 1) - 1)) ∂diskArea) ^ (p / (p - 1) - 1)) =
      (F a len) ^ (1 / (p - 1)) := fun a len ↦ by
    simp_rw [hexp, hq_sub]; symm
    rw [ENNReal.mul_rpow_of_nonneg _ _ hinv_pos.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp1.ne', ENNReal.rpow_one, mul_comm]
  rw [bekolleBonamiChar_def, bekolleBonamiChar_def]
  change (⨆ (a : ℝ) (len : ℝ) (_ : 0 < len) (_ : len ≤ 1), _) =
      (⨆ (a : ℝ) (len : ℝ) (_ : 0 < len) (_ : len ≤ 1), F a len) ^ _
  simp_rw [hterm]
  refine le_antisymm (iSup₂_le fun a len ↦ iSup₂_le fun h0 h1 ↦
    ENNReal.rpow_le_rpow (le_iSup₂_of_le a len (le_iSup₂_of_le h0 h1 le_rfl)) hinv_pos.le) ?_
  rw [← ENNReal.rpow_le_rpow_iff hp1, ← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne',
    ENNReal.rpow_one]
  refine iSup₂_le fun a len ↦ iSup₂_le fun h0 h1 ↦ ?_
  have hsup : (F a len) ^ (1 / (p - 1)) ≤
      ⨆ (a : ℝ) (len : ℝ) (_ : 0 < len) (_ : len ≤ 1), (F a len) ^ (1 / (p - 1)) :=
    le_iSup₂_of_le a len (le_iSup₂_of_le h0 h1 le_rfl)
  have hle := ENNReal.rpow_le_rpow hsup hp1.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne', ENNReal.rpow_one] at hle

private lemma carlesonSquare_char_le {p : ℝ} {w : ℂ → ℝ≥0∞} {a len : ℝ}
    (h0 : 0 < len) (h1 : len ≤ 1) :
    ((diskArea (carlesonSquare a len))⁻¹ * ∫⁻ z in carlesonSquare a len, w z ∂diskArea) *
      ((diskArea (carlesonSquare a len))⁻¹ *
        ∫⁻ ζ in carlesonSquare a len, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
      bekolleBonamiChar (ball (0 : ℂ) 1) p w := by
  rw [bekolleBonamiChar_def]
  exact le_iSup₂_of_le a len (le_iSup₂_of_le h0 h1
    (by rw [Set.inter_eq_left.mpr carlesonSquare_subset_ball]))

/-- Dual weight membership: if `w ∈ B_p(ball 0 1)` (`1 < p`), then
`w ^ (-1 / (p - 1)) ∈ B_{p / (p - 1)}(ball 0 1)`. -/
theorem IsBekolleBonamiBp.dual {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hwBp : IsBekolleBonamiBp (ball (0 : ℂ) 1) p w) :
    IsBekolleBonamiBp (ball (0 : ℂ) 1) (p / (p - 1)) (fun z ↦ w z ^ (-1 / (p - 1))) := by
  have hp := hwBp.1; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞ := by
    rw [isBekolleBonamiBp_iff, diskArea_restrict_ball] at hwBp; exact hwBp.2.1
  have hσ_fin : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1),
      0 < w z ^ (-1 / (p - 1)) ∧ w z ^ (-1 / (p - 1)) < ∞ :=
    ae_mono Measure.restrict_le_self (ae_rpow_pos_lt_top hw_fin _)
  have hprod_lt : (∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea) *
      (∫⁻ z in ball (0 : ℂ) 1, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) < ∞ :=
    lt_of_le_of_lt (by simpa [carlesonSquare_len_one, diskArea_ball_eq_one] using
      carlesonSquare_char_le (p := p) (w := w) (a := 0) (len := 1) one_pos le_rfl) hwBp.2.2.2
  have hw_pos := lintegral_pos_of_ae_pos (diskArea_ball_eq_one ▸ zero_lt_one)
    hw_meas (hw_fin.mono fun _ h ↦ h.1)
  have hσ_pos := lintegral_pos_of_ae_pos (diskArea_ball_eq_one ▸ zero_lt_one)
    (hw_meas.pow_const _) (diskArea_restrict_ball ▸ hσ_fin.mono fun _ h ↦ h.1)
  have hσ_pow_ne0 : (∫⁻ z in ball (0 : ℂ) 1, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≠ 0 :=
    fun h0 ↦ by
      rw [ENNReal.rpow_eq_zero_iff] at h0
      rcases h0 with ⟨h0, _⟩ | ⟨_, hneg⟩; exacts [hσ_pos.ne' h0, by linarith]
  have hσ_pow_lt : (∫⁻ z in ball (0 : ℂ) 1, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) < ∞ :=
    ((ENNReal.mul_lt_top_iff.mp hprod_lt).resolve_right (not_or.mpr ⟨hw_pos.ne', hσ_pow_ne0⟩)).2
  have hσ_int : ∫⁻ z in ball (0 : ℂ) 1, w z ^ (-1 / (p - 1)) ∂diskArea < ∞ := by
    by_contra! htop; rw [top_le_iff] at htop; rw [htop, ENNReal.top_rpow_of_pos hp1] at hσ_pow_lt
    exact lt_irrefl ∞ hσ_pow_lt
  refine ⟨(one_lt_div hp1).mpr (by linarith), hσ_fin, hσ_int, ?_⟩
  rw [bekolleBonamiChar_dual (ball (0 : ℂ) 1) hp w]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp1.le) hwBp.2.2.2.ne

private lemma measure_rpow_le_holder_prod {E : Set ℂ} {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞) :
    diskArea E ^ p ≤ (∫⁻ z in E, w z ∂diskArea) *
      (∫⁻ z in E, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) := by
  have hp_pos := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp
  have hE_ae : ∀ᵐ z ∂diskArea.restrict E, (1 : ℝ≥0∞) = w z ^ (1 / p) * w z ^ (-1 / p) := by
    filter_upwards [ae_mono Measure.restrict_le_self hw_fin] with z ⟨hz0, hztop⟩
    rw [← ENNReal.rpow_add _ _ hz0.ne' hztop.ne, show 1 / p + -1 / p = 0 by ring, ENNReal.rpow_zero]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict E) (.conjExponent hp)
    (hw_meas.restrict.pow_const (1 / p)) (hw_meas.restrict.pow_const (-1 / p))
  simp only [Pi.mul_apply] at hholder; dsimp only [Real.conjExponent] at hholder
  simp_rw [show ∀ z, (w z ^ (1 / p)) ^ p = w z from fun z ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one],
    show ∀ z, (w z ^ (-1 / p)) ^ (p / (p - 1)) = w z ^ (-1 / (p - 1)) from fun z ↦ by
      rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne', hp1.ne']] at hholder
  rw [one_div_div] at hholder
  have hpow := ENNReal.rpow_le_rpow (((by rw [← setLIntegral_one]; exact lintegral_congr_ae hE_ae) :
    diskArea E = _).le.trans hholder) hp_pos.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, div_mul_cancel₀ _ hp_pos.ne'] at hpow

private lemma dyadicSquare_measure_comparison_of_le {α p B M : ℝ} (hp : 1 < p) (hM0 : 0 ≤ M)
    {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w diskArea)
    (hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞)
    (hB : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ≤ ENNReal.ofReal B)
    {m j : ℕ} (hj : j < 2 ^ m) {E : Set ℂ} (hES : E ⊆ dyadicSquare α m j)
    (hSE : diskArea (dyadicSquare α m j) ≤ ENNReal.ofReal M * diskArea E) :
    ∫⁻ z in dyadicSquare α m j, w z ∂diskArea ≤
      ENNReal.ofReal (M ^ p * B) * ∫⁻ z in E, w z ∂diskArea := by
  let S := dyadicSquare α m j
  have hS_pos : 0 < diskArea S := by
    dsimp [S]; rw [dyadicSquare_def]
    exact diskArea_carlesonSquare_pos (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
  have hS_top := measure_lt_top diskArea S
  have hp_pos := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp
  have hEp_le := (measure_rpow_le_holder_prod (E := E) hp hw_meas hw_fin).trans
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (lintegral_mono_set hES) hp1.le))
  have hS_pow_pos : 0 < (diskArea S) ^ p := ENNReal.rpow_pos hS_pos hS_top.ne
  have hS_pow_top : (diskArea S) ^ p < ∞ := ENNReal.rpow_lt_top_of_nonneg hp_pos.le hS_top.ne
  have hsq_char : ((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) *
      ((diskArea S)⁻¹ * ∫⁻ ζ in S, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
      ENNReal.ofReal B := by
    refine le_trans ?_ hB; rw [dyadicBekolleBonamiChar_def]
    exact le_iSup₂_of_le m j (le_iSup_of_le hj (by
      dsimp [S]; rw [Set.inter_eq_left.mpr (dyadicSquare_def α m j ▸ carlesonSquare_subset_ball)]))
  have hc : (diskArea S) ^ p * ((diskArea S)⁻¹ * ((diskArea S)⁻¹) ^ (p - 1)) = 1 := by
    have h1 : (diskArea S)⁻¹ * ((diskArea S)⁻¹) ^ (p - 1) = ((diskArea S) ^ p)⁻¹ := by
      conv_lhs => lhs; rw [← ENNReal.rpow_one (diskArea S)⁻¹]
      rw [← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.mpr hS_top.ne)
        (ENNReal.inv_lt_top.mpr hS_pos).ne, show (1 : ℝ) + (p - 1) = p by ring, ENNReal.inv_rpow]
    rw [h1, ENNReal.mul_inv_cancel hS_pow_pos.ne' hS_pow_top.ne]
  have hmul : (diskArea S) ^ p * ∫⁻ z in S, w z ∂diskArea ≤
      (diskArea S) ^ p * (ENNReal.ofReal (M ^ p * B) * ∫⁻ z in E, w z ∂diskArea) := by
    calc (diskArea S) ^ p * ∫⁻ z in S, w z ∂diskArea
        ≤ (ENNReal.ofReal M ^ p * diskArea E ^ p) * ∫⁻ z in S, w z ∂diskArea :=
          mul_le_mul' ((ENNReal.rpow_le_rpow hSE hp_pos.le).trans_eq
            (ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le)) le_rfl
      _ ≤ (diskArea S) ^ p * (ENNReal.ofReal M ^ p *
            (((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) *
              ((diskArea S)⁻¹ * ∫⁻ z in S, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1))) *
            ∫⁻ z in E, w z ∂diskArea := by
          have hstep := mul_le_mul' (mul_le_mul' (le_refl (ENNReal.ofReal M ^ p)) hEp_le)
            (le_refl (∫⁻ z in S, w z ∂diskArea))
          refine hstep.trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le]
          calc _ = ((diskArea S) ^ p * ((diskArea S)⁻¹ * ((diskArea S)⁻¹) ^ (p - 1))) *
                (ENNReal.ofReal M ^ p * ((∫⁻ z in E, w z ∂diskArea) *
                  (∫⁻ z in S, w z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) *
                  ∫⁻ z in S, w z ∂diskArea) := by rw [hc, one_mul]
            _ = _ := by ring
      _ ≤ (diskArea S) ^ p * (ENNReal.ofReal M ^ p * ENNReal.ofReal B) *
            ∫⁻ z in E, w z ∂diskArea :=
          mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hsq_char)) le_rfl
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg hM0 hp_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hM0 p)]; ring
  exact (ENNReal.mul_le_mul_iff_right hS_pow_pos.ne' hS_pow_top.ne).mp hmul

private lemma dyadicChar_bound_of_isBekolleBonami {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonami (ball (0 : ℂ) 1) p w) :
    let B : ℝ := if p = 1 then (bekolleBonamiB1Char (ball (0 : ℂ) 1) w).toReal
      else (bekolleBonamiChar (ball (0 : ℂ) 1) p w).toReal
    1 ≤ B ∧ ∀ α : ℝ, (if p = 1 then dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w
      else dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w) ≤ ENNReal.ofReal B := by
  intro B; by_cases hp_eq : p = 1
  · subst hp_eq; obtain ⟨_, _, C, hC⟩ := by simpa using hw
    have hlt : bekolleBonamiB1Char (ball (0 : ℂ) 1) w < ∞ := by
      rw [bekolleBonamiB1Char_def]; exact lt_of_le_of_lt (sInf_le hC) ENNReal.coe_lt_top
    have h1_le := (one_le_dyadicBekolleBonamiB1Char_ball hw_meas
      (by simpa using hw.isDyadicBekolleBonami 0)).trans
      (dyadicBekolleBonamiB1Char_le_bekolleBonamiB1Char 0 (ball (0 : ℂ) 1) w)
    refine ⟨by simpa [B] using ENNReal.toReal_mono hlt.ne h1_le, fun α ↦ by
      simpa [B] using (dyadicBekolleBonamiB1Char_le_bekolleBonamiB1Char α (ball (0 : ℂ) 1) w).trans
        (ENNReal.ofReal_toReal hlt.ne).ge⟩
  · have hwBp := (isBekolleBonami_of_one_lt_iff (lt_of_le_of_ne hw.1 (Ne.symm hp_eq))).mp hw
    have h1_le := (one_le_dyadicBekolleBonamiChar_ball hw_meas
      ((isDyadicBekolleBonami_of_one_lt_iff hwBp.1).mp (hw.isDyadicBekolleBonami 0))).trans
      (dyadicBekolleBonamiChar_le_bekolleBonamiChar 0 (ball (0 : ℂ) 1) p w)
    refine ⟨by simpa [B, hp_eq] using ENNReal.toReal_mono hwBp.2.2.2.ne h1_le, fun α ↦ by
      simpa [B, hp_eq] using
        (dyadicBekolleBonamiChar_le_bekolleBonamiChar α (ball (0 : ℂ) 1) p w).trans
          (ENNReal.ofReal_toReal hwBp.2.2.2.ne).ge⟩

/-- Continuous Reverse Hölder inequality (`\label{thm:dyadic-reverse-holder}`(i),
`\label{ReverseHolder}`): for `1 ≤ p < ∞`, any continuous `IsBekolleBonami (ball 0 1) p w` weight
with `HasAEBddHypOscOn (ball 0 1) w` satisfies a uniform reverse Hölder inequality on all Carleson
squares `carlesonSquare a len` (`0 < len ≤ 1`). -/
theorem IsBekolleBonami.reverseHolder {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonami (ball (0 : ℂ) 1) p w)
    (hw_osc : HasAEBddHypOscOn (ball (0 : ℂ) 1) w) :
    ∃ q : ℝ, 1 < q ∧ ∃ R : ℝ, 0 < R ∧ ∀ a len : ℝ, 0 < len → len ≤ 1 →
      ((diskArea (carlesonSquare a len))⁻¹ *
          ∫⁻ z in carlesonSquare a len, w z ^ q ∂diskArea) ^ (1 / q) ≤
        ENNReal.ofReal R *
          ((diskArea (carlesonSquare a len))⁻¹ * ∫⁻ z in carlesonSquare a len, w z ∂diskArea) := by
  obtain ⟨L, hL⟩ := hw_osc; have hp1 : 1 ≤ p := hw.1
  let B : ℝ := if p = 1 then (bekolleBonamiB1Char (ball (0 : ℂ) 1) w).toReal
    else (bekolleBonamiChar (ball (0 : ℂ) 1) p w).toReal
  obtain ⟨hB1, hB_dyad⟩ := dyadicChar_bound_of_isBekolleBonami hw_meas hw
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hw_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞ := by
    rw [isBekolleBonami_def] at hw; rcases hw with ⟨_, hcases⟩
    split_ifs at hcases with hp_eq
    · rw [isBekolleBonamiB1_iff, diskArea_restrict_ball] at hcases; exact hcases.1
    · rw [isBekolleBonamiBp_iff, diskArea_restrict_ball] at hcases; exact hcases.2.1
  let q : ℝ := dyadicReverseHolderExp (max 2 p) B
  let Rdyad : ℝ := dyadicReverseHolderConst (max 2 p) B (Real.exp (3 * (7 * L))).toNNReal
  let p₀ : ℝ := if p = 1 then 2 else p
  have hp₀_gt : 1 < p₀ := by
    by_cases hp_eq : p = 1
    · simp only [p₀, hp_eq, ↓reduceIte, one_lt_two]
    · simp only [p₀, hp_eq, ↓reduceIte]; exact lt_of_le_of_ne hp1 (Ne.symm hp_eq)
  have hB_p₀ : ∀ α : ℝ, dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p₀ w ≤ ENNReal.ofReal B :=
    fun α ↦ by
      by_cases hp_eq : p = 1
      · subst hp_eq
        have hdy : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w := by
          simpa using hw.isDyadicBekolleBonami α
        have h1 := hdy.dyadicBekolleBonamiChar_le isOpen_ball.measurableSet one_lt_two
        have h2 : dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w ≤ ENNReal.ofReal B := by
          simpa [B] using hB_dyad α
        simpa only [p₀, ↓reduceIte] using h1.trans h2
      · have h2 : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ≤ ENNReal.ofReal B := by
          simpa [B, hp_eq] using hB_dyad α
        simpa only [p₀, hp_eq, ↓reduceIte] using h2
  have hq1 : 1 < q := one_lt_dyadicReverseHolderExp (max 2 p) hB0
  have hRdyad_pos : 0 < Rdyad := dyadicReverseHolderConst_pos (max 2 p) hB0
    (Real.one_le_toNNReal.mpr (Real.one_le_exp (mul_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (hasAEBddHypOscOnWith_iff.mp hL).1))))
  let R : ℝ := 8 * Rdyad * (8 ^ p₀ * B)
  refine ⟨q, hq1, R, mul_pos (mul_pos (by norm_num) hRdyad_pos)
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) p₀) hB0), fun a len hlen0 hlen1 ↦ ?_⟩
  obtain ⟨m, _, _, hsub, harea⟩ := exists_carlesonSquare_subset_dyadicSquare a hlen0 hlen1
  have hRH_m := ((hw.isDyadicBekolleBonami a).dyadicReverseHolder_of_hasAEDyadicBddHypOscOnWith
    hw_meas hB1 (hB_dyad a) (hL.hasAEDyadicBddHypOscOnWith a)).2.2 m 0 (Nat.two_pow_pos m)
  let S := carlesonSquare a len; let Sd := dyadicSquare a m 0
  have hS_pos := diskArea_carlesonSquare_pos (a := a) hlen0 hlen1
  have hSd_pos : 0 < diskArea Sd := by
    dsimp [Sd]; rw [dyadicSquare_def]
    exact diskArea_carlesonSquare_pos (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
  have hinv_le : (diskArea S)⁻¹ ≤ 8 * (diskArea Sd)⁻¹ := by
    calc (diskArea S)⁻¹ = diskArea Sd * (diskArea S)⁻¹ * (diskArea Sd)⁻¹ := by
          rw [mul_right_comm, ENNReal.mul_inv_cancel hSd_pos.ne' (measure_lt_top _ _).ne, one_mul]
      _ ≤ (8 * diskArea S) * (diskArea S)⁻¹ * (diskArea Sd)⁻¹ :=
          mul_le_mul' (mul_le_mul' harea le_rfl) le_rfl
      _ = 8 * (diskArea Sd)⁻¹ := by
          rw [mul_assoc 8, ENNReal.mul_inv_cancel hS_pos.ne' (measure_lt_top _ _).ne, mul_one]
  have hcmp := dyadicSquare_measure_comparison_of_le (M := 8) hp₀_gt (by norm_num)
    hw_meas hw_fin (hB_p₀ a) (Nat.two_pow_pos m) hsub (by simpa using harea)
  have hq_pos := zero_lt_one.trans hq1
  have h8_pow : (8 : ℝ≥0∞) ^ (1 / q) ≤ 8 :=
    (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hq_pos).mpr hq1.le)).trans_eq
      (ENNReal.rpow_one _)
  calc ((diskArea S)⁻¹ * ∫⁻ z in S, w z ^ q ∂diskArea) ^ (1 / q)
      ≤ (8 * ((diskArea Sd)⁻¹ * ∫⁻ z in Sd, w z ^ q ∂diskArea)) ^ (1 / q) := by
        rw [← mul_assoc]
        exact ENNReal.rpow_le_rpow (mul_le_mul' hinv_le (lintegral_mono_set hsub))
          (one_div_nonneg.mpr hq_pos.le)
    _ = (8 : ℝ≥0∞) ^ (1 / q) * ((diskArea Sd)⁻¹ * ∫⁻ z in Sd, w z ^ q ∂diskArea) ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le)
    _ ≤ 8 * (ENNReal.ofReal Rdyad * ((diskArea Sd)⁻¹ * ∫⁻ z in Sd, w z ∂diskArea)) :=
        mul_le_mul' h8_pow hRH_m
    _ ≤ 8 * (ENNReal.ofReal Rdyad *
          ((diskArea S)⁻¹ * (ENNReal.ofReal (8 ^ p₀ * B) * ∫⁻ z in S, w z ∂diskArea))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (mul_le_mul' (ENNReal.inv_le_inv.mpr (measure_mono hsub)) hcmp))
    _ = ENNReal.ofReal R * ((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) := by
        have hR_eq : (8 : ℝ≥0∞) * ENNReal.ofReal Rdyad * ENNReal.ofReal (8 ^ p₀ * B) =
            ENNReal.ofReal R := by
          dsimp [R]; rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hRdyad_pos.le)]
        rw [← hR_eq]; ring

private lemma carlesonReverseHolder_of_rpow_le {q r R : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hr1 : 1 ≤ r) (hrq : r ≤ q)
    (hRH : ∀ a len : ℝ, 0 < len → len ≤ 1 →
      ((diskArea (carlesonSquare a len))⁻¹ * ∫⁻ z in carlesonSquare a len, w z ^ q ∂diskArea) ^
          (1 / q) ≤ ENNReal.ofReal R *
        ((diskArea (carlesonSquare a len))⁻¹ * ∫⁻ z in carlesonSquare a len, w z ∂diskArea)) :
    ∀ a len : ℝ, 0 < len → len ≤ 1 →
      ((diskArea (carlesonSquare a len))⁻¹ * ∫⁻ z in carlesonSquare a len, w z ^ r ∂diskArea) ^
          (1 / r) ≤ ENNReal.ofReal R *
        ((diskArea (carlesonSquare a len))⁻¹ * ∫⁻ z in carlesonSquare a len, w z ∂diskArea) := by
  intro a len hlen0 hlen1; let S := carlesonSquare a len
  let μ : Measure ℂ := (diskArea S)⁻¹ • diskArea.restrict S
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp [μ]; rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (diskArea_carlesonSquare_pos (a := a) hlen0 hlen1).ne'
        (measure_ne_top _ _)]⟩
  have hmono := lintegral_rpow_avg_mono (μ := μ) (hw_meas.mono_ac
    (Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous))
    (zero_lt_one.trans_le hr1) hrq
  dsimp [μ] at hmono; simp only [lintegral_smul_measure] at hmono
  exact hmono.trans (hRH a len hlen0 hlen1)

private lemma rpow_ball_integrable_of_carleson {r R : ℝ} (hr : 0 < r) {w : ℂ → ℝ≥0∞}
    (hw_int : ∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea < ∞)
    (hRH0 : ((diskArea (carlesonSquare 0 1))⁻¹ *
        ∫⁻ z in carlesonSquare 0 1, w z ^ r ∂diskArea) ^ (1 / r) ≤
      ENNReal.ofReal R *
        ((diskArea (carlesonSquare 0 1))⁻¹ * ∫⁻ z in carlesonSquare 0 1, w z ∂diskArea)) :
    ∫⁻ z in ball (0 : ℂ) 1, w z ^ r ∂diskArea < ∞ := by
  have h0 := ENNReal.rpow_le_rpow hRH0 hr.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one,
    carlesonSquare_len_one, diskArea_ball_eq_one, inv_one, one_mul, one_mul] at h0
  exact h0.trans_lt (ENNReal.rpow_lt_top_of_nonneg hr.le
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw_int).ne)

/-- Self-improvement over `[1, q]` (`\label{thm:dyadic-reverse-holder}`(i),
`\label{rem:selfimprov}`): for `1 ≤ p < ∞`, any continuous $B_p$ weight `w` on `ball 0 1` with
`HasAEBddHypOscOn (ball 0 1) w` satisfies `w ^ r ∈ B_p(ball 0 1)` for all `r ∈ [1, q]` for some
`q > 1`. -/
theorem IsBekolleBonami.forall_mem_Icc_isBekolleBonami_rpow {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonami (ball (0 : ℂ) 1) p w)
    (hw_osc : HasAEBddHypOscOn (ball (0 : ℂ) 1) w) :
    ∃ q : ℝ, 1 < q ∧ ∀ r ∈ Set.Icc (1 : ℝ) q,
      IsBekolleBonami (ball (0 : ℂ) 1) p (fun z ↦ w z ^ r) := by
  by_cases hp1 : p = 1
  · subst hp1; have hwB1 : IsBekolleBonamiB1 (ball (0 : ℂ) 1) w := by simpa using hw
    obtain ⟨q, hq1, R, hR0, hRH⟩ := hw.reverseHolder hw_meas hw_osc
    refine ⟨q, hq1, fun r hr ↦ ?_⟩
    have hr_pos := zero_lt_one.trans_le hr.1
    have hRH_r := carlesonReverseHolder_of_rpow_le hw_meas hr.1 hr.2 hRH
    obtain ⟨hw_fin, hw_int, K₀, hK₀⟩ := hwB1
    let K_r : ℝ≥0 := (R.toNNReal * K₀) ^ r
    have hKR : (((R.toNNReal * K₀) ^ r : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal R * K₀) ^ r := by
      rw [ENNReal.coe_rpow_of_nonneg _ hr_pos.le, ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal R hR0.le]
    rw [isBekolleBonami_one_iff]
    refine ⟨ae_rpow_pos_lt_top hw_fin r,
      rpow_ball_integrable_of_carleson hr_pos hw_int (hRH_r 0 1 one_pos le_rfl), K_r, ?_⟩
    filter_upwards [hK₀] with z hz; rw [bekolleBonamiMaximal_def]
    refine iSup₂_le fun a len ↦ iSup₂_le fun hlen0 hlen1 ↦ iSup_le fun hza ↦ ?_
    have hRH_pow := ENNReal.rpow_le_rpow (hRH_r a len hlen0 hlen1) hr_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hRH_pow
    have hmax_z : (diskArea (carlesonSquare a len))⁻¹ *
        ∫⁻ u in carlesonSquare a len, w u ∂diskArea ≤ K₀ * w z := by
      refine le_trans ?_ hz; rw [bekolleBonamiMaximal_def]
      exact le_iSup₂_of_le a len (le_iSup₂_of_le hlen0 hlen1
        (le_iSup_of_le hza (by rw [Set.inter_eq_left.mpr carlesonSquare_subset_ball])))
    rw [Set.inter_eq_left.mpr carlesonSquare_subset_ball]
    calc (diskArea (carlesonSquare a len))⁻¹ * ∫⁻ u in carlesonSquare a len, w u ^ r ∂diskArea
        ≤ (ENNReal.ofReal R * ((diskArea (carlesonSquare a len))⁻¹ *
            ∫⁻ u in carlesonSquare a len, w u ∂diskArea)) ^ r := hRH_pow
      _ ≤ (ENNReal.ofReal R * (K₀ * w z)) ^ r :=
          ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hmax_z) hr_pos.le
      _ = (K_r : ℝ≥0∞) * w z ^ r := by
          rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, hKR]
  · have hp_gt : 1 < p := lt_of_le_of_ne hw.1 (Ne.symm hp1)
    have hwBp := (isBekolleBonami_of_one_lt_iff hp_gt).mp hw
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp_gt
    let σ : ℂ → ℝ≥0∞ := fun z ↦ w z ^ (-1 / (p - 1))
    have hσBp := hwBp.dual hw_meas
    obtain ⟨q₁, hq₁, R₁, hR₁, hRH₁⟩ := hw.reverseHolder hw_meas hw_osc
    obtain ⟨q₂, hq₂, R₂, hR₂, hRH₂⟩ :=
      ((isBekolleBonami_of_one_lt_iff hσBp.1).mpr hσBp).reverseHolder
        (hw_meas.pow_const _) (hw_osc.rpow (-1 / (p - 1)))
    refine ⟨min q₁ q₂, lt_min hq₁ hq₂, fun r hr ↦ ?_⟩
    have hr_pos := zero_lt_one.trans_le hr.1
    have hRH₁_r := carlesonReverseHolder_of_rpow_le hw_meas hr.1 (hr.2.trans (min_le_left _ _)) hRH₁
    have hRH₂_r := carlesonReverseHolder_of_rpow_le (hw_meas.pow_const _) hr.1
      (hr.2.trans (min_le_right _ _)) hRH₂
    have hchar_le : bekolleBonamiChar (ball (0 : ℂ) 1) p (fun z ↦ w z ^ r) ≤
        ENNReal.ofReal (R₁ ^ r * R₂ ^ (r * (p - 1))) *
          bekolleBonamiChar (ball (0 : ℂ) 1) p w ^ r := by
      rw [bekolleBonamiChar_def]; refine iSup₂_le fun a len ↦ iSup₂_le fun hlen0 hlen1 ↦ ?_
      let S := carlesonSquare a len
      have h1 := (ENNReal.rpow_le_rpow (hRH₁_r a len hlen0 hlen1) hr_pos.le).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at h1
      have h2 := (ENNReal.rpow_le_rpow (hRH₂_r a len hlen0 hlen1)
        (mul_pos hr_pos hp_sub).le).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ (mul_pos hr_pos hp_sub).le)
      rw [← ENNReal.rpow_mul, show (1 / r) * (r * (p - 1)) = p - 1 by field_simp [hr_pos.ne']]
        at h2
      have h2' : ((diskArea S)⁻¹ * ∫⁻ ζ in S, (w ζ ^ r) ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
          (ENNReal.ofReal R₂) ^ (r * (p - 1)) *
            ((diskArea S)⁻¹ * ∫⁻ ζ in S, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (r * (p - 1)) := by
        simpa only [σ, ← ENNReal.rpow_mul, mul_comm r (-1 / (p - 1))] using h2
      rw [Set.inter_eq_left.mpr carlesonSquare_subset_ball]
      calc ((diskArea S)⁻¹ * ∫⁻ z in S, w z ^ r ∂diskArea) *
            ((diskArea S)⁻¹ * ∫⁻ ζ in S, (w ζ ^ r) ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)
          ≤ (ENNReal.ofReal R₁ ^ r * ((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) ^ r) *
              (ENNReal.ofReal R₂ ^ (r * (p - 1)) *
                ((diskArea S)⁻¹ * ∫⁻ ζ in S, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (r * (p - 1))) :=
            mul_le_mul' h1 h2'
        _ = (ENNReal.ofReal R₁ ^ r * ENNReal.ofReal R₂ ^ (r * (p - 1))) *
              (((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) *
                ((diskArea S)⁻¹ * ∫⁻ ζ in S, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) ^ r := by
            simp only [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul,
              mul_comm (p - 1) r]; ring
        _ ≤ ENNReal.ofReal (R₁ ^ r * R₂ ^ (r * (p - 1))) *
              bekolleBonamiChar (ball (0 : ℂ) 1) p w ^ r := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR₁.le r),
              ENNReal.ofReal_rpow_of_nonneg hR₁.le hr_pos.le,
              ENNReal.ofReal_rpow_of_nonneg hR₂.le (mul_pos hr_pos hp_sub).le]
            exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
              (carlesonSquare_char_le hlen0 hlen1) hr_pos.le)
    refine (isBekolleBonami_of_one_lt_iff hp_gt).mpr ⟨hp_gt, ae_rpow_pos_lt_top hwBp.2.1 r,
      rpow_ball_integrable_of_carleson hr_pos hwBp.2.2.1 (hRH₁_r 0 1 one_pos le_rfl),
      hchar_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hr_pos.le hwBp.2.2.2.ne))⟩

/-- Power self-improvement (`\label{rem:selfimprov}`): for `1 ≤ p < ∞`, if `w` is a continuous
`IsBekolleBonami (ball 0 1) p w` weight of almost-everywhere bounded hyperbolic oscillation, then
there exists `q > 1` such that `w ^ q ∈ B_p(ball 0 1)`. -/
theorem IsBekolleBonami.self_improve_exponent {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonami (ball (0 : ℂ) 1) p w)
    (hw_osc : HasAEBddHypOscOn (ball (0 : ℂ) 1) w) :
    ∃ q : ℝ, 1 < q ∧ IsBekolleBonami (ball (0 : ℂ) 1) p (fun z ↦ w z ^ q) :=
  let ⟨q, hq1, hforall⟩ := hw.forall_mem_Icc_isBekolleBonami_rpow hw_meas hw_osc
  ⟨q, hq1, hforall q ⟨hq1.le, le_rfl⟩⟩

/-- Openness of $B_p$ (`\label{thm:dyadic-reverse-holder}`(ii)): for `1 < p < ∞`, if `w` is a
continuous `IsBekolleBonamiBp (ball 0 1) p w` weight of almost-everywhere bounded hyperbolic
oscillation, then there exists `ε ∈ Set.Ioo 0 (p - 1)` such that
`IsBekolleBonamiBp (ball 0 1) (p - ε) w`. -/
theorem IsBekolleBonamiBp.exists_sub_lt {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hwBp : IsBekolleBonamiBp (ball (0 : ℂ) 1) p w)
    (hw_osc : HasAEBddHypOscOn (ball (0 : ℂ) 1) w) :
    ∃ ε ∈ Set.Ioo 0 (p - 1), IsBekolleBonamiBp (ball (0 : ℂ) 1) (p - ε) w := by
  have hp := hwBp.1; have hp1 := sub_pos.mpr hp
  let σ : ℂ → ℝ≥0∞ := fun z ↦ w z ^ (-1 / (p - 1))
  have hσBp := hwBp.dual hw_meas
  obtain ⟨q', hq'1, R₂, hR₂_pos, hRH₂⟩ :=
    ((isBekolleBonami_of_one_lt_iff hσBp.1).mpr hσBp).reverseHolder
      (hw_meas.pow_const _) (hw_osc.rpow (-1 / (p - 1)))
  have hq'_pos := zero_lt_one.trans hq'1
  let ε : ℝ := (p - 1) * (1 - 1 / q')
  have hε_mem : ε ∈ Set.Ioo 0 (p - 1) :=
    ⟨mul_pos hp1 (sub_pos.mpr ((div_lt_one hq'_pos).mpr hq'1)),
      by nlinarith [div_pos one_pos hq'_pos]⟩
  have hpε_sub : p - ε - 1 = (p - 1) / q' := by dsimp [ε]; field_simp [hq'_pos.ne']; ring
  have hchar_le : bekolleBonamiChar (ball (0 : ℂ) 1) (p - ε) w ≤
      ENNReal.ofReal (R₂ ^ (p - 1)) * bekolleBonamiChar (ball (0 : ℂ) 1) p w := by
    rw [bekolleBonamiChar_def]; refine iSup₂_le fun a len ↦ iSup₂_le fun hlen0 hlen1 ↦ ?_
    let S := carlesonSquare a len
    have hexp_eq : ∀ z, w z ^ (-1 / (p - ε - 1)) = (σ z) ^ q' := fun z ↦ by
      dsimp [σ]; rw [← ENNReal.rpow_mul, hpε_sub]; congr 1; field_simp [hp1.ne', hq'_pos.ne']
    have hpow := (ENNReal.rpow_le_rpow (hRH₂ a len hlen0 hlen1) hp1.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hp1.le)
    rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hR₂_pos.le hp1.le,
      show (1 / q') * (p - 1) = p - ε - 1 by rw [hpε_sub]; ring] at hpow
    rw [Set.inter_eq_left.mpr carlesonSquare_subset_ball]; simp_rw [hexp_eq]
    calc ((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) *
          ((diskArea S)⁻¹ * ∫⁻ ζ in S, σ ζ ^ q' ∂diskArea) ^ (p - ε - 1)
        ≤ ((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) *
            (ENNReal.ofReal (R₂ ^ (p - 1)) *
              ((diskArea S)⁻¹ * ∫⁻ ζ in S, σ ζ ∂diskArea) ^ (p - 1)) := mul_le_mul' le_rfl hpow
      _ = ENNReal.ofReal (R₂ ^ (p - 1)) *
            (((diskArea S)⁻¹ * ∫⁻ z in S, w z ∂diskArea) *
              ((diskArea S)⁻¹ * ∫⁻ ζ in S, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) := by
          dsimp [σ]; ring
      _ ≤ _ := mul_le_mul' le_rfl (carlesonSquare_char_le hlen0 hlen1)
  exact ⟨ε, hε_mem, ⟨by linarith [hε_mem.2], hwBp.2.1, hwBp.2.2.1,
    hchar_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwBp.2.2.2)⟩⟩

/-- Combined self-improvement and restriction: if `W ∈ B_p(ball 0 1)` has almost-everywhere
bounded hyperbolic oscillation on `ball 0 1` and agrees with `w` `diskArea.restrict Ω`-almost
everywhere, then `w ^ q ∈ B_{p, Ω}` for some `q > 1`. -/
theorem IsBekolleBonami.exists_rpow_restrict_of_ae_eq {Ω : Set ℂ} {p : ℝ} {W w : ℂ → ℝ≥0∞}
    (hW_meas : AEMeasurable W diskArea) (hW : IsBekolleBonami (ball (0 : ℂ) 1) p W)
    (hW_osc : HasAEBddHypOscOn (ball (0 : ℂ) 1) W) (hw_eq : W =ᵐ[diskArea.restrict Ω] w) :
    ∃ q : ℝ, 1 < q ∧ IsBekolleBonami Ω p (fun z ↦ w z ^ q) := by
  obtain ⟨q, hq1, hWq⟩ := hW.self_improve_exponent hW_meas hW_osc
  exact ⟨q, hq1, hWq.restrict_ball_of_ae_eq (hw_eq.fun_comp (fun x ↦ x ^ q))⟩

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Positive non-vacuity witness: the constant weight `1` satisfies all hypotheses of continuous
reverse Hölder and self-improvement on `ball 0 1` for every `1 ≤ p`. -/
theorem isBekolleBonami_const_one_witness {p : ℝ} (hp : 1 ≤ p) :
    AEMeasurable (fun _ : ℂ ↦ (1 : ℝ≥0∞)) diskArea ∧
      IsBekolleBonami (ball (0 : ℂ) 1) p (fun _ ↦ 1) ∧
      HasAEBddHypOscOn (ball (0 : ℂ) 1) (fun _ ↦ 1) :=
  ⟨aemeasurable_const, isBekolleBonami_const_one (ball (0 : ℂ) 1) hp,
    (hasBddHypOscOn_const_one (ball (0 : ℂ) 1)).hasAEBddHypOscOn isOpen_ball.measurableSet⟩

private lemma diskArea_ball_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    diskArea (ball (0 : ℂ) r) = ENNReal.ofReal (r ^ 2) := by
  rw [diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
    Set.inter_eq_left.mpr (ball_subset_ball hr1), Complex.volume_ball,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_pow hr0]

private lemma diskArea_singleton_zero : diskArea ({(0 : ℂ)} : Set ℂ) = 0 := by
  rw [diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton 0),
    Set.singleton_inter_of_mem (mem_ball_self one_pos), measure_singleton, mul_zero]

private lemma isBekolleBonami_one_inv_norm :
    IsBekolleBonami (ball (0 : ℂ) 1) 1 (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) := by
  let w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ‖z‖⁻¹
  let A : ℕ → Set ℂ := fun n ↦ ball (0 : ℂ) ((2 : ℝ)⁻¹ ^ n) \ ball (0 : ℂ) ((2 : ℝ)⁻¹ ^ (n + 1))
  have hball_eq : ball (0 : ℂ) 1 \ {(0 : ℂ)} ⊆ ⋃ n : ℕ, A n := by
    intro z ⟨hz1, hz0⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (by simpa using hz0))
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    let p : ℕ → Prop := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1) ≤ ‖z‖
    have hex : ∃ k, p k := ⟨n,
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)).trans hn.le⟩
    refine mem_iUnion.mpr ⟨Nat.find hex, Set.mem_sdiff_of_mem ?_ (by
      rw [mem_ball_zero_iff, not_lt]; exact Nat.find_spec hex)⟩
    rw [mem_ball_zero_iff]
    rcases eq_or_ne (Nat.find hex) 0 with hm0 | hm_pos
    · simpa [hm0] using mem_ball_zero_iff.mp hz1
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos
      rw [hm']; exact not_le.mp (Nat.find_min hex (by omega : m' < Nat.find hex))
  have hw_int : ∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea ≤ 4 := by
    have hae : (ball (0 : ℂ) 1 \ {(0 : ℂ)} : Set ℂ) =ᵐ[diskArea] ball (0 : ℂ) 1 := by
      rw [ae_eq_set]
      exact ⟨by rw [show (ball (0 : ℂ) 1 \ {(0 : ℂ)}) \ ball (0 : ℂ) 1 = ∅ by ext; simp,
        measure_empty], by
        rw [show ball (0 : ℂ) 1 \ (ball (0 : ℂ) 1 \ {(0 : ℂ)}) = {(0 : ℂ)} by ext x; simp]
        exact diskArea_singleton_zero⟩
    rw [Measure.restrict_congr_set hae.symm]
    calc ∫⁻ z in ball (0 : ℂ) 1 \ {(0 : ℂ)}, w z ∂diskArea
        ≤ ∫⁻ z in ⋃ n : ℕ, A n, w z ∂diskArea := lintegral_mono_set hball_eq
      _ ≤ ∑' n : ℕ, ∫⁻ z in A n, w z ∂diskArea := lintegral_iUnion_le A w
      _ ≤ ∑' n : ℕ, 2 * ((2 : ℝ≥0∞)⁻¹) ^ n := by
          refine tsum_le_tsum fun n ↦ ?_
          have hbd : ∀ z ∈ A n, w z ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := fun z hz ↦ by
            have hle : (2 : ℝ)⁻¹ ^ (n + 1) ≤ ‖z‖ := not_lt.mp (mem_ball_zero_iff.not.mp hz.2)
            exact ENNReal.ofReal_le_ofReal ((inv_anti₀ (by positivity) hle).trans_eq
              (by rw [← inv_pow, inv_inv]))
          calc ∫⁻ z in A n, w z ∂diskArea
              ≤ ∫⁻ _ in A n, ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) ∂diskArea :=
                setLIntegral_mono_ae' (measurableSet_ball.diff measurableSet_ball)
                  (ae_of_all _ hbd)
            _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) * diskArea (A n) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ 2) :=
                mul_le_mul' le_rfl ((measure_mono Set.sdiff_subset).trans
                  (diskArea_ball_eq (by positivity) (pow_le_one₀ (by positivity) (by norm_num))).le)
            _ = 2 * ((2 : ℝ≥0∞)⁻¹) ^ n := by
                rw [← ENNReal.ofReal_mul (by positivity),
                  show (2 : ℝ) ^ (n + 1) * ((2 : ℝ)⁻¹ ^ n) ^ 2 = 2 * (2 : ℝ)⁻¹ ^ n by
                    rw [pow_succ', inv_pow]; field_simp,
                  ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (by positivity),
                  ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      _ = 2 * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := ENNReal.tsum_mul_left
      _ = 4 := by
          rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
            rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by norm_num)],
            inv_inv]; norm_num
  rw [isBekolleBonami_one_iff, isBekolleBonamiB1_iff, diskArea_restrict_ball]
  have hne0 : ∀ᵐ z ∂diskArea, z ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using diskArea_singleton_zero
  refine ⟨hne0.mono fun z hz0 ↦ ⟨ENNReal.ofReal_pos.mpr (inv_pos.mpr (norm_pos_iff.mpr hz0)),
    ENNReal.ofReal_lt_top⟩, by simpa only [diskArea_restrict_ball] using
      (hw_int.trans_lt (by norm_num : (4 : ℝ≥0∞) < ∞)), 16, ?_⟩
  filter_upwards [diskArea_ae_mem_ball, hne0] with z hzb hz0
  rw [bekolleBonamiMaximal_def]
  refine iSup₂_le fun a len ↦ iSup₂_le fun hlen0 hlen1 ↦ iSup_le fun _ ↦ ?_
  have hwz1 : 1 ≤ w z := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      ((one_le_inv₀ (norm_pos_iff.mpr hz0)).mpr (mem_ball_zero_iff.mp hzb).le)
  rw [Set.inter_eq_left.mpr carlesonSquare_subset_ball]
  by_cases hhalf : len ≤ 1 / 2
  · have hbd : ∀ ζ ∈ carlesonSquare a len, w ζ ≤ 2 := fun ζ hζ ↦ by
      have hζ_pos : 0 < ‖ζ‖ := by linarith [hζ.2.2]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal ((inv_le_comm₀ hζ_pos (by norm_num)).mpr
        (by linarith [hζ.2.2]))
    calc (diskArea (carlesonSquare a len))⁻¹ * ∫⁻ ζ in carlesonSquare a len, w ζ ∂diskArea
        ≤ (diskArea (carlesonSquare a len))⁻¹ *
            ∫⁻ _ in carlesonSquare a len, (2 : ℝ≥0∞) ∂diskArea :=
          mul_le_mul' le_rfl (setLIntegral_mono_ae' measurableSet_carlesonSquare (ae_of_all _ hbd))
      _ = 2 := by
          rw [setLIntegral_const, mul_comm _ (diskArea _), ← mul_assoc,
            ENNReal.inv_mul_cancel (diskArea_carlesonSquare_pos hlen0 hlen1).ne'
              (measure_ne_top _ _), one_mul]
      _ ≤ 16 * w z := le_trans (by norm_num : (2 : ℝ≥0∞) ≤ 16 * 1) (mul_le_mul' le_rfl hwz1)
  · push Not at hhalf
    have harea_ge : (1 / 4 : ℝ≥0∞) ≤ diskArea (carlesonSquare a len) := by
      rw [diskArea_carlesonSquare hlen0.le hlen1,
        show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ)⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show len * (1 - (1 - len) ^ 2) = len ^ 2 * (2 - len) by ring]
      nlinarith [show (4 : ℝ)⁻¹ ≤ len ^ 2 by nlinarith, show (1 : ℝ) ≤ 2 - len by linarith]
    calc (diskArea (carlesonSquare a len))⁻¹ * ∫⁻ ζ in carlesonSquare a len, w ζ ∂diskArea
        ≤ 4 * ∫⁻ ζ in ball (0 : ℂ) 1, w ζ ∂diskArea :=
          mul_le_mul' ((ENNReal.inv_le_inv.mpr harea_ge).trans_eq (by norm_num))
            (lintegral_mono_set carlesonSquare_subset_ball)
      _ ≤ 4 * 4 := mul_le_mul' le_rfl hw_int
      _ ≤ 16 * w z := le_trans (by norm_num : (4 * 4 : ℝ≥0∞) ≤ 16 * 1) (mul_le_mul' le_rfl hwz1)

private lemma not_hasAEBddHypOscOn_one_inv_norm :
    ¬ HasAEBddHypOscOn (ball (0 : ℂ) 1) (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) := by
  rintro ⟨L, hL⟩; rw [hasAEBddHypOscOnWith_iff, diskArea_restrict_ball] at hL
  rcases hL with ⟨hL0, _, hosc⟩
  have hex_mem : ∀ {E : Set ℂ} {P : ℂ → Prop}, MeasurableSet E → 0 < diskArea E →
      (∀ᵐ z ∂diskArea, P z) → ∃ z ∈ E, P z := fun {E P} hE_meas hE_pos hP ↦ by
    by_contra hno
    have h0 : ∀ᵐ z ∂diskArea.restrict E, False := by
      filter_upwards [ae_restrict_mem hE_meas, ae_mono Measure.restrict_le_self hP] with z hzE hzP
      exact hno ⟨z, hzE, hzP⟩
    rw [ae_iff] at h0; simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h0
    exact hE_pos.ne' h0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((L * (1 + 2 * Real.artanh (1 / 2)) +
    2 * Real.log 2) / Real.log 2)
  let N : ℕ := N₀ + 2
  have hN2 : 2 ≤ N := by omega
  let E₁ : Set ℂ := ball (0 : ℂ) ((2 : ℝ)⁻¹ ^ N) \ {(0 : ℂ)}
  let E₂ : Set ℂ := ball (0 : ℂ) (1 / 2) \ ball (0 : ℂ) (1 / 4)
  have hE₁_pos : 0 < diskArea E₁ := by
    have hdiff : diskArea E₁ = diskArea (ball (0 : ℂ) ((2 : ℝ)⁻¹ ^ N)) :=
      measure_congr (ae_eq_set.mpr ⟨by
        rw [show E₁ \ ball (0 : ℂ) ((2 : ℝ)⁻¹ ^ N) = ∅ by ext x; simp [E₁], measure_empty], by
        rw [show ball (0 : ℂ) ((2 : ℝ)⁻¹ ^ N) \ E₁ = {(0 : ℂ)} by ext x; simp [E₁]]
        exact diskArea_singleton_zero⟩)
    rw [hdiff, diskArea_ball_eq (by positivity) (pow_le_one₀ (by positivity) (by norm_num)),
      ENNReal.ofReal_pos]
    positivity
  have hE₂_pos : 0 < diskArea E₂ := by
    have hlt : diskArea (ball (0 : ℂ) (1 / 4)) < diskArea (ball (0 : ℂ) (1 / 2)) := by
      rw [diskArea_ball_eq (by norm_num) (by norm_num),
        diskArea_ball_eq (by norm_num) (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num
    rw [measure_sdiff (ball_subset_ball (by norm_num)) measurableSet_ball.nullMeasurableSet
      (measure_ne_top _ _)]
    exact tsub_pos_of_lt hlt
  obtain ⟨z, hzE₁, hz_osc⟩ := hex_mem (measurableSet_ball.diff (measurableSet_singleton 0))
    hE₁_pos hosc
  obtain ⟨ζ, hζE₂, hbd⟩ := hex_mem (measurableSet_ball.diff measurableSet_ball) hE₂_pos hz_osc
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hzE₁.2)
  have hzn_lt : ‖z‖ < (2 : ℝ)⁻¹ ^ N := mem_ball_zero_iff.mp hzE₁.1
  have hzn_le : ‖z‖ ≤ 1 / 2 := hzn_lt.le.trans
    ((pow_le_pow_of_le_one (by positivity) (by norm_num) hN2).trans (by norm_num))
  have hζn_ge : 1 / 4 ≤ ‖ζ‖ := not_lt.mp (mem_ball_zero_iff.not.mp hζE₂.2)
  have hζn_lt : ‖ζ‖ < 1 / 2 := mem_ball_zero_iff.mp hζE₂.1
  have hζn_pos : 0 < ‖ζ‖ := by linarith
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hzn_pos.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hζn_pos.le), Real.log_inv, Real.log_inv] at hbd
  have hlogz : (N : ℝ) * Real.log 2 < -Real.log ‖z‖ := by
    have h := Real.log_lt_log hzn_pos hzn_lt
    rw [Real.log_pow, Real.log_inv] at h; linarith
  have hlogζ : -Real.log ‖ζ‖ ≤ 2 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hζn_ge
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow] at h
    push_cast at h; linarith
  have hartanh_le : ∀ {x : ℂ}, ‖x‖ ≤ 1 / 2 → TauCeti.hyperbolicDist x 0 ≤ Real.artanh (1 / 2) :=
    fun {x} hx ↦ by
      rw [TauCeti.hyperbolicDist_zero_right]
      have hx_icc : ‖x‖ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg x], by linarith⟩
      rw [Real.artanh_eq_half_log hx_icc, Real.artanh_eq_half_log (by norm_num)]
      have hdiv : (1 + ‖x‖) / (1 - ‖x‖) ≤ (1 + 1 / 2) / (1 - 1 / 2) :=
        div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
      have hnum : 0 < (1 + ‖x‖) / (1 - ‖x‖) := div_pos (by linarith [norm_nonneg x]) (by linarith)
      linarith only [Real.log_le_log hnum hdiv]
  have hhyp : TauCeti.hyperbolicDist z ζ ≤ 2 * Real.artanh (1 / 2) := by
    have htri := TauCeti.hyperbolicDist_triangle (z := z) (w := ζ) (u := 0)
      (mem_ball_zero_iff.mpr (by linarith)) (mem_ball_zero_iff.mpr (by linarith))
      (mem_ball_self one_pos)
    rw [TauCeti.hyperbolicDist_comm 0 ζ] at htri
    linarith only [htri, hartanh_le hzn_le, hartanh_le hζn_lt.le]
  have hN_mul : L * (1 + 2 * Real.artanh (1 / 2)) + 2 * Real.log 2 < (N : ℝ) * Real.log 2 := by
    have h1 := (div_lt_iff₀ hlog2).mp hN₀
    have hN_cast : (N₀ : ℝ) < N := by dsimp [N]; push_cast; linarith
    nlinarith [hlog2]
  have hbd_le : (-Real.log ‖z‖) - (-Real.log ‖ζ‖) ≤ L * (1 + 2 * Real.artanh (1 / 2)) :=
    (le_abs_self _).trans (hbd.trans (mul_le_mul_of_nonneg_left (by linarith only [hhyp]) hL0))
  linarith only [hlogz, hlogζ, hN_mul, hbd_le]

/-- Negative non-tautology witness: the radial weight `z ↦ ENNReal.ofReal ‖z‖⁻¹` belongs to
`IsBekolleBonami (ball 0 1) 1` yet fails `HasAEBddHypOscOn (ball 0 1)`. -/
theorem isBekolleBonami_one_inv_norm_and_not_hasAEBddHypOscOn :
    let w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ‖z‖⁻¹
    IsBekolleBonami (ball (0 : ℂ) 1) 1 w ∧ ¬ HasAEBddHypOscOn (ball (0 : ℂ) 1) w :=
  ⟨isBekolleBonami_one_inv_norm, not_hasAEBddHypOscOn_one_inv_norm⟩

end Complex
