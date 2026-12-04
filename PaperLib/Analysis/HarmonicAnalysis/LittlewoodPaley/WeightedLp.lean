module

public import PaperLib.Analysis.HarmonicAnalysis.LittlewoodPaley.L2CalderonZygmund
public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmundCorollaries.Weighted
public import PaperLib.Analysis.HarmonicAnalysis.WeightedOscillation.BallScaling

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weighted $L^p(w)$ Boundedness for Littlewood–Paley and Stein Square Operators

On a finite-dimensional real inner product space `E`, this module proves Muckenhoupt $A_p$ weighted
$L^p(w)$ bounds (`1 < p < ∞`) for the continuous Littlewood–Paley $g$-function `lpGFunction` and
Lusin area function `lpLusinArea`, together with $A_2$ weighted $L^2(w)$ bounds for the dilated
Lusin area function `lpSteinDilateArea` and Stein's $g_\lambda^*$ function `lpSteinFunction`
(`2 < λ`), all under standard Lean axioms.

## Main declarations

* `MeasureTheory.IsMuckenhouptWeight.integrable_tail_of_memLp_withDensity`: polynomial tail
  integrability `(1 + ‖y‖)^{-(n + δ)} |f y| ∈ L¹(E)` for functions in $L^p(w)$, $w \in A_p$.
* `MeasureTheory.IsLittlewoodPaleyKernel.exists_weighted_Lp_bound_lpGFunction`: weighted $L^p(w)$
  bound for `lpGFunction` (`1 < p < ∞`, $w \in A_p$).
* `MeasureTheory.IsLittlewoodPaleyKernel.exists_weighted_Lp_bound_lpLusinArea`: weighted $L^p(w)$
  bound for `lpLusinArea` (`1 < p < ∞`, $w \in A_p$).
* `MeasureTheory.IsLittlewoodPaleyKernel.exists_weighted_L2_bound_lpSteinDilateArea`: quantitative
  $R^n$ weighted $L^2(w)$ bound for `lpSteinDilateArea` (`1 ≤ R`, $w \in A_2$).
* `MeasureTheory.IsLittlewoodPaleyKernel.exists_weighted_L2_bound_lpSteinFunction`: weighted
  $L^2(w)$ bound for `lpSteinFunction` (`2 < λ`, $w \in A_2$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section TailIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eq_zero_of_subsingleton' [Subsingleton E] {ψ : E → ℝ} (hzero : ∫ x : E, ψ x = 0)
    (x : E) : ψ x = 0 := by
  have huniv : ({0} : Set E) = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y 0
  have hpos : (0 : ℝ) < ((volume : Measure E) {0}).toReal :=
    ENNReal.toReal_pos (huniv ▸ isOpen_univ.measure_pos volume ⟨0, trivial⟩).ne'
      ((measure_mono (by intro y _; simp [Subsingleton.elim y 0] :
        ({0} : Set E) ⊆ ball (0 : E) 1)).trans_lt measure_ball_lt_top).ne
  have heq : ∫ y : E, ψ y = ((volume : Measure E) {0}).toReal * ψ 0 := by
    rw [show ψ = fun _ ↦ ψ 0 from funext fun y ↦ congrArg ψ (Subsingleton.elim y 0),
      integral_const, smul_eq_mul, ← huniv, Measure.real]
  rw [hzero] at heq
  exact (congrArg ψ (Subsingleton.elim x 0)).trans
    ((mul_eq_zero.mp heq.symm).resolve_left hpos.ne')

/-- **Weighted $L^p(w)$ polynomial tail integrability**: for `1 < p`, `w ∈ A_p(E)`, and any
a.e. strongly measurable `f : E → ℝ` with `∫⁻ x, ‖f x‖ₑ ^ p * w x ∂volume < ∞`, the weighted tail
`(1 + ‖y‖)^{-(n + δ)} |f y|` is integrable on `E` for every `δ > 0`. -/
theorem IsMuckenhouptWeight.integrable_tail_of_memLp_withDensity {p : ℝ} (hp : 1 < p)
    {w : E → ℝ≥0∞} (hw : IsMuckenhouptWeight (volume : Measure E) p w) {f : E → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hflp : ∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume < ∞) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + δ)) * |f y|) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := sub_pos.mp hpq.symm.sub_one_pos
  have hq0 : 0 < q := zero_lt_one.trans hq
  let σ : E → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / (p - 1)))
  have hσ_wt : IsMuckenhouptWeight (volume : Measure E) q σ :=
    (isMuckenhouptWeight_dual_iff hpq hw.1 hw.2.1).mpr hw
  have hσB0 : ((volume : Measure E).withDensity σ) (ball (0 : E) 1) < ∞ :=
    hσ_wt.withDensity_ball_lt_top hq one_pos measure_ball_lt_top
  have hm_f : AEStronglyMeasurable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + δ)) * |f y|) volume :=
    ((Continuous.rpow_const (continuous_const.add continuous_norm) fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖).ne').measurable.aemeasurable.mul
      hf.norm.aemeasurable).aestronglyMeasurable
  refine ⟨hm_f, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hholder_ball : ∀ R : ℝ, 0 < R →
      ∫⁻ y in ball (0 : E) R, ‖f y‖ₑ ∂volume ≤
        (∫⁻ y : E, ‖f y‖ₑ ^ p * w y ∂volume) ^ (1 / p) *
          (((volume : Measure E).withDensity σ) (ball (0 : E) R)) ^ (1 / q) := fun R _ ↦ by
    let g₁ : E → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ * w y ^ (1 / p)
    let g₂ : E → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / p))
    have h1 : ∀ᵐ y ∂(volume.restrict (ball (0 : E) R)), ‖f y‖ₑ = g₁ y * g₂ y :=
      (ae_restrict_of_ae hw.2.1).mono fun y ⟨hy0, hytop⟩ ↦ by
        dsimp [g₁, g₂]
        rw [mul_assoc, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, add_neg_cancel, ENNReal.rpow_zero,
          mul_one]
    have hg₁ : AEMeasurable g₁ (volume.restrict (ball (0 : E) R)) :=
      (hf.eNorm.mul (hw.1.pow_const _)).restrict
    have hg₂ : AEMeasurable g₂ (volume.restrict (ball (0 : E) R)) :=
      (hw.1.pow_const _).restrict
    have hhold := (lintegral_congr_ae h1).le.trans
      (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball (0 : E) R)) hpq hg₁ hg₂)
    have hp_part : ∫⁻ y in ball (0 : E) R, g₁ y ^ p ∂volume ≤
        ∫⁻ y : E, ‖f y‖ₑ ^ p * w y ∂volume := by
      refine (lintegral_mono fun y ↦ ?_).trans (setLIntegral_le_lintegral _ _)
      dsimp [g₁]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hq_part : ∫⁻ y in ball (0 : E) R, g₂ y ^ q ∂volume =
        ((volume : Measure E).withDensity σ) (ball (0 : E) R) := by
      rw [withDensity_apply _ measurableSet_ball]
      refine lintegral_congr fun y ↦ ?_
      dsimp [g₂, σ]; rw [← ENNReal.rpow_mul]; congr 1; dsimp [q]; field_simp [hp0.ne', hp1.ne']
    rw [hq_part] at hhold
    exact hhold.trans (mul_le_mul_of_nonneg_right
      (ENNReal.rpow_le_rpow hp_part (by positivity)) zero_le)
  have hpow_le_one : ∀ y : E, ‖(1 + ‖y‖) ^ (-(n + δ)) * |f y|‖ₑ ≤ ‖f y‖ₑ := fun y ↦ by
    have hpos : (0 : ℝ) < 1 + ‖y‖ := by positivity
    have hexp : -(n + δ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]
    have hr1 : (1 + ‖y‖) ^ (-(n + δ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) hexp
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← Real.eNorm_eq_ofReal_abs]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hr1)
  have hB1 : ∫⁻ y in ball (0 : E) 1, ‖(1 + ‖y‖) ^ (-(n + δ)) * |f y|‖ₑ ∂volume < ∞ :=
    ((lintegral_mono hpow_le_one).trans (hholder_ball 1 one_pos)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hflp.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hσB0.ne))
  rcases subsingleton_or_nontrivial E with _ | _
  · have huniv : (univ : Set E) = ball (0 : E) 1 := by ext y; simp [Subsingleton.elim y 0]
    rwa [← setLIntegral_univ, huniv]
  let S : ℕ → Set E := fun k ↦ ball (0 : E) (2 ^ (k + 1)) \ ball (0 : E) (2 ^ k)
  have hcover : (univ : Set E) = ball (0 : E) 1 ∪ ⋃ k : ℕ, S k := by
    ext y
    simp only [mem_univ, true_iff, mem_union, mem_ball_zero_iff, mem_iUnion, Set.mem_sdiff, S]
    by_cases hy : ‖y‖ < 1; · exact Or.inl hy
    · classical
      have hex := pow_unbounded_of_one_lt ‖y‖ one_lt_two
      have hm0 : 0 < Nat.find hex := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0
        exact hy (by simpa [h0] using Nat.find_spec hex)
      refine Or.inr ⟨Nat.find hex - 1, ?_, Nat.find_min hex (Nat.sub_lt hm0 zero_lt_one)⟩
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact Nat.find_spec hex
  have hq_bd : ∀ k : ℕ,
      (((volume : Measure E).withDensity σ) (ball (0 : E) (2 ^ (k + 1)))) ^ (1 / q) ≤
        ENNReal.ofReal (2 ^ n) * muckenhouptConst (volume : Measure E) q σ ^ (1 / q) *
          (((volume : Measure E).withDensity σ) (ball (0 : E) 1)) ^ (1 / q) *
          ENNReal.ofReal ((2 ^ n) ^ k) := fun k ↦ by
    have hsc := hσ_wt.withDensity_ball_scale_le hq 0 (t := (2 : ℝ) ^ (k + 1)) (r := 1)
      (one_le_pow₀ one_le_two) one_pos
    rw [mul_one] at hsc
    have hrpow := ENNReal.rpow_le_rpow hsc (by positivity : (0 : ℝ) ≤ 1 / q)
    have hpow_eq : (((2 : ℝ) ^ (k + 1)) ^ (q * (finrank ℝ E : ℝ))) ^ (1 / q) =
        2 ^ n * (2 ^ n) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two,
        show ((k + 1 : ℕ) : ℝ) * (q * (finrank ℝ E : ℝ)) * (1 / q) = n + n * (k : ℝ) by
          dsimp only [n]; push_cast; field_simp [hq0.ne']; ring,
        Real.rpow_add two_pos, Real.rpow_mul zero_le_two n (k : ℝ),
        Real.rpow_natCast ((2 : ℝ) ^ n) k]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hpow_eq,
      ENNReal.ofReal_mul (by positivity)] at hrpow
    exact hrpow.trans_eq (by ring)
  let K : ℝ≥0∞ := ENNReal.ofReal (2 ^ n) *
    (∫⁻ y : E, ‖f y‖ₑ ^ p * w y ∂volume) ^ (1 / p) *
    muckenhouptConst (volume : Measure E) q σ ^ (1 / q) *
    (((volume : Measure E).withDensity σ) (ball (0 : E) 1)) ^ (1 / q)
  have hKt : K < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hflp.ne))
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hσ_wt.2.2.ne))
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hσB0.ne)
  have hSk : ∀ k : ℕ, ∫⁻ y in S k, ‖(1 + ‖y‖) ^ (-(n + δ)) * |f y|‖ₑ ∂volume ≤
      K * ENNReal.ofReal ((2 ^ (-δ)) ^ k) := fun k ↦ by
    have hpow_le : ∀ y ∈ S k,
        ‖(1 + ‖y‖) ^ (-(n + δ)) * |f y|‖ₑ ≤
          ENNReal.ofReal ((2 ^ (-(n + δ))) ^ k) * ‖f y‖ₑ := fun y hy ↦ by
      have hy_lo : (2 : ℝ) ^ k ≤ ‖y‖ := by simpa [S, Set.mem_sdiff, mem_ball_zero_iff] using hy.2
      have hpos : (0 : ℝ) < 1 + ‖y‖ := by positivity
      have hexp : -(n + δ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]
      have hpow : (1 + ‖y‖) ^ (-(n + δ)) ≤ (2 ^ (-(n + δ))) ^ k :=
        (Real.rpow_le_rpow_of_nonpos (x := (2 : ℝ) ^ k) (y := 1 + ‖y‖) (z := -(n + δ))
          (by positivity) (by linarith) hexp).trans_eq
          (by rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
            mul_comm (k : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast])
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← Real.eNorm_eq_ofReal_abs]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) zero_le
    have hscale : ENNReal.ofReal ((2 ^ (-(n + δ))) ^ k) * ENNReal.ofReal ((2 ^ n) ^ k) =
        ENNReal.ofReal ((2 ^ (-δ)) ^ k) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp only [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add two_pos]; congr 1; ring
    calc ∫⁻ y in S k, ‖(1 + ‖y‖) ^ (-(n + δ)) * |f y|‖ₑ ∂volume
        ≤ ∫⁻ y in ball (0 : E) (2 ^ (k + 1)),
            ENNReal.ofReal ((2 ^ (-(n + δ))) ^ k) * ‖f y‖ₑ ∂volume :=
          (lintegral_mono_ae ((ae_restrict_mem (measurableSet_ball.diff
            measurableSet_ball)).mono hpow_le)).trans (lintegral_mono_set fun _ hy ↦ hy.1)
      _ = ENNReal.ofReal ((2 ^ (-(n + δ))) ^ k) *
            ∫⁻ y in ball (0 : E) (2 ^ (k + 1)), ‖f y‖ₑ ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 ^ (-(n + δ))) ^ k) *
            ((∫⁻ y : E, ‖f y‖ₑ ^ p * w y ∂volume) ^ (1 / p) *
              (((volume : Measure E).withDensity σ) (ball (0 : E) (2 ^ (k + 1)))) ^ (1 / q)) := by
          gcongr; exact hholder_ball (2 ^ (k + 1)) (by positivity)
      _ ≤ ENNReal.ofReal ((2 ^ (-(n + δ))) ^ k) *
            ((∫⁻ y : E, ‖f y‖ₑ ^ p * w y ∂volume) ^ (1 / p) *
              (ENNReal.ofReal (2 ^ n) * muckenhouptConst (volume : Measure E) q σ ^ (1 / q) *
                (((volume : Measure E).withDensity σ) (ball (0 : E) 1)) ^ (1 / q) *
                ENNReal.ofReal ((2 ^ n) ^ k))) := by
          gcongr; exact hq_bd k
      _ = K * (ENNReal.ofReal ((2 ^ (-(n + δ))) ^ k) * ENNReal.ofReal ((2 ^ n) ^ k)) := by
          dsimp [K]; ring
      _ = K * ENNReal.ofReal ((2 ^ (-δ)) ^ k) := by rw [hscale]
  have htsum : ∑' k : ℕ, ENNReal.ofReal ((2 ^ (-δ)) ^ k) < ∞ := by
    have hsum : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-δ)) ^ k) :=
      summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ))
    exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp
      (hsum.congr fun k ↦ (Real.coe_toNNReal _ (by positivity)).symm)))
  rw [← setLIntegral_univ, hcover]
  calc ∫⁻ y in ball (0 : E) 1 ∪ ⋃ k : ℕ, S k, ‖(1 + ‖y‖) ^ (-(n + δ)) * |f y|‖ₑ ∂volume
      ≤ ∫⁻ y in ball (0 : E) 1, ‖(1 + ‖y‖) ^ (-(n + δ)) * |f y|‖ₑ ∂volume +
          K * ∑' k : ℕ, ENNReal.ofReal ((2 ^ (-δ)) ^ k) := by
        rw [← ENNReal.tsum_mul_left]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl
          ((lintegral_iUnion_le S _).trans (tsum_le_tsum hSk)))
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hB1, ENNReal.mul_lt_top hKt htsum⟩

end TailIntegrability

section WeightedLpBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eLpNorm_withDensity_eq_lintegral_mul' {p : ℝ} (hp : 0 < p) {w : E → ℝ≥0∞}
    (hw_meas : AEMeasurable w volume) {G : Type*} [NormedAddCommGroup G]
    {f : E → G} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f (ENNReal.ofReal p) ((volume : Measure E).withDensity w) =
      (∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      (hf.mono_ac (withDensity_absolutelyContinuous volume w)), ENNReal.toReal_ofReal hp.le,
    lintegral_withDensity_eq_lintegral_mul₀ hw_meas (hf.eNorm.pow_const p)]
  congr 1; exact lintegral_congr fun x ↦ mul_comm _ _

private lemma tendsto_lpConv_of_truncation {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) {f₀ : E → ℝ} (hf₀ : Measurable f₀)
    (htail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + δ)) * |f₀ y|) volume) :
    let E_set : ℕ → Set E := fun k ↦ ball (0 : E) (k + 1) ∩ {x | ‖f₀ x‖ ≤ (k + 1 : ℝ)}
    ∀ (t : ℝ) (x : E), 0 < t →
      Tendsto (fun k ↦ lpConv ψ ((E_set k).indicator f₀) t x) atTop (𝓝 (lpConv ψ f₀ t x)) := by
  intro E_set t x ht
  have hint_dom : Integrable (fun y : E ↦ |lpDilate ψ t (x - y) * f₀ y|) volume :=
    (integrable_lpConv_of_tail hψ.isLittlewoodPaleyKernel.stronglyMeasurable.aestronglyMeasurable
      hf₀.aestronglyMeasurable hψ.c1_pos.le hψ.abs_le htail ht x).abs
  have hm_pow : Measurable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + δ))) :=
    (Continuous.rpow_const (continuous_const.add continuous_norm) fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖).ne').measurable
  simp_rw [lpConv_def]
  refine tendsto_integral_of_dominated_convergence (fun y : E ↦ |lpDilate ψ t (x - y) * f₀ y|)
    (fun k ↦ (integrable_lpConv_of_tail
      hψ.isLittlewoodPaleyKernel.stronglyMeasurable.aestronglyMeasurable
      (hf₀.indicator (measurableSet_ball.inter
        (measurableSet_le hf₀.norm measurable_const))).aestronglyMeasurable
      hψ.c1_pos.le hψ.abs_le
      (htail.mono (hm_pow.aemeasurable.mul (hf₀.indicator (measurableSet_ball.inter
        (measurableSet_le hf₀.norm measurable_const))).norm.aemeasurable).aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)),
            Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _))]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
          by_cases hy : y ∈ E_set k
          · simp only [E_set, Real.norm_eq_abs] at hy
            rw [Set.indicator_of_mem (by simpa [E_set] using hy)]
          · rw [Set.indicator_of_notMem (by simpa [E_set] using hy), abs_zero]
            exact abs_nonneg _))
        ht x).aestronglyMeasurable)
    hint_dom (fun k ↦ .of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hy : y ∈ E_set k
      · simp [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, abs_zero]; exact abs_nonneg _)
    (.of_forall fun y ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (dist y 0) ‖f₀ y‖)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hy_mem : y ∈ E_set k :=
    ⟨mem_ball.mpr (by linarith [le_max_left (dist y 0) ‖f₀ y‖]),
      by change ‖f₀ y‖ ≤ (k : ℝ) + 1; linarith [le_max_right (dist y 0) ‖f₀ y‖]⟩
  rw [Set.indicator_of_mem hy_mem]

private lemma exists_weighted_Lp_bound_lpSlice {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure E) p w)
    {ψ : E → ℝ} {δ γ : ℝ} (hψ : IsLittlewoodPaleyKernel ψ δ γ)
    (sqOp : E → (E → ℝ) → ℝ≥0∞)
    (hm_sqOp : ∀ g : E → ℝ, AEStronglyMeasurable g volume → Measurable (sqOp · g))
    (hliminf : ∀ {f₀ : E → ℝ}, Measurable f₀ →
      Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + δ)) * |f₀ y|) volume →
      let E_set : ℕ → Set E := fun k ↦ ball (0 : E) (k + 1) ∩ {x | ‖f₀ x‖ ≤ (k + 1 : ℝ)}
      ∀ x : E, sqOp x f₀ ≤ liminf (fun k ↦ sqOp x ((E_set k).indicator f₀)) atTop)
    (hzero_sub : [Subsingleton E] → ∀ (g : E → ℝ) (x : E), sqOp x g = 0)
    {T : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp G 2 (volume : Measure E)}
    {K : E → E → ℝ →L[ℝ] G} (hCZ : IsCalderonZygmundOperator T K)
    (hae_eq : ∀ g : Lp ℝ 2 (volume : Measure E), Integrable (g : E → ℝ) volume →
      ∀ᵐ x : E, ‖T g x‖ₑ = sqOp x g)
    (hcongr : ∀ {f₁ f₂ : E → ℝ}, f₁ =ᵐ[volume] f₂ → ∀ x : E, sqOp x f₁ = sqOp x f₂) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : E → ℝ}, AEStronglyMeasurable f volume →
      (∫⁻ x : E, sqOp x f ^ p * w x ∂volume) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨1, zero_lt_one, fun {f} _ ↦ ?_⟩
    simp [hzero_sub f, ENNReal.zero_rpow_of_pos hp0, inv_pos.mpr hp0]
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨C₀, S, hS_norm, hS_ae⟩ := hCZ.exists_weighted_strongTypeExtension hp hw
  let C : ℝ≥0 := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, fun {f} hf ↦ ?_⟩
  by_cases hflp : ∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume = ∞
  · rw [hflp, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0),
      ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hC_pos.ne')]
    exact le_top
  have hflp_lt : ∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume < ∞ := lt_top_iff_ne_top.mpr hflp
  let f₀ : E → ℝ := hf.mk f
  have hf₀_m : Measurable f₀ := hf.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[volume] f₀ := hf.ae_eq_mk
  have hf₀_lp : ∫⁻ x : E, ‖f₀ x‖ₑ ^ p * w x ∂volume = ∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume :=
    lintegral_congr_ae (hf₀_ae.mono fun x hx ↦ by dsimp [f₀]; rw [hx])
  have htail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + δ)) * |f₀ y|) volume :=
    hw.integrable_tail_of_memLp_withDensity hp hf₀_m.aestronglyMeasurable
      (hf₀_lp ▸ hflp_lt) hψ.delta_pos
  let ν : Measure E := (volume : Measure E).withDensity w
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hν_ac : ν ≪ volume := withDensity_absolutelyContinuous volume w
  have hvol_ac : volume ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [withDensity_apply _ hs, lintegral_congr_ae (ae_restrict_of_ae hw.1.ae_eq_mk),
      lintegral_eq_zero_iff hw.1.measurable_mk] at h0
    have h0' : ∀ᵐ x ∂volume.restrict s, hw.1.mk w x = 0 := h0
    rw [ae_restrict_iff' hs] at h0'
    refine measure_mono_null (t := {x | ¬ (0 < w x ∧ w x = hw.1.mk w x ∧
        (x ∈ s → hw.1.mk w x = 0))})
      (fun x hxs ⟨hpos, heq, hzero⟩ ↦ lt_irrefl (0 : ℝ≥0∞) (by rwa [heq, hzero hxs] at hpos)) ?_
    exact ae_iff.mp (by
      filter_upwards [hw.2.1, hw.1.ae_eq_mk, h0'] with x ⟨h1, _⟩ h2 h3; exact ⟨h1, h2, h3⟩)
  let E_set : ℕ → Set E := fun k ↦ ball (0 : E) (k + 1) ∩ {x | ‖f₀ x‖ ≤ (k + 1 : ℝ)}
  have hEm : ∀ k : ℕ, MeasurableSet (E_set k) := fun k ↦
    measurableSet_ball.inter (measurableSet_le hf₀_m.norm measurable_const)
  have hmem_ν : ∀ k : ℕ, MemLp ((E_set k).indicator f₀) q ν := fun k ↦ by
    rw [memLp_iff, eLpNorm_withDensity_eq_lintegral_mul' hp0 hw.1
      (hf₀_m.indicator (hEm k)).aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ((lintegral_mono fun x ↦ ?_).trans_lt
      (hf₀_lp ▸ hflp_lt)).ne
    by_cases hx : x ∈ E_set k <;> simp [hx, ENNReal.zero_rpow_of_pos hp0]
  have hmem_2 : ∀ k : ℕ, MemLp ((E_set k).indicator f₀) 2 volume := fun k ↦ by
    rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict (hEm k).nullMeasurableSet]
    exact (eLpNorm_le_of_ae_bound hf₀_m.aestronglyMeasurable.restrict
      ((ae_restrict_mem (hEm k)).mono fun _ hx ↦ hx.2)).trans_lt <| ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by
          rw [Measure.restrict_apply_univ]
          exact ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne))
        ENNReal.ofReal_lt_top
  have hmem_1 : ∀ k : ℕ, Integrable ((E_set k).indicator f₀) volume := fun k ↦
    IntegrableOn.integrable_indicator ((integrableOn_const
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
        (C := (k + 1 : ℝ))).mono' hf₀_m.aestronglyMeasurable.restrict
          ((ae_restrict_mem (hEm k)).mono fun _ hx ↦ hx.2)) (hEm k)
  have hfk_bd : ∀ k : ℕ,
      ∫⁻ x : E, sqOp x ((E_set k).indicator f₀) ^ p * w x ∂volume ≤
        (C : ℝ≥0∞) ^ p * ∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume := fun k ↦ by
    let gk : Lp ℝ 2 (volume : Measure E) := (hmem_2 k).toLp ((E_set k).indicator f₀)
    have hgk_ae : (gk : E → ℝ) =ᵐ[volume] (E_set k).indicator f₀ := (hmem_2 k).coeFn_toLp
    have hgk_1 : Integrable (gk : E → ℝ) volume := (hmem_1 k).congr hgk_ae.symm
    have hgk_ν : MemLp (gk : E → ℝ) q ν := (hmem_ν k).ae_eq (hν_ac.ae_eq hgk_ae.symm)
    have hS_bd : eLpNorm (S (hgk_ν.toLp gk)) q ν ≤
        (C : ℝ≥0∞) * eLpNorm (hgk_ν.toLp gk) q ν := by
      have hne1 : eLpNorm (S (hgk_ν.toLp gk)) q ν ≠ ∞ := (Lp.memLp _).eLpNorm_ne_top
      have hne2 : eLpNorm (hgk_ν.toLp gk) q ν ≠ ∞ := (Lp.memLp _).eLpNorm_ne_top
      rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2, ← Lp.norm_def, ← Lp.norm_def]
      refine (ENNReal.ofReal_le_ofReal ((S.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)))).trans ?_
      rw [ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_left _ _)) zero_le
    have heq_lhs : (∫⁻ x : E, sqOp x ((E_set k).indicator f₀) ^ p * w x ∂volume) ^ (1 / p) =
        eLpNorm (S (hgk_ν.toLp gk)) q ν := by
      have hae_s : ∀ᵐ x ∂volume, ‖(S (hgk_ν.toLp gk) : E → G) x‖ₑ =
          sqOp x ((E_set k).indicator f₀) := by
        filter_upwards [hvol_ac.ae_le (hS_ae gk hgk_ν), hae_eq gk hgk_1] with x h1 h2
        rw [h1, h2, hcongr hgk_ae x]
      have hmS : AEStronglyMeasurable (S (hgk_ν.toLp gk) : E → G) volume :=
        (Lp.aestronglyMeasurable (S (hgk_ν.toLp gk))).mono_ac hvol_ac
      have hrhs : eLpNorm (S (hgk_ν.toLp gk)) q ν =
          (∫⁻ x : E, ‖(S (hgk_ν.toLp gk) : E → G) x‖ₑ ^ p * w x ∂volume) ^ (1 / p) :=
        eLpNorm_withDensity_eq_lintegral_mul' hp0 hw.1 hmS
      rw [hrhs]
      congr 1
      exact lintegral_congr_ae (hae_s.mono fun x hx ↦ by dsimp only; rw [hx])
    have heq_rhs : eLpNorm (hgk_ν.toLp gk) q ν ≤
        (∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume) ^ (1 / p) := by
      rw [eLpNorm_congr_ae hgk_ν.coeFn_toLp, eLpNorm_congr_ae (hν_ac.ae_eq hgk_ae),
        eLpNorm_withDensity_eq_lintegral_mul' hp0 hw.1
          (hf₀_m.indicator (hEm k)).aestronglyMeasurable, ← hf₀_lp]
      refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by positivity)
      by_cases hx : x ∈ E_set k <;> simp [hx, ENNReal.zero_rpow_of_pos hp0]
    have hpow := ENNReal.rpow_le_rpow (heq_lhs.symm ▸ hS_bd.trans (mul_le_mul_right heq_rhs _))
      hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one] at hpow
  have hlim_ae : ∀ᵐ x : E, sqOp x f ^ p * w x ≤
      liminf (fun k ↦ sqOp x ((E_set k).indicator f₀) ^ p * w x) atTop := by
    filter_upwards [hw.2.1] with x ⟨_, hx_top⟩
    rw [hcongr hf₀_ae x]
    have h1 : sqOp x f₀ ^ p ≤ (liminf (fun k ↦ sqOp x ((E_set k).indicator f₀)) atTop) ^ p :=
      ENNReal.rpow_le_rpow (hliminf hf₀_m htail x) hp0.le
    have h2 : (liminf (fun k ↦ sqOp x ((E_set k).indicator f₀)) atTop) ^ p =
        liminf (fun k ↦ sqOp x ((E_set k).indicator f₀) ^ p) atTop :=
      (ENNReal.strictMono_rpow_of_pos hp0).monotone.map_liminf_of_continuousAt
        (f := fun z : ℝ≥0∞ ↦ z ^ p) _ ENNReal.continuous_rpow_const.continuousAt
    have h3 : liminf (fun k ↦ sqOp x ((E_set k).indicator f₀) ^ p) atTop * w x =
        liminf (fun k ↦ sqOp x ((E_set k).indicator f₀) ^ p * w x) atTop := by
      rw [mul_comm, ← ENNReal.liminf_const_mul_of_ne_top hx_top.ne]
      simp_rw [mul_comm (w x)]
    rw [h2] at h1
    exact (mul_le_mul_of_nonneg_right h1 zero_le).trans_eq h3
  have hm_k : ∀ k : ℕ, AEMeasurable (fun x : E ↦
      sqOp x ((E_set k).indicator f₀) ^ p * w x) volume := fun k ↦
    ((hm_sqOp _ (hf₀_m.indicator (hEm k)).aestronglyMeasurable).aemeasurable.pow_const p).mul hw.1
  have hint_bd : ∫⁻ x : E, sqOp x f ^ p * w x ∂volume ≤
      (C : ℝ≥0∞) ^ p * ∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume := by
    calc ∫⁻ x : E, sqOp x f ^ p * w x ∂volume
        ≤ ∫⁻ x : E, liminf (fun k ↦ sqOp x ((E_set k).indicator f₀) ^ p * w x) atTop ∂volume :=
          lintegral_mono_ae hlim_ae
      _ ≤ liminf (fun k ↦ ∫⁻ x : E, sqOp x ((E_set k).indicator f₀) ^ p * w x ∂volume) atTop :=
          lintegral_liminf_le' hm_k
      _ ≤ liminf (fun _ : ℕ ↦ (C : ℝ≥0∞) ^ p * ∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume) atTop :=
          liminf_le_liminf (.of_forall hfk_bd)
      _ = (C : ℝ≥0∞) ^ p * ∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume := liminf_const _
  calc (∫⁻ x : E, sqOp x f ^ p * w x ∂volume) ^ (1 / p)
      ≤ ((C : ℝ≥0∞) ^ p * ∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint_bd (by positivity)
    _ = (C : ℝ≥0∞) * (∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **Weighted $L^p(w)$ boundedness of `lpGFunction`** (`1 < p < ∞`, $w \in A_p(E)$). -/
theorem IsLittlewoodPaleyKernel.exists_weighted_Lp_bound_lpGFunction {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure E) p w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : E → ℝ}, AEStronglyMeasurable f volume →
      (∫⁻ x : E, lpGFunction ψ f x ^ p * w x ∂volume) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume) ^ (1 / p) := by
  obtain ⟨C₁, C₂, hwψ⟩ := isLittlewoodPaleyKernel_iff.mp hψ
  refine exists_weighted_Lp_bound_lpSlice hp hw hψ (fun x g ↦ lpGFunction ψ g x)
    (fun g hg ↦ by
      have hm : Measurable fun x : E ↦
          (∫⁻ t : ℝ, ENNReal.ofReal ((lpConv ψ g t x) ^ 2) ∂posMulHaar) ^ (1 / 2 : ℝ) :=
        ((((stronglyMeasurable_lpConv hψ.stronglyMeasurable.aestronglyMeasurable
          hg).measurable.pow_const 2).ennreal_ofReal).lintegral_prod_left'
            (μ := posMulHaar)).pow_const (1 / 2 : ℝ)
      have heq : (fun x : E ↦ lpGFunction ψ g x) = fun x : E ↦
          (∫⁻ t : ℝ, ENNReal.ofReal ((lpConv ψ g t x) ^ 2) ∂posMulHaar) ^ (1 / 2 : ℝ) :=
        funext fun x ↦ by rw [lpGFunction_def, eLpGFunctionSq_def]
      exact heq ▸ hm)
    (fun {f₀} hf₀ htail x ↦ ?_)
    (fun g x ↦ by
      simp [lpGFunction_def, eLpGFunctionSq_def, lpConv_def, lpDilate_def,
        eq_zero_of_subsingleton' hψ.integral_eq_zero])
    hψ.isCalderonZygmundOperator_lpGOperator
    (fun g hg1 ↦ hψ.ae_enorm_lpGOperator_eq_lpGFunction hg1)
    (fun {f₁ f₂} hfeq x ↦ by
      simp only [lpGFunction_def, eLpGFunctionSq_def, lpConv_def]
      congr 2; ext t; congr 1; congr 1
      exact integral_congr_ae (hfeq.mono fun y hy ↦ by dsimp only; rw [hy]))
  let E_set : ℕ → Set E := fun k ↦ ball (0 : E) (k + 1) ∩ {x | ‖f₀ x‖ ≤ (k + 1 : ℝ)}
  have hconv := tendsto_lpConv_of_truncation hwψ hf₀ htail
  have hae_lim : ∀ᵐ t ∂posMulHaar,
      ENNReal.ofReal ((lpConv ψ f₀ t x) ^ 2) =
        liminf (fun k ↦ ENNReal.ofReal ((lpConv ψ ((E_set k).indicator f₀) t x) ^ 2)) atTop :=
    ae_pos_posMulHaar.mono fun t ht ↦ ((Tendsto.liminf_eq (by
      exact ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp
        (hconv t x ht)))).symm)
  have hm_sq : ∀ k : ℕ, AEMeasurable (fun t : ℝ ↦
      ENNReal.ofReal ((lpConv ψ ((E_set k).indicator f₀) t x) ^ 2)) posMulHaar := fun k ↦
    (((stronglyMeasurable_lpConv hψ.stronglyMeasurable.aestronglyMeasurable
      (hf₀.indicator (measurableSet_ball.inter
        (measurableSet_le hf₀.norm measurable_const))).aestronglyMeasurable).measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const 2).ennreal_ofReal.aemeasurable
  have hsq_le : eLpGFunctionSq ψ f₀ x ≤
      liminf (fun k ↦ eLpGFunctionSq ψ ((E_set k).indicator f₀) x) atTop := by
    simp_rw [eLpGFunctionSq_def]
    rw [lintegral_congr_ae hae_lim]
    exact lintegral_liminf_le' hm_sq
  have hrpow := ENNReal.rpow_le_rpow hsq_le (by positivity : (0 : ℝ) ≤ 1 / 2)
  have hmono : Monotone fun z : ℝ≥0∞ ↦ z ^ (1 / 2 : ℝ) :=
    (ENNReal.strictMono_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)).monotone
  rw [hmono.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt] at hrpow
  simpa only [lpGFunction_def, Function.comp_def] using hrpow

/-- **Weighted $L^p(w)$ boundedness of `lpLusinArea`** (`1 < p < ∞`, $w \in A_p(E)$). -/
theorem IsLittlewoodPaleyKernel.exists_weighted_Lp_bound_lpLusinArea {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure E) p w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : E → ℝ}, AEStronglyMeasurable f volume →
      (∫⁻ x : E, lpLusinArea ψ f x ^ p * w x ∂volume) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ x : E, ‖f x‖ₑ ^ p * w x ∂volume) ^ (1 / p) := by
  obtain ⟨C₁, C₂, hwψ⟩ := isLittlewoodPaleyKernel_iff.mp hψ
  refine exists_weighted_Lp_bound_lpSlice hp hw hψ (fun x g ↦ lpLusinArea ψ g x)
    (fun g hg ↦ by
      have hm : Measurable fun x : E ↦
          (∫⁻ q : E × ℝ, ENNReal.ofReal ((lpConv ψ g q.2 (x + q.1)) ^ 2)
            ∂lusinConeMeasure E) ^ (1 / 2 : ℝ) :=
        ((((stronglyMeasurable_lpConv hψ.stronglyMeasurable.aestronglyMeasurable
          hg).measurable.comp ((measurable_snd.comp measurable_snd).prodMk
            (measurable_fst.add (measurable_fst.comp measurable_snd)))).pow_const
              2).ennreal_ofReal.lintegral_prod_right' (ν := lusinConeMeasure E)).pow_const _
      have heq : (fun x : E ↦ lpLusinArea ψ g x) = fun x : E ↦
          (∫⁻ q : E × ℝ, ENNReal.ofReal ((lpConv ψ g q.2 (x + q.1)) ^ 2)
            ∂lusinConeMeasure E) ^ (1 / 2 : ℝ) :=
        funext fun x ↦ by rw [lpLusinArea_def, eLpLusinAreaSq_def]
      exact heq ▸ hm)
    (fun {f₀} hf₀ htail x ↦ ?_)
    (fun g x ↦ by
      simp [lpLusinArea_def, eLpLusinAreaSq_def, lpConv_def, lpDilate_def,
        eq_zero_of_subsingleton' hψ.integral_eq_zero])
    hψ.isCalderonZygmundOperator_lpSOperator
    (fun g hg1 ↦ hψ.ae_enorm_lpSOperator_eq_lpLusinArea hg1)
    (fun {f₁ f₂} hfeq x ↦ by
      simp only [lpLusinArea_def, eLpLusinAreaSq_def, lpConv_def]
      congr 2; ext q; congr 1; congr 1
      exact integral_congr_ae (hfeq.mono fun y hy ↦ by dsimp only; rw [hy]))
  let E_set : ℕ → Set E := fun k ↦ ball (0 : E) (k + 1) ∩ {x | ‖f₀ x‖ ≤ (k + 1 : ℝ)}
  have hconv := tendsto_lpConv_of_truncation hwψ hf₀ htail
  have hae_lim : ∀ᵐ q ∂lusinConeMeasure E,
      ENNReal.ofReal ((lpConv ψ f₀ q.2 (x + q.1)) ^ 2) =
        liminf (fun k ↦ ENNReal.ofReal ((lpConv ψ ((E_set k).indicator f₀) q.2 (x + q.1)) ^ 2))
          atTop :=
    (ae_mem_lusinConeMeasure E).mono fun q hq ↦ ((Tendsto.liminf_eq (by
      exact ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp
        (hconv q.2 (x + q.1) hq.2)))).symm)
  have hm_sq : ∀ k : ℕ, AEMeasurable (fun q : E × ℝ ↦
      ENNReal.ofReal ((lpConv ψ ((E_set k).indicator f₀) q.2 (x + q.1)) ^ 2))
        (lusinConeMeasure E) := fun k ↦
    (((stronglyMeasurable_lpConv hψ.stronglyMeasurable.aestronglyMeasurable
      (hf₀.indicator (measurableSet_ball.inter
        (measurableSet_le hf₀.norm measurable_const))).aestronglyMeasurable).measurable.comp
        (measurable_snd.prodMk (measurable_const.add measurable_fst))).pow_const
          2).ennreal_ofReal.aemeasurable
  have hsq_le : eLpLusinAreaSq ψ f₀ x ≤
      liminf (fun k ↦ eLpLusinAreaSq ψ ((E_set k).indicator f₀) x) atTop := by
    simp_rw [eLpLusinAreaSq_def]
    rw [lintegral_congr_ae hae_lim]
    exact lintegral_liminf_le' hm_sq
  have hrpow := ENNReal.rpow_le_rpow hsq_le (by positivity : (0 : ℝ) ≤ 1 / 2)
  have hmono : Monotone fun z : ℝ≥0∞ ↦ z ^ (1 / 2 : ℝ) :=
    (ENNReal.strictMono_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)).monotone
  rw [hmono.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt] at hrpow
  simpa only [lpLusinArea_def, Function.comp_def] using hrpow

end WeightedLpBounds

section SteinWeightedL2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurable_lpSteinDilateArea_sq {ψ f : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) (hf : AEStronglyMeasurable f volume) (R : ℝ) :
    Measurable fun x : E ↦ lpSteinDilateArea ψ f R x ^ (2 : ℝ) := by
  have hm_lp := stronglyMeasurable_lpConv hψ.stronglyMeasurable.aestronglyMeasurable hf
  have hm_y : Measurable fun p : ℝ × E ↦ ENNReal.ofReal ((lpConv ψ f p.1 p.2) ^ 2) :=
    (hm_lp.measurable.pow_const 2).ennreal_ofReal
  have hm_ball : Measurable fun q : (E × ℝ) × E ↦
      if dist q.2 q.1.1 < R * q.1.2 then ENNReal.ofReal ((lpConv ψ f q.1.2 q.2) ^ 2) else 0 :=
    Measurable.ite (measurableSet_lt (continuous_snd.dist (continuous_fst.comp
      continuous_fst)).measurable (measurable_const.mul (measurable_snd.comp measurable_fst)))
      (hm_y.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have hm_inner : Measurable fun p : E × ℝ ↦
      (∫⁻ y in ball p.1 (R * p.2), ENNReal.ofReal ((lpConv ψ f p.2 y) ^ 2) ∂volume) *
        ENNReal.ofReal (p.2 ^ (-((finrank ℝ E : ℝ) + 1))) := by
    have h1 := hm_ball.lintegral_prod_right' (ν := (volume : Measure E))
    simp_rw [← lintegral_indicator measurableSet_ball, Set.indicator, mem_ball] at h1 ⊢
    exact h1.mul ((measurable_snd.pow_const _).ennreal_ofReal)
  have hm_outer : Measurable fun x : E ↦ ∫⁻ t in Set.Ioi (0 : ℝ),
      (∫⁻ y in ball x (R * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
        ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume :=
    hm_inner.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
  refine fun s hs ↦ ?_
  have heq : (fun x : E ↦ lpSteinDilateArea ψ f R x ^ (2 : ℝ)) = fun x : E ↦
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y in ball x (R * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume := funext fun x ↦ by
    rw [lpSteinDilateArea_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one]
  rw [heq]; exact hm_outer hs

/-- **Weighted $L^2(w)$ bound for the dilated Lusin area operator `lpSteinDilateArea`**:
for `w ∈ A_2(E)` and `1 ≤ R`,
`(∫_E S_R(f)(x)² w(x) dx)^{1/2} ≤ R^n C (∫_E |f(x)|² w(x) dx)^{1/2}`,
where `C > 0` depends only on `E`, `ψ`, and `w`, not on `R` or `f`. -/
theorem IsLittlewoodPaleyKernel.exists_weighted_L2_bound_lpSteinDilateArea {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure E) 2 w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ {f : E → ℝ}, AEStronglyMeasurable f volume →
      (∫⁻ x : E, lpSteinDilateArea ψ f R x ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (R ^ finrank ℝ E) * (C : ℝ≥0∞) *
          (∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨1, zero_lt_one, fun {R} _ {f} _ ↦ ?_⟩
    simp [lpSteinDilateArea_def, lpConv_def, lpDilate_def,
      eq_zero_of_subsingleton' hψ.integral_eq_zero, ENNReal.zero_rpow_of_pos]
  obtain ⟨C_S, hC_S0, hC_S⟩ :=
    hψ.exists_weighted_Lp_bound_lpLusinArea (by norm_num : (1 : ℝ) < 2) hw
  let κ : ℝ≥0 := (muckenhouptConst (volume : Measure E) 2 w).toNNReal
  have hκ_eq : muckenhouptConst (volume : Measure E) 2 w = (κ : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal hw.2.2.ne).symm
  let C : ℝ≥0 := max (Real.toNNReal (Real.sqrt (κ : ℝ))) 1 * C_S
  have hC_pos : 0 < C := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hC_S0
  refine ⟨C, hC_pos, fun {R} hR {f} hf ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let w₀ : E → ℝ≥0∞ := hw.1.mk w
  have hw₀_m : Measurable w₀ := hw.1.measurable_mk
  have hw₀_ae : w =ᵐ[volume] w₀ := hw.1.ae_eq_mk
  have hwd_eq : ∀ s : Set E, MeasurableSet s →
      ((volume : Measure E).withDensity w₀) s = ((volume : Measure E).withDensity w) s :=
    fun s hs ↦ by
      rw [withDensity_apply _ hs, withDensity_apply _ hs]
      exact lintegral_congr_ae (ae_restrict_of_ae hw₀_ae.symm)
  have hm_lp := stronglyMeasurable_lpConv hψ.stronglyMeasurable.aestronglyMeasurable hf
  have hm_y : Measurable fun p : ℝ × E ↦ ENNReal.ofReal ((lpConv ψ f p.1 p.2) ^ 2) :=
    (hm_lp.measurable.pow_const 2).ennreal_ofReal
  have hswap_gen : ∀ {ρ : ℝ} {x_weight : E → ℝ≥0∞}, Measurable x_weight → 0 < ρ →
      ∫⁻ x : E, (∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y in ball x (ρ * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1))) ∂volume) * x_weight x ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) *
          ((volume : Measure E).withDensity x_weight) (ball y (ρ * t)) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1))) ∂volume := fun {ρ} {x_weight} hxw_m _ ↦ by
    have hm_ball : Measurable fun q : (E × ℝ) × E ↦
        if dist q.2 q.1.1 < ρ * q.1.2 then ENNReal.ofReal ((lpConv ψ f q.1.2 q.2) ^ 2) else 0 :=
      Measurable.ite (measurableSet_lt (continuous_snd.dist (continuous_fst.comp
        continuous_fst)).measurable (measurable_const.mul (measurable_snd.comp measurable_fst)))
        (hm_y.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) measurable_const
    have hm_inner : Measurable fun p : E × ℝ ↦
        (∫⁻ y in ball p.1 (ρ * p.2), ENNReal.ofReal ((lpConv ψ f p.2 y) ^ 2) ∂volume) *
          ENNReal.ofReal (p.2 ^ (-(n + 1))) := by
      have h1 := hm_ball.lintegral_prod_right' (ν := (volume : Measure E))
      simp_rw [← lintegral_indicator measurableSet_ball, Set.indicator, mem_ball] at h1 ⊢
      exact h1.mul ((measurable_snd.pow_const _).ennreal_ofReal)
    have hpull_x : ∀ x : E, (∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y in ball x (ρ * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1))) ∂volume) * x_weight x =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ((∫⁻ y in ball x (ρ * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
            x_weight x) * ENNReal.ofReal (t ^ (-(n + 1))) ∂volume := fun x ↦ by
      have ht_m : Measurable fun t : ℝ ↦
          (∫⁻ y in ball x (ρ * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
            ENNReal.ofReal (t ^ (-(n + 1))) :=
        hm_inner.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_mul_const'' (x_weight x) ht_m.aemeasurable]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_right_comm _ _ _
    simp_rw [hpull_x]
    have hm_xt : AEMeasurable (fun p : E × ℝ ↦
        ((∫⁻ y in ball p.1 (ρ * p.2), ENNReal.ofReal ((lpConv ψ f p.2 y) ^ 2) ∂volume) *
          x_weight p.1) * ENNReal.ofReal (p.2 ^ (-(n + 1))))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have h1 := hm_ball.lintegral_prod_right' (ν := (volume : Measure E))
      simp_rw [← lintegral_indicator measurableSet_ball, Set.indicator, mem_ball] at h1 ⊢
      exact ((h1.mul (hxw_m.comp measurable_fst)).mul
        ((measurable_snd.pow_const _).ennreal_ofReal)).aemeasurable
    rw [lintegral_lintegral_swap hm_xt]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hm_xy_fn : Measurable fun p : E × E ↦
        (if dist p.2 p.1 < ρ * t then ENNReal.ofReal ((lpConv ψ f t p.2) ^ 2) else 0) *
          x_weight p.1 :=
      (hm_ball.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).mul
        (hxw_m.comp measurable_fst)
    have hslice_m : Measurable fun x : E ↦
        ∫⁻ y in ball x (ρ * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume := by
      have h1 : Measurable fun x : E ↦ ∫⁻ y : E,
          (if dist y x < ρ * t then ENNReal.ofReal ((lpConv ψ f t y) ^ 2) else 0) ∂volume :=
        (hm_ball.comp ((measurable_fst.prodMk (measurable_const (a := t))).prodMk
          measurable_snd)).lintegral_prod_right' (ν := (volume : Measure E))
      simpa [← lintegral_indicator measurableSet_ball, Set.indicator, mem_ball] using h1
    have hmul_m : Measurable fun x : E ↦
        (∫⁻ y in ball x (ρ * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) * x_weight x :=
      hslice_m.mul hxw_m
    rw [lintegral_mul_const'' (ENNReal.ofReal (t ^ (-(n + 1)))) hmul_m.aemeasurable]
    congr 1
    have h_inner_x : ∀ x : E,
        (∫⁻ y in ball x (ρ * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) * x_weight x =
          ∫⁻ y : E, (if dist y x < ρ * t then ENNReal.ofReal ((lpConv ψ f t y) ^ 2) else 0) *
            x_weight x ∂volume := fun x ↦ by
      have hm_ind : Measurable fun y : E ↦
          (ball x (ρ * t)).indicator (fun z ↦ ENNReal.ofReal ((lpConv ψ f t z) ^ 2)) y :=
        (hm_y.comp (measurable_const.prodMk measurable_id)).indicator measurableSet_ball
      rw [← lintegral_indicator measurableSet_ball,
        ← lintegral_mul_const'' (x_weight x) hm_ind.aemeasurable]
      exact lintegral_congr fun y ↦ by
        by_cases hy : y ∈ ball x (ρ * t)
        · simp [hy, mem_ball.mp hy]
        · simp [hy, mem_ball.not.mp hy]
    simp_rw [h_inner_x]
    rw [lintegral_lintegral_swap hm_xy_fn.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    rw [withDensity_apply _ measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_const_mul'' _ (hxw_m.indicator measurableSet_ball).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxy : x ∈ ball y (ρ * t)
    · have hyx : dist y x < ρ * t := by simpa [mem_ball, dist_comm] using hxy
      simp [hxy, hyx]
    · have hyx : ¬ dist y x < ρ * t := by simpa [mem_ball, dist_comm] using hxy
      simp [hxy, hyx]
  have hL_eq : ∫⁻ x : E, lpSteinDilateArea ψ f R x ^ (2 : ℝ) * w x ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) *
          ((volume : Measure E).withDensity w) (ball y (R * t)) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1))) ∂volume := by
    have hcongr_w : ∫⁻ x : E, lpSteinDilateArea ψ f R x ^ (2 : ℝ) * w x ∂volume =
        ∫⁻ x : E, lpSteinDilateArea ψ f R x ^ (2 : ℝ) * w₀ x ∂volume :=
      lintegral_congr_ae (hw₀_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr_w]
    simp_rw [fun x ↦ show lpSteinDilateArea ψ f R x ^ (2 : ℝ) = ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y in ball x (R * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1))) ∂volume from by
      rw [lpSteinDilateArea_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
        ENNReal.rpow_one]]
    rw [hswap_gen hw₀_m hR0]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg (· * _) ?_
    exact lintegral_congr fun y ↦ congrArg _ (hwd_eq _ measurableSet_ball)
  have hR_eq : ∫⁻ x : E, lpLusinArea ψ f x ^ (2 : ℝ) * w x ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) *
          ((volume : Measure E).withDensity w) (ball y t) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1))) ∂volume := by
    have hcongr_w : ∫⁻ x : E, lpLusinArea ψ f x ^ (2 : ℝ) * w x ∂volume =
        ∫⁻ x : E, lpLusinArea ψ f x ^ (2 : ℝ) * w₀ x ∂volume :=
      lintegral_congr_ae (hw₀_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr_w]
    simp_rw [fun x ↦ show lpLusinArea ψ f x ^ (2 : ℝ) = ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y in ball x (1 * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1))) ∂volume from by
      rw [lpLusinArea_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
        ENNReal.rpow_one, eLpLusinAreaSq_eq_lintegral_ball
          hψ.stronglyMeasurable.aestronglyMeasurable hf]
      simp only [one_mul]; rfl]
    rw [hswap_gen hw₀_m one_pos]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg (· * _) ?_
    simp only [one_mul]
    exact lintegral_congr fun y ↦ congrArg _ (hwd_eq _ measurableSet_ball)
  have hsq_le : ∫⁻ x : E, lpSteinDilateArea ψ f R x ^ (2 : ℝ) * w x ∂volume ≤
      ENNReal.ofReal (R ^ (2 * n)) * κ *
        ∫⁻ x : E, lpLusinArea ψ f x ^ (2 : ℝ) * w x ∂volume := by
    rw [hL_eq, hR_eq, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.coe_ne_top)]
    refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht ↦ ?_)
    have hball_bd : ∀ y : E,
        ((volume : Measure E).withDensity w) (ball y (R * t)) ≤
          ENNReal.ofReal (R ^ (2 * n)) * κ *
            ((volume : Measure E).withDensity w) (ball y t) := fun y ↦ by
      simpa only [n, hκ_eq] using
        hw.withDensity_ball_scale_le (by norm_num : (1 : ℝ) < 2) y hR ht
    calc (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) *
          ((volume : Measure E).withDensity w) (ball y (R * t)) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1)))
        ≤ (∫⁻ y : E, ENNReal.ofReal (R ^ (2 * n)) * κ *
            (ENNReal.ofReal ((lpConv ψ f t y) ^ 2) *
              ((volume : Measure E).withDensity w) (ball y t)) ∂volume) *
            ENNReal.ofReal (t ^ (-(n + 1))) := by
          refine mul_le_mul_of_nonneg_right (lintegral_mono fun y ↦ ?_) zero_le
          exact (mul_le_mul_of_nonneg_left (hball_bd y) zero_le).trans_eq (mul_left_comm _ _ _)
      _ = ENNReal.ofReal (R ^ (2 * n)) * κ *
            ((∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) *
              ((volume : Measure E).withDensity w) (ball y t) ∂volume) *
              ENNReal.ofReal (t ^ (-(n + 1)))) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.coe_ne_top), mul_assoc]
  have hrpow := ENNReal.rpow_le_rpow hsq_le (by positivity : (0 : ℝ) ≤ 1 / 2)
  have hS_f := hC_S hf
  rw [one_div] at hS_f
  have hr_pow :
      (ENNReal.ofReal (R ^ (2 * n))) ^ (1 / 2 : ℝ) = ENNReal.ofReal (R ^ finrank ℝ E) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR0.le _) (by positivity),
      ← Real.rpow_mul hR0.le, show 2 * n * (1 / 2 : ℝ) = n by ring, Real.rpow_natCast]
  have hκ_pow : (κ : ℝ≥0∞) ^ (1 / 2 : ℝ) = (Real.toNNReal (Real.sqrt (κ : ℝ)) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := κ),
      ENNReal.ofReal_rpow_of_nonneg κ.coe_nonneg (by positivity), ← Real.sqrt_eq_rpow]
    exact (ENNReal.ofReal_coe_nnreal (p := Real.toNNReal (Real.sqrt (κ : ℝ)))).symm.trans
      (congrArg ENNReal.ofReal (Real.coe_toNNReal (Real.sqrt (κ : ℝ)) (Real.sqrt_nonneg _))) |>.symm
  calc (∫⁻ x : E, lpSteinDilateArea ψ f R x ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (R ^ (2 * n)) * κ *
          ∫⁻ x : E, lpLusinArea ψ f x ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ) := hrpow
    _ = ENNReal.ofReal (R ^ finrank ℝ E) *
          (Real.toNNReal (Real.sqrt (κ : ℝ)) : ℝ≥0∞) *
          (∫⁻ x : E, lpLusinArea ψ f x ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hr_pow, hκ_pow]
    _ ≤ ENNReal.ofReal (R ^ finrank ℝ E) *
          ((max (Real.toNNReal (Real.sqrt (κ : ℝ))) 1 : ℝ≥0) : ℝ≥0∞) *
          ((C_S : ℝ≥0∞) * (∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul' (mul_le_mul_of_nonneg_left
          (ENNReal.coe_le_coe.mpr (le_max_left _ _)) zero_le) (by simpa only [one_div] using hS_f)
    _ = ENNReal.ofReal (R ^ finrank ℝ E) * (C : ℝ≥0∞) *
          (∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ) := by
        rw [show (C : ℝ≥0∞) =
          ((max (Real.toNNReal (Real.sqrt (κ : ℝ))) 1 : ℝ≥0) : ℝ≥0∞) * (C_S : ℝ≥0∞) from
            ENNReal.coe_mul _ _]
        ring

/-- **Weighted $L^2(w)$ boundedness of Stein's $g_\lambda^*$ function**: for `w ∈ A_2(E)` and
`2 < lam`, `‖g_λ^*(f)‖_{L^2(w)} ≤ C ‖f‖_{L^2(w)}`. -/
theorem IsLittlewoodPaleyKernel.exists_weighted_L2_bound_lpSteinFunction {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure E) 2 w) {lam : ℝ} (hlam : 2 < lam) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : E → ℝ}, AEStronglyMeasurable f volume →
      (∫⁻ x : E, lpSteinFunction ψ f lam x ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ) ≤
        (C : ℝ≥0∞) * (∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨1, zero_lt_one, fun {f} _ ↦ ?_⟩
    simp [lpSteinFunction_def, eLpSteinFunctionSq_def, lpConv_def, lpDilate_def,
      eq_zero_of_subsingleton' hψ.integral_eq_zero, ENNReal.zero_rpow_of_pos]
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr Module.finrank_pos
  have hlam0 : 0 < lam := zero_lt_two.trans hlam
  obtain ⟨C_S, hC_S0, hC_S⟩ := hψ.exists_weighted_L2_bound_lpSteinDilateArea hw
  let q : ℝ := (2 : ℝ) ^ ((2 - lam) * n)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  let G : ℝ := (2 : ℝ) ^ (lam * n) * (1 - q)⁻¹
  have hG_pos : 0 < G := mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hq1))
  let C : ℝ≥0 := Real.toNNReal (Real.sqrt G) * C_S
  have hC_pos : 0 < C := mul_pos (Real.toNNReal_pos.mpr (Real.sqrt_pos.mpr hG_pos)) hC_S0
  refine ⟨C, hC_pos, fun {f} hf ↦ ?_⟩
  have hm_lp := stronglyMeasurable_lpConv hψ.stronglyMeasurable.aestronglyMeasurable hf
  have hm_y : Measurable fun p : ℝ × E ↦ ENNReal.ofReal ((lpConv ψ f p.1 p.2) ^ 2) :=
    (hm_lp.measurable.pow_const 2).ennreal_ofReal
  let c_k : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (lam * n) * ((2 : ℝ) ^ (-(lam * n))) ^ k)
  have hpt_sq : ∀ x : E, lpSteinFunction ψ f lam x ^ (2 : ℝ) ≤
      ∑' k : ℕ, c_k k * lpSteinDilateArea ψ f ((2 : ℝ) ^ k) x ^ (2 : ℝ) := fun x ↦ by
    rw [lpSteinFunction_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one, eLpSteinFunctionSq_def]
    let A : ℕ → ℝ → Set E := fun k t ↦
      if k = 0 then ball x t else ball x ((2 : ℝ) ^ k * t) \ ball x ((2 : ℝ) ^ (k - 1) * t)
    have ht_slice : ∀ t : ℝ, 0 < t →
        ∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 *
          (t / (t + ‖x - y‖)) ^ (lam * n)) ∂volume ≤
        ∑' k : ℕ, c_k k * ∫⁻ y in ball x ((2 : ℝ) ^ k * t),
          ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume := fun t ht ↦ by
      have huniv : (univ : Set E) = ⋃ k : ℕ, A k t := by
        ext y
        simp only [mem_univ, true_iff, mem_iUnion]
        by_cases hy : dist y x < t
        · exact ⟨0, by simp [A, hy]⟩
        · classical
          have hex := pow_unbounded_of_one_lt (dist y x / t) one_lt_two
          have hm0 : 0 < Nat.find hex := by
            by_contra h0; simp only [not_lt, Nat.le_zero] at h0
            have hlt := Nat.find_spec hex
            rw [h0, pow_zero, div_lt_one ht] at hlt
            exact hy hlt
          refine ⟨Nat.find hex, ?_⟩
          simp only [A, hm0.ne', ↓reduceIte, Set.mem_sdiff, mem_ball, not_lt]
          refine ⟨(div_lt_iff₀ ht).mp (Nat.find_spec hex), ?_⟩
          exact (le_div_iff₀ ht).mp (le_of_not_gt (Nat.find_min hex (Nat.sub_lt hm0 zero_lt_one)))
      have hAk_bd : ∀ k : ℕ, ∫⁻ y in A k t, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 *
            (t / (t + ‖x - y‖)) ^ (lam * n)) ∂volume ≤
          c_k k * ∫⁻ y in ball x ((2 : ℝ) ^ k * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume :=
        fun k ↦ by
        have hsub : A k t ⊆ ball x ((2 : ℝ) ^ k * t) := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp [A]
          · simp [A, hk0, Set.sdiff_subset]
        have hkern : ∀ y ∈ A k t,
            (t / (t + ‖x - y‖)) ^ (lam * n) ≤ (2 : ℝ) ^ (lam * n) * ((2 : ℝ) ^ (-(lam * n))) ^ k :=
          fun y hy ↦ by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp only [pow_zero, mul_one]
            exact (Real.rpow_le_one (div_nonneg ht.le (by positivity))
              (div_le_one_of_le₀ (by linarith [norm_nonneg (x - y)]) (by positivity))
              (by positivity)).trans (Real.one_le_rpow one_le_two (by positivity))
          · have hy_lo : (2 : ℝ) ^ (k - 1) * t ≤ ‖x - y‖ := by
              have hy' : ¬ dist y x < (2 : ℝ) ^ (k - 1) * t := by
                simp only [A, hk0, ↓reduceIte, Set.mem_sdiff, mem_ball, not_lt] at hy
                exact not_lt.mpr hy.2
              rw [← dist_eq_norm, dist_comm]
              exact not_lt.mp hy'
            have hdiv : t / (t + ‖x - y‖) ≤ (2 : ℝ) ^ (-(k - 1 : ℝ)) := by
              have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) * t := by positivity
              calc t / (t + ‖x - y‖) ≤ t / ((2 : ℝ) ^ (k - 1) * t) :=
                    div_le_div_of_nonneg_left ht.le hpos (by linarith)
                _ = ((2 : ℝ) ^ (k - 1))⁻¹ := by field_simp [ht.ne']
                _ = (2 : ℝ) ^ (-(k - 1 : ℝ)) := by
                    rw [← Real.rpow_natCast (2 : ℝ) (k - 1), ← Real.rpow_neg zero_le_two,
                      Nat.cast_sub (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)), Nat.cast_one]
            calc (t / (t + ‖x - y‖)) ^ (lam * n)
                ≤ ((2 : ℝ) ^ (-(k - 1 : ℝ))) ^ (lam * n) :=
                  Real.rpow_le_rpow (div_nonneg ht.le (by positivity)) hdiv (by positivity)
              _ = (2 : ℝ) ^ (lam * n) * ((2 : ℝ) ^ (-(lam * n))) ^ k := by
                  rw [← Real.rpow_mul zero_le_two,
                    show -(k - 1 : ℝ) * (lam * n) = lam * n + -((k : ℝ) * (lam * n)) by ring,
                    Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-(lam * n))) k,
                    ← Real.rpow_mul zero_le_two]; congr 2; ring
        have hAm : MeasurableSet (A k t) := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp [A, measurableSet_ball]
          · simp [A, hk0, measurableSet_ball.diff measurableSet_ball]
        calc ∫⁻ y in A k t, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 *
              (t / (t + ‖x - y‖)) ^ (lam * n)) ∂volume
            ≤ ∫⁻ y in A k t, c_k k * ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume := by
              refine setLIntegral_mono' hAm fun y hy ↦ ?_
              rw [mul_comm (c_k k), ← ENNReal.ofReal_mul (sq_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hkern y hy) (sq_nonneg _))
          _ = c_k k * ∫⁻ y in A k t, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ c_k k * ∫⁻ y in ball x ((2 : ℝ) ^ k * t),
                ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume :=
              mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le
      calc ∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 * (t / (t + ‖x - y‖)) ^ (lam * n)) ∂volume
          = ∫⁻ y in ⋃ k : ℕ, A k t,
              ENNReal.ofReal ((lpConv ψ f t y) ^ 2 * (t / (t + ‖x - y‖)) ^ (lam * n)) ∂volume := by
            rw [← huniv, setLIntegral_univ]
        _ ≤ ∑' k : ℕ, ∫⁻ y in A k t,
              ENNReal.ofReal ((lpConv ψ f t y) ^ 2 * (t / (t + ‖x - y‖)) ^ (lam * n)) ∂volume :=
            lintegral_iUnion_le _ _
        _ ≤ ∑' k : ℕ, c_k k * ∫⁻ y in ball x ((2 : ℝ) ^ k * t),
              ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume := tsum_le_tsum hAk_bd
    have hm_ball : ∀ k : ℕ, AEMeasurable (fun t : ℝ ↦
        (c_k k * ∫⁻ y in ball x ((2 : ℝ) ^ k * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1)))) (volume.restrict (Set.Ioi (0 : ℝ))) := fun k ↦ by
      have hm_b : Measurable fun p : ℝ × E ↦
          if dist p.2 x < (2 : ℝ) ^ k * p.1 then ENNReal.ofReal ((lpConv ψ f p.1 p.2) ^ 2) else 0 :=
        Measurable.ite (measurableSet_lt (continuous_snd.dist continuous_const).measurable
          (measurable_const.mul measurable_fst)) hm_y measurable_const
      have h1 := hm_b.lintegral_prod_right' (ν := (volume : Measure E))
      simp_rw [← lintegral_indicator measurableSet_ball, Set.indicator, mem_ball] at h1 ⊢
      exact ((h1.const_mul (c_k k)).mul ((measurable_id.pow_const _).ennreal_ofReal)).aemeasurable
    calc ∫⁻ t in Set.Ioi (0 : ℝ),
          (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 * (t / (t + ‖x - y‖)) ^ (lam * n))) *
            ENNReal.ofReal (t ^ (-(n + 1))) ∂volume
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ∑' k : ℕ,
            (c_k k * ∫⁻ y in ball x ((2 : ℝ) ^ k * t),
              ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
              ENNReal.ofReal (t ^ (-(n + 1))) ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht ↦ ?_)
          rw [ENNReal.tsum_mul_right]
          exact mul_le_mul_of_nonneg_right (ht_slice t ht) zero_le
      _ = ∑' k : ℕ, c_k k * ∫⁻ t in Set.Ioi (0 : ℝ),
            (∫⁻ y in ball x ((2 : ℝ) ^ k * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
              ENNReal.ofReal (t ^ (-(n + 1))) ∂volume := by
          rw [lintegral_tsum hm_ball]
          refine tsum_congr fun k ↦ ?_
          simp_rw [mul_assoc]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∑' k : ℕ, c_k k * lpSteinDilateArea ψ f ((2 : ℝ) ^ k) x ^ (2 : ℝ) := by
          refine tsum_congr fun k ↦ congrArg (c_k k * ·) ?_
          rw [lpSteinDilateArea_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
            ENNReal.rpow_one]
  have hm_w : ∀ k : ℕ, AEMeasurable (fun x : E ↦
      c_k k * (lpSteinDilateArea ψ f ((2 : ℝ) ^ k) x ^ (2 : ℝ) * w x)) volume := fun k ↦
    ((measurable_lpSteinDilateArea_sq hψ hf ((2 : ℝ) ^ k)).aemeasurable.mul hw.1).const_mul _
  have hk_term : ∀ k : ℕ,
      c_k k * ∫⁻ x : E, lpSteinDilateArea ψ f ((2 : ℝ) ^ k) x ^ (2 : ℝ) * w x ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ (lam * n)) * ENNReal.ofReal (q ^ k) *
          ((C_S : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume) := fun k ↦ by
    have hR : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have hS_sq := ENNReal.rpow_le_rpow (hC_S hR hf) (by positivity : (0 : ℝ) ≤ 2)
    conv_lhs at hS_sq =>
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    conv_rhs at hS_sq =>
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (pow_nonneg zero_le_two _) _) (by positivity),
        ← Real.rpow_natCast ((2 : ℝ) ^ k) (finrank ℝ E),
        ← Real.rpow_mul (pow_nonneg zero_le_two _),
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
        show (k : ℝ) * ((finrank ℝ E : ℝ) * 2) = (k : ℝ) * (n * 2) by rfl]
    have hcoeff : c_k k * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (n * 2))) =
        ENNReal.ofReal ((2 : ℝ) ^ (lam * n)) * ENNReal.ofReal (q ^ k) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [q, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      rw [mul_assoc ((2 : ℝ) ^ (lam * n)), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      congr 1; ring
    calc c_k k * ∫⁻ x : E, lpSteinDilateArea ψ f ((2 : ℝ) ^ k) x ^ (2 : ℝ) * w x ∂volume
        ≤ c_k k * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (n * 2))) * (C_S : ℝ≥0∞) ^ (2 : ℝ) *
            ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume) :=
          mul_le_mul_of_nonneg_left hS_sq zero_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ (lam * n)) * ENNReal.ofReal (q ^ k) *
            ((C_S : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume) := by
          rw [← hcoeff]; ring
  have htsum_q : ∑' k : ℕ, ENNReal.ofReal (q ^ k) = ENNReal.ofReal (1 - q)⁻¹ := by
    have hsum : Summable fun k : ℕ ↦ q ^ k := summable_geometric_of_lt_one hq0 hq1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hq0 k) hsum,
      tsum_geometric_of_lt_one hq0 hq1]
  have hsq_bd : ∫⁻ x : E, lpSteinFunction ψ f lam x ^ (2 : ℝ) * w x ∂volume ≤
      ENNReal.ofReal G * (C_S : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume := by
    calc ∫⁻ x : E, lpSteinFunction ψ f lam x ^ (2 : ℝ) * w x ∂volume
        ≤ ∫⁻ x : E, ∑' k : ℕ, c_k k *
            (lpSteinDilateArea ψ f ((2 : ℝ) ^ k) x ^ (2 : ℝ) * w x) ∂volume := by
          refine lintegral_mono fun x ↦ ?_
          have hmul := mul_le_mul_of_nonneg_right (hpt_sq x) (zero_le (a := w x))
          rw [← ENNReal.tsum_mul_right] at hmul
          exact hmul.trans_eq (tsum_congr fun k ↦ mul_assoc _ _ _)
      _ = ∑' k : ℕ, c_k k *
            ∫⁻ x : E, lpSteinDilateArea ψ f ((2 : ℝ) ^ k) x ^ (2 : ℝ) * w x ∂volume := by
          rw [lintegral_tsum hm_w]
          exact tsum_congr fun k ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (lam * n)) * ENNReal.ofReal (q ^ k) *
            ((C_S : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume) :=
          tsum_le_tsum hk_term
      _ = ENNReal.ofReal G * (C_S : ℝ≥0∞) ^ (2 : ℝ) *
            ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume := by
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, htsum_q,
            ← ENNReal.ofReal_mul (by positivity)]
          change ENNReal.ofReal G * ((C_S : ℝ≥0∞) ^ (2 : ℝ) * _) = _
          ring
  calc (∫⁻ x : E, lpSteinFunction ψ f lam x ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal G * (C_S : ℝ≥0∞) ^ (2 : ℝ) *
          ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq_bd (by positivity)
    _ = (C : ℝ≥0∞) * (∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) * w x ∂volume) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hG_pos.le (by positivity), ← Real.sqrt_eq_rpow,
          ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
          ← Real.coe_toNNReal (Real.sqrt G) (Real.sqrt_nonneg G), ENNReal.ofReal_coe_nnreal,
          ← ENNReal.coe_mul]

end SteinWeightedL2

end MeasureTheory

end
