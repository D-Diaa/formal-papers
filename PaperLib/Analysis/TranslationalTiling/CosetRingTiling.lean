module

public import PaperLib.Analysis.TranslationalTiling.CosetRingStructure

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Disjoint Arithmetic Progression Reduction for Coset-Ring Tilings

Harmonic-analytic reduction for one-dimensional compactly supported `L¹` translational tilings:
using Poisson summation on Schwartz test functions and Fourier-analytic continuation, any
compactly supported nonnegative integrable function `φ : ℝ → ℝ` that tiles `ℝ` at level `1` a.e.
along a countable translation set `T` lying in the Boolean algebra of additive cosets forces `T`
to be a finite disjoint union of arithmetic progressions (`[KL96]` Part A).

## Main declarations

* `MeasureTheory.isDisjointUnionArithProg_of_isBoolCombAddCosets_of_tilesAtLevelAE`:
  coset-ring to disjoint arithmetic progressions reduction for compactly supported `L¹` tilings.
* `MeasureTheory.isPeriodicSet_of_isBoolCombAddCosets_of_tilesAtLevelAE_of_uniformlyDiscrete`:
  uniformly discrete coset-ring tilings are periodic.
-/

@[expose] public section
noncomputable section

open Filter Metric Set
open scoped FourierTransform Pointwise SchwartzMap Topology

namespace MeasureTheory

private lemma fourier_comp_mul_pos {f : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun y : ℝ ↦ f (a * y)) ξ = ((a⁻¹ : ℝ) : ℂ) * 𝓕 f (ξ / a) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h1 : (fun y : ℝ ↦ Complex.exp (↑(-2 * Real.pi * y * ξ) * Complex.I) • f (a * y)) =
      fun y : ℝ ↦
        (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u * (ξ / a)) * Complex.I) • f u) (a * y) := by
    ext y; congr 3; field_simp [ha.ne']
  rw [h1, Measure.integral_comp_mul_left (g := fun u : ℝ ↦
    Complex.exp (↑(-2 * Real.pi * u * (ξ / a)) * Complex.I) • f u) a,
    abs_of_pos (inv_pos.mpr ha), Complex.real_smul]

private lemma tsum_schwartz_add_mul_eq_zero {η : 𝓢(ℝ, ℂ)} {δ a : ℝ}
    (ha : 0 < a) (hδa : δ ≤ a⁻¹) (hsupp : ∀ ξ : ℝ, ξ ∉ Set.Ioo 0 δ → η ξ = 0) (y : ℝ) :
    ∑' k : ℤ, (𝓕 η : 𝓢(ℝ, ℂ)) (y + a * (k : ℝ)) = 0 := by
  let ψ : 𝓢(ℝ, ℂ) := 𝓕 η
  have hFψ : ∀ ξ : ℝ, 𝓕 (ψ : ℝ → ℂ) ξ = η (-ξ) := fun ξ ↦ by
    have h1 : (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) = η := FourierPair.fourierInv_fourier_eq η
    have h2 : (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) (-ξ) = 𝓕 (ψ : ℝ → ℂ) (-(-ξ)) := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourier_eq]; simp
    rw [neg_neg] at h2
    rw [← h2, h1]
  let f : ℝ → ℂ := fun u ↦ ψ (a * u)
  have hf_cont : Continuous f := ψ.continuous.comp (continuous_const.mul continuous_id)
  have hf_bigO : f =O[cocompact ℝ] fun u : ℝ ↦ |u| ^ (-2 : ℝ) := by
    obtain ⟨C, hC⟩ := (ψ.isBigO_cocompact_rpow (-2)).bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨C * a ^ (-2 : ℝ), ?_⟩
    rw [eventually_iff_exists_mem]
    obtain ⟨s, hs, hcs⟩ := eventually_iff_exists_mem.mp hC
    refine ⟨(fun u : ℝ ↦ a * u) ⁻¹' s, Filter.tendsto_cocompact_mul_left₀ ha.ne' hs, fun u hu ↦ ?_⟩
    have hbd := hcs (a * u) hu
    have hnorm_pos : 0 ≤ |u| ^ (-2 : ℝ) := Real.rpow_nonneg (abs_nonneg u) _
    have ha_pow : |a * u| ^ (-2 : ℝ) = a ^ (-2 : ℝ) * |u| ^ (-2 : ℝ) := by
      rw [abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg u)]
    have hbd' : ‖ψ (a * u)‖ ≤ C * (|a * u| ^ (-2 : ℝ)) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hbd
    rw [Real.norm_eq_abs, abs_of_nonneg hnorm_pos]
    calc ‖f u‖ ≤ C * (|a * u| ^ (-2 : ℝ)) := hbd'
      _ = (C * a ^ (-2 : ℝ)) * |u| ^ (-2 : ℝ) := by rw [ha_pow]; ring
  have hFf_eq : ∀ ξ : ℝ, 𝓕 f ξ = ((a⁻¹ : ℝ) : ℂ) * η (-(ξ / a)) := fun ξ ↦ by
    rw [fourier_comp_mul_pos ha, hFψ]
  have hFf_bigO : (𝓕 f) =O[cocompact ℝ] fun u : ℝ ↦ |u| ^ (-2 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨0, ?_⟩
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨(Set.Icc (-(a * max δ 1)) (a * max δ 1))ᶜ,
      IsCompact.compl_mem_cocompact isCompact_Icc, fun ξ hξ ↦ ?_⟩
    have hnot : -(ξ / a) ∉ Set.Ioo 0 δ := by
      intro hmem
      refine hξ ⟨?_, ?_⟩
      · have h1 : -ξ < a * δ := by
          have := (div_lt_iff₀ ha).mp (show -ξ / a < δ by simpa [neg_div] using hmem.2)
          linarith
        nlinarith [le_max_left δ 1]
      · have h1 : 0 < -ξ := by
          have := (lt_div_iff₀ ha).mp (show 0 < -ξ / a by simpa [neg_div] using hmem.1)
          linarith
        nlinarith [le_max_right δ 1, ha]
    simp [hFf_eq ξ, hsupp _ hnot]
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hf_cont one_lt_two hf_bigO hFf_bigO (y / a)
  have hlhs : (∑' k : ℤ, (𝓕 η : 𝓢(ℝ, ℂ)) (y + a * (k : ℝ))) =
      ∑' k : ℤ, f (y / a + (k : ℝ)) := by
    refine tsum_congr fun k ↦ ?_
    change ψ (y + a * (k : ℝ)) = ψ (a * (y / a + (k : ℝ)))
    congr 1; field_simp [ha.ne']
  rw [hlhs, hpois]
  have hzero : ∀ n : ℤ, 𝓕 f (n : ℝ) * fourier n (y / a : UnitAddCircle) = 0 := fun n ↦ by
    rw [hFf_eq (n : ℝ)]
    have hnot : -((n : ℝ) / a) ∉ Set.Ioo 0 δ := by
      rintro ⟨hlo, _⟩
      have hn_neg : (n : ℝ) < 0 := by
        have hpos : 0 < (-((n : ℝ) / a)) := hlo
        rw [← neg_div] at hpos
        have := (lt_div_iff₀ ha).mp hpos
        linarith
      have hn_int : n ≤ -1 := by
        have hn_lt : n < 0 := by exact_mod_cast hn_neg
        omega
      have hge : 1 / a ≤ -((n : ℝ) / a) := by
        rw [← neg_div, div_le_div_iff_of_pos_right ha]
        have : (1 : ℝ) ≤ -(n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -n)
        linarith
      rw [one_div] at hge; linarith
    simp [hsupp _ hnot]
  simp_rw [hzero, tsum_zero]

private lemma summable_schwartz_decay_bound (ψ : 𝓢(ℝ, ℂ)) {a b M : ℝ} (ha : 0 < a) :
    ∃ B : ℤ → ℝ, (∀ k : ℤ, 0 ≤ B k) ∧ Summable B ∧
      ∀ (k : ℤ) (y : ℝ), |y| ≤ M → ‖ψ (y + b + a * (k : ℝ))‖ ≤ B k := by
  obtain ⟨C₀, _, hC₀⟩ := ψ.decay 0 0
  obtain ⟨C₂, _, hC₂⟩ := ψ.decay 2 0
  let C : ℝ := max (max C₀ C₂) 1
  have hψ_bd0 (u : ℝ) : ‖ψ u‖ ≤ C := by
    have := hC₀ u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans ((le_max_left C₀ C₂).trans (le_max_left _ 1))
  have hψ_bd2 (u : ℝ) : u ^ 2 * ‖ψ u‖ ≤ C := by
    have := hC₂ u; simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at this
    exact this.trans ((le_max_right C₀ C₂).trans (le_max_left _ 1))
  let K₀ : ℕ := ⌈2 * (max M 0 + |b|) / a⌉₊ + 1
  let B : ℤ → ℝ := fun k ↦
    if (|k| : ℝ) ≤ (K₀ : ℝ) then C else 4 * C / (a ^ 2 * (k : ℝ) ^ 2)
  refine ⟨B, fun k ↦ by dsimp only [B]; split_ifs <;> positivity, ?_, fun k y hy ↦ ?_⟩
  · have hinv : Summable (fun k : ℤ ↦ 4 * C / (a ^ 2 * (k : ℝ) ^ 2)) := by
      have h2 : Summable (fun k : ℤ ↦ ((k : ℝ) ^ 2)⁻¹) := by
        simpa [Real.rpow_neg_ofNat, abs_sq] using (Real.summable_abs_int_rpow (b := 2) one_lt_two)
      exact (h2.mul_left (4 * C / a ^ 2)).congr fun k ↦ by ring
    refine hinv.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine ((Set.finite_Icc (-(K₀ : ℤ)) (K₀ : ℤ))).subset fun k hk ↦ ?_
    rw [Set.mem_ofPred_eq] at hk
    have hle : (|k| : ℤ) ≤ (K₀ : ℤ) := by
      by_contra hgt
      have hgt' : ¬ ((|k| : ℝ) ≤ (K₀ : ℝ)) := fun h ↦ hgt (by exact_mod_cast h)
      exact hk (by dsimp only [B]; rw [ite_eq_right hgt'])
    exact Set.mem_Icc.mpr (abs_le.mp hle)
  · dsimp only [B]; split_ifs with hk
    · exact hψ_bd0 _
    · push Not at hk
      have hak : 2 * (max M 0 + |b|) ≤ a * |(k : ℝ)| := by
        have h1 : 2 * (max M 0 + |b|) / a ≤ (K₀ : ℝ) :=
          (Nat.le_ceil _).trans (by dsimp only [K₀]; push_cast; linarith)
        have hk' : (K₀ : ℝ) < |(k : ℝ)| := by exact_mod_cast hk
        have h2 : 2 * (max M 0 + |b|) < |(k : ℝ)| * a := (div_lt_iff₀ ha).mp (h1.trans_lt hk')
        linarith
      have harg : a * |(k : ℝ)| / 2 ≤ |y + b + a * (k : ℝ)| := by
        have htri : |a * (k : ℝ)| ≤ |y + b + a * (k : ℝ)| + |y + b| := by
          simpa [Real.norm_eq_abs] using norm_sub_le (y + b + a * (k : ℝ)) (y + b)
        have hyb : |y + b| ≤ max M 0 + |b| := (abs_add_le y b).trans (by linarith [le_max_left M 0])
        rw [abs_mul, abs_of_pos ha] at htri; linarith
      have hsq : a ^ 2 * (k : ℝ) ^ 2 / 4 ≤ (y + b + a * (k : ℝ)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) harg 2; rw [sq_abs] at h1
        have h2 : (a * |(k : ℝ)| / 2) ^ 2 = a ^ 2 * (k : ℝ) ^ 2 / 4 := by
          rw [div_pow, mul_pow, sq_abs]; ring
        linarith
      have hk_ne : (k : ℝ) ≠ 0 := fun h0 ↦ by
        have hk0 : k = 0 := Int.cast_eq_zero.mp h0
        have : (|k| : ℝ) = 0 := by simp [hk0]
        linarith [Nat.cast_nonneg (α := ℝ) K₀]
      have hden : 0 < a ^ 2 * (k : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hden]
      have hbd2 : (y + b + a * (k : ℝ)) ^ 2 * ‖ψ (y + b + a * (k : ℝ))‖ ≤ C :=
        hψ_bd2 (y + b + a * (k : ℝ))
      calc ‖ψ (y + b + a * (k : ℝ))‖ * (a ^ 2 * (k : ℝ) ^ 2)
          = 4 * (‖ψ (y + b + a * (k : ℝ))‖ * (a ^ 2 * (k : ℝ) ^ 2 / 4)) := by ring
        _ ≤ 4 * (‖ψ (y + b + a * (k : ℝ))‖ * (y + b + a * (k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)) (by norm_num)
        _ = 4 * ((y + b + a * (k : ℝ)) ^ 2 * ‖ψ (y + b + a * (k : ℝ))‖) := by ring
        _ ≤ 4 * C := mul_le_mul_of_nonneg_left hbd2 (by norm_num)

private lemma exists_pos_bound_eq_zero_of_hasCompactSupport {φ : ℝ → ℝ}
    (hsupp : HasCompactSupport φ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, M < |y| → φ y = 0 := by
  obtain ⟨M₀, hM₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hsupp.isCompact.isBounded
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1), fun y hy ↦
    Function.notMem_support.mp fun hmem ↦ ?_⟩
  have hcb := hM₀ (subset_tsupport φ hmem)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb
  linarith [le_max_left M₀ 1]

private lemma integrable_schwartz_mul_tsum_translate_aux {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) (hsuppφ : HasCompactSupport φ)
    {ψ : 𝓢(ℝ, ℂ)} {a b : ℝ} (ha : 0 < a) :
    let F : ℤ → ℝ → ℂ := fun k x ↦ ψ x * (φ (x - (a * (k : ℝ) + b)) : ℂ)
    let G : ℤ → ℝ → ℂ := fun k y ↦ ψ (y + b + a * (k : ℝ)) * (φ y : ℂ)
    (∀ k : ℤ, Integrable (G k) volume) ∧
    (∀ k : ℤ, Integrable (F k) volume) ∧
    (Summable fun k : ℤ ↦ ∫ y : ℝ, ‖G k y‖) ∧
    (Summable fun k : ℤ ↦ ∫ x : ℝ, ‖F k x‖) ∧
    Integrable (fun x : ℝ ↦ ∑' k : ℤ, F k x) volume := by
  intro F G
  obtain ⟨M, _, hφ_out⟩ := exists_pos_bound_eq_zero_of_hasCompactSupport hsuppφ
  obtain ⟨B, _, hB_summ, hB_bound⟩ := summable_schwartz_decay_bound ψ (b := b) (M := M) ha
  obtain ⟨C₀, _, hC₀⟩ := ψ.decay 0 0
  have hψ_bd0 (u : ℝ) : ‖ψ u‖ ≤ max C₀ 1 := by
    have := hC₀ u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left C₀ 1)
  have hG_int (k : ℤ) : Integrable (G k) volume :=
    (hφ.norm.const_mul (max C₀ 1)).mono'
      ((ψ.continuous.comp
        ((continuous_id.add continuous_const).add continuous_const)).aestronglyMeasurable.mul
        hφ.ofReal.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hψ_bd0 _) (norm_nonneg _))
  have hF_int (k : ℤ) : Integrable (F k) volume := by
    have hshift : (fun x : ℝ ↦ G k (x - (a * (k : ℝ) + b))) = F k := by
      ext x; simp only [F, G]; congr 2; ring
    rw [← hshift]
    exact (hG_int k).comp_sub_right (a * (k : ℝ) + b)
  have hG_norm_le (k : ℤ) : ∫ y : ℝ, ‖G k y‖ ≤ B k * ∫ y : ℝ, ‖φ y‖ := by
    rw [← integral_const_mul]
    refine integral_mono (hG_int k).norm (hφ.norm.const_mul (B k)) fun y ↦ ?_
    by_cases hy : |y| ≤ M
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hB_bound k y hy) (norm_nonneg _)
    · push Not at hy; simp [G, hφ_out y hy]
  have hF_norm_eq (k : ℤ) : (∫ x : ℝ, ‖F k x‖) = ∫ y : ℝ, ‖G k y‖ := by
    have hshift : (fun x : ℝ ↦ ‖G k (x - (a * (k : ℝ) + b))‖) = fun x ↦ ‖F k x‖ := by
      ext x; simp only [F, G]; congr 3; ring
    rw [← hshift]
    exact integral_sub_right_eq_self (fun y : ℝ ↦ ‖G k y‖) (a * (k : ℝ) + b)
  have hG_summ : Summable fun k : ℤ ↦ ∫ y : ℝ, ‖G k y‖ :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hG_norm_le (hB_summ.mul_right _)
  have hF_summ : Summable fun k : ℤ ↦ ∫ x : ℝ, ‖F k x‖ := by
    simpa only [hF_norm_eq] using hG_summ
  have hF_norm_summ_ae : ∀ᵐ x ∂volume, Summable fun k : ℤ ↦ ‖F k x‖ := by
    have hlint : ∫⁻ x : ℝ, ∑' k : ℤ, ‖F k x‖ₑ ∂volume < ⊤ := by
      rw [lintegral_tsum (fun k ↦ (hF_int k).aestronglyMeasurable.eNorm)]
      have h_eq : (fun k : ℤ ↦ ∫⁻ x : ℝ, ‖F k x‖ₑ ∂volume) =
          fun k : ℤ ↦ ENNReal.ofReal (∫ x : ℝ, ‖F k x‖) := funext fun k ↦
        (ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)).symm
      rw [h_eq, lt_top_iff_ne_top]
      exact hF_summ.tsum_ofReal_ne_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦ (hF_int k).aestronglyMeasurable.eNorm)
      hlint.ne] with x hx
    exact NNReal.summable_coe.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [eNorm_eq_nnNorm] using hx.ne))
  have hF_bound_int : Integrable (fun x : ℝ ↦ ∑' k : ℤ, ‖F k x‖) volume := by
    refine ⟨AEMeasurable.aestronglyMeasurable (AEMeasurable.tsum fun k ↦
      (hF_int k).aestronglyMeasurable.norm.aemeasurable), ?_⟩
    rw [HasFiniteIntegral]
    have h_ae : (fun x : ℝ ↦ ‖∑' k : ℤ, ‖F k x‖‖ₑ) =ᵐ[volume]
        fun x : ℝ ↦ ∑' k : ℤ, ‖F k x‖ₑ := by
      filter_upwards [hF_norm_summ_ae] with x hx
      have hnn : 0 ≤ ∑' k : ℤ, ‖F k x‖ := tsum_nonneg fun _ ↦ norm_nonneg _
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hx]
      exact tsum_congr fun k ↦ ofReal_norm (F k x)
    rw [lintegral_congr_ae h_ae, lintegral_tsum (fun k ↦ (hF_int k).aestronglyMeasurable.eNorm)]
    have h_eq : (fun k : ℤ ↦ ∫⁻ x : ℝ, ‖F k x‖ₑ ∂volume) =
        fun k : ℤ ↦ ENNReal.ofReal (∫ x : ℝ, ‖F k x‖) := funext fun k ↦
      (ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)).symm
    rw [h_eq, lt_top_iff_ne_top]
    exact hF_summ.tsum_ofReal_ne_top
  have hint_sum_F : Integrable (fun x : ℝ ↦ ∑' k : ℤ, F k x) volume := by
    refine hF_bound_int.mono' (AEMeasurable.aestronglyMeasurable
      (AEMeasurable.tsum fun k ↦ (hF_int k).aestronglyMeasurable.aemeasurable)) ?_
    filter_upwards [hF_norm_summ_ae] with x hx
    exact norm_tsum_le_tsum_norm hx
  exact ⟨hG_int, hF_int, hG_summ, hF_summ, hint_sum_F⟩

private lemma integrable_and_integral_schwartz_mul_tsum_translate {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) (hsuppφ : HasCompactSupport φ)
    {η : 𝓢(ℝ, ℂ)} {δ a b : ℝ} (ha : 0 < a) (hδa : δ ≤ a⁻¹)
    (hsuppη : ∀ ξ : ℝ, ξ ∉ Set.Ioo 0 δ → η ξ = 0) :
    Integrable (fun x : ℝ ↦ (𝓕 η : 𝓢(ℝ, ℂ)) x *
      ((∑' k : ℤ, φ (x - (a * (k : ℝ) + b)) : ℝ) : ℂ)) volume ∧
    ∫ x : ℝ, (𝓕 η : 𝓢(ℝ, ℂ)) x *
      ((∑' k : ℤ, φ (x - (a * (k : ℝ) + b)) : ℝ) : ℂ) = 0 := by
  let ψ : 𝓢(ℝ, ℂ) := 𝓕 η
  let F : ℤ → ℝ → ℂ := fun k x ↦ ψ x * (φ (x - (a * (k : ℝ) + b)) : ℂ)
  let G : ℤ → ℝ → ℂ := fun k y ↦ ψ (y + b + a * (k : ℝ)) * (φ y : ℂ)
  obtain ⟨hG_int, hF_int, hG_summ, hF_summ, hint_sum_F⟩ :=
    integrable_schwartz_mul_tsum_translate_aux hφ hsuppφ (ψ := ψ) (b := b) ha
  obtain ⟨M₀, hM₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hsuppφ.isCompact.isBounded
  let M : ℝ := max M₀ 1
  have hφ_out (y : ℝ) (hy : M < |y|) : φ y = 0 := Function.notMem_support.mp fun hmem ↦ by
    have hcb := hM₀ (subset_tsupport φ hmem)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb
    linarith [le_max_left M₀ 1]
  have hfin_supp (x : ℝ) : (Function.support fun k : ℤ ↦ φ (x - (a * (k : ℝ) + b))).Finite := by
    refine (Set.finite_Icc ⌊(x - b - M) / a⌋ ⌈(x - b + M) / a⌉).subset fun k hk ↦ ?_
    obtain ⟨hlo, hhi⟩ := abs_le.mp (show |x - (a * (k : ℝ) + b)| ≤ M by
      by_contra hgt; exact hk (hφ_out _ (not_le.mp hgt)))
    exact ⟨Int.floor_le_iff.mpr
      (by linarith [(div_le_iff₀ ha).mpr (by linarith : x - b - M ≤ k * a)]),
      Int.le_ceil_iff.mpr
      (by linarith [(le_div_iff₀ ha).mpr (by linarith : k * a ≤ x - b + M)])⟩
  have htsum_pt (x : ℝ) :
      ψ x * ((∑' k : ℤ, φ (x - (a * (k : ℝ) + b)) : ℝ) : ℂ) = ∑' k : ℤ, F k x := by
    have hs : Summable fun k : ℤ ↦ (φ (x - (a * (k : ℝ) + b)) : ℂ) :=
      summable_of_ne_finset_zero (s := (hfin_supp x).toFinset) fun k hk ↦ by
        simp [Function.notMem_support.mp fun h ↦ hk ((hfin_supp x).mem_toFinset.mpr h)]
    rw [Complex.ofReal_tsum, ← hs.tsum_mul_left]
  refine ⟨hint_sum_F.congr (Filter.Eventually.of_forall fun x ↦ (htsum_pt x).symm), ?_⟩
  obtain ⟨B, _, hB_summ, hB_bound⟩ := summable_schwartz_decay_bound ψ (b := b) (M := M) ha
  have hG_tsum (y : ℝ) : (∑' k : ℤ, G k y) =
      (∑' k : ℤ, (𝓕 η : 𝓢(ℝ, ℂ)) (y + b + a * (k : ℝ))) * (φ y : ℂ) := by
    by_cases hφy : φ y = 0
    · simp [G, hφy]
    · have hG_summ_pt : Summable fun k : ℤ ↦ (𝓕 η : 𝓢(ℝ, ℂ)) (y + b + a * (k : ℝ)) :=
        Summable.of_norm_bounded hB_summ fun k ↦ by
          by_cases hy : |y| ≤ M
          · exact hB_bound k y hy
          · exact (hφy (hφ_out y (not_le.mp hy))).elim
      exact hG_summ_pt.tsum_mul_right (φ y : ℂ)
  calc ∫ x : ℝ, (𝓕 η : 𝓢(ℝ, ℂ)) x * ((∑' k : ℤ, φ (x - (a * (k : ℝ) + b)) : ℝ) : ℂ)
      = ∫ x : ℝ, ∑' k : ℤ, F k x := integral_congr_ae (Filter.Eventually.of_forall htsum_pt)
    _ = ∑' k : ℤ, ∫ x : ℝ, F k x := (integral_tsum_of_summable_integral_norm hF_int hF_summ).symm
    _ = ∑' k : ℤ, ∫ y : ℝ, G k y := tsum_congr fun k ↦ by
        have hshift : (fun x : ℝ ↦ G k (x - (a * (k : ℝ) + b))) = F k := by
          ext x; simp only [F, G]; congr 2; ring
        rw [← hshift, integral_sub_right_eq_self]
    _ = ∫ y : ℝ, ∑' k : ℤ, G k y := integral_tsum_of_summable_integral_norm hG_int hG_summ
    _ = ∫ y : ℝ, (∑' k : ℤ, (𝓕 η : 𝓢(ℝ, ℂ)) (y + b + a * (k : ℝ))) * (φ y : ℂ) :=
        integral_congr_ae (Filter.Eventually.of_forall hG_tsum)
    _ = 0 := by simp_rw [tsum_schwartz_add_mul_eq_zero ha hδa hsuppη, zero_mul, integral_zero]

private lemma eq_zero_of_exp_sum_eq_zero_on_Ioo {f₀ : ℝ →₀ ℤ} {ρ : ℝ} (hρ : 0 < ρ)
    (hzero : ∀ ξ ∈ Set.Ioo (-ρ) ρ,
      (∑ t ∈ f₀.support, (f₀ t : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ))) = 0) :
    f₀ = 0 := by
  let E : ℂ → ℂ := fun z ↦
    ∑ t ∈ f₀.support, (f₀ t : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * z)
  have hE_diff : Differentiable ℂ E := Differentiable.fun_sum fun t _ ↦
    (differentiable_const _).mul
      (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))
  have hE_ana : AnalyticOnNhd ℂ E Set.univ :=
    fun z _ ↦ hE_diff.analyticAt z
  have hE_all : ∀ z : ℂ, E z = 0 := by
    rcases (hE_ana 0 (Set.mem_univ 0)).eventually_eq_zero_or_eventually_ne_zero with heq | hne
    · exact fun z ↦ hE_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ 0) heq (Set.mem_univ z)
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
      let ξ : ℝ := min (ρ / 2) (ε / 2)
      have hξ_pos : 0 < ξ := lt_min (half_pos hρ) (half_pos hε)
      have hξ_Ioo : ξ ∈ Set.Ioo (-ρ) ρ :=
        ⟨by linarith, (min_le_left _ _).trans_lt (half_lt_self hρ)⟩
      have hξ_ball : dist (ξ : ℂ) 0 < ε := by
        rw [Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξ_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
      exact hball hξ_ball (Complex.ofReal_ne_zero.mpr hξ_pos.ne') (hzero ξ hξ_Ioo)
  by_contra hf₀
  have hsupp_ne : f₀.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf₀
  let tmax : ℝ := f₀.support.max' hsupp_ne
  have htmax_mem : tmax ∈ f₀.support := Finset.max'_mem f₀.support hsupp_ne
  have hlim : Tendsto (fun s : ℝ ↦
      ∑ t ∈ f₀.support.erase tmax,
        (f₀ t : ℂ) * Complex.exp (((2 * Real.pi * (t - tmax) * s : ℝ) : ℂ)))
      atTop (𝓝 0) := by
    have h0 : (0 : ℂ) = ∑ _ ∈ f₀.support.erase tmax, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun t ht ↦ ?_
    have ht_lt : t < tmax := lt_of_le_of_ne
      (Finset.le_max' f₀.support t (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht)
    have hneg : 2 * Real.pi * (t - tmax) < 0 :=
      mul_neg_of_pos_of_neg Real.two_pi_pos (sub_neg.mpr ht_lt)
    have hreal : Tendsto (fun s : ℝ ↦ Real.exp (s * (2 * Real.pi * (t - tmax)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hneg tendsto_id)
    have hreal' : Tendsto (fun s : ℝ ↦ Real.exp (2 * Real.pi * (t - tmax) * s)) atTop (𝓝 0) := by
      simpa [mul_comm] using hreal
    simpa [Complex.ofReal_exp] using
      (tendsto_const_nhds (x := (f₀ t : ℂ))).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal')
  have hconst : ∀ s : ℝ,
      (f₀ tmax : ℂ) + ∑ t ∈ f₀.support.erase tmax,
        (f₀ t : ℂ) * Complex.exp (((2 * Real.pi * (t - tmax) * s : ℝ) : ℂ)) = 0 := fun s ↦ by
    have hEs := congrArg (fun w : ℂ ↦ w * Complex.exp (-(((2 * Real.pi * tmax * s : ℝ) : ℂ))))
      (hE_all (Complex.I * (s : ℂ)))
    simp only [zero_mul, E, Finset.sum_mul] at hEs
    rw [← Finset.add_sum_erase _ _ htmax_mem] at hEs
    convert hEs using 2
    · rw [mul_assoc, ← Complex.exp_add]
      have hexp0 : -2 * (Real.pi : ℂ) * Complex.I * (tmax : ℂ) * (Complex.I * (s : ℂ)) +
          -(((2 * Real.pi * tmax * s : ℝ) : ℂ)) = 0 := by
        push_cast; linear_combination -2 * (Real.pi : ℂ) * (tmax : ℂ) * (s : ℂ) * Complex.I_sq
      rw [hexp0, Complex.exp_zero, mul_one]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [mul_assoc (f₀ t : ℂ)]
      have hexp : -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (Complex.I * (s : ℂ)) +
          -(((2 * Real.pi * tmax * s : ℝ) : ℂ)) =
          (((2 * Real.pi * (t - tmax) * s : ℝ) : ℂ)) := by
        push_cast
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (Complex.I * (s : ℂ)) +
              -(2 * (Real.pi : ℂ) * (tmax : ℂ) * (s : ℂ))
            = -2 * (Real.pi : ℂ) * (t : ℂ) * (s : ℂ) * (Complex.I * Complex.I) -
              2 * (Real.pi : ℂ) * (tmax : ℂ) * (s : ℂ) := by ring
          _ = 2 * (Real.pi : ℂ) * ((t : ℂ) - (tmax : ℂ)) * (s : ℂ) := by rw [hI]; ring
      rw [← Complex.exp_add, hexp]
  have htend0 : Tendsto (fun s : ℝ ↦
      (f₀ tmax : ℂ) + ∑ t ∈ f₀.support.erase tmax,
        (f₀ t : ℂ) * Complex.exp (((2 * Real.pi * (t - tmax) * s : ℝ) : ℂ)))
      atTop (𝓝 (f₀ tmax : ℂ)) := by
    simpa using tendsto_const_nhds.add hlim
  have h0_eq : (f₀ tmax : ℂ) = 0 :=
    tendsto_nhds_unique htend0 (by
      have hc : (fun s : ℝ ↦ (f₀ tmax : ℂ) + ∑ t ∈ f₀.support.erase tmax,
          (f₀ t : ℂ) * Complex.exp (((2 * Real.pi * (t - tmax) * s : ℝ) : ℂ))) = fun _ ↦ 0 :=
        funext hconst
      rw [hc]; exact tendsto_const_nhds)
  exact Finsupp.mem_support_iff.mp htmax_mem (Int.cast_eq_zero.mp h0_eq)

private lemma finite_inter_Icc_of_tilesAtLevelAE {φ : ℝ → ℝ} {T : Set ℝ}
    (hT_cnt : T.Countable) (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ)
    (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1) :
    ∀ x : ℝ, (T ∩ Set.Icc x (x + 1)).Finite := by
  classical
  obtain ⟨M₀, hM₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hsupp.isCompact.isBounded
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hφ_out (y : ℝ) (hy : M < |y|) : φ y = 0 := Function.notMem_support.mp fun hmem ↦ by
    have hcb := hM₀ (subset_tsupport φ hmem)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb
    linarith [le_max_left M₀ 1]
  have hIφ_pos : 0 < ∫ z : ℝ, φ z := integral_pos_of_ae_tsum_eq_one hT_cnt hφ hnonneg htile
  intro x
  by_contra hinf
  let K : ℕ := ⌈(1 + 2 * M) / ∫ z : ℝ, φ z⌉₊ + 1
  obtain ⟨F, hFT, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq K
  let S : Set ℝ := Set.Icc (x - M) (x + 1 + M)
  have hS_vol : volume S ≠ ⊤ := by simp [S, Real.volume_Icc]
  have hterm (t : ℝ) (ht : t ∈ F) : ∫ y in S, φ (y - t) = ∫ z : ℝ, φ z := by
    have htIcc : t ∈ Set.Icc x (x + 1) := (hFT ht).2
    have hcomp : ∀ y ∉ S, φ (y - t) = 0 := fun y hy ↦ hφ_out (y - t) (by
      by_contra hle; push Not at hle; obtain ⟨hlo, hhi⟩ := abs_le.mp hle
      exact hy ⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
    exact integral_sub_right_eq_self φ t
  have hsum_eq : ∫ y in S, (∑ t ∈ F, φ (y - t)) = (F.card : ℝ) * ∫ z : ℝ, φ z := by
    rw [integral_finsetSum _ fun t _ ↦ (hφ.comp_sub_right t).integrableOn]
    calc ∑ t ∈ F, ∫ y in S, φ (y - t)
        = ∑ _ ∈ F, ∫ z : ℝ, φ z := Finset.sum_congr rfl fun t ht ↦ hterm t ht
      _ = (F.card : ℝ) * ∫ z : ℝ, φ z := by simp
  have : Countable T := hT_cnt.to_subtype
  have hnn_all : ∀ᵐ y ∂volume, ∀ t : T, 0 ≤ φ (y - t.1) :=
    ae_all_iff.mpr fun t ↦ (measurePreserving_sub_right (volume : Measure ℝ)
      t.1).quasiMeasurePreserving.ae hnonneg
  have hle_one : ∀ᵐ y ∂(volume.restrict S), (∑ t ∈ F, φ (y - t)) ≤ 1 := by
    refine ae_restrict_of_ae ((htile.and hnn_all).mono fun y ⟨⟨hsumm, hsum⟩, hnn⟩ ↦ ?_)
    let FT : Finset T := F.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
    have hF_FT : (∑ t ∈ F, φ (y - t)) = ∑ t ∈ FT, φ (y - t.1) := by
      refine (Finset.sum_preimage Subtype.val F (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun t ↦ φ (y - t)) fun t ht hnot ↦ ?_).symm
      exact (hnot ⟨⟨t, (hFT ht).1⟩, rfl⟩).elim
    rw [hF_FT, ← hsum]
    exact hsumm.sum_le_tsum FT fun t _ ↦ hnn t
  have hle_int : (F.card : ℝ) * ∫ z : ℝ, φ z ≤ 1 + 2 * M := by
    rw [← hsum_eq]
    refine (integral_mono_ae (integrable_finsetSum _ fun t _ ↦
      (hφ.comp_sub_right t).integrableOn) (integrableOn_const hS_vol) hle_one).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith [hM_pos])]
    ring
  have hK_lt : (1 + 2 * M) < (K : ℝ) * ∫ z : ℝ, φ z := by
    have h2 := (div_le_iff₀ hIφ_pos).mp (Nat.le_ceil ((1 + 2 * M) / ∫ z : ℝ, φ z))
    dsimp only [K]; push_cast; nlinarith [le_max_right M₀ 1]
  rw [hFcard] at hle_int; linarith

private lemma integral_schwartz_mul_u_eq_zero {u : ℝ → ℝ} {φ : ℝ → ℝ}
    {R : ℕ} {a : Fin R → ℝ} {B : Fin R → Finset ℝ}
    (ha_pos : ∀ r, 0 < a r) (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ)
    (huℂ_int : Integrable (fun x : ℝ ↦ (u x : ℂ)) volume)
    (hpt : ∀ᵐ x ∂volume,
      u x = 1 - ∑ r : Fin R, ∑ b ∈ B r, ∑' k : ℤ, φ (x - (a r * (k : ℝ) + b)))
    {η : 𝓢(ℝ, ℂ)} {δ : ℝ} (hδ_le : ∀ r, δ ≤ (a r)⁻¹)
    (hη_supp : ∀ ξ : ℝ, ξ ∉ Set.Ioo 0 δ → η ξ = 0) :
    ∫ ξ : ℝ, η ξ * 𝓕 (fun x : ℝ ↦ (u x : ℂ)) ξ = 0 := by
  let uℂ : ℝ → ℂ := fun x ↦ (u x : ℂ)
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner (η.integrable (μ := volume)) huℂ_int
  have hR_eq (ξ : ℝ) :
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ).flip (fun x : ℝ ↦ (u x : ℂ)) ξ =
        𝓕 uℂ ξ := by
    rw [Real.fourier_eq, VectorFourier.fourierIntegral]
    congr 1 with x; simp [innerₗ, innerₛₗ_apply_apply ℝ, mul_comm, uℂ]
  have hL' : ∀ x : ℝ, VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) (η : ℝ → ℂ) x =
      (𝓕 η : 𝓢(ℝ, ℂ)) x := fun x ↦ by
    have h1 : (𝓕 η : 𝓢(ℝ, ℂ)) x = 𝓕 (η : ℝ → ℂ) x := by rw [SchwartzMap.fourier_coe]
    rw [h1, Real.fourier_eq, VectorFourier.fourierIntegral]
    congr 1 with v
  have hL_eq : (∫ x : ℝ, (𝓕 η : 𝓢(ℝ, ℂ)) x * uℂ x) = ∫ ξ : ℝ, η ξ * 𝓕 uℂ ξ := by
    simpa only [smul_eq_mul, hR_eq, hL'] using hflip
  rw [← hL_eq]
  have hae_u : (fun x : ℝ ↦ (𝓕 η : 𝓢(ℝ, ℂ)) x * uℂ x) =ᵐ[volume]
      fun x : ℝ ↦ (𝓕 η : 𝓢(ℝ, ℂ)) x -
        ∑ r : Fin R, ∑ b' ∈ B r,
          (𝓕 η : 𝓢(ℝ, ℂ)) x * ((∑' k : ℤ, φ (x - (a r * (k : ℝ) + b')) : ℝ) : ℂ) := by
    filter_upwards [hpt] with x hx
    simp only [uℂ, hx, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum,
      mul_sub, mul_one, Finset.mul_sum]
  rw [integral_congr_ae hae_u]
  have hterm_pair (r : Fin R) (b' : ℝ) :=
    integrable_and_integral_schwartz_mul_tsum_translate
      hφ hsupp (ha_pos r) (hδ_le r) hη_supp (b := b')
  have hψ_int : Integrable (fun x : ℝ ↦ (𝓕 η : 𝓢(ℝ, ℂ)) x) volume :=
    (𝓕 η).integrable (μ := volume)
  have hsum_int : Integrable (fun x : ℝ ↦ ∑ r : Fin R, ∑ b' ∈ B r,
      (𝓕 η : 𝓢(ℝ, ℂ)) x * ((∑' k : ℤ, φ (x - (a r * (k : ℝ) + b')) : ℝ) : ℂ)) volume :=
    integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun b' _ ↦ (hterm_pair r b').1
  rw [integral_sub hψ_int hsum_int,
    integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun b' _ ↦ (hterm_pair r b').1]
  have hψ_zero : ∫ x : ℝ, (𝓕 η : 𝓢(ℝ, ℂ)) x = 0 := by
    have h1 : 𝓕 ((𝓕 η : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 = ∫ x : ℝ, (𝓕 η : 𝓢(ℝ, ℂ)) x := by
      rw [Real.fourier_real_eq_integral_exp_smul]; simp
    have h2 : 𝓕 ((𝓕 η : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 = η 0 := by
      have hinv : (𝓕⁻ (𝓕 η) : 𝓢(ℝ, ℂ)) = η := FourierPair.fourierInv_fourier_eq η
      have hev : (𝓕⁻ (𝓕 η) : 𝓢(ℝ, ℂ)) 0 = 𝓕 ((𝓕 η : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourier_eq]; simp
      rw [← hev, hinv]
    rw [← h1, h2]; exact hη_supp 0 (by simp)
  rw [hψ_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [integral_finsetSum _ fun b' _ ↦ (hterm_pair r b').1]
  exact Finset.sum_eq_zero fun b' _ ↦ (hterm_pair r b').2

private lemma ae_zero_of_fourier_vanishes_on_Ioo {u : ℝ → ℝ} (f₀ : ℝ →₀ ℤ) {φ : ℝ → ℝ}
    {R : ℕ} {a : Fin R → ℝ} {B : Fin R → Finset ℝ}
    (ha_pos : ∀ r, 0 < a r)
    (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ)
    (hu_def : u = fun x ↦ ∑ t ∈ f₀.support, (f₀ t : ℝ) * φ (x - t))
    (hpt : ∀ᵐ x ∂volume,
      u x = 1 - ∑ r : Fin R, ∑ b ∈ B r, ∑' k : ℤ, φ (x - (a r * (k : ℝ) + b))) :
    (fun x : ℝ ↦ (u x : ℂ)) =ᵐ[volume] 0 := by
  let uℂ : ℝ → ℂ := fun x ↦ (u x : ℂ)
  have hu_int : Integrable u volume := by
    rw [hu_def]; exact integrable_finsetSum _ fun t _ ↦ (hφ.comp_sub_right t).const_mul (f₀ t : ℝ)
  have huℂ_int : Integrable uℂ volume := hu_int.ofReal
  have huℂ_supp : HasCompactSupport uℂ := by
    have h1 : HasCompactSupport u := by
      have hsum : HasCompactSupport (∑ t ∈ f₀.support, fun x ↦ (f₀ t : ℝ) * φ (x - t)) :=
        HasCompactSupport.finset_sum fun t _ ↦
          (hsupp.comp_homeomorph (Homeomorph.subRight t)).mul_left
      convert hsum using 1
      ext x; simp [hu_def]
    exact h1.comp_left Complex.ofReal_zero
  let δ : ℝ :=
    if hR : (Finset.univ : Finset (Fin R)).Nonempty then
      (Finset.univ : Finset (Fin R)).inf' hR fun r ↦ (a r)⁻¹
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hR
    · exact (Finset.lt_inf'_iff hR).mpr fun r _ ↦ inv_pos.mpr (ha_pos r)
    · exact zero_lt_one
  have hδ_le (r : Fin R) : δ ≤ (a r)⁻¹ := by
    dsimp only [δ]; have hR : (Finset.univ : Finset (Fin R)).Nonempty := ⟨r, Finset.mem_univ r⟩
    rw [dite_eq_left hR]
    exact Finset.inf'_le (f := fun r ↦ (a r)⁻¹) (Finset.mem_univ r)
  have hFu_zero_Ioo : ∀ ξ ∈ Set.Ioo 0 δ, 𝓕 uℂ ξ = 0 := by
    intro ξ₀ hξ₀
    by_contra hne
    let z₀ : ℂ := (𝓕 uℂ ξ₀)⁻¹
    have hz₀_re : 0 < (z₀ * 𝓕 uℂ ξ₀).re := by simp [z₀, inv_mul_cancel₀ hne]
    have hF_cont : Continuous (𝓕 uℂ) :=
      ((differentiable_complexFourierIntegral huℂ_int huℂ_supp).continuous.comp
        Complex.continuous_ofReal).congr fun ξ ↦ complexFourierIntegral_ofReal uℂ ξ
    have hre_cont : Continuous (fun ξ : ℝ ↦ (z₀ * 𝓕 uℂ ξ).re) :=
      Complex.continuous_re.comp (continuous_const.mul hF_cont)
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp
      (Filter.inter_mem (isOpen_Ioo.mem_nhds hξ₀)
        (hre_cont.continuousAt.eventually (Ioi_mem_nhds hz₀_re)))
    let r : ℝ := r₀ / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    have hr_cb : ∀ ξ ∈ Metric.closedBall ξ₀ r, ξ ∈ Set.Ioo 0 δ ∧ 0 < (z₀ * 𝓕 uℂ ξ).re :=
      fun ξ hξ ↦ hr₀_ball ((Metric.mem_closedBall.mp hξ).trans_lt (half_lt_self hr₀_pos))
    let b : ContDiffBump ξ₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    let η : 𝓢(ℝ, ℂ) :=
      (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp b.contDiff)
    have hη_supp : ∀ ξ : ℝ, ξ ∉ Set.Ioo 0 δ → η ξ = 0 := fun ξ hnot ↦ by
      have h0 : b ξ = 0 := Function.notMem_support.mp fun hs ↦
        (fun hcb ↦ hnot (hr_cb ξ hcb).1) (Metric.ball_subset_closedBall (b.support_eq ▸ hs))
      change (b ξ : ℂ) = 0; simp [h0]
    have hint_ηu : ∫ ξ : ℝ, η ξ * 𝓕 uℂ ξ = 0 :=
      integral_schwartz_mul_u_eq_zero ha_pos hφ hsupp huℂ_int hpt hδ_le hη_supp
    have hre_zero : ∫ ξ : ℝ, b ξ * (z₀ * 𝓕 uℂ ξ).re = 0 := by
      have h1 : (∫ ξ : ℝ, z₀ * (η ξ * 𝓕 uℂ ξ)) = 0 := by
        rw [integral_const_mul, hint_ηu, mul_zero]
      have h2 := congrArg Complex.re h1
      have hint_int : Integrable (fun ξ : ℝ ↦ z₀ * (η ξ * 𝓕 uℂ ξ)) volume :=
        Continuous.integrable_of_hasCompactSupport
          (continuous_const.mul (η.continuous.mul hF_cont))
          ((b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right.mul_left)
      have hre_eq : (∫ ξ : ℝ, (z₀ * (η ξ * 𝓕 uℂ ξ)).re) = 0 := by
        change (∫ ξ : ℝ, RCLike.re (z₀ * (η ξ * 𝓕 uℂ ξ))) = 0
        rw [integral_re hint_int]
        simpa [RCLike.re] using h2
      refine (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)).trans hre_eq
      change b ξ * (z₀ * 𝓕 uℂ ξ).re = (z₀ * ((b ξ : ℂ) * 𝓕 uℂ ξ)).re
      rw [mul_left_comm, Complex.re_ofReal_mul]
    have hpos_int : 0 < ∫ ξ : ℝ, b ξ * (z₀ * 𝓕 uℂ ξ).re := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := ξ₀)
        (b.continuous.mul hre_cont) b.hasCompactSupport.mul_right (fun ξ ↦ ?_) ?_
      · by_cases hξ : ξ ∈ Metric.closedBall ξ₀ r
        · exact mul_nonneg b.nonneg (hr_cb ξ hξ).2.le
        · have h0 : b ξ = 0 := Function.notMem_support.mp fun hs ↦
            hξ (Metric.ball_subset_closedBall (b.support_eq ▸ hs))
          simp [h0]
      · refine ne_of_gt (mul_pos ?_ hz₀_re)
        rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr_pos).le)]
        exact one_pos
    exact hpos_int.ne' hre_zero
  by_contra hne
  obtain ⟨_, hdisc⟩ := isClosed_and_discreteTopology_setOf_fourier_eq_zero huℂ_int huℂ_supp hne
  have hmid : δ / 2 ∈ {ξ : ℝ | 𝓕 uℂ ξ = 0} :=
    hFu_zero_Ioo (δ / 2) ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  obtain ⟨U, hUopen, hUeq⟩ := discreteTopology_subtype_iff'.mp hdisc (δ / 2) hmid
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen (δ / 2)
    (by have : δ / 2 ∈ U ∩ {ξ : ℝ | 𝓕 uℂ ξ = 0} := by rw [hUeq]; exact rfl
        exact this.1)
  let ξ₁ : ℝ := δ / 2 + min (δ / 4) (ε / 2)
  have hξ₁_ne : ξ₁ ≠ δ / 2 := by
    have : 0 < min (δ / 4) (ε / 2) := lt_min (by positivity) (half_pos hε)
    dsimp only [ξ₁]; linarith
  have hξ₁_U : ξ₁ ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : 0 < min (δ / 4) (ε / 2) := lt_min (by positivity) (half_pos hε)
    have hle : min (δ / 4) (ε / 2) ≤ ε / 2 := min_le_right _ _
    rw [show ξ₁ - δ / 2 = min (δ / 4) (ε / 2) by dsimp only [ξ₁]; ring, abs_of_pos this]
    linarith)
  have hξ₁_Z : ξ₁ ∈ {ξ : ℝ | 𝓕 uℂ ξ = 0} :=
    hFu_zero_Ioo ξ₁
      ⟨by dsimp only [ξ₁]; linarith [lt_min (by positivity : (0 : ℝ) < δ / 4) (half_pos hε)],
       by dsimp only [ξ₁]; linarith [min_le_left (δ / 4) (ε / 2)]⟩
  exact hξ₁_ne (Set.mem_singleton_iff.mp (hUeq ▸ ⟨hξ₁_U, hξ₁_Z⟩))

private lemma tsum_eq_add_of_coset_decomp {φ : ℝ → ℝ} {T : Set ℝ}
    {R : ℕ} {a : Fin R → ℝ} {B : Fin R → Finset ℝ} {f₀ : ℝ →₀ ℤ}
    (ha_pos : ∀ r, 0 < a r) {M : ℝ} (hφ_out : ∀ y : ℝ, M < |y| → φ y = 0)
    (hlf_Icc : ∀ c d : ℝ, (T ∩ Set.Icc c d).Finite)
    (hEq : ∀ t : ℝ, (by classical exact if t ∈ T then (1 : ℤ) else 0) =
      (∑ r : Fin R, ∑ b ∈ B r,
        by classical exact if t ∈ arithProgSet (a r) b then (1 : ℤ) else 0) + f₀ t)
    (x : ℝ) :
    (∑' t : T, φ (x - t.1)) =
      (∑ r : Fin R, ∑ b ∈ B r, ∑' k : ℤ, φ (x - (a r * (k : ℝ) + b))) +
        ∑ t ∈ f₀.support, (f₀ t : ℝ) * φ (x - t) := by
  classical
  have hAP_fin (r : Fin R) (b : ℝ) :
      (arithProgSet (a r) b ∩ Set.Icc (x - M) (x + M)).Finite := by
    refine ((Set.finite_Icc ⌊(x - M - b) / a r⌋ ⌈(x + M - b) / a r⌉).image
      fun k : ℤ ↦ a r * (k : ℝ) + b).subset ?_
    rintro _ ⟨⟨k, rfl⟩, hlo, hhi⟩
    exact ⟨k, ⟨Int.floor_le_iff.mpr
      (by linarith [(div_le_iff₀ (ha_pos r)).mpr (by linarith : x - M - b ≤ k * a r)]),
      Int.le_ceil_iff.mpr
      (by linarith [(le_div_iff₀ (ha_pos r)).mpr (by linarith : k * a r ≤ x + M - b)])⟩, rfl⟩
  let Fx : Finset ℝ :=
    (hlf_Icc (x - M) (x + M)).toFinset ∪ f₀.support ∪
      Finset.univ.biUnion fun r : Fin R ↦ (B r).biUnion fun b ↦ (hAP_fin r b).toFinset
  have hT_sum : (∑' t : T, φ (x - t.1)) =
      ∑ t ∈ Fx, (if t ∈ T then (1 : ℝ) else 0) * φ (x - t) := by
    let FT : Finset T := Fx.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
    rw [tsum_eq_sum (s := FT) fun t ht ↦ hφ_out _ (by
      by_contra hle; push Not at hle; obtain ⟨hlo, hhi⟩ := abs_le.mp hle
      exact ht (Finset.mem_preimage.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        ((hlf_Icc (x - M) (x + M)).mem_toFinset.mpr ⟨t.2, by linarith, by linarith⟩)))))]
    have hpre := Finset.sum_preimage Subtype.val Fx (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun t ↦ (if t ∈ T then (1 : ℝ) else 0) * φ (x - t))
      (fun t _ hnot ↦ by
        have htT : t ∉ T := fun htT ↦ hnot ⟨⟨t, htT⟩, rfl⟩
        simp [htT])
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hpre
    simp [t.2]
  have hAP_sum (r : Fin R) (b : ℝ) (hb : b ∈ B r) :
      (∑' k : ℤ, φ (x - (a r * (k : ℝ) + b))) =
        ∑ t ∈ Fx, (if t ∈ arithProgSet (a r) b then (1 : ℝ) else 0) * φ (x - t) := by
    let fk : ℤ → ℝ := fun k ↦ a r * (k : ℝ) + b
    have hfk_inj : Function.Injective fk := fun k₁ k₂ h ↦
      Int.cast_injective (mul_left_cancel₀ (ha_pos r).ne' (by dsimp only [fk] at h; linarith))
    let FK : Finset ℤ := Fx.preimage fk (fun _ _ _ _ h ↦ hfk_inj h)
    rw [tsum_eq_sum (s := FK) fun k hk ↦ hφ_out _ (by
      by_contra hle; push Not at hle; obtain ⟨hlo, hhi⟩ := abs_le.mp hle
      exact hk (Finset.mem_preimage.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_biUnion.mpr ⟨b, hb,
          (hAP_fin r b).mem_toFinset.mpr
            ⟨mem_arithProgSet_iff.mpr ⟨k, rfl⟩, by linarith, by linarith⟩⟩⟩))))]
    have hpre := Finset.sum_preimage fk Fx (fun _ _ _ _ h ↦ hfk_inj h)
      (fun t ↦ (if t ∈ arithProgSet (a r) b then (1 : ℝ) else 0) * φ (x - t))
      (fun t _ hnot ↦ by
        have hmem : t ∉ arithProgSet (a r) b := fun h ↦ by
          obtain ⟨k, hk⟩ := mem_arithProgSet_iff.mp h
          exact hnot ⟨k, hk.symm⟩
        simp [hmem])
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hpre
    have hmem : fk k ∈ arithProgSet (a r) b := mem_arithProgSet_iff.mpr ⟨k, rfl⟩
    simp [fk, hmem]
  have hg_sum : (∑ r : Fin R, ∑ b ∈ B r, ∑' k : ℤ, φ (x - (a r * (k : ℝ) + b))) =
      ∑ t ∈ Fx,
        (∑ r : Fin R, ∑ b ∈ B r, if t ∈ arithProgSet (a r) b then (1 : ℝ) else 0) * φ (x - t) := by
    calc (∑ r : Fin R, ∑ b ∈ B r, ∑' k : ℤ, φ (x - (a r * (k : ℝ) + b)))
        = ∑ r : Fin R, ∑ b ∈ B r,
            ∑ t ∈ Fx, (if t ∈ arithProgSet (a r) b then (1 : ℝ) else 0) * φ (x - t) :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun b hb ↦ hAP_sum r b hb
      _ = ∑ t ∈ Fx, ∑ r : Fin R, ∑ b ∈ B r,
            (if t ∈ arithProgSet (a r) b then (1 : ℝ) else 0) * φ (x - t) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun t _ ↦ by simp_rw [← Finset.sum_mul]
  have hu_sum : (∑ t ∈ f₀.support, (f₀ t : ℝ) * φ (x - t)) =
      ∑ t ∈ Fx, (f₀ t : ℝ) * φ (x - t) :=
    Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left) fun t _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot]; simp
  rw [hT_sum, hg_sum, hu_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← add_mul]; congr 1
  have hcast : ((if t ∈ T then (1 : ℤ) else 0 : ℤ) : ℝ) =
      ((∑ r : Fin R, ∑ b ∈ B r, if t ∈ arithProgSet (a r) b then (1 : ℤ) else 0 : ℤ) : ℝ) +
        ((f₀ t : ℤ) : ℝ) := by exact_mod_cast hEq t
  simpa [apply_ite (Int.cast : ℤ → ℝ)] using hcast

private lemma fourier_sum_mul_fourier_phi_eq_zero {φ : ℝ → ℝ} (f₀ : ℝ →₀ ℤ)
    (hφ : Integrable φ volume)
    (huℂ_ae : (fun x : ℝ ↦ ((∑ t ∈ f₀.support, (f₀ t : ℝ) * φ (x - t) : ℝ) : ℂ)) =ᵐ[volume] 0)
    (ξ : ℝ) :
    (∑ t ∈ f₀.support, (f₀ t : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ))) *
      𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ = 0 := by
  let u : ℝ → ℝ := fun x ↦ ∑ t ∈ f₀.support, (f₀ t : ℝ) * φ (x - t)
  let φℂ : ℝ → ℂ := fun x ↦ (φ x : ℂ)
  have hφℂ_int : Integrable φℂ volume := hφ.ofReal
  have hF0 : (0 : ℂ) = 𝓕 (fun x : ℝ ↦ (u x : ℂ)) ξ := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    exact ((integral_congr_ae (huℂ_ae.mono fun x hx ↦ by simp [u, hx])).trans
      (integral_zero ℝ ℂ)).symm
  rw [Real.fourier_real_eq_integral_exp_smul] at hF0
  have hexpand : (fun x : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • (u x : ℂ)) =
      fun x ↦ ∑ t ∈ f₀.support,
        (f₀ t : ℂ) * (Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) * φℂ (x - t)) := by
    ext x
    simp only [u, φℂ, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hsum_int : ∀ t ∈ f₀.support, Integrable (fun x : ℝ ↦
      (f₀ t : ℂ) * (Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) * φℂ (x - t))) volume :=
    fun t _ ↦ by
      have hcont : Continuous (fun x : ℝ ↦
          (f₀ t : ℂ) * Complex.exp ((-2 * (Real.pi : ℂ) * (x : ℂ) * (ξ : ℂ)) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp
          (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).mul
            continuous_const))
      refine ((hφℂ_int.comp_sub_right t).norm.const_mul ‖(f₀ t : ℂ)‖).mono' ?_
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · exact (hcont.aestronglyMeasurable.mul
          (hφℂ_int.comp_sub_right t).aestronglyMeasurable).congr
          (Filter.Eventually.of_forall fun x ↦ by
            simp only [Pi.mul_apply]; push_cast; ring)
      · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hexpand, integral_finsetSum f₀.support hsum_int] at hF0
  rw [Finset.sum_mul]
  refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hF0.symm
  rw [integral_const_mul, mul_assoc]; congr 1
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  have hsh : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) * φℂ (x - t)) =
      ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * (y + t) * ξ) * Complex.I) * φℂ y := by
    have h0 := integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (y + t) * ξ) * Complex.I) * φℂ y) t
    rw [← h0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [sub_add_cancel]
  rw [hsh]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change Complex.exp (-2 * ↑Real.pi * Complex.I * ↑t * ↑ξ) *
      (Complex.exp (↑(-2 * Real.pi * y * ξ) * Complex.I) * φℂ y) =
    Complex.exp (↑(-2 * Real.pi * (y + t) * ξ) * Complex.I) * φℂ y
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- **Coset-ring to disjoint arithmetic progression reduction (`[KL96]` Part A).** If `T ⊆ ℝ` is a
countable set in the Boolean algebra of additive cosets and `φ : ℝ → ℝ` is a nonnegative (a.e.),
compactly supported integrable function that tiles `ℝ` at level `1` a.e. along `T`, then `T` is a
finite disjoint union of arithmetic progressions. -/
theorem isDisjointUnionArithProg_of_isBoolCombAddCosets_of_tilesAtLevelAE
    {φ : ℝ → ℝ} {T : Set ℝ} (hT_coset : IsBoolCombAddCosets T) (hT_cnt : T.Countable)
    (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ) (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1) :
    IsDisjointUnionArithProg T := by
  classical
  obtain ⟨M, _, hφ_out⟩ := exists_pos_bound_eq_zero_of_hasCompactSupport hsupp
  have hlf : ∀ x : ℝ, (T ∩ Set.Icc x (x + 1)).Finite :=
    finite_inter_Icc_of_tilesAtLevelAE hT_cnt hφ hsupp hnonneg htile
  obtain ⟨R, a, B, f₀, ha_pos, hEq⟩ :=
    exists_indicator_eq_sum_arithProg_add_finsupp_of_isBoolCombAddCosets hT_coset hlf
  have hlf_Icc : ∀ c d : ℝ, (T ∩ Set.Icc c d).Finite := fun c d ↦ by
    let n : ℕ := ⌈max (d - c) 0⌉₊ + 1
    refine ((Finset.range n).finite_toSet.biUnion fun k _ ↦ hlf (c + (k : ℝ))).subset ?_
    rintro x ⟨hxT, hcx, hxd⟩
    let k : ℕ := ⌊x - c⌋₊
    have hk_lt : k < n := by
      have h1 : (k : ℝ) ≤ x - c := Nat.floor_le (sub_nonneg.mpr hcx)
      have h2 : x - c ≤ (⌈max (d - c) 0⌉₊ : ℝ) :=
        (by linarith : x - c ≤ d - c).trans ((le_max_left _ _).trans (Nat.le_ceil _))
      have h3 : k ≤ ⌈max (d - c) 0⌉₊ := by exact_mod_cast h1.trans h2
      omega
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, hxT,
      by linarith [Nat.floor_le (sub_nonneg.mpr hcx)], by linarith [Nat.lt_floor_add_one (x - c)]⟩
  let u : ℝ → ℝ := fun x ↦ ∑ t ∈ f₀.support, (f₀ t : ℝ) * φ (x - t)
  have hpt_id (x : ℝ) := tsum_eq_add_of_coset_decomp (φ := φ) ha_pos hφ_out hlf_Icc hEq x
  have huℂ_ae : (fun x : ℝ ↦ (u x : ℂ)) =ᵐ[volume] 0 :=
    ae_zero_of_fourier_vanishes_on_Ioo f₀ ha_pos hφ hsupp rfl
      (htile.mono fun x hx ↦ by linarith [hpt_id x, hx.2])
  let φℂ : ℝ → ℂ := fun x ↦ (φ x : ℂ)
  have hφℂ_int : Integrable φℂ volume := hφ.ofReal
  have hφℂ_supp : HasCompactSupport φℂ := hsupp.comp_left Complex.ofReal_zero
  have hFu_factor := fourier_sum_mul_fourier_phi_eq_zero f₀ hφ huℂ_ae
  have hFφ0 : 𝓕 φℂ 0 ≠ 0 := by
    have hpos : 0 < ∫ x : ℝ, φ x := integral_pos_of_ae_tsum_eq_one hT_cnt hφ hnonneg htile
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    change (∫ x : ℝ, ((φ x : ℝ) : ℂ)) ≠ 0
    rw [integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hFφ_cont : Continuous (𝓕 φℂ) :=
    ((differentiable_complexFourierIntegral hφℂ_int hφℂ_supp).continuous.comp
      Complex.continuous_ofReal).congr fun ξ ↦ complexFourierIntegral_ofReal φℂ ξ
  obtain ⟨ρ, hρ_pos, hρ_ne⟩ := Metric.eventually_nhds_iff.mp
    (hFφ_cont.continuousAt.eventually_ne hFφ0)
  have hf₀_zero : f₀ = 0 := eq_zero_of_exp_sum_eq_zero_on_Ioo hρ_pos fun ξ hξ ↦
    (mul_eq_zero.mp (hFu_factor ξ)).resolve_right
      (hρ_ne (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hξ))
  have hEq0 : ∀ t : ℝ, (if t ∈ T then (1 : ℤ) else 0) =
      ∑ r : Fin R, ∑ b ∈ B r, if t ∈ arithProgSet (a r) b then (1 : ℤ) else 0 := fun t ↦ by
    have ht := hEq t
    simp only [hf₀_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero] at ht
    exact ht
  let idx : Finset (Σ r : Fin R, ℝ) := Finset.univ.sigma B
  let e : Fin idx.card ≃ idx := idx.equivFin.symm
  refine ⟨idx.card, fun j ↦ a (e j).1.1, fun j ↦ (e j).1.2, fun j ↦ ha_pos (e j).1.1, ?_, ?_⟩
  · intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    have hle1 : (∑ r : Fin R, ∑ b ∈ B r, if x ∈ arithProgSet (a r) b then (1 : ℤ) else 0) ≤ 1 := by
      rw [← hEq0 x]; split_ifs <;> omega
    have hsigma :
        (∑ r : Fin R, ∑ b ∈ B r, if x ∈ arithProgSet (a r) b then (1 : ℤ) else 0) =
          ∑ p ∈ idx, if x ∈ arithProgSet (a p.1) p.2 then (1 : ℤ) else 0 :=
      Finset.sum_sigma' Finset.univ B fun r b ↦
        if x ∈ arithProgSet (a r) b then (1 : ℤ) else 0
    have hge2 : (2 : ℤ) ≤ ∑ p ∈ idx, if x ∈ arithProgSet (a p.1) p.2 then (1 : ℤ) else 0 := by
      have hpair : ({(e i).1, (e j).1} : Finset (Σ r : Fin R, ℝ)) ⊆ idx := fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact (e i).2
        · rw [Finset.mem_singleton.mp hp']; exact (e j).2
      have hxi' : x ∈ arithProgSet (a (e i).1.1) (e i).1.2 := hxi
      have hxj' : x ∈ arithProgSet (a (e j).1.1) (e j).1.2 := hxj
      have hsum_pair :
          (∑ p ∈ ({(e i).1, (e j).1} : Finset (Σ r : Fin R, ℝ)),
            if x ∈ arithProgSet (a p.1) p.2 then (1 : ℤ) else 0) = 2 := by
        rw [Finset.sum_pair hne, ite_eq_left hxi', ite_eq_left hxj']; norm_num
      exact hsum_pair ▸ Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ ↦ by
        split_ifs <;> omega
    omega
  · ext x; simp only [Set.mem_iUnion]
    have hsigma :
        (∑ r : Fin R, ∑ b ∈ B r, if x ∈ arithProgSet (a r) b then (1 : ℤ) else 0) =
          ∑ p ∈ idx, if x ∈ arithProgSet (a p.1) p.2 then (1 : ℤ) else 0 :=
      Finset.sum_sigma' Finset.univ B fun r b ↦
        if x ∈ arithProgSet (a r) b then (1 : ℤ) else 0
    constructor
    · intro hxT
      have hpos : (0 : ℤ) < ∑ p ∈ idx, if x ∈ arithProgSet (a p.1) p.2 then (1 : ℤ) else 0 := by
        rw [← hsigma, ← hEq0 x, ite_eq_left hxT]; omega
      obtain ⟨p, hp, hxp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hxmem : x ∈ arithProgSet (a p.1) p.2 := by
        by_contra hnot; exact hxp (ite_eq_right hnot)
      exact ⟨e.symm ⟨p, hp⟩, by
        have hxmem' : x ∈ arithProgSet (a (e (e.symm ⟨p, hp⟩)).1.1) (e (e.symm ⟨p, hp⟩)).1.2 := by
          simpa only [Equiv.apply_symm_apply] using hxmem
        exact hxmem'⟩
    · rintro ⟨j, hxj⟩; by_contra hxnotT
      have hge1 : (1 : ℤ) ≤ ∑ p ∈ idx, if x ∈ arithProgSet (a p.1) p.2 then (1 : ℤ) else 0 := by
        have hxj' : x ∈ arithProgSet (a (e j).1.1) (e j).1.2 := hxj
        have hterm : (1 : ℤ) ≤ if x ∈ arithProgSet (a (e j).1.1) (e j).1.2 then 1 else 0 := by
          rw [ite_eq_left hxj']
        refine hterm.trans (Finset.single_le_sum (f := fun p : Σ r : Fin R, ℝ ↦
          if x ∈ arithProgSet (a p.1) p.2 then (1 : ℤ) else 0)
          (fun p _ ↦ by by_cases hp : x ∈ arithProgSet (a p.1) p.2 <;> simp [hp]) (e j).2)
      have h0 := hEq0 x; rw [ite_eq_right hxnotT, hsigma] at h0; omega

/-- Combining `isDisjointUnionArithProg_of_isBoolCombAddCosets_of_tilesAtLevelAE` with uniform
discreteness yields `IsPeriodicSet T` via Kronecker commensurability. -/
theorem isPeriodicSet_of_isBoolCombAddCosets_of_tilesAtLevelAE_of_uniformlyDiscrete
    {φ : ℝ → ℝ} {T : Set ℝ} (hT_coset : IsBoolCombAddCosets T) (hT_cnt : T.Countable)
    (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ) (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1)
    (hud : ∃ δ > 0, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ |x - y|) :
    IsPeriodicSet T :=
  isPeriodicSet_of_isDisjointUnionArithProg_of_uniformlyDiscrete
    (isDisjointUnionArithProg_of_isBoolCombAddCosets_of_tilesAtLevelAE
      hT_coset hT_cnt hφ hsupp hnonneg htile) hud

end MeasureTheory
