module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# High-Rate Scalar Rounding Asymptotics

Asymptotic second-moment and discrete Shannon-entropy limits for high-resolution nearest-integer
scalar rounding `round (W / β + e)` as `β → 0⁺`, where `W ∼ N(0, v)` (`v > 0`) and `e` is an
independent real-valued random variable, formalized under standard Lean axioms.

## Main declarations

- `InformationTheory.sub_round_eq_fract_sub_half`, `InformationTheory.abs_sub_round_le_half`:
  pointwise rounding-residual identities and uniform `1 / 2` bound.
- `InformationTheory.tendsto_integral_fract_sub_half_sq`,
  `InformationTheory.tendsto_integral_fract_sub_half_sq_family`,
  `InformationTheory.tendsto_integral_sub_round_sq`,
  `InformationTheory.tendsto_integral_sub_round_sq_family`: high-rate convergence of the
  quantization-error second moment `E[(W / β + e - round (W / β + e))²]` to `1 / 12` as `β → 0⁺`.
- `InformationTheory.tendsto_tsum_negMulLog_round_add_log`,
  `InformationTheory.tendsto_tsum_negMulLog_round_add_log_family`,
  `InformationTheory.tendsto_shannonEntropy_round_add_log`,
  `InformationTheory.tendsto_shannonEntropy_round_add_log_family`: high-rate convergence of
  `H₂(round (W / β + e)) + log₂ β` to `2⁻¹ log₂(2πev)` under bounded independent interference `e`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace InformationTheory

section RoundingIdentities

/-- Pointwise identity expressing the nearest-integer rounding residual `x - round x` in terms of
the shifted fractional part `Int.fract (x + 1 / 2) - 1 / 2`. -/
theorem sub_round_eq_fract_sub_half (x : ℝ) :
    x - (round x : ℝ) = Int.fract (x + 1 / 2) - 1 / 2 := by
  rw [round_eq, ← Int.self_sub_floor]
  ring

/-- Every real number lies within distance `1 / 2` of its nearest-integer rounding `round x`. -/
theorem abs_sub_round_le_half (x : ℝ) : |x - (round x : ℝ)| ≤ 1 / 2 :=
  abs_sub_round x

private lemma measurable_round : Measurable (round : ℝ → ℤ) := by
  have hfn : (round : ℝ → ℤ) = fun x : ℝ ↦ ⌊x + 1 / 2⌋ := funext round_eq
  rw [hfn]
  exact Int.measurable_floor.comp (measurable_id.add_const (1 / 2))

private def roundBin (β t : ℝ) (k : ℤ) : Set ℝ :=
  Set.Ico (((k : ℝ) - t - 1 / 2) * β) (((k : ℝ) - t + 1 / 2) * β)

private lemma measurableSet_roundBin (β t : ℝ) (k : ℤ) : MeasurableSet (roundBin β t k) :=
  measurableSet_Ico

private lemma roundBin_eq_preimage {β : ℝ} (hβ : 0 < β) (t : ℝ) (k : ℤ) :
    roundBin β t k = (fun x : ℝ ↦ round (x / β + t)) ⁻¹' {k} := by
  ext x
  simp only [roundBin, Set.mem_Ico, Set.mem_preimage, Set.mem_singleton_iff, round_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (k : ℝ) - 1 / 2 - t ≤ x / β := (le_div_iff₀ hβ).mpr (by linarith)
    have h2' : x / β < (k : ℝ) + 1 / 2 - t := (div_lt_iff₀ hβ).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have h1' : ((k : ℝ) - 1 / 2 - t) * β ≤ x := (le_div_iff₀ hβ).mp (by linarith)
    have h2' : x < ((k : ℝ) + 1 / 2 - t) * β := (div_lt_iff₀ hβ).mp (by linarith)
    exact ⟨by linarith, by linarith⟩

private lemma pairwise_disjoint_roundBin {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    Pairwise fun i j ↦ Disjoint (roundBin β t i) (roundBin β t j) := by
  intro i j hij
  rw [roundBin_eq_preimage hβ t i, roundBin_eq_preimage hβ t j, Set.disjoint_left]
  intro x hxi hxj
  exact hij (hxi.symm.trans hxj)

private lemma iUnion_roundBin {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    (⋃ k : ℤ, roundBin β t k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨round (x / β + t), ?_⟩
  rw [roundBin_eq_preimage hβ t]
  rfl

private lemma volume_roundBin (β t : ℝ) (k : ℤ) :
    volume (roundBin β t k) = ENNReal.ofReal β := by
  rw [roundBin, Real.volume_Ico]
  congr 1
  ring

private lemma volume_real_roundBin {β : ℝ} (hβ : 0 < β) (t : ℝ) (k : ℤ) :
    (volume).real (roundBin β t k) = β := by
  rw [Measure.real, volume_roundBin β t k, ENNReal.toReal_ofReal hβ.le]

private lemma aemeasurable_of_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hW : Measure.map W P = gaussianReal 0 v.toNNReal) : AEMeasurable W P := by
  by_contra hnot
  have hmap := Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero P)
  rw [hW] at hmap
  set c : ℝ := Classical.ofNonempty
  have h1 : (gaussianReal 0 v.toNNReal) {c} = 1 := by
    rw [hmap]
    simp
  have h0 : (gaussianReal 0 v.toNNReal) {c} = 0 :=
    gaussianReal_absolutelyContinuous 0 (Real.toNNReal_pos.mpr hv).ne'
      (MeasureTheory.measure_singleton c)
  exact one_ne_zero (h1.symm.trans h0)

end RoundingIdentities

section SecondMomentLimit

private def fractSqKernel (u : ℝ) : ℝ :=
  (Int.fract (u + 1 / 2) - 1 / 2) ^ 2

private lemma fractSqKernel_nonneg (u : ℝ) : 0 ≤ fractSqKernel u :=
  sq_nonneg _

private lemma fractSqKernel_le_quarter (u : ℝ) : fractSqKernel u ≤ 1 / 4 := by
  have h0 : 0 ≤ Int.fract (u + 1 / 2) := Int.fract_nonneg _
  have h1 : Int.fract (u + 1 / 2) < 1 := Int.fract_lt_one _
  have hsq : (Int.fract (u + 1 / 2) - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have hq : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
  exact hsq.trans_eq hq

private lemma measurable_fractSqKernel : Measurable fractSqKernel :=
  ((measurable_fract.comp (measurable_id.add_const (1 / 2))).sub_const (1 / 2)).pow_const 2

private lemma intervalIntegral_fract_sub_half_sq_zero_one :
    (∫ u in (0 : ℝ)..1, (Int.fract u - 1 / 2) ^ 2) = 1 / 12 := by
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.uIoc (0 : ℝ) 1 →
      (Int.fract u - 1 / 2) ^ 2 = (u - 1 / 2) ^ 2 := by
    rw [Set.uIoc_of_le zero_le_one]
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hne] with u hu_ne ⟨hu0, hu1⟩
    rw [Int.fract_eq_self.mpr ⟨hu0.le, lt_of_le_of_ne hu1 hu_ne⟩]
  rw [intervalIntegral.integral_congr_ae hae]
  have hshift := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (1 / 2 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  have hpow : (∫ u in (0 - 1 / 2 : ℝ)..(1 - 1 / 2), u ^ 2) = 1 / 12 := by
    rw [integral_pow 2]
    norm_num
  exact hshift.trans hpow

private lemma setIntegral_roundBin_fractSqKernel {β : ℝ} (hβ : 0 < β) (t : ℝ) (k : ℤ) :
    (∫ x in roundBin β t k, fractSqKernel (x / β + t)) = β / 12 := by
  set a : ℝ := ((k : ℝ) - t - 1 / 2) * β
  set b : ℝ := ((k : ℝ) - t + 1 / 2) * β
  have hab : a ≤ b := by
    dsimp only [a, b]
    nlinarith
  rw [roundBin, Measure.restrict_congr_set (α := ℝ) (μ := volume) Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab]
  have hcomp := intervalIntegral.integral_comp_div_add
    (fun u : ℝ ↦ (Int.fract u - 1 / 2) ^ 2) hβ.ne' (t + 1 / 2) (a := a) (b := b)
  have ha_eq : a / β + (t + 1 / 2) = (k : ℝ) := by
    dsimp only [a]
    field_simp [hβ.ne']
    ring
  have hb_eq : b / β + (t + 1 / 2) = (k : ℝ) + 1 := by
    dsimp only [b]
    field_simp [hβ.ne']
    ring
  have hfun : (fun x : ℝ ↦ fractSqKernel (x / β + t)) =
      fun x : ℝ ↦ (Int.fract (x / β + (t + 1 / 2)) - 1 / 2) ^ 2 := funext fun x ↦ by
    simp only [fractSqKernel, add_assoc]
  rw [hfun, hcomp, ha_eq, hb_eq, smul_eq_mul]
  have hadd := intervalIntegral.integral_comp_add_right
    (fun u : ℝ ↦ (Int.fract u - 1 / 2) ^ 2) (k : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [zero_add, Int.fract_add_intCast] at hadd
  rw [add_comm (1 : ℝ) (k : ℝ)] at hadd
  rw [← hadd, intervalIntegral_fract_sub_half_sq_zero_one]
  ring

private lemma uniform_tendsto_compactSupport_fractSqKernel {g : ℝ → ℝ}
    (hg_supp : HasCompactSupport g) (hg_cont : Continuous g) (hg_int : Integrable g volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ β ∈ Set.Ioo 0 δ, ∀ t : ℝ,
      |(∫ x, g x * fractSqKernel (x / β + t)) - (1 / 12) * (∫ x, g x)| ≤ ε := by
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hg_supp.isBounded
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hg_zero : ∀ x : ℝ, M < |x| → g x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hx_supp ↦ by
      have hxb := hM₀ hx_supp
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxb
      linarith [le_max_left M₀ 1]
  set ε' : ℝ := ε / (2 * M + 7)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp
    (hg_supp.uniformContinuous_of_continuous hg_cont) ε' hε'
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun β hβ t ↦ ?_⟩
  have hβ_pos : 0 < β := hβ.1
  have hβ_lt_δ₁ : β < δ₁ := lt_of_lt_of_le hβ.2 (min_le_left δ₁ 1)
  have hβ_lt_one : β < 1 := lt_of_lt_of_le hβ.2 (min_le_right δ₁ 1)
  have hgK_int : Integrable (fun x ↦ g x * fractSqKernel (x / β + t)) volume := by
    refine (hg_int.norm.const_mul (1 / 4)).mono'
      (hg_cont.measurable.mul (measurable_fractSqKernel.comp
        ((measurable_id.div_const β).add_const t))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (fractSqKernel_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (fractSqKernel_le_quarter _) (norm_nonneg _)
  have hsplit_gK := MeasureTheory.integral_iUnion (measurableSet_roundBin β t)
    (pairwise_disjoint_roundBin hβ_pos t)
    (by rw [iUnion_roundBin hβ_pos t]; exact hgK_int.integrableOn)
  have hsplit_g := MeasureTheory.integral_iUnion (measurableSet_roundBin β t)
    (pairwise_disjoint_roundBin hβ_pos t)
    (by rw [iUnion_roundBin hβ_pos t]; exact hg_int.integrableOn)
  rw [iUnion_roundBin hβ_pos t, setIntegral_univ] at hsplit_gK hsplit_g
  set lo : ℤ := ⌊-(M + 1) / β + t - 1⌋
  set hi : ℤ := ⌈(M + 1) / β + t + 1⌉
  set S : Finset ℤ := Finset.Icc lo hi
  have hout : ∀ k ∉ S, ∀ x ∈ roundBin β t k, g x = 0 := fun k hk x hx ↦ by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk_lo | hk_hi
    · have hk1 : (k : ℝ) ≤ (lo : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hk_lo
      have hlo_le : (lo : ℝ) ≤ -(M + 1) / β + t - 1 := Int.floor_le _
      have hx_lt : x < ((k : ℝ) - t + 1 / 2) * β := hx.2
      have hbound : ((k : ℝ) - t + 1 / 2) * β ≤ -(M + 1) - 3 / 2 * β := by
        have hk_le : (k : ℝ) - t + 1 / 2 ≤ -(M + 1) / β - 3 / 2 := by linarith
        calc ((k : ℝ) - t + 1 / 2) * β ≤ (-(M + 1) / β - 3 / 2) * β :=
              mul_le_mul_of_nonneg_right hk_le hβ_pos.le
          _ = -(M + 1) - 3 / 2 * β := by field_simp [hβ_pos.ne']
      have hx_neg : x < -M := by linarith
      exact hg_zero x (by rw [abs_of_neg (by linarith)]; linarith)
    · have hk1 : (hi : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk_hi
      have hhi_ge : (M + 1) / β + t + 1 ≤ (hi : ℝ) := Int.le_ceil _
      have hx_ge : ((k : ℝ) - t - 1 / 2) * β ≤ x := hx.1
      have hbound : (M + 1) + 3 / 2 * β ≤ ((k : ℝ) - t - 1 / 2) * β := by
        have hk_ge : (M + 1) / β + 3 / 2 ≤ (k : ℝ) - t - 1 / 2 := by linarith
        calc (M + 1) + 3 / 2 * β = ((M + 1) / β + 3 / 2) * β := by field_simp [hβ_pos.ne']
          _ ≤ ((k : ℝ) - t - 1 / 2) * β := mul_le_mul_of_nonneg_right hk_ge hβ_pos.le
      have hx_pos : M < x := by linarith
      exact hg_zero x (by rw [abs_of_pos (by linarith)]; exact hx_pos)
  have hsum_gK : (∫ x, g x * fractSqKernel (x / β + t)) =
      ∑ k ∈ S, ∫ x in roundBin β t k, g x * fractSqKernel (x / β + t) := by
    rw [hsplit_gK]
    exact tsum_eq_sum fun k hk ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [hout k hk x hx, zero_mul]
  have hsum_g : (∫ x, g x) = ∑ k ∈ S, ∫ x in roundBin β t k, g x := by
    rw [hsplit_g]
    exact tsum_eq_sum fun k hk ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hout k hk x hx
  have hbin_bound : ∀ k ∈ S,
      |(∫ x in roundBin β t k, g x * fractSqKernel (x / β + t)) -
        (1 / 12) * (∫ x in roundBin β t k, g x)| ≤ ε' * β := fun k _ ↦ by
    set c : ℝ := ((k : ℝ) - t) * β
    have hbin_meas := measurableSet_roundBin β t k
    have hbin_vol : volume (roundBin β t k) < ∞ := by
      rw [volume_roundBin β t k]
      exact ENNReal.ofReal_lt_top
    have hInt_c : IntegrableOn (fun _ : ℝ ↦ g c) (roundBin β t k) volume :=
      integrableOn_const (hs := hbin_vol.ne)
    have hInt_g_bin : IntegrableOn g (roundBin β t k) volume := hg_int.integrableOn
    have hInt_gK_bin : IntegrableOn (fun x ↦ g x * fractSqKernel (x / β + t))
        (roundBin β t k) volume := hgK_int.integrableOn
    have hInt_K_bin : IntegrableOn (fun x ↦ fractSqKernel (x / β + t))
        (roundBin β t k) volume := by
      refine IntegrableOn.of_bound hbin_vol
        (measurable_fractSqKernel.comp
          ((measurable_id.div_const β).add_const t)).aestronglyMeasurable
        (1 / 4) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (fractSqKernel_nonneg _)]
      exact fractSqKernel_le_quarter _
    have hInt_cK_bin : IntegrableOn (fun x ↦ g c * fractSqKernel (x / β + t))
        (roundBin β t k) volume := hInt_K_bin.const_mul (g c)
    have h_const_K : (∫ x in roundBin β t k, g c * fractSqKernel (x / β + t)) =
        g c * (β / 12) := by
      rw [integral_const_mul, setIntegral_roundBin_fractSqKernel hβ_pos t k]
    have h_const_g : (1 / 12 : ℝ) * (∫ x in roundBin β t k, g c) = g c * (β / 12) := by
      rw [setIntegral_const, volume_real_roundBin hβ_pos t k, smul_eq_mul]
      ring
    have hdiff_uc : ∀ x ∈ roundBin β t k, |g x - g c| ≤ ε' := fun x hx ↦ by
      have hdist : dist x c < δ₁ := by
        rw [Real.dist_eq]
        have hx1 : ((k : ℝ) - t - 1 / 2) * β ≤ x := hx.1
        have hx2 : x < ((k : ℝ) - t + 1 / 2) * β := hx.2
        have habs : |x - c| ≤ β / 2 := abs_sub_le_iff.mpr
          ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
        linarith
      exact (huc hdist).le
    have h1 : |(∫ x in roundBin β t k, g x * fractSqKernel (x / β + t)) - g c * (β / 12)| ≤
        (ε' / 4) * β := by
      rw [← h_const_K, ← integral_sub hInt_gK_bin hInt_cK_bin, ← Real.norm_eq_abs]
      calc ‖∫ x in roundBin β t k, (g x * fractSqKernel (x / β + t) -
              g c * fractSqKernel (x / β + t))‖
          ≤ ∫ x in roundBin β t k, ‖g x * fractSqKernel (x / β + t) -
              g c * fractSqKernel (x / β + t)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in roundBin β t k, (ε' / 4 : ℝ) := by
              refine setIntegral_mono_on (hInt_gK_bin.sub hInt_cK_bin).norm
                (integrableOn_const (hs := hbin_vol.ne)) hbin_meas fun x hx ↦ ?_
              rw [← sub_mul, norm_mul, Real.norm_eq_abs,
                Real.norm_of_nonneg (fractSqKernel_nonneg (x / β + t))]
              calc |g x - g c| * fractSqKernel (x / β + t)
                  ≤ ε' * fractSqKernel (x / β + t) :=
                      mul_le_mul_of_nonneg_right (hdiff_uc x hx) (fractSqKernel_nonneg _)
                _ ≤ ε' * (1 / 4) :=
                      mul_le_mul_of_nonneg_left (fractSqKernel_le_quarter _) hε'.le
                _ = ε' / 4 := by ring
        _ = (ε' / 4) * β := by
              rw [setIntegral_const, volume_real_roundBin hβ_pos t k, smul_eq_mul, mul_comm]
    have h2 : |(1 / 12 : ℝ) * (∫ x in roundBin β t k, g x) - g c * (β / 12)| ≤
        (ε' / 12) * β := by
      rw [← h_const_g, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 12),
        ← integral_sub hInt_g_bin hInt_c]
      have hsub_le : |∫ x in roundBin β t k, (g x - g c)| ≤ ε' * β := by
        rw [← Real.norm_eq_abs]
        calc ‖∫ x in roundBin β t k, (g x - g c)‖
            ≤ ∫ x in roundBin β t k, ‖g x - g c‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in roundBin β t k, ε' :=
                setIntegral_mono_on (hInt_g_bin.sub hInt_c).norm
                  (integrableOn_const (hs := hbin_vol.ne)) hbin_meas fun x hx ↦ hdiff_uc x hx
          _ = ε' * β := by
                rw [setIntegral_const, volume_real_roundBin hβ_pos t k, smul_eq_mul, mul_comm]
      nlinarith
    have htri := abs_sub_le
      (∫ x in roundBin β t k, g x * fractSqKernel (x / β + t))
      (g c * (β / 12))
      ((1 / 12 : ℝ) * ∫ x in roundBin β t k, g x)
    rw [abs_sub_comm (g c * (β / 12)) ((1 / 12 : ℝ) * ∫ x in roundBin β t k, g x)] at htri
    linarith [mul_pos hε' hβ_pos]
  have hlo_le_hi : lo ≤ hi := by
    have hpos : 0 < (M + 1) / β := div_pos (by linarith) hβ_pos
    have hneg : -(M + 1) / β = -((M + 1) / β) := neg_div _ _
    have hlt : -(M + 1) / β + t - 1 < (M + 1) / β + t + 1 := by linarith
    exact_mod_cast (Int.floor_le (-(M + 1) / β + t - 1)).trans
      (hlt.le.trans (Int.le_ceil ((M + 1) / β + t + 1)))
  have hcard_mul_β : (S.card : ℝ) * β ≤ 2 * M + 7 := by
    have hcard : (S.card : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ hi + 1 - lo := by omega
      have hcast : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hnn
      exact_mod_cast hcast
    have hhi_lt : (hi : ℝ) < (M + 1) / β + t + 2 := by
      have h := Int.ceil_lt_add_one ((M + 1) / β + t + 1)
      linarith
    have hlo_gt : -(M + 1) / β + t - 2 < (lo : ℝ) := by
      have h := Int.sub_one_lt_floor (-(M + 1) / β + t - 1)
      linarith
    have hneg : -(M + 1) / β = -((M + 1) / β) := neg_div _ _
    have htwo : 2 * (M + 1) / β = 2 * ((M + 1) / β) := mul_div_assoc _ _ _
    have hcard_lt : (S.card : ℝ) < 2 * (M + 1) / β + 5 := by
      rw [hcard]
      linarith
    calc (S.card : ℝ) * β ≤ (2 * (M + 1) / β + 5) * β :=
          mul_le_mul_of_nonneg_right hcard_lt.le hβ_pos.le
      _ = 2 * (M + 1) + 5 * β := by field_simp [hβ_pos.ne']
      _ ≤ 2 * M + 7 := by linarith
  calc |(∫ x, g x * fractSqKernel (x / β + t)) - (1 / 12) * (∫ x, g x)|
      = |∑ k ∈ S, ((∫ x in roundBin β t k, g x * fractSqKernel (x / β + t)) -
          (1 / 12) * (∫ x in roundBin β t k, g x))| := by
            rw [hsum_gK, hsum_g, Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ k ∈ S, |(∫ x in roundBin β t k, g x * fractSqKernel (x / β + t)) -
          (1 / 12) * (∫ x in roundBin β t k, g x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, ε' * β := Finset.sum_le_sum hbin_bound
    _ = ε' * ((S.card : ℝ) * β) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ε' * (2 * M + 7) := mul_le_mul_of_nonneg_left hcard_mul_β hε'.le
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma uniform_tendsto_gaussian_fractSqKernel {v : ℝ} (hv : 0 < v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ β ∈ Set.Ioo 0 δ, ∀ t : ℝ,
      |(∫ x, fractSqKernel (x / β + t) ∂gaussianReal 0 v.toNNReal) - 1 / 12| ≤ ε := by
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  set φ : ℝ → ℝ := gaussianPDFReal 0 v.toNNReal
  have hφ_int : Integrable φ volume := integrable_gaussianPDFReal 0 v.toNNReal
  have hφ_one : (∫ x, φ x) = 1 := integral_gaussianPDFReal_eq_one 0 hv_ne
  obtain ⟨g, hg_supp, hg_approx, hg_cont, hg_int⟩ :=
    hφ_int.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 2)
  obtain ⟨δ, hδ, hg_unif⟩ :=
    uniform_tendsto_compactSupport_fractSqKernel hg_supp hg_cont hg_int (by positivity : 0 < ε / 2)
  refine ⟨δ, hδ, fun β hβ t ↦ ?_⟩
  have hβ_pos : 0 < β := hβ.1
  have hgauss_eq : (∫ x, fractSqKernel (x / β + t) ∂gaussianReal 0 v.toNNReal) =
      ∫ x, φ x * fractSqKernel (x / β + t) := by
    rw [integral_gaussianReal_eq_integral_smul hv_ne]
    rfl
  have hK_meas : Measurable (fun x : ℝ ↦ fractSqKernel (x / β + t)) :=
    measurable_fractSqKernel.comp ((measurable_id.div_const β).add_const t)
  have hφK_int : Integrable (fun x ↦ φ x * fractSqKernel (x / β + t)) volume := by
    refine (hφ_int.norm.const_mul (1 / 4)).mono'
      (hφ_int.aestronglyMeasurable.mul hK_meas.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (fractSqKernel_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (fractSqKernel_le_quarter _) (norm_nonneg _)
  have hgK_int : Integrable (fun x ↦ g x * fractSqKernel (x / β + t)) volume := by
    refine (hg_int.norm.const_mul (1 / 4)).mono'
      (hg_int.aestronglyMeasurable.mul hK_meas.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (fractSqKernel_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (fractSqKernel_le_quarter _) (norm_nonneg _)
  have hdiff_approx : |(∫ x, φ x * fractSqKernel (x / β + t)) -
      (∫ x, g x * fractSqKernel (x / β + t))| ≤ ε / 8 := by
    rw [← integral_sub hφK_int hgK_int, ← Real.norm_eq_abs]
    calc ‖∫ x, (φ x * fractSqKernel (x / β + t) - g x * fractSqKernel (x / β + t))‖
        ≤ ∫ x, ‖φ x * fractSqKernel (x / β + t) - g x * fractSqKernel (x / β + t)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ x, (1 / 4 : ℝ) * ‖φ x - g x‖ := by
            refine integral_mono (hφK_int.sub hgK_int).norm ((hφ_int.sub hg_int).norm.const_mul _)
              fun x ↦ ?_
            rw [← sub_mul, norm_mul, Real.norm_of_nonneg (fractSqKernel_nonneg _), mul_comm]
            exact mul_le_mul_of_nonneg_right (fractSqKernel_le_quarter _) (norm_nonneg _)
      _ = (1 / 4 : ℝ) * ∫ x, ‖φ x - g x‖ := integral_const_mul _ _
      _ ≤ (1 / 4 : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_left hg_approx (by positivity)
      _ = ε / 8 := by ring
  have hdiff_g : |(1 / 12 : ℝ) * (∫ x, g x) - 1 / 12| ≤ ε / 24 := by
    have h12 : (1 / 12 : ℝ) * (∫ x, g x) - 1 / 12 = (1 / 12 : ℝ) * ∫ x, (g x - φ x) := by
      rw [integral_sub hg_int hφ_int, hφ_one]
      ring
    rw [h12, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 12)]
    have hle : |∫ x, (g x - φ x)| ≤ ε / 2 := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ x, (g x - φ x)‖
          ≤ ∫ x, ‖g x - φ x‖ := norm_integral_le_integral_norm _
        _ = ∫ x, ‖φ x - g x‖ := integral_congr_ae (ae_of_all _ fun x ↦ norm_sub_rev (g x) (φ x))
        _ ≤ ε / 2 := hg_approx
    linarith
  have htri1 := abs_sub_le
    (∫ x, φ x * fractSqKernel (x / β + t))
    (∫ x, g x * fractSqKernel (x / β + t))
    ((1 / 12 : ℝ) * (∫ x, g x))
  have htri2 := abs_sub_le
    (∫ x, φ x * fractSqKernel (x / β + t))
    ((1 / 12 : ℝ) * (∫ x, g x))
    (1 / 12 : ℝ)
  rw [hgauss_eq]
  linarith [hg_unif β hβ t]

/-- **High-rate fractional-part second moment limit (family version)**: for `W ∼ N(0, v)`
(`v > 0`) and a family `e : ℝ → Ω → ℝ` of measurable real-valued random variables each
independent of `W`, `E[(Int.fract (W / β + e β + 1 / 2) - 1 / 2)²] → 1 / 12` as `β → 0⁺`. -/
theorem tendsto_integral_fract_sub_half_sq_family
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} {e : ℝ → Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hW : Measure.map W P = gaussianReal 0 v.toNNReal)
    (he : ∀ β : ℝ, 0 < β → Measurable (e β))
    (hind : ∀ β : ℝ, 0 < β → IndepFun W (e β) P) :
    Filter.Tendsto
      (fun β : ℝ ↦ ∫ ω, (Int.fract (W ω / β + e β ω + 1 / 2) - 1 / 2) ^ 2 ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 12 : ℝ)) := by
  have hWa : AEMeasurable W P := aemeasurable_of_map_eq_gaussianReal hv hW
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := uniform_tendsto_gaussian_fractSqKernel hv (half_pos hε)
  refine ⟨δ, hδ, fun β hβ_pos hβ_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hβ_pos] at hβ_dist
  have hprod : P.map (fun ω ↦ (W ω, e β ω)) =
      (gaussianReal 0 v.toNNReal).prod (P.map (e β)) := by
    rw [(hind β hβ_pos).map_prod_eq_prod_map_map hWa (he β hβ_pos).aemeasurable, hW]
  set F : ℝ × ℝ → ℝ := fun q ↦ fractSqKernel (q.1 / β + q.2)
  have hF_meas : Measurable F :=
    measurable_fractSqKernel.comp ((measurable_fst.div_const β).add measurable_snd)
  have hF_int : Integrable F ((gaussianReal 0 v.toNNReal).prod (P.map (e β))) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (1 / 4) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (fractSqKernel_nonneg _)]
    exact fractSqKernel_le_quarter _
  have hint_eq : (∫ ω, (Int.fract (W ω / β + e β ω + 1 / 2) - 1 / 2) ^ 2 ∂P) =
      ∫ t, (∫ x, fractSqKernel (x / β + t) ∂gaussianReal 0 v.toNNReal) ∂(P.map (e β)) := by
    change (∫ ω, F (W ω, e β ω) ∂P) = _
    rw [← integral_map (hWa.prodMk (he β hβ_pos).aemeasurable)
      (hprod ▸ hF_meas.stronglyMeasurable.aestronglyMeasurable), hprod, integral_prod_symm F hF_int]
  rw [Real.dist_eq, hint_eq]
  have h_one_twelfth : (1 / 12 : ℝ) = ∫ _ : ℝ, (1 / 12 : ℝ) ∂(P.map (e β)) := by
    simp
  have h_int_t : Integrable (fun t ↦ ∫ x, fractSqKernel (x / β + t) ∂gaussianReal 0 v.toNNReal)
      (P.map (e β)) := hF_int.integral_prod_right
  rw [h_one_twelfth, ← integral_sub h_int_t (integrable_const (1 / 12 : ℝ)), ← Real.norm_eq_abs]
  have hle : ‖∫ t, ((∫ x, fractSqKernel (x / β + t) ∂gaussianReal 0 v.toNNReal) - 1 / 12)
      ∂(P.map (e β))‖ ≤ ε / 2 := by
    calc ‖∫ t, ((∫ x, fractSqKernel (x / β + t) ∂gaussianReal 0 v.toNNReal) - 1 / 12)
          ∂(P.map (e β))‖
        ≤ ∫ t, ‖(∫ x, fractSqKernel (x / β + t) ∂gaussianReal 0 v.toNNReal) - 1 / 12‖
            ∂(P.map (e β)) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, ε / 2 ∂(P.map (e β)) :=
          integral_mono (h_int_t.sub (integrable_const (1 / 12 : ℝ))).norm
            (integrable_const (ε / 2)) fun t ↦ hunif β ⟨hβ_pos, hβ_dist⟩ t
      _ = ε / 2 := by simp
  linarith

/-- **High-rate fractional-part second moment limit**: for `W ∼ N(0, v)` (`v > 0`) and an
independent measurable real-valued random variable `e`,
`E[(Int.fract (W / β + e + 1 / 2) - 1 / 2)²] → 1 / 12` as `β → 0⁺`. -/
theorem tendsto_integral_fract_sub_half_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W e : Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hW : Measure.map W P = gaussianReal 0 v.toNNReal)
    (he : Measurable e) (hind : IndepFun W e P) :
    Filter.Tendsto
      (fun β : ℝ ↦ ∫ ω, (Int.fract (W ω / β + e ω + 1 / 2) - 1 / 2) ^ 2 ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 12 : ℝ)) :=
  tendsto_integral_fract_sub_half_sq_family hv hW (fun _ _ ↦ he) (fun _ _ ↦ hind)

/-- **High-rate nearest-integer rounding second moment limit (family version)**: for `W ∼ N(0, v)`
(`v > 0`) and a family `e : ℝ → Ω → ℝ` of measurable real-valued random variables each
independent of `W`, `E[(W / β + e β - round (W / β + e β))²] → 1 / 12` as `β → 0⁺`. -/
theorem tendsto_integral_sub_round_sq_family
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} {e : ℝ → Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hW : Measure.map W P = gaussianReal 0 v.toNNReal)
    (he : ∀ β : ℝ, 0 < β → Measurable (e β))
    (hind : ∀ β : ℝ, 0 < β → IndepFun W (e β) P) :
    Filter.Tendsto
      (fun β : ℝ ↦ ∫ ω, (W ω / β + e β ω - (round (W ω / β + e β ω) : ℝ)) ^ 2 ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 12 : ℝ)) := by
  simpa only [sub_round_eq_fract_sub_half] using
    tendsto_integral_fract_sub_half_sq_family hv hW he hind

/-- **High-rate nearest-integer rounding second moment limit**: for `W ∼ N(0, v)` (`v > 0`) and an
independent measurable real-valued random variable `e`,
`E[(W / β + e - round (W / β + e))²] → 1 / 12` as `β → 0⁺`. -/
theorem tendsto_integral_sub_round_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W e : Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hW : Measure.map W P = gaussianReal 0 v.toNNReal)
    (he : Measurable e) (hind : IndepFun W e P) :
    Filter.Tendsto
      (fun β : ℝ ↦ ∫ ω, (W ω / β + e ω - (round (W ω / β + e ω) : ℝ)) ^ 2 ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 12 : ℝ)) :=
  tendsto_integral_sub_round_sq_family hv hW (fun _ _ ↦ he) (fun _ _ ↦ hind)

end SecondMomentLimit

section RoundedEntropyLimit

private lemma negMulLog_le_one_of_nonneg {u : ℝ} (hu0 : 0 ≤ u) :
    Real.negMulLog u ≤ 1 := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  · rw [Real.negMulLog]
    have hlog : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv] at hlog
    have hmul : u * (-Real.log u) ≤ u * (u⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog hu0
    rw [mul_neg, mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one] at hmul
    linarith

private lemma negMulLog_le_two_mul_sqrt {u : ℝ} (hu : 0 ≤ u) : Real.negMulLog u ≤ 2 * √u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · set s : ℝ := √u
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
    have hs_sq : s ^ 2 = u := Real.sq_sqrt hu
    have hlog : Real.log s⁻¹ ≤ s⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)
    rw [Real.log_inv] at hlog
    have hmul : s * (-Real.log s) ≤ s * (s⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog hs_pos.le
    rw [mul_sub, mul_inv_cancel₀ hs_pos.ne', mul_one] at hmul
    have hnml : Real.negMulLog u = 2 * s * (s * (-Real.log s)) := by
      rw [Real.negMulLog, ← hs_sq, Real.log_pow]
      push_cast
      ring
    rw [hnml]
    nlinarith

private lemma summable_negMulLog_of_summable_sq_mul {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k)
    (hp_le : ∀ k, p k ≤ 1) (hp_sq : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k)) :
    Summable (fun k : ℤ ↦ Real.negMulLog (p k)) := by
  let b : ℤ → ℝ := fun k ↦ (k : ℝ) ^ 2 * p k + 1 / (k : ℝ) ^ 2 +
    if k = 0 then Real.negMulLog (p 0) else 0
  have h0_sum : Summable (fun k : ℤ ↦ if k = 0 then Real.negMulLog (p 0) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_singleton.mp hk)
  have hb_sum : Summable b :=
    (hp_sq.add (Real.summable_one_div_int_pow.mpr one_lt_two)).add h0_sum
  refine Summable.of_nonneg_of_le (fun k ↦ Real.negMulLog_nonneg (hp_nn k) (hp_le k))
    (fun k ↦ ?_) hb_sum
  dsimp only [b]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have h1 : Real.negMulLog (p k) ≤ 2 * √(p k) := negMulLog_le_two_mul_sqrt (hp_nn k)
    have h2 : 0 ≤ (|(k : ℝ)| * √(p k) - 1 / |(k : ℝ)|) ^ 2 := sq_nonneg _
    have hmul_id : |(k : ℝ)| * √(p k) * (1 / |(k : ℝ)|) = √(p k) := by
      field_simp [abs_ne_zero.mpr hk_ne]
    have hsq1 : (|(k : ℝ)| * √(p k)) ^ 2 = (k : ℝ) ^ 2 * p k := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (hp_nn k)]
    have hsq2 : (1 / |(k : ℝ)|) ^ 2 = 1 / (k : ℝ) ^ 2 := by
      rw [one_div, inv_pow, sq_abs, one_div]
    have h0_nn : (0 : ℝ) ≤ if k = 0 then Real.negMulLog (p 0) else 0 := by simp [hk]
    linarith

private lemma hasSum_sq_mul_measureReal_preimage {Ω' : Type*} [MeasurableSpace Ω']
    (μ : Measure Ω') {Z : Ω' → ℤ} (hZ : Measurable Z)
    (hInt : Integrable (fun ω ↦ (Z ω : ℝ) ^ 2) μ) :
    HasSum (fun k : ℤ ↦ (k : ℝ) ^ 2 * μ.real (Z ⁻¹' {k})) (∫ ω, (Z ω : ℝ) ^ 2 ∂μ) := by
  let A : ℤ → Set Ω' := fun k ↦ Z ⁻¹' {k}
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦ hZ (measurableSet_singleton k)
  have hAd : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj)
  have hAu : (⋃ k : ℤ, A k) = Set.univ := Set.ext fun ω ↦ by simp [A]
  have hs := MeasureTheory.hasSum_integral_iUnion hAm hAd (by rw [hAu]; exact hInt.integrableOn)
  rw [hAu, setIntegral_univ] at hs
  refine hs.congr_fun fun k ↦ ?_
  have hcongr : (∫ ω in A k, (Z ω : ℝ) ^ 2 ∂μ) = ∫ _ in A k, (k : ℝ) ^ 2 ∂μ :=
    setIntegral_congr_fun (hAm k) fun ω (hω : Z ω = k) ↦ by rw [hω]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]

private lemma integral_gaussianPDFReal_mul_log {v : ℝ} (hv : 0 < v) :
    Integrable (fun x : ℝ ↦
      gaussianPDFReal 0 v.toNNReal x * Real.log (gaussianPDFReal 0 v.toNNReal x)) volume ∧
      (∫ x : ℝ, gaussianPDFReal 0 v.toNNReal x * Real.log (gaussianPDFReal 0 v.toNNReal x)) =
        -(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v)) := by
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  set φ : ℝ → ℝ := gaussianPDFReal 0 v.toNNReal
  have hφ_int : Integrable φ volume := integrable_gaussianPDFReal 0 v.toNNReal
  have hφ_one : (∫ x, φ x) = 1 := integral_gaussianPDFReal_eq_one 0 hv_ne
  have h2_gauss : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v.toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h2_pdf : Integrable (fun x : ℝ ↦ φ x * x ^ 2) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv_ne).mp
      h2_gauss
  have hint_sq : (∫ x : ℝ, φ x * x ^ 2) = v := by
    dsimp only [φ]
    simp only [← smul_eq_mul]
    rw [← integral_gaussianReal_eq_integral_smul hv_ne,
      TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal v hv.le]
    ring
  have hlog_eq : ∀ x : ℝ, φ x * Real.log (φ x) =
      (-2⁻¹ * Real.log (2 * Real.pi * v)) * φ x - (2 * v)⁻¹ * (φ x * x ^ 2) := fun x ↦ by
    have h1 : (Real.sqrt (2 * Real.pi * v))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.exp (-x ^ 2 / (2 * v)) ≠ 0 := (Real.exp_pos _).ne'
    have hlog : Real.log (φ x) = -2⁻¹ * Real.log (2 * Real.pi * v) - (2 * v)⁻¹ * x ^ 2 := by
      dsimp only [φ]
      rw [gaussianPDFReal_def, Real.coe_toNNReal v hv.le]
      dsimp only
      rw [sub_zero, Real.log_mul h1 h2, Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
      ring
    rw [hlog]
    ring
  have h_int : Integrable (fun x : ℝ ↦ φ x * Real.log (φ x)) volume := by
    rw [funext hlog_eq]
    exact (hφ_int.const_mul _).sub (h2_pdf.const_mul _)
  refine ⟨h_int, ?_⟩
  rw [integral_congr_ae (ae_of_all _ hlog_eq),
    integral_sub (hφ_int.const_mul _) (h2_pdf.const_mul _), integral_const_mul,
    integral_const_mul, hφ_one, hint_sq]
  have hexp_mul : 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 := by ring
  rw [hexp_mul, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  field_simp [hv.ne']
  ring

private lemma conditional_jensen_lower_bound {v β : ℝ} (hv : 0 < v) (hβ : 0 < β) (t : ℝ) :
    Summable (fun k : ℤ ↦ Real.negMulLog ((gaussianReal 0 v.toNNReal).real (roundBin β t k))) ∧
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) ≤
        (∑' k : ℤ, Real.negMulLog ((gaussianReal 0 v.toNNReal).real (roundBin β t k))) +
          Real.log β := by
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  set μ_G : Measure ℝ := gaussianReal 0 v.toNNReal
  set φ : ℝ → ℝ := gaussianPDFReal 0 v.toNNReal
  set q : ℤ → ℝ := fun k ↦ μ_G.real (roundBin β t k)
  have hφ_int : Integrable φ volume := integrable_gaussianPDFReal 0 v.toNNReal
  have hφ_one : (∫ x, φ x) = 1 := integral_gaussianPDFReal_eq_one 0 hv_ne
  have hq_eq : ∀ k : ℤ, q k = ∫ x in roundBin β t k, φ x := fun k ↦ by
    dsimp only [q, μ_G]
    rw [← integral_indicator_one (measurableSet_roundBin β t k),
      integral_gaussianReal_eq_integral_smul hv_ne,
      ← integral_indicator (measurableSet_roundBin β t k)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ roundBin β t k <;> simp [hx, φ]
  have hq_pos : ∀ k : ℤ, 0 < q k := fun k ↦ by
    rw [hq_eq k, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (gaussianPDFReal_nonneg 0 v.toNNReal)) hφ_int.integrableOn]
    have hsupp : Function.support φ = Set.univ := Set.ext fun x ↦ by
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (gaussianPDFReal_pos 0 v.toNNReal x hv_ne).ne'
    rw [hsupp, Set.univ_inter, volume_roundBin β t k, ENNReal.ofReal_pos]
    exact hβ
  have hq_le_one : ∀ k : ℤ, q k ≤ 1 := fun _ ↦ measureReal_le_one
  have hq_sum : HasSum q 1 := by
    have hs := MeasureTheory.hasSum_integral_iUnion (measurableSet_roundBin β t)
      (pairwise_disjoint_roundBin hβ t) (by rw [iUnion_roundBin hβ t]; exact hφ_int.integrableOn)
    rw [iUnion_roundBin hβ t, setIntegral_univ, hφ_one] at hs
    exact hs.congr_fun hq_eq
  have hq_nml_sum : Summable (fun k : ℤ ↦ Real.negMulLog (q k)) := by
    let Z_t : ℝ → ℤ := fun x ↦ round (x / β + t)
    have hZ_t_meas : Measurable Z_t :=
      measurable_round.comp ((measurable_id.div_const β).add_const t)
    have hZ_t_sq_int : Integrable (fun x : ℝ ↦ (Z_t x : ℝ) ^ 2) μ_G := by
      have hid2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_G := (memLp_id_gaussianReal 2).integrable_sq
      have hid1 : Integrable (fun x : ℝ ↦ x) μ_G :=
        (memLp_id_gaussianReal 2).integrable one_le_two
      have hdom : Integrable (fun x : ℝ ↦ (2 / β ^ 2) * x ^ 2 + (4 * t / β) * x +
          (2 * t ^ 2 + 1 / 2)) μ_G :=
        ((hid2.const_mul _).add (hid1.const_mul _)).add (integrable_const _)
      refine hdom.mono' ((measurable_from_top.comp hZ_t_meas).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      have habs_sub : |x / β + t - (Z_t x : ℝ)| ≤ 1 / 2 := abs_sub_round_le_half (x / β + t)
      have habs_Z : |(Z_t x : ℝ)| ≤ |x / β + t| + 1 / 2 := by
        have htri := abs_sub_le (Z_t x : ℝ) (x / β + t) 0
        simp only [sub_zero] at htri
        rw [abs_sub_comm (Z_t x : ℝ) (x / β + t)] at htri
        linarith
      have h0_Z : 0 ≤ |(Z_t x : ℝ)| := abs_nonneg _
      have h0_x : 0 ≤ |x / β + t| := abs_nonneg _
      have hsq1 : (Z_t x : ℝ) ^ 2 ≤ (|x / β + t| + 1 / 2) ^ 2 := by
        rw [← sq_abs (Z_t x : ℝ)]
        exact sq_le_sq' (by linarith) habs_Z
      have hsq2 : (|x / β + t| + 1 / 2) ^ 2 ≤ 2 * (x / β + t) ^ 2 + 1 / 2 := by
        have hnn : 0 ≤ (|x / β + t| - 1 / 2) ^ 2 := sq_nonneg _
        have hadd_sq : (|x / β + t| + 1 / 2) ^ 2 =
            (x / β + t) ^ 2 + 2 * |x / β + t| * (1 / 2) + (1 / 2) ^ 2 := by
          rw [add_sq, sq_abs]
        rw [sub_sq, sq_abs] at hnn
        linarith
      have hid_alg : 2 * (x / β + t) ^ 2 + 1 / 2 =
          (2 / β ^ 2) * x ^ 2 + (4 * t / β) * x + (2 * t ^ 2 + 1 / 2) := by
        field_simp [hβ.ne']
        ring
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      linarith
    have hsq_sum := hasSum_sq_mul_measureReal_preimage μ_G hZ_t_meas hZ_t_sq_int
    have hsq_eq : (fun k : ℤ ↦ (k : ℝ) ^ 2 * q k) =
        fun k : ℤ ↦ (k : ℝ) ^ 2 * μ_G.real (Z_t ⁻¹' {k}) := funext fun k ↦ by
      dsimp only [q, Z_t]
      rw [roundBin_eq_preimage hβ t k]
    rw [← hsq_eq] at hsq_sum
    exact summable_negMulLog_of_summable_sq_mul (fun k ↦ (hq_pos k).le) hq_le_one hsq_sum.summable
  refine ⟨hq_nml_sum, ?_⟩
  obtain ⟨hφ_log_int, hφ_log_val⟩ := integral_gaussianPDFReal_mul_log hv
  have hbin_le : ∀ k : ℤ, -Real.negMulLog (q k) - q k * Real.log β ≤
      ∫ x in roundBin β t k, φ x * Real.log (φ x) := fun k ↦ by
    set a : ℝ := q k / β
    have ha_pos : 0 < a := div_pos (hq_pos k) hβ
    have hbin_meas := measurableSet_roundBin β t k
    have hbin_vol : volume (roundBin β t k) ≠ ∞ := by
      rw [volume_roundBin β t k]
      exact ENNReal.ofReal_ne_top
    have h_int_lin : IntegrableOn (fun x : ℝ ↦ (Real.log a + 1) * (φ x - a))
        (roundBin β t k) volume :=
      (hφ_int.integrableOn.sub (integrableOn_const (hs := hbin_vol))).const_mul (Real.log a + 1)
    have h_int_lhs : IntegrableOn
        (fun x : ℝ ↦ (Real.log a + 1) * (φ x - a) + a * Real.log a)
        (roundBin β t k) volume :=
      h_int_lin.add (integrableOn_const (hs := hbin_vol))
    have h_mono := setIntegral_mono_on h_int_lhs hφ_log_int.integrableOn hbin_meas fun x _ ↦ by
      have hj := Real.mul_log_sub_mul_log_ge ha_pos (gaussianPDFReal_nonneg 0 v.toNNReal x)
      change (Real.log a + 1) * (φ x - a) + a * Real.log a ≤ φ x * Real.log (φ x)
      dsimp only [φ] at hj ⊢
      linarith
    have h_lin : (∫ x in roundBin β t k, (Real.log a + 1) * (φ x - a)) = 0 := by
      rw [integral_const_mul,
        integral_sub hφ_int.integrableOn (integrableOn_const (hs := hbin_vol)),
        ← hq_eq k, setIntegral_const, volume_real_roundBin hβ t k, smul_eq_mul]
      have ha_mul : β * a = q k := by
        dsimp only [a]
        field_simp [hβ.ne']
      rw [ha_mul, sub_self, mul_zero]
    have h_const : (∫ _ in roundBin β t k, a * Real.log a) =
        -Real.negMulLog (q k) - q k * Real.log β := by
      rw [setIntegral_const, volume_real_roundBin hβ t k, smul_eq_mul]
      have hba : β * (a * Real.log a) = q k * Real.log (q k / β) := by
        dsimp only [a]
        field_simp [hβ.ne']
      rw [hba, Real.log_div (hq_pos k).ne' hβ.ne', Real.negMulLog]
      ring
    rw [integral_add h_int_lin (integrableOn_const (hs := hbin_vol)), h_lin, h_const, zero_add]
      at h_mono
    exact h_mono
  have hlhs_sum : Summable (fun k : ℤ ↦ -Real.negMulLog (q k) - q k * Real.log β) :=
    hq_nml_sum.neg.sub (hq_sum.summable.mul_right (Real.log β))
  have hrhs_hasSum := MeasureTheory.hasSum_integral_iUnion (measurableSet_roundBin β t)
    (pairwise_disjoint_roundBin hβ t) (by rw [iUnion_roundBin hβ t]; exact hφ_log_int.integrableOn)
  rw [iUnion_roundBin hβ t, setIntegral_univ, hφ_log_val] at hrhs_hasSum
  have htsum_le := hlhs_sum.tsum_le_tsum hbin_le hrhs_hasSum.summable
  rw [hrhs_hasSum.tsum_eq, hq_nml_sum.neg.tsum_sub (hq_sum.summable.mul_right (Real.log β)),
    tsum_neg, tsum_mul_right, hq_sum.tsum_eq, one_mul] at htsum_le
  linarith

private lemma jensen_negMulLog_integral_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ t, 0 ≤ f t) (hf_le1 : ∀ t, f t ≤ 1) :
    ∫ t, Real.negMulLog (f t) ∂ν ≤ Real.negMulLog (∫ t, f t ∂ν) := by
  have hf_int : Integrable f ν :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (hf_nn t)]
      exact hf_le1 t)
  have h_nml_int : Integrable (fun t ↦ Real.negMulLog (f t)) ν :=
    Integrable.of_bound (Real.continuous_negMulLog.measurable.comp hf_meas).aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (Real.negMulLog_nonneg (hf_nn t) (hf_le1 t))]
        exact negMulLog_le_one_of_nonneg (hf_nn t))
  set a : ℝ := ∫ t, f t ∂ν
  have ha_nn : 0 ≤ a := integral_nonneg hf_nn
  rcases ha_nn.eq_or_lt with ha0 | ha_pos
  · have hae_zero : f =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp ha0.symm
    have hae_nml : (fun t ↦ Real.negMulLog (f t)) =ᵐ[ν] 0 := hae_zero.mono fun t ht ↦ by
      simp [ht]
    rw [integral_congr_ae hae_nml]
    simp only [Pi.zero_apply, integral_zero, ← ha0, Real.negMulLog_zero, le_refl]
  · have h_lin_int : Integrable (fun t ↦ (Real.log a + 1) * (f t - a)) ν :=
      (hf_int.sub (integrable_const a)).const_mul _
    have h_rhs_int : Integrable (fun t ↦ Real.negMulLog a - (Real.log a + 1) * (f t - a)) ν :=
      (integrable_const (Real.negMulLog a)).sub h_lin_int
    have h_mono : ∫ t, Real.negMulLog (f t) ∂ν ≤
        ∫ t, (Real.negMulLog a - (Real.log a + 1) * (f t - a)) ∂ν := by
      refine integral_mono h_nml_int h_rhs_int fun t ↦ ?_
      have hj := Real.mul_log_sub_mul_log_ge ha_pos (hf_nn t)
      rw [Real.negMulLog, Real.negMulLog]
      linarith
    have h_rhs_val : (∫ t, (Real.negMulLog a - (Real.log a + 1) * (f t - a)) ∂ν) =
        Real.negMulLog a := by
      rw [integral_sub (integrable_const (Real.negMulLog a)) h_lin_int,
        integral_const_mul, integral_sub hf_int (integrable_const a), integral_const,
        integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
      change Real.negMulLog a - (Real.log a + 1) * (a - a) = Real.negMulLog a
      ring
    exact h_mono.trans_eq h_rhs_val

private lemma integrable_and_integral_of_piecewise_const_roundBin {β : ℝ} (hβ : 0 < β)
    {c : ℤ → ℝ} (hc : Summable (fun k : ℤ ↦ |c k| * β)) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hfc : ∀ k : ℤ, ∀ x ∈ roundBin β 0 k, f x = c k) :
    Integrable f volume ∧ (∫ x, f x) = ∑' k : ℤ, c k * β := by
  have h_enorm : (∫⁻ x, ‖f x‖ₑ ∂volume) < ⊤ := by
    have h_iUnion := lintegral_iUnion (μ := volume) (measurableSet_roundBin β 0)
      (pairwise_disjoint_roundBin hβ 0) (fun x ↦ ‖f x‖ₑ)
    rw [iUnion_roundBin hβ 0, Measure.restrict_univ] at h_iUnion
    rw [h_iUnion]
    have h_term : ∀ k : ℤ, (∫⁻ x in roundBin β 0 k, ‖f x‖ₑ ∂volume) = ENNReal.ofReal (|c k| * β) :=
      fun k ↦ by
        rw [setLIntegral_congr_fun (measurableSet_roundBin β 0 k) (fun x hx ↦ by rw [hfc k x hx]),
          lintegral_const, Measure.restrict_apply_univ, volume_roundBin β 0 k,
          Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
    simp_rw [h_term, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (abs_nonneg _) hβ.le) hc]
    exact ENNReal.ofReal_lt_top
  have hf_int : Integrable f volume := ⟨hf_meas.aestronglyMeasurable, h_enorm⟩
  refine ⟨hf_int, ?_⟩
  have h_split := MeasureTheory.integral_iUnion (measurableSet_roundBin β 0)
    (pairwise_disjoint_roundBin hβ 0) (by rw [iUnion_roundBin hβ 0]; exact hf_int.integrableOn)
  rw [iUnion_roundBin hβ 0, setIntegral_univ] at h_split
  rw [h_split]
  refine tsum_congr fun k ↦ ?_
  rw [setIntegral_congr_fun (measurableSet_roundBin β 0 k) (fun x hx ↦ hfc k x hx),
    setIntegral_const, volume_real_roundBin hβ 0 k, smul_eq_mul, mul_comm]

private lemma rounded_entropy_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W e : Ω → ℝ} {v β : ℝ} (hv : 0 < v) (hβ : 0 < β)
    (hW : Measure.map W P = gaussianReal 0 v.toNNReal)
    (he : Measurable e) (hind : IndepFun W e P)
    (hp_sq : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 *
      P.real ((fun ω ↦ round (W ω / β + e ω)) ⁻¹' {k}))) :
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) ≤
      (∑' k : ℤ, Real.negMulLog (P.real ((fun ω ↦ round (W ω / β + e ω)) ⁻¹' {k}))) +
        Real.log β := by
  have hWa : AEMeasurable W P := aemeasurable_of_map_eq_gaussianReal hv hW
  set ν : Measure ℝ := P.map e
  set μ_G : Measure ℝ := gaussianReal 0 v.toNNReal
  have hprod : P.map (fun ω ↦ (W ω, e ω)) = μ_G.prod ν := by
    rw [hind.map_prod_eq_prod_map_map hWa he.aemeasurable, hW]
  set p : ℤ → ℝ := fun k ↦ P.real ((fun ω ↦ round (W ω / β + e ω)) ⁻¹' {k})
  set pCond : ℝ → ℤ → ℝ := fun t k ↦ μ_G.real (roundBin β t k)
  have hp_nml_sum : Summable (fun k : ℤ ↦ Real.negMulLog (p k)) :=
    summable_negMulLog_of_summable_sq_mul (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_le_one) hp_sq
  have hpCond_meas : ∀ k : ℤ, Measurable (fun t : ℝ ↦ pCond t k) := fun k ↦ by
    have hS_meas : MeasurableSet {q : ℝ × ℝ | round (q.1 / β + q.2) = k} :=
      (measurable_round.comp ((measurable_fst.div_const β).add measurable_snd))
        (measurableSet_singleton k)
    have h_eq : (fun t : ℝ ↦ μ_G (roundBin β t k)) =
        fun t : ℝ ↦ (μ_G.map (Prod.mk t)).map Prod.swap
          {q : ℝ × ℝ | round (q.1 / β + q.2) = k} := funext fun t ↦ by
      rw [Measure.map_apply measurable_swap hS_meas,
        Measure.map_apply measurable_prodMk_left (measurable_swap hS_meas)]
      congr 1
      ext x
      simp [roundBin_eq_preimage hβ t k]
    have h_meas_enn : Measurable (fun t : ℝ ↦ μ_G (roundBin β t k)) := by
      rw [h_eq]
      exact ((Measure.measurable_coe hS_meas).comp
        (Measure.measurable_map Prod.swap measurable_swap)).comp Measurable.map_prodMk_left
    exact h_meas_enn.ennreal_toReal
  have hp_eq_int : ∀ k : ℤ, p k = ∫ t, pCond t k ∂ν := fun k ↦ by
    have hS_meas : MeasurableSet {q : ℝ × ℝ | round (q.1 / β + q.2) = k} :=
      (measurable_round.comp ((measurable_fst.div_const β).add measurable_snd))
        (measurableSet_singleton k)
    have hpre : (fun ω ↦ round (W ω / β + e ω)) ⁻¹' {k} =
        (fun ω ↦ (W ω, e ω)) ⁻¹' {q : ℝ × ℝ | round (q.1 / β + q.2) = k} := rfl
    have h_enn : P ((fun ω ↦ round (W ω / β + e ω)) ⁻¹' {k}) =
        ∫⁻ t, ENNReal.ofReal (pCond t k) ∂ν := by
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hWa.prodMk he.aemeasurable) hS_meas,
        hprod, Measure.prod_apply_symm hS_meas]
      refine lintegral_congr fun t ↦ ?_
      have h_slice : (fun x ↦ (x, t)) ⁻¹' {q : ℝ × ℝ | round (q.1 / β + q.2) = k} =
          roundBin β t k := by
        ext x
        simp [roundBin_eq_preimage hβ t k]
      dsimp only [pCond]
      rw [h_slice, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ_G _)]
    have hpCond_int : Integrable (fun t : ℝ ↦ pCond t k) ν :=
      Integrable.of_bound (hpCond_meas k).aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
    rw [← ofReal_integral_eq_lintegral_ofReal hpCond_int (ae_of_all _ fun _ ↦ measureReal_nonneg)]
      at h_enn
    dsimp only [p]
    rw [Measure.real, h_enn, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hjensen_k : ∀ k : ℤ, ∫ t, Real.negMulLog (pCond t k) ∂ν ≤ Real.negMulLog (p k) :=
    fun k ↦ by
      rw [hp_eq_int k]
      exact jensen_negMulLog_integral_le (hpCond_meas k) (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ measureReal_le_one)
  set c : ℝ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) - Real.log β
  have h_enn_chain : ENNReal.ofReal c ≤ ENNReal.ofReal (∑' k : ℤ, Real.negMulLog (p k)) := by
    calc ENNReal.ofReal c
        = ∫⁻ _ : ℝ, ENNReal.ofReal c ∂ν := by simp
      _ ≤ ∫⁻ t, ENNReal.ofReal (∑' k : ℤ, Real.negMulLog (pCond t k)) ∂ν := by
            refine lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_
            dsimp only [c, pCond, μ_G]
            linarith [(conditional_jensen_lower_bound hv hβ t).2]
      _ = ∫⁻ t, (∑' k : ℤ, ENNReal.ofReal (Real.negMulLog (pCond t k))) ∂ν :=
            lintegral_congr fun t ↦ ENNReal.ofReal_tsum_of_nonneg
              (fun k ↦ Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one)
              (conditional_jensen_lower_bound hv hβ t).1
      _ = ∑' k : ℤ, ∫⁻ t, ENNReal.ofReal (Real.negMulLog (pCond t k)) ∂ν :=
            lintegral_tsum fun k ↦
              ((Real.continuous_negMulLog.measurable.comp
                (hpCond_meas k)).ennreal_ofReal).aemeasurable
      _ = ∑' k : ℤ, ENNReal.ofReal (∫ t, Real.negMulLog (pCond t k) ∂ν) := by
            refine tsum_congr fun k ↦ (ofReal_integral_eq_lintegral_ofReal ?_
              (ae_of_all _ fun _ ↦ Real.negMulLog_nonneg measureReal_nonneg
                measureReal_le_one)).symm
            exact Integrable.of_bound
              (Real.continuous_negMulLog.measurable.comp (hpCond_meas k)).aestronglyMeasurable 1
              (ae_of_all _ fun _ ↦ by
                rw [Real.norm_of_nonneg
                  (Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one)]
                exact negMulLog_le_one_of_nonneg measureReal_nonneg)
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (Real.negMulLog (p k)) :=
            tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hjensen_k k)
      _ = ENNReal.ofReal (∑' k : ℤ, Real.negMulLog (p k)) :=
            (ENNReal.ofReal_tsum_of_nonneg
              (fun _ ↦ Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one)
              hp_nml_sum).symm
  have h_sum_nn : 0 ≤ ∑' k : ℤ, Real.negMulLog (p k) :=
    tsum_nonneg fun _ ↦ Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
  have hc_le : c ≤ ∑' k : ℤ, Real.negMulLog (p k) :=
    (ENNReal.ofReal_le_ofReal_iff h_sum_nn).mp h_enn_chain
  dsimp only [c] at hc_le
  linarith

private lemma setIntegral_sq_roundBin_zero {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    (∫ x in roundBin β 0 k, x ^ 2) = β * ((k : ℝ) ^ 2 * β ^ 2 + β ^ 2 / 12) := by
  set a : ℝ := ((k : ℝ) - 0 - 1 / 2) * β
  set b : ℝ := ((k : ℝ) - 0 + 1 / 2) * β
  have hab : a ≤ b := by
    dsimp only [a, b]
    nlinarith
  rw [roundBin, Measure.restrict_congr_set (α := ℝ) (μ := volume) Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab]
  have hcomp := intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ 2) ((k : ℝ) * β)
    (a := -β / 2) (b := β / 2)
  have ha_eq : -β / 2 + (k : ℝ) * β = a := by
    dsimp only [a]
    ring
  have hb_eq : β / 2 + (k : ℝ) * β = b := by
    dsimp only [b]
    ring
  rw [ha_eq, hb_eq] at hcomp
  rw [← hcomp]
  have hfun : (fun u : ℝ ↦ (u + (k : ℝ) * β) ^ 2) =
      fun u : ℝ ↦ u ^ 2 + (2 * (k : ℝ) * β) * u + ((k : ℝ) * β) ^ 2 := funext fun u ↦ by ring
  have h_int1 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2) volume (-β / 2) (β / 2) :=
    (continuous_pow 2).intervalIntegrable _ _
  have h_int2 : IntervalIntegrable (fun u : ℝ ↦ (2 * (k : ℝ) * β) * u) volume (-β / 2) (β / 2) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h_int3 : IntervalIntegrable (fun _ : ℝ ↦ ((k : ℝ) * β) ^ 2) volume (-β / 2) (β / 2) :=
    intervalIntegrable_const
  rw [hfun, intervalIntegral.integral_add (h_int1.add h_int2) h_int3,
    intervalIntegral.integral_add h_int1 h_int2, intervalIntegral.integral_const_mul,
    integral_pow 2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma sq_mul_round_le {β w e C : ℝ} (hβ : 0 < β) (he : |e| ≤ C) :
    β ^ 2 * (round (w / β + e) : ℝ) ^ 2 ≤
      w ^ 2 + 2 * β * (|C| + 1 / 2) * |w| + β ^ 2 * (|C| + 1 / 2) ^ 2 := by
  set M_C : ℝ := |C| + 1 / 2
  have hMC_pos : 0 < M_C := by positivity
  have h_abs_e : |e| ≤ |C| := he.trans (le_abs_self C)
  have h_sub : |w / β + e - (round (w / β + e) : ℝ)| ≤ 1 / 2 := abs_sub_round_le_half _
  have h_prod_id : β * (round (w / β + e) : ℝ) =
      w + β * e - β * (w / β + e - (round (w / β + e) : ℝ)) := by
    field_simp [hβ.ne']
    ring
  have h_abs_prod : |β * (round (w / β + e) : ℝ)| ≤ |w| + β * M_C := by
    rw [h_prod_id]
    have htri1 := abs_sub (w + β * e) (β * (w / β + e - (round (w / β + e) : ℝ)))
    have htri2 := abs_add_le w (β * e)
    rw [abs_mul, abs_of_pos hβ] at htri1 htri2
    have hmul1 : β * |e| ≤ β * |C| := mul_le_mul_of_nonneg_left h_abs_e hβ.le
    have hmul2 : β * |w / β + e - (round (w / β + e) : ℝ)| ≤ β * (1 / 2) :=
      mul_le_mul_of_nonneg_left h_sub hβ.le
    dsimp only [M_C]
    linarith
  have h0_nn : 0 ≤ |β * (round (w / β + e) : ℝ)| := abs_nonneg _
  have hw_nn : 0 ≤ |w| := abs_nonneg _
  have hsq : β ^ 2 * (round (w / β + e) : ℝ) ^ 2 ≤ (|w| + β * M_C) ^ 2 := by
    have h := sq_le_sq' (by linarith [mul_pos hβ hMC_pos]) h_abs_prod
    rw [sq_abs, mul_pow] at h
    exact h
  have h_expand : (|w| + β * M_C) ^ 2 = w ^ 2 + 2 * β * M_C * |w| + β ^ 2 * M_C ^ 2 := by
    rw [add_sq, sq_abs]
    ring
  linarith

private lemma rounded_entropy_upper_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W e : Ω → ℝ} {v C β : ℝ} (hv : 0 < v) (hβ : 0 < β)
    (hW : Measure.map W P = gaussianReal 0 v.toNNReal)
    (he : Measurable e) (hind : IndepFun W e P) (hbdd : ∀ᵐ ω ∂P, |e ω| ≤ C) :
    Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 *
      P.real ((fun ω ↦ round (W ω / β + e ω)) ⁻¹' {k})) ∧
      (∑' k : ℤ, Real.negMulLog (P.real ((fun ω ↦ round (W ω / β + e ω)) ⁻¹' {k}))) +
        Real.log β ≤
          2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
            (v + 2 * β * (|C| + 1 / 2) * (∫ ω, |W ω| ∂P) +
              β ^ 2 * (|C| + 1 / 2) ^ 2 + β ^ 2 / 12)) := by
  have hWa : AEMeasurable W P := aemeasurable_of_map_eq_gaussianReal hv hW
  set ν : Measure ℝ := P.map e
  set μ_G : Measure ℝ := gaussianReal 0 v.toNNReal
  have hprod : P.map (fun ω ↦ (W ω, e ω)) = μ_G.prod ν := by
    rw [hind.map_prod_eq_prod_map_map hWa he.aemeasurable, hW]
  set p : ℤ → ℝ := fun k ↦ P.real ((fun ω ↦ round (W ω / β + e ω)) ⁻¹' {k})
  have hp_nn : ∀ k, 0 ≤ p k := fun _ ↦ measureReal_nonneg
  have hp_le1 : ∀ k, p k ≤ 1 := fun _ ↦ measureReal_le_one
  let Z₀ : ℝ × ℝ → ℤ := fun q ↦ round (q.1 / β + q.2)
  have hZ₀_meas : Measurable Z₀ :=
    measurable_round.comp ((measurable_fst.div_const β).add measurable_snd)
  have hp_prod : ∀ k : ℤ, p k = (μ_G.prod ν).real (Z₀ ⁻¹' {k}) := fun k ↦ by
    dsimp only [p, Z₀]
    rw [Measure.real, Measure.real, ← hprod,
      Measure.map_apply_of_aemeasurable (hWa.prodMk he.aemeasurable)
        (hZ₀_meas (measurableSet_singleton k))]
    rfl
  have hp_sum : HasSum p 1 := by
    let A : ℤ → Set (ℝ × ℝ) := fun k ↦ Z₀ ⁻¹' {k}
    have hAm : ∀ k, MeasurableSet (A k) := fun k ↦ hZ₀_meas (measurableSet_singleton k)
    have hAd : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦
      Set.disjoint_left.mpr fun q hi hj ↦ hij (hi.symm.trans hj)
    have hAu : (⋃ k : ℤ, A k) = Set.univ := Set.ext fun q ↦ by simp [A]
    have h1_int : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) Set.univ (μ_G.prod ν) :=
      integrableOn_const
    have hs := MeasureTheory.hasSum_integral_iUnion hAm hAd (by rw [hAu]; exact h1_int)
    rw [hAu, setIntegral_univ, integral_const, probReal_univ, smul_eq_mul, mul_one] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [hp_prod k, setIntegral_const, smul_eq_mul, mul_one]
  set M_C : ℝ := |C| + 1 / 2
  have hW_sq_int : Integrable (fun ω ↦ W ω ^ 2) P := by
    have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (P.map W) := by
      rw [hW]
      exact (memLp_id_gaussianReal 2).integrable_sq
    exact (integrable_map_measure (by fun_prop) hWa).mp h1
  have hW_abs_int : Integrable (fun ω ↦ |W ω|) P := by
    have h2 : Integrable (fun x : ℝ ↦ |x|) (P.map W) := by
      rw [hW]
      exact TauCeti.Probability.integrable_abs_gaussianReal 0 v.toNNReal
    exact (integrable_map_measure (by fun_prop) hWa).mp h2
  have hW_sq_val : (∫ ω, W ω ^ 2 ∂P) = v := by
    have h3 : (∫ x : ℝ, x ^ 2 ∂(P.map W)) = v := by
      rw [hW, TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal v hv.le]
      ring
    rw [← integral_map hWa (f := fun x : ℝ ↦ x ^ 2) (by fun_prop), h3]
  have hZ_meas : AEMeasurable (fun ω ↦ round (W ω / β + e ω)) P :=
    measurable_round.comp_aemeasurable ((hWa.div_const β).add he.aemeasurable)
  have hZ_sq_int : Integrable (fun ω ↦ (round (W ω / β + e ω) : ℝ) ^ 2) P := by
    have hdom : Integrable (fun ω ↦ (W ω ^ 2 + 2 * β * M_C * |W ω| + β ^ 2 * M_C ^ 2) / β ^ 2) P :=
      ((hW_sq_int.add (hW_abs_int.const_mul _)).add (integrable_const _)).div_const _
    refine hdom.mono'
      ((measurable_from_top.comp_aemeasurable hZ_meas).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀ (sq_pos_of_pos hβ), mul_comm]
    exact sq_mul_round_le hβ hω
  have hZ₀_sq_int : Integrable (fun q : ℝ × ℝ ↦ (Z₀ q : ℝ) ^ 2) (μ_G.prod ν) := by
    rw [← hprod]
    exact (integrable_map_measure (by fun_prop) (hWa.prodMk he.aemeasurable)).mpr hZ_sq_int
  have hZ₀_sq_eq : (∫ q : ℝ × ℝ, (Z₀ q : ℝ) ^ 2 ∂(μ_G.prod ν)) =
      ∫ ω, (round (W ω / β + e ω) : ℝ) ^ 2 ∂P := by
    rw [← hprod, integral_map (hWa.prodMk he.aemeasurable) (by fun_prop)]
  have hp_sq_hasSum :=
    (hasSum_sq_mul_measureReal_preimage (μ_G.prod ν) hZ₀_meas hZ₀_sq_int).congr_fun
      fun k ↦ by rw [← hp_prod k]
  refine ⟨hp_sq_hasSum.summable, ?_⟩
  have hp_nml_sum : Summable (fun k : ℤ ↦ Real.negMulLog (p k)) :=
    summable_negMulLog_of_summable_sq_mul hp_nn hp_le1 hp_sq_hasSum.summable
  let g : ℝ → ℝ := fun x ↦ p (round (x / β)) / β
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ div_nonneg (hp_nn _) hβ.le
  have hg_meas : Measurable g :=
    ((Measurable.of_discrete (f := p)).comp
      (measurable_round.comp (measurable_id.div_const β))).div_const β
  have hg_bin : ∀ k : ℤ, ∀ x ∈ roundBin β 0 k, g x = p k / β := fun k x hx ↦ by
    dsimp only [g]
    rw [roundBin_eq_preimage hβ 0 k, Set.mem_preimage, Set.mem_singleton_iff, add_zero] at hx
    rw [hx]
  have hg_sum_abs : Summable (fun k : ℤ ↦ |p k / β| * β) := by
    refine hp_sum.summable.congr fun k ↦ ?_
    rw [abs_of_nonneg (div_nonneg (hp_nn k) hβ.le), div_mul_cancel₀ _ hβ.ne']
  obtain ⟨hg_int, hg_one_raw⟩ :=
    integrable_and_integral_of_piecewise_const_roundBin hβ hg_sum_abs hg_meas hg_bin
  have hg_one : (∫ x, g x) = 1 := by
    rw [hg_one_raw]
    have h_eq : (fun k : ℤ ↦ p k / β * β) = p := funext fun k ↦ div_mul_cancel₀ _ hβ.ne'
    rw [h_eq, hp_sum.tsum_eq]
  have hg_log_sum_abs : Summable (fun k : ℤ ↦ |(p k / β) * Real.log (p k / β)| * β) := by
    have hdom : Summable (fun k : ℤ ↦ Real.negMulLog (p k) + p k * |Real.log β|) :=
      hp_nml_sum.add (hp_sum.summable.mul_right _)
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) hβ.le) (fun k ↦ ?_) hdom
    rcases (hp_nn k).eq_or_lt with hpk0 | hpk_pos
    · simp [← hpk0]
    · have hid : (p k / β) * Real.log (p k / β) * β = -Real.negMulLog (p k) - p k * Real.log β := by
        rw [Real.log_div hpk_pos.ne' hβ.ne', Real.negMulLog]
        field_simp [hβ.ne']
      have h_abs_eq : |(p k / β) * Real.log (p k / β)| * β =
          |-Real.negMulLog (p k) - p k * Real.log β| := by
        rw [← hid, abs_mul ((p k / β) * Real.log (p k / β)) β, abs_of_pos hβ]
      rw [h_abs_eq]
      have htri := abs_sub (-Real.negMulLog (p k)) (p k * Real.log β)
      rw [abs_neg, abs_mul, abs_of_pos hpk_pos,
        abs_of_nonneg (Real.negMulLog_nonneg (hp_nn k) (hp_le1 k))] at htri
      exact htri
  have hg_log_bin : ∀ k : ℤ, ∀ x ∈ roundBin β 0 k,
      g x * Real.log (g x) = (p k / β) * Real.log (p k / β) := fun k x hx ↦ by
    rw [hg_bin k x hx]
  have hg_log_meas : Measurable (fun x : ℝ ↦ g x * Real.log (g x)) :=
    hg_meas.mul (Real.measurable_log.comp hg_meas)
  obtain ⟨hg_log_int, hg_log_val_raw⟩ := integrable_and_integral_of_piecewise_const_roundBin hβ
    hg_log_sum_abs hg_log_meas hg_log_bin
  have hg_log_val : (∫ x, g x * Real.log (g x)) =
      -(∑' k : ℤ, Real.negMulLog (p k)) - Real.log β := by
    rw [hg_log_val_raw]
    have hterm : (fun k : ℤ ↦ (p k / β) * Real.log (p k / β) * β) =
        fun k : ℤ ↦ -Real.negMulLog (p k) - p k * Real.log β := funext fun k ↦ by
      rcases (hp_nn k).eq_or_lt with hpk0 | hpk_pos
      · simp [← hpk0]
      · rw [Real.log_div hpk_pos.ne' hβ.ne', Real.negMulLog]
        field_simp [hβ.ne']
    rw [hterm, hp_nml_sum.neg.tsum_sub (hp_sum.summable.mul_right _), tsum_neg, tsum_mul_right,
      hp_sum.tsum_eq, one_mul]
  let μ_β : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hμβ_prob : IsProbabilityMeasure μ_β := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn), hg_one, ENNReal.ofReal_one]⟩
  have hμβ_ent : diffEntropy μ_β =
      (((∑' k : ℤ, Real.negMulLog (p k)) + Real.log β : ℝ) : EReal) := by
    let g_nn : ℝ → ℝ≥0 := fun x ↦ (g x).toNNReal
    have hwd : μ_β = volume.withDensity (fun x ↦ (g_nn x : ℝ≥0∞)) := rfl
    rw [diffEntropy_def, relDiffEntropy_def, hwd,
      TauCeti.boltzmannEntropy_withDensity hg_meas.real_toNNReal.aemeasurable]
    have hfun_eq : (fun x : ℝ ↦ ((g_nn x : ℝ) * Real.log (g_nn x))) =
        fun x ↦ g x * Real.log (g x) := funext fun x ↦ by
      simp [g_nn, hg_nn x]
    rw [hfun_eq, TauCeti.potentialEnergy_of_integrable hg_log_int, ← EReal.coe_neg, hg_log_val]
    congr 1
    ring
  have h_sq_lintegral : (∫⁻ x, ENNReal.ofReal (x ^ 2 * g x) ∂volume) =
      ENNReal.ofReal (β ^ 2 * (∫ ω, (round (W ω / β + e ω) : ℝ) ^ 2 ∂P) + β ^ 2 / 12) := by
    have h_iUnion := lintegral_iUnion (μ := volume) (measurableSet_roundBin β 0)
      (pairwise_disjoint_roundBin hβ 0) (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 * g x))
    rw [iUnion_roundBin hβ 0, Measure.restrict_univ] at h_iUnion
    rw [h_iUnion]
    have h_bin_eq : ∀ k : ℤ, (∫⁻ x in roundBin β 0 k, ENNReal.ofReal (x ^ 2 * g x) ∂volume) =
        ENNReal.ofReal (p k * ((k : ℝ) ^ 2 * β ^ 2 + β ^ 2 / 12)) := fun k ↦ by
      rw [setLIntegral_congr_fun (measurableSet_roundBin β 0 k) (fun x hx ↦ by rw [hg_bin k x hx])]
      have h_mul : (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 * (p k / β))) =
          fun x : ℝ ↦ ENNReal.ofReal (p k / β) * ENNReal.ofReal (x ^ 2) := funext fun x ↦ by
        rw [mul_comm, ENNReal.ofReal_mul (div_nonneg (hp_nn k) hβ.le)]
      rw [h_mul, lintegral_const_mul _ (continuous_pow 2).measurable.ennreal_ofReal]
      have h_x2_int : IntegrableOn (fun x : ℝ ↦ x ^ 2) (roundBin β 0 k) volume :=
        (continuousOn_pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal h_x2_int (ae_of_all _ fun _ ↦ sq_nonneg _),
        setIntegral_sq_roundBin_zero hβ k, ← ENNReal.ofReal_mul (div_nonneg (hp_nn k) hβ.le)]
      congr 1
      field_simp [hβ.ne']
    simp_rw [h_bin_eq]
    have h_eq : (fun k : ℤ ↦ p k * ((k : ℝ) ^ 2 * β ^ 2 + β ^ 2 / 12)) =
        fun k : ℤ ↦ β ^ 2 * ((k : ℝ) ^ 2 * p k) + (β ^ 2 / 12) * p k := funext fun k ↦ by ring
    have h_sum_sq : Summable (fun k : ℤ ↦ p k * ((k : ℝ) ^ 2 * β ^ 2 + β ^ 2 / 12)) := by
      rw [h_eq]
      exact (hp_sq_hasSum.summable.mul_left _).add (hp_sum.summable.mul_left _)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hp_nn k) (by positivity)) h_sum_sq]
    congr 1
    rw [h_eq, (hp_sq_hasSum.summable.mul_left _).tsum_add (hp_sum.summable.mul_left _),
      tsum_mul_left, tsum_mul_left, hp_sq_hasSum.tsum_eq, hZ₀_sq_eq, hp_sum.tsum_eq, mul_one]
  have hx2_g_int : Integrable (fun x : ℝ ↦ x ^ 2 * g x) volume := by
    refine ⟨((measurable_id.pow_const 2).mul hg_meas).aestronglyMeasurable, ?_⟩
    have h_enorm : (fun x : ℝ ↦ ‖x ^ 2 * g x‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 * g x) :=
      funext fun x ↦ Real.eNorm_of_nonneg (mul_nonneg (sq_nonneg x) (hg_nn x))
    rw [HasFiniteIntegral, h_enorm, h_sq_lintegral]
    exact ENNReal.ofReal_lt_top
  have hμβ_memLp2 : MemLp id 2 μ_β := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id,
      integrable_withDensity_iff_integrable_smul' hg_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hx2_g_int.congr (ae_of_all _ fun x ↦ by
      simp only [ENNReal.toReal_ofReal (hg_nn x), smul_eq_mul, id_eq, mul_comm])
  have hμβ_sq_val : (∫ x, x ^ 2 ∂μ_β) =
      β ^ 2 * (∫ ω, (round (W ω / β + e ω) : ℝ) ^ 2 ∂P) + β ^ 2 / 12 := by
    rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_eq : (∫ x, (ENNReal.ofReal (g x)).toReal • x ^ 2) = ∫ x, x ^ 2 * g x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        simp [ENNReal.toReal_ofReal (hg_nn x), mul_comm])
    rw [h_eq, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg x) (hg_nn x)) hx2_g_int.aestronglyMeasurable,
      h_sq_lintegral, ENNReal.toReal_ofReal (by positivity)]
  have hZ_sq_bound : β ^ 2 * (∫ ω, (round (W ω / β + e ω) : ℝ) ^ 2 ∂P) ≤
      v + 2 * β * M_C * (∫ ω, |W ω| ∂P) + β ^ 2 * M_C ^ 2 := by
    rw [← integral_const_mul]
    have h12 : Integrable (fun ω ↦ W ω ^ 2 + 2 * β * M_C * |W ω|) P :=
      hW_sq_int.add (hW_abs_int.const_mul _)
    have h_rhs_int : Integrable (fun ω ↦ W ω ^ 2 + 2 * β * M_C * |W ω| + β ^ 2 * M_C ^ 2) P :=
      h12.add (integrable_const _)
    have h_mono : (∫ ω, β ^ 2 * (round (W ω / β + e ω) : ℝ) ^ 2 ∂P) ≤
        ∫ ω, (W ω ^ 2 + 2 * β * M_C * |W ω| + β ^ 2 * M_C ^ 2) ∂P := by
      refine integral_mono_ae (hZ_sq_int.const_mul _) h_rhs_int ?_
      filter_upwards [hbdd] with ω hω
      exact sq_mul_round_le hβ hω
    have h_rhs_val : (∫ ω, (W ω ^ 2 + 2 * β * M_C * |W ω| + β ^ 2 * M_C ^ 2) ∂P) =
        v + 2 * β * M_C * (∫ ω, |W ω| ∂P) + β ^ 2 * M_C ^ 2 := by
      rw [integral_add h12 (integrable_const _), integral_add hW_sq_int (hW_abs_int.const_mul _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hW_sq_val]
    exact h_mono.trans_eq h_rhs_val
  set V_β : ℝ := v + 2 * β * M_C * (∫ ω, |W ω| ∂P) + β ^ 2 * M_C ^ 2 + β ^ 2 / 12
  have hV_β_pos : 0 < V_β := by
    have h1 : 0 ≤ 2 * β * M_C * (∫ ω, |W ω| ∂P) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
    dsimp only [V_β]
    positivity
  have hvar_le : Var[id; μ_β] ≤ V_β := by
    have hveq := variance_eq_sub hμβ_memLp2
    simp only [id_eq, Pi.pow_apply] at hveq
    have hsq_nn : 0 ≤ (∫ x, x ∂μ_β) ^ 2 := sq_nonneg _
    dsimp only [V_β]
    linarith
  have hmaxent := diffEntropy_le_of_variance_le hμβ_memLp2 hV_β_pos hvar_le
  rw [hμβ_ent, EReal.coe_le_coe_iff] at hmaxent
  exact hmaxent

/-- **High-rate natural-logarithm rounded entropy limit (family version)**: for `W ∼ N(0, v)`
(`v > 0`) and a family `e : ℝ → Ω → ℝ` of measurable real-valued random variables each
independent of `W` and uniformly bounded almost surely by `C`,
`H(round (W / β + e β)) + log β → 2⁻¹ log(2πev)` as `β → 0⁺`. -/
theorem tendsto_tsum_negMulLog_round_add_log_family
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} {e : ℝ → Ω → ℝ} {v C : ℝ} (hv : 0 < v)
    (hW : Measure.map W P = gaussianReal 0 v.toNNReal)
    (he : ∀ β : ℝ, 0 < β → Measurable (e β))
    (hind : ∀ β : ℝ, 0 < β → IndepFun W (e β) P)
    (hbdd : ∀ β : ℝ, 0 < β → ∀ᵐ ω ∂P, |e β ω| ≤ C) :
    Filter.Tendsto
      (fun β : ℝ ↦
        (∑' k : ℤ, Real.negMulLog (P.real ((fun ω ↦ round (W ω / β + e β ω)) ⁻¹' {k}))) +
          Real.log β)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v))) := by
  set M_C : ℝ := |C| + 1 / 2
  set E_abs : ℝ := ∫ ω, |W ω| ∂P
  let V : ℝ → ℝ := fun β ↦ v + 2 * β * M_C * E_abs + β ^ 2 * M_C ^ 2 + β ^ 2 / 12
  have hV_cont : Continuous V := by fun_prop
  have hV_zero : V 0 = v := by simp [V]
  have hV_tend : Filter.Tendsto V (nhdsWithin 0 (Set.Ioi 0)) (nhds v) := by
    rw [← hV_zero]
    exact hV_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_upper_tend : Filter.Tendsto
      (fun β : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * V β))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v))) := by
    have hmul_tend : Filter.Tendsto (fun β : ℝ ↦ 2 * Real.pi * Real.exp 1 * V β)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi * Real.exp 1 * v)) :=
      tendsto_const_nhds.mul hV_tend
    exact tendsto_const_nhds.mul
      ((Real.continuousAt_log (by positivity : 2 * Real.pi * Real.exp 1 * v ≠ 0)).tendsto.comp
        hmul_tend)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    obtain ⟨hp_sq, _⟩ :=
      rounded_entropy_upper_bound hv hβ hW (he β hβ) (hind β hβ) (hbdd β hβ)
    exact rounded_entropy_lower_bound hv hβ hW (he β hβ) (hind β hβ) hp_sq
  · filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    exact (rounded_entropy_upper_bound hv hβ hW (he β hβ) (hind β hβ) (hbdd β hβ)).2

/-- **High-rate natural-logarithm rounded entropy limit**: for `W ∼ N(0, v)` (`v > 0`) and an
independent bounded measurable real-valued random variable `e`,
`H(round (W / β + e)) + log β → 2⁻¹ log(2πev)` as `β → 0⁺`. -/
theorem tendsto_tsum_negMulLog_round_add_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W e : Ω → ℝ} {v C : ℝ} (hv : 0 < v)
    (hW : Measure.map W P = gaussianReal 0 v.toNNReal)
    (he : Measurable e) (hind : IndepFun W e P) (hbdd : ∀ᵐ ω ∂P, |e ω| ≤ C) :
    Filter.Tendsto
      (fun β : ℝ ↦
        (∑' k : ℤ, Real.negMulLog (P.real ((fun ω ↦ round (W ω / β + e ω)) ⁻¹' {k}))) +
          Real.log β)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v))) :=
  tendsto_tsum_negMulLog_round_add_log_family hv hW (fun _ _ ↦ he) (fun _ _ ↦ hind)
    (fun _ _ ↦ hbdd)

/-- **High-rate base-2 rounded entropy limit (family version)**: for `W ∼ N(0, v)` (`v > 0`)
and a family `e : ℝ → Ω → ℝ` of measurable real-valued random variables each independent of `W`
and uniformly bounded almost surely by `C`,
`H₂(round (W / β + e β)) + log₂ β → 2⁻¹ log₂(2πev)` as `β → 0⁺`. -/
theorem tendsto_shannonEntropy_round_add_log_family
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} {e : ℝ → Ω → ℝ} {v C : ℝ} (hv : 0 < v)
    (hW : Measure.map W P = gaussianReal 0 v.toNNReal)
    (he : ∀ β : ℝ, 0 < β → Measurable (e β))
    (hind : ∀ β : ℝ, 0 < β → IndepFun W (e β) P)
    (hbdd : ∀ β : ℝ, 0 < β → ∀ᵐ ω ∂P, |e β ω| ≤ C) :
    Filter.Tendsto
      (fun β : ℝ ↦
        (∑' k : ℤ, Real.negMulLog (P.real ((fun ω ↦ round (W ω / β + e β ω)) ⁻¹' {k}))) /
          Real.log 2 + Real.logb 2 β)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2⁻¹ * Real.logb 2 (2 * Real.pi * Real.exp 1 * v))) := by
  have h_nat :=
    (tendsto_tsum_negMulLog_round_add_log_family hv hW he hind hbdd).div_const (Real.log 2)
  have h_lim : (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v)) / Real.log 2 =
      2⁻¹ * Real.logb 2 (2 * Real.pi * Real.exp 1 * v) := by
    rw [Real.logb, mul_div_assoc]
  rw [h_lim] at h_nat
  refine h_nat.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β _
  rw [Real.logb, add_div]

/-- **High-rate base-2 rounded entropy limit**: for `W ∼ N(0, v)` (`v > 0`) and an independent
bounded measurable real-valued random variable `e`,
`H₂(round (W / β + e)) + log₂ β → 2⁻¹ log₂(2πev)` as `β → 0⁺`. -/
theorem tendsto_shannonEntropy_round_add_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W e : Ω → ℝ} {v C : ℝ} (hv : 0 < v)
    (hW : Measure.map W P = gaussianReal 0 v.toNNReal)
    (he : Measurable e) (hind : IndepFun W e P) (hbdd : ∀ᵐ ω ∂P, |e ω| ≤ C) :
    Filter.Tendsto
      (fun β : ℝ ↦
        (∑' k : ℤ, Real.negMulLog (P.real ((fun ω ↦ round (W ω / β + e ω)) ⁻¹' {k}))) /
          Real.log 2 + Real.logb 2 β)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2⁻¹ * Real.logb 2 (2 * Real.pi * Real.exp 1 * v))) :=
  tendsto_shannonEntropy_round_add_log_family hv hW (fun _ _ ↦ he) (fun _ _ ↦ hind)
    (fun _ _ ↦ hbdd)

end RoundedEntropyLimit

end InformationTheory
