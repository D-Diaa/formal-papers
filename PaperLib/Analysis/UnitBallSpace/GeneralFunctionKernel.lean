module

public import PaperLib.Analysis.UnitBallSpace.GeneralFunctionSpace

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Cauchy--Szegő Test Kernels in General Function Spaces $F(p, q, s)$

Proves uniform $F(p, q, s)$ quasi-norm bounds (`Complex.memGeneralFunctionSpace_testKernel`)
for normalized Cauchy--Szegő test kernels
$$F_a(z) = (1 - \|a\|^2)^{\gamma + 1 - \alpha} (1 - \langle a, z \rangle)^{-\gamma},
\qquad \alpha = \frac{n + 1 + q}{p},$$
on `Complex.unitBall n` for every $\gamma > \max(0, \alpha - 1)$, together with an explicit
non-vacuity witness on $\mathbb{B}_2$ (`Complex.generalFunctionSpace_fin2_witness`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Pointwise

namespace Complex

open PaperLib.Complex

private abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

private abbrev halfBall (n : ℕ) (a : Cn n) : Set (Cn n) :=
  {z ∈ unitBall n | ‖unitBallAut a z‖ ≤ 1 / 2}

private noncomputable abbrev gfsPhi {n : ℕ} (p q s : ℝ) (f : Cn n → ℂ) (a z : Cn n) : ℝ :=
  ‖radialDeriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q * unitBallGreen a z ^ s

private lemma ae_mem_unitBall (n : ℕ) : ∀ᵐ z ∂normalizedBallVolume n, z ∈ unitBall n :=
  unitBall_def n ▸ ae_mem_ball_normalizedBallVolume n

private lemma one_sub_norm_sq_pos {n : ℕ} {z : Cn n} (hz : z ∈ unitBall n) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [norm_nonneg z, mem_unitBall_iff.mp hz]

private lemma aestronglyMeasurable_unitBall {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : Cn n → E} (hg : ContinuousOn g (unitBall n)) :
    AEStronglyMeasurable g (normalizedBallVolume n) :=
  weightedBallMeasure_zero n ▸ aestronglyMeasurable_weightedBallMeasure_of_continuousOn
    (n := n) (s := 0) (unitBall_def n ▸ hg)

private lemma aemeasurable_weight {n : ℕ} {a : Cn n} (ha : a ∈ unitBall n) (q s : ℝ) :
    AEMeasurable (fun z ↦ (1 - ‖z‖ ^ 2) ^ q * unitBallGreen a z ^ s) (normalizedBallVolume n) :=
  ((continuous_const.sub (continuous_norm.pow 2)).aemeasurable.pow_const q).mul
    (((Real.measurable_log.comp_aemeasurable (aestronglyMeasurable_unitBall
      (differentiableOn_unitBallAut ha).continuousOn).norm.aemeasurable).neg.pow_const s).congr
      ((ae_mem_unitBall n).mono fun _ hz ↦ by
        simp only [Function.comp_apply, Pi.neg_apply, unitBallGreen_symm hz ha, unitBallGreen_def]))

private lemma aestronglyMeasurable_integrand {n : ℕ} {p q s : ℝ} {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) {a : Cn n} (ha : a ∈ unitBall n) :
    AEStronglyMeasurable (gfsPhi p q s f a) (normalizedBallVolume n) :=
  ((((aestronglyMeasurable_unitBall (differentiableOn_radialDeriv
    (isOpen_unitBall n) hf).continuousOn).norm.aemeasurable.pow_const p).mul
    (aemeasurable_weight ha q s)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [gfsPhi]; ring)).aestronglyMeasurable

private lemma gfsPhi_nonneg {n : ℕ} (p q s : ℝ) (f : Cn n → ℂ) {a z : Cn n}
    (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) : 0 ≤ gfsPhi p q s f a z :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
    (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le q))
    (Real.rpow_nonneg (unitBallGreen_nonneg hz ha) s)

private lemma unitBallAut_eq_unitBallMobius {n : ℕ} (a z : Cn n) :
    unitBallAut a z = unitBallMobius a z := by
  rw [unitBallAut_def, unitBallMobius_def]; split_ifs <;> simp

private lemma finrank_euclideanComplex (n : ℕ) : Module.finrank ℝ (Cn n) = 2 * n := by
  have h := Module.finrank_mul_finrank ℝ ℂ (Cn n)
  rwa [Complex.finrank_real_complex, finrank_euclideanSpace_fin, eq_comm] at h

private lemma integrableOn_normalized_of_volume {n : ℕ} {S : Set (Cn n)} (hSm : MeasurableSet S)
    (hSs : S ⊆ Metric.ball 0 1) {g : Cn n → ℝ} (hg : IntegrableOn g S volume) :
    IntegrableOn g S (normalizedBallVolume n) := by
  rw [IntegrableOn, normalizedBallVolume_def, Measure.restrict_smul,
    Measure.restrict_restrict hSm, Set.inter_eq_left.mpr hSs]
  exact hg.smul_measure (ENNReal.inv_ne_top.mpr (measure_ball_pos volume _ zero_lt_one).ne')

private lemma one_sub_inner_lower_of_halfBall {n : ℕ} {a b z : Cn n}
    (ha : a ∈ unitBall n) (hb : b ∈ unitBall n) (hz : z ∈ halfBall n b) :
    (1 / 3 : ℝ) * ‖1 - inner ℂ a b‖ ≤ ‖1 - inner ℂ a z‖ := by
  have ha_b : a ∈ Metric.ball (0 : Cn n) 1 := unitBall_def n ▸ ha
  have hb_b : b ∈ Metric.ball (0 : Cn n) 1 := unitBall_def n ▸ hb
  have hz_b : z ∈ Metric.ball (0 : Cn n) 1 := unitBall_def n ▸ hz.1
  let u := unitBallMobius b z
  let v := unitBallMobius b a
  have hu_le : ‖u‖ ≤ 1 / 2 := by
    dsimp only [u]; rw [← unitBallAut_eq_unitBallMobius]; exact hz.2
  have hu_ball : u ∈ Metric.ball (0 : Cn n) 1 :=
    mem_ball_zero_iff.mpr (hu_le.trans_lt (by norm_num))
  have hv_ball : v ∈ Metric.ball (0 : Cn n) 1 := mapsTo_unitBallMobius hb_b ha_b
  have h1 := one_sub_inner_unitBallMobius hb_b (ball_subset_closedBall hu_ball)
    (ball_subset_closedBall hv_ball)
  have h2 := one_sub_inner_unitBallMobius hb_b (mem_closedBall_self zero_le_one)
    (ball_subset_closedBall hv_ball)
  rw [unitBallMobius_unitBallMobius hb_b hz_b, unitBallMobius_unitBallMobius hb_b ha_b] at h1
  rw [unitBallMobius_unitBallMobius hb_b ha_b, unitBallMobius_zero_right] at h2
  simp only [inner_zero_right, sub_zero, mul_one, one_mul] at h2
  have hvb_ne : 1 - inner ℂ v b ≠ 0 :=
    one_sub_inner_ne_zero_of_mem_ball_closedBall (hb_b |> fun _ ↦ hv_ball)
      (ball_subset_closedBall hb_b)
  have hbu_ne : 1 - inner ℂ b u ≠ 0 :=
    one_sub_inner_ne_zero_of_mem_ball_closedBall hb_b (ball_subset_closedBall hu_ball)
  have hratio : 1 - inner ℂ a z =
      (1 - inner ℂ a b) * (1 - inner ℂ v u) / (1 - inner ℂ b u) := by
    rw [h1, h2]; field_simp [hvb_ne, hbu_ne]
  have hvu_in : ‖inner ℂ v u‖ ≤ 1 / 2 := (norm_inner_le_norm v u).trans (by
    nlinarith [norm_nonneg v, norm_nonneg u, mem_ball_zero_iff.mp hv_ball])
  have hbu_in : ‖inner ℂ b u‖ ≤ 1 / 2 := (norm_inner_le_norm b u).trans (by
    nlinarith [norm_nonneg b, norm_nonneg u, mem_ball_zero_iff.mp hb_b])
  have hvu_lb : 1 / 2 ≤ ‖1 - inner ℂ v u‖ := by
    have := norm_sub_norm_le (1 : ℂ) (inner ℂ v u); rw [norm_one] at this; linarith
  have hbu_ub : ‖1 - inner ℂ b u‖ ≤ 3 / 2 :=
    (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
  have hbu_pos : 0 < ‖1 - inner ℂ b u‖ := norm_pos_iff.mpr hbu_ne
  rw [hratio, norm_div, norm_mul, div_eq_mul_inv]
  have hinv : (2 / 3 : ℝ) ≤ ‖1 - inner ℂ b u‖⁻¹ := by
    rw [← one_div, le_one_div (by norm_num) hbu_pos]; linarith
  calc (1 / 3 : ℝ) * ‖1 - inner ℂ a b‖
      = ‖1 - inner ℂ a b‖ * (1 / 2) * (2 / 3) := by ring
    _ ≤ ‖1 - inner ℂ a b‖ * ‖1 - inner ℂ v u‖ * ‖1 - inner ℂ b u‖⁻¹ := by
        gcongr

private lemma one_sub_norm_sq_le_two_mul_norm_one_sub_inner {n : ℕ} {a b : Cn n}
    (ha : a ∈ unitBall n) (hb : b ∈ unitBall n) :
    1 - ‖a‖ ^ 2 ≤ 2 * ‖1 - inner ℂ a b‖ := by
  have ha1 : ‖a‖ < 1 := mem_unitBall_iff.mp ha
  have hb1 : ‖b‖ < 1 := mem_unitBall_iff.mp hb
  have hin : ‖inner ℂ a b‖ ≤ ‖a‖ :=
    (norm_inner_le_norm a b).trans (mul_le_of_le_one_right (norm_nonneg a) hb1.le)
  have hlow : 1 - ‖a‖ ≤ ‖1 - inner ℂ a b‖ := by
    have := norm_sub_norm_le (1 : ℂ) (inner ℂ a b); rw [norm_one] at this; linarith
  nlinarith [norm_nonneg a]

private lemma integrableOn_neg_log_rpow_half {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun w : Cn n ↦ (-Real.log ‖w‖) ^ s)
      (closedBall (0 : Cn n) (1 / 2)) (normalizedBallVolume n) := by
  let ε : ℝ := (n : ℝ) / s
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hε : 0 < ε := div_pos hn_pos hs
  have hfin : -(Module.finrank ℝ (Cn n) : ℝ) < -(n : ℝ) := by
    rw [finrank_euclideanComplex]; push_cast; linarith
  have hnorm_int : IntegrableOn (fun w : Cn n ↦ ‖w‖ ^ (-(n : ℝ)))
      (closedBall (0 : Cn n) (1 / 2)) volume :=
    (TauCeti.integrableOn_norm_rpow_ball (E := Cn n) (mu := volume) hfin
      (R := 3 / 4)).mono_set (closedBall_subset_ball (by norm_num))
  have hmeas : AEStronglyMeasurable (fun w : Cn n ↦ (-Real.log ‖w‖) ^ s)
      (volume.restrict (closedBall (0 : Cn n) (1 / 2))) :=
    ((Real.measurable_log.comp continuous_norm.measurable).neg.pow_const s).aestronglyMeasurable
  have hvol : IntegrableOn (fun w : Cn n ↦ (-Real.log ‖w‖) ^ s)
      (closedBall (0 : Cn n) (1 / 2)) volume := by
    refine Integrable.mono' (hnorm_int.const_mul (ε ^ (-s))) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
    have hw_half : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hw
    have hlog_nn : 0 ≤ -Real.log ‖w‖ :=
      neg_nonneg.mpr (Real.log_nonpos (norm_nonneg w) (by linarith))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn s)]
    by_cases hw0 : w = 0
    · subst hw0
      simp only [norm_zero, Real.log_zero, neg_zero, Real.zero_rpow hs.ne',
        Real.zero_rpow (neg_ne_zero.mpr hn_pos.ne'), mul_zero, le_refl]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hlog_le : -Real.log ‖w‖ ≤ ε⁻¹ * ‖w‖ ^ (-ε) := by
        rw [← Real.log_inv]
        have h1 := Real.log_le_rpow_div (inv_nonneg.mpr hw_pos.le) hε
        rwa [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, div_eq_inv_mul] at h1
      calc (-Real.log ‖w‖) ^ s
          ≤ (ε⁻¹ * ‖w‖ ^ (-ε)) ^ s := Real.rpow_le_rpow hlog_nn hlog_le hs.le
        _ = ε ^ (-s) * ‖w‖ ^ (-(n : ℝ)) := by
            rw [Real.mul_rpow (inv_nonneg.mpr hε.le) (Real.rpow_nonneg hw_pos.le _),
              Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, ← Real.rpow_mul hw_pos.le,
              show (-ε) * s = -(n : ℝ) by dsimp only [ε]; field_simp [hs.ne']]
  exact integrableOn_normalized_of_volume measurableSet_closedBall
    (closedBall_subset_ball (by norm_num)) hvol

private lemma unitBallGreen_le_two_mul_one_sub_sq {n : ℕ} {b z : Cn n}
    (hb : b ∈ unitBall n) (hz : z ∈ unitBall n) (hgt : 1 / 2 < ‖unitBallAut b z‖) :
    unitBallGreen b z ≤ 2 * (1 - ‖unitBallAut b z‖ ^ 2) := by
  let t : ℝ := ‖unitBallAut b z‖
  have ht_pos : 0 < t := lt_trans (by norm_num) hgt
  have ht_lt : t < 1 := mem_unitBall_iff.mp (unitBallAut_mem_unitBall hb hz)
  have hlog : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
  rw [unitBallGreen_def, norm_unitBallAut_symm hz hb, ← Real.log_inv]
  change Real.log t⁻¹ ≤ 2 * (1 - t ^ 2)
  have hinv_le : t⁻¹ - 1 ≤ 2 * (1 - t) := by
    rw [inv_eq_one_div, div_sub_one ht_pos.ne', div_le_iff₀ ht_pos]
    nlinarith
  nlinarith

private lemma integrable_one_sub_norm_sq_rpow {n : ℕ} {t : ℝ} (ht : -1 < t) :
    Integrable (fun z : Cn n ↦ (1 - ‖z‖ ^ 2) ^ t) (normalizedBallVolume n) := by
  have : IsFiniteMeasure (weightedBallMeasure n t) := isFiniteMeasure_weightedBallMeasure ht
  have hlt : ∫⁻ z : Cn n, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ t) ∂normalizedBallVolume n < ⊤ := by
    have hm := measure_lt_top (weightedBallMeasure n t) Set.univ
    rwa [weightedBallMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
  have hmeas : AEStronglyMeasurable (fun z : Cn n ↦ (1 - ‖z‖ ^ 2) ^ t)
      (normalizedBallVolume n) :=
    ((continuous_const.sub (continuous_norm.pow 2)).aemeasurable.pow_const t).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae ((ae_mem_unitBall n).mono fun z hz ↦ ?_)]
  · exact hlt
  · rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le t)]

private lemma integrable_weighted_cauchyKernel_rpow {n : ℕ} {t e : ℝ} (ht : -1 < t)
    {c : Cn n} (hc : c ∈ unitBall n) :
    Integrable (fun z : Cn n ↦ (1 - ‖z‖ ^ 2) ^ t * ‖1 - inner ℂ c z‖ ^ e)
      (normalizedBallVolume n) := by
  have hc1 : ‖c‖ < 1 := mem_unitBall_iff.mp hc
  let M : ℝ := max ((1 - ‖c‖) ^ e) ((2 : ℝ) ^ e)
  have hmeas : AEStronglyMeasurable
      (fun z : Cn n ↦ (1 - ‖z‖ ^ 2) ^ t * ‖1 - inner ℂ c z‖ ^ e) (normalizedBallVolume n) :=
    (((continuous_const.sub (continuous_norm.pow 2)).aemeasurable.pow_const t).mul
      (((continuous_const.sub (innerSL ℂ c).continuous).norm.aemeasurable).pow_const e)
      ).aestronglyMeasurable
  refine Integrable.mono' ((integrable_one_sub_norm_sq_rpow ht).const_mul M) hmeas ?_
  filter_upwards [ae_mem_unitBall n] with z hz
  have hz1 : ‖z‖ < 1 := mem_unitBall_iff.mp hz
  have hin_le : ‖inner ℂ c z‖ ≤ ‖c‖ :=
    (norm_inner_le_norm c z).trans (mul_le_of_le_one_right (norm_nonneg c) hz1.le)
  have hlow : 1 - ‖c‖ ≤ ‖1 - inner ℂ c z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (inner ℂ c z); rw [norm_one] at this; linarith
  have hup : ‖1 - inner ℂ c z‖ ≤ 2 := (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
  have hpow : ‖1 - inner ℂ c z‖ ^ e ≤ M := by
    rcases le_total 0 e with he | he
    · exact (Real.rpow_le_rpow (norm_nonneg _) hup he).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by linarith) hlow he).trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le t)
    (Real.rpow_nonneg (norm_nonneg _) e)), mul_comm M]
  exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le t)

/-! ### Uniform $F(p, q, s)$ Bounds for Normalized Test Kernels -/

/-- Uniform $F(p, q, s)$ bound for normalized Cauchy--Szegő test kernels
$F_a(z) = (1 - \|a\|^2)^{\gamma + 1 - \alpha} (1 - \langle a, z \rangle)^{-\gamma}$
with $\alpha = (n + 1 + q) / p$ and $\gamma > \max(0, \alpha - 1)$. -/
theorem memGeneralFunctionSpace_testKernel {n : ℕ} [NeZero n] {p q s γ : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hq : max (-(n : ℝ) - 1) (-s - 1) < q)
    (hγ : max 0 (((n : ℝ) + 1 + q) / p - 1) < γ) :
    ∃ C > (0 : ℝ), ∀ {a : EuclideanSpace ℂ (Fin n)}, a ∈ unitBall n →
      let F : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦
        (((1 - ‖a‖ ^ 2) ^ (γ + 1 - ((n : ℝ) + 1 + q) / p) : ℝ) : ℂ) *
          unitBallCauchyKernel a γ z
      MemGeneralFunctionSpace n p q s F ∧ generalFunctionQuasinorm n p q s F ≤ C := by
  let A : ℝ := (n : ℝ) + 1 + q
  let α : ℝ := A / p
  let β : ℝ := γ + 1 - α
  have hA : 0 < A := by dsimp only [A]; linarith [lt_of_le_of_lt (le_max_left _ _) hq]
  have hqs : -1 < q + s := by linarith [lt_of_le_of_lt (le_max_right _ _) hq]
  have hγ_pos : 0 < γ := lt_of_le_of_lt (le_max_left _ _) hγ
  have hβ : 0 < β := by
    dsimp only [β, α, A]; linarith [lt_of_le_of_lt (le_max_right _ _) hγ]
  have hpβ : p * β = p * (γ + 1) - A := by
    dsimp only [β, α, A]; field_simp [hp.ne']
  let B : ℝ := A + s
  have hB : 0 < B := add_pos hA hs
  let u : ℝ := B / A
  let v : ℝ := B / s
  have huv_conj : u.HolderConjugate v := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hA).mpr (by dsimp only [B]; linarith), ?_⟩
    dsimp only [u, v, B]; field_simp [hA.ne', hs.ne']
  have hu_pos : 0 < u := div_pos hB hA
  have hv_pos : 0 < v := div_pos hB hs
  let I_log : ℝ := ∫ w in closedBall (0 : Cn n) (1 / 2),
    (-Real.log ‖w‖) ^ s ∂normalizedBallVolume n
  have hI_log_nn : 0 ≤ I_log := setIntegral_nonneg measurableSet_closedBall fun w hw ↦
    Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg w)
      ((mem_closedBall_zero_iff.mp hw).trans (by norm_num)))) s
  have hc₁ : 0 < p * β * u := mul_pos (mul_pos hp hβ) hu_pos
  obtain ⟨C_FR1, hC_FR1, hFR1⟩ := forelliRudin_ball_integral_le (n := n) hqs hc₁
  obtain ⟨C_FR2, hC_FR2, hFR2⟩ := forelliRudin_ball_integral_le (n := n) hqs hB
  let K₁ : ℝ := γ ^ p * 3 ^ (p * (γ + 1)) * max ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q) *
    (4 : ℝ) ^ (n + 1) * I_log * 2 ^ (p * (γ + 1))
  let K₂ : ℝ := γ ^ p * 2 ^ s * (C_FR1 / u + C_FR2 / v)
  let C_pre : ℝ := 1 + K₁ + K₂
  have hC_pre : 0 < C_pre := by dsimp only [C_pre, K₁, K₂]; positivity
  refine ⟨C_pre ^ (1 / p), Real.rpow_pos_of_pos hC_pre _, fun {a} ha ↦ ?_⟩
  dsimp only
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos ha
  let F : Cn n → ℂ := fun z ↦
    (((1 - ‖a‖ ^ 2) ^ β : ℝ) : ℂ) * unitBallCauchyKernel a γ z
  have hF_diff : DifferentiableOn ℂ F (unitBall n) :=
    (differentiableOn_unitBallCauchyKernel ha γ).const_mul _
  have hrad_le : ∀ {z : Cn n}, z ∈ unitBall n →
      ‖radialDeriv F z‖ ^ p ≤ γ ^ p * (1 - ‖a‖ ^ 2) ^ (p * β) *
        ‖1 - inner ℂ a z‖ ^ (-p * (γ + 1)) := fun {z} hz ↦ by
    have hrad : radialDeriv F z = (((1 - ‖a‖ ^ 2) ^ β : ℝ) : ℂ) *
        ((γ : ℂ) * inner ℂ a z * unitBallCauchyKernel a (γ + 1) z) := by
      have h1 : radialDeriv (fun w ↦ (((1 - ‖a‖ ^ 2) ^ β : ℝ) : ℂ) •
          unitBallCauchyKernel a γ w) z = (((1 - ‖a‖ ^ 2) ^ β : ℝ) : ℂ) •
          radialDeriv (unitBallCauchyKernel a γ) z :=
        radialDeriv_const_smul (((1 - ‖a‖ ^ 2) ^ β : ℝ) : ℂ) (unitBallCauchyKernel a γ) z
      simpa only [smul_eq_mul, radialDeriv_unitBallCauchyKernel ha hz γ] using h1
    have hin1 : ‖inner ℂ a z‖ ≤ 1 := (norm_inner_le_norm a z).trans (by
      nlinarith [norm_nonneg a, norm_nonneg z, mem_unitBall_iff.mp ha, mem_unitBall_iff.mp hz])
    have hnorm_rad : ‖radialDeriv F z‖ ≤
        (1 - ‖a‖ ^ 2) ^ β * (γ * ‖1 - inner ℂ a z‖ ^ (-(γ + 1))) := by
      rw [hrad, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg ha1.le _), Complex.norm_real,
        Real.norm_of_nonneg hγ_pos.le, norm_unitBallCauchyKernel ha hz (γ + 1)]
      exact mul_le_mul_of_nonneg_left (by
        calc γ * ‖inner ℂ a z‖ * ‖1 - inner ℂ a z‖ ^ (-(γ + 1))
            ≤ γ * 1 * ‖1 - inner ℂ a z‖ ^ (-(γ + 1)) := by gcongr
          _ = γ * ‖1 - inner ℂ a z‖ ^ (-(γ + 1)) := by ring)
        (Real.rpow_nonneg ha1.le _)
    calc ‖radialDeriv F z‖ ^ p
        ≤ ((1 - ‖a‖ ^ 2) ^ β * (γ * ‖1 - inner ℂ a z‖ ^ (-(γ + 1)))) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm_rad hp.le
      _ = γ ^ p * (1 - ‖a‖ ^ 2) ^ (p * β) * ‖1 - inner ℂ a z‖ ^ (-p * (γ + 1)) := by
          rw [Real.mul_rpow (Real.rpow_nonneg ha1.le _) (by positivity),
            Real.mul_rpow hγ_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul ha1.le, ← Real.rpow_mul (norm_nonneg _), mul_comm β p,
            show -(γ + 1) * p = -p * (γ + 1) by ring]; ring
  have hpiece : ∀ b ∈ unitBall n,
      Integrable (gfsPhi p q s F b) (normalizedBallVolume n) ∧
        generalFunctionIntegral n p q s F b ≤ K₁ + K₂ := fun b hb ↦ by
    have hb1 : 0 < 1 - ‖b‖ ^ 2 := one_sub_norm_sq_pos hb
    have hE_m : MeasurableSet (halfBall n b) :=
      (isCompact_pseudoHyperbolic_half_ball hb).measurableSet
    have hgreen_mob : ∀ w ∈ closedBall (0 : Cn n) (1 / 2),
        unitBallGreen b (unitBallMobius b w) ^ s = (-Real.log ‖w‖) ^ s := fun w hw ↦ by
      have hw1 : w ∈ unitBall n := mem_unitBall_iff.mpr
        ((mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num))
      have hmob1 : unitBallMobius b w ∈ unitBall n :=
        unitBall_def n ▸ mapsTo_unitBallMobius (unitBall_def n ▸ hb) (unitBall_def n ▸ hw1)
      rw [unitBallGreen_def, norm_unitBallAut_symm hmob1 hb, unitBallAut_eq_unitBallMobius,
        unitBallMobius_unitBallMobius (unitBall_def n ▸ hb) (unitBall_def n ▸ hw1)]
    have hcb_int : IntegrableOn (fun w ↦ unitBallGreen b (unitBallMobius b w) ^ s)
        (closedBall (0 : Cn n) (1 / 2)) (normalizedBallVolume n) :=
      (integrableOn_neg_log_rpow_half (n := n) hs).congr_fun
        (fun w hw ↦ (hgreen_mob w hw).symm) measurableSet_closedBall
    obtain ⟨hG_int_E, _, hG_ub⟩ := integral_pseudoHyperbolic_half_ball_bounds hb hcb_int
      fun z hz ↦ Real.rpow_nonneg (unitBallGreen_nonneg hz hb) s
    let M₁ : ℝ := γ ^ p * (1 - ‖a‖ ^ 2) ^ (p * β) *
      (3 ^ (p * (γ + 1)) * ‖1 - inner ℂ a b‖ ^ (-p * (γ + 1))) *
      (max ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q) * (1 - ‖b‖ ^ 2) ^ q)
    have hE_pt : ∀ z ∈ halfBall n b, gfsPhi p q s F b z ≤ M₁ * unitBallGreen b z ^ s :=
      fun z hz ↦ by
        have h1_in : ‖1 - inner ℂ a z‖ ^ (-p * (γ + 1)) ≤
            3 ^ (p * (γ + 1)) * ‖1 - inner ℂ a b‖ ^ (-p * (γ + 1)) := by
          have hpos : 0 < (1 / 3 : ℝ) * ‖1 - inner ℂ a b‖ := mul_pos (by norm_num)
            (norm_pos_iff.mpr (inner_unitBall_ne_one ha hb))
          have hle := Real.rpow_le_rpow_of_nonpos hpos
            (one_sub_inner_lower_of_halfBall ha hb hz) (by nlinarith : -p * (γ + 1) ≤ 0)
          have hexp3 : -(-p * (γ + 1)) = p * (γ + 1) := by ring
          rw [Real.mul_rpow (by norm_num) (norm_nonneg _), one_div,
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), hexp3] at hle
          exact hle
        have h2_q := (one_sub_norm_sq_rpow_bounds_of_pseudoHyperbolic_half hb hz.1 hz.2 q).2
        have := hrad_le hz.1
        have := Real.rpow_nonneg (one_sub_norm_sq_pos hz.1).le q
        have := Real.rpow_nonneg (unitBallGreen_nonneg hz.1 hb) s
        dsimp only [gfsPhi, M₁]
        calc ‖radialDeriv F z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q * unitBallGreen b z ^ s
            ≤ (γ ^ p * (1 - ‖a‖ ^ 2) ^ (p * β) * ‖1 - inner ℂ a z‖ ^ (-p * (γ + 1))) *
                (max ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q) * (1 - ‖b‖ ^ 2) ^ q) *
                unitBallGreen b z ^ s := by gcongr
          _ ≤ (γ ^ p * (1 - ‖a‖ ^ 2) ^ (p * β) *
                (3 ^ (p * (γ + 1)) * ‖1 - inner ℂ a b‖ ^ (-p * (γ + 1)))) *
                (max ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q) * (1 - ‖b‖ ^ 2) ^ q) *
                unitBallGreen b z ^ s := by gcongr
          _ = M₁ * unitBallGreen b z ^ s := by ring
    have hint_E : IntegrableOn (gfsPhi p q s F b) (halfBall n b) (normalizedBallVolume n) := by
      refine Integrable.mono' (hG_int_E.const_mul M₁)
        ((aestronglyMeasurable_integrand hF_diff hb).restrict) ?_
      filter_upwards [ae_restrict_mem hE_m] with z hz
      rw [Real.norm_of_nonneg (gfsPhi_nonneg p q s F hb hz.1)]
      exact hE_pt z hz
    have hE_le : ∫ z in halfBall n b, gfsPhi p q s F b z ∂normalizedBallVolume n ≤ K₁ := by
      have h1 : ∫ z in halfBall n b, gfsPhi p q s F b z ∂normalizedBallVolume n ≤
          M₁ * ∫ z in halfBall n b, unitBallGreen b z ^ s ∂normalizedBallVolume n := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hint_E (hG_int_E.const_mul M₁) hE_m hE_pt
      have hmob_eq : ∫ w in closedBall (0 : Cn n) (1 / 2),
          unitBallGreen b (unitBallMobius b w) ^ s ∂normalizedBallVolume n = I_log :=
        setIntegral_congr_fun measurableSet_closedBall hgreen_mob
      rw [hmob_eq] at hG_ub
      have hM₁_nn : 0 ≤ M₁ := by dsimp only [M₁]; positivity
      have hab_pos : 0 < ‖1 - inner ℂ a b‖ := norm_pos_iff.mpr (inner_unitBall_ne_one ha hb)
      have ha_ab : (1 - ‖a‖ ^ 2) ^ (p * β) ≤
          (2 : ℝ) ^ (p * β) * ‖1 - inner ℂ a b‖ ^ (p * β) := by
        rw [← Real.mul_rpow zero_le_two hab_pos.le]
        exact Real.rpow_le_rpow ha1.le
          (one_sub_norm_sq_le_two_mul_norm_one_sub_inner ha hb) (mul_pos hp hβ).le
      have hb_ab : (1 - ‖b‖ ^ 2) ^ A ≤ (2 : ℝ) ^ A * ‖1 - inner ℂ a b‖ ^ A := by
        have hab_symm : ‖1 - inner ℂ b a‖ = ‖1 - inner ℂ a b‖ := by
          rw [← Complex.norm_conj (1 - inner ℂ b a), map_sub, map_one, inner_conj_symm]
        rw [← Real.mul_rpow zero_le_two hab_pos.le, ← hab_symm]
        exact Real.rpow_le_rpow hb1.le (one_sub_norm_sq_le_two_mul_norm_one_sub_inner hb ha) hA.le
      have hpow_comb : (1 - ‖a‖ ^ 2) ^ (p * β) * (1 - ‖b‖ ^ 2) ^ (q + (n + 1 : ℕ)) *
          ‖1 - inner ℂ a b‖ ^ (-p * (γ + 1)) ≤ (2 : ℝ) ^ (p * (γ + 1)) := by
        have hq_eq : q + (n + 1 : ℕ) = A := by dsimp only [A]; push_cast; ring
        rw [hq_eq]
        calc (1 - ‖a‖ ^ 2) ^ (p * β) * (1 - ‖b‖ ^ 2) ^ A * ‖1 - inner ℂ a b‖ ^ (-p * (γ + 1))
            ≤ ((2 : ℝ) ^ (p * β) * ‖1 - inner ℂ a b‖ ^ (p * β)) *
                ((2 : ℝ) ^ A * ‖1 - inner ℂ a b‖ ^ A) *
                ‖1 - inner ℂ a b‖ ^ (-p * (γ + 1)) := by gcongr
          _ = (2 ^ (p * β) * 2 ^ A) *
                (‖1 - inner ℂ a b‖ ^ (p * β) * ‖1 - inner ℂ a b‖ ^ A *
                  ‖1 - inner ℂ a b‖ ^ (-p * (γ + 1))) := by ring
          _ = 2 ^ (p * (γ + 1)) * 1 := by
              rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add hab_pos,
                ← Real.rpow_add hab_pos, show p * β + A = p * (γ + 1) by rw [hpβ]; ring,
                show p * (γ + 1) + -p * (γ + 1) = 0 by ring, Real.rpow_zero]
          _ = 2 ^ (p * (γ + 1)) := mul_one _
      have hb_exp : (1 - ‖b‖ ^ 2) ^ q * (1 - ‖b‖ ^ 2) ^ (n + 1 : ℕ) =
          (1 - ‖b‖ ^ 2) ^ (q + (n + 1 : ℕ)) := by
        rw [← Real.rpow_natCast (1 - ‖b‖ ^ 2), ← Real.rpow_add hb1]
      calc ∫ z in halfBall n b, gfsPhi p q s F b z ∂normalizedBallVolume n
          ≤ M₁ * ((4 * (1 - ‖b‖ ^ 2)) ^ (n + 1) * I_log) :=
            h1.trans (mul_le_mul_of_nonneg_left hG_ub hM₁_nn)
        _ = (γ ^ p * 3 ^ (p * (γ + 1)) * max ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q) *
              (4 : ℝ) ^ (n + 1) * I_log) *
              ((1 - ‖a‖ ^ 2) ^ (p * β) *
                ((1 - ‖b‖ ^ 2) ^ q * (1 - ‖b‖ ^ 2) ^ (n + 1 : ℕ)) *
                ‖1 - inner ℂ a b‖ ^ (-p * (γ + 1))) := by
            dsimp only [M₁]; rw [mul_pow]; ring
        _ = (γ ^ p * 3 ^ (p * (γ + 1)) * max ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q) *
              (4 : ℝ) ^ (n + 1) * I_log) *
              ((1 - ‖a‖ ^ 2) ^ (p * β) * (1 - ‖b‖ ^ 2) ^ (q + (n + 1 : ℕ)) *
                ‖1 - inner ℂ a b‖ ^ (-p * (γ + 1))) := by rw [hb_exp]
        _ ≤ K₁ := by dsimp only [K₁]; gcongr
    let f₁ : Cn n → ℝ := fun z ↦ (1 - ‖z‖ ^ 2) ^ (q + s) *
      ((1 - ‖a‖ ^ 2) ^ (p * β * u) * ‖1 - inner ℂ a z‖ ^ (-p * (γ + 1) * u) / u)
    let f₂ : Cn n → ℝ := fun z ↦ (1 - ‖z‖ ^ 2) ^ (q + s) *
      ((1 - ‖b‖ ^ 2) ^ B * ‖1 - inner ℂ b z‖ ^ (-2 * B) / v)
    let D : Cn n → ℝ := fun z ↦ (γ ^ p * 2 ^ s) * (f₁ z + f₂ z)
    have hf₁_int : Integrable f₁ (normalizedBallVolume n) := by
      have h0 := (integrable_weighted_cauchyKernel_rpow (n := n) (e := -p * (γ + 1) * u)
        hqs ha).const_mul ((1 - ‖a‖ ^ 2) ^ (p * β * u) / u)
      refine h0.congr (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only [f₁]; ring
    have hf₂_int : Integrable f₂ (normalizedBallVolume n) := by
      have h0 := (integrable_weighted_cauchyKernel_rpow (n := n) (e := -2 * B)
        hqs hb).const_mul ((1 - ‖b‖ ^ 2) ^ B / v)
      refine h0.congr (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only [f₂]; ring
    have hD_int : Integrable D (normalizedBallVolume n) := (hf₁_int.add hf₂_int).const_mul _
    have hD_bd : ∀ z ∈ unitBall n ∩ (halfBall n b)ᶜ, gfsPhi p q s F b z ≤ D z :=
      fun z ⟨hz, hz_nE⟩ ↦ by
        have hgt : 1 / 2 < ‖unitBallAut b z‖ := by
          by_contra hle; push Not at hle; exact hz_nE ⟨hz, hle⟩
        have hz1 : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
        have hgreen : unitBallGreen b z ^ s ≤
            (2 : ℝ) ^ s * (1 - ‖unitBallAut b z‖ ^ 2) ^ s := by
          have h_aut_nn : 0 ≤ 1 - ‖unitBallAut b z‖ ^ 2 := by
            have := mem_unitBall_iff.mp (unitBallAut_mem_unitBall hb hz)
            nlinarith [norm_nonneg (unitBallAut b z)]
          rw [← Real.mul_rpow zero_le_two h_aut_nn]
          exact Real.rpow_le_rpow (unitBallGreen_nonneg hz hb)
            (unitBallGreen_le_two_mul_one_sub_sq hb hz hgt) hs.le
        have hgreen' : unitBallGreen b z ^ s ≤ (2 : ℝ) ^ s * ((1 - ‖b‖ ^ 2) ^ s *
            (1 - ‖z‖ ^ 2) ^ s * ‖1 - inner ℂ b z‖ ^ (-2 * s)) := by
          refine hgreen.trans_eq ?_
          rw [one_sub_norm_unitBallAut_sq hb hz, Real.div_rpow (mul_nonneg hb1.le hz1.le)
            (sq_nonneg _), Real.mul_rpow hb1.le hz1.le, ← Real.rpow_natCast ‖1 - inner ℂ b z‖ 2,
            ← Real.rpow_mul (norm_nonneg _), div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _),
            show -(((2 : ℕ) : ℝ) * s) = -2 * s by push_cast; ring]
        let X : ℝ := (1 - ‖a‖ ^ 2) ^ (p * β) * ‖1 - inner ℂ a z‖ ^ (-p * (γ + 1))
        let Y : ℝ := (1 - ‖b‖ ^ 2) ^ s * ‖1 - inner ℂ b z‖ ^ (-2 * s)
        have hY : X * Y ≤ X ^ u / u + Y ^ v / v :=
          Real.young_inequality_of_nonneg (by dsimp only [X]; positivity)
            (by dsimp only [Y]; positivity) huv_conj
        have hXu : X ^ u = (1 - ‖a‖ ^ 2) ^ (p * β * u) *
            ‖1 - inner ℂ a z‖ ^ (-p * (γ + 1) * u) := by
          dsimp only [X]; rw [Real.mul_rpow (Real.rpow_nonneg ha1.le _)
            (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul ha1.le,
            ← Real.rpow_mul (norm_nonneg _)]
        have hYv : Y ^ v = (1 - ‖b‖ ^ 2) ^ B * ‖1 - inner ℂ b z‖ ^ (-2 * B) := by
          dsimp only [Y]; rw [Real.mul_rpow (Real.rpow_nonneg hb1.le _)
            (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul hb1.le,
            ← Real.rpow_mul (norm_nonneg _), show s * v = B by dsimp only [v]; field_simp [hs.ne'],
            show (-2 * s) * v = -2 * B by dsimp only [v]; field_simp [hs.ne']]
        have hrad := hrad_le hz
        have hqs_eq : (1 - ‖z‖ ^ 2) ^ q * (1 - ‖z‖ ^ 2) ^ s = (1 - ‖z‖ ^ 2) ^ (q + s) :=
          (Real.rpow_add hz1 q s).symm
        have := Real.rpow_nonneg (one_sub_norm_sq_pos hz).le q
        have := Real.rpow_nonneg (unitBallGreen_nonneg hz hb) s
        dsimp only [D, f₁, f₂]
        calc gfsPhi p q s F b z
            ≤ (γ ^ p * (1 - ‖a‖ ^ 2) ^ (p * β) * ‖1 - inner ℂ a z‖ ^ (-p * (γ + 1))) *
                (1 - ‖z‖ ^ 2) ^ q * ((2 : ℝ) ^ s * ((1 - ‖b‖ ^ 2) ^ s *
                  (1 - ‖z‖ ^ 2) ^ s * ‖1 - inner ℂ b z‖ ^ (-2 * s))) := by
              dsimp only [gfsPhi]; gcongr
          _ = (γ ^ p * 2 ^ s) * ((1 - ‖z‖ ^ 2) ^ (q + s) * (X * Y)) := by
              dsimp only [X, Y]; rw [← hqs_eq]; ring
          _ ≤ (γ ^ p * 2 ^ s) * ((1 - ‖z‖ ^ 2) ^ (q + s) * (X ^ u / u + Y ^ v / v)) := by
              gcongr
          _ = (γ ^ p * 2 ^ s) * ((1 - ‖z‖ ^ 2) ^ (q + s) * (X ^ u / u) +
                (1 - ‖z‖ ^ 2) ^ (q + s) * (Y ^ v / v)) := by ring
          _ = (γ ^ p * 2 ^ s) * (((1 - ‖z‖ ^ 2) ^ (q + s) *
                ((1 - ‖a‖ ^ 2) ^ (p * β * u) * ‖1 - inner ℂ a z‖ ^ (-p * (γ + 1) * u) / u)) +
                ((1 - ‖z‖ ^ 2) ^ (q + s) * ((1 - ‖b‖ ^ 2) ^ B *
                  ‖1 - inner ℂ b z‖ ^ (-2 * B) / v))) := by rw [hXu, hYv]
    have hint_Ec : IntegrableOn (gfsPhi p q s F b) (halfBall n b)ᶜ (normalizedBallVolume n) := by
      refine Integrable.mono' hD_int.integrableOn
        ((aestronglyMeasurable_integrand hF_diff hb).restrict) ?_
      have hae : ∀ᵐ z ∂(normalizedBallVolume n).restrict (halfBall n b)ᶜ,
          z ∈ unitBall n ∩ (halfBall n b)ᶜ :=
        ae_iff.mpr (by
          have h1 : {z | ¬ (z ∈ unitBall n ∧ z ∈ (halfBall n b)ᶜ)} ∩ (halfBall n b)ᶜ ⊆
              (unitBall n)ᶜ := fun z ⟨h1, h2⟩ hz ↦ h1 ⟨hz, h2⟩
          rw [Measure.restrict_apply' hE_m.compl]
          exact measure_mono_null h1 (ae_iff.mp (ae_mem_unitBall n)))
      filter_upwards [hae] with z hz
      rw [Real.norm_of_nonneg (gfsPhi_nonneg p q s F hb hz.1)]
      exact hD_bd z hz
    have hF_int : Integrable (gfsPhi p q s F b) (normalizedBallVolume n) := by
      rw [← integrableOn_univ, ← Set.union_compl_self (halfBall n b)]
      exact hint_E.union hint_Ec
    refine ⟨hF_int, ?_⟩
    have hEc_le : ∫ z in (halfBall n b)ᶜ, gfsPhi p q s F b z ∂normalizedBallVolume n ≤ K₂ := by
      have hmono : ∫ z in (halfBall n b)ᶜ, gfsPhi p q s F b z ∂normalizedBallVolume n ≤
          ∫ z in (halfBall n b)ᶜ, D z ∂normalizedBallVolume n := by
        refine setIntegral_mono_ae_restrict hint_Ec hD_int.integrableOn ?_
        have hae : ∀ᵐ z ∂(normalizedBallVolume n).restrict (halfBall n b)ᶜ,
            z ∈ unitBall n ∩ (halfBall n b)ᶜ :=
          ae_iff.mpr (by
            have h1 : {z | ¬ (z ∈ unitBall n ∧ z ∈ (halfBall n b)ᶜ)} ∩ (halfBall n b)ᶜ ⊆
                (unitBall n)ᶜ := fun z ⟨h1, h2⟩ hz ↦ h1 ⟨hz, h2⟩
            rw [Measure.restrict_apply' hE_m.compl]
            exact measure_mono_null h1 (ae_iff.mp (ae_mem_unitBall n)))
        exact hae.mono hD_bd
      have hD_nn : ∀ᵐ z ∂normalizedBallVolume n, 0 ≤ D z :=
        (ae_mem_unitBall n).mono fun z hz ↦ by
          have := (one_sub_norm_sq_pos hz).le
          dsimp only [D, f₁, f₂]; positivity
      have hD_sub : ∫ z in (halfBall n b)ᶜ, D z ∂normalizedBallVolume n ≤
          ∫ z, D z ∂normalizedBallVolume n := setIntegral_le_integral hD_int hD_nn
      have hf₁_le : ∫ z, f₁ z ∂normalizedBallVolume n ≤ C_FR1 / u := by
        have hI := hFR1 ha
        have hexp : -(n : ℝ) - 1 - (q + s) - p * β * u = -p * (γ + 1) * u := by
          calc -(n : ℝ) - 1 - (q + s) - p * β * u
              = -(A + s) - (p * (γ + 1) - A) * (B / A) := by
                dsimp only [A, B, u]; rw [hpβ]; ring
            _ = -B - (p * (γ + 1) * (B / A) - B) := by
                field_simp [hA.ne']; ring
            _ = -p * (γ + 1) * u := by dsimp only [u]; ring
        have hfac : ∀ z, f₁ z = ((1 - ‖a‖ ^ 2) ^ (p * β * u) / u) *
            ((1 - ‖z‖ ^ 2) ^ (q + s) * ‖1 - inner ℂ a z‖ ^ (-(n : ℝ) - 1 - (q + s) - p * β * u)) :=
          fun z ↦ by dsimp only [f₁]; rw [hexp]; ring
        simp_rw [hfac, integral_const_mul]
        calc ((1 - ‖a‖ ^ 2) ^ (p * β * u) / u) * ∫ z, (1 - ‖z‖ ^ 2) ^ (q + s) *
              ‖1 - inner ℂ a z‖ ^ (-(n : ℝ) - 1 - (q + s) - p * β * u) ∂normalizedBallVolume n
            ≤ ((1 - ‖a‖ ^ 2) ^ (p * β * u) / u) * (C_FR1 * (1 - ‖a‖ ^ 2) ^ (-(p * β * u))) :=
              mul_le_mul_of_nonneg_left hI (by positivity)
          _ = (C_FR1 / u) * ((1 - ‖a‖ ^ 2) ^ (p * β * u) *
                (1 - ‖a‖ ^ 2) ^ (-(p * β * u))) := by ring
          _ = C_FR1 / u := by rw [← Real.rpow_add ha1, add_neg_cancel, Real.rpow_zero, mul_one]
      have hf₂_le : ∫ z, f₂ z ∂normalizedBallVolume n ≤ C_FR2 / v := by
        have hI := hFR2 hb
        have hexp : -(n : ℝ) - 1 - (q + s) - B = -2 * B := by
          dsimp only [B, A]; ring
        have hfac : ∀ z, f₂ z = ((1 - ‖b‖ ^ 2) ^ B / v) *
            ((1 - ‖z‖ ^ 2) ^ (q + s) * ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - B)) :=
          fun z ↦ by dsimp only [f₂]; rw [hexp]; ring
        simp_rw [hfac, integral_const_mul]
        calc ((1 - ‖b‖ ^ 2) ^ B / v) * ∫ z, (1 - ‖z‖ ^ 2) ^ (q + s) *
              ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - B) ∂normalizedBallVolume n
            ≤ ((1 - ‖b‖ ^ 2) ^ B / v) * (C_FR2 * (1 - ‖b‖ ^ 2) ^ (-B)) :=
              mul_le_mul_of_nonneg_left hI (by positivity)
          _ = (C_FR2 / v) * ((1 - ‖b‖ ^ 2) ^ B * (1 - ‖b‖ ^ 2) ^ (-B)) := by ring
          _ = C_FR2 / v := by rw [← Real.rpow_add hb1, add_neg_cancel, Real.rpow_zero, mul_one]
      have hD_le : ∫ z, D z ∂normalizedBallVolume n ≤ K₂ := by
        dsimp only [D, K₂]
        rw [integral_const_mul, integral_add hf₁_int hf₂_int]
        exact mul_le_mul_of_nonneg_left (add_le_add hf₁_le hf₂_le) (by positivity)
      exact hmono.trans (hD_sub.trans hD_le)
    rw [generalFunctionIntegral_def, ← integral_add_compl hE_m hF_int]
    exact add_le_add hE_le hEc_le
  have hmem : MemGeneralFunctionSpace n p q s F :=
    memGeneralFunctionSpace_iff.mpr ⟨hF_diff, fun b hb ↦ (hpiece b hb).1,
      ⟨K₁ + K₂, fun _ ⟨b, hb, h⟩ ↦ h ▸ (hpiece b hb).2⟩⟩
  have hF0_le : ‖F 0‖ ^ p ≤ 1 := by
    have h0 : F 0 = ((1 - ‖a‖ ^ 2) ^ β : ℝ) := by
      dsimp only [F]; rw [unitBallCauchyKernel_zero_right, mul_one]
    rw [h0, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha1.le _),
      ← Real.rpow_mul ha1.le, mul_comm]
    exact Real.rpow_le_one ha1.le (by nlinarith [norm_nonneg a]) (mul_pos hp hβ).le
  have hsup_le : sSup ((fun b ↦ generalFunctionIntegral n p q s F b) '' unitBall n) ≤ K₁ + K₂ :=
    csSup_le ((nonempty_unitBall n).image _) fun _ ⟨b, hb, h⟩ ↦ h ▸ (hpiece b hb).2
  refine ⟨hmem, ?_⟩
  rw [generalFunctionQuasinorm_def, generalFunctionPreFunctional_def]
  exact Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
    (Real.sSup_nonneg fun _ ⟨b, hb, h⟩ ↦ h ▸ generalFunctionIntegral_nonneg p q s F hb))
    (by dsimp only [C_pre]; linarith) (one_div_pos.mpr hp).le

/-- Any function holomorphic on `unitBall n` with bounded radial derivative on `unitBall n`
belongs to `F(p, q, s)` whenever `p > 0`, `s > 0`, and `q > max (-n - 1) (-s - 1)`, with
quasi-norm controlled uniformly by `‖f 0‖ + M`. -/
theorem memGeneralFunctionSpace_of_bounded_radialDeriv {n : ℕ} [NeZero n] {p q s : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hq : max (-(n : ℝ) - 1) (-s - 1) < q) :
    ∃ K > (0 : ℝ), ∀ {f : EuclideanSpace ℂ (Fin n) → ℂ} {M : ℝ},
      0 ≤ M → DifferentiableOn ℂ f (unitBall n) →
      (∀ z ∈ unitBall n, ‖radialDeriv f z‖ ≤ M) →
      MemGeneralFunctionSpace n p q s f ∧
        generalFunctionQuasinorm n p q s f ≤ K * (‖f 0‖ + M) := by
  let A : ℝ := (n : ℝ) + 1 + q
  have hA : 0 < A := by dsimp only [A]; linarith [lt_of_le_of_lt (le_max_left _ _) hq]
  have hqs : -1 < q + s := by linarith [lt_of_le_of_lt (le_max_right _ _) hq]
  let I_log : ℝ := ∫ w in closedBall (0 : Cn n) (1 / 2),
    (-Real.log ‖w‖) ^ s ∂normalizedBallVolume n
  have hI_log_nn : 0 ≤ I_log := setIntegral_nonneg measurableSet_closedBall fun w hw ↦
    Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg w)
      ((mem_closedBall_zero_iff.mp hw).trans (by norm_num)))) s
  obtain ⟨C_FR, hC_FR, hFR⟩ := forelliRudin_ball_integral_le (n := n) hqs hs
  let K₁ : ℝ := max ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q) * (4 : ℝ) ^ (n + 1) * I_log
  let K₂ : ℝ := (2 : ℝ) ^ (s + A) * C_FR
  let C_wt : ℝ := K₁ + K₂ + 1
  have hC_wt : 0 < C_wt := by dsimp only [C_wt, K₁, K₂]; positivity
  refine ⟨(2 * max 1 C_wt) ^ (1 / p), by positivity, fun {f M} hM hf hbd ↦ ?_⟩
  have hpiece : ∀ b ∈ unitBall n,
      Integrable (gfsPhi p q s f b) (normalizedBallVolume n) ∧
        generalFunctionIntegral n p q s f b ≤ (K₁ + K₂) * M ^ p := fun b hb ↦ by
    have hb1 : 0 < 1 - ‖b‖ ^ 2 := one_sub_norm_sq_pos hb
    have hE_m : MeasurableSet (halfBall n b) :=
      (isCompact_pseudoHyperbolic_half_ball hb).measurableSet
    have hgreen_mob : ∀ w ∈ closedBall (0 : Cn n) (1 / 2),
        unitBallGreen b (unitBallMobius b w) ^ s = (-Real.log ‖w‖) ^ s := fun w hw ↦ by
      have hw1 : w ∈ unitBall n := mem_unitBall_iff.mpr
        ((mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num))
      have hmob1 : unitBallMobius b w ∈ unitBall n :=
        unitBall_def n ▸ mapsTo_unitBallMobius (unitBall_def n ▸ hb) (unitBall_def n ▸ hw1)
      rw [unitBallGreen_def, norm_unitBallAut_symm hmob1 hb, unitBallAut_eq_unitBallMobius,
        unitBallMobius_unitBallMobius (unitBall_def n ▸ hb) (unitBall_def n ▸ hw1)]
    have hcb_int : IntegrableOn (fun w ↦ unitBallGreen b (unitBallMobius b w) ^ s)
        (closedBall (0 : Cn n) (1 / 2)) (normalizedBallVolume n) :=
      (integrableOn_neg_log_rpow_half (n := n) hs).congr_fun
        (fun w hw ↦ (hgreen_mob w hw).symm) measurableSet_closedBall
    obtain ⟨hG_int_E, _, hG_ub⟩ := integral_pseudoHyperbolic_half_ball_bounds hb hcb_int
      fun z hz ↦ Real.rpow_nonneg (unitBallGreen_nonneg hz hb) s
    let M₁ : ℝ := M ^ p * (max ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q) * (1 - ‖b‖ ^ 2) ^ q)
    have hE_pt : ∀ z ∈ halfBall n b, gfsPhi p q s f b z ≤ M₁ * unitBallGreen b z ^ s :=
      fun z hz ↦ by
        have hrad := Real.rpow_le_rpow (norm_nonneg _) (hbd z hz.1) hp.le
        have h2_q := (one_sub_norm_sq_rpow_bounds_of_pseudoHyperbolic_half hb hz.1 hz.2 q).2
        have := Real.rpow_nonneg (one_sub_norm_sq_pos hz.1).le q
        have := Real.rpow_nonneg (unitBallGreen_nonneg hz.1 hb) s
        dsimp only [gfsPhi, M₁]
        calc ‖radialDeriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q * unitBallGreen b z ^ s
            ≤ M ^ p * (max ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q) * (1 - ‖b‖ ^ 2) ^ q) *
                unitBallGreen b z ^ s := by gcongr
          _ = M₁ * unitBallGreen b z ^ s := by ring
    have hint_E : IntegrableOn (gfsPhi p q s f b) (halfBall n b) (normalizedBallVolume n) := by
      refine Integrable.mono' (hG_int_E.const_mul M₁)
        ((aestronglyMeasurable_integrand hf hb).restrict) ?_
      filter_upwards [ae_restrict_mem hE_m] with z hz
      rw [Real.norm_of_nonneg (gfsPhi_nonneg p q s f hb hz.1)]
      exact hE_pt z hz
    have hE_le : ∫ z in halfBall n b, gfsPhi p q s f b z ∂normalizedBallVolume n ≤ K₁ * M ^ p := by
      have h1 : ∫ z in halfBall n b, gfsPhi p q s f b z ∂normalizedBallVolume n ≤
          M₁ * ∫ z in halfBall n b, unitBallGreen b z ^ s ∂normalizedBallVolume n := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hint_E (hG_int_E.const_mul M₁) hE_m hE_pt
      have hmob_eq : ∫ w in closedBall (0 : Cn n) (1 / 2),
          unitBallGreen b (unitBallMobius b w) ^ s ∂normalizedBallVolume n = I_log :=
        setIntegral_congr_fun measurableSet_closedBall hgreen_mob
      rw [hmob_eq] at hG_ub
      have hM₁_nn : 0 ≤ M₁ := by dsimp only [M₁]; positivity
      have hb_pow_le : (1 - ‖b‖ ^ 2) ^ q * (1 - ‖b‖ ^ 2) ^ (n + 1 : ℕ) ≤ 1 := by
        rw [← Real.rpow_natCast (1 - ‖b‖ ^ 2), ← Real.rpow_add hb1,
          show q + ↑(n + 1) = A by dsimp only [A]; push_cast; ring]
        exact Real.rpow_le_one hb1.le (by nlinarith [norm_nonneg b]) hA.le
      calc ∫ z in halfBall n b, gfsPhi p q s f b z ∂normalizedBallVolume n
          ≤ M₁ * ((4 * (1 - ‖b‖ ^ 2)) ^ (n + 1) * I_log) :=
            h1.trans (mul_le_mul_of_nonneg_left hG_ub hM₁_nn)
        _ = (K₁ * M ^ p) * ((1 - ‖b‖ ^ 2) ^ q * (1 - ‖b‖ ^ 2) ^ (n + 1 : ℕ)) := by
            dsimp only [M₁, K₁]; rw [mul_pow]; ring
        _ ≤ (K₁ * M ^ p) * 1 := mul_le_mul_of_nonneg_left hb_pow_le (by positivity)
        _ = K₁ * M ^ p := mul_one _
    let D : Cn n → ℝ := fun z ↦ (M ^ p * 2 ^ (s + A) * (1 - ‖b‖ ^ 2) ^ s) *
      ((1 - ‖z‖ ^ 2) ^ (q + s) * ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s))
    have hD_int : Integrable D (normalizedBallVolume n) :=
      (integrable_weighted_cauchyKernel_rpow (n := n)
        (e := -(n : ℝ) - 1 - (q + s) - s) hqs hb).const_mul _
    have hD_bd : ∀ z ∈ unitBall n ∩ (halfBall n b)ᶜ, gfsPhi p q s f b z ≤ D z :=
      fun z ⟨hz, hz_nE⟩ ↦ by
        have hgt : 1 / 2 < ‖unitBallAut b z‖ := by
          by_contra hle; push Not at hle; exact hz_nE ⟨hz, hle⟩
        have hz1 : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
        have hgreen : unitBallGreen b z ^ s ≤
            (2 : ℝ) ^ s * (1 - ‖unitBallAut b z‖ ^ 2) ^ s := by
          have h_aut_nn : 0 ≤ 1 - ‖unitBallAut b z‖ ^ 2 := by
            have := mem_unitBall_iff.mp (unitBallAut_mem_unitBall hb hz)
            nlinarith [norm_nonneg (unitBallAut b z)]
          rw [← Real.mul_rpow zero_le_two h_aut_nn]
          exact Real.rpow_le_rpow (unitBallGreen_nonneg hz hb)
            (unitBallGreen_le_two_mul_one_sub_sq hb hz hgt) hs.le
        have hbz_ub : ‖1 - inner ℂ b z‖ ≤ 2 := by
          have h1 : ‖inner ℂ b z‖ ≤ 1 := (norm_inner_le_norm b z).trans (by
            nlinarith [norm_nonneg b, norm_nonneg z, mem_unitBall_iff.mp hb,
              mem_unitBall_iff.mp hz])
          exact (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
        have hbz_pos : 0 < ‖1 - inner ℂ b z‖ := norm_pos_iff.mpr (inner_unitBall_ne_one hb hz)
        have hbz_pow : ‖1 - inner ℂ b z‖ ^ (-2 * s) ≤
            (2 : ℝ) ^ A * ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s) := by
          have hA_pow : ‖1 - inner ℂ b z‖ ^ A ≤ (2 : ℝ) ^ A :=
            Real.rpow_le_rpow (norm_nonneg _) hbz_ub hA.le
          have hexp : -(n : ℝ) - 1 - (q + s) - s + A = -2 * s := by dsimp only [A]; ring
          calc ‖1 - inner ℂ b z‖ ^ (-2 * s)
              = ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s) * ‖1 - inner ℂ b z‖ ^ A := by
                rw [← Real.rpow_add hbz_pos, hexp]
            _ ≤ ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s) * (2 : ℝ) ^ A :=
                mul_le_mul_of_nonneg_left hA_pow (Real.rpow_nonneg hbz_pos.le _)
            _ = (2 : ℝ) ^ A * ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s) := by ring
        have hgreen' : unitBallGreen b z ^ s ≤ (2 : ℝ) ^ (s + A) * (1 - ‖b‖ ^ 2) ^ s *
            (1 - ‖z‖ ^ 2) ^ s * ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s) := by
          calc unitBallGreen b z ^ s
              ≤ (2 : ℝ) ^ s * (1 - ‖unitBallAut b z‖ ^ 2) ^ s := hgreen
            _ = (2 : ℝ) ^ s * (1 - ‖b‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ s *
                  ‖1 - inner ℂ b z‖ ^ (-2 * s) := by
                rw [one_sub_norm_unitBallAut_sq hb hz, Real.div_rpow (mul_nonneg hb1.le hz1.le)
                  (sq_nonneg _), Real.mul_rpow hb1.le hz1.le,
                  ← Real.rpow_natCast ‖1 - inner ℂ b z‖ 2, ← Real.rpow_mul (norm_nonneg _),
                  div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _),
                  show -(((2 : ℕ) : ℝ) * s) = -2 * s by push_cast; ring]; ring
            _ ≤ (2 : ℝ) ^ s * (1 - ‖b‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ s *
                  ((2 : ℝ) ^ A * ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s)) := by gcongr
            _ = ((2 : ℝ) ^ s * (2 : ℝ) ^ A) * (1 - ‖b‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ s *
                  ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s) := by ring
            _ = (2 : ℝ) ^ (s + A) * (1 - ‖b‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ s *
                  ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s) := by
                rw [← Real.rpow_add zero_lt_two]
        have hrad := Real.rpow_le_rpow (norm_nonneg _) (hbd z hz) hp.le
        have hqs_eq : (1 - ‖z‖ ^ 2) ^ q * (1 - ‖z‖ ^ 2) ^ s = (1 - ‖z‖ ^ 2) ^ (q + s) :=
          (Real.rpow_add hz1 q s).symm
        have := Real.rpow_nonneg (one_sub_norm_sq_pos hz).le q
        have := Real.rpow_nonneg (unitBallGreen_nonneg hz hb) s
        dsimp only [gfsPhi, D]
        calc ‖radialDeriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q * unitBallGreen b z ^ s
            ≤ M ^ p * (1 - ‖z‖ ^ 2) ^ q * ((2 : ℝ) ^ (s + A) * (1 - ‖b‖ ^ 2) ^ s *
                (1 - ‖z‖ ^ 2) ^ s * ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s)) := by
              gcongr
          _ = (M ^ p * 2 ^ (s + A) * (1 - ‖b‖ ^ 2) ^ s) *
                ((1 - ‖z‖ ^ 2) ^ (q + s) * ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s)) := by
              rw [← hqs_eq]; ring
    have hae : ∀ᵐ z ∂(normalizedBallVolume n).restrict (halfBall n b)ᶜ,
        z ∈ unitBall n ∩ (halfBall n b)ᶜ :=
      ae_iff.mpr (by
        have h1 : {z | ¬ (z ∈ unitBall n ∧ z ∈ (halfBall n b)ᶜ)} ∩ (halfBall n b)ᶜ ⊆
            (unitBall n)ᶜ := fun z ⟨h1, h2⟩ hz ↦ h1 ⟨hz, h2⟩
        rw [Measure.restrict_apply' hE_m.compl]
        exact measure_mono_null h1 (ae_iff.mp (ae_mem_unitBall n)))
    have hint_Ec : IntegrableOn (gfsPhi p q s f b) (halfBall n b)ᶜ (normalizedBallVolume n) := by
      refine Integrable.mono' hD_int.integrableOn
        ((aestronglyMeasurable_integrand hf hb).restrict) ?_
      filter_upwards [hae] with z hz
      rw [Real.norm_of_nonneg (gfsPhi_nonneg p q s f hb hz.1)]
      exact hD_bd z hz
    have hF_int : Integrable (gfsPhi p q s f b) (normalizedBallVolume n) := by
      rw [← integrableOn_univ, ← Set.union_compl_self (halfBall n b)]
      exact hint_E.union hint_Ec
    refine ⟨hF_int, ?_⟩
    have hEc_le : ∫ z in (halfBall n b)ᶜ, gfsPhi p q s f b z ∂normalizedBallVolume n ≤
        K₂ * M ^ p := by
      have hmono : ∫ z in (halfBall n b)ᶜ, gfsPhi p q s f b z ∂normalizedBallVolume n ≤
          ∫ z in (halfBall n b)ᶜ, D z ∂normalizedBallVolume n :=
        setIntegral_mono_ae_restrict hint_Ec hD_int.integrableOn (hae.mono hD_bd)
      have hD_nn : ∀ᵐ z ∂normalizedBallVolume n, 0 ≤ D z :=
        (ae_mem_unitBall n).mono fun z hz ↦ by
          have := (one_sub_norm_sq_pos hz).le; dsimp only [D]; positivity
      have hD_sub : ∫ z in (halfBall n b)ᶜ, D z ∂normalizedBallVolume n ≤
          ∫ z, D z ∂normalizedBallVolume n := setIntegral_le_integral hD_int hD_nn
      have hD_le : ∫ z, D z ∂normalizedBallVolume n ≤ K₂ * M ^ p := by
        dsimp only [D, K₂]; rw [integral_const_mul]
        calc (M ^ p * 2 ^ (s + A) * (1 - ‖b‖ ^ 2) ^ s) * ∫ z, (1 - ‖z‖ ^ 2) ^ (q + s) *
              ‖1 - inner ℂ b z‖ ^ (-(n : ℝ) - 1 - (q + s) - s) ∂normalizedBallVolume n
            ≤ (M ^ p * 2 ^ (s + A) * (1 - ‖b‖ ^ 2) ^ s) * (C_FR * (1 - ‖b‖ ^ 2) ^ (-s)) :=
              mul_le_mul_of_nonneg_left (hFR hb) (by positivity)
          _ = ((2 : ℝ) ^ (s + A) * C_FR * M ^ p) *
                ((1 - ‖b‖ ^ 2) ^ s * (1 - ‖b‖ ^ 2) ^ (-s)) := by ring
          _ = (2 : ℝ) ^ (s + A) * C_FR * M ^ p := by
              rw [← Real.rpow_add hb1, add_neg_cancel, Real.rpow_zero, mul_one]
      exact hmono.trans (hD_sub.trans hD_le)
    rw [generalFunctionIntegral_def, ← integral_add_compl hE_m hF_int, add_mul]
    exact add_le_add hE_le hEc_le
  refine ⟨memGeneralFunctionSpace_iff.mpr ⟨hf, fun b hb ↦ (hpiece b hb).1,
    ⟨(K₁ + K₂) * M ^ p, fun _ ⟨b, hb, h⟩ ↦ h ▸ (hpiece b hb).2⟩⟩, ?_⟩
  have hK_le : K₁ + K₂ ≤ C_wt := by dsimp only [C_wt]; linarith
  have hsup_le : sSup ((fun b ↦ generalFunctionIntegral n p q s f b) '' unitBall n) ≤
      C_wt * M ^ p := by
    refine (csSup_le ((nonempty_unitBall n).image _) ?_).trans
      (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hM p))
    rintro _ ⟨b, hb, rfl⟩; exact (hpiece b hb).2
  have hsum_le : generalFunctionPreFunctional n p q s f ≤
      2 * max 1 C_wt * (‖f 0‖ + M) ^ p := by
    rw [generalFunctionPreFunctional_def]
    have h1 : ‖f 0‖ ^ p ≤ (‖f 0‖ + M) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_right hM) hp.le
    have h2 : M ^ p ≤ (‖f 0‖ + M) ^ p :=
      Real.rpow_le_rpow hM (le_add_of_nonneg_left (norm_nonneg _)) hp.le
    calc ‖f 0‖ ^ p + sSup ((fun b ↦ generalFunctionIntegral n p q s f b) '' unitBall n)
        ≤ 1 * (‖f 0‖ + M) ^ p + C_wt * (‖f 0‖ + M) ^ p :=
          add_le_add (by simpa only [one_mul] using h1)
            (hsup_le.trans (mul_le_mul_of_nonneg_left h2 hC_wt.le))
      _ ≤ max 1 C_wt * (‖f 0‖ + M) ^ p + max 1 C_wt * (‖f 0‖ + M) ^ p :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = 2 * max 1 C_wt * (‖f 0‖ + M) ^ p := by ring
  rw [generalFunctionQuasinorm_def]
  calc generalFunctionPreFunctional n p q s f ^ (1 / p)
      ≤ (2 * max 1 C_wt * (‖f 0‖ + M) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (generalFunctionPreFunctional_nonneg p q s f) hsum_le
          (one_div_pos.mpr hp).le
    _ = (2 * max 1 C_wt) ^ (1 / p) * (‖f 0‖ + M) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Non-vacuity witness on $\mathbb{B}_2$: for $(p, q, s) = (2, 0, 1)$, $\alpha = 3/2$,
$a = (1/2, 0) \in \mathbb{B}_2$, and $\gamma = 2$, the normalized Cauchy--Szegő kernel belongs to
both $F(2, 0, 1)$ and $\mathcal{B}^{3/2}(\mathbb{B}_2)$ and has positive bounded norm. -/
theorem generalFunctionSpace_fin2_witness :
    let a : EuclideanSpace ℂ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℂ) |>.symm ![1 / 2, 0]
    let F : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦
      (((1 - ‖a‖ ^ 2) ^ (2 + 1 - (3 / 2 : ℝ)) : ℝ) : ℂ) * unitBallCauchyKernel a 2 z
    a ∈ unitBall 2 ∧ MemGeneralFunctionSpace 2 2 0 1 F ∧
      MemBlochType (alphaBlochWeight (3 / 2)) F ∧
      0 < generalFunctionQuasinorm 2 2 0 1 F := by
  let a : EuclideanSpace ℂ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℂ) |>.symm ![1 / 2, 0]
  have ha_norm_sq : ‖a‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [a]; norm_num
  have ha_mem : a ∈ unitBall 2 := mem_unitBall_iff.mpr (by
    rw [← sq_lt_one_iff₀ (norm_nonneg a), ha_norm_sq]; norm_num)
  have hγ : max (0 : ℝ) (((2 : ℝ) + 1 + 0) / 2 - 1) < 2 := by norm_num
  obtain ⟨C, _, hC⟩ := memGeneralFunctionSpace_testKernel (n := 2) (p := 2) (q := 0) (s := 1)
    (γ := 2) zero_lt_two zero_lt_one (by norm_num) hγ
  obtain ⟨hmem, _⟩ := hC ha_mem
  have hmem' : MemGeneralFunctionSpace 2 2 0 1
      (fun z ↦ (((1 - ‖a‖ ^ 2) ^ (2 + 1 - (3 / 2 : ℝ)) : ℝ) : ℂ) *
        unitBallCauchyKernel a 2 z) := by
    simpa only [show ((2 : ℕ) : ℝ) + 1 + 0 = 3 by norm_num,
      show (3 : ℝ) / 2 = 3 / 2 by rfl] using hmem
  obtain ⟨_, _, hbloch⟩ := norm_blochType_le_of_memGeneralFunctionSpace (n := 2)
    (p := 2) (q := 0) (s := 1) zero_lt_two zero_lt_one (by norm_num)
  have hbloch' := (hbloch _ hmem').1
  simp only [show ((2 : ℕ) : ℝ) + 1 + 0 = 3 by norm_num] at hbloch'
  have h0_pos : 0 < ‖(((1 - ‖a‖ ^ 2) ^ (2 + 1 - (3 / 2 : ℝ)) : ℝ) : ℂ) *
      unitBallCauchyKernel a 2 0‖ := by
    rw [unitBallCauchyKernel_zero_right, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos ha_mem).le _)]
    exact Real.rpow_pos_of_pos (one_sub_norm_sq_pos ha_mem) _
  have hqn_pos : 0 < generalFunctionQuasinorm 2 2 0 1
      (fun z ↦ (((1 - ‖a‖ ^ 2) ^ (2 + 1 - (3 / 2 : ℝ)) : ℝ) : ℂ) *
        unitBallCauchyKernel a 2 z) := by
    rw [generalFunctionQuasinorm_def, generalFunctionPreFunctional_def]
    refine Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h0_pos _)
      (Real.sSup_nonneg fun _ hx ↦ by
        obtain ⟨b, hb, rfl⟩ := hx; exact generalFunctionIntegral_nonneg 2 0 1 _ hb)) _
  exact ⟨ha_mem, hmem', hbloch', hqn_pos⟩

end Complex
