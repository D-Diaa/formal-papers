/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.BedfordTaylorExistence

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliMax
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.LeviForm

/-!
# Bedford–Taylor Pluripotential Comparison Principle

Standard Lean axioms proof of the pluripotential complex Monge–Ampère comparison principle of
Bedford and Taylor (*Invent. Math.* **37**, 1976; *Acta Math.* **148**, 1982) on bounded open
subsets `Ω ⊆ EuclideanSpace ℂ (Fin n)` (`1 ≤ n`):

1. **Minkowski quadratic superadditivity**: adding `α * (‖z‖² - c₀)` (`α ≥ 0`) increases
   `(dd^c u)^n|_Ω` by at least `(2 ^ n * α ^ n) • volume|_Ω`
   (`Complex.bedfordTaylorMeasure_add_norm_sq_ge`).
2. **Smooth-maximum cutoff integration by parts**: if `u < v` on `tsupport η \ interior {η = 1}`
   for a `C²` compactly supported test function `η` in `Ω`, then
   `∫_Ω η d(dd^c max(u, v))^n = ∫_Ω η d(dd^c v)^n`
   (`Complex.bedfordTaylorMeasure_max_cutoff_integral_eq`).
3. **Bedford–Taylor comparison principle**: `Complex.bedfordTaylor_comparison_principle_of_riesz`.

## Main declarations

* `Complex.bedfordTaylorMeasure_add_norm_sq_ge`
* `Complex.bedfordTaylorMeasure_max_cutoff_integral_eq`
* `Complex.bedfordTaylor_comparison_principle_of_riesz`
-/

public section

noncomputable section

open Bornology Filter Function Matrix MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators CompactlySupported ComplexOrder ContDiff ENNReal
  InnerProductSpace Real Topology

namespace Complex

section MinkowskiPerturbation

variable {n : ℕ}

private lemma add_pow_ge_pow_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ {m : ℕ}, 1 ≤ m → x ^ m + y ^ m ≤ (x + y) ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := add_pow_ge_pow_add hx hy (by omega : 1 ≤ k + 1)
    have h1 : x ^ (k + 2) + y ^ (k + 2) ≤ (x + y) * (x ^ (k + 1) + y ^ (k + 1)) := by
      have hxy : 0 ≤ x * y ^ (k + 1) + y * x ^ (k + 1) := by positivity
      calc x ^ (k + 2) + y ^ (k + 2)
          ≤ x ^ (k + 2) + y ^ (k + 2) + (x * y ^ (k + 1) + y * x ^ (k + 1)) :=
            le_add_of_nonneg_right hxy
        _ = (x + y) * (x ^ (k + 1) + y ^ (k + 1)) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left ih (add_nonneg hx hy) |>.trans_eq (by ring))

private lemma integrable_cc_of_finite_on_compacts
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (_hΩ : IsOpen Ω)
    {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ_fin : ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → K ⊆ Ω → μ K < ⊤)
    (χ : C_c(EuclideanSpace ℂ (Fin n), ℝ)) (hχΩ : tsupport χ ⊆ Ω) :
    Integrable χ (μ.restrict Ω) := by
  refine ⟨χ.continuous.aestronglyMeasurable, ?_⟩
  obtain ⟨M₀, hM₀⟩ :=
    χ.hasCompactSupport.exists_bound_of_continuousOn χ.continuous.continuousOn
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  have hpt : ∀ z, ‖χ z‖ₑ ≤ (tsupport χ).indicator (fun _ ↦ ENNReal.ofReal M) z := fun z ↦ by
    by_cases hz : z ∈ tsupport χ
    · rw [indicator_of_mem hz, Real.eNorm_eq_ofReal_abs]
      have hMz : |χ z| ≤ M₀ := (Real.norm_eq_abs (χ z)).symm.le.trans (hM₀ z hz)
      exact ENNReal.ofReal_le_ofReal (hMz.trans (le_max_right 0 M₀))
    · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, eNorm_zero]
  have hle : ∫⁻ z in Ω, ‖χ z‖ₑ ∂μ ≤ ENNReal.ofReal M * μ (tsupport χ) := by
    calc ∫⁻ z in Ω, ‖χ z‖ₑ ∂μ
        ≤ ∫⁻ z in Ω, (tsupport χ).indicator (fun _ ↦ ENNReal.ofReal M) z ∂μ :=
          lintegral_mono hpt
      _ ≤ ∫⁻ z, (tsupport χ).indicator (fun _ ↦ ENNReal.ofReal M) z ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal M * μ (tsupport χ) := by
          rw [lintegral_indicator χ.hasCompactSupport.measurableSet, setLIntegral_const,
            mul_comm]
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hμ_fin _ χ.hasCompactSupport hχΩ))

/-- **Minkowski quadratic perturbation lower bound**: for `1 ≤ n`, open `Ω ⊆ ℂⁿ`, continuous
plurisubharmonic `u` on `Ω`, `c₀ : ℝ`, and `α ≥ 0`,
`(dd^c u)^n|_Ω + (2^n * α^n) • volume|_Ω ≤ (dd^c (u + α * (‖z‖² - c₀)))^n|_Ω`. -/
theorem bedfordTaylorMeasure_add_norm_sq_ge (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    (c₀ : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (bedfordTaylorMeasure Ω u).restrict Ω +
        (ENNReal.ofReal ((2 : ℝ) ^ n * α ^ n) • volume).restrict Ω ≤
      (bedfordTaylorMeasure Ω (fun z ↦ u z + α * (‖z‖ ^ 2 - c₀))).restrict Ω := by
  let q : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ α * (‖z‖ ^ 2 - c₀)
  let u₁ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ u z + q z
  have hq_cd : ContDiff ℝ 2 q :=
    contDiff_const.mul ((contDiff_norm_sq ℂ).sub contDiff_const)
  have hq_psh : IsPlurisubharmonicOn (fun z ↦ (q z : EReal)) Ω := by
    rw [show (fun z ↦ (q z : EReal)) = fun z ↦ (α : EReal) * ((‖z‖ ^ 2 - c₀ : ℝ) : EReal) from
      funext fun z ↦ by simp [q, EReal.coe_mul]]
    exact (isPlurisubharmonicOn_norm_sq_sub_const c₀ hΩ).const_mul hα
  have hu₁_cont : ContinuousOn u₁ Ω := hu_cont.add hq_cd.continuous.continuousOn
  have hu₁_psh : IsPlurisubharmonicOn (fun z ↦ (u₁ z : EReal)) Ω := by
    rw [show (fun z ↦ (u₁ z : EReal)) =
        (fun z ↦ (u z : EReal)) + (fun z ↦ (q z : EReal)) from
      funext fun z ↦ by simp [u₁, EReal.coe_add]]
    exact hu_psh.add hq_psh
  have hbt_u : IsBedfordTaylorMeasureOn Ω u (bedfordTaylorMeasure Ω u) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hu_cont hu_psh⟩
  have hbt_u₁ : IsBedfordTaylorMeasureOn Ω u₁ (bedfordTaylorMeasure Ω u₁) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hu₁_cont hu₁_psh⟩
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ n * α ^ n)
  let μ : Measure (EuclideanSpace ℂ (Fin n)) := bedfordTaylorMeasure Ω u + c • volume
  have hμ_fin : ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → K ⊆ Ω → μ K < ⊤ :=
    fun K hK hKΩ ↦ by
      simp only [μ, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.add_lt_top.mpr ⟨hbt_u.2.1 K hK hKΩ,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩
  have hrestrict : μ.restrict Ω =
      (bedfordTaylorMeasure Ω u).restrict Ω + (c • volume).restrict Ω := by
    simp only [μ, Measure.restrict_add]
  rw [← hrestrict]
  refine measure_restrict_le_of_integral_cc_le hΩ hμ_fin hbt_u₁.2.1 fun χ hχ_nn hχΩ ↦ ?_
  obtain ⟨V, φ, hV, hKV, hVΩ, hφ_reg, hφ_lim⟩ :=
    exists_c3_psh_tendstoUniformlyOn hΩ hu_cont hu_psh χ.hasCompactSupport hχΩ
  let ψ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k z ↦ φ k z + q z
  have hψ_reg : ∀ k, ContDiffOn ℝ 2 (ψ k) V ∧
      IsPlurisubharmonicOn (fun z ↦ (ψ k z : EReal)) V := fun k ↦ by
    refine ⟨((hφ_reg k).1.of_le (by norm_num)).add hq_cd.contDiffOn, ?_⟩
    rw [show (fun z ↦ (ψ k z : EReal)) =
        (fun z ↦ (φ k z : EReal)) + (fun z ↦ (q z : EReal)) from
      funext fun z ↦ by simp [ψ, EReal.coe_add]]
    exact (hφ_reg k).2.add (hq_psh.mono hVΩ)
  have hψ_lim : TendstoLocallyUniformlyOn ψ u₁ atTop V := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hφ_lim ⊢
    intro δ hδ x hx
    obtain ⟨t, ht, hev⟩ := hφ_lim δ hδ x hx
    refine ⟨t, ht, hev.mono fun k hk y hy ↦ ?_⟩
    simpa [ψ, u₁, Real.dist_eq] using hk y hy
  have hlim_u := hbt_u.2.2 V hV hVΩ (fun k ↦ φ k)
    (fun k ↦ ⟨(hφ_reg k).1.of_le (by norm_num), (hφ_reg k).2⟩) hφ_lim χ hKV
  have hlim_u₁ := hbt_u₁.2.2 V hV hVΩ ψ hψ_reg hψ_lim χ hKV
  have hint_V_eq : ∀ η : Measure (EuclideanSpace ℂ (Fin n)),
      ∫ z in V, χ z ∂η = ∫ z in Ω, χ z ∂η := fun η ↦
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet hVΩ
      (Eventually.of_forall fun z ⟨_, hzV⟩ ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hzV (hKV h))).symm
  rw [hint_V_eq (bedfordTaylorMeasure Ω u)] at hlim_u
  rw [hint_V_eq (bedfordTaylorMeasure Ω u₁)] at hlim_u₁
  have hint_step : ∀ k, (∫ z in V, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume) +
      (2 : ℝ) ^ n * α ^ n * (∫ z in V, χ z ∂volume) ≤
      ∫ z in V, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume := fun k ↦ by
    have hpt : ∀ z ∈ V,
        χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) + (2 : ℝ) ^ n * α ^ n * χ z ≤
          χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) := fun z hz ↦ by
      have hlevi_ψ : leviMatrix (ψ k) z = leviMatrix (φ k) z + (α : ℂ) • 1 := by
        have h1 : ContDiffAt ℝ 2 (φ k) z :=
          ((hφ_reg k).1.of_le (by norm_num)).contDiffAt (hV.mem_nhds hz)
        have h2 : ContDiffAt ℝ 2 q z := hq_cd.contDiffAt
        change leviMatrix (φ k + q) z = _
        rw [leviMatrix_add h1 h2]
        have hq_eq : q = α • (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 + (-c₀)) := by
          ext w; simp [q, sub_eq_add_neg]
        rw [hq_eq, leviMatrix_smul, leviMatrix_add_const, leviMatrix_norm_sq]
      have hhess_le : complexHessianOp n (φ k) z + α ^ n ≤ complexHessianOp n (ψ k) z := by
        rw [complexHessianOp_def, complexHessianOp_def, hermitianElemSymm_self,
          hermitianElemSymm_self, hlevi_ψ]
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · simp [zero_pow (by omega : n ≠ 0)]
        · have hA_psd := posSemidef_leviMatrix_of_isPlurisubharmonicOn hV
            ((hφ_reg k).1.of_le (by norm_num)) (hφ_reg k).2 hz
          have hB_psd : ((α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef :=
            (Matrix.PosDef.one.smul (by simp [Complex.lt_def, hα_pos])).posSemidef
          have hmink := rpow_det_re_add_ge (by omega : 0 < n) hA_psd hB_psd
          have hB_det : ((α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det.re = α ^ n := by
            rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, ← Complex.ofReal_pow,
              Complex.ofReal_re]
          have hB_rpow : (((α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det.re) ^ (1 / (n : ℝ)) =
              α := by
            rw [hB_det, ← Real.rpow_natCast, ← Real.rpow_mul hα,
              mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), Real.rpow_one]
          rw [hB_rpow] at hmink
          have hpow := pow_le_pow_left₀
            (add_nonneg (Real.rpow_nonneg (det_re_nonneg_of_posSemidef hA_psd) _) hα) hmink n
          have hrhs : (((leviMatrix (φ k) z + (α : ℂ) • 1).det.re) ^ (1 / (n : ℝ))) ^ n =
              (leviMatrix (φ k) z + (α : ℂ) • 1).det.re := by
            have hnn := det_re_nonneg_of_posSemidef (hA_psd.add hB_psd)
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn,
              one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), Real.rpow_one]
          have hlhs_pow : (leviMatrix (φ k) z).det.re + α ^ n ≤
              ((leviMatrix (φ k) z).det.re ^ (1 / (n : ℝ)) + α) ^ n := by
            have hA_eq : ((leviMatrix (φ k) z).det.re ^ (1 / (n : ℝ))) ^ n =
                (leviMatrix (φ k) z).det.re := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (det_re_nonneg_of_posSemidef hA_psd),
                one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), Real.rpow_one]
            calc (leviMatrix (φ k) z).det.re + α ^ n
                = ((leviMatrix (φ k) z).det.re ^ (1 / (n : ℝ))) ^ n + α ^ n := by rw [hA_eq]
              _ ≤ ((leviMatrix (φ k) z).det.re ^ (1 / (n : ℝ)) + α) ^ n :=
                  add_pow_ge_pow_add (Real.rpow_nonneg (det_re_nonneg_of_posSemidef hA_psd) _)
                    hα hn
          exact hlhs_pow.trans (hpow.trans_eq hrhs)
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hhess_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)) (hχ_nn z)
      linarith
    have hint_φ : IntegrableOn (fun z ↦ χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z))
        V volume := by
      have hind : Integrable (Set.indicator (tsupport χ)
          (fun z ↦ χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z))) volume :=
        (((χ.continuous.continuousOn.mul (continuousOn_const.mul
          (continuousOn_complexHessianOp_self hV
            ((hφ_reg k).1.of_le (by norm_num))))).mono hKV).integrableOn_compact
          χ.hasCompactSupport).integrable_indicator χ.hasCompactSupport.measurableSet
      refine hind.integrableOn.congr_fun (fun z _ ↦ ?_) hV.measurableSet
      by_cases hz : z ∈ tsupport χ
      · exact Set.indicator_of_mem hz _
      · rw [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, zero_mul]
    have hint_ψ : IntegrableOn (fun z ↦ χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z))
        V volume := by
      have hind : Integrable (Set.indicator (tsupport χ)
          (fun z ↦ χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z))) volume :=
        (((χ.continuous.continuousOn.mul (continuousOn_const.mul
          (continuousOn_complexHessianOp_self hV (hψ_reg k).1))).mono hKV).integrableOn_compact
          χ.hasCompactSupport).integrable_indicator χ.hasCompactSupport.measurableSet
      refine hind.integrableOn.congr_fun (fun z _ ↦ ?_) hV.measurableSet
      by_cases hz : z ∈ tsupport χ
      · exact Set.indicator_of_mem hz _
      · rw [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, zero_mul]
    have hint_χ : IntegrableOn (fun z ↦ (2 : ℝ) ^ n * α ^ n * χ z) V volume := by
      have hind : Integrable (Set.indicator (tsupport χ)
          (fun z ↦ (2 : ℝ) ^ n * α ^ n * χ z)) volume :=
        (((continuousOn_const.mul χ.continuous.continuousOn).mono hKV).integrableOn_compact
          χ.hasCompactSupport).integrable_indicator χ.hasCompactSupport.measurableSet
      refine hind.integrableOn.congr_fun (fun z _ ↦ ?_) hV.measurableSet
      by_cases hz : z ∈ tsupport χ
      · exact Set.indicator_of_mem hz _
      · rw [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, mul_zero]
    calc (∫ z in V, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume) +
          (2 : ℝ) ^ n * α ^ n * (∫ z in V, χ z ∂volume)
        = (∫ z in V, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume) +
            ∫ z in V, (2 : ℝ) ^ n * α ^ n * χ z ∂volume := by rw [integral_const_mul]
      _ = ∫ z in V, (χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) +
            (2 : ℝ) ^ n * α ^ n * χ z) ∂volume := (integral_add hint_φ hint_χ).symm
      _ ≤ ∫ z in V, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume :=
          setIntegral_mono_on (hint_φ.add hint_χ) hint_ψ hV.measurableSet hpt
  have hlim_lhs : Tendsto (fun k ↦
      (∫ z in V, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume) +
        (2 : ℝ) ^ n * α ^ n * (∫ z in V, χ z ∂volume)) atTop
      (𝓝 ((∫ z in Ω, χ z ∂(bedfordTaylorMeasure Ω u)) +
        (2 : ℝ) ^ n * α ^ n * (∫ z in V, χ z ∂volume))) :=
    hlim_u.add tendsto_const_nhds
  have hle_int := le_of_tendsto_of_tendsto hlim_lhs hlim_u₁ (Eventually.of_forall hint_step)
  have hint_sum : ∫ z in Ω, χ z ∂μ =
      (∫ z in Ω, χ z ∂(bedfordTaylorMeasure Ω u)) +
        (2 : ℝ) ^ n * α ^ n * (∫ z in V, χ z ∂volume) := by
    have h1 : Integrable χ ((bedfordTaylorMeasure Ω u).restrict Ω) :=
      integrable_cc_of_finite_on_compacts hΩ hbt_u.2.1 χ hχΩ
    have h2 : Integrable χ ((c • volume).restrict Ω) :=
      integrable_cc_of_finite_on_compacts hΩ
        (fun K hK _ ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)
        χ hχΩ
    change ∫ z, χ z ∂(μ.restrict Ω) = _
    rw [hrestrict, integral_add_measure h1 h2, Measure.restrict_smul, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ) ^ n * α ^ n),
      ← hint_V_eq volume]
  rw [hint_sum]
  exact hle_int

end MinkowskiPerturbation

section CutoffMaxLocality

variable {n : ℕ}

private lemma leviMatrix_eq_zero_of_notMem_tsupport {η : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∉ tsupport η) : leviMatrix η z = 0 := by
  have h0 : η =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  ext i j
  rw [leviMatrix_apply, TauCeti.leviForm_congr_of_eventuallyEq h0]
  apply Complex.ext <;> simp [TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply]

private lemma leviMatrix_eq_zero_of_eventuallyEq_const {η : EuclideanSpace ℂ (Fin n) → ℝ}
    {c : ℝ} {z : EuclideanSpace ℂ (Fin n)} (h : η =ᶠ[𝓝 z] fun _ ↦ c) :
    leviMatrix η z = 0 := by
  ext i j
  rw [leviMatrix_apply, TauCeti.leviForm_congr_of_eventuallyEq h]
  have h0 := leviMatrix_const c z
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) h0
  simpa [leviMatrix_apply] using hij

private lemma integrableOn_of_continuousOn_support_subset {F : Type*} [NormedAddCommGroup F]
    {U K : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {g : EuclideanSpace ℂ (Fin n) → F} (hg : ContinuousOn g U)
    (hsupp : ∀ z ∉ K, g z = 0) : IntegrableOn g U volume := by
  have hind : Integrable (Set.indicator K g) volume :=
    ((hg.mono hKU).integrableOn_compact hK).integrable_indicator hK.measurableSet
  refine hind.integrableOn.congr_fun (fun z _ ↦ ?_) hU.measurableSet
  by_cases hz : z ∈ K
  · exact Set.indicator_of_mem hz g
  · rw [Set.indicator_of_notMem hz, hsupp z hz]

/-- **Cutoff locality for `max(u, v)`**: if `u, v` are continuous plurisubharmonic on open
`Ω ⊆ ℂⁿ` and `η : C_c(ℂⁿ, ℝ)` is `C²` with `tsupport η ⊆ Ω` and `u z < v z` at every point
`z ∈ tsupport η \ interior (η ⁻¹' {1})`, then
`∫ z in Ω, η z ∂(bedfordTaylorMeasure Ω (fun w ↦ max (u w) (v w))) =
  ∫ z in Ω, η z ∂(bedfordTaylorMeasure Ω v)`. -/
theorem bedfordTaylorMeasure_max_cutoff_integral_eq
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u Ω) (hv_cont : ContinuousOn v Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω)
    (η : C_c(EuclideanSpace ℂ (Fin n), ℝ)) (hη_cd : ContDiff ℝ 2 η)
    (hη_supp : tsupport η ⊆ Ω)
    (hlt_gap : ∀ z ∈ tsupport η \ interior ((η : EuclideanSpace ℂ (Fin n) → ℝ) ⁻¹' {1}),
      u z < v z) :
    ∫ z in Ω, η z ∂(bedfordTaylorMeasure Ω (fun w ↦ max (u w) (v w))) =
      ∫ z in Ω, η z ∂(bedfordTaylorMeasure Ω v) := by
  let K_ts : Set (EuclideanSpace ℂ (Fin n)) := tsupport η
  let K_gap : Set (EuclideanSpace ℂ (Fin n)) :=
    K_ts \ interior ((η : EuclideanSpace ℂ (Fin n) → ℝ) ⁻¹' {1})
  have hK_ts : IsCompact K_ts := η.hasCompactSupport
  have hK_gap : IsCompact K_gap := hK_ts.diff isOpen_interior
  have hK_gap_sub : K_gap ⊆ Ω := sdiff_subset.trans hη_supp
  obtain ⟨δ, hδ_pos, hgap⟩ : ∃ δ > 0, ∀ z ∈ K_gap, u z - v z ≤ -4 * δ := by
    by_cases hne : K_gap.Nonempty
    · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hK_gap.exists_isMaxOn hne
        ((hu_cont.sub hv_cont).mono hK_gap_sub)
      have hneg : u z₀ - v z₀ < 0 := sub_neg.mpr (hlt_gap z₀ hz₀_mem)
      refine ⟨-(u z₀ - v z₀) / 4, by linarith, fun z hz ↦ ?_⟩
      have hle : u z - v z ≤ u z₀ - v z₀ := hz₀_max hz
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun z hz ↦ by simp [hne] at hz⟩
  obtain ⟨V₁, φ, hV₁, hKV₁, hV₁Ω, hφ_reg, hφ_lim⟩ :=
    exists_c3_psh_tendstoUniformlyOn hΩ hu_cont hu_psh hK_ts hη_supp
  obtain ⟨V₂, ψ, hV₂, hKV₂, hV₂Ω, hψ_reg, hψ_lim⟩ :=
    exists_c3_psh_tendstoUniformlyOn hΩ hv_cont hv_psh hK_ts hη_supp
  let V : Set (EuclideanSpace ℂ (Fin n)) := V₁ ∩ V₂
  have hV : IsOpen V := hV₁.inter hV₂
  have hKV : K_ts ⊆ V := subset_inter hKV₁ hKV₂
  have hVΩ : V ⊆ Ω := inter_subset_left.trans hV₁Ω
  let γ : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 1)
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ by positivity
  have hγ_le : ∀ k, γ k ≤ δ := fun k ↦ by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact div_le_self hδ_pos.le h1
  let w : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k z ↦
    perspMax (γ k) (φ k) (ψ k) (fun _ ↦ 1) z
  have hw_reg : ∀ k, ContDiffOn ℝ 3 (w k) V ∧
      IsPlurisubharmonicOn (fun z ↦ (w k z : EReal)) V := fun k ↦ by
    have hφV : ContDiffOn ℝ 3 (φ k) V := (hφ_reg k).1.mono inter_subset_left
    have hψV : ContDiffOn ℝ 3 (ψ k) V := (hψ_reg k).1.mono inter_subset_right
    have hw_cd : ContDiffOn ℝ 3 (w k) V :=
      contDiffOn_perspMax (by norm_num) hφV hψV contDiffOn_const fun _ _ ↦ by
        simp only [mul_one]; exact (hγ_pos k).ne'
    refine ⟨hw_cd, (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hV
        (hw_cd.of_le (by norm_num))).2 fun z hz vec ↦ ?_⟩
    have hφ_at : ContDiffAt ℝ 2 (φ k) z := (hφV.of_le (by norm_num)).contDiffAt (hV.mem_nhds hz)
    have hψ_at : ContDiffAt ℝ 2 (ψ k) z := (hψV.of_le (by norm_num)).contDiffAt (hV.mem_nhds hz)
    have hLa : 0 ≤ (TauCeti.leviForm (φ k) z vec vec).re :=
      (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hV
        (hφV.of_le (by norm_num))).1 ((hφ_reg k).2.mono inter_subset_left) z hz vec
    have hLb : 0 ≤ (TauCeti.leviForm (ψ k) z vec vec).re :=
      (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hV
        (hψV.of_le (by norm_num))).1 ((hψ_reg k).2.mono inter_subset_right) z hz vec
    have hLs : 0 ≤ (TauCeti.leviForm (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℝ)) z vec vec).re :=
      by simp [TauCeti.re_leviForm_apply]
    exact re_leviForm_perspMax_nonneg hφ_at hψ_at contDiffAt_const (hγ_pos k) zero_lt_one vec
      hLa hLb hLs
  let u_max : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ max (u z) (v z)
  have hu_max_cont : ContinuousOn u_max Ω := hu_cont.sup hv_cont
  have hu_max_psh : IsPlurisubharmonicOn (fun z ↦ (u_max z : EReal)) Ω := by
    rw [show (fun z ↦ (u_max z : EReal)) = fun z ↦ max (u z : EReal) (v z : EReal) from
      funext fun z ↦ by
        rcases le_total (u z) (v z) with h | h <;>
          simp [u_max, h, EReal.coe_le_coe_iff.mpr h]]
    exact hu_psh.max hv_psh
  have hw_lim : TendstoLocallyUniformlyOn w u_max atTop V := by
    have hφV : TendstoLocallyUniformlyOn φ u atTop V := hφ_lim.mono inter_subset_left
    have hψV : TendstoLocallyUniformlyOn ψ v atTop V := hψ_lim.mono inter_subset_right
    have hmax_lim : TendstoLocallyUniformlyOn (fun k z ↦ max (φ k z) (ψ k z)) u_max atTop V := by
      rw [Metric.tendstoLocallyUniformlyOn_iff] at hφV hψV ⊢
      intro ε hε x hx
      obtain ⟨t₁, ht₁, hev₁⟩ := hφV ε hε x hx
      obtain ⟨t₂, ht₂, hev₂⟩ := hψV ε hε x hx
      refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, (hev₁.and hev₂).mono fun k ⟨h1, h2⟩ y hy ↦ ?_⟩
      have h1' := h1 y hy.1
      have h2' := h2 y hy.2
      rw [Real.dist_eq] at h1' h2' ⊢
      exact (abs_max_sub_max_le_max (u y) (v y) (φ k y) (ψ k y)).trans_lt (max_lt h1' h2')
    have hγ_lim : Tendsto γ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hmax_lim ⊢
    intro ε hε x hx
    obtain ⟨t, ht, hev⟩ := hmax_lim (ε / 2) (half_pos hε) x hx
    have hev_γ := eventually_atTop.mpr (Metric.tendsto_atTop.mp hγ_lim (ε / 2) (half_pos hε))
    refine ⟨t, ht, (hev.and hev_γ).mono fun k ⟨hmx, hgk⟩ y hy ↦ ?_⟩
    have hσ : 0 < γ k * (1 : ℝ) := by simpa using hγ_pos k
    have hlo := max_le_perspMax (z := y) (a := φ k) (b := ψ k) (s := fun _ ↦ (1 : ℝ)) hσ
    have hhi := perspMax_le_max_add (z := y) (a := φ k) (b := ψ k) (s := fun _ ↦ (1 : ℝ)) hσ
    have hdist_w : |w k y - max (φ k y) (ψ k y)| ≤ (1 / 2) * γ k := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
    have hgk' : γ k < ε / 2 := by
      simpa [Real.dist_eq, sub_zero, abs_of_pos (hγ_pos k)] using hgk
    have hmx' : |u_max y - max (φ k y) (ψ k y)| < ε / 2 := by
      simpa [Real.dist_eq] using hmx y hy
    rw [Real.dist_eq]
    have htri := abs_sub_le (u_max y) (max (φ k y) (ψ k y)) (w k y)
    rw [abs_sub_comm (max (φ k y) (ψ k y)) (w k y)] at htri
    linarith
  have hφ_unif : TendstoUniformlyOn φ u atTop K_ts :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_ts).mp
      ((hφ_lim.mono inter_subset_left).mono hKV)
  have hψ_unif : TendstoUniformlyOn ψ v atTop K_ts :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_ts).mp
      ((hψ_lim.mono inter_subset_right).mono hKV)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hφ_unif δ hδ_pos)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hψ_unif δ hδ_pos)
  have heq_smooth : ∀ k ≥ max N₁ N₂,
      ∫ z in V, η z * ((2 : ℝ) ^ n * complexHessianOp n (w k) z) ∂volume =
        ∫ z in V, η z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume := by
    intro k hk
    rcases Nat.eq_zero_or_pos n with rfl | _hn
    · simp [complexHessianOp_zero_deg]
    · have hw3 : ContDiffOn ℝ 3 (w k) V := (hw_reg k).1
      have hψ3 : ContDiffOn ℝ 3 (ψ k) V := (hψ_reg k).1.mono inter_subset_right
      have hw2 : ContDiffOn ℝ 2 (w k) V := hw3.of_le (by norm_num)
      have hψ2 : ContDiffOn ℝ 2 (ψ k) V := hψ3.of_le (by norm_num)
      have hgap_eq : ∀ z ∈ K_gap, w k z = ψ k z := fun z hz ↦ by
        have h1 : |φ k z - u z| < δ := by
          simpa [Real.dist_eq, abs_sub_comm] using hN₁ k (le_of_max_le_left hk) z hz.1
        have h2 : |ψ k z - v z| < δ := by
          simpa [Real.dist_eq, abs_sub_comm] using hN₂ k (le_of_max_le_right hk) z hz.1
        have h3 := hgap z hz
        have hdiff_le : φ k z - ψ k z ≤ -(γ k * 1) := by
          linarith [abs_le.mp h1.le, abs_le.mp h2.le, hγ_le k]
        exact perspMax_eq_right (by simpa using hγ_pos k) hdiff_le
      have hint_w : IntegrableOn (fun z ↦ η z * ((2 : ℝ) ^ n * complexHessianOp n (w k) z))
          V volume :=
        integrableOn_of_continuousOn_support_subset hV hK_ts hKV
          (η.continuous.continuousOn.mul (continuousOn_const.mul
            (continuousOn_complexHessianOp_self hV hw2)))
          fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      have hint_ψ : IntegrableOn (fun z ↦ η z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z))
          V volume :=
        integrableOn_of_continuousOn_support_subset hV hK_ts hKV
          (η.continuous.continuousOn.mul (continuousOn_const.mul
            (continuousOn_complexHessianOp_self hV hψ2)))
          fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hsub_C : IntegrableOn (fun z ↦ (η z : ℂ) *
          (polarizedDet (fun _ ↦ leviMatrix (w k) z) -
            polarizedDet (fun _ ↦ leviMatrix (ψ k) z))) V volume :=
        integrableOn_of_continuousOn_support_subset hV hK_ts hKV
          ((Complex.continuous_ofReal.comp η.continuous).continuousOn.mul
            ((continuousOn_polarizedDet_leviMatrix hV (fun _ ↦ hw2)).sub
              (continuousOn_polarizedDet_leviMatrix hV (fun _ ↦ hψ2))))
          fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul]
      have hdiff_re : (∫ z in V, η z * ((2 : ℝ) ^ n * complexHessianOp n (w k) z) ∂volume) -
          (∫ z in V, η z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume) =
          ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (∫ z in V, (η z : ℂ) *
            (polarizedDet (fun _ ↦ leviMatrix (w k) z) -
              polarizedDet (fun _ ↦ leviMatrix (ψ k) z)) ∂volume).re := by
        rw [← integral_sub hint_w hint_ψ]
        have hre := integral_re hsub_C
        simp only [RCLike.re_to_complex] at hre
        rw [← hre, ← integral_const_mul]
        refine setIntegral_congr_fun hV.measurableSet fun z _ ↦ ?_
        rw [Complex.re_ofReal_mul, Complex.sub_re, polarizedDet_self, polarizedDet_self,
          Fintype.card_fin, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          complexHessianOp_def, complexHessianOp_def, hermitianElemSymm_self,
          hermitianElemSymm_self]
        field_simp [hfac_pos.ne']
      have hterm_zero : ∀ r₀ : Fin n,
          ∫ z in V, (η z : ℂ) * polarizedDet (fun r : Fin n ↦
            if r.val < r₀.val then leviMatrix (w k) z
            else if r = r₀ then leviMatrix (w k) z - leviMatrix (ψ k) z
            else leviMatrix (ψ k) z) ∂volume = 0 := fun r₀ ↦ by
        let u_r : Fin n → EuclideanSpace ℂ (Fin n) → ℝ := fun r ↦
          if r.val < r₀.val then w k else if r = r₀ then (fun z ↦ w k z - ψ k z) else ψ k
        have hu_levi : ∀ z ∈ V, (fun r ↦ leviMatrix (u_r r) z) = fun r : Fin n ↦
            if r.val < r₀.val then leviMatrix (w k) z
            else if r = r₀ then leviMatrix (w k) z - leviMatrix (ψ k) z
            else leviMatrix (ψ k) z := fun z hz ↦ by
          ext r i j; dsimp only [u_r]
          by_cases hlt : r.val < r₀.val
          · simp [hlt]
          · by_cases heq : r = r₀
            · subst heq
              have h1 : ContDiffAt ℝ 2 (w k) z := hw2.contDiffAt (hV.mem_nhds hz)
              have h2 : ContDiffAt ℝ 2 (-ψ k) z := (hψ2.contDiffAt (hV.mem_nhds hz)).neg
              have hsub : (fun y ↦ w k y - ψ k y) = w k + (-ψ k) := by
                ext y; simp only [Pi.add_apply, Pi.neg_apply]; ring
              have hneg : leviMatrix (-ψ k) z = -leviMatrix (ψ k) z := by
                ext a b; simp [leviMatrix_apply, TauCeti.leviForm_neg]
              simp only [lt_self_iff_false, ↓reduceIte]
              rw [hsub, leviMatrix_add h1 h2, hneg, ← sub_eq_add_neg]
            · simp [hlt, heq]
        have hu₀_c2 : ContDiffOn ℝ 2 (u_r r₀) V := by
          have : u_r r₀ = fun z ↦ w k z - ψ k z := by simp [u_r]
          rw [this]; exact hw2.sub hψ2
        have hu_rest : ∀ r ∈ Finset.univ.erase r₀, ContDiffOn ℝ 3 (u_r r) V := fun r hr ↦ by
          have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
          dsimp only [u_r]
          by_cases hlt : r.val < r₀.val
          · simp only [hlt, ↓reduceIte]; exact hw3
          · simp only [hlt, ↓reduceIte, hne]; exact hψ3
        have hswap := integral_polarizedDet_leviMatrix_eq_swap hV r₀ hu₀_c2 hu_rest
          hη_cd η.hasCompactSupport hKV
        have heq_W : ∫ z in V, (η z : ℂ) * polarizedDet (fun r : Fin n ↦
              if r.val < r₀.val then leviMatrix (w k) z
              else if r = r₀ then leviMatrix (w k) z - leviMatrix (ψ k) z
              else leviMatrix (ψ k) z) ∂volume =
            ∫ z in V, (η z : ℂ) * polarizedDet (fun r ↦ leviMatrix (u_r r) z) ∂volume :=
          setIntegral_congr_fun hV.measurableSet fun z hz ↦ by rw [hu_levi z hz]
        rw [heq_W, hswap]
        refine setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ ?_
        by_cases hz_ts : z ∈ K_ts
        · by_cases hz_int : z ∈ interior ((η : EuclideanSpace ℂ (Fin n) → ℝ) ⁻¹' {1})
          · have hev1 : (η : EuclideanSpace ℂ (Fin n) → ℝ) =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
              eventually_of_mem (isOpen_interior.mem_nhds hz_int) fun y hy ↦
                interior_subset hy
            rw [leviMatrix_eq_zero_of_eventuallyEq_const hev1, polarizedDet_update_zero, mul_zero]
          · have hu0 : u_r r₀ z = 0 := by
              rw [show u_r r₀ z = w k z - ψ k z by simp [u_r]]
              linarith [hgap_eq z ⟨hz_ts, hz_int⟩]
            simp [hu0]
        · rw [leviMatrix_eq_zero_of_notMem_tsupport hz_ts, polarizedDet_update_zero, mul_zero]
      have htele : (∫ z in V, (η z : ℂ) * (polarizedDet (fun _ ↦ leviMatrix (w k) z) -
            polarizedDet (fun _ ↦ leviMatrix (ψ k) z)) ∂volume) = 0 := by
        have hint_sum : ∀ r₀ : Fin n, IntegrableOn (fun z ↦ (η z : ℂ) *
            polarizedDet (fun r : Fin n ↦
              if r.val < r₀.val then leviMatrix (w k) z
              else if r = r₀ then leviMatrix (w k) z - leviMatrix (ψ k) z
              else leviMatrix (ψ k) z)) V volume := fun r₀ ↦ by
          refine integrableOn_of_continuousOn_support_subset hV hK_ts hKV ?_ fun z hz ↦ by
            rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul]
          refine (Complex.continuous_ofReal.comp η.continuous).continuousOn.mul ?_
          let u_r : Fin n → EuclideanSpace ℂ (Fin n) → ℝ := fun r ↦
            if r.val < r₀.val then w k else if r = r₀ then (fun z ↦ w k z - ψ k z) else ψ k
          have hu_c2 : ∀ r, ContDiffOn ℝ 2 (u_r r) V := fun r ↦ by
            dsimp only [u_r]
            by_cases hlt : r.val < r₀.val
            · simp only [hlt, ↓reduceIte]; exact hw2
            · by_cases heq : r = r₀
              · subst heq; simp only [lt_self_iff_false, ↓reduceIte]; exact hw2.sub hψ2
              · simp only [hlt, ↓reduceIte, heq]; exact hψ2
          refine (continuousOn_polarizedDet_leviMatrix hV hu_c2).congr fun z hz ↦ ?_
          congr 1; ext r i j; dsimp only [u_r]
          by_cases hlt : r.val < r₀.val
          · simp [hlt]
          · by_cases heq : r = r₀
            · subst heq
              have h1 : ContDiffAt ℝ 2 (w k) z := hw2.contDiffAt (hV.mem_nhds hz)
              have h2 : ContDiffAt ℝ 2 (-ψ k) z := (hψ2.contDiffAt (hV.mem_nhds hz)).neg
              have hsub : (fun y ↦ w k y - ψ k y) = w k + (-ψ k) := by
                ext y; simp only [Pi.add_apply, Pi.neg_apply]; ring
              have hneg : leviMatrix (-ψ k) z = -leviMatrix (ψ k) z := by
                ext a b; simp [leviMatrix_apply, TauCeti.leviForm_neg]
              simp only [lt_self_iff_false, ↓reduceIte]
              rw [hsub, leviMatrix_add h1 h2, hneg, ← sub_eq_add_neg]
            · simp [hlt, heq]
        simp_rw [polarizedDet_self_sub_self, Finset.mul_sum]
        rw [integral_finsetSum _ fun r₀ _ ↦ hint_sum r₀]
        simp_rw [hterm_zero, Finset.sum_const_zero]
      rw [htele, Complex.zero_re, mul_zero] at hdiff_re
      linarith
  have hbt_max : IsBedfordTaylorMeasureOn Ω u_max (bedfordTaylorMeasure Ω u_max) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hu_max_cont hu_max_psh⟩
  have hbt_v : IsBedfordTaylorMeasureOn Ω v (bedfordTaylorMeasure Ω v) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hv_cont hv_psh⟩
  have ht_max := hbt_max.2.2 V hV hVΩ w
    (fun k ↦ ⟨(hw_reg k).1.of_le (by norm_num), (hw_reg k).2⟩) hw_lim η hKV
  have ht_v := hbt_v.2.2 V hV hVΩ (fun k ↦ ψ k)
    (fun k ↦ ⟨((hψ_reg k).1.of_le (by norm_num)).mono inter_subset_right,
      (hψ_reg k).2.mono inter_subset_right⟩)
    (hψ_lim.mono inter_subset_right) η hKV
  have ht_max' : Tendsto (fun k ↦
      ∫ z in V, η z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume) atTop
      (𝓝 (∫ z in V, η z ∂(bedfordTaylorMeasure Ω u_max))) :=
    ht_max.congr' (eventually_atTop.mpr ⟨max N₁ N₂, fun k hk ↦ heq_smooth k hk⟩)
  have hlim_V : ∫ z in V, η z ∂(bedfordTaylorMeasure Ω u_max) =
      ∫ z in V, η z ∂(bedfordTaylorMeasure Ω v) :=
    tendsto_nhds_unique ht_max' ht_v
  have hint_V_eq : ∀ μ : Measure (EuclideanSpace ℂ (Fin n)),
      ∫ z in V, η z ∂μ = ∫ z in Ω, η z ∂μ := fun μ ↦
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet hVΩ
      (Eventually.of_forall fun z ⟨_, hzV⟩ ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hzV (hKV h))).symm
  rwa [hint_V_eq (bedfordTaylorMeasure Ω u_max), hint_V_eq (bedfordTaylorMeasure Ω v)] at hlim_V

end CutoffMaxLocality

section ComparisonPrinciple

variable {n : ℕ}

/-- **Bedford–Taylor pluripotential comparison principle**
(Bedford & Taylor, *Invent. Math.* **37**, 1976; *Acta Math.* **148**, 1982): on any bounded open
set `Ω ⊆ ℂⁿ` (`1 ≤ n`), if `u, v ∈ C(closure Ω)` are plurisubharmonic on `Ω`,
`(bedfordTaylorMeasure Ω v).restrict Ω ≤ (bedfordTaylorMeasure Ω u).restrict Ω`, and `u ≤ v` on
`frontier Ω`, then `u ≤ v` throughout `Ω`. -/
theorem bedfordTaylor_comparison_principle_of_riesz (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {u v : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω)
    (hmeas : (bedfordTaylorMeasure Ω v).restrict Ω ≤ (bedfordTaylorMeasure Ω u).restrict Ω)
    (hfr : ∀ z ∈ frontier Ω, u z ≤ v z) :
    ∀ z ∈ Ω, u z ≤ v z := by
  intro z₁ hz₁
  by_contra hlt; push Not at hlt
  let δ₀ : ℝ := (u z₁ - v z₁) / 4
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall 0
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right R₀ 1]
  have hcl_sub_ball : closure Ω ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) R := by
    refine (closure_minimal (hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1)))
      isClosed_closedBall).trans (closedBall_subset_ball (by dsimp [R]; linarith))
  let ε : ℝ := δ₀ / (R ^ 2 + 1)
  have hε_pos : 0 < ε := div_pos hδ₀ (by positivity)
  let u₀ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ u z + ε * (‖z‖ ^ 2 - R ^ 2)
  let u₁ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ u₀ z - 2 * δ₀
  have hu_contΩ : ContinuousOn u Ω := hu_cont.mono subset_closure
  have hv_contΩ : ContinuousOn v Ω := hv_cont.mono subset_closure
  have hq_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) ↦ ε * (‖z‖ ^ 2 - R ^ 2)) :=
    contDiff_const.mul ((contDiff_norm_sq ℂ).sub contDiff_const)
  have hu₀_cont : ContinuousOn u₀ (closure Ω) := hu_cont.add hq_cd.continuous.continuousOn
  have hu₁_cont : ContinuousOn u₁ (closure Ω) := hu₀_cont.sub continuousOn_const
  have hu₀_psh : IsPlurisubharmonicOn (fun z ↦ (u₀ z : EReal)) Ω := by
    rw [show (fun z ↦ (u₀ z : EReal)) =
        (fun z ↦ (u z : EReal)) + (fun z ↦ (ε : EReal) * ((‖z‖ ^ 2 - R ^ 2 : ℝ) : EReal)) from
      funext fun z ↦ by simp [u₀, EReal.coe_add, EReal.coe_mul]]
    exact hu_psh.add ((isPlurisubharmonicOn_norm_sq_sub_const (R ^ 2) hΩ).const_mul hε_pos.le)
  have hu₁_psh : IsPlurisubharmonicOn (fun z ↦ (u₁ z : EReal)) Ω := by
    rw [show (fun z ↦ (u₁ z : EReal)) =
        (fun z ↦ (u₀ z : EReal)) + (fun _ ↦ ((-2 * δ₀ : ℝ) : EReal)) from
      funext fun z ↦ by simp [u₁, sub_eq_add_neg, EReal.coe_add]]
    exact hu₀_psh.add (isPlurisubharmonicOn_coe_const (-2 * δ₀) Ω)
  have hz₁_diff : δ₀ < u₁ z₁ - v z₁ := by
    have hz₁_ball : ‖z₁‖ < R := mem_ball_zero_iff.mp (hcl_sub_ball (subset_closure hz₁))
    have hnorm_sq : -R ^ 2 ≤ ‖z₁‖ ^ 2 - R ^ 2 := by nlinarith [norm_nonneg z₁]
    have hq_lb : -δ₀ < ε * (‖z₁‖ ^ 2 - R ^ 2) := by
      have h1 : ε * (-R ^ 2) ≤ ε * (‖z₁‖ ^ 2 - R ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq hε_pos.le
      have h2 : -δ₀ < ε * (-R ^ 2) := by
        dsimp only [ε]
        have h2' : (δ₀ / (R ^ 2 + 1)) * R ^ 2 < δ₀ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < R ^ 2 + 1)]
          nlinarith
        linarith
      exact h2.trans_le h1
    change u z₁ + ε * (‖z₁‖ ^ 2 - R ^ 2) - 2 * δ₀ - v z₁ > δ₀
    dsimp [δ₀] at hq_lb ⊢
    linarith
  have hfr_neg : ∀ z ∈ frontier Ω, u₁ z - v z < -2 * δ₀ := fun z hz ↦ by
    have hz_ball : ‖z‖ < R := mem_ball_zero_iff.mp (hcl_sub_ball hz.1)
    have hq_neg : ε * (‖z‖ ^ 2 - R ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hε_pos (by nlinarith [norm_nonneg z])
    have huv : u z ≤ v z := hfr z hz
    change u z + ε * (‖z‖ ^ 2 - R ^ 2) - 2 * δ₀ - v z < -2 * δ₀
    linarith
  have hmem_Ω_of_ge0 : ∀ z ∈ closure Ω, 0 ≤ u₁ z - v z → z ∈ Ω := fun z hz hge ↦ by
    by_contra hzΩ
    have hz_fr : z ∈ frontier Ω := ⟨hz, fun hint ↦ hzΩ (interior_subset hint)⟩
    linarith [hfr_neg z hz_fr]
  let K₀ : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ closure Ω | 0 ≤ u₁ z - v z}
  have hK₀_sub : K₀ ⊆ Ω := fun z hz ↦ hmem_Ω_of_ge0 z hz.1 hz.2
  have hK₀_comp : IsCompact K₀ :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset
      ((hu₁_cont.sub hv_cont).preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici)
      fun z hz ↦ hz.1
  let B₀ : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | δ₀ < u₁ z - v z}
  have hB₀_open : IsOpen B₀ :=
    ((hu₁_cont.sub hv_cont).mono subset_closure).isOpen_inter_preimage hΩ isOpen_Ioi
  have hB₀_ne : B₀.Nonempty := ⟨z₁, hz₁, hz₁_diff⟩
  have hB₀_vol_pos : 0 < volume.real B₀ := by
    have h1 : 0 < volume B₀ := hB₀_open.measure_pos volume hB₀_ne
    have h2 : volume B₀ < ⊤ :=
      (measure_mono (((show B₀ ⊆ Ω from fun _ h ↦ h.1).trans subset_closure).trans
        hcl_sub_ball)).trans_lt isBounded_ball.measure_lt_top
    exact ENNReal.toReal_pos h1.ne' h2.ne
  have hbt_u : IsBedfordTaylorMeasureOn Ω u (bedfordTaylorMeasure Ω u) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hu_contΩ hu_psh⟩
  have hbt_u₁ : IsBedfordTaylorMeasureOn Ω u₁ (bedfordTaylorMeasure Ω u₁) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ (hu₁_cont.mono subset_closure)
        hu₁_psh⟩
  have hbt_v : IsBedfordTaylorMeasureOn Ω v (bedfordTaylorMeasure Ω v) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hv_contΩ hv_psh⟩
  have hu₁_ge_u : (bedfordTaylorMeasure Ω u).restrict Ω +
      (ENNReal.ofReal ((2 : ℝ) ^ n * ε ^ n) • volume).restrict Ω ≤
      (bedfordTaylorMeasure Ω u₁).restrict Ω := by
    have heq_const : bedfordTaylorMeasure Ω u₁ = bedfordTaylorMeasure Ω u₀ := by
      rw [show u₁ = fun z ↦ u₀ z + (-2 * δ₀) from funext fun z ↦ by simp [u₁, sub_eq_add_neg]]
      exact bedfordTaylorMeasure_add_const hΩ (hu₀_cont.mono subset_closure) hu₀_psh (-2 * δ₀)
    rw [heq_const]
    exact bedfordTaylorMeasure_add_norm_sq_ge hn hΩ hu_contΩ hu_psh (R ^ 2) hε_pos.le
  let c_gap : ℝ := (2 : ℝ) ^ n * ε ^ n * volume.real B₀
  have hc_gap_pos : 0 < c_gap := mul_pos (by positivity) hB₀_vol_pos
  let τ : ℕ → ℝ := fun m ↦ δ₀ / (2 * (3 : ℝ) ^ m)
  let U_m : ℕ → Set (EuclideanSpace ℂ (Fin n)) := fun m ↦
    {z ∈ Ω | (1 / 2) * τ m < u₁ z - v z}
  let S_m : ℕ → Set (EuclideanSpace ℂ (Fin n)) := fun m ↦
    {z ∈ Ω | τ m < u₁ z - v z}
  let A_m : ℕ → Set (EuclideanSpace ℂ (Fin n)) := fun m ↦ U_m m \ S_m m
  have hτ_pos : ∀ m, 0 < τ m := fun m ↦ by dsimp [τ]; positivity
  have hτ_lt : ∀ m, τ m < δ₀ := fun m ↦ by
    dsimp [τ]
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) < 2 * (3 : ℝ) ^ m := by linarith
    exact div_lt_self hδ₀ h2
  have hU_open : ∀ m, IsOpen (U_m m) := fun m ↦
    ((hu₁_cont.sub hv_cont).mono subset_closure).isOpen_inter_preimage hΩ isOpen_Ioi
  have hS_open : ∀ m, IsOpen (S_m m) := fun m ↦
    ((hu₁_cont.sub hv_cont).mono subset_closure).isOpen_inter_preimage hΩ isOpen_Ioi
  have hU_sub_K₀ : ∀ m, U_m m ⊆ K₀ := fun m z hz ↦
    ⟨subset_closure hz.1, by linarith [hτ_pos m, hz.2]⟩
  have hS_sub_U : ∀ m, S_m m ⊆ U_m m := fun m z hz ↦
    ⟨hz.1, by linarith [hτ_pos m, hz.2]⟩
  have hB₀_sub_S : ∀ m, B₀ ⊆ S_m m := fun m z hz ↦
    ⟨hz.1, (hτ_lt m).trans hz.2⟩
  have hA_step : ∀ m, c_gap ≤ (bedfordTaylorMeasure Ω u).real (A_m m) := fun m ↦ by
    let K' : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ closure Ω | (3 / 4) * τ m ≤ u₁ z - v z}
    have hK'_comp : IsCompact K' :=
      hΩ_bdd.isCompact_closure.of_isClosed_subset
        ((hu₁_cont.sub hv_cont).preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici)
        fun z hz ↦ hz.1
    have hK'_sub_U : K' ⊆ U_m m := fun z hz ↦ by
      have hzΩ : z ∈ Ω := hmem_Ω_of_ge0 z hz.1 (by linarith [hτ_pos m, hz.2])
      exact ⟨hzΩ, by linarith [hτ_pos m, hz.2]⟩
    have hS_sub_K' : S_m m ⊆ K' := fun z hz ↦ ⟨subset_closure hz.1, by linarith [hτ_pos m, hz.2]⟩
    obtain ⟨η_fn, hη_cd, hη_range, hη_one, hη_cpt, hη_ts⟩ :=
      hK'_comp.exists_contDiff_cutoff (hU_open m) hK'_sub_U
    let η : C_c(EuclideanSpace ℂ (Fin n), ℝ) := ⟨⟨η_fn, hη_cd.continuous⟩, hη_cpt⟩
    let u₂ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ u₁ z - (7 / 8) * τ m
    have hu₂_cont : ContinuousOn u₂ Ω := (hu₁_cont.mono subset_closure).sub continuousOn_const
    have hu₂_psh : IsPlurisubharmonicOn (fun z ↦ (u₂ z : EReal)) Ω := by
      rw [show (fun z ↦ (u₂ z : EReal)) =
          (fun z ↦ (u₁ z : EReal)) + (fun _ ↦ ((-(7 / 8) * τ m : ℝ) : EReal)) from
        funext fun z ↦ by simp [u₂, sub_eq_add_neg, EReal.coe_add]]
      exact hu₁_psh.add (isPlurisubharmonicOn_coe_const (-(7 / 8) * τ m) Ω)
    have hgap : ∀ z ∈ tsupport η \ interior ((η : EuclideanSpace ℂ (Fin n) → ℝ) ⁻¹' {1}),
        u₂ z < v z := fun z ⟨hz_ts, hz_int⟩ ↦ by
      have hzU : z ∈ U_m m := hη_ts hz_ts
      have hnotK' : z ∉ K' := fun hK ↦ hz_int (hη_one hK)
      have hlt34 : u₁ z - v z < (3 / 4) * τ m := by
        by_contra hge; push Not at hge
        exact hnotK' ⟨subset_closure hzU.1, hge⟩
      change u₁ z - (7 / 8) * τ m < v z
      linarith [hτ_pos m]
    have heq_cut := bedfordTaylorMeasure_max_cutoff_integral_eq hΩ hu₂_cont hv_contΩ hu₂_psh
      hv_psh η (hη_cd.of_le (by norm_num)) (hη_ts.trans fun _ h ↦ h.1) hgap
    let u_max : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ max (u₂ z) (v z)
    let U_strict : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | (7 / 8) * τ m < u₁ z - v z}
    have hU_strict_open : IsOpen U_strict :=
      ((hu₁_cont.sub hv_cont).mono subset_closure).isOpen_inter_preimage hΩ isOpen_Ioi
    have hU_strict_sub : U_strict ⊆ Ω := fun _ h ↦ h.1
    have hS_sub_strict : S_m m ⊆ U_strict := fun z hz ↦ ⟨hz.1, by linarith [hτ_pos m, hz.2]⟩
    have hu_max_cont : ContinuousOn u_max Ω := hu₂_cont.sup hv_contΩ
    have hu_max_psh : IsPlurisubharmonicOn (fun z ↦ (u_max z : EReal)) Ω := by
      rw [show (fun z ↦ (u_max z : EReal)) = fun z ↦ max (u₂ z : EReal) (v z : EReal) from
        funext fun z ↦ by
          rcases le_total (u₂ z) (v z) with h | h <;>
            simp [u_max, h, EReal.coe_le_coe_iff.mpr h]]
      exact hu₂_psh.max hv_psh
    have hbt_max : IsBedfordTaylorMeasureOn Ω u_max (bedfordTaylorMeasure Ω u_max) :=
      isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
        ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hu_max_cont hu_max_psh⟩
    have hbt_u₂ : IsBedfordTaylorMeasureOn Ω u₂ (bedfordTaylorMeasure Ω u₂) :=
      isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
        ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hu₂_cont hu₂_psh⟩
    have hloc_eq : (bedfordTaylorMeasure Ω u_max).restrict U_strict =
        (bedfordTaylorMeasure Ω u₁).restrict U_strict := by
      have heq_u₂ : (bedfordTaylorMeasure Ω u_max).restrict U_strict =
          (bedfordTaylorMeasure Ω u₂).restrict U_strict :=
        hbt_max.restrict_eq_of_eqOn hU_strict_open hU_strict_sub hU_strict_sub
          (hu_max_cont.mono hU_strict_sub) (hu_max_psh.mono hU_strict_sub)
          (fun z hz ↦ by
            have huv : v z ≤ u₂ z := by change v z ≤ u₁ z - (7 / 8) * τ m; linarith [hz.2]
            exact max_eq_left huv)
          hbt_u₂
      have hu₂_const : bedfordTaylorMeasure Ω u₂ = bedfordTaylorMeasure Ω u₁ := by
        rw [show u₂ = fun z ↦ u₁ z + (-(7 / 8) * τ m) from
          funext fun z ↦ by simp [u₂, sub_eq_add_neg]]
        exact bedfordTaylorMeasure_add_const hΩ (hu₁_cont.mono subset_closure) hu₁_psh
          (-(7 / 8) * τ m)
      rwa [hu₂_const] at heq_u₂
    have hμ_max_fin : bedfordTaylorMeasure Ω u_max K₀ ≠ ⊤ :=
      (hbt_max.2.1 K₀ hK₀_comp hK₀_sub).ne
    have hμ_v_fin : bedfordTaylorMeasure Ω v K₀ ≠ ⊤ :=
      (hbt_v.2.1 K₀ hK₀_comp hK₀_sub).ne
    have hμ_u_fin : bedfordTaylorMeasure Ω u K₀ ≠ ⊤ :=
      (hbt_u.2.1 K₀ hK₀_comp hK₀_sub).ne
    have hμ_u₁_fin : bedfordTaylorMeasure Ω u₁ K₀ ≠ ⊤ :=
      (hbt_u₁.2.1 K₀ hK₀_comp hK₀_sub).ne
    have hS_max_le : (bedfordTaylorMeasure Ω u_max).real (S_m m) ≤
        ∫ z in Ω, η z ∂(bedfordTaylorMeasure Ω u_max) := by
      have hS_sub_Ω : S_m m ⊆ Ω := fun _ h ↦ h.1
      have hS_eq : (bedfordTaylorMeasure Ω u_max).real (S_m m) =
          ∫ z in Ω, (S_m m).indicator (fun _ ↦ (1 : ℝ)) z ∂(bedfordTaylorMeasure Ω u_max) := by
        rw [setIntegral_indicator (hS_open m).measurableSet, inter_eq_right.mpr hS_sub_Ω,
          setIntegral_const, smul_eq_mul, mul_one]
      have h1 : IntegrableOn ((S_m m).indicator (fun _ ↦ (1 : ℝ))) Ω
          (bedfordTaylorMeasure Ω u_max) := by
        rw [integrableOn_indicator_iff (hS_open m).measurableSet.nullMeasurableSet,
          inter_eq_left.mpr hS_sub_Ω]
        exact integrableOn_const (hs := ((measure_mono ((hS_sub_U m).trans
          (hU_sub_K₀ m))).trans_lt hμ_max_fin.lt_top).ne)
      have h2 : IntegrableOn (fun z ↦ η z) Ω (bedfordTaylorMeasure Ω u_max) :=
        integrable_cc_of_finite_on_compacts hΩ hbt_max.2.1 η (hη_ts.trans fun _ h ↦ h.1)
      rw [hS_eq]
      refine setIntegral_mono_on h1 h2 hΩ.measurableSet fun z _ ↦ ?_
      by_cases hzS : z ∈ S_m m
      · have h1_eq : η z = 1 := interior_subset (hη_one (hS_sub_K' hzS))
        rw [Set.indicator_of_mem hzS, h1_eq]
      · rw [Set.indicator_of_notMem hzS]
        exact (hη_range (mem_range_self z)).1
    have hv_int_le : ∫ z in Ω, η z ∂(bedfordTaylorMeasure Ω v) ≤
        (bedfordTaylorMeasure Ω v).real (U_m m) := by
      have hU_sub_Ω : U_m m ⊆ Ω := fun _ h ↦ h.1
      have hU_eq : (bedfordTaylorMeasure Ω v).real (U_m m) =
          ∫ z in Ω, (U_m m).indicator (fun _ ↦ (1 : ℝ)) z ∂(bedfordTaylorMeasure Ω v) := by
        rw [setIntegral_indicator (hU_open m).measurableSet, inter_eq_right.mpr hU_sub_Ω,
          setIntegral_const, smul_eq_mul, mul_one]
      have h1 : IntegrableOn (fun z ↦ η z) Ω (bedfordTaylorMeasure Ω v) :=
        integrable_cc_of_finite_on_compacts hΩ hbt_v.2.1 η (hη_ts.trans fun _ h ↦ h.1)
      have h2 : IntegrableOn ((U_m m).indicator (fun _ ↦ (1 : ℝ))) Ω
          (bedfordTaylorMeasure Ω v) := by
        rw [integrableOn_indicator_iff (hU_open m).measurableSet.nullMeasurableSet,
          inter_eq_left.mpr hU_sub_Ω]
        exact integrableOn_const (hs := ((measure_mono (hU_sub_K₀ m)).trans_lt
          hμ_v_fin.lt_top).ne)
      rw [hU_eq]
      refine setIntegral_mono_on h1 h2 hΩ.measurableSet fun z _ ↦ ?_
      by_cases hzU : z ∈ U_m m
      · rw [Set.indicator_of_mem hzU]
        exact (hη_range (mem_range_self z)).2
      · rw [Set.indicator_of_notMem hzU]
        have hz_not_ts : z ∉ tsupport (η : EuclideanSpace ℂ (Fin n) → ℝ) := fun h ↦ hzU (hη_ts h)
        exact (image_eq_zero_of_notMem_tsupport hz_not_ts).le
    have hu₁_S_eq : (bedfordTaylorMeasure Ω u₁).real (S_m m) =
        (bedfordTaylorMeasure Ω u_max).real (S_m m) := by
      have hres := congrArg (fun M : Measure (EuclideanSpace ℂ (Fin n)) ↦ M.real (S_m m)) hloc_eq
      simpa only [Measure.real_def, Measure.restrict_apply (hS_open m).measurableSet,
        inter_eq_left.mpr (hS_sub_strict)] using hres.symm
    have hvu_U_le : (bedfordTaylorMeasure Ω v).real (U_m m) ≤
        (bedfordTaylorMeasure Ω u).real (U_m m) := by
      have hle := Measure.le_iff'.mp hmeas (U_m m)
      rw [Measure.restrict_apply (hU_open m).measurableSet,
        Measure.restrict_apply (hU_open m).measurableSet,
        inter_eq_left.mpr (show U_m m ⊆ Ω from fun _ h ↦ h.1)] at hle
      exact ENNReal.toReal_mono ((measure_mono (hU_sub_K₀ m)).trans_lt hμ_u_fin.lt_top).ne hle
    have hadd_le : (bedfordTaylorMeasure Ω u).real (S_m m) +
        (2 : ℝ) ^ n * ε ^ n * volume.real (S_m m) ≤
        (bedfordTaylorMeasure Ω u₁).real (S_m m) := by
      have hS_sub_Ω : S_m m ⊆ Ω := fun _ h ↦ h.1
      have hle := Measure.le_iff'.mp hu₁_ge_u (S_m m)
      simp only [add_apply, Measure.restrict_apply (hS_open m).measurableSet,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inter_eq_left.mpr hS_sub_Ω] at hle
      have hS_u₁_fin : bedfordTaylorMeasure Ω u₁ (S_m m) ≠ ⊤ :=
        ((measure_mono ((hS_sub_U m).trans (hU_sub_K₀ m))).trans_lt hμ_u₁_fin.lt_top).ne
      have hle_real := ENNReal.toReal_mono hS_u₁_fin hle
      have hS_u_fin : bedfordTaylorMeasure Ω u (S_m m) ≠ ⊤ :=
        ((measure_mono ((hS_sub_U m).trans (hU_sub_K₀ m))).trans_lt hμ_u_fin.lt_top).ne
      have hS_vol_fin : volume (S_m m) ≠ ⊤ :=
        ((measure_mono ((hS_sub_Ω.trans subset_closure).trans hcl_sub_ball)).trans_lt
          isBounded_ball.measure_lt_top).ne
      rw [ENNReal.toReal_add hS_u_fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_vol_fin),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle_real
      simpa only [Measure.real_def, mul_assoc] using hle_real
    have hvol_B₀_le : volume.real B₀ ≤ volume.real (S_m m) :=
      measureReal_mono (hB₀_sub_S m)
        ((measure_mono (((show S_m m ⊆ Ω from fun _ h ↦ h.1).trans subset_closure).trans
          hcl_sub_ball)).trans_lt isBounded_ball.measure_lt_top).ne
    have hU_split : (bedfordTaylorMeasure Ω u).real (U_m m) =
        (bedfordTaylorMeasure Ω u).real (S_m m) + (bedfordTaylorMeasure Ω u).real (A_m m) := by
      have hdisj : Disjoint (S_m m) (A_m m) := disjoint_sdiff_self_right
      have hunion : S_m m ∪ A_m m = U_m m := union_sdiff_cancel (hS_sub_U m)
      rw [← hunion]
      exact measureReal_union hdisj ((hU_open m).measurableSet.diff (hS_open m).measurableSet)
        ((measure_mono ((hS_sub_U m).trans (hU_sub_K₀ m))).trans_lt hμ_u_fin.lt_top).ne
        ((measure_mono (sdiff_subset.trans (hU_sub_K₀ m))).trans_lt hμ_u_fin.lt_top).ne
    have hmain_le : (bedfordTaylorMeasure Ω u).real (S_m m) + c_gap ≤
        (bedfordTaylorMeasure Ω u).real (S_m m) + (bedfordTaylorMeasure Ω u).real (A_m m) := by
      have hc : c_gap ≤ (2 : ℝ) ^ n * ε ^ n * volume.real (S_m m) :=
        mul_le_mul_of_nonneg_left hvol_B₀_le (by positivity)
      linarith [hadd_le, hu₁_S_eq, hS_max_le, heq_cut, hv_int_le, hvu_U_le, hU_split]
    linarith
  have hA_disj : Pairwise (Disjoint on A_m) := by
    intro j k hjk
    wlog hlt_jk : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt_jk) hjk.symm)).symm
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro z hzj hzk
    have h1 : τ j / 2 < u₁ z - v z := by linarith [hzj.1.2]
    have h2 : u₁ z - v z ≤ τ k := by
      by_contra hgt; push Not at hgt
      exact hzk.2 ⟨hzj.1.1, hgt⟩
    have hpow : (3 : ℝ) ^ (j + 1) ≤ (3 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hlt_jk
    have hτ_le : τ k ≤ τ j / 3 := by
      have hpow' : (3 : ℝ) ^ j * 3 ≤ (3 : ℝ) ^ k := by simpa [pow_succ] using hpow
      have hden_pos : 0 < 2 * (3 : ℝ) ^ j * 3 := by positivity
      have hmul : 2 * (3 : ℝ) ^ j * 3 ≤ 2 * (3 : ℝ) ^ k := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow' (by norm_num)
      rw [show τ j / 3 = δ₀ / (2 * (3 : ℝ) ^ j * 3) by dsimp only [τ]; rw [div_div]]
      exact div_le_div_of_nonneg_left hδ₀.le hden_pos hmul
    linarith [hτ_pos j]
  have hA_meas : ∀ m, MeasurableSet (A_m m) := fun m ↦
    (hU_open m).measurableSet.diff (hS_open m).measurableSet
  obtain ⟨N, hN⟩ := exists_nat_gt ((bedfordTaylorMeasure Ω u).real K₀ / c_gap)
  have hfin_range : (N : ℝ) * c_gap ≤
      (bedfordTaylorMeasure Ω u).real (⋃ m ∈ Finset.range N, A_m m) := by
    calc (N : ℝ) * c_gap
        = ∑ _m ∈ Finset.range N, c_gap := by simp [nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range N, (bedfordTaylorMeasure Ω u).real (A_m m) :=
          Finset.sum_le_sum fun m _ ↦ hA_step m
      _ = (bedfordTaylorMeasure Ω u).real (⋃ m ∈ Finset.range N, A_m m) := by
          rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij)
            (fun m _ ↦ hA_meas m) (fun m _ ↦
              ((measure_mono (sdiff_subset.trans (hU_sub_K₀ m))).trans_lt
                (hbt_u.2.1 K₀ hK₀_comp hK₀_sub)).ne)]
  have hsub_K₀ : (⋃ m ∈ Finset.range N, A_m m) ⊆ K₀ :=
    iUnion₂_subset fun m _ ↦ sdiff_subset.trans (hU_sub_K₀ m)
  have hle_K₀ : (bedfordTaylorMeasure Ω u).real (⋃ m ∈ Finset.range N, A_m m) ≤
      (bedfordTaylorMeasure Ω u).real K₀ :=
    measureReal_mono hsub_K₀ (hbt_u.2.1 K₀ hK₀_comp hK₀_sub).ne
  have hbad : (bedfordTaylorMeasure Ω u).real K₀ < (N : ℝ) * c_gap :=
    (div_lt_iff₀ hc_gap_pos).mp hN
  linarith

end ComparisonPrinciple

end Complex
