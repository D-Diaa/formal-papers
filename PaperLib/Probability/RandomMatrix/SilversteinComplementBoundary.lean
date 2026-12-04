module

public import PaperLib.Probability.RandomMatrix.SilversteinComplement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Behavior and Sharpness for Silverstein Complementary Intervals

This module establishes the sharp boundary repair of the Silverstein–Choi parametrization on the
frontier of the companion Marchenko–Pastur spectral support and provides an explicit non-atomic
compactly supported probability measure demonstrating that the finite-limit hypothesis cannot be
dropped.

## Main declarations

- `ProbabilityTheory.silversteinChoi_frontier_of_hasFiniteLimit`: if a point `x_star` lies on the
  frontier of `(generalizedCompanionMPMeasure φ ν).support` and is approached from an adjacent
  complementary open interval along which the companion real resolvent converges to a finite limit
  `s_star ∉ silversteinRealSingularitySet ν`, then `silversteinRealZ φ ν s_star = x_star` and
  `silversteinRealZDeriv φ ν s_star = 0`.
- `ProbabilityTheory.silversteinChoi_boundary_counterexample`: for the normalized beta density
  `3 (t - 1) ^ 2` on `[1, 2]` and `φ = 1 / 10`, the boundary point `3 / 4 ≠ 0` lies in
  `frontier (generalizedCompanionMPMeasure (1 / 10) ν_ex).support`, yet no
  `s ∉ silversteinRealSingularitySet ν_ex` satisfies `silversteinRealZ (1 / 10) ν_ex s = 3 / 4`
  (and in particular none has `silversteinRealZDeriv (1 / 10) ν_ex s = 0`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

section BoundaryTheory

/-- **Sharp boundary repair for Silverstein–Choi intervals**: if
`x_star ∈ frontier (generalizedCompanionMPMeasure φ ν).support` is approached from an adjacent
complementary open interval `(a, x_star)` or `(x_star, b)` along which the companion real
resolvent converges to `s_star ∉ silversteinRealSingularitySet ν`, then
`silversteinRealZ φ ν s_star = x_star` and `silversteinRealZDeriv φ ν s_star = 0`. -/
theorem silversteinChoi_frontier_of_hasFiniteLimit {φ : ℝ} (hφ : 0 < φ) {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {x_star s_star : ℝ}
    (hx_fr : x_star ∈ frontier (generalizedCompanionMPMeasure φ ν).support)
    (hs_not : s_star ∉ silversteinRealSingularitySet ν)
    (hside :
      (∃ a < x_star, Ioo a x_star ⊆ (generalizedCompanionMPMeasure φ ν).supportᶜ ∧
        Tendsto (fun x : ℝ ↦ ∫ t : ℝ, (t - x)⁻¹ ∂(generalizedCompanionMPMeasure φ ν))
          (𝓝[<] x_star) (𝓝 s_star)) ∨
      (∃ b : ℝ, x_star < b ∧ Ioo x_star b ⊆ (generalizedCompanionMPMeasure φ ν).supportᶜ ∧
        Tendsto (fun x : ℝ ↦ ∫ t : ℝ, (t - x)⁻¹ ∂(generalizedCompanionMPMeasure φ ν))
          (𝓝[>] x_star) (𝓝 s_star))) :
    silversteinRealZ φ ν s_star = x_star ∧ silversteinRealZDeriv φ ν s_star = 0 := by
  have := hν.isProbabilityMeasure
  have := isProbabilityMeasure_generalizedCompanionMPMeasure hφ.le hν
  set μt := generalizedCompanionMPMeasure φ ν
  let m : ℝ → ℝ := fun x ↦ ∫ t : ℝ, (t - x)⁻¹ ∂μt
  have hZ_cont : ContinuousAt (silversteinRealZ φ ν) s_star :=
    (hasDerivAt_silversteinRealZ (φ := φ) hs_not).continuousAt
  have hZd_cont : ContinuousAt (silversteinRealZDeriv φ ν) s_star :=
    continuousAt_silversteinRealZDeriv (φ := φ) hs_not
  have heq : ∀ x : ℝ, x ∉ μt.support →
      silversteinRealZ φ ν (m x) = x ∧ 0 < silversteinRealZDeriv φ ν (m x) := fun x hx ↦
    ⟨(silversteinChoi_mem_compl_support hφ hν hx).2.1,
      (silversteinChoi_mem_compl_support hφ hν hx).2.2⟩
  have hz_and_nonneg :
      silversteinRealZ φ ν s_star = x_star ∧ 0 ≤ silversteinRealZDeriv φ ν s_star := by
    rcases hside with ⟨a, hax, hsub, hlim⟩ | ⟨b, hxb, hsub, hlim⟩
    · have hIoo_mem : Ioo a x_star ∈ 𝓝[<] x_star := Ioo_mem_nhdsLT hax
      have hZx : Tendsto (fun x ↦ silversteinRealZ φ ν (m x)) (𝓝[<] x_star) (𝓝 x_star) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
          (eventually_of_mem hIoo_mem fun x hx ↦ (heq x (hsub hx)).1.symm)
      have hZs := hZ_cont.tendsto.comp hlim
      have hderiv_nonneg : 0 ≤ silversteinRealZDeriv φ ν s_star :=
        ge_of_tendsto (hZd_cont.tendsto.comp hlim)
          (eventually_of_mem hIoo_mem fun x hx ↦ (heq x (hsub hx)).2.le)
      exact ⟨tendsto_nhds_unique hZs hZx, hderiv_nonneg⟩
    · have hIoo_mem : Ioo x_star b ∈ 𝓝[>] x_star := Ioo_mem_nhdsGT hxb
      have hZx : Tendsto (fun x ↦ silversteinRealZ φ ν (m x)) (𝓝[>] x_star) (𝓝 x_star) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
          (eventually_of_mem hIoo_mem fun x hx ↦ (heq x (hsub hx)).1.symm)
      have hZs := hZ_cont.tendsto.comp hlim
      have hderiv_nonneg : 0 ≤ silversteinRealZDeriv φ ν s_star :=
        ge_of_tendsto (hZd_cont.tendsto.comp hlim)
          (eventually_of_mem hIoo_mem fun x hx ↦ (heq x (hsub hx)).2.le)
      exact ⟨tendsto_nhds_unique hZs hZx, hderiv_nonneg⟩
  refine ⟨hz_and_nonneg.1, le_antisymm ?_ hz_and_nonneg.2⟩
  by_contra hnot
  push Not at hnot
  have hnot_supp := (silversteinChoi_compl_support_of_deriv_pos hφ hν hs_not hnot).1
  rw [hz_and_nonneg.1] at hnot_supp
  exact hnot_supp ((Measure.isClosed_support (μ := μt)).closure_eq ▸ hx_fr.1)

private noncomputable def exampleNu : Measure ℝ :=
  (volume.restrict (Icc (1 : ℝ) 2)).withDensity (fun t ↦ ENNReal.ofReal (3 * (t - 1) ^ 2))

private theorem exampleNu_apply_eq (U : Set ℝ) (hU : MeasurableSet U) :
    exampleNu U = ∫⁻ t in U ∩ Icc (1 : ℝ) 2, ENNReal.ofReal (3 * (t - 1) ^ 2) ∂volume := by
  dsimp only [exampleNu]
  rw [withDensity_apply _ hU, Measure.restrict_restrict hU]

private theorem isProbabilityMeasure_exampleNu : IsProbabilityMeasure exampleNu := by
  refine ⟨?_⟩
  rw [exampleNu_apply_eq univ MeasurableSet.univ, univ_inter]
  have hint : IntegrableOn (fun t : ℝ ↦ 3 * (t - 1) ^ 2) (Icc (1 : ℝ) 2) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hval : ∫ t in (1 : ℝ)..2, 3 * (t - 1) ^ 2 = 1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (t - 1) ^ 3) (f' := fun t : ℝ ↦ 3 * (t - 1) ^ 2) (a := 1) (b := 2)
      (fun t _ ↦ by
        have hd := ((hasDerivAt_id t).sub_const (1 : ℝ)).pow 3
        refine hd.congr_deriv ?_
        simp only [id_eq, Nat.cast_ofNat]; ring)
      (Continuous.intervalIntegrable (by fun_prop) 1 2)
    rw [hftc]; norm_num
  rw [hval, ENNReal.ofReal_one]

private theorem support_exampleNu : exampleNu.support = Icc (1 : ℝ) 2 := by
  have := isProbabilityMeasure_exampleNu
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hnot
    have hzero : exampleNu (Icc (1 : ℝ) 2)ᶜ = 0 := by
      rw [exampleNu_apply_eq _ (measurableSet_Icc.compl), compl_inter_self, setLIntegral_empty]
    exact ((Measure.mem_support_iff_forall x).mp hx _
      (isClosed_Icc.isOpen_compl.mem_nhds hnot)).ne' hzero
  · rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
    let a : ℝ := max 1 (x - δ / 2)
    let b : ℝ := min 2 (x + δ / 2)
    have hab : a < b := by
      dsimp only [a, b]
      refine max_lt (lt_min (by norm_num) (by linarith [hx.1]))
        (lt_min (by linarith [hx.2]) (by linarith))
    let c : ℝ := (a + b) / 2
    have hac : a < c := by dsimp only [c]; linarith
    have hcb : c < b := by dsimp only [c]; linarith
    have hsub_U : Ioo c b ⊆ U := fun t ht ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have ha1 : x - δ / 2 ≤ a := le_max_right _ _
      have hb2 : b ≤ x + δ / 2 := min_le_right _ _
      constructor <;> linarith [ht.1, ht.2]
    have hsub_Icc : Ioo c b ⊆ Icc (1 : ℝ) 2 := fun t ht ↦
      ⟨(le_max_left _ _).trans (hac.trans ht.1).le,
        ht.2.le.trans (min_le_left _ _)⟩
    have hc1 : 0 < 3 * (c - 1) ^ 2 := by
      have : 1 < c := (le_max_left 1 (x - δ / 2)).trans_lt hac
      positivity
    have hpos_cb : 0 < exampleNu (Ioo c b) := by
      rw [exampleNu_apply_eq _ measurableSet_Ioo, inter_eq_left.mpr hsub_Icc]
      have hlow : ENNReal.ofReal (3 * (c - 1) ^ 2) * volume (Ioo c b) ≤
          ∫⁻ t in Ioo c b, ENNReal.ofReal (3 * (t - 1) ^ 2) ∂volume := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ c - 1 := by linarith [(le_max_left 1 (x - δ / 2) : (1 : ℝ) ≤ a), hac]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ h1 (by linarith [ht.1]) 2) (by norm_num)
      refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc1).ne' ?_) hlow
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcb)).ne'
    exact hpos_cb.trans_le (measure_mono hsub_U)

private theorem isCompactNonnegProbMeasure_exampleNu :
    IsCompactNonnegProbMeasure exampleNu :=
  let hsub : exampleNu.support ⊆ Icc (0 : ℝ) 2 :=
    support_exampleNu.symm ▸ Icc_subset_Icc_left (by norm_num)
  isCompactNonnegProbMeasure_iff.mpr ⟨isProbabilityMeasure_exampleNu,
    isCompact_Icc.of_isClosed_subset Measure.isClosed_support hsub,
    (support_exampleNu ▸ Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1)).trans
      Icc_subset_Ici_self⟩

private theorem integral_exampleNu_eq (f : ℝ → ℝ) :
    ∫ t : ℝ, f t ∂exampleNu = ∫ t in Ioo (1 : ℝ) 2, f t * (3 * (t - 1) ^ 2) := by
  dsimp only [exampleNu]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← setIntegral_congr_set Ioo_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (sq_nonneg _)), smul_eq_mul, mul_comm]

private theorem exampleNu_notMem_sing_of_lt_neg_one {u : ℝ} (hu : u < -1) :
    u ∉ silversteinRealSingularitySet exampleNu := by
  rw [notMem_silversteinRealSingularitySet_iff, support_exampleNu]
  refine ⟨by linarith, fun hmem ↦ ?_⟩
  have h1 : 1 ≤ -u⁻¹ := hmem.1
  have hu_neg_pos : 0 < -u := by linarith
  have hmul : (-u) * (-u⁻¹) = 1 := by field_simp [show u ≠ 0 by linarith]
  nlinarith

private theorem exampleNu_realZDeriv_pos_of_lt_neg_one {u : ℝ} (hu : u < -1) :
    0 < silversteinRealZDeriv (1 / 10) exampleNu u := by
  rw [silversteinRealZDeriv_apply, integral_exampleNu_eq]
  have hint_sq : IntegrableOn (fun t : ℝ ↦ (t / (1 + t * u)) ^ 2 * (3 * (t - 1) ^ 2))
      (Ioo (1 : ℝ) 2) volume := by
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioo_subset_Icc_self
    refine ContinuousOn.mul ((continuousOn_id.div (by fun_prop) fun t ht ↦ ?_).pow 2)
      (by fun_prop)
    have : 1 + t * u < 0 := by nlinarith [ht.1]
    exact this.ne
  have hint_bd : IntegrableOn (fun t : ℝ ↦ u⁻¹ ^ 2 * (3 * t ^ 2)) (Ioo (1 : ℝ) 2) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hle_pt : ∀ t ∈ Ioo (1 : ℝ) 2,
      (t / (1 + t * u)) ^ 2 * (3 * (t - 1) ^ 2) ≤ u⁻¹ ^ 2 * (3 * t ^ 2) := fun t ht ↦ by
    have h1tu : 1 + t * u < 0 := by nlinarith [ht.1]
    have hu0 : u ≠ 0 := by linarith
    have hden : 0 < -(1 + t * u) := neg_pos.mpr h1tu
    have hnum : t - 1 ≤ -(1 + t * u) / (-u) := by
      have hu_pos : 0 < -u := by linarith
      rw [le_div_iff₀ hu_pos]
      nlinarith [ht.1]
    have hratio : ((t - 1) / (-(1 + t * u) / (-u))) ^ 2 ≤ 1 := by
      have hden_pos : 0 < -(1 + t * u) / (-u) := div_pos hden (by linarith)
      rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg (by linarith [ht.1]) hden_pos.le)]
      exact (div_le_one hden_pos).mpr hnum
    have heq : (t / (1 + t * u)) ^ 2 * (3 * (t - 1) ^ 2) =
        u⁻¹ ^ 2 * (3 * t ^ 2) * ((t - 1) / (-(1 + t * u) / (-u))) ^ 2 := by
      field_simp [hu0, h1tu.ne]
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) hratio
  have hmono := setIntegral_mono_on hint_sq hint_bd measurableSet_Ioo hle_pt
  have hval : ∫ t in Ioo (1 : ℝ) 2, u⁻¹ ^ 2 * (3 * t ^ 2) = 7 * u⁻¹ ^ 2 := by
    rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ 3) (f' := fun t : ℝ ↦ 3 * t ^ 2) (a := 1) (b := 2)
      (fun t _ ↦ (hasDerivAt_pow 3 t).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 1 2)
    rw [hftc]; ring
  rw [hval] at hmono
  have hu_sq : 0 < u⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero (by linarith))
  nlinarith

private theorem exampleNu_integral_tendsto_neg_five_halves :
    Tendsto (fun u : ℝ ↦ ∫ t : ℝ, t / (1 + t * u) ∂exampleNu) (𝓝[<] (-1)) (𝓝 (-5 / 2)) := by
  have hbase : ∫ t in Ioo (1 : ℝ) 2, -(3 * t * (t - 1)) = -5 / 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -(t ^ 3 - (3 / 2 : ℝ) * t ^ 2))
      (f' := fun t : ℝ ↦ -(3 * t * (t - 1))) (a := 1) (b := 2)
      (fun t _ ↦ (((hasDerivAt_pow 3 t).sub
        (((hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ)))).neg).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 1 2)
    rw [hftc]; norm_num
  have hbound : ∀ u : ℝ, u < -1 →
      -5 / 2 ≤ ∫ t : ℝ, t / (1 + t * u) ∂exampleNu ∧
        ∫ t : ℝ, t / (1 + t * u) ∂exampleNu ≤ -5 / 2 + 12 * (-1 - u) := fun u hu ↦ by
    rw [integral_exampleNu_eq]
    have hint_u : IntegrableOn (fun t : ℝ ↦ t / (1 + t * u) * (3 * (t - 1) ^ 2))
        (Ioo (1 : ℝ) 2) volume := by
      refine IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioo_subset_Icc_self
      refine ContinuousOn.mul (continuousOn_id.div (by fun_prop) fun t ht ↦ ?_) (by fun_prop)
      have : 1 + t * u < 0 := by nlinarith [ht.1]
      exact this.ne
    have hint_lim : IntegrableOn (fun t : ℝ ↦ -(3 * t * (t - 1))) (Ioo (1 : ℝ) 2) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_hi : IntegrableOn (fun t : ℝ ↦ -(3 * t * (t - 1)) + 12 * (-1 - u))
        (Ioo (1 : ℝ) 2) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpt : ∀ t ∈ Ioo (1 : ℝ) 2,
        -(3 * t * (t - 1)) ≤ t / (1 + t * u) * (3 * (t - 1) ^ 2) ∧
          t / (1 + t * u) * (3 * (t - 1) ^ 2) ≤ -(3 * t * (t - 1)) + 12 * (-1 - u) :=
        fun t ht ↦ by
      have h1tu : 1 + t * u < 0 := by nlinarith [ht.1]
      have hdiff : t / (1 + t * u) * (3 * (t - 1) ^ 2) - (-(3 * t * (t - 1))) =
          3 * t ^ 2 * (-1 - u) * (t - 1) / (-(1 + t * u)) := by
        field_simp [h1tu.ne]; ring
      have hden_pos : 0 < -(1 + t * u) := neg_pos.mpr h1tu
      have hnum_nn : 0 ≤ 3 * t ^ 2 * (-1 - u) * (t - 1) := by
        have ht0 : 0 ≤ t := by linarith [ht.1]
        have hu1 : 0 ≤ -1 - u := by linarith
        have ht1 : 0 ≤ t - 1 := by linarith [ht.1]
        positivity
      have hratio : (t - 1) / (-(1 + t * u)) ≤ 1 := (div_le_one hden_pos).mpr (by nlinarith [ht.1])
      have h3t2 : 3 * t ^ 2 ≤ 12 := by nlinarith [ht.1, ht.2]
      have hle_top : 3 * t ^ 2 * (-1 - u) * (t - 1) / (-(1 + t * u)) ≤ 12 * (-1 - u) := by
        rw [show 3 * t ^ 2 * (-1 - u) * (t - 1) / (-(1 + t * u)) =
          (3 * t ^ 2 * (-1 - u)) * ((t - 1) / (-(1 + t * u))) by ring]
        calc (3 * t ^ 2 * (-1 - u)) * ((t - 1) / (-(1 + t * u)))
            ≤ (3 * t ^ 2 * (-1 - u)) * 1 :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = 3 * t ^ 2 * (-1 - u) := mul_one _
          _ ≤ 12 * (-1 - u) := mul_le_mul_of_nonneg_right h3t2 (by linarith)
      exact ⟨by linarith [div_nonneg hnum_nn hden_pos.le], by linarith⟩
    refine ⟨?_, ?_⟩
    · calc -5 / 2 = ∫ t in Ioo (1 : ℝ) 2, -(3 * t * (t - 1)) := hbase.symm
        _ ≤ _ := setIntegral_mono_on hint_lim hint_u measurableSet_Ioo fun t ht ↦ (hpt t ht).1
    · have hhi : ∫ t in Ioo (1 : ℝ) 2, -(3 * t * (t - 1)) + 12 * (-1 - u) =
          -5 / 2 + 12 * (-1 - u) := by
        rw [integral_add hint_lim ((integrableOn_const_iff).mpr (Or.inr (by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))), hbase, setIntegral_const,
          measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
        norm_num
      calc _ ≤ ∫ t in Ioo (1 : ℝ) 2, -(3 * t * (t - 1)) + 12 * (-1 - u) :=
            setIntegral_mono_on hint_u hint_hi measurableSet_Ioo fun t ht ↦ (hpt t ht).2
        _ = -5 / 2 + 12 * (-1 - u) := hhi
  have h_hi_tend : Tendsto (fun u : ℝ ↦ (-5 / 2 : ℝ) + 12 * (-1 - u)) (𝓝[<] (-1)) (𝓝 (-5 / 2)) :=
    by
      have h0 : Tendsto (fun u : ℝ ↦ (-5 / 2 : ℝ) + 12 * (-1 - u)) (𝓝 (-1 : ℝ))
          (𝓝 ((-5 / 2 : ℝ) + 12 * (-1 - (-1)))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id))
      rw [show (-5 / 2 : ℝ) + 12 * (-1 - (-1)) = -5 / 2 by norm_num] at h0
      exact h0.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_hi_tend
    (eventually_of_mem self_mem_nhdsWithin fun u (hu : u < -1) ↦ (hbound u hu).1)
    (eventually_of_mem self_mem_nhdsWithin fun u (hu : u < -1) ↦ (hbound u hu).2)

private theorem exampleNu_realZ_tendsto_three_fourths :
    Tendsto (silversteinRealZ (1 / 10) exampleNu) (𝓝[<] (-1)) (𝓝 (3 / 4)) := by
  have hinv : Tendsto (fun u : ℝ ↦ -u⁻¹) (𝓝[<] (-1)) (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun u : ℝ ↦ -u⁻¹) (𝓝 (-1 : ℝ)) (𝓝 (-(-1 : ℝ)⁻¹)) :=
      ((continuousAt_id.inv₀ (by norm_num : (-1 : ℝ) ≠ 0)).neg).tendsto
    rw [neg_inv, neg_neg, inv_one] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hadd := hinv.add
    ((tendsto_const_nhds (x := (1 / 10 : ℝ))).mul exampleNu_integral_tendsto_neg_five_halves)
  rw [show (1 : ℝ) + (1 / 10 : ℝ) * (-5 / 2) = 3 / 4 by norm_num] at hadd
  exact hadd.congr'
    (Eventually.of_forall fun u ↦ (silversteinRealZ_apply (1 / 10) exampleNu u).symm)

private theorem exampleNu_realZ_ne_three_fourths {s : ℝ}
    (hs : s ∉ silversteinRealSingularitySet exampleNu) :
    silversteinRealZ (1 / 10) exampleNu s ≠ 3 / 4 := by
  have := isProbabilityMeasure_exampleNu
  have hsupp := support_exampleNu
  obtain ⟨hs0, hs_supp⟩ := notMem_silversteinRealSingularitySet_iff.mp hs
  rw [hsupp] at hs_supp
  rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
  · by_cases hlt : -s⁻¹ < 1
    · have hs_lt : s < -1 := by
        have hmul : (-s) * (-s⁻¹) = 1 := by field_simp [hs0]
        nlinarith
      have hderiv_pos : ∀ u ∈ Iio (-1 : ℝ), 0 < silversteinRealZDeriv (1 / 10) exampleNu u :=
        fun u hu ↦ exampleNu_realZDeriv_pos_of_lt_neg_one hu
      have hcont : ContinuousOn (silversteinRealZ (1 / 10) exampleNu) (Iio (-1)) := fun u hu ↦
        (hasDerivAt_silversteinRealZ (exampleNu_notMem_sing_of_lt_neg_one hu)).continuousAt
          |>.continuousWithinAt
      have hmono : StrictMonoOn (silversteinRealZ (1 / 10) exampleNu) (Iio (-1)) :=
        strictMonoOn_of_deriv_pos (convex_Iio _) hcont fun u hu ↦ by
          have hu' : u < -1 := interior_subset hu
          rw [(hasDerivAt_silversteinRealZ (exampleNu_notMem_sing_of_lt_neg_one hu')).deriv]
          exact hderiv_pos u hu'
      let u : ℝ := (s - 1) / 2
      have hu_lt : u < -1 := by dsimp only [u]; linarith
      have hsu : s < u := by dsimp only [u]; linarith
      have hzu_lt : silversteinRealZ (1 / 10) exampleNu s <
          silversteinRealZ (1 / 10) exampleNu u := hmono hs_lt hu_lt hsu
      have hzu_le : silversteinRealZ (1 / 10) exampleNu u ≤ 3 / 4 :=
        ge_of_tendsto exampleNu_realZ_tendsto_three_fourths
          (eventually_of_mem (Ioo_mem_nhdsLT hu_lt) fun v hv ↦ (hmono hu_lt hv.2 hv.1).le)
      linarith
    · push Not at hlt
      have h2lt : 2 < -s⁻¹ := by
        rcases lt_or_ge 2 (-s⁻¹) with h | h
        · exact h
        · exact False.elim (hs_supp ⟨hlt, h⟩)
      rw [silversteinRealZ_apply, integral_exampleNu_eq]
      have hint_nn : 0 ≤ ∫ t in Ioo (1 : ℝ) 2, t / (1 + t * s) * (3 * (t - 1) ^ 2) := by
        refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
        have h1ts : 0 < 1 + t * s := by
          have hmul : (-s) * (-s⁻¹) = 1 := by field_simp [hs0]
          have hsneg_pos : 0 < -s := neg_pos.mpr hs_neg
          nlinarith [ht.1, ht.2]
        exact mul_nonneg (div_nonneg (by linarith [ht.1]) h1ts.le) (by positivity)
      linarith
  · rw [silversteinRealZ_apply, integral_exampleNu_eq]
    have hint_le : ∫ t in Ioo (1 : ℝ) 2, t / (1 + t * s) * (3 * (t - 1) ^ 2) ≤ s⁻¹ := by
      have hint_l : IntegrableOn (fun t : ℝ ↦ t / (1 + t * s) * (3 * (t - 1) ^ 2))
          (Ioo (1 : ℝ) 2) volume := by
        refine IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioo_subset_Icc_self
        refine ContinuousOn.mul (continuousOn_id.div (by fun_prop) fun t ht ↦ ?_) (by fun_prop)
        have : 0 < 1 + t * s := by nlinarith [ht.1]
        exact this.ne'
      have hint_r : IntegrableOn (fun t : ℝ ↦ s⁻¹ * (3 * (t - 1) ^ 2)) (Ioo (1 : ℝ) 2) volume :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hmono := setIntegral_mono_on hint_l hint_r measurableSet_Ioo fun t ht ↦ by
        have ht0 : 0 ≤ t := by linarith [ht.1]
        have h1ts : 0 < 1 + t * s := by nlinarith
        have hts : t / (1 + t * s) ≤ s⁻¹ :=
          (div_le_iff₀ h1ts).mpr (by nlinarith [mul_inv_cancel₀ hs_pos.ne'])
        exact mul_le_mul_of_nonneg_right hts (by positivity)
      have hr : ∫ t in Ioo (1 : ℝ) 2, s⁻¹ * (3 * (t - 1) ^ 2) = s⁻¹ := by
        rw [← integral_exampleNu_eq (fun _ ↦ s⁻¹), integral_const, probReal_univ, one_smul]
      exact hr ▸ hmono
    linarith [inv_pos.mpr hs_pos]

/-- **Sharpness counterexample for Silverstein–Choi boundary parametrization**: for the compactly
supported non-atomic beta probability measure `ν_ex` with density `3 (t - 1) ^ 2` on `[1, 2]` and
`φ = 1 / 10`, the boundary point `3 / 4 ≠ 0` lies in
`frontier (generalizedCompanionMPMeasure (1 / 10) ν_ex).support`, yet there exists no
`s ∉ silversteinRealSingularitySet ν_ex` satisfying `silversteinRealZ (1 / 10) ν_ex s = 3 / 4`
(and hence none satisfying `silversteinRealZDeriv (1 / 10) ν_ex s = 0`). -/
theorem silversteinChoi_boundary_counterexample :
    let ν_ex : Measure ℝ :=
      (volume.restrict (Icc (1 : ℝ) 2)).withDensity (fun t ↦ ENNReal.ofReal (3 * (t - 1) ^ 2))
    IsCompactNonnegProbMeasure ν_ex ∧
      (3 / 4 : ℝ) ∈ frontier (generalizedCompanionMPMeasure (1 / 10) ν_ex).support ∧
      (3 / 4 : ℝ) ≠ 0 ∧
      ¬ ∃ s : ℝ, s ∉ silversteinRealSingularitySet ν_ex ∧
        silversteinRealZ (1 / 10) ν_ex s = 3 / 4 ∧
        silversteinRealZDeriv (1 / 10) ν_ex s = 0 := by
  change IsCompactNonnegProbMeasure exampleNu ∧
    (3 / 4 : ℝ) ∈ frontier (generalizedCompanionMPMeasure (1 / 10) exampleNu).support ∧
    (3 / 4 : ℝ) ≠ 0 ∧
    ¬ ∃ s : ℝ, s ∉ silversteinRealSingularitySet exampleNu ∧
      silversteinRealZ (1 / 10) exampleNu s = 3 / 4 ∧
      silversteinRealZDeriv (1 / 10) exampleNu s = 0
  have hν := isCompactNonnegProbMeasure_exampleNu
  have hφ : (0 : ℝ) < 1 / 10 := by norm_num
  set μt := generalizedCompanionMPMeasure (1 / 10) exampleNu
  have hno_s : ∀ s : ℝ, s ∉ silversteinRealSingularitySet exampleNu →
      silversteinRealZ (1 / 10) exampleNu s ≠ 3 / 4 :=
    fun _ hs ↦ exampleNu_realZ_ne_three_fourths hs
  have hsupp : (3 / 4 : ℝ) ∈ μt.support := by
    by_contra hnot
    obtain ⟨hs, hzeq, _⟩ := silversteinChoi_mem_compl_support hφ hν hnot
    exact hno_s _ hs hzeq
  have hnot_int : (3 / 4 : ℝ) ∉ interior μt.support := by
    intro hint
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hev : ∀ᶠ u : ℝ in 𝓝[<] (-1),
        u < -1 ∧ silversteinRealZ (1 / 10) exampleNu u ∈ Metric.ball (3 / 4 : ℝ) δ :=
      (eventually_of_mem self_mem_nhdsWithin fun _ h ↦ h).and
        (exampleNu_realZ_tendsto_three_fourths.eventually (Metric.ball_mem_nhds _ hδ_pos))
    obtain ⟨u, hu_lt, hu_ball⟩ := hev.exists
    have hcomp := (silversteinChoi_compl_support_of_deriv_pos hφ hν
      (exampleNu_notMem_sing_of_lt_neg_one hu_lt)
      (exampleNu_realZDeriv_pos_of_lt_neg_one hu_lt)).1
    exact hcomp (hball hu_ball)
  refine ⟨hν, ⟨subset_closure hsupp, hnot_int⟩, by norm_num, ?_⟩
  rintro ⟨s, hs, hzeq, _⟩
  exact hno_s s hs hzeq

end BoundaryTheory

end ProbabilityTheory
