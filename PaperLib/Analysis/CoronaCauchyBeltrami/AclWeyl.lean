module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback
public import PaperLib.Analysis.CoronaCauchyBeltrami.SobolevArea
import PaperLib.Analysis.CoronaCauchyBeltrami.BeurlingNorm
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous

/-!
# ACL Gluing, `W^{1,2}_loc` Energy Bounds, and Weyl Holomorphicity

This module collects the planar Sobolev, ACL-gluing, and distributional holomorphicity lemmas
needed to pass from compactly supported Beltrami homeomorphisms to arbitrary global `L^∞`
Beltrami coefficients:

1. Null-set preservation under `C¹` injective planar maps and complex inversion `z ↦ z⁻¹`.
2. Local `L²` gradient integrability (`LocallyIntegrableOn (‖fderiv ℝ F ·‖ ^ 2)`) for
   continuous injective planar maps satisfying the a.e. quasiconformal dilatation bound.
3. Patching `IsACLOn` across a circle `sphere 0 r` from `IsACLOn (ball 0 r)` and
   `IsACLOn (closedBall 0 r)ᶜ`.
4. Weyl's holomorphicity lemma for continuous `IsACLOn Set.univ` + `W^{1,2}_loc` planar maps
   satisfying `planarWirtingerDerivBar w = 0` almost everywhere on an open set `U`.
-/

open scoped ComplexConjugate ContDiff Distributions ENNReal NNReal Topology
open Bornology Filter MeasureTheory Metric Set TopologicalSpace

namespace Complex

@[expose] public section

/-! ### Part 1: Null-set preservation and local `L²` gradient energy -/

/-- A `C¹` injective map on an open set `U ⊆ ℂ` maps planar Lebesgue-null subsets of `U` to
planar Lebesgue-null sets. -/
theorem volume_image_eq_zero_of_contDiffOn_injOn {U N : Set ℂ} {φ : ℂ → ℂ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) (hinj : Set.InjOn φ U)
    (hNU : N ⊆ U) (hN : volume N = 0) :
    volume (φ '' N) = 0 := by
  set N' : Set ℂ := toMeasurable volume N ∩ U
  have hN'_meas : MeasurableSet N' :=
    (measurableSet_toMeasurable volume N).inter hU.measurableSet
  have hN'_vol : volume N' = 0 :=
    measure_mono_null inter_subset_left (by rwa [measure_toMeasurable])
  have hN_sub : N ⊆ N' := subset_inter (subset_toMeasurable volume N) hNU
  have hfd : ∀ z ∈ N', HasFDerivWithinAt φ (fderiv ℝ φ z) N' z := fun z hz ↦
    (((hφ.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hz.2)).hasFDerivAt).hasFDerivWithinAt
  have hJac := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure ℂ))
    hN'_meas hfd (hinj.mono inter_subset_right) (fun _ ↦ (1 : ℝ≥0∞))
  simp only [lintegral_one, Measure.restrict_apply_univ, mul_one] at hJac
  have hvol' : volume (φ '' N') = 0 := by
    rw [hJac, Measure.restrict_eq_zero.2 hN'_vol, lintegral_zero_measure]
  exact measure_mono_null (image_mono hN_sub) hvol'

/-- Complex inversion `z ↦ z⁻¹` pulls back planar Lebesgue-null sets to planar Lebesgue-null
sets. -/
theorem volume_preimage_inv_eq_zero {N : Set ℂ} (hN : volume N = 0) :
    volume ((fun z : ℂ ↦ z⁻¹) ⁻¹' N) = 0 := by
  have hsub : (fun z : ℂ ↦ z⁻¹) ⁻¹' N ⊆
      {(0 : ℂ)} ∪ (fun z : ℂ ↦ z⁻¹) '' (N \ {(0 : ℂ)}) := by
    intro z hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · exact Or.inr ⟨z⁻¹, ⟨hz, inv_ne_zero hz0⟩, inv_inv z⟩
  have hU : IsOpen ({(0 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hcd : ContDiffOn ℝ 1 (fun z : ℂ ↦ z⁻¹) {(0 : ℂ)}ᶜ :=
    (contDiffOn_inv (𝕜 := ℂ) (n := (1 : ℕ∞))).restrict_scalars ℝ
  have hinj : Set.InjOn (fun z : ℂ ↦ z⁻¹) {(0 : ℂ)}ᶜ :=
    fun _ _ _ _ h ↦ inv_injective h
  have himg : volume ((fun z : ℂ ↦ z⁻¹) '' (N \ {(0 : ℂ)})) = 0 :=
    volume_image_eq_zero_of_contDiffOn_injOn hU hcd hinj (fun _ hz ↦ hz.2)
      (measure_mono_null sdiff_subset hN)
  exact measure_mono_null hsub (measure_union_null (measure_singleton 0) himg)

/-- A continuous injective planar map satisfying the a.e. `k`-Beltrami dilatation inequality
(`0 ≤ k < 1`) with nonnegative a.e. Jacobian has locally square-integrable differential
`‖fderiv ℝ F ·‖ ^ 2`. -/
theorem locallyIntegrableOn_norm_fderiv_sq_of_quasiconformal_ae
    {k : ℝ} {F : ℂ → ℂ} (hk : IsBeltramiCoeff k)
    (hF_cont : Continuous F) (hF_inj : Function.Injective F)
    (hF_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ F z)
    (hF_J : ∀ᵐ z : ℂ ∂volume, 0 ≤ complexJacobian F z)
    (hF_dil : ∀ᵐ z : ℂ ∂volume,
      ‖planarWirtingerDerivBar F z‖ ≤ k * ‖planarWirtingerDeriv F z‖) :
    LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ F z‖ ^ 2) Set.univ volume := by
  have hk0 : 0 ≤ k := hk.nonneg
  have hk1 : k < 1 := hk.lt_one
  have hK_nn : 0 ≤ maximalDilatation k := by
    rw [maximalDilatation_def]; exact div_nonneg (by linarith) (by linarith)
  have hpt : ∀ᵐ z : ℂ ∂volume,
      ‖fderiv ℝ F z‖ ^ 2 ≤ maximalDilatation k * complexJacobian F z := by
    filter_upwards [hF_dil] with z hdil
    have hfd_eq : fderiv ℝ F z =
        mrWirtCLM (planarWirtingerDeriv F z) (planarWirtingerDerivBar F z) :=
      beurling_fderiv_wirt F z
    have hnorm : ‖fderiv ℝ F z‖ ≤ (1 + k) * ‖planarWirtingerDeriv F z‖ := by
      rw [hfd_eq]
      exact (mr_norm_wirtCLM_le _ _).trans (by linarith)
    have hnorm_sq : ‖fderiv ℝ F z‖ ^ 2 ≤
        (1 + k) ^ 2 * ‖planarWirtingerDeriv F z‖ ^ 2 := by
      have h1 : ‖fderiv ℝ F z‖ ^ 2 ≤ ((1 + k) * ‖planarWirtingerDeriv F z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      simpa [mul_pow] using h1
    have hJ_lb : (1 - k ^ 2) * ‖planarWirtingerDeriv F z‖ ^ 2 ≤ complexJacobian F z := by
      rw [complexJacobian_apply]
      have hbar_sq : ‖planarWirtingerDerivBar F z‖ ^ 2 ≤
          k ^ 2 * ‖planarWirtingerDeriv F z‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hdil 2
        simpa [mul_pow] using h1
      linarith
    have hcoeff : (1 + k) ^ 2 = maximalDilatation k * (1 - k ^ 2) := by
      rw [maximalDilatation_def]
      have hne : (1 - k : ℝ) ≠ 0 := by linarith
      field_simp [hne]; ring
    calc ‖fderiv ℝ F z‖ ^ 2
        ≤ (1 + k) ^ 2 * ‖planarWirtingerDeriv F z‖ ^ 2 := hnorm_sq
      _ = maximalDilatation k * ((1 - k ^ 2) * ‖planarWirtingerDeriv F z‖ ^ 2) := by
          rw [hcoeff]; ring
      _ ≤ maximalDilatation k * complexJacobian F z :=
          mul_le_mul_of_nonneg_left hJ_lb hK_nn
  set bad : Set ℂ := {z : ℂ | ¬ (DifferentiableAt ℝ F z ∧ 0 ≤ complexJacobian F z)}
  have hbad_vol : volume bad = 0 := by
    rw [← ae_iff]
    exact hF_diff.and hF_J
  set E₀ : Set ℂ := (toMeasurable volume bad)ᶜ
  have hE₀_meas : MeasurableSet E₀ := (measurableSet_toMeasurable volume bad).compl
  have hE₀_compl : volume E₀ᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]; exact hbad_vol
  have hE₀_prop : ∀ z ∈ E₀, DifferentiableAt ℝ F z ∧ 0 ≤ complexJacobian F z := by
    intro z hz
    by_contra hnot
    exact hz (subset_toMeasurable volume bad hnot)
  rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖fderiv ℝ F z‖ ^ 2)
      (volume.restrict K) :=
    ((measurable_fderiv ℝ F).norm.pow_const 2).aestronglyMeasurable.restrict
  refine ⟨hmeas, ?_⟩
  set s : Set ℂ := K ∩ E₀
  have hs_meas : MeasurableSet s := hK.measurableSet.inter hE₀_meas
  have hJac := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure ℂ))
    hs_meas (fun z hz ↦ (hE₀_prop z hz.2).1.hasFDerivAt.hasFDerivWithinAt)
    hF_inj.injOn (fun _ ↦ (1 : ℝ≥0∞))
  simp only [lintegral_one, Measure.restrict_apply_univ, mul_one] at hJac
  have hJ_int_lt : ∫⁻ z in K, ENNReal.ofReal (complexJacobian F z) ∂volume < ⊤ := by
    have hset_ae : (K : Set ℂ) =ᵐ[volume] s := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun z hz ↦ ?_) hE₀_compl,
        measure_mono_null (fun z hz ↦ absurd hz.1.1 hz.2) measure_empty⟩
      exact fun hE ↦ hz.2 ⟨hz.1, hE⟩
    rw [setLIntegral_congr hset_ae]
    have hcongr : ∫⁻ z in s, ENNReal.ofReal (complexJacobian F z) ∂volume =
        ∫⁻ z in s, ENNReal.ofReal |(fderiv ℝ F z).det| ∂volume := by
      refine setLIntegral_congr_fun hs_meas fun z hz ↦ ?_
      rw [mr_det_fderiv_eq_cJac F z,
        abs_of_nonneg (hE₀_prop z hz.2).2]
    rw [hcongr, ← hJac]
    exact lt_of_le_of_lt (measure_mono (image_mono inter_subset_left))
      (hK.image hF_cont).measure_lt_top
  have hle : ∫⁻ z in K, ‖‖fderiv ℝ F z‖ ^ 2‖ₑ ∂volume ≤
      ENNReal.ofReal (maximalDilatation k) *
        ∫⁻ z in K, ENNReal.ofReal (complexJacobian F z) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hpt, ae_restrict_of_ae hF_J] with z hptz hJz
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
      ← ENNReal.ofReal_mul hK_nn]
    exact ENNReal.ofReal_le_ofReal hptz
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ_int_lt)

/-! ### Part 2: Patching `IsACLOn` across a circle `sphere 0 r` -/

/-- One-dimensional ACL patching across the at most two points where `t ^ 2 + y ^ 2 = r ^ 2`:
if `g : ℝ → ℂ` is continuous, `g'` is interval-integrable on `[a, b]`, and the FTC holds on
every compact subinterval `[c', d']` strictly inside an open subinterval avoiding
`t ^ 2 + y ^ 2 = r ^ 2`, then `g` is absolutely continuous on `[a, b]`. -/
private theorem absolutelyContinuousOnInterval_of_avoiding_sphere
    {a b r y : ℝ} (hab : a ≤ b) {g g' : ℝ → ℂ}
    (hg_cont : Continuous g)
    (hg'_int : IntervalIntegrable g' volume a b)
    (hftc_open : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b →
      (∀ t ∈ Ioo c d, t ^ 2 + y ^ 2 ≠ r ^ 2) →
      ∀ c' d' : ℝ, c < c' → c' ≤ d' → d' < d →
        g d' - g c' = ∫ t in c'..d', g' t) :
    AbsolutelyContinuousOnInterval g a b := by
  have hprim_cont : ContinuousOn (fun x : ℝ ↦ ∫ t in a..x, g' t) (Icc a b) := by
    have hint_Icc : IntegrableOn g' (Icc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hg'_int
    have h1 : ContinuousOn (fun x : ℝ ↦ ∫ t in Ioc a x, g' t ∂volume) (Icc a b) :=
      intervalIntegral.continuousOn_primitive hint_Icc
    exact h1.congr fun x hx ↦ intervalIntegral.integral_of_le hx.1
  have hftc_closed : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
      (∀ t ∈ Ioo c d, t ^ 2 + y ^ 2 ≠ r ^ 2) →
      g d - g c = ∫ t in c..d, g' t := by
    intro c d hac hcd hdb havoid
    rcases eq_or_lt_of_le hcd with rfl | hlt
    · simp
    let cₙ : ℕ → ℝ := fun n ↦ c + (d - c) / ((n : ℝ) + 3)
    let dₙ : ℕ → ℝ := fun n ↦ d - (d - c) / ((n : ℝ) + 3)
    have hstep_pos : ∀ n : ℕ, 0 < (d - c) / ((n : ℝ) + 3) := fun n ↦
      div_pos (sub_pos.2 hlt) (by positivity)
    have hstep_lt : ∀ n : ℕ, 2 * ((d - c) / ((n : ℝ) + 3)) < d - c := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have h2 : (2 : ℝ) < (n : ℝ) + 3 := by linarith
      calc 2 * ((d - c) / ((n : ℝ) + 3))
          = (d - c) * (2 / ((n : ℝ) + 3)) := by ring
        _ < (d - c) * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).2 h2) (sub_pos.2 hlt)
        _ = d - c := mul_one _
    have hc_lt : ∀ n : ℕ, c < cₙ n := fun n ↦ by dsimp [cₙ]; linarith [hstep_pos n]
    have hcd_lt : ∀ n : ℕ, cₙ n < dₙ n := fun n ↦ by
      dsimp [cₙ, dₙ]; linarith [hstep_lt n]
    have hd_lt : ∀ n : ℕ, dₙ n < d := fun n ↦ by dsimp [dₙ]; linarith [hstep_pos n]
    have hstep_zero : Tendsto (fun n : ℕ ↦ (d - c) / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ (d - c) * ((1 : ℝ) / (((n + 2 : ℕ) : ℝ) + 1)))
          atTop (𝓝 0) := by
        simpa using (h1.comp (tendsto_add_atTop_nat 2)).const_mul (d - c)
      refine h2.congr fun n ↦ ?_
      push_cast; ring
    have hcₙ_tend : Tendsto cₙ atTop (𝓝 c) := by
      simpa [cₙ] using (tendsto_const_nhds (x := c)).add hstep_zero
    have hdₙ_tend : Tendsto dₙ atTop (𝓝 d) := by
      simpa [dₙ] using (tendsto_const_nhds (x := d)).sub hstep_zero
    have hlhs_tend : Tendsto (fun n ↦ g (dₙ n) - g (cₙ n)) atTop (𝓝 (g d - g c)) :=
      (hg_cont.continuousAt.tendsto.comp hdₙ_tend).sub
        (hg_cont.continuousAt.tendsto.comp hcₙ_tend)
    have hsub_eq : ∀ n : ℕ, ∫ t in cₙ n..dₙ n, g' t =
        (∫ t in a..dₙ n, g' t) - (∫ t in a..cₙ n, g' t) := fun n ↦ by
      have hi1 : IntervalIntegrable g' volume a (cₙ n) :=
        hg'_int.mono_set (by
          rw [uIcc_of_le hab, uIcc_of_le (hac.trans (hc_lt n).le)]
          exact Icc_subset_Icc_right ((hcd_lt n).le.trans ((hd_lt n).le.trans hdb)))
      have hi2 : IntervalIntegrable g' volume (cₙ n) (dₙ n) :=
        hg'_int.mono_set (by
          rw [uIcc_of_le hab, uIcc_of_le (hcd_lt n).le]
          exact Icc_subset_Icc (hac.trans (hc_lt n).le) ((hd_lt n).le.trans hdb))
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      linear_combination hadd
    have hsub_lim : ∫ t in c..d, g' t =
        (∫ t in a..d, g' t) - (∫ t in a..c, g' t) := by
      have hi1 : IntervalIntegrable g' volume a c :=
        hg'_int.mono_set (by
          rw [uIcc_of_le hab, uIcc_of_le hac]; exact Icc_subset_Icc_right (hcd.trans hdb))
      have hi2 : IntervalIntegrable g' volume c d :=
        hg'_int.mono_set (by
          rw [uIcc_of_le hab, uIcc_of_le hcd]; exact Icc_subset_Icc hac hdb)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      linear_combination hadd
    have hcₙ_nhds : Tendsto cₙ atTop (𝓝[Icc a b] c) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcₙ_tend
        (Eventually.of_forall fun n ↦
          ⟨hac.trans (hc_lt n).le, (hcd_lt n).le.trans ((hd_lt n).le.trans hdb)⟩)
    have hdₙ_nhds : Tendsto dₙ atTop (𝓝[Icc a b] d) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdₙ_tend
        (Eventually.of_forall fun n ↦
          ⟨hac.trans ((hc_lt n).le.trans (hcd_lt n).le), (hd_lt n).le.trans hdb⟩)
    have hrhs_tend : Tendsto (fun n ↦ ∫ t in cₙ n..dₙ n, g' t) atTop
        (𝓝 (∫ t in c..d, g' t)) := by
      simp_rw [hsub_eq, hsub_lim]
      exact ((hprim_cont d ⟨hac.trans hcd, hdb⟩).tendsto.comp hdₙ_nhds).sub
        ((hprim_cont c ⟨hac, hcd.trans hdb⟩).tendsto.comp hcₙ_nhds)
    exact tendsto_nhds_unique hlhs_tend
      (hrhs_tend.congr fun n ↦ (hftc_open c d hac hlt hdb havoid (cₙ n) (dₙ n)
        (hc_lt n) (hcd_lt n).le (hd_lt n)).symm)
  refine absolutelyContinuousOnInterval_of_eq_add_intervalIntegral hab hg'_int fun t ht ↦ ?_
  let ρ : ℝ := Real.sqrt (r ^ 2 - y ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hroot : ∀ x : ℝ, x ^ 2 + y ^ 2 = r ^ 2 → x = -ρ ∨ x = ρ := by
    intro x hx
    have hsq : x ^ 2 = ρ ^ 2 := by
      have hnn : 0 ≤ r ^ 2 - y ^ 2 := by nlinarith [sq_nonneg x]
      rw [Real.sq_sqrt hnn]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1
  let p₁ : ℝ := min (max a (-ρ)) t
  let p₂ : ℝ := min (max a ρ) t
  have ha_p1 : a ≤ p₁ := le_min (le_max_left _ _) ht.1
  have hp1_p2 : p₁ ≤ p₂ := min_le_min_right t (max_le_max_left a (by linarith))
  have hp2_t : p₂ ≤ t := min_le_right _ _
  have havoid1 : ∀ x ∈ Ioo a p₁, x ^ 2 + y ^ 2 ≠ r ^ 2 := by
    intro x hx heq
    have hx_lt_max : x < max a (-ρ) := hx.2.trans_le (min_le_left _ _)
    have hx_lt_neg : x < -ρ := by
      rcases le_or_gt a (-ρ) with h | h
      · rwa [max_eq_right h] at hx_lt_max
      · rw [max_eq_left h.le] at hx_lt_max; linarith [hx.1]
    rcases hroot x heq with h | h <;> linarith
  have havoid2 : ∀ x ∈ Ioo p₁ p₂, x ^ 2 + y ^ 2 ≠ r ^ 2 := by
    intro x hx heq
    have hp1_lt_t : p₁ < t := hx.1.trans (hx.2.trans_le hp2_t)
    have hp1_eq : p₁ = max a (-ρ) := by
      rcases le_or_gt (max a (-ρ)) t with h | h
      · exact min_eq_left h
      · have : p₁ = t := min_eq_right h.le
        linarith
    have hneg_lt_x : -ρ < x := (le_max_right a (-ρ)).trans_lt (hp1_eq ▸ hx.1)
    have hx_lt_max : x < max a ρ := hx.2.trans_le (min_le_left _ _)
    have hx_lt_pos : x < ρ := by
      rcases le_or_gt a ρ with h | h
      · rwa [max_eq_right h] at hx_lt_max
      · rw [max_eq_left h.le] at hx_lt_max; linarith [ha_p1.trans_lt hx.1]
    rcases hroot x heq with h | h <;> linarith
  have havoid3 : ∀ x ∈ Ioo p₂ t, x ^ 2 + y ^ 2 ≠ r ^ 2 := by
    intro x hx heq
    have hp2_lt_t : p₂ < t := hx.1.trans hx.2
    have hp2_eq : p₂ = max a ρ := by
      rcases le_or_gt (max a ρ) t with h | h
      · exact min_eq_left h
      · have : p₂ = t := min_eq_right h.le
        linarith
    have hpos_lt_x : ρ < x := (le_max_right a ρ).trans_lt (hp2_eq ▸ hx.1)
    rcases hroot x heq with h | h <;> linarith
  have h1 := hftc_closed a p₁ le_rfl ha_p1 (hp1_p2.trans (hp2_t.trans ht.2)) havoid1
  have h2 := hftc_closed p₁ p₂ ha_p1 hp1_p2 (hp2_t.trans ht.2) havoid2
  have h3 := hftc_closed p₂ t (ha_p1.trans hp1_p2) hp2_t ht.2 havoid3
  have hi1 : IntervalIntegrable g' volume a p₁ :=
    hg'_int.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le ha_p1]
      exact Icc_subset_Icc_right (hp1_p2.trans (hp2_t.trans ht.2)))
  have hi2 : IntervalIntegrable g' volume p₁ p₂ :=
    hg'_int.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hp1_p2]
      exact Icc_subset_Icc ha_p1 (hp2_t.trans ht.2))
  have hi3 : IntervalIntegrable g' volume p₂ t :=
    hg'_int.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hp2_t]
      exact Icc_subset_Icc (ha_p1.trans hp1_p2) ht.2)
  have hadd12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hi12 : IntervalIntegrable g' volume a p₂ :=
    hg'_int.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (ha_p1.trans hp1_p2)]
      exact Icc_subset_Icc_right (hp2_t.trans ht.2))
  have hadd123 := intervalIntegral.integral_add_adjacent_intervals hi12 hi3
  linear_combination h1 + h2 + h3 + hadd12 + hadd123

/-- Any compact horizontal segment `[c', d'] × {y}` disjoint from `sphere 0 r` (`r > 0`) is
enclosed in a rational closed axis-parallel rectangle lying inside `ball 0 r` or
`(closedBall 0 r)ᶜ`. -/
private theorem exists_rat_rect_horiz_of_avoid_sphere {c' d' y r : ℝ} (hr : 0 < r)
    (hcd : c' ≤ d') (havoid : ∀ x ∈ Icc c' d', x ^ 2 + y ^ 2 ≠ r ^ 2) :
    ∃ q₁ q₂ s₁ s₂ : ℚ,
      (q₁ : ℝ) ≤ c' ∧ d' ≤ (q₂ : ℝ) ∧ (s₁ : ℝ) ≤ y ∧ y ≤ (s₂ : ℝ) ∧
      (closedComplexRect q₁ q₂ s₁ s₂ ⊆ ball (0 : ℂ) r ∨
        closedComplexRect q₁ q₂ s₁ s₂ ⊆ (closedBall (0 : ℂ) r)ᶜ) := by
  let φ : ℝ → ℝ := fun x ↦ x ^ 2 + y ^ 2
  have hφ_cont : Continuous φ := (continuous_pow 2).add continuous_const
  have hne : (Icc c' d').Nonempty := ⟨c', left_mem_Icc.2 hcd⟩
  have hside : (∀ x ∈ Icc c' d', φ x < r ^ 2) ∨ (∀ x ∈ Icc c' d', r ^ 2 < φ x) := by
    by_cases h0 : φ c' < r ^ 2
    · refine Or.inl fun x hx ↦ ?_
      by_contra hge
      push Not at hge
      have hlt_gt : r ^ 2 < φ x := lt_of_le_of_ne hge (havoid x hx).symm
      obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hx.1 hφ_cont.continuousOn
        ⟨h0.le, hlt_gt.le⟩
      exact havoid t ⟨ht.1, ht.2.trans hx.2⟩ hteq
    · push Not at h0
      have h0' : r ^ 2 < φ c' := lt_of_le_of_ne h0 (havoid c' (left_mem_Icc.2 hcd)).symm
      refine Or.inr fun x hx ↦ ?_
      by_contra hle
      push Not at hle
      have hlt : φ x < r ^ 2 := lt_of_le_of_ne hle (havoid x hx)
      obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' hx.1 hφ_cont.continuousOn
        ⟨hlt.le, h0'.le⟩
      exact havoid t ⟨ht.1, ht.2.trans hx.2⟩ hteq
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rcases hside with h_in | h_out
  · obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hφ_cont.continuousOn
    have hm_lt : φ xm < r ^ 2 := h_in xm hxm
    let M : ℝ := Real.sqrt (φ xm)
    have hM_lt : M < r := by
      have h1 : M ^ 2 < r ^ 2 := by
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hm_lt
      nlinarith [Real.sqrt_nonneg (φ xm)]
    let ε : ℝ := (r - M) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨q₁, hq1_l, hq1_r⟩ := exists_rat_btwn (show c' - ε < c' by linarith)
    obtain ⟨q₂, hq2_l, hq2_r⟩ := exists_rat_btwn (show d' < d' + ε by linarith)
    obtain ⟨s₁, hs1_l, hs1_r⟩ := exists_rat_btwn (show y - ε < y by linarith)
    obtain ⟨s₂, hs2_l, hs2_r⟩ := exists_rat_btwn (show y < y + ε by linarith)
    refine ⟨q₁, q₂, s₁, s₂, hq1_r.le, hq2_l.le, hs1_r.le, hs2_l.le,
      Or.inl fun z hz ↦ ?_⟩
    rw [mem_ball_zero_iff]
    let x0 : ℝ := min (max z.re c') d'
    have hx0_mem : x0 ∈ Icc c' d' := ⟨le_min (le_max_right _ _) hcd, min_le_right _ _⟩
    have hx_dist : |z.re - x0| ≤ ε := by
      have hzre := hz.1
      rw [abs_le]
      rcases le_or_gt z.re c' with h1 | h1
      · have hx0 : x0 = c' := by dsimp [x0]; rw [max_eq_right h1, min_eq_left hcd]
        rw [hx0]; constructor <;> linarith [hzre.1]
      · rcases le_or_gt z.re d' with h2 | h2
        · have hx0 : x0 = z.re := by dsimp [x0]; rw [max_eq_left h1.le, min_eq_left h2]
          rw [hx0]; constructor <;> linarith
        · have hx0 : x0 = d' := by dsimp [x0]; rw [max_eq_left h1.le, min_eq_right h2.le]
          rw [hx0]; constructor <;> linarith [hzre.2]
    have hy_dist : |z.im - y| ≤ ε := by
      rw [abs_le]; constructor <;> linarith [hz.2.1, hz.2.2]
    let w : ℂ := (x0 : ℂ) + (y : ℂ) * I
    have hw_le : ‖w‖ ≤ M := by
      have hsq : ‖w‖ ^ 2 ≤ M ^ 2 := by
        rw [hnorm_sq, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        simpa [w, φ] using hmax hx0_mem
      nlinarith [norm_nonneg w, Real.sqrt_nonneg (φ xm)]
    have hzw : ‖z - w‖ ≤ 2 * ε := by
      have hsq : ‖z - w‖ ^ 2 ≤ (2 * ε) ^ 2 := by
        rw [hnorm_sq]
        have hre : (z - w).re = z.re - x0 := by simp [w]
        have him : (z - w).im = z.im - y := by simp [w]
        rw [hre, him]
        have h1 : (z.re - x0) ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx_dist 2
        have h2 : (z.im - y) ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy_dist 2
        nlinarith
      nlinarith [norm_nonneg (z - w)]
    calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 2 * ε + M := add_le_add hzw hw_le
      _ < r := by dsimp [ε]; linarith
  · obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn hne hφ_cont.continuousOn
    have hm_gt : r ^ 2 < φ xm := h_out xm hxm
    let m : ℝ := Real.sqrt (φ xm)
    have hr_lt_m : r < m := by
      have h1 : r ^ 2 < m ^ 2 := by
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hm_gt
      nlinarith [Real.sqrt_nonneg (φ xm)]
    let ε : ℝ := (m - r) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨q₁, hq1_l, hq1_r⟩ := exists_rat_btwn (show c' - ε < c' by linarith)
    obtain ⟨q₂, hq2_l, hq2_r⟩ := exists_rat_btwn (show d' < d' + ε by linarith)
    obtain ⟨s₁, hs1_l, hs1_r⟩ := exists_rat_btwn (show y - ε < y by linarith)
    obtain ⟨s₂, hs2_l, hs2_r⟩ := exists_rat_btwn (show y < y + ε by linarith)
    refine ⟨q₁, q₂, s₁, s₂, hq1_r.le, hq2_l.le, hs1_r.le, hs2_l.le,
      Or.inr fun z hz ↦ ?_⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    let x0 : ℝ := min (max z.re c') d'
    have hx0_mem : x0 ∈ Icc c' d' := ⟨le_min (le_max_right _ _) hcd, min_le_right _ _⟩
    have hx_dist : |z.re - x0| ≤ ε := by
      have hzre := hz.1
      rw [abs_le]
      rcases le_or_gt z.re c' with h1 | h1
      · have hx0 : x0 = c' := by dsimp [x0]; rw [max_eq_right h1, min_eq_left hcd]
        rw [hx0]; constructor <;> linarith [hzre.1]
      · rcases le_or_gt z.re d' with h2 | h2
        · have hx0 : x0 = z.re := by dsimp [x0]; rw [max_eq_left h1.le, min_eq_left h2]
          rw [hx0]; constructor <;> linarith
        · have hx0 : x0 = d' := by dsimp [x0]; rw [max_eq_left h1.le, min_eq_right h2.le]
          rw [hx0]; constructor <;> linarith [hzre.2]
    have hy_dist : |z.im - y| ≤ ε := by
      rw [abs_le]; constructor <;> linarith [hz.2.1, hz.2.2]
    let w : ℂ := (x0 : ℂ) + (y : ℂ) * I
    have hw_ge : m ≤ ‖w‖ := by
      have hsq : m ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [hnorm_sq, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        simpa [w, φ] using hmin hx0_mem
      nlinarith [norm_nonneg w, Real.sqrt_nonneg (φ xm)]
    have hzw : ‖w - z‖ ≤ 2 * ε := by
      have hsq : ‖w - z‖ ^ 2 ≤ (2 * ε) ^ 2 := by
        rw [hnorm_sq]
        have hre : (w - z).re = -(z.re - x0) := by simp [w]
        have him : (w - z).im = -(z.im - y) := by simp [w]
        rw [hre, him, neg_sq, neg_sq]
        have h1 : (z.re - x0) ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx_dist 2
        have h2 : (z.im - y) ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy_dist 2
        nlinarith
      nlinarith [norm_nonneg (w - z)]
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
    dsimp [ε] at hzw; linarith

/-- Patching `IsACLOn` across a circle `sphere 0 r`: if `F` is continuous on `ℂ`, ACL inside
`ball 0 r` and outside `closedBall 0 r`, has locally `L²` gradient, and is `ℝ`-differentiable
almost everywhere, then `F` is ACL on all of `ℂ`. -/
theorem isACLOn_univ_of_ball_and_compl_closedBall
    {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ}
    (hF_cont : Continuous F)
    (hacl_in : IsACLOn (ball (0 : ℂ) r) F)
    (hacl_out : IsACLOn (closedBall (0 : ℂ) r)ᶜ F)
    (hloc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ F z‖ ^ 2) Set.univ volume)
    (hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ F z) :
    IsACLOn Set.univ F := by
  let P_in (q : ℚ × ℚ × ℚ × ℚ) : Prop :=
    (q.1 : ℝ) ≤ q.2.1 ∧ (q.2.2.1 : ℝ) ≤ q.2.2.2 ∧
      closedComplexRect q.1 q.2.1 q.2.2.1 q.2.2.2 ⊆ ball (0 : ℂ) r
  let P_out (q : ℚ × ℚ × ℚ × ℚ) : Prop :=
    (q.1 : ℝ) ≤ q.2.1 ∧ (q.2.2.1 : ℝ) ≤ q.2.2.2 ∧
      closedComplexRect q.1 q.2.1 q.2.2.1 q.2.2.2 ⊆ (closedBall (0 : ℂ) r)ᶜ
  have hgood_y : ∀ᵐ y : ℝ ∂volume, ∀ q : ℚ × ℚ × ℚ × ℚ,
      (P_in q ∨ P_out q) → y ∈ Icc (q.2.2.1 : ℝ) (q.2.2.2 : ℝ) →
      AbsolutelyContinuousOnInterval
        (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) q.1 q.2.1 := by
    rw [ae_all_iff]
    intro q
    by_cases hq : P_in q ∨ P_out q
    · have hq_ac : ∀ᵐ y : ℝ ∂volume.restrict (Icc (q.2.2.1 : ℝ) (q.2.2.2 : ℝ)),
          AbsolutelyContinuousOnInterval
            (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) q.1 q.2.1 := by
        rcases hq with h | h
        · exact (hacl_in q.1 q.2.1 q.2.2.1 q.2.2.2 h.1 h.2.1 h.2.2).1
        · exact (hacl_out q.1 q.2.1 q.2.2.1 q.2.2.2 h.1 h.2.1 h.2.2).1
      rw [ae_restrict_iff' measurableSet_Icc] at hq_ac
      filter_upwards [hq_ac] with y hy _ hyIcc using hy hyIcc
    · exact Eventually.of_forall fun _ h ↦ absurd h hq
  have hgood_x : ∀ᵐ x : ℝ ∂volume, ∀ q : ℚ × ℚ × ℚ × ℚ,
      (P_in q ∨ P_out q) → x ∈ Icc (q.1 : ℝ) (q.2.1 : ℝ) →
      AbsolutelyContinuousOnInterval
        (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) q.2.2.1 q.2.2.2 := by
    rw [ae_all_iff]
    intro q
    by_cases hq : P_in q ∨ P_out q
    · have hq_ac : ∀ᵐ x : ℝ ∂volume.restrict (Icc (q.1 : ℝ) (q.2.1 : ℝ)),
          AbsolutelyContinuousOnInterval
            (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) q.2.2.1 q.2.2.2 := by
        rcases hq with h | h
        · exact (hacl_in q.1 q.2.1 q.2.2.1 q.2.2.2 h.1 h.2.1 h.2.2).2
        · exact (hacl_out q.1 q.2.1 q.2.2.1 q.2.2.2 h.1 h.2.1 h.2.2).2
      rw [ae_restrict_iff' measurableSet_Icc] at hq_ac
      filter_upwards [hq_ac] with x hx _ hxIcc using hx hxIcc
    · exact Eventually.of_forall fun _ h ↦ absurd h hq
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ _
  set R : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
  have hR_comp : IsCompact R := isCompact_closedComplexRect a₁ b₁ a₂ b₂
  have hD_intR : IntegrableOn (fderiv ℝ F) R volume := by
    have hsq_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ F z‖ ^ 2) R volume :=
      (locallyIntegrableOn_univ.1 hloc).integrableOn_isCompact hR_comp
    have hfin : IsFiniteMeasure (volume.restrict R) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hR_comp.measure_lt_top⟩
    refine ((integrable_const (1 : ℝ)).add hsq_int).mono'
      (measurable_fderiv ℝ F).aestronglyMeasurable.restrict
      (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖fderiv ℝ F z‖ - 1)]
  have hmp_R : MeasurePreserving Complex.measurableEquivRealProd.symm
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)))
      (volume.restrict R) := by
    have hpre :
        Complex.measurableEquivRealProd.symm ⁻¹' R = Icc a₁ b₁ ×ˢ Icc a₂ b₂ := by
      ext ⟨x, y⟩; rfl
    rw [Measure.prod_restrict, ← hpre]
    exact Complex.volume_preserving_equiv_real_prod.symm.restrict_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding R
  have hsymm_eq : ∀ x y : ℝ,
      Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * I :=
    fun x y ↦ Complex.ext (by simp) (by simp)
  have hD_prod : Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ F ((p.1 : ℂ) + (p.2 : ℂ) * I))
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    have h1 := hmp_R.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding |>.2 hD_intR
    exact h1.congr (Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [hsymm_eq])
  have hdiff_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Icc a₁ b₁)).prod
      (volume.restrict (Icc a₂ b₂))),
      DifferentiableAt ℝ F ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    have h1 := hmp_R.quasiMeasurePreserving.ae (ae_restrict_of_ae hdiff)
    filter_upwards [h1] with ⟨x, y⟩ hxy
    simpa [hsymm_eq] using hxy
  constructor
  · -- Horizontal slices
    have hD_y := hD_prod.prod_left_ae
    have hdiff_y : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
        ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
          DifferentiableAt ℝ F ((x : ℂ) + (y : ℂ) * I) := by
      have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdiff_prod
      exact Measure.ae_ae_of_ae_prod hswap
    filter_upwards [hD_y, hdiff_y, ae_restrict_of_ae hgood_y] with y hDy hdiffy hgy
    let g : ℝ → ℂ := fun x ↦ F ((x : ℂ) + (y : ℂ) * I)
    let g' : ℝ → ℂ := fun x ↦ fderiv ℝ F ((x : ℂ) + (y : ℂ) * I) 1
    have hg_cont : Continuous g :=
      hF_cont.comp (Complex.continuous_ofReal.add continuous_const)
    have hg'_int : IntervalIntegrable g' volume a₁ b₁ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha₁]
      exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp hDy
    refine absolutelyContinuousOnInterval_of_avoiding_sphere
      (r := r) (y := y) ha₁ hg_cont hg'_int ?_
    intro c d hac hcd hdb havoid c' d' hc' hcd' hd'
    have havoid' : ∀ x ∈ Icc c' d', x ^ 2 + y ^ 2 ≠ r ^ 2 := fun x hx ↦
      havoid x ⟨hc'.trans_le hx.1, hx.2.trans_lt hd'⟩
    obtain ⟨q₁, q₂, s₁, s₂, hq1, hq2, hs1, hs2, hsub⟩ :=
      exists_rat_rect_horiz_of_avoid_sphere hr hcd' havoid'
    have hq_le : (q₁ : ℝ) ≤ (q₂ : ℝ) := hq1.trans (hcd'.trans hq2)
    have hs_le : (s₁ : ℝ) ≤ (s₂ : ℝ) := hs1.trans hs2
    have hac_q : AbsolutelyContinuousOnInterval g q₁ q₂ := by
      refine hgy (q₁, q₂, s₁, s₂) ?_ ⟨hs1, hs2⟩
      rcases hsub with h | h
      · exact Or.inl ⟨hq_le, hs_le, h⟩
      · exact Or.inr ⟨hq_le, hs_le, h⟩
    have hac_cd' : AbsolutelyContinuousOnInterval g c' d' :=
      hac_q.mono (by
        rw [uIcc_of_le hcd', uIcc_of_le hq_le]
        exact Icc_subset_Icc hq1 hq2)
    have hftc := hac_cd'.integral_deriv_eq_sub_of_finiteDimensional
    rw [← hftc]
    symm
    refine intervalIntegral.integral_congr_ae ?_
    have hsub_Icc : uIoc c' d' ⊆ Icc a₁ b₁ := by
      rw [uIoc_of_le hcd']
      exact Ioc_subset_Icc_self.trans
        (Icc_subset_Icc (hac.trans hc'.le) (hd'.le.trans hdb))
    have hdiff_sub : ∀ᵐ x : ℝ ∂volume,
        x ∈ uIoc c' d' → DifferentiableAt ℝ F ((x : ℂ) + (y : ℂ) * I) := by
      rw [ae_restrict_iff' measurableSet_Icc] at hdiffy
      filter_upwards [hdiffy] with x hx hmem using hx (hsub_Icc hmem)
    filter_upwards [hdiff_sub] with x hx hmem
    have hγd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) (1 : ℂ) x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
    exact ((hx hmem).hasFDerivAt.comp_hasDerivAt x hγd).deriv.symm
  · -- Vertical slices
    have hD_x := hD_prod.prod_right_ae
    have hdiff_x : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
        ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
          DifferentiableAt ℝ F ((x : ℂ) + (y : ℂ) * I) :=
      Measure.ae_ae_of_ae_prod hdiff_prod
    filter_upwards [hD_x, hdiff_x, ae_restrict_of_ae hgood_x] with x hDx hdiffx hgx
    let g : ℝ → ℂ := fun y ↦ F ((x : ℂ) + (y : ℂ) * I)
    let g' : ℝ → ℂ := fun y ↦ fderiv ℝ F ((x : ℂ) + (y : ℂ) * I) I
    have hg_cont : Continuous g :=
      hF_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hg'_int : IntervalIntegrable g' volume a₂ b₂ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha₂]
      exact (ContinuousLinearMap.apply ℝ ℂ (I : ℂ)).integrable_comp hDx
    refine absolutelyContinuousOnInterval_of_avoiding_sphere
      (r := r) (y := x) ha₂ hg_cont hg'_int ?_
    intro c d hac hcd hdb havoid c' d' hc' hcd' hd'
    have havoid' : ∀ y ∈ Icc c' d', y ^ 2 + x ^ 2 ≠ r ^ 2 := fun y hy ↦
      havoid y ⟨hc'.trans_le hy.1, hy.2.trans_lt hd'⟩
    obtain ⟨s₁, s₂, q₁, q₂, hs1, hs2, hq1, hq2, hsub⟩ :=
      exists_rat_rect_horiz_of_avoid_sphere hr hcd' havoid'
    have hq_le : (q₁ : ℝ) ≤ (q₂ : ℝ) := hq1.trans hq2
    have hs_le : (s₁ : ℝ) ≤ (s₂ : ℝ) := hs1.trans (hcd'.trans hs2)
    have hswap_rect : ∀ U : Set ℂ,
        (∀ z : ℂ, z ∈ U ↔ (z.im : ℂ) + (z.re : ℂ) * I ∈ U) →
        closedComplexRect s₁ s₂ q₁ q₂ ⊆ U →
        closedComplexRect q₁ q₂ s₁ s₂ ⊆ U := by
      intro U hU hsubU z hz
      rw [hU]
      exact hsubU ⟨by simpa using hz.2, by simpa using hz.1⟩
    have hball_symm : ∀ z : ℂ,
        z ∈ ball (0 : ℂ) r ↔
          (z.im : ℂ) + (z.re : ℂ) * I ∈ ball (0 : ℂ) r := fun z ↦ by
      simp only [mem_ball_zero_iff]
      have hnorm : ‖(z.im : ℂ) + (z.re : ℂ) * I‖ = ‖z‖ := by
        have h1 : ‖(z.im : ℂ) + (z.re : ℂ) * I‖ ^ 2 = ‖z‖ ^ 2 := by
          simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        nlinarith [norm_nonneg z, norm_nonneg ((z.im : ℂ) + (z.re : ℂ) * I)]
      rw [hnorm]
    have hcompl_symm : ∀ z : ℂ,
        z ∈ (closedBall (0 : ℂ) r)ᶜ ↔
          (z.im : ℂ) + (z.re : ℂ) * I ∈ (closedBall (0 : ℂ) r)ᶜ := fun z ↦ by
      simp only [mem_compl_iff, mem_closedBall_zero_iff]
      have hnorm : ‖(z.im : ℂ) + (z.re : ℂ) * I‖ = ‖z‖ := by
        have h1 : ‖(z.im : ℂ) + (z.re : ℂ) * I‖ ^ 2 = ‖z‖ ^ 2 := by
          simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        nlinarith [norm_nonneg z, norm_nonneg ((z.im : ℂ) + (z.re : ℂ) * I)]
      rw [hnorm]
    have hac_s : AbsolutelyContinuousOnInterval g s₁ s₂ := by
      refine hgx (q₁, q₂, s₁, s₂) ?_ ⟨hq1, hq2⟩
      rcases hsub with h | h
      · exact Or.inl ⟨hq_le, hs_le, hswap_rect _ hball_symm h⟩
      · exact Or.inr ⟨hq_le, hs_le, hswap_rect _ hcompl_symm h⟩
    have hac_cd' : AbsolutelyContinuousOnInterval g c' d' :=
      hac_s.mono (by
        rw [uIcc_of_le hcd', uIcc_of_le hs_le]
        exact Icc_subset_Icc hs1 hs2)
    have hftc := hac_cd'.integral_deriv_eq_sub_of_finiteDimensional
    rw [← hftc]
    symm
    refine intervalIntegral.integral_congr_ae ?_
    have hsub_Icc : uIoc c' d' ⊆ Icc a₂ b₂ := by
      rw [uIoc_of_le hcd']
      exact Ioc_subset_Icc_self.trans
        (Icc_subset_Icc (hac.trans hc'.le) (hd'.le.trans hdb))
    have hdiff_sub : ∀ᵐ y : ℝ ∂volume,
        y ∈ uIoc c' d' → DifferentiableAt ℝ F ((x : ℂ) + (y : ℂ) * I) := by
      rw [ae_restrict_iff' measurableSet_Icc] at hdiffx
      filter_upwards [hdiffx] with y hy hmem using hy (hsub_Icc hmem)
    filter_upwards [hdiff_sub] with y hy hmem
    have hγd : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) (I : ℂ) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) ((1 : ℂ) * I) y :=
        (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
      simpa using h1.const_add (x : ℂ)
    exact ((hy hmem).hasFDerivAt.comp_hasDerivAt y hγd).deriv.symm

/-! ### Part 3: Weyl holomorphicity for ACL + `W^{1,2}_loc` planar maps -/

/-- **Weyl holomorphicity for planar `W^{1,2}_loc` / ACL maps**: if `w : ℂ → ℂ` is continuous,
`IsACLOn Set.univ w`, `‖fderiv ℝ w ·‖ ^ 2` is locally integrable, `w` is `ℝ`-differentiable
a.e., and `planarWirtingerDerivBar w = 0` a.e. on an open set `U`, then `w` is holomorphic
on `U`. -/
theorem differentiableOn_of_isACLOn_ae_wirtingerBar_zero
    {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hw_cont : Continuous w) (hw_acl : IsACLOn Set.univ w)
    (hw_loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ w z‖ ^ 2) Set.univ volume)
    (hw_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ w z)
    (hw_bar : ∀ᵐ z : ℂ ∂volume.restrict U, planarWirtingerDerivBar w z = 0) :
    DifferentiableOn ℂ w U := by
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  let δ : ℝ := r / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let a₁ : ℝ := z₀.re - δ
  let b₁ : ℝ := z₀.re + δ
  let a₂ : ℝ := z₀.im - δ
  let b₂ : ℝ := z₀.im + δ
  have ha₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
  have ha₂ : a₂ ≤ b₂ := by dsimp [a₂, b₂]; linarith
  set R : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
  have hR_sub : R ⊆ U := by
    intro z hz
    refine hball ?_
    rw [mem_ball, dist_eq_norm]
    have hsq : ‖z - z₀‖ ^ 2 < r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : |z.re - z₀.re| ≤ δ := by
        rw [abs_le]; constructor <;> linarith [hz.1.1, hz.1.2]
      have him : |z.im - z₀.im| ≤ δ := by
        rw [abs_le]; constructor <;> linarith [hz.2.1, hz.2.2]
      have h1 : (z.re - z₀.re) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
      have h2 : (z.im - z₀.im) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      have hre' : (z - z₀).re = z.re - z₀.re := rfl
      have him' : (z - z₀).im = z.im - z₀.im := rfl
      rw [hre', him']
      dsimp [δ] at h1 h2
      nlinarith
    nlinarith [norm_nonneg (z - z₀)]
  set Qset : Set ℂ := {z : ℂ | z.re ∈ Ioo a₁ b₁ ∧ z.im ∈ Ioo a₂ b₂}
  have hQ_open : IsOpen Qset :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
  let Q : Opens ℂ := ⟨Qset, hQ_open⟩
  have hQ_sub_R : (Q : Set ℂ) ⊆ R := fun _ hz ↦
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hz₀_Q : z₀ ∈ (Q : Set ℂ) :=
    ⟨⟨by dsimp [a₁]; linarith, by dsimp [b₁]; linarith⟩,
      ⟨by dsimp [a₂]; linarith, by dsimp [b₂]; linarith⟩⟩
  have hD_loc_univ : LocallyIntegrable (fderiv ℝ w) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    have hsq_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ w z‖ ^ 2) K volume :=
      (locallyIntegrableOn_univ.1 hw_loc).integrableOn_isCompact hK
    have hfin : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine ((integrable_const (1 : ℝ)).add hsq_int).mono'
      (measurable_fderiv ℝ w).aestronglyMeasurable.restrict
      (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖fderiv ℝ w z‖ - 1)]
  have hmp_R : MeasurePreserving Complex.measurableEquivRealProd.symm
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)))
      (volume.restrict R) := by
    have hpre :
        Complex.measurableEquivRealProd.symm ⁻¹' R = Icc a₁ b₁ ×ˢ Icc a₂ b₂ := by
      ext ⟨x, y⟩; rfl
    rw [Measure.prod_restrict, ← hpre]
    exact Complex.volume_preserving_equiv_real_prod.symm.restrict_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding R
  have hsymm_eq : ∀ x y : ℝ,
      Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * I :=
    fun x y ↦ Complex.ext (by simp) (by simp)
  have hdiff_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Icc a₁ b₁)).prod
      (volume.restrict (Icc a₂ b₂))),
      DifferentiableAt ℝ w ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    have h1 := hmp_R.quasiMeasurePreserving.ae (ae_restrict_of_ae hw_diff)
    filter_upwards [h1] with ⟨x, y⟩ hxy
    simpa [hsymm_eq] using hxy
  obtain ⟨hacl_x, hacl_y⟩ := hw_acl a₁ b₁ a₂ b₂ ha₁ ha₂ (subset_univ _)
  have hloc_w : LocallyIntegrableOn w Q volume :=
    hw_cont.locallyIntegrable.locallyIntegrableOn _
  have hloc_wx : LocallyIntegrableOn (fun z : ℂ ↦ fderiv ℝ w z 1) Q volume := by
    have h1 : LocallyIntegrable (fun z : ℂ ↦ fderiv ℝ w z 1) volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp
        (hD_loc_univ.integrableOn_isCompact hK)
    exact h1.locallyIntegrableOn _
  have hloc_wy : LocallyIntegrableOn (fun z : ℂ ↦ fderiv ℝ w z I) Q volume := by
    have h1 : LocallyIntegrable (fun z : ℂ ↦ fderiv ℝ w z I) volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      exact (ContinuousLinearMap.apply ℝ ℂ (I : ℂ)).integrable_comp
        (hD_loc_univ.integrableOn_isCompact hK)
    exact h1.locallyIntegrableOn _
  -- Weak horizontal partial derivative `∂_x w = fderiv ℝ w · 1` on `Q`.
  have hweak_x : TauCeti.HasWeakLineDerivOn volume Q w (fun z ↦ fderiv ℝ w z 1) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hloc_w, hloc_wx, fun φ ↦ ?_⟩
    have hlhs_R : ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • w z ∂volume =
        ∫ z in R, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • w z ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
      rw [TauCeti.lineDeriv_of_notMem_tsupport
        (fun hm ↦ hz (hQ_sub_R (φ.tsupport_subset hm))) 1, zero_smul]
    have hrhs_R : ∫ z, (φ : ℂ → ℝ) z • fderiv ℝ w z 1 ∂volume =
        ∫ z in R, (φ : ℂ → ℝ) z • fderiv ℝ w z 1 ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (hQ_sub_R (φ.tsupport_subset hm))),
        zero_smul]
    have hint_L : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • w z)
        (volume.restrict R) :=
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc_w φ 1).restrict
    have hint_R : Integrable (fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ w z 1)
        (volume.restrict R) :=
      (φ.integrable_smul hloc_wx).restrict
    have hint_L_prod : Integrable
        (fun p : ℝ × ℝ ↦
          lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 •
            w ((p.1 : ℂ) + (p.2 : ℂ) * I))
        ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
      have h1 := hmp_R.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding |>.2 hint_L
      exact h1.congr (Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [hsymm_eq])
    have hint_R_prod : Integrable
        (fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
          fderiv ℝ w ((p.1 : ℂ) + (p.2 : ℂ) * I) 1)
        ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
      have h1 := hmp_R.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding |>.2 hint_R
      exact h1.congr (Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [hsymm_eq])
    have hlhs_fub : ∫ z in R, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • w z ∂volume =
        ∫ y in Icc a₂ b₂, ∫ x in Icc a₁ b₁,
          lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
            w ((x : ℂ) + (y : ℂ) * I) ∂volume ∂volume := by
      rw [← hmp_R.integral_comp']
      have hcongr : ∫ p, lineDeriv ℝ (φ : ℂ → ℝ)
            (Complex.measurableEquivRealProd.symm p) 1 •
            w (Complex.measurableEquivRealProd.symm p)
            ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) =
          ∫ p, lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 •
            w ((p.1 : ℂ) + (p.2 : ℂ) * I)
            ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) :=
        integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [hsymm_eq])
      rw [hcongr, integral_prod_symm _ hint_L_prod]
    have hrhs_fub : ∫ z in R, (φ : ℂ → ℝ) z • fderiv ℝ w z 1 ∂volume =
        ∫ y in Icc a₂ b₂, ∫ x in Icc a₁ b₁,
          (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
            fderiv ℝ w ((x : ℂ) + (y : ℂ) * I) 1 ∂volume ∂volume := by
      rw [← hmp_R.integral_comp']
      have hcongr : ∫ p, (φ : ℂ → ℝ) (Complex.measurableEquivRealProd.symm p) •
            fderiv ℝ w (Complex.measurableEquivRealProd.symm p) 1
            ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) =
          ∫ p, (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
            fderiv ℝ w ((p.1 : ℂ) + (p.2 : ℂ) * I) 1
            ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) :=
        integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [hsymm_eq])
      rw [hcongr, integral_prod_symm _ hint_R_prod]
    rw [hlhs_R, hrhs_R, hlhs_fub, hrhs_fub, ← integral_neg]
    refine integral_congr_ae ?_
    have hdiff_y : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
        ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
          DifferentiableAt ℝ w ((x : ℂ) + (y : ℂ) * I) := by
      have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdiff_prod
      exact Measure.ae_ae_of_ae_prod hswap
    filter_upwards [hacl_x, hdiff_y] with y hy_ac hy_diff
    let γ : ℝ → ℂ := fun x ↦ (x : ℂ) + (y : ℂ) * I
    let ψ : ℝ → ℝ := fun x ↦ (φ : ℂ → ℝ) (γ x)
    have hγ_cd : ContDiff ℝ ∞ γ :=
      (Complex.ofRealCLM.contDiff).add contDiff_const
    have hψ_cd : ContDiff ℝ ∞ ψ := φ.contDiff.comp hγ_cd
    have hψ_supp_sub : tsupport ψ ⊆ Ioo a₁ b₁ := by
      have hcl : IsClosed (γ ⁻¹' tsupport (φ : ℂ → ℝ)) :=
        (isClosed_tsupport _).preimage hγ_cd.continuous
      have hsub1 : tsupport ψ ⊆ γ ⁻¹' tsupport (φ : ℂ → ℝ) :=
        closure_minimal (fun x hx ↦ subset_tsupport _ hx) hcl
      refine hsub1.trans fun x hx ↦ ?_
      have hmemQ : γ x ∈ (Q : Set ℂ) := φ.tsupport_subset hx
      simpa [γ] using hmemQ.1
    have hψ_cs : HasCompactSupport ψ := by
      have hcomp_pre : IsCompact (γ ⁻¹' tsupport (φ : ℂ → ℝ)) := by
        have hbd : IsBounded (γ ⁻¹' tsupport (φ : ℂ → ℝ)) :=
          isCompact_Icc.isBounded.subset fun x hx ↦
            Ioo_subset_Icc_self (by simpa [γ] using (φ.tsupport_subset hx).1)
        exact Metric.isCompact_of_isClosed_isBounded
          ((isClosed_tsupport _).preimage hγ_cd.continuous) hbd
      exact hcomp_pre.of_isClosed_subset (isClosed_tsupport ψ)
        (closure_minimal (fun x hx ↦ subset_tsupport _ hx)
          ((isClosed_tsupport _).preimage hγ_cd.continuous))
    let ψ_tf : 𝓓(⟨Ioo a₁ b₁, isOpen_Ioo⟩, ℝ) := ⟨ψ, hψ_cd, hψ_cs, hψ_supp_sub⟩
    have h1d := hy_ac.hasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul ψ_tf
    have hld : ∀ x : ℝ,
        lineDeriv ℝ ψ x 1 = lineDeriv ℝ (φ : ℂ → ℝ) (γ x) 1 := fun x ↦ by
      have hφd : DifferentiableAt ℝ (φ : ℂ → ℝ) (γ x) :=
        (φ.contDiff.differentiable (by simp)).differentiableAt
      have hγd : HasFDerivAt γ Complex.ofRealCLM x :=
        (Complex.ofRealCLM.hasFDerivAt (x := x)).add_const ((y : ℂ) * I)
      have hcomp :
          HasFDerivAt ψ ((fderiv ℝ (φ : ℂ → ℝ) (γ x)).comp Complex.ofRealCLM) x :=
        hφd.hasFDerivAt.comp x hγd
      rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hφd.lineDeriv_eq_fderiv, hcomp.fderiv]
      simp
    have h1d_L : ∫ x in Icc a₁ b₁,
          lineDeriv ℝ (φ : ℂ → ℝ) (γ x) 1 • w (γ x) ∂volume =
        ∫ x, lineDeriv ℝ (ψ_tf : ℝ → ℝ) x 1 • w (γ x) ∂volume := by
      have heq : (fun x ↦ lineDeriv ℝ (φ : ℂ → ℝ) (γ x) 1 • w (γ x)) =
          fun x ↦ lineDeriv ℝ (ψ_tf : ℝ → ℝ) x 1 • w (γ x) :=
        funext fun x ↦ by rw [← hld x]; rfl
      rw [heq]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [TauCeti.lineDeriv_of_notMem_tsupport
          (fun hm ↦ hx (Ioo_subset_Icc_self (ψ_tf.tsupport_subset hm))) 1, zero_smul]
    have h1d_R : ∫ x in Icc a₁ b₁,
          (φ : ℂ → ℝ) (γ x) • fderiv ℝ w (γ x) 1 ∂volume =
        ∫ x, (ψ_tf : ℝ → ℝ) x • deriv (fun t : ℝ ↦ w (γ t)) x ∂volume := by
      have hR1 : ∫ x in Icc a₁ b₁,
            (φ : ℂ → ℝ) (γ x) • fderiv ℝ w (γ x) 1 ∂volume =
          ∫ x in Icc a₁ b₁,
            (ψ_tf : ℝ → ℝ) x • deriv (fun t : ℝ ↦ w (γ t)) x ∂volume := by
        refine setIntegral_congr_ae measurableSet_Icc ?_
        rw [ae_restrict_iff' measurableSet_Icc] at hy_diff
        filter_upwards [hy_diff] with x hx hmem
        have hγd : HasDerivAt γ (1 : ℂ) x :=
          (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
        have hd : deriv (fun t : ℝ ↦ w (γ t)) x = fderiv ℝ w (γ x) 1 :=
          ((hx hmem).hasFDerivAt.comp_hasDerivAt x hγd).deriv
        rw [hd]; rfl
      rw [hR1]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport
          (fun hm ↦ hx (Ioo_subset_Icc_self (ψ_tf.tsupport_subset hm))), zero_smul]
    rw [h1d_L, h1d_R]
    exact h1d
  -- Weak vertical partial derivative `∂_y w = fderiv ℝ w · I` on `Q`.
  have hweak_y : TauCeti.HasWeakLineDerivOn volume Q w (fun z ↦ fderiv ℝ w z I) I := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hloc_w, hloc_wy, fun φ ↦ ?_⟩
    have hlhs_R : ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • w z ∂volume =
        ∫ z in R, lineDeriv ℝ (φ : ℂ → ℝ) z I • w z ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
      rw [TauCeti.lineDeriv_of_notMem_tsupport
        (fun hm ↦ hz (hQ_sub_R (φ.tsupport_subset hm))) I, zero_smul]
    have hrhs_R : ∫ z, (φ : ℂ → ℝ) z • fderiv ℝ w z I ∂volume =
        ∫ z in R, (φ : ℂ → ℝ) z • fderiv ℝ w z I ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (hQ_sub_R (φ.tsupport_subset hm))),
        zero_smul]
    have hint_L : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • w z)
        (volume.restrict R) :=
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc_w φ I).restrict
    have hint_R : Integrable (fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ w z I)
        (volume.restrict R) :=
      (φ.integrable_smul hloc_wy).restrict
    have hint_L_prod : Integrable
        (fun p : ℝ × ℝ ↦
          lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) I •
            w ((p.1 : ℂ) + (p.2 : ℂ) * I))
        ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
      have h1 := hmp_R.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding |>.2 hint_L
      exact h1.congr (Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [hsymm_eq])
    have hint_R_prod : Integrable
        (fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
          fderiv ℝ w ((p.1 : ℂ) + (p.2 : ℂ) * I) I)
        ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
      have h1 := hmp_R.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding |>.2 hint_R
      exact h1.congr (Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [hsymm_eq])
    have hlhs_fub : ∫ z in R, lineDeriv ℝ (φ : ℂ → ℝ) z I • w z ∂volume =
        ∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂,
          lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
            w ((x : ℂ) + (y : ℂ) * I) ∂volume ∂volume := by
      rw [← hmp_R.integral_comp']
      have hcongr : ∫ p, lineDeriv ℝ (φ : ℂ → ℝ)
            (Complex.measurableEquivRealProd.symm p) I •
            w (Complex.measurableEquivRealProd.symm p)
            ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) =
          ∫ p, lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) I •
            w ((p.1 : ℂ) + (p.2 : ℂ) * I)
            ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) :=
        integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [hsymm_eq])
      rw [hcongr, integral_prod _ hint_L_prod]
    have hrhs_fub : ∫ z in R, (φ : ℂ → ℝ) z • fderiv ℝ w z I ∂volume =
        ∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂,
          (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
            fderiv ℝ w ((x : ℂ) + (y : ℂ) * I) I ∂volume ∂volume := by
      rw [← hmp_R.integral_comp']
      have hcongr : ∫ p, (φ : ℂ → ℝ) (Complex.measurableEquivRealProd.symm p) •
            fderiv ℝ w (Complex.measurableEquivRealProd.symm p) I
            ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) =
          ∫ p, (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
            fderiv ℝ w ((p.1 : ℂ) + (p.2 : ℂ) * I) I
            ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) :=
        integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [hsymm_eq])
      rw [hcongr, integral_prod _ hint_R_prod]
    rw [hlhs_R, hrhs_R, hlhs_fub, hrhs_fub, ← integral_neg]
    refine integral_congr_ae ?_
    have hdiff_x : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
        ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
          DifferentiableAt ℝ w ((x : ℂ) + (y : ℂ) * I) :=
      Measure.ae_ae_of_ae_prod hdiff_prod
    filter_upwards [hacl_y, hdiff_x] with x hx_ac hx_diff
    let γ : ℝ → ℂ := fun y ↦ (x : ℂ) + (y : ℂ) * I
    let ψ : ℝ → ℝ := fun y ↦ (φ : ℂ → ℝ) (γ y)
    have hγ_cd : ContDiff ℝ ∞ γ :=
      contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const)
    have hψ_cd : ContDiff ℝ ∞ ψ := φ.contDiff.comp hγ_cd
    have hψ_supp_sub : tsupport ψ ⊆ Ioo a₂ b₂ := by
      have hcl : IsClosed (γ ⁻¹' tsupport (φ : ℂ → ℝ)) :=
        (isClosed_tsupport _).preimage hγ_cd.continuous
      have hsub1 : tsupport ψ ⊆ γ ⁻¹' tsupport (φ : ℂ → ℝ) :=
        closure_minimal (fun y hy ↦ subset_tsupport _ hy) hcl
      refine hsub1.trans fun y hy ↦ ?_
      have hmemQ : γ y ∈ (Q : Set ℂ) := φ.tsupport_subset hy
      simpa [γ] using hmemQ.2
    have hψ_cs : HasCompactSupport ψ := by
      have hcomp_pre : IsCompact (γ ⁻¹' tsupport (φ : ℂ → ℝ)) := by
        have hbd : IsBounded (γ ⁻¹' tsupport (φ : ℂ → ℝ)) :=
          isCompact_Icc.isBounded.subset fun y hy ↦
            Ioo_subset_Icc_self (by simpa [γ] using (φ.tsupport_subset hy).2)
        exact Metric.isCompact_of_isClosed_isBounded
          ((isClosed_tsupport _).preimage hγ_cd.continuous) hbd
      exact hcomp_pre.of_isClosed_subset (isClosed_tsupport ψ)
        (closure_minimal (fun y hy ↦ subset_tsupport _ hy)
          ((isClosed_tsupport _).preimage hγ_cd.continuous))
    let ψ_tf : 𝓓(⟨Ioo a₂ b₂, isOpen_Ioo⟩, ℝ) := ⟨ψ, hψ_cd, hψ_cs, hψ_supp_sub⟩
    have h1d := hx_ac.hasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul ψ_tf
    have hld : ∀ y : ℝ,
        lineDeriv ℝ ψ y 1 = lineDeriv ℝ (φ : ℂ → ℝ) (γ y) I := fun y ↦ by
      have hφd : DifferentiableAt ℝ (φ : ℂ → ℝ) (γ y) :=
        (φ.contDiff.differentiable (by simp)).differentiableAt
      have hγd : HasDerivAt γ (I : ℂ) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) ((1 : ℂ) * I) y :=
          (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
        simpa [γ] using h1.const_add (x : ℂ)
      have hcomp : HasDerivAt ψ (fderiv ℝ (φ : ℂ → ℝ) (γ y) I) y :=
        hφd.hasFDerivAt.comp_hasDerivAt y hγd
      rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hφd.lineDeriv_eq_fderiv,
        hcomp.hasFDerivAt.fderiv]
      simp
    have h1d_L : ∫ y in Icc a₂ b₂,
          lineDeriv ℝ (φ : ℂ → ℝ) (γ y) I • w (γ y) ∂volume =
        ∫ y, lineDeriv ℝ (ψ_tf : ℝ → ℝ) y 1 • w (γ y) ∂volume := by
      have heq : (fun y ↦ lineDeriv ℝ (φ : ℂ → ℝ) (γ y) I • w (γ y)) =
          fun y ↦ lineDeriv ℝ (ψ_tf : ℝ → ℝ) y 1 • w (γ y) :=
        funext fun y ↦ by rw [← hld y]; rfl
      rw [heq]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [TauCeti.lineDeriv_of_notMem_tsupport
          (fun hm ↦ hy (Ioo_subset_Icc_self (ψ_tf.tsupport_subset hm))) 1, zero_smul]
    have h1d_R : ∫ y in Icc a₂ b₂,
          (φ : ℂ → ℝ) (γ y) • fderiv ℝ w (γ y) I ∂volume =
        ∫ y, (ψ_tf : ℝ → ℝ) y • deriv (fun t : ℝ ↦ w (γ t)) y ∂volume := by
      have hR1 : ∫ y in Icc a₂ b₂,
            (φ : ℂ → ℝ) (γ y) • fderiv ℝ w (γ y) I ∂volume =
          ∫ y in Icc a₂ b₂,
            (ψ_tf : ℝ → ℝ) y • deriv (fun t : ℝ ↦ w (γ t)) y ∂volume := by
        refine setIntegral_congr_ae measurableSet_Icc ?_
        rw [ae_restrict_iff' measurableSet_Icc] at hx_diff
        filter_upwards [hx_diff] with y hy hmem
        have hγd : HasDerivAt γ (I : ℂ) y := by
          have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) ((1 : ℂ) * I) y :=
            (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
          simpa [γ] using h1.const_add (x : ℂ)
        have hd : deriv (fun t : ℝ ↦ w (γ t)) y = fderiv ℝ w (γ y) I :=
          ((hy hmem).hasFDerivAt.comp_hasDerivAt y hγd).deriv
        rw [hd]; rfl
      rw [hR1]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport
          (fun hm ↦ hy (Ioo_subset_Icc_self (ψ_tf.tsupport_subset hm))), zero_smul]
    rw [h1d_L, h1d_R]
    exact h1d
  -- Combine weak partials via Weyl's lemma on `Q`.
  have hweak_bar : TauCeti.HasWeakConjWirtingerDerivOn volume Q w 0 := by
    have h1 := TauCeti.hasWeakConjWirtingerDerivOn_of_hasWeakLineDerivOn hweak_x hweak_y
    refine h1.congr_ae_deriv ?_
    have hbarQ : ∀ᵐ z : ℂ ∂volume.restrict (Q : Set ℂ), planarWirtingerDerivBar w z = 0 :=
      ae_restrict_of_ae_restrict_of_subset (hQ_sub_R.trans hR_sub) hw_bar
    filter_upwards [hbarQ] with z hz
    simp only [smul_eq_mul, Pi.zero_apply]
    rw [← planarWirtingerDerivBar_eq_fderiv, hz]
  have hdiffQ : DifferentiableOn ℂ w Q := hweak_bar.differentiableOn hw_cont.continuousOn
  exact (hdiffQ.differentiableAt (Q.isOpen.mem_nhds hz₀_Q)).differentiableWithinAt

end

end Complex
