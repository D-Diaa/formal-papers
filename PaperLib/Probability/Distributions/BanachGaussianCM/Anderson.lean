/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.BanachGaussianCM.KarhunenLoeve

import PaperLib.Probability.GaussianCorrelation.Anderson
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Anderson's Inequality and Ball Positivity for Gaussian Measures on Banach Spaces

This module lifts finite-dimensional Anderson's inequality for centered Gaussian measures to
arbitrary second-countable real Banach spaces `X` via finite-rank Karhunen–Loève approximations
and metric thickenings, and deduces strict positivity of centered metric balls as well as origin
membership in the topological support:

1. **Banach-space Anderson's inequality**: for any centered Gaussian Borel probability measure
   `γ` on `X`, translating a closed (or open) convex origin-symmetric set by any `y : X` does not
   increase its `γ`-measure: `γ (y +ᵥ K) ≤ γ K`.
2. **Metric ball concentration at the origin**:
   `γ (Metric.closedBall x r) ≤ γ (Metric.closedBall 0 r)` and
   `γ (Metric.ball x r) ≤ γ (Metric.ball 0 r)` for all `x : X` and `r : ℝ`.
3. **Ball positivity and origin support**: every centered ball of positive radius has strictly
   positive `γ`-measure, so `(0 : X) ∈ γ.support`.
4. **Sharpness and non-vacuity witnesses on `ℝ`**: explicit verification on `gaussianReal 0 1`
   confirming non-vacuity and sharpness of both origin-symmetry and convexity.

## Main declarations

* `ProbabilityTheory.IsGaussian.measure_vadd_le_of_convex_symmetric_of_isClosed`:
  Anderson's inequality for closed, convex, origin-symmetric subsets of `X`.
* `ProbabilityTheory.IsGaussian.measure_vadd_le_of_convex_symmetric_of_isOpen`:
  Anderson's inequality for open, convex, origin-symmetric subsets of `X`.
* `ProbabilityTheory.IsGaussian.measure_closedBall_le_closedBall_zero`,
  `ProbabilityTheory.IsGaussian.measure_ball_le_ball_zero`:
  centered closed and open balls maximize `γ`-measure among translates of the same radius.
* `ProbabilityTheory.IsGaussian.measure_ball_zero_pos`,
  `ProbabilityTheory.IsGaussian.measure_closedBall_zero_pos`,
  `ProbabilityTheory.IsGaussian.zero_mem_support`:
  strict positivity of centered balls of positive radius and `(0 : X) ∈ γ.support`.
* `ProbabilityTheory.banach_anderson_gaussianReal_witness`,
  `ProbabilityTheory.banach_anderson_not_symmetric_witness`,
  `ProbabilityTheory.banach_anderson_not_convex_witness`:
  positive non-vacuity and hypothesis-sharpness witnesses on `ℝ`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace ProbabilityTheory

/-! ### Auxiliary Thickening, Fatou, and Support Lemmas -/

section Aux

private instance instIsNegInvariantStdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).IsNegInvariant :=
  ⟨IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian⟩

private lemma convex_thickening {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (ε : ℝ) : Convex ℝ (Metric.thickening ε K) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨u, hu, hxu⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨v, hv, hyv⟩ := Metric.mem_thickening_iff.mp hy
  refine Metric.mem_thickening_iff.mpr ⟨a • u + b • v, hK hu hv ha hb hab, ?_⟩
  have hnorm : dist (a • x + b • y) (a • u + b • v) ≤ a * dist x u + b * dist y v := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    calc ‖(a • x + b • y) - (a • u + b • v)‖
        = ‖a • (x - u) + b • (y - v)‖ := by rw [smul_sub, smul_sub]; abel_nf
      _ ≤ ‖a • (x - u)‖ + ‖b • (y - v)‖ := norm_add_le _ _
      _ = a * ‖x - u‖ + b * ‖y - v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  refine hnorm.trans_lt ?_
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hyv
  · have h1 : a * dist x u < a * ε := mul_lt_mul_of_pos_left hxu ha_pos
    have h2 : b * dist y v ≤ b * ε := mul_le_mul_of_nonneg_left hyv.le hb
    calc a * dist x u + b * dist y v < a * ε + b * ε := add_lt_add_of_lt_of_le h1 h2
      _ = (a + b) * ε := (add_mul a b ε).symm
      _ = ε := by rw [hab, one_mul]

private lemma symmetric_thickening {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK_sym : ∀ x ∈ K, -x ∈ K) (ε : ℝ) :
    ∀ x ∈ Metric.thickening ε K, -x ∈ Metric.thickening ε K := by
  intro x hx
  obtain ⟨u, hu, hxu⟩ := Metric.mem_thickening_iff.mp hx
  refine Metric.mem_thickening_iff.mpr ⟨-u, hK_sym u hu, ?_⟩
  simpa only [dist_neg_neg] using hxu

private lemma measure_le_liminf_preimage_of_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {γ : Measure X} {S : ℕ → X → X}
    (hS_meas : ∀ k, Measurable (S k))
    (hS_ae : ∀ᵐ u ∂γ, Tendsto (fun k ↦ S k u) atTop (𝓝 u))
    {W : Set X} (hW : IsOpen W) :
    γ W ≤ Filter.liminf (fun k ↦ γ (S k ⁻¹' W)) atTop := by
  let f : ℕ → X → ℝ≥0∞ := fun k ↦ (S k ⁻¹' W).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦
    measurable_const.indicator (hW.measurableSet.preimage (hS_meas k))
  have hf_ae : W.indicator (fun _ ↦ (1 : ℝ≥0∞)) ≤ᵐ[γ]
      fun u ↦ Filter.liminf (fun k ↦ f k u) atTop := by
    filter_upwards [hS_ae] with u hu
    by_cases huW : u ∈ W
    · have hev : ∀ᶠ k in atTop, f k u = 1 := by
        filter_upwards [hu (hW.mem_nhds huW)] with k hk
        exact Set.indicator_of_mem hk (fun _ ↦ (1 : ℝ≥0∞))
      have hlim : Filter.liminf (fun k ↦ f k u) atTop = 1 :=
        (tendsto_const_nhds.congr' (hev.mono fun _ hk ↦ hk.symm)).liminf_eq
      rw [Set.indicator_of_mem huW, hlim]
    · rw [Set.indicator_of_notMem huW]
      exact bot_le
  calc γ W
      = ∫⁻ u, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂γ :=
        (lintegral_indicator_one hW.measurableSet).symm
    _ ≤ ∫⁻ u, Filter.liminf (fun k ↦ f k u) atTop ∂γ := lintegral_mono_ae hf_ae
    _ ≤ Filter.liminf (fun k ↦ ∫⁻ u, f k u ∂γ) atTop := lintegral_liminf_le hf_meas
    _ = Filter.liminf (fun k ↦ γ (S k ⁻¹' W)) atTop :=
        congr_arg (Filter.liminf · atTop) (funext fun k ↦
          lintegral_indicator_one (hW.measurableSet.preimage (hS_meas k)))

private lemma le_of_le_liminf_of_one_sub_le_liminf {a b : ℕ → ℝ≥0∞} {L R : ℝ≥0∞}
    (hL_top : L ≤ 1) (hL : L ≤ Filter.liminf a atTop)
    (hR : 1 - R ≤ Filter.liminf (fun k ↦ 1 - b k) atTop) (hab : ∀ k, a k ≤ b k) :
    L ≤ R := by
  by_contra! hlt
  obtain ⟨m, hRm, hmL⟩ := exists_between hlt
  have hm1 : m ≤ 1 := hmL.le.trans hL_top
  have hmR : 1 - m < 1 - R := lt_of_not_ge fun hle ↦ by
    have h1 : (1 - R) + R = 1 := tsub_add_cancel_of_le (hRm.le.trans hm1)
    have h2 : (1 - m) + m = 1 := tsub_add_cancel_of_le hm1
    have hlt1 : (1 - R) + R < (1 - m) + m :=
      ENNReal.add_lt_add_of_le_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top).ne hle hRm
    rw [h1, h2] at hlt1
    exact lt_irrefl _ hlt1
  have ha_ev : ∀ᶠ k in atTop, m < a k :=
    Filter.eventually_lt_of_lt_liminf (hmL.trans_le hL)
  have hb_ev : ∀ᶠ k in atTop, 1 - m < 1 - b k :=
    Filter.eventually_lt_of_lt_liminf (hmR.trans_le hR)
  obtain ⟨k, hka, hkb⟩ := (ha_ev.and hb_ev).exists
  exact (not_lt_of_ge (tsub_le_tsub_left (hka.le.trans (hab k)) 1)) hkb

private lemma iInter_cthickening_nat_eq_self {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK_closed : IsClosed K) :
    (⋂ n : ℕ, Metric.cthickening (((n : ℝ) + 1)⁻¹) K) = K := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (subset_iInter fun n ↦ Metric.self_subset_cthickening _)
  rw [← hK_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hxn : x ∈ Metric.cthickening (((n : ℝ) + 1)⁻¹) K := Set.mem_iInter.mp hx n
  have hlt : ((n : ℝ) + 1)⁻¹ < ε := by simpa only [one_div] using hn
  exact Metric.mem_thickening_iff.mp (Metric.cthickening_subset_thickening' hε hlt K hxn)

private lemma vadd_closedBall_zero {X : Type*} [NormedAddCommGroup X] (x : X) (r : ℝ) :
    x +ᵥ Metric.closedBall (0 : X) r = Metric.closedBall x r := by
  ext u
  simp only [Set.mem_vadd_set, vadd_eq_add, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  exact ⟨by rintro ⟨k, hk, rfl⟩; simpa using hk,
    fun hu ↦ ⟨u - x, hu, by abel⟩⟩

private lemma vadd_ball_zero {X : Type*} [NormedAddCommGroup X] (x : X) (r : ℝ) :
    x +ᵥ Metric.ball (0 : X) r = Metric.ball x r := by
  ext u
  simp only [Set.mem_vadd_set, vadd_eq_add, Metric.mem_ball, dist_eq_norm, sub_zero]
  exact ⟨by rintro ⟨k, hk, rfl⟩; simpa using hk,
    fun hu ↦ ⟨u - x, hu, by abel⟩⟩

end Aux

/-! ### Section 1: Banach-Space Anderson's Inequality -/

section BanachAnderson

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- **Banach-space Anderson's inequality (closed sets)**: for a centered Gaussian Borel probability
measure `γ` on a second-countable real Banach space `X`, translating any closed, convex,
origin-symmetric subset `K ⊆ X` by `y : X` does not increase its `γ`-measure:
`γ (y +ᵥ K) ≤ γ K`. -/
theorem IsGaussian.measure_vadd_le_of_convex_symmetric_of_isClosed
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0)
    {K : Set X} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (y : X) :
    γ (y +ᵥ K) ≤ γ K := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp
  obtain ⟨m, e, g, he, hg, hae⟩ := IsGaussian.exists_ae_tendsto_karhunenLoeve hγ0 0
  let Z : ∀ k : ℕ, X → EuclideanSpace ℝ (Fin (m k)) :=
    fun k u ↦ WithLp.toLp 2 fun i ↦ g k i u
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin (m k) ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ (hg k i).1)
  have hZ_law : ∀ k, γ.map (Z k) = stdGaussian (EuclideanSpace ℝ (Fin (m k))) := fun k ↦ by
    have hcongr : Z k =ᵐ[γ] fun h ↦ WithLp.toLp 2 fun i : Fin (m k) ↦ (e k i : Lp ℝ 2 γ) h := by
      filter_upwards [ae_all_iff.mpr fun i ↦ (hg k i).2] with h hh
      ext i
      exact hh i
    rw [Measure.map_congr hcongr]
    exact IsGaussian.map_orthonormal_covarianceRKHS_eq_stdGaussian hγ0 (he k)
  let T : ∀ k : ℕ, EuclideanSpace ℝ (Fin (m k)) →L[ℝ] X := fun k ↦
    ∑ i : Fin (m k), (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (covarianceRKHSEmb γ (e k i))
  let S : ℕ → X → X := fun k u ↦ T k (Z k u)
  have hS_meas : ∀ k, Measurable (S k) := fun k ↦ (T k).continuous.measurable.comp (hZ_meas k)
  have hS_ae : ∀ᵐ u ∂γ, Tendsto (fun k ↦ S k u) atTop (𝓝 u) := by
    filter_upwards [hae] with u hu
    refine hu.1.congr fun k ↦ ?_
    simp only [S, T, sum_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, Z]
  have hS_map : ∀ k, γ.map (S k) = (stdGaussian (EuclideanSpace ℝ (Fin (m k)))).map (T k) :=
    fun k ↦ by
      rw [← hZ_law k, Measure.map_map (T k).continuous.measurable (hZ_meas k)]
      rfl
  have hthick_le : ∀ {ε : ℝ}, 0 < ε → γ (y +ᵥ K) ≤ γ (Metric.cthickening ε K) := by
    intro ε hε
    let V : Set X := Metric.thickening ε K
    let F : Set X := Metric.cthickening ε K
    have hV_open : IsOpen V := Metric.isOpen_thickening
    have hV_conv : Convex ℝ V := convex_thickening hK_conv ε
    have hV_sym : ∀ x ∈ V, -x ∈ V := symmetric_thickening hK_sym ε
    have hKV : K ⊆ V := Metric.self_subset_thickening hε K
    have hVF : V ⊆ F := Metric.thickening_subset_cthickening ε K
    have hyV_open : IsOpen (y +ᵥ V) := hV_open.vadd y
    have hFc_open : IsOpen Fᶜ := Metric.isClosed_cthickening.isOpen_compl
    have hPL_k : ∀ k : ℕ, γ (S k ⁻¹' (y +ᵥ V)) ≤ γ (S k ⁻¹' F) := fun k ↦ by
      have hpre := (hasPrekopaLeindler_stdGaussian (EuclideanSpace ℝ (Fin (m k)))
        (by norm_num) (by norm_num)).measure_map_vadd_le_of_convex_symmetric
        (T k) hV_open.measurableSet hV_conv hV_sym y
      rw [← hS_map k, Measure.map_apply (hS_meas k) hyV_open.measurableSet,
        Measure.map_apply (hS_meas k) hV_open.measurableSet] at hpre
      exact hpre.trans (measure_mono (Set.preimage_mono hVF))
    have hL : γ (y +ᵥ V) ≤ Filter.liminf (fun k ↦ γ (S k ⁻¹' (y +ᵥ V))) atTop :=
      measure_le_liminf_preimage_of_isOpen hS_meas hS_ae hyV_open
    have hR : 1 - γ F ≤ Filter.liminf (fun k ↦ 1 - γ (S k ⁻¹' F)) atTop := by
      have hlim := measure_le_liminf_preimage_of_isOpen hS_meas hS_ae hFc_open
      have hcompl_F : γ Fᶜ = 1 - γ F := by
        rw [measure_compl Metric.isClosed_cthickening.measurableSet (measure_ne_top γ F),
          measure_univ]
      have hcompl_k : ∀ k, γ (S k ⁻¹' Fᶜ) = 1 - γ (S k ⁻¹' F) := fun k ↦ by
        rw [Set.preimage_compl,
          measure_compl (Metric.isClosed_cthickening.measurableSet.preimage (hS_meas k))
            (measure_ne_top γ _),
          measure_univ]
      simpa only [hcompl_F, hcompl_k] using hlim
    have hle_VF : γ (y +ᵥ V) ≤ γ F :=
      le_of_le_liminf_of_one_sub_le_liminf prob_le_one hL hR hPL_k
    exact (measure_mono (Set.vadd_set_mono hKV)).trans hle_VF
  let Fseq : ℕ → Set X := fun n ↦ Metric.cthickening (((n : ℝ) + 1)⁻¹) K
  have hF_anti : Antitone Fseq := fun p q hpq ↦ by
    refine Metric.cthickening_mono ?_ K
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hpq 1)
  have hF_null : ∀ n, NullMeasurableSet (Fseq n) γ := fun n ↦
    Metric.isClosed_cthickening.measurableSet.nullMeasurableSet
  have hF_tend : Tendsto (fun n ↦ γ (Fseq n)) atTop (𝓝 (γ (⋂ n, Fseq n))) :=
    tendsto_measure_iInter_atTop hF_null hF_anti ⟨0, measure_ne_top γ _⟩
  rw [iInter_cthickening_nat_eq_self hK_closed] at hF_tend
  exact ge_of_tendsto hF_tend
    (Eventually.of_forall fun n ↦ hthick_le (inv_pos.mpr (Nat.cast_add_one_pos n)))

/-- **Banach-space Anderson's inequality (open sets)**: for a centered Gaussian Borel probability
measure `γ` on a second-countable real Banach space `X`, translating any open, convex,
origin-symmetric subset `U ⊆ X` by `y : X` does not increase its `γ`-measure:
`γ (y +ᵥ U) ≤ γ U`. -/
theorem IsGaussian.measure_vadd_le_of_convex_symmetric_of_isOpen
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0)
    {U : Set X} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_sym : ∀ x ∈ U, -x ∈ U) (y : X) :
    γ (y +ᵥ U) ≤ γ U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  have h0U : (0 : X) ∈ U := by
    have hmem := hU_conv hu₀ (hU_sym u₀ hu₀) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_neg] using hmem
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp only [t]; positivity
  have ht_lt_one : ∀ n, t n < 1 := fun n ↦ by
    dsimp only [t]
    rw [div_lt_one (by positivity)]
    linarith
  have ht_mono : Monotone t := fun m n hmn ↦ by
    dsimp only [t]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    nlinarith
  let K : ℕ → Set X := fun n ↦ (fun x : X ↦ (t n)⁻¹ • x) ⁻¹' closure U
  have hcl_conv : Convex ℝ (closure U) := hU_conv.closure
  have hcl_sym : ∀ x ∈ closure U, -x ∈ closure U := fun x hx ↦
    (isClosed_closure.preimage continuous_neg).closure_subset_iff.mpr
      (fun u hu ↦ subset_closure (hU_sym u hu)) hx
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦
    isClosed_closure.preimage (continuous_const.smul continuous_id)
  have hK_conv : ∀ n, Convex ℝ (K n) := fun n ↦ by
    intro a ha b hb u v hu hv huv
    change (t n)⁻¹ • (u • a + v • b) ∈ closure U
    rw [smul_add, smul_comm (t n)⁻¹ u a, smul_comm (t n)⁻¹ v b]
    exact hcl_conv ha hb hu hv huv
  have hK_sym : ∀ n, ∀ x ∈ K n, -x ∈ K n := fun n x hx ↦ by
    change (t n)⁻¹ • (-x) ∈ closure U
    rw [smul_neg]
    exact hcl_sym _ hx
  have hK_sub : ∀ n, K n ⊆ U := fun n x hx ↦ by
    have h1t : 0 < 1 - t n := sub_pos.mpr (ht_lt_one n)
    have htn_ne : t n ≠ 0 := (ht_pos n).ne'
    let z : X := (t n)⁻¹ • x
    have hz : z ∈ closure U := hx
    have hxz : t n • z = x := by simp [z, smul_smul, mul_inv_cancel₀ htn_ne]
    have hδ : 0 < ((1 - t n) / t n) * r₀ := by positivity
    obtain ⟨u, huU, hzu⟩ := Metric.mem_closure_iff.mp hz _ hδ
    let w : X := (t n / (1 - t n)) • (z - u)
    have hw_ball : w ∈ Metric.ball (0 : X) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [dist_eq_norm] at hzu
      calc (t n / (1 - t n)) * ‖z - u‖
          < (t n / (1 - t n)) * (((1 - t n) / t n) * r₀) := by gcongr
        _ = r₀ := by field_simp
    have hcomb : t n • u + (1 - t n) • w = x := by
      dsimp only [w]
      rw [smul_smul, mul_div_cancel₀ _ h1t.ne', ← smul_add, add_sub_cancel, hxz]
    rw [← hcomb]
    exact hU_conv huU (hball hw_ball) (ht_pos n).le h1t.le (by ring)
  have hK_mono : Monotone K := fun m n hmn x hx ↦ by
    change (t n)⁻¹ • x ∈ closure U
    have hratio_le : t m / t n ≤ 1 := (div_le_one (ht_pos n)).mpr (ht_mono hmn)
    have h0cl : (0 : X) ∈ closure U := subset_closure h0U
    have hcomb : (t m / t n) • ((t m)⁻¹ • x) + (1 - t m / t n) • (0 : X) = (t n)⁻¹ • x := by
      rw [smul_zero, add_zero, smul_smul]
      congr 1
      field_simp [(ht_pos m).ne', (ht_pos n).ne']
    rw [← hcomb]
    exact hcl_conv hx h0cl (div_nonneg (ht_pos m).le (ht_pos n).le) (sub_nonneg.mpr hratio_le)
      (by ring)
  have hK_union : (⋃ n : ℕ, K n) = U := by
    refine Subset.antisymm (Set.iUnion_subset hK_sub) fun u hu ↦ ?_
    have ht_inv_tend : Tendsto (fun n : ℕ ↦ (t n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have heq : (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) =
            fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹ := by
          ext n
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
          ring
        rw [heq]
        simpa using tendsto_const_nhds.add hinv
      simpa only [t, inv_div] using h1
    have hsm_tend : Tendsto (fun n : ℕ ↦ (t n)⁻¹ • u) atTop (𝓝 u) := by
      simpa only [one_smul] using ht_inv_tend.smul_const u
    obtain ⟨n, hn⟩ := (hsm_tend.eventually (hU_open.mem_nhds hu)).exists
    exact Set.mem_iUnion.mpr ⟨n, subset_closure hn⟩
  have hyK_union : (⋃ n : ℕ, y +ᵥ K n) = y +ᵥ U := by
    rw [← hK_union]
    ext z
    simp only [Set.mem_iUnion, Set.mem_vadd_set]
    exact ⟨by rintro ⟨n, x, hx, rfl⟩; exact ⟨x, ⟨n, hx⟩, rfl⟩,
      by rintro ⟨x, ⟨n, hx⟩, rfl⟩; exact ⟨n, x, hx, rfl⟩⟩
  have hyK_mono : Monotone fun n ↦ y +ᵥ K n := fun m n hmn ↦ Set.vadd_set_mono (hK_mono hmn)
  calc γ (y +ᵥ U)
      = γ (⋃ n : ℕ, y +ᵥ K n) := by rw [hyK_union]
    _ = ⨆ n : ℕ, γ (y +ᵥ K n) := hyK_mono.measure_iUnion
    _ ≤ ⨆ n : ℕ, γ (K n) :=
        iSup_mono fun n ↦ IsGaussian.measure_vadd_le_of_convex_symmetric_of_isClosed
          hγ0 (hK_closed n) (hK_conv n) (hK_sym n) y
    _ = γ (⋃ n : ℕ, K n) := hK_mono.measure_iUnion.symm
    _ = γ U := by rw [hK_union]

/-- **Closed-ball concentration at the origin**: for a centered Gaussian Borel probability measure
`γ` on a second-countable real Banach space `X`,
`γ (Metric.closedBall x r) ≤ γ (Metric.closedBall 0 r)` for all `x : X` and `r : ℝ`. -/
theorem IsGaussian.measure_closedBall_le_closedBall_zero
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) (x : X) (r : ℝ) :
    γ (Metric.closedBall x r) ≤ γ (Metric.closedBall 0 r) := by
  rw [← vadd_closedBall_zero x r]
  refine IsGaussian.measure_vadd_le_of_convex_symmetric_of_isClosed hγ0
    Metric.isClosed_closedBall (convex_closedBall 0 r) (fun u hu ↦ ?_) x
  simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hu

/-- **Open-ball concentration at the origin**: for a centered Gaussian Borel probability measure
`γ` on a second-countable real Banach space `X`, `γ (Metric.ball x r) ≤ γ (Metric.ball 0 r)`
for all `x : X` and `r : ℝ`. -/
theorem IsGaussian.measure_ball_le_ball_zero
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) (x : X) (r : ℝ) :
    γ (Metric.ball x r) ≤ γ (Metric.ball 0 r) := by
  rw [← vadd_ball_zero x r]
  refine IsGaussian.measure_vadd_le_of_convex_symmetric_of_isOpen hγ0
    Metric.isOpen_ball (convex_ball 0 r) (fun u hu ↦ ?_) x
  simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hu

end BanachAnderson

/-! ### Section 2: Strict Positivity of Centered Balls and Origin Support -/

section BallPositivity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- **Strict positivity of centered open balls**: every centered open ball of radius `r > 0`
has strictly positive measure under a centered Gaussian Borel probability measure `γ` on a
second-countable real Banach space `X`. -/
theorem IsGaussian.measure_ball_zero_pos
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) {r : ℝ} (hr : 0 < r) :
    0 < γ (Metric.ball 0 r) := by
  rw [pos_iff_ne_zero]
  intro h0
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  have huniv : (Set.univ : Set X) = ⋃ n : ℕ, Metric.ball (u n) r := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, true_iff]
    exact Metric.mem_closure_range_iff.mp (hu x) r hr
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞)
        = γ Set.univ := measure_univ.symm
      _ = γ (⋃ n : ℕ, Metric.ball (u n) r) := by rw [huniv]
      _ ≤ ∑' n : ℕ, γ (Metric.ball (u n) r) := measure_iUnion_le _
      _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
          refine tsum_congr fun n ↦ ?_
          exact le_zero_iff.mp ((IsGaussian.measure_ball_le_ball_zero hγ0 (u n) r).trans_eq h0)
      _ = 0 := tsum_zero
  exact one_ne_zero (le_zero_iff.mp h1)

/-- **Strict positivity of centered closed balls**: every centered closed ball of radius `r > 0`
has strictly positive measure under a centered Gaussian Borel probability measure `γ` on a
second-countable real Banach space `X`. -/
theorem IsGaussian.measure_closedBall_zero_pos
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) {r : ℝ} (hr : 0 < r) :
    0 < γ (Metric.closedBall 0 r) :=
  lt_of_lt_of_le (IsGaussian.measure_ball_zero_pos hγ0 hr)
    (measure_mono Metric.ball_subset_closedBall)

/-- **Origin membership in the topological support**: for any centered Gaussian Borel probability
measure `γ` on a second-countable real Banach space `X`, `(0 : X) ∈ γ.support`. -/
theorem IsGaussian.zero_mem_support
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) :
    (0 : X) ∈ γ.support :=
  (Metric.nhds_basis_ball (x := (0 : X))).mem_measureSupport.mpr fun _ hr ↦
    IsGaussian.measure_ball_zero_pos hγ0 hr

end BallPositivity

/-! ### Section 3: Non-Vacuity and Hypothesis-Sharpness Witnesses on `ℝ` -/

section Witnesses

/-- Positive non-vacuity witness on `ℝ` for `gaussianReal 0 1`: `K = [-1, 1]` is closed, convex,
and origin-symmetric, satisfies `gaussianReal 0 1 (y +ᵥ K) ≤ gaussianReal 0 1 K` for all
`y : ℝ`, and `0` lies in `(gaussianReal 0 1).support` with `0 < gaussianReal 0 1 (Metric.ball 0 1)`.
-/
theorem banach_anderson_gaussianReal_witness :
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    IsClosed K ∧ Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧
      (∀ y : ℝ, gaussianReal 0 1 (y +ᵥ K) ≤ gaussianReal 0 1 K) ∧
      0 < gaussianReal 0 1 (Metric.ball (0 : ℝ) 1) ∧
      (0 : ℝ) ∈ (gaussianReal 0 1).support := by
  have hmean : ∫ h : ℝ, h ∂(gaussianReal 0 1) = 0 := by simp [integral_id_gaussianReal]
  have hK_closed : IsClosed (Set.Icc (-1 : ℝ) 1) := isClosed_Icc
  have hK_conv : Convex ℝ (Set.Icc (-1 : ℝ) 1) := convex_Icc (-1) 1
  have hK_sym : ∀ x ∈ Set.Icc (-1 : ℝ) 1, -x ∈ Set.Icc (-1 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact ⟨hK_closed, hK_conv, hK_sym,
    fun y ↦ IsGaussian.measure_vadd_le_of_convex_symmetric_of_isClosed
      hmean hK_closed hK_conv hK_sym y,
    IsGaussian.measure_ball_zero_pos hmean zero_lt_one,
    IsGaussian.zero_mem_support hmean⟩

/-- Sharpness witness for origin-symmetry on `ℝ`: `K = [1, 3]` is closed and convex but not
origin-symmetric, and translating by `-2` strictly increases its standard Gaussian measure:
`gaussianReal 0 1 K < gaussianReal 0 1 ((-2 : ℝ) +ᵥ K)`. -/
theorem banach_anderson_not_symmetric_witness :
    let K : Set ℝ := Set.Icc (1 : ℝ) 3
    IsClosed K ∧ Convex ℝ K ∧ ¬ (∀ x ∈ K, -x ∈ K) ∧
      gaussianReal 0 1 K < gaussianReal 0 1 ((-2 : ℝ) +ᵥ K) := by
  obtain ⟨_, hconv, hnsym, hlt⟩ := anderson_not_symmetric_witness
  exact ⟨isClosed_Icc, hconv, hnsym, hlt⟩

private lemma gaussianReal_zero_one_Icc_shift_le {a : ℝ} (ha : 0 ≤ a) :
    gaussianReal 0 1 (Set.Icc a (a + 1)) ≤
      ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) * gaussianReal 0 1 (Set.Icc 0 1) := by
  rw [gaussianReal_apply 0 one_ne_zero, gaussianReal_apply 0 one_ne_zero,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have htrans : ∫⁻ x in Set.Icc a (a + 1), gaussianPDF 0 1 x =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, gaussianPDF 0 1 (x + a) := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_add_right_eq_self
        (fun x ↦ (Set.Icc a (a + 1)).indicator (gaussianPDF 0 1) x) a]
    refine lintegral_congr fun x ↦ ?_
    have hmem : x + a ∈ Set.Icc a (a + 1) ↔ x ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simp [Set.indicator_apply, hmem]
  rw [htrans]
  refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
  simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul_eq : Real.exp (-a ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2 + -x ^ 2 / 2) := by
    rw [Real.exp_add]; ring
  rw [hmul_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hx0 : 0 ≤ x := hx.1
  nlinarith

private lemma gaussianReal_zero_one_Icc_1_3_le_Icc_0_1 :
    gaussianReal 0 1 (Set.Icc 1 3) ≤ gaussianReal 0 1 (Set.Icc 0 1) := by
  have hunion13 : Set.Icc (1 : ℝ) 3 = Set.Icc 1 2 ∪ Set.Icc 2 3 := by
    ext x; simp only [Set.mem_Icc, Set.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_total x 2 |>.imp (fun hx ↦ ⟨h1, hx⟩) (fun hx ↦ ⟨hx, h2⟩),
      by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩⟩
  have h12 : gaussianReal 0 1 (Set.Icc 1 2) ≤
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) * gaussianReal 0 1 (Set.Icc 0 1) := by
    convert gaussianReal_zero_one_Icc_shift_le zero_le_one using 2 <;> norm_num
  have h23 : gaussianReal 0 1 (Set.Icc 2 3) ≤
      ENNReal.ofReal (Real.exp (-2 : ℝ)) * gaussianReal 0 1 (Set.Icc 0 1) := by
    simpa [show (-(2 : ℝ) ^ 2 / 2 : ℝ) = -2 by norm_num,
      show (2 : ℝ) + 1 = 3 by norm_num] using
      gaussianReal_zero_one_Icc_shift_le (a := 2) (by norm_num)
  have hexp_sum : Real.exp (-(1 / 2 : ℝ)) + Real.exp (-2 : ℝ) ≤ 1 := by
    have hexp_half : Real.exp (-(1 / 2 : ℝ)) < 2 / 3 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
      calc Real.exp (-(1 / 2 : ℝ))
          = (Real.exp (1 / 2))⁻¹ := Real.exp_neg (1 / 2)
        _ < (3 / 2 : ℝ)⁻¹ := (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
        _ = 2 / 3 := by norm_num
    have hexp_two : Real.exp (-2 : ℝ) < 1 / 4 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h2 : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      calc Real.exp (-2 : ℝ)
          = (Real.exp 2)⁻¹ := Real.exp_neg 2
        _ < (4 : ℝ)⁻¹ := (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr h2
        _ = 1 / 4 := by norm_num
    linarith
  calc gaussianReal 0 1 (Set.Icc 1 3)
      ≤ gaussianReal 0 1 (Set.Icc 1 2) + gaussianReal 0 1 (Set.Icc 2 3) := by
          rw [hunion13]; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) * gaussianReal 0 1 (Set.Icc 0 1) +
          ENNReal.ofReal (Real.exp (-2 : ℝ)) * gaussianReal 0 1 (Set.Icc 0 1) :=
          add_le_add h12 h23
    _ = ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ)) + Real.exp (-2 : ℝ)) *
          gaussianReal 0 1 (Set.Icc 0 1) := by
          rw [← add_mul, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    _ ≤ 1 * gaussianReal 0 1 (Set.Icc 0 1) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr hexp_sum) bot_le
    _ = gaussianReal 0 1 (Set.Icc 0 1) := one_mul _

private lemma gaussianReal_zero_one_Icc_3_5_pos :
    0 < gaussianReal 0 1 (Set.Icc 3 5) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  have hmin : gaussianPDF 0 1 5 * volume (Set.Ioc (3 : ℝ) 5) ≤
      ∫⁻ x in Set.Icc (3 : ℝ) 5, gaussianPDF 0 1 x := by
    refine le_trans ?_ (lintegral_mono_set Set.Ioc_subset_Icc_self)
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
    simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by positivity))
    nlinarith [hx.1, hx.2]
  have h5pos : 0 < gaussianPDF 0 1 5 :=
    ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 5 one_ne_zero)
  have hvpos : (0 : ℝ≥0∞) < volume (Set.Ioc (3 : ℝ) 5) := by
    rw [Real.volume_Ioc]; norm_num
  exact lt_of_lt_of_le (ENNReal.mul_pos h5pos.ne' hvpos.ne') hmin

/-- Sharpness witness for convexity on `ℝ`: `K = [-3, -1] ∪ [1, 3]` is closed and
origin-symmetric but not convex, and translating by `2` strictly increases its standard Gaussian
measure: `gaussianReal 0 1 K < gaussianReal 0 1 ((2 : ℝ) +ᵥ K)`. -/
theorem banach_anderson_not_convex_witness :
    let K : Set ℝ := Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc 1 3
    IsClosed K ∧ ¬ Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧
      gaussianReal 0 1 K < gaussianReal 0 1 ((2 : ℝ) +ᵥ K) := by
  refine ⟨isClosed_Icc.union isClosed_Icc, ?_, ?_, ?_⟩
  · intro hconv
    have hmem : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈
        Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc 1 3 :=
      hconv (Or.inl ⟨by norm_num, le_rfl⟩) (Or.inr ⟨le_rfl, by norm_num⟩)
        (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmem
    rcases hmem with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
  · rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 :=
      IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp [integral_id_gaussianReal])
    have hsym_set : ∀ s : Set ℝ, MeasurableSet s →
        gaussianReal 0 1 ((fun x : ℝ ↦ -x) ⁻¹' s) = gaussianReal 0 1 s := fun s hs ↦ by
      rw [← Measure.map_apply continuous_neg.measurable hs, hneg]
    have hneg_13 : gaussianReal 0 1 (Set.Icc (-3 : ℝ) (-1)) = gaussianReal 0 1 (Set.Icc 1 3) := by
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Icc (-3 : ℝ) (-1) = Set.Icc 1 3 := by
        ext x; simp only [Set.mem_preimage, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      rw [← hpre, hsym_set _ measurableSet_Icc]
    have hK_eq : gaussianReal 0 1 (Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc 1 3) =
        gaussianReal 0 1 (Set.Icc 1 3) + gaussianReal 0 1 (Set.Icc 1 3) := by
      have hdisj : Disjoint (Set.Icc (-3 : ℝ) (-1)) (Set.Icc 1 3) :=
        Set.disjoint_left.mpr fun x ⟨_, hx1⟩ ⟨hx2, _⟩ ↦ by linarith
      rw [measure_union hdisj measurableSet_Icc, hneg_13]
    have hshift_sub : Set.Icc (-1 : ℝ) 1 ∪ Set.Icc 3 5 ⊆
        (2 : ℝ) +ᵥ (Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc 1 3) := by
      rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨x - 2, Or.inl ⟨by linarith, by linarith⟩, by simp⟩
      · exact ⟨x - 2, Or.inr ⟨by linarith, by linarith⟩, by simp⟩
    have hshift_ge : gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) + gaussianReal 0 1 (Set.Icc 3 5) ≤
        gaussianReal 0 1 ((2 : ℝ) +ᵥ (Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc 1 3)) := by
      have hdisj : Disjoint (Set.Icc (-1 : ℝ) 1) (Set.Icc 3 5) :=
        Set.disjoint_left.mpr fun x ⟨_, hx1⟩ ⟨hx2, _⟩ ↦ by linarith
      rw [← measure_union hdisj measurableSet_Icc]
      exact measure_mono hshift_sub
    have hIcc_m11 : gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) =
        gaussianReal 0 1 (Set.Icc 0 1) + gaussianReal 0 1 (Set.Icc 0 1) := by
      have hunion : Set.Icc (-1 : ℝ) 1 = Set.Ico (-1 : ℝ) 0 ∪ Set.Icc 0 1 := by
        ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ ↦ lt_or_ge x 0 |>.imp (fun hx ↦ ⟨h1, hx⟩) (fun hx ↦ ⟨hx, h2⟩),
          by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩⟩
      have hdisj : Disjoint (Set.Ico (-1 : ℝ) 0) (Set.Icc 0 1) :=
        Set.disjoint_left.mpr fun x ⟨_, hx1⟩ ⟨hx2, _⟩ ↦ by linarith
      have hpre_Ioc : (fun x : ℝ ↦ -x) ⁻¹' Set.Ico (-1 : ℝ) 0 = Set.Ioc 0 1 := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hIoc_eq : gaussianReal 0 1 (Set.Ioc 0 1) = gaussianReal 0 1 (Set.Icc 0 1) := by
        have hu0 : Set.Icc (0 : ℝ) 1 = {0} ∪ Set.Ioc 0 1 := by
          ext x
          simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
          constructor
          · rintro ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | hpos
            · exact Or.inl rfl
            · exact Or.inr ⟨hpos, h2⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨le_rfl, zero_le_one⟩
            · exact ⟨h1.le, h2⟩
        have hnull : NullSingletonClass (gaussianReal 0 1) :=
          nullSingletonClass_gaussianReal one_ne_zero
        have hdisj0 : Disjoint ({0} : Set ℝ) (Set.Ioc 0 1) :=
          Set.disjoint_singleton_left.mpr fun h ↦ lt_irrefl (0 : ℝ) h.1
        rw [hu0, measure_union hdisj0 measurableSet_Ioc, measure_singleton, zero_add]
      rw [hunion, measure_union hdisj measurableSet_Icc,
        ← hsym_set (Set.Ico (-1) 0) measurableSet_Ico, hpre_Ioc, hIoc_eq]
    have hm11_lt : gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) <
        gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) + gaussianReal 0 1 (Set.Icc 3 5) :=
      ENNReal.lt_add_right (measure_ne_top _ _) gaussianReal_zero_one_Icc_3_5_pos.ne'
    calc gaussianReal 0 1 (Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc 1 3)
        = gaussianReal 0 1 (Set.Icc 1 3) + gaussianReal 0 1 (Set.Icc 1 3) := hK_eq
      _ ≤ gaussianReal 0 1 (Set.Icc 0 1) + gaussianReal 0 1 (Set.Icc 0 1) :=
          add_le_add gaussianReal_zero_one_Icc_1_3_le_Icc_0_1
            gaussianReal_zero_one_Icc_1_3_le_Icc_0_1
      _ = gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) := hIcc_m11.symm
      _ < gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) + gaussianReal 0 1 (Set.Icc 3 5) := hm11_lt
      _ ≤ gaussianReal 0 1 ((2 : ℝ) +ᵥ (Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc 1 3)) := hshift_ge

end Witnesses

end ProbabilityTheory
