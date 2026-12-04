module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexExhaustion
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeakCompactness
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Smooth Plurisubharmonic Approximation and Holomorphic Weak `L²_loc` Limits

This module provides two analytic building blocks for the sharp Ohsawa–Takegoshi–Błocki $L^2$
extension theorem:

1. **Smooth plurisubharmonic approximation on compact subsets**
   (`PaperLib.SeveralComplexVariables.exists_smooth_psh_approx_on_compact`): every continuous
   plurisubharmonic function `φ` on an open set `Ω ⊆ ι → ℂ` is approximated from above on a
   neighborhood `W` of any compact `K ⊆ Ω` by a `C^∞` plurisubharmonic function `φ_sm` satisfying
   `φ ≤ φ_sm` on `W` and `φ_sm ≤ φ + σ` on `K`.
2. **Polydisc mean-value property and holomorphic weak `L²_loc` compactness**
   (`PaperLib.SeveralComplexVariables.integral_piBall_eq_volumeReal_smul` and
   `PaperLib.SeveralComplexVariables.exists_holomorphic_limit_of_weak_l2_bdd`): weak `L²_loc`
   limits of holomorphic functions along an open exhaustion preserve both pointwise values on a
   coordinate hyperplane and sharp weighted `L²` bounds.

## Main results

* `PaperLib.SeveralComplexVariables.exists_smooth_psh_approx_on_compact`
* `PaperLib.SeveralComplexVariables.integral_piBall_eq_volumeReal_smul`
* `PaperLib.SeveralComplexVariables.exists_holomorphic_limit_of_weak_l2_bdd`

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapters II and IV.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Set TauCeti
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace PaperLib.SeveralComplexVariables

/-! ### 1. Smooth Plurisubharmonic Approximation on Compact Sets -/

section SmoothPshApprox

variable {ι : Type*} [Fintype ι]

private def pshUnitBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def pshRadBump (δ : ℝ) (y : ι → ℂ) : ℝ :=
  pshUnitBump ((∑ j : ι, ‖y j‖ ^ 2) / δ ^ 2)

private lemma contDiff_pshRadBump (δ : ℝ) : ContDiff ℝ ∞ (pshRadBump (ι := ι) δ) :=
  pshUnitBump.contDiff.comp
    ((ContDiff.sum fun j _ ↦ (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ _ j)).div_const _)

private lemma pshRadBump_nonneg (δ : ℝ) (y : ι → ℂ) : 0 ≤ pshRadBump δ y :=
  pshUnitBump.nonneg

private lemma pshRadBump_zero (δ : ℝ) : pshRadBump (ι := ι) δ 0 = 1 := by
  simp only [pshRadBump, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero, zero_div]
  exact pshUnitBump.one_of_mem_closedBall (mem_closedBall_self pshUnitBump.rIn_pos.le)

private lemma pshRadBump_smul_unit (δ : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (y : ι → ℂ) :
    pshRadBump δ (ζ • y) = pshRadBump δ y := by
  simp only [pshRadBump, Pi.smul_apply, smul_eq_mul, norm_mul, hζ, one_mul]

private lemma pshRadBump_eq_zero_of_le_norm {δ : ℝ} (hδ : 0 < δ) {y : ι → ℂ} (hy : δ ≤ ‖y‖) :
    pshRadBump δ y = 0 := by
  have hex : ∃ j₀ : ι, δ ≤ ‖y j₀‖ := by
    by_contra hall
    push Not at hall
    have hlt : ‖y‖ < δ := (pi_norm_lt_iff hδ).2 hall
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  have hsum : δ ^ 2 ≤ ∑ j : ι, ‖y j‖ ^ 2 :=
    (pow_le_pow_left₀ hδ.le hj₀ 2).trans
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖y j‖) (Finset.mem_univ j₀))
  refine pshUnitBump.zero_of_le_dist ?_
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sq_nonneg δ))]
  change 1 ≤ (∑ j : ι, ‖y j‖ ^ 2) / δ ^ 2
  exact (one_le_div (pow_pos hδ 2)).2 hsum

private lemma tsupport_pshRadBump_subset {δ : ℝ} (hδ : 0 < δ) :
    tsupport (pshRadBump (ι := ι) δ) ⊆ closedBall 0 δ :=
  closure_minimal (fun y hy ↦ by
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact hy (pshRadBump_eq_zero_of_le_norm hδ (le_of_not_ge hlt))) isClosed_closedBall

private lemma hasCompactSupport_pshRadBump {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (pshRadBump (ι := ι) δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ)
    ((subset_tsupport _).trans (tsupport_pshRadBump_subset hδ))

private lemma integral_pshRadBump_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ y : ι → ℂ, pshRadBump δ y ∂volume :=
  MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (contDiff_pshRadBump δ).continuous
    ((contDiff_pshRadBump δ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pshRadBump hδ))
    (pshRadBump_nonneg δ) (by rw [pshRadBump_zero]; exact one_ne_zero)

private def pshRadKern (δ : ℝ) (y : ι → ℂ) : ℝ :=
  pshRadBump δ y / ∫ t : ι → ℂ, pshRadBump δ t ∂volume

private lemma contDiff_pshRadKern (δ : ℝ) : ContDiff ℝ ∞ (pshRadKern (ι := ι) δ) :=
  (contDiff_pshRadBump δ).div_const _

private lemma pshRadKern_nonneg {δ : ℝ} (hδ : 0 < δ) (y : ι → ℂ) : 0 ≤ pshRadKern δ y :=
  div_nonneg (pshRadBump_nonneg δ y) (integral_pshRadBump_pos hδ).le

private lemma pshRadKern_smul_unit (δ : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (y : ι → ℂ) :
    pshRadKern δ (ζ • y) = pshRadKern δ y := by
  simp only [pshRadKern, pshRadBump_smul_unit δ hζ]

private lemma tsupport_pshRadKern_subset {δ : ℝ} (hδ : 0 < δ) :
    tsupport (pshRadKern (ι := ι) δ) ⊆ closedBall 0 δ :=
  (closure_minimal (fun y hy ↦ subset_tsupport (pshRadBump δ) (by
    intro h0; exact hy (by simp [pshRadKern, h0]))) (isClosed_tsupport _)).trans
      (tsupport_pshRadBump_subset hδ)

private lemma hasCompactSupport_pshRadKern {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (pshRadKern (ι := ι) δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ)
    ((subset_tsupport _).trans (tsupport_pshRadKern_subset hδ))

private lemma pshRadKern_eq_zero_of_notMem {δ : ℝ} (hδ : 0 < δ) {y : ι → ℂ}
    (hy : y ∉ closedBall 0 δ) : pshRadKern δ y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ hy (tsupport_pshRadKern_subset hδ hm)

private lemma integral_pshRadKern {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : ι → ℂ, pshRadKern δ y ∂volume = 1 := by
  simp only [pshRadKern, integral_div]
  exact div_self (integral_pshRadBump_pos hδ).ne'

private lemma volume_preserving_unit_smul {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    MeasurePreserving (fun y : ι → ℂ ↦ ζ • y) volume volume := by
  have hζ_ne : ζ ≠ 0 := by intro h; simp [h] at hζ
  let eC : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun w ↦ ζ * w
      invFun := fun w ↦ ζ⁻¹ * w
      left_inv := fun w ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hζ_ne, one_mul]
      right_inv := fun w ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul]
      map_add' := fun w₁ w₂ ↦ mul_add ζ w₁ w₂
      map_smul' := fun r w ↦ by simp only [real_smul, RingHom.id_apply]; ring
      norm_map' := fun w ↦ by change ‖ζ * w‖ = ‖w‖; rw [norm_mul, hζ, one_mul] }
  exact MeasureTheory.volume_preserving_pi (fun _ : ι ↦ eC.measurePreserving)

/-- **Smooth plurisubharmonic approximation from above on compact subsets**: for any continuous
plurisubharmonic function `φ` on an open set `Ω ⊆ ι → ℂ`, compact `K ⊆ Ω`, and `σ > 0`, there
exist an open neighborhood `W` (`K ⊆ W ⊆ Ω`) and a `C^∞` plurisubharmonic function `φ_sm` on
`ι → ℂ` with `φ ≤ φ_sm` on `W`, `φ_sm ≤ φ + σ` on `K`, and nonnegative Levi form on `W`. -/
theorem exists_smooth_psh_approx_on_compact {Ω K : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {φ : (ι → ℂ) → ℝ} (hφ_cont : ContinuousOn φ Ω)
    (hφ_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (W : Set (ι → ℂ)) (φ_sm : (ι → ℂ) → ℝ),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧ ContDiff ℝ ∞ φ_sm ∧
      (∀ z ∈ W, φ z ≤ φ_sm z) ∧
      (∀ z ∈ K, φ_sm z ≤ φ z + σ) ∧
      (∀ z ∈ W, ∀ v : ι → ℂ, 0 ≤ (TauCeti.leviForm φ_sm z v v).re) := by
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let L : Set (ι → ℂ) := cthickening (r / 2) K
  have hL_cpt : IsCompact L :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  have hLΩ : L ⊆ Ω := (cthickening_mono (by linarith : r / 2 ≤ r) K).trans hrΩ
  let W : Set (ι → ℂ) := thickening (r / 4) K
  have hW_open : IsOpen W := isOpen_thickening
  have hKW : K ⊆ W := self_subset_thickening (by positivity) K
  have hWL : W ⊆ L :=
    (thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith : r / 4 ≤ r / 2) K)
  have hWΩ : W ⊆ Ω := hWL.trans hLΩ
  obtain ⟨χ, hχ_sm, -, hχ_one, hχ_cpt, hχ_ts⟩ := hL_cpt.exists_contDiff_cutoff hΩ hLΩ
  let g : (ι → ℂ) → ℝ := Ω.indicator fun z ↦ χ z * φ z
  have hg_cont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : z ∈ Ω
    · have hev : g =ᶠ[𝓝 z] fun y ↦ χ y * φ y :=
        Filter.mem_of_superset (hΩ.mem_nhds hz) fun y hy ↦ indicator_of_mem hy _
      exact ((hχ_sm.continuous.continuousAt).mul
        (hφ_cont.continuousAt (hΩ.mem_nhds hz))).congr hev.symm
    · have hnot : z ∉ tsupport χ := fun hm ↦ hz (hχ_ts hm)
      have hev : g =ᶠ[𝓝 z] 0 := Filter.mem_of_superset (notMem_tsupport_iff_eventuallyEq.1 hnot)
        fun y hy ↦ by
          change Ω.indicator (fun t ↦ χ t * φ t) y = 0
          by_cases hyΩ : y ∈ Ω
          · have hy0 : χ y = 0 := hy
            rw [indicator_of_mem hyΩ, hy0, zero_mul]
          · exact indicator_of_notMem hyΩ _
      exact continuousAt_const.congr hev.symm
  have hg_cpt : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hχ_cpt fun z hz ↦ by
      by_contra hnot
      have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hz (by
        by_cases hzΩ : z ∈ Ω
        · simp [g, indicator_of_mem hzΩ, hχ0]
        · simp [g, indicator_of_notMem hzΩ])
  have hg_eq_on_L : ∀ z ∈ L, g z = φ z := fun z hz ↦ by
    have h1 : χ z = 1 := interior_subset (hχ_one hz)
    simp [g, indicator_of_mem (hLΩ hz), h1]
  have hg_uc : UniformContinuous g := hg_cpt.uniformContinuous_of_continuous hg_cont
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.1 hg_uc σ hσ
  let δ : ℝ := min (r / 4) (δ₁ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_r4 : δ ≤ r / 4 := min_le_left _ _
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
  have hmem_L {z y : ι → ℂ} (hz : z ∈ W) (hy : ‖y‖ ≤ δ) : z - y ∈ L := by
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 hz
    refine mem_cthickening_of_dist_le _ w _ _ hw ?_
    calc dist (z - y) w ≤ dist (z - y) z + dist z w := dist_triangle _ _ _
      _ = ‖y‖ + dist z w := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      _ ≤ δ + r / 4 := add_le_add hy hzw.le
      _ ≤ r / 2 := by linarith
  let φ_sm : (ι → ℂ) → ℝ := pshRadKern δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hφ_sm_cinf : ContDiff ℝ ∞ φ_sm :=
    (hasCompactSupport_pshRadKern hδ).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_pshRadKern δ) hg_cont.locallyIntegrable
  have hφ_sm_eq (z : ι → ℂ) : φ_sm z = ∫ y : ι → ℂ, pshRadKern δ y * g (z - y) ∂volume := by
    simp [φ_sm, convolution_def]
  have hprod_int (F : ℝ → (ι → ℂ) → ℝ) (hF_cont : Continuous (Function.uncurry F)) :
      Integrable (Function.uncurry fun θ y ↦ pshRadKern δ y * F θ y)
        ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod volume) := by
    have hcont_p : Continuous (Function.uncurry fun θ y ↦ pshRadKern δ y * F θ y) :=
      ((contDiff_pshRadKern δ).continuous.comp continuous_snd).mul hF_cont
    let S : Set (ℝ × (ι → ℂ)) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ι → ℂ) δ
    have hS_cpt : IsCompact S := isCompact_Icc.prod (isCompact_closedBall 0 δ)
    obtain ⟨M, hM⟩ := hS_cpt.exists_bound_of_continuousOn hcont_p.continuousOn
    refine Integrable.mono' (g := S.indicator (fun _ ↦ M)) ?_ hcont_p.aestronglyMeasurable ?_
    · refine (integrable_indicator_iff hS_cpt.measurableSet).2 (integrableOn_const (C := M) ?_ ?_)
      · dsimp only [S]
        rw [Measure.prod_prod]
        refine ENNReal.mul_ne_top ?_ (isCompact_closedBall 0 δ).measure_lt_top.ne
        exact (Measure.restrict_apply_le _ _).trans_lt isCompact_Icc.measure_lt_top |>.ne
      · exact eNorm_ne_top
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)] with p hp
      by_cases hy : p.2 ∈ closedBall (0 : ι → ℂ) δ
      · have hpS : p ∈ S := ⟨Ioc_subset_Icc_self hp, hy⟩
        rw [indicator_of_mem hpS]
        exact hM p hpS
      · change ‖pshRadKern δ p.2 * F p.1 p.2‖ ≤ S.indicator (fun _ ↦ M) p
        rw [pshRadKern_eq_zero_of_notMem hδ hy, zero_mul, norm_zero]
        by_cases hpS : p ∈ S
        · rw [indicator_of_mem hpS]
          exact (norm_nonneg _).trans (hM p hpS)
        · rw [indicator_of_notMem hpS]
  have hφ_le_sm : ∀ z ∈ W, φ z ≤ φ_sm z := fun z hz ↦ by
    have hrot (θ : ℝ) : φ_sm z =
        ∫ y : ι → ℂ, pshRadKern δ y * g (z - circleMap 0 1 θ • y) ∂volume := by
      have hnorm1 : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
      have hne : circleMap 0 1 θ ≠ 0 := by intro h0; simp [h0] at hnorm1
      let eθ : (ι → ℂ) ≃ₜ (ι → ℂ) :=
        { toFun := fun y ↦ circleMap 0 1 θ • y
          invFun := fun y ↦ (circleMap 0 1 θ)⁻¹ • y
          left_inv := fun y ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          right_inv := fun y ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
          continuous_toFun := continuous_const_smul _
          continuous_invFun := continuous_const_smul _ }
      have hmp := volume_preserving_unit_smul (ι := ι) hnorm1
      rw [hφ_sm_eq, ← hmp.integral_comp eθ.measurableEmbedding (fun y ↦ pshRadKern δ y * g (z - y))]
      exact integral_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [pshRadKern_smul_unit δ hnorm1])
    have havg : φ_sm z = (2 * Real.pi)⁻¹ *
        ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (∫ y : ι → ℂ, pshRadKern δ y * g (z - circleMap 0 1 θ • y) ∂volume) ∂volume := by
      simp_rw [← hrot]
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero,
        ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
    have hswap : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (∫ y : ι → ℂ, pshRadKern δ y * g (z - circleMap 0 1 θ • y) ∂volume) ∂volume =
        ∫ y : ι → ℂ,
          (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            pshRadKern δ y * g (z - circleMap 0 1 θ • y) ∂volume) ∂volume :=
      MeasureTheory.integral_integral_swap (hprod_int (fun θ y ↦ g (z - circleMap 0 1 θ • y))
        (hg_cont.comp (continuous_const.sub
          (((continuous_circleMap 0 1).comp continuous_fst).smul continuous_snd))))
    rw [havg, hswap, ← integral_const_mul]
    have hrew : (fun y : ι → ℂ ↦ (2 * Real.pi)⁻¹ *
          ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            pshRadKern δ y * g (z - circleMap 0 1 θ • y) ∂volume) =
        fun y : ι → ℂ ↦ pshRadKern δ y * Real.circleAverage (fun ζ : ℂ ↦ g (z + ζ • (-y))) 0 1 := by
      ext y
      rw [integral_const_mul, Real.circleAverage_def, smul_eq_mul,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      simp only [smul_neg, sub_eq_add_neg]
      ring
    rw [hrew]
    have hint_lhs : Integrable (fun y : ι → ℂ ↦ pshRadKern δ y * φ z) volume :=
      ((contDiff_pshRadKern δ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_pshRadKern hδ)).mul_const (φ z)
    have hint_rhs : Integrable (fun y : ι → ℂ ↦
        pshRadKern δ y * Real.circleAverage (fun ζ : ℂ ↦ g (z + ζ • (-y))) 0 1) volume := by
      have hcont_avg : Continuous (fun y : ι → ℂ ↦
          Real.circleAverage (fun ζ : ℂ ↦ g (z + ζ • (-y))) 0 1) := by
        simp_rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le Real.two_pi_pos.le]
        refine continuous_const.mul ?_
        obtain ⟨Mg, hMg⟩ := hg_cont.norm.bddAbove_range_of_hasCompactSupport hg_cpt.norm
        refine MeasureTheory.continuous_of_dominated
          (bound := fun _ : ℝ ↦ max 0 Mg)
          (fun y ↦ (hg_cont.comp (continuous_const.add
            ((continuous_circleMap 0 1).smul continuous_const))).aestronglyMeasurable)
          (fun y ↦ .of_forall fun θ ↦ (hMg ⟨_, rfl⟩).trans (le_max_right _ _))
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (by simp))
          (.of_forall fun θ ↦ hg_cont.comp (continuous_const.add
            ((continuous_const_smul _).comp continuous_neg)))
      exact ((contDiff_pshRadKern δ).continuous.mul hcont_avg).integrable_of_hasCompactSupport
        (hasCompactSupport_pshRadKern hδ).mul_right
    calc φ z = ∫ y : ι → ℂ, pshRadKern δ y * φ z ∂volume := by
          rw [integral_mul_const, integral_pshRadKern hδ, one_mul]
      _ ≤ ∫ y : ι → ℂ, pshRadKern δ y *
            Real.circleAverage (fun ζ : ℂ ↦ g (z + ζ • (-y))) 0 1 ∂volume := by
          refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
          by_cases hy : y ∈ closedBall (0 : ι → ℂ) δ
          · refine mul_le_mul_of_nonneg_left ?_ (pshRadKern_nonneg hδ y)
            have hdiscL : (fun ζ : ℂ ↦ z + ζ • (-y)) '' closedBall (0 : ℂ) 1 ⊆ L := by
              rintro _ ⟨ζ, hζ, rfl⟩
              dsimp only
              rw [smul_neg, ← sub_eq_add_neg]
              refine hmem_L hz ?_
              rw [norm_smul]
              exact (mul_le_of_le_one_left (norm_nonneg y) (mem_closedBall_zero_iff.1 hζ)).trans
                (mem_closedBall_zero_iff.1 hy)
            have hca_eq : Real.circleAverage (fun ζ : ℂ ↦ g (z + ζ • (-y))) 0 1 =
                Real.circleAverage (fun ζ : ℂ ↦ φ (z + ζ • (-y))) 0 1 := by
              rw [Real.circleAverage_def, Real.circleAverage_def]
              congr 1
              refine intervalIntegral.integral_congr fun θ _ ↦ hg_eq_on_L _ (hdiscL ⟨_, ?_, rfl⟩)
              rw [mem_closedBall_zero_iff]
              simp [circleMap]
            rw [hca_eq]
            exact hφ_psh.le_circleAverage hφ_cont (hWΩ hz) (hdiscL.trans hLΩ)
          · simp [pshRadKern_eq_zero_of_notMem hδ hy]
  have hφ_sm_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (φ_sm z : EReal)) W := by
    rw [Complex.isPlurisubharmonicOn_coe_iff hφ_sm_cinf.continuous.continuousOn]
    intro z hz v hdiscW
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp_rw [hφ_sm_eq]
    have hswap : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (∫ y : ι → ℂ, pshRadKern δ y * g ((z + circleMap 0 1 θ • v) - y) ∂volume) ∂volume =
        ∫ y : ι → ℂ,
          (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            pshRadKern δ y * g ((z + circleMap 0 1 θ • v) - y) ∂volume) ∂volume :=
      MeasureTheory.integral_integral_swap (hprod_int
        (fun θ y ↦ g ((z + circleMap 0 1 θ • v) - y))
        (hg_cont.comp (((continuous_const.add
          (((continuous_circleMap 0 1).comp continuous_fst).smul continuous_const))).sub
          continuous_snd)))
    rw [hswap, ← integral_const_mul]
    have hrew : (fun y : ι → ℂ ↦ (2 * Real.pi)⁻¹ *
          ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            pshRadKern δ y * g ((z + circleMap 0 1 θ • v) - y) ∂volume) =
        fun y : ι → ℂ ↦ pshRadKern δ y *
          Real.circleAverage (fun ζ : ℂ ↦ g ((z - y) + ζ • v)) 0 1 := by
      ext y
      rw [integral_const_mul, Real.circleAverage_def, smul_eq_mul,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      simp only [add_sub_right_comm]
      ring
    rw [hrew]
    have hint_lhs : Integrable (fun y : ι → ℂ ↦ pshRadKern δ y * g (z - y)) volume :=
      ((contDiff_pshRadKern δ).continuous.mul (hg_cont.comp (continuous_const.sub continuous_id)))
        |>.integrable_of_hasCompactSupport (hasCompactSupport_pshRadKern hδ).mul_right
    have hint_rhs : Integrable (fun y : ι → ℂ ↦
        pshRadKern δ y * Real.circleAverage (fun ζ : ℂ ↦ g ((z - y) + ζ • v)) 0 1) volume := by
      obtain ⟨Mg, hMg⟩ := hg_cont.norm.bddAbove_range_of_hasCompactSupport hg_cpt.norm
      have hcont_avg : Continuous (fun y : ι → ℂ ↦
          Real.circleAverage (fun ζ : ℂ ↦ g ((z - y) + ζ • v)) 0 1) := by
        simp_rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le Real.two_pi_pos.le]
        refine continuous_const.mul (MeasureTheory.continuous_of_dominated
          (bound := fun _ : ℝ ↦ max 0 Mg)
          (fun y ↦ (hg_cont.comp (continuous_const.add
            ((continuous_circleMap 0 1).smul continuous_const))).aestronglyMeasurable)
          (fun y ↦ .of_forall fun θ ↦ (hMg ⟨_, rfl⟩).trans (le_max_right _ _))
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (by simp))
          (.of_forall fun θ ↦ hg_cont.comp ((continuous_const.sub continuous_id).add
            continuous_const)))
      exact ((contDiff_pshRadKern δ).continuous.mul hcont_avg).integrable_of_hasCompactSupport
        (hasCompactSupport_pshRadKern hδ).mul_right
    refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
    by_cases hy : y ∈ closedBall (0 : ι → ℂ) δ
    · refine mul_le_mul_of_nonneg_left ?_ (pshRadKern_nonneg hδ y)
      have hdiscL : (fun ζ : ℂ ↦ (z - y) + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ L := by
        rintro _ ⟨ζ, hζ, rfl⟩
        dsimp only
        rw [← add_sub_right_comm]
        exact hmem_L (hdiscW ⟨ζ, hζ, rfl⟩) (mem_closedBall_zero_iff.1 hy)
      have hca_eq : Real.circleAverage (fun ζ : ℂ ↦ g ((z - y) + ζ • v)) 0 1 =
          Real.circleAverage (fun ζ : ℂ ↦ φ ((z - y) + ζ • v)) 0 1 := by
        rw [Real.circleAverage_def, Real.circleAverage_def]
        congr 1
        refine intervalIntegral.integral_congr fun θ _ ↦ hg_eq_on_L _ (hdiscL ⟨_, ?_, rfl⟩)
        rw [mem_closedBall_zero_iff]
        simp [circleMap]
      rw [hca_eq, hg_eq_on_L (z - y) (hmem_L hz (mem_closedBall_zero_iff.1 hy))]
      exact hφ_psh.le_circleAverage hφ_cont (hLΩ (hmem_L hz (mem_closedBall_zero_iff.1 hy)))
        (hdiscL.trans hLΩ)
    · simp [pshRadKern_eq_zero_of_notMem hδ hy]
  have hφ_sm_levi : ∀ z ∈ W, ∀ v : ι → ℂ, 0 ≤ (TauCeti.leviForm φ_sm z v v).re :=
    (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hW_open
      (hφ_sm_cinf.of_le (by simp)).contDiffOn).1 hφ_sm_psh
  have hφ_sm_upper : ∀ z ∈ K, φ_sm z ≤ φ z + σ := fun z hz ↦ by
    have hdiff : φ_sm z - φ z = ∫ y : ι → ℂ, pshRadKern δ y * (g (z - y) - g z) ∂volume := by
      rw [hφ_sm_eq, ← hg_eq_on_L z (hWL (hKW hz))]
      have h1 : Integrable (fun y : ι → ℂ ↦ pshRadKern δ y * g (z - y)) volume :=
        ((contDiff_pshRadKern δ).continuous.mul (hg_cont.comp (continuous_const.sub continuous_id)))
          |>.integrable_of_hasCompactSupport (hasCompactSupport_pshRadKern hδ).mul_right
      have h2 : Integrable (fun y : ι → ℂ ↦ pshRadKern δ y * g z) volume :=
        ((contDiff_pshRadKern δ).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_pshRadKern hδ)).mul_const (g z)
      calc ∫ y, pshRadKern δ y * g (z - y) ∂volume - g z
          = ∫ y, pshRadKern δ y * g (z - y) ∂volume - ∫ y, pshRadKern δ y * g z ∂volume := by
            rw [integral_mul_const, integral_pshRadKern hδ, one_mul]
        _ = ∫ y, (pshRadKern δ y * g (z - y) - pshRadKern δ y * g z) ∂volume :=
            (integral_sub h1 h2).symm
        _ = ∫ y, pshRadKern δ y * (g (z - y) - g z) ∂volume :=
            integral_congr_ae (.of_forall fun y ↦ by ring)
    have hle : φ_sm z - φ z ≤ σ := by
      rw [hdiff]
      calc ∫ y, pshRadKern δ y * (g (z - y) - g z) ∂volume
          ≤ ∫ y, pshRadKern δ y * σ ∂volume := by
            refine integral_mono
              (((contDiff_pshRadKern δ).continuous.mul
                ((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const))
                |>.integrable_of_hasCompactSupport (hasCompactSupport_pshRadKern hδ).mul_right)
              (((contDiff_pshRadKern δ).continuous.integrable_of_hasCompactSupport
                (hasCompactSupport_pshRadKern hδ)).mul_const σ) fun y ↦ ?_
            by_cases hy : y ∈ closedBall (0 : ι → ℂ) δ
            · refine mul_le_mul_of_nonneg_left ?_ (pshRadKern_nonneg hδ y)
              have hdist : dist (z - y) z < δ₁ := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                exact (mem_closedBall_zero_iff.1 hy).trans_lt hδ_lt_δ₁
              have hgd := huc hdist
              rw [Real.dist_eq] at hgd
              exact (le_abs_self _).trans hgd.le
            · simp [pshRadKern_eq_zero_of_notMem hδ hy]
        _ = σ := by rw [integral_mul_const, integral_pshRadKern hδ, one_mul]
    linarith
  exact ⟨W, φ_sm, hW_open, hKW, hWΩ, hφ_sm_cinf, hφ_le_sm, hφ_sm_upper, hφ_sm_levi⟩

end SmoothPshApprox

/-! ### 2. Polydisc Mean-Value Property and Holomorphic Weak `L²_loc` Limits -/

section HolomorphicWeakLimit

/-- **Polydisc mean-value property on `Fin n → ℂ`**: the Lebesgue integral of a holomorphic
function over a sup-norm ball `ball z r` (`0 < r`, `closedBall z r ⊆ U`) equals
`volume.real (ball z r) • F z`. -/
theorem integral_piBall_eq_volumeReal_smul :
    ∀ {n : ℕ} {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ},
      DifferentiableOn ℂ F U →
      ∀ {z : Fin n → ℂ} {r : ℝ}, 0 < r → closedBall z r ⊆ U →
        ∫ w in ball z r, F w ∂volume = volume.real (ball z r) • F z
  | 0, _, F, _, z, r, _, _ => by
      have hcongr : ∫ w in ball z r, F w ∂volume = ∫ _ in ball z r, F z ∂volume :=
        setIntegral_congr_fun measurableSet_ball fun w _ ↦ congrArg F (Subsingleton.elim w z)
      rw [hcongr, setIntegral_const]
  | n + 1, U, F, hF, z, r, hr, hcb => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1))
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
      have hsymm_eq (w0 : ℂ) (w' : Fin n → ℂ) : e.symm (w0, w') = Fin.cons w0 w' := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
      have hpre_ball : e ⁻¹' (ball (z 0) r ×ˢ ball (Fin.tail z) r) = ball z r := by
        ext w
        simp only [Set.mem_preimage, Set.mem_prod, mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_succ]
        rfl
      have hpre_cb : e ⁻¹' (closedBall (z 0) r ×ˢ closedBall (Fin.tail z) r) = closedBall z r := by
        ext w
        simp only [Set.mem_preimage, Set.mem_prod, mem_closedBall, dist_pi_le_iff hr.le,
          Fin.forall_fin_succ]
        rfl
      have hcons_mem_cb {w0 : ℂ} {w' : Fin n → ℂ} (hw0 : w0 ∈ closedBall (z 0) r)
          (hw' : w' ∈ closedBall (Fin.tail z) r) : Fin.cons w0 w' ∈ closedBall z r := by
        rw [← hpre_cb, Set.mem_preimage]
        simpa [e] using And.intro hw0 hw'
      have hvol : volume.real (ball z r) =
          volume.real (ball (z 0) r) * volume.real (ball (Fin.tail z) r) := by
        rw [Measure.real, ← hpre_ball, hmp.measure_preimage
          (measurableSet_ball.prod measurableSet_ball).nullMeasurableSet,
          Measure.prod_prod, ENNReal.toReal_mul]
        rfl
      have hcons_cont :
          Continuous (fun p : ℂ × (Fin n → ℂ) ↦ Fin.cons (α := fun _ ↦ ℂ) p.1 p.2) :=
        continuous_pi fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact continuous_fst
          · exact (continuous_apply j).comp continuous_snd
      have hint_prod : IntegrableOn (fun p : ℂ × (Fin n → ℂ) ↦ F (e.symm p))
          (ball (z 0) r ×ˢ ball (Fin.tail z) r) (volume.prod volume) := by
        have hcomp_cont : ContinuousOn (fun p : ℂ × (Fin n → ℂ) ↦ F (e.symm p))
            (closedBall (z 0) r ×ˢ closedBall (Fin.tail z) r) :=
          (hF.continuousOn.comp hcons_cont.continuousOn
            (s := closedBall (z 0) r ×ˢ closedBall (Fin.tail z) r) fun p hp ↦
              hcb (hcons_mem_cb hp.1 hp.2)).congr fun p _ ↦ by
            rw [Function.comp_apply, hsymm_eq p.1 p.2]
        exact (hcomp_cont.integrableOn_compact
          ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).mono_set
          (prod_mono ball_subset_closedBall ball_subset_closedBall)
      have hstep1 : ∫ w in ball z r, F w ∂volume =
          ∫ p in ball (z 0) r ×ˢ ball (Fin.tail z) r, F (e.symm p) ∂(volume.prod volume) := by
        have h := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ F (e.symm p))
          (ball (z 0) r ×ˢ ball (Fin.tail z) r)
        rw [hpre_ball] at h
        rw [← h]
        exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ by simp
      have hstep2 :
          ∫ p in ball (z 0) r ×ˢ ball (Fin.tail z) r, F (e.symm p) ∂(volume.prod volume) =
            ∫ w0 in ball (z 0) r,
              (∫ w' in ball (Fin.tail z) r, F (Fin.cons w0 w') ∂volume) ∂volume := by
        rw [MeasureTheory.setIntegral_prod _ hint_prod]
        refine setIntegral_congr_fun measurableSet_ball fun w0 _ ↦
          setIntegral_congr_fun measurableSet_ball fun w' _ ↦ by rw [hsymm_eq]
      have hinner (w0 : ℂ) (hw0 : w0 ∈ ball (z 0) r) :
          ∫ w' in ball (Fin.tail z) r, F (Fin.cons w0 w') ∂volume =
            volume.real (ball (Fin.tail z) r) • F (Fin.cons w0 (Fin.tail z)) := by
        have hmap_diff :
            Differentiable ℂ (fun w' : Fin n → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) w0 w') :=
          differentiable_pi.2 fun i ↦ Fin.cases (differentiable_const w0)
            (fun j ↦ differentiable_apply j) i
        have hslice_diff : DifferentiableOn ℂ (fun w' : Fin n → ℂ ↦ F (Fin.cons w0 w'))
            (closedBall (Fin.tail z) r) :=
          hF.comp hmap_diff.differentiableOn fun w' hw' ↦
            hcb (hcons_mem_cb (ball_subset_closedBall hw0) hw')
        exact integral_piBall_eq_volumeReal_smul hslice_diff hr Subset.rfl
      have houter : ∫ w0 in ball (z 0) r, F (Fin.cons w0 (Fin.tail z)) ∂volume =
          volume.real (ball (z 0) r) • F z := by
        have hmap_diff :
            Differentiable ℂ (fun w0 : ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) w0 (Fin.tail z)) :=
          differentiable_pi.2 fun i ↦ Fin.cases differentiable_id
            (fun j ↦ differentiable_const (Fin.tail z j)) i
        have h1d_diff : DifferentiableOn ℂ (fun w0 : ℂ ↦ F (Fin.cons w0 (Fin.tail z)))
            (closedBall (z 0) r) :=
          hF.comp hmap_diff.differentiableOn fun w0 hw0 ↦
            hcb (hcons_mem_cb hw0 (mem_closedBall_self hr.le))
        have h1d := Complex.integral_ball_eq_measureReal_smul volume h1d_diff Subset.rfl
        have hz_eq : Fin.cons (z 0) (Fin.tail z) = z := by
          ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        simpa only [hz_eq] using h1d
      rw [hstep1, hstep2, setIntegral_congr_fun measurableSet_ball hinner, integral_smul, houter,
        hvol, smul_smul, mul_comm]

/-- **Holomorphic weak `L²_loc` compactness with hyperplane preservation**: given holomorphic
functions `F_k` along an increasing open exhaustion `U_k ↑ U ⊆ Fin (n + 1) → ℂ` taking fixed
values `f z'` on the hyperplane `z 0 = 0` and satisfying compact-set weighted `L²` bounds
`≤ B_k → B`, there exists a holomorphic limit `F` on `U` with `F (Fin.cons 0 z') = f z'` and
`∫ z in U, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ B`. -/
theorem exists_holomorphic_limit_of_weak_l2_bdd {n : ℕ}
    {U : Set (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    {U_seq : ℕ → Set (Fin (n + 1) → ℂ)} (hU_open : ∀ k, IsOpen (U_seq k))
    (hU_mono : Monotone U_seq) (hU_union : (⋃ k, U_seq k) = U)
    {φ : (Fin (n + 1) → ℂ) → ℝ} (hφ : ContinuousOn φ U)
    {f : (Fin n → ℂ) → ℂ} {F_seq : ℕ → (Fin (n + 1) → ℂ) → ℂ}
    (hF_holo : ∀ k, DifferentiableOn ℂ (F_seq k) (U_seq k))
    (hF_slice : ∀ k (z' : Fin n → ℂ), Fin.cons (0 : ℂ) z' ∈ U_seq k →
      F_seq k (Fin.cons 0 z') = f z')
    {B : ℝ} (hB : 0 ≤ B) {B_seq : ℕ → ℝ} (hB_lim : Tendsto B_seq atTop (𝓝 B))
    (hF_bdd : ∀ C : Set (Fin (n + 1) → ℂ), IsCompact C → C ⊆ U →
      ∀ᶠ k in atTop, C ⊆ U_seq k ∧
        ∫ z in C, ‖F_seq k z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ B_seq k) :
    ∃ F : (Fin (n + 1) → ℂ) → ℂ,
      DifferentiableOn ℂ F U ∧
      (∀ z' : Fin n → ℂ, Fin.cons (0 : ℂ) z' ∈ U → F (Fin.cons 0 z') = f z') ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-φ z)) U volume ∧
      ∫ z in U, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ B := by
  obtain ⟨K, hK_mono, hK_cpt, hK_sub, _, hK_union, hK_cov⟩ :=
    Complex.exists_compact_exhaustion_open hU
  have hB_ev : ∀ᶠ k in atTop, B_seq k ≤ B + 1 :=
    (hB_lim.eventually (Iio_mem_nhds (lt_add_one B))).mono fun _ h ↦ h.le
  have hKm_data (m : ℕ) :
      ∃ (Nm : ℕ) (Mm : ℝ), ∀ k ≥ Nm,
        K m ⊆ U_seq k ∧
        MemLp (F_seq k) 2 (volume.restrict (K m)) ∧
        ∫ z in K m, ‖F_seq k z‖ ^ 2 ∂volume ≤ Mm := by
    obtain ⟨Nm, hNm⟩ := Filter.eventually_atTop.1 ((hF_bdd (K m) (hK_cpt m) (hK_sub m)).and hB_ev)
    obtain ⟨Mφ, hMφ⟩ := (hK_cpt m).exists_bound_of_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.mono (hK_sub m)))
    refine ⟨Nm, max 0 Mφ * (B + 1), fun k hk ↦ ?_⟩
    obtain ⟨⟨hsub_k, hwt_k⟩, hBk_le⟩ := hNm k hk
    have hcont_k : ContinuousOn (F_seq k) (K m) := (hF_holo k).continuousOn.mono hsub_k
    have hmem_k : MemLp (F_seq k) 2 (volume.restrict (K m)) := by
      have : Fact ((volume : Measure (Fin (n + 1) → ℂ)) (K m) < (∞ : ℝ≥0∞)) :=
        ⟨(hK_cpt m).measure_lt_top⟩
      obtain ⟨CF, hCF⟩ := (hK_cpt m).exists_bound_of_continuousOn hcont_k
      exact MemLp.of_bound (hcont_k.aestronglyMeasurable (hK_cpt m).isClosed.measurableSet) CF
        ((ae_restrict_iff' (hK_cpt m).isClosed.measurableSet).2 (.of_forall hCF))
    have hsq_int : IntegrableOn (fun z ↦ ‖F_seq k z‖ ^ 2) (K m) volume :=
      (memLp_two_iff_integrable_sq_norm hmem_k.aestronglyMeasurable).1 hmem_k
    have hwt_int : IntegrableOn (fun z ↦ ‖F_seq k z‖ ^ 2 * Real.exp (-φ z)) (K m) volume :=
      ((hcont_k.norm.pow 2).mul
        (Real.continuous_exp.comp_continuousOn (hφ.mono (hK_sub m)).neg)).integrableOn_compact
        (hK_cpt m)
    have hle_k : ∫ z in K m, ‖F_seq k z‖ ^ 2 ∂volume ≤ max 0 Mφ * (B + 1) := by
      have hmono := setIntegral_mono_on hsq_int (hwt_int.const_mul (max 0 Mφ))
        (hK_cpt m).isClosed.measurableSet fun z hz ↦ by
          have hexp_le : Real.exp (φ z) ≤ max 0 Mφ := by
            have hb := hMφ z hz
            dsimp only [Function.comp_apply] at hb
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hb
            exact hb.trans (le_max_right _ _)
          have h1 : ‖F_seq k z‖ ^ 2 = Real.exp (φ z) * (‖F_seq k z‖ ^ 2 * Real.exp (-φ z)) := by
            have he : Real.exp (φ z) * Real.exp (-φ z) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            linear_combination -‖F_seq k z‖ ^ 2 * he
          conv_lhs => rw [h1]
          exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (hwt_k.trans hBk_le) (le_max_left _ _))
    exact ⟨hsub_k, hmem_k, hle_k⟩
  choose N M hNM using hKm_data
  obtain ⟨u_lim, σ, hσ_mono, hu_loc, hu_mem, hweak_Km, hweak_test⟩ :=
    Complex.exists_weak_l2_loc_subseq (α := Unit) (μ := volume) hU hK_mono hK_cpt hK_sub hK_union
      hK_cov (u := fun k _ ↦ F_seq k) (M := M) (N := N)
      fun m k hk _ ↦ ⟨(hNM m k hk).2.1, (hNM m k hk).2.2⟩
  have hu_weak_zero : Complex.HasWeakDelBarOn volume U (u_lim ()) 0 := by
    refine ⟨hu_loc (), fun _ ↦ locallyIntegrableOn_zero, fun η hη hηc hηU j ↦ ?_⟩
    obtain ⟨s, hs⟩ := hηc.elim_finite_subcover U_seq hU_open (hU_union.symm ▸ hηU)
    let k₀ : ℕ := s.sup id
    have hsub_ge (k : ℕ) (hk : k₀ ≤ k) : tsupport η ⊆ U_seq k := fun z hz ↦ by
      obtain ⟨i, hi_s, hzi⟩ := mem_iUnion₂.1 (hs hz)
      exact hU_mono ((Finset.le_sup (f := id) hi_s).trans hk) hzi
    have hdbar_cont : Continuous fun z ↦ TauCeti.conjWirtingerDeriv η z (Pi.single j 1) := by
      have hdf := (hη.of_le (by simp)).continuous_fderiv one_ne_zero
      simp only [TauCeti.conjWirtingerDeriv_apply]
      exact (((hdf.clm_apply continuous_const).add
        ((hdf.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)
    have hdbar_ts :
        tsupport (fun z ↦ TauCeti.conjWirtingerDeriv η z (Pi.single j 1)) ⊆ tsupport η :=
      closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz <| by
        change TauCeti.conjWirtingerDeriv η z (Pi.single j 1) = 0
        rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq,
          TauCeti.conjWirtingerDeriv_apply]
        simp) (isClosed_tsupport η)
    have hdbar_cpt : HasCompactSupport fun z ↦ TauCeti.conjWirtingerDeriv η z (Pi.single j 1) :=
      HasCompactSupport.of_support_subset_isCompact hηc ((subset_tsupport _).trans hdbar_ts)
    have hlim := hweak_test () _ hdbar_cont hdbar_cpt (hdbar_ts.trans hηU)
    have hev0 : ∀ᶠ k in atTop,
        ∫ z, F_seq (σ k) z * TauCeti.conjWirtingerDeriv η z (Pi.single j 1) ∂volume = 0 :=
      (Filter.eventually_ge_atTop k₀).mono fun k hk ↦ by
        have hwk := (hF_holo (σ k)).hasWeakDelBarOn_zero (μ := volume) (hU_open (σ k))
        have h0 := hwk.2.2 η hη hηc (hsub_ge (σ k) (hk.trans (hσ_mono.id_le k))) j
        simpa using h0
    have hval0 : ∫ z, u_lim () z * TauCeti.conjWirtingerDeriv η z (Pi.single j 1) ∂volume = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
    simp [hval0]
  obtain ⟨F, hF_diff, huF_ae⟩ := hu_weak_zero.exists_differentiableOn_ae_eq hU
  have hF_mem_Km (m : ℕ) : MemLp F 2 (volume.restrict (K m)) :=
    (hu_mem m ()).ae_eq (huF_ae.filter_mono (ae_mono (Measure.restrict_mono (hK_sub m) le_rfl)))
  have hF_slice_eq : ∀ z' : Fin n → ℂ, Fin.cons (0 : ℂ) z' ∈ U → F (Fin.cons 0 z') = f z' := by
    intro z' hz'
    set z : Fin (n + 1) → ℂ := Fin.cons 0 z'
    obtain ⟨r, hr, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz')
    obtain ⟨m, hm⟩ := hK_cov (closedBall z r) hcb (isCompact_closedBall z r)
    have hball_sub : ball z r ⊆ K m := ball_subset_closedBall.trans hm
    let g : (Fin (n + 1) → ℂ) → ℂ := (ball z r).indicator fun _ ↦ (1 : ℂ)
    have hg_mem : MemLp g 2 (volume.restrict (K m)) := by
      have : Fact ((volume : Measure (Fin (n + 1) → ℂ)) (K m) < (∞ : ℝ≥0∞)) :=
        ⟨(hK_cpt m).measure_lt_top⟩
      exact MemLp.of_bound
        ((aestronglyMeasurable_indicator_iff measurableSet_ball).2 aestronglyMeasurable_const) 1
        (.of_forall fun w ↦ by by_cases hw : w ∈ ball z r <;> simp [g, hw])
    have hlim := hweak_Km m () g hg_mem
    have hpair_eq (q : (Fin (n + 1) → ℂ) → ℂ) :
        ∫ w in K m, conj (g w) * q w ∂volume = ∫ w in ball z r, q w ∂volume := by
      have hind : (fun w ↦ conj (g w) * q w) = (ball z r).indicator q := by
        ext w; by_cases hw : w ∈ ball z r <;> simp [g, hw]
      rw [hind, integral_indicator measurableSet_ball,
        Measure.restrict_restrict_of_subset hball_sub]
    have hlim_ball :
        Tendsto (fun k ↦ ∫ w in ball z r, F_seq (σ k) w ∂volume) atTop
          (𝓝 (∫ w in ball z r, F w ∂volume)) := by
      have hFu : ∫ w in ball z r, u_lim () w ∂volume = ∫ w in ball z r, F w ∂volume :=
        integral_congr_ae (huF_ae.filter_mono
          (ae_mono (Measure.restrict_mono (hball_sub.trans (hK_sub m)) le_rfl)))
      simpa only [hpair_eq, hFu] using hlim
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (hF_bdd (closedBall z r)
      (isCompact_closedBall z r) hcb)
    have hev_val : ∀ᶠ k in atTop,
        ∫ w in ball z r, F_seq (σ k) w ∂volume = volume.real (ball z r) • f z' :=
      (Filter.eventually_ge_atTop k₀).mono fun k hk ↦ by
        have hcb_k : closedBall z r ⊆ U_seq (σ k) := (hk₀ (σ k) (hk.trans (hσ_mono.id_le k))).1
        rw [integral_piBall_eq_volumeReal_smul (hF_holo (σ k)) hr hcb_k,
          hF_slice (σ k) z' (hcb_k (mem_closedBall_self hr.le))]
    have hRHS_val : ∫ w in ball z r, F w ∂volume = volume.real (ball z r) • F z :=
      integral_piBall_eq_volumeReal_smul hF_diff hr hcb
    have heq_smul : volume.real (ball z r) • F z = volume.real (ball z r) • f z' := by
      rw [← hRHS_val]
      exact tendsto_nhds_unique hlim_ball
        (tendsto_const_nhds.congr' (hev_val.mono fun _ h ↦ h.symm))
    have hvol_pos : 0 < volume.real (ball z r) :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.2 hr)).ne'
        measure_ball_lt_top.ne
    exact smul_right_injective ℂ hvol_pos.ne' heq_smul
  have hKm_bound (m : ℕ) : ∫ z in K m, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ B := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hBε : ∀ᶠ k in atTop, B_seq (σ k) ≤ B + ε :=
      ((hB_lim.comp hσ_mono.tendsto_atTop).eventually
        (Iio_mem_nhds (lt_add_of_pos_right B hε))).mono fun _ h ↦ h.le
    have hmem_ev : ∀ᶠ k in atTop, ∀ _ : Unit, MemLp (F_seq (σ k)) 2 (volume.restrict (K m)) :=
      (Filter.eventually_ge_atTop (N m)).mono fun k hk _ ↦
        (hNM m (σ k) (hk.trans (hσ_mono.id_le k))).2.1
    have hbdd_ev : ∀ᶠ k in atTop,
        ∑ _ : Unit, ∫ z in K m, ‖F_seq (σ k) z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ B + ε := by
      have h1 := (hσ_mono.tendsto_atTop.eventually (hF_bdd (K m) (hK_cpt m) (hK_sub m))).and hBε
      filter_upwards [h1] with k ⟨⟨_, hwt⟩, hBk⟩
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul] using
        hwt.trans hBk
    have hweak_F (a : Unit) (g : (Fin (n + 1) → ℂ) → ℂ) (hg : MemLp g 2 (volume.restrict (K m))) :
        Tendsto (fun k ↦ ∫ z in K m, conj (g z) * F_seq (σ k) z ∂volume) atTop
          (𝓝 (∫ z in K m, conj (g z) * F z ∂volume)) := by
      have heq_target : ∫ z in K m, conj (g z) * u_lim () z ∂volume =
          ∫ z in K m, conj (g z) * F z ∂volume :=
        integral_congr_ae ((huF_ae.filter_mono
          (ae_mono (Measure.restrict_mono (hK_sub m) le_rfl))).mono fun z hz ↦ by
            dsimp only; rw [hz])
      simpa only [heq_target] using hweak_Km m () g hg
    have hlsc := Complex.sum_integral_norm_sq_exp_neg_le_of_weak_tendsto_weight (α := Unit)
      (μ := volume) (hK_cpt m) (hφ.mono (hK_sub m)) (ρ_seq := fun _ ↦ φ)
      (.of_forall fun _ ↦ hφ.mono (hK_sub m)) (fun _ _ ↦ tendsto_const_nhds)
      (u_seq := fun k _ ↦ F_seq (σ k)) (u := fun _ ↦ F) (fun _ ↦ hF_mem_Km m) hmem_ev hweak_F
      (by linarith) hbdd_ev
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul] using hlsc
  obtain ⟨hint_U, hle_U⟩ :=
    Complex.integrableOn_and_integral_sum_norm_sq_exp_neg_le_of_compact_exhaustion (α := Unit)
      (μ := volume) hU hK_mono hK_cpt hK_sub hK_union hφ (u := fun _ ↦ F)
      (fun m _ ↦ hF_mem_Km m) hB fun m ↦ by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul] using
          hKm_bound m
  refine ⟨F, hF_diff, hF_slice_eq, ?_, ?_⟩
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul] using hint_U
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul] using hle_U

end HolomorphicWeakLimit

end PaperLib.SeveralComplexVariables
