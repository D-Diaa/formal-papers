module

public import
  PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ZeroSlicePlane
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ZeroSliceVorticity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Zero-Component Velocity Slice $L^\infty_x L^4_t$ Estimate

Combines the $L^\infty$ vorticity bound (`ZeroSliceVorticity`) with the planar Cauchy–Pompeiu and
1D vertical FTC bounds (`ZeroSlicePlane`) on spatial mollifications to prove
`ae_norm_le_phi_of_zero_comp`: $\|v(x, t)\| \le C_{\mathrm{lin}} + C_{\mathrm{pow}} g_H(t)^{1/4}$
a.e. on $Q_{19/32}$ with $g_H \in L^1((-(19/32)^2, 0))$.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open PaperLib.Analysis.IncompressibleNavierStokesRegularity
open EuclideanSpace MeasureTheory Metric Set Filter Topology Complex Function TauCeti
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 4. Spatial mollification bounds and `v ∈ L^\infty_x L^4_t` on $Q_{19/32}$ -/

private lemma setIntegral_eq_of_compl_zero {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {s t : Set α} (hst : s ⊆ t)
    {f : α → E} (hf : ∀ x ∉ s, f x = 0) : ∫ x in s, f x ∂μ = ∫ x in t, f x ∂μ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf x fun hm ↦ hx (hst hm)]

private lemma tsupport_spatialKer_sub_ball {r : ℝ} (hr : 0 < r) (hr32 : r < 1 / 32)
    {y : Vec3} (hy : y ∈ euclidBall 0 (21 / 32)) :
    tsupport (fun y' ↦ spatialKer hr (y - y')) ⊆ euclidBall 0 (11 / 16) := by
  have hsub_cb : tsupport (fun y' ↦ spatialKer hr (y - y')) ⊆ closedBall y r := by
    refine closure_minimal (fun y' hy' ↦ ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    by_contra hlt
    rw [not_le, norm_sub_rev] at hlt
    exact hy' (spatialKer_eq_zero_of_le hr hlt.le)
  refine hsub_cb.trans fun y' hy' ↦ ?_
  rw [mem_closedBall, dist_eq_norm] at hy'
  rw [mem_euclidBall_iff, dist_zero_right] at hy ⊢
  calc ‖y'‖ = ‖(y' - y) + y‖ := by simp
    _ ≤ ‖y' - y‖ + ‖y‖ := norm_add_le _ _
    _ < r + 21 / 32 := add_lt_add_of_le_of_lt hy' hy
    _ < 11 / 16 := by linarith

private lemma tsupport_spatialKer_sub_B3 {r : ℝ} (hr : 0 < r) (hr32 : r < 1 / 32)
    {y : Vec3} (hy : y ∈ euclidBall 0 (21 / 32)) :
    tsupport (fun y' ↦ spatialKer hr (y - y')) ⊆ euclidBall 0 (3 / 4) :=
  (tsupport_spatialKer_sub_ball hr hr32 hy).trans (ball_subset_ball (by norm_num))

private lemma hasCompactSupport_spatialKer_sub {r : ℝ} (hr : 0 < r) (y : Vec3) :
    HasCompactSupport (fun y' ↦ spatialKer hr (y - y')) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y r) fun y' hy' ↦ ?_
  rw [mem_closedBall, dist_eq_norm]
  by_contra hlt
  rw [not_le, norm_sub_rev] at hlt
  exact hy' (spatialKer_eq_zero_of_le hr hlt.le)

private lemma setIntegral_spatialKer_sub_le_one {r : ℝ} (hr : 0 < r)
    (S : Set Vec3) (y : Vec3) : ∫ x in S, spatialKer hr (y - x) ≤ 1 := by
  have hcont : Continuous (fun x ↦ spatialKer hr (y - x)) :=
    (contDiff_spatialKer hr).continuous.comp (continuous_const.sub continuous_id)
  have hint_full : Integrable (fun x ↦ spatialKer hr (y - x)) volume :=
    hcont.integrable_of_hasCompactSupport (hasCompactSupport_spatialKer_sub hr y)
  calc ∫ x in S, spatialKer hr (y - x)
      ≤ ∫ x : Vec3, spatialKer hr (y - x) :=
        setIntegral_le_integral hint_full (Eventually.of_forall fun _ ↦ spatialKer_nonneg hr _)
    _ = ∫ x : Vec3, spatialKer hr x := by
        simpa using integral_sub_left_eq_self (spatialKer hr) volume y
    _ = 1 := integral_spatialKer hr

private lemma weakVelGrad_coord_ibp {B : Set Vec3} (hB : IsOpen B)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} (hw : HasWeakVelGradOn B w G)
    (i j : Fin 3) {η : Vec3 → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ B) :
    ∫ x in B, w x i * fderiv ℝ η x (single j 1) = -∫ x in B, G x i j * η x := by
  have hcomp := congrArg (fun a : Vec3 ↦ a j) (hw.2.2 i η hη hη_cs hη_sub)
  let φ_tf : 𝓓(⟨B, hB⟩, ℝ) := ⟨η, hη, hη_cs, hη_sub⟩
  have hintL : IntegrableOn (fun x ↦ w x i • ∇ η x) B volume := by
    have hwi : LocallyIntegrableOn (fun x ↦ w x i) B volume := fun x hx ↦
      let ⟨s, hs, hi⟩ := hw.1 x hx; ⟨s, hs, (integrable_piLp_iff.mp hi) i⟩
    refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
      by_contra hn
      exact hx (by simp [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hn (hη_sub hm)])).mpr
        (integrable_piLp_iff.mpr fun m ↦ ?_)
    have heq : (fun x ↦ (w x i • ∇ η x) m) =
        fun x ↦ lineDeriv ℝ (φ_tf : Vec3 → ℝ) x (single m 1) • w x i :=
      funext fun x ↦ by
        change w x i * ∇ η x m = lineDeriv ℝ η x (single m 1) * w x i
        rw [((hη.differentiable (by simp)) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
          PiLp.inner_apply]
        simp [mul_comm]
    rw [heq]
    exact TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (Ω := ⟨B, hB⟩) hwi φ_tf (single m 1)
  have hintR : IntegrableOn (fun x ↦ η x • WithLp.toLp 2 (G x i)) B volume := by
    have hGi : LocallyIntegrableOn (fun x ↦ WithLp.toLp 2 (G x i)) B volume := by
      intro x hx
      choose s hs hi using fun m ↦ hw.2.1 i m x hx
      exact ⟨⋂ m, s m, Filter.iInter_mem.mpr hs,
        integrable_piLp_iff.mpr fun m ↦ (hi m).mono_set (iInter_subset s m)⟩
    refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
      by_contra hn
      exact hx (by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hn (hη_sub hm)])).mpr
        (φ_tf.integrable_smul hGi)
  rw [eval_integral_piLp (integrable_piLp_iff.mp hintL) j, PiLp.neg_apply,
    eval_integral_piLp (integrable_piLp_iff.mp hintR) j] at hcomp
  have hL' : ∫ x in B, (w x i • ∇ η x) j =
      ∫ x in B, w x i * fderiv ℝ η x (single j 1) :=
    setIntegral_congr_fun hB.measurableSet fun x _ ↦ by
      have hm : ∇ η x j = ⟪∇ η x, single j (1 : ℝ)⟫ := by rw [PiLp.inner_apply]; simp
      rw [PiLp.smul_apply, smul_eq_mul, hm, inner_gradient_left]
  have hR' : ∫ x in B, (η x • WithLp.toLp 2 (G x i)) j =
      ∫ x in B, G x i j * η x :=
    setIntegral_congr_fun hB.measurableSet fun x _ ↦ by simp [mul_comm]
  rw [hL', hR'] at hcomp
  exact hcomp

private lemma fderiv_spatialMollify_eq_spatialMollify_grad {r : ℝ} (hr : 0 < r)
    (hr32 : r < 1 / 32) {w : Vec3 → Vec3} {G : Vec3 → VelGrad3}
    (hw : HasWeakVelGradOn (euclidBall 0 (3 / 4)) w G) (i j : Fin 3)
    (hw_int : IntegrableOn (fun x ↦ w x i) (euclidBall 0 (3 / 4)) volume)
    {y : Vec3} (hy : y ∈ euclidBall 0 (21 / 32)) :
    fderiv ℝ (spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) (fun x ↦ w x i)) y
        (single j 1) =
      spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) (fun x ↦ G x i j) y := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  rw [fderiv_spatialMollify_apply (isOpen_euclidBall 0 (3 / 4)).measurableSet (spatialBump hr)
      hw_int y (single j 1),
    spatialMollify_eq_integral (isOpen_euclidBall 0 (3 / 4)).measurableSet (spatialBump hr)]
  let η : Vec3 → ℝ := fun y' ↦ spatialKer hr (y - y')
  have hη_cd : ContDiff ℝ ∞ η :=
    (contDiff_spatialKer hr).comp (contDiff_const.sub contDiff_id)
  have hη_cs : HasCompactSupport η := hasCompactSupport_spatialKer_sub hr y
  have hη_sub : tsupport η ⊆ B₃ := tsupport_spatialKer_sub_B3 hr hr32 hy
  have hibp := weakVelGrad_coord_ibp (isOpen_euclidBall 0 (3 / 4)) hw i j hη_cd hη_cs hη_sub
  calc ∫ x in B₃, -fderiv ℝ η x (single j 1) * w x i
      = -(∫ x in B₃, w x i * fderiv ℝ η x (single j 1)) := by
          rw [← integral_neg]
          refine setIntegral_congr_fun (isOpen_euclidBall 0 (3 / 4)).measurableSet fun x _ ↦ ?_
          ring
    _ = -(-∫ x in B₃, G x i j * η x) := by rw [hibp]
    _ = ∫ x in B₃, η x * G x i j := by
          rw [neg_neg]
          refine setIntegral_congr_fun (isOpen_euclidBall 0 (3 / 4)).measurableSet fun x _ ↦ ?_
          ring

private lemma div_spatialMollify_eq_zero {r : ℝ} (hr : 0 < r) (hr32 : r < 1 / 32)
    {w : Vec3 → Vec3} (hw_div : IsDistributionalDivFreeOn (euclidBall 0 (3 / 4)) w)
    (hw_int : ∀ i : Fin 3, IntegrableOn (fun x ↦ w x i) (euclidBall 0 (3 / 4)) volume)
    (hw2 : (fun x ↦ w x 2) =ᵐ[volume.restrict (euclidBall 0 (3 / 4))] 0)
    {y : Vec3} (hy : y ∈ euclidBall 0 (21 / 32)) :
    fderiv ℝ (spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) (fun x ↦ w x 0)) y
        (single 0 1) +
      fderiv ℝ (spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) (fun x ↦ w x 1)) y
        (single 1 1) = 0 := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let η : Vec3 → ℝ := fun y' ↦ spatialKer hr (y - y')
  have hη_cd : ContDiff ℝ ∞ η :=
    (contDiff_spatialKer hr).comp (contDiff_const.sub contDiff_id)
  have hη_cs : HasCompactSupport η := hasCompactSupport_spatialKer_sub hr y
  have hη_sub : tsupport η ⊆ B₃ := tsupport_spatialKer_sub_B3 hr hr32 hy
  have hdiv := hw_div.2 η hη_cd hη_cs hη_sub
  rw [fderiv_spatialMollify_apply (isOpen_euclidBall 0 (3 / 4)).measurableSet (spatialBump hr)
      (hw_int 0) y (single 0 1),
    fderiv_spatialMollify_apply (isOpen_euclidBall 0 (3 / 4)).measurableSet (spatialBump hr)
      (hw_int 1) y (single 1 1)]
  have hi0 : IntegrableOn (fun x ↦ -fderiv ℝ η x (single 0 1) * w x 0) B₃ volume := by
    have hcs0 : HasCompactSupport (fun x ↦ fderiv ℝ η x (single 0 1)) :=
      (hη_cs.fderiv ℝ).mono' fun x hx ↦ by_contra fun hn ↦
        hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn]; simp)
    obtain ⟨C, hC⟩ := hcs0.exists_bound_of_continuous
      ((hη_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact ((hw_int 0).norm.const_mul C).mono'
      ((((hη_cd.continuous_fderiv (by simp)).clm_apply
        continuous_const).neg.aestronglyMeasurable).mul (hw_int 0).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, norm_neg, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _))
  have hi1 : IntegrableOn (fun x ↦ -fderiv ℝ η x (single 1 1) * w x 1) B₃ volume := by
    have hcs1 : HasCompactSupport (fun x ↦ fderiv ℝ η x (single 1 1)) :=
      (hη_cs.fderiv ℝ).mono' fun x hx ↦ by_contra fun hn ↦
        hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn]; simp)
    obtain ⟨C, hC⟩ := hcs1.exists_bound_of_continuous
      ((hη_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact ((hw_int 1).norm.const_mul C).mono'
      ((((hη_cd.continuous_fderiv (by simp)).clm_apply
        continuous_const).neg.aestronglyMeasurable).mul (hw_int 1).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, norm_neg, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _))
  rw [← integral_add hi0 hi1]
  have hae : (fun x ↦ -fderiv ℝ η x (single 0 1) * w x 0 +
        -fderiv ℝ η x (single 1 1) * w x 1) =ᵐ[volume.restrict B₃]
      fun x ↦ -⟪w x, ∇ η x⟫ := by
    filter_upwards [hw2] with x hx2
    have hgrad : ∀ j : Fin 3, ∇ η x j = fderiv ℝ η x (single j 1) := fun j ↦ by
      have hm : ∇ η x j = ⟪∇ η x, single j (1 : ℝ)⟫ := by rw [PiLp.inner_apply]; simp
      rw [hm, inner_gradient_left]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, hgrad, hx2, Pi.zero_apply]
    ring
  rw [integral_congr_ae hae, integral_neg, hdiv, neg_zero]

private lemma spatialMollify_sq_integral_le {r : ℝ} (hr : 0 < r) {f : Vec3 → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (euclidBall 0 (3 / 4))))
    (hf_sq : IntegrableOn (fun x ↦ f x ^ 2) (euclidBall 0 (3 / 4)) volume)
    {K_bd : ℝ} (hf_bd : ∫ x in euclidBall 0 (3 / 4), f x ^ 2 ≤ K_bd) :
    ∫ y in euclidBall 0 (21 / 32),
      spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) f y ^ 2 ≤ K_bd := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let B₂₁ : Set Vec3 := euclidBall 0 (21 / 32)
  have hB₃_m : MeasurableSet B₃ := (isOpen_euclidBall 0 (3 / 4)).measurableSet
  have hB₂₁_m : MeasurableSet B₂₁ := (isOpen_euclidBall 0 (21 / 32)).measurableSet
  have hB₃_fin : volume B₃ < ⊤ := by
    dsimp [B₃]; rw [euclidBall_def]; exact measure_ball_lt_top
  have hB₂₁_fin : volume B₂₁ < ⊤ := by
    dsimp [B₂₁]; rw [euclidBall_def]; exact measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict B₃) := ⟨by simp [hB₃_fin]⟩
  have : IsFiniteMeasure (volume.restrict B₂₁) := ⟨by simp [hB₂₁_fin]⟩
  have hf_mem2 : MemLp f 2 (volume.restrict B₃) :=
    (memLp_two_iff_integrable_sq hf_m).mpr hf_sq
  have hf_int : IntegrableOn f B₃ volume :=
    (hf_mem2.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hker_cont : Continuous (spatialKer hr) := (contDiff_spatialKer hr).continuous
  obtain ⟨Mk, hMk⟩ := (hasCompactSupport_spatialKer hr).exists_bound_of_continuous hker_cont
  have hpt_y : ∀ y : Vec3,
      spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) f y ^ 2 ≤
        ∫ x in B₃, spatialKer hr (y - x) * f x ^ 2 := by
    intro y
    have hker_int : Integrable (fun x ↦ spatialKer hr (y - x)) (volume.restrict B₃) :=
      (hker_cont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (hasCompactSupport_spatialKer_sub hr y) |>.mono_measure Measure.restrict_le_self
    have ha_mem : MemLp (fun x ↦ Real.sqrt (spatialKer hr (y - x))) (ENNReal.ofReal 2)
        (volume.restrict B₃) := by
      have hm : AEStronglyMeasurable (fun x ↦ Real.sqrt (spatialKer hr (y - x)))
          (volume.restrict B₃) :=
        ((hker_cont.comp (continuous_const.sub continuous_id)).sqrt).aestronglyMeasurable
      rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hm]
      exact hker_int.congr (Eventually.of_forall fun x ↦
        (Real.sq_sqrt (spatialKer_nonneg hr _)).symm)
    have hksq_int : Integrable (fun x ↦ spatialKer hr (y - x) * f x ^ 2)
        (volume.restrict B₃) := by
      refine (hf_sq.const_mul Mk).mono'
        (((hker_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          (hf_m.pow 2))
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (spatialKer_nonneg hr _),
        Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hMk (y - x)))) (sq_nonneg _)
    have hb_mem : MemLp (fun x ↦ Real.sqrt (spatialKer hr (y - x)) * |f x|)
        (ENNReal.ofReal 2) (volume.restrict B₃) := by
      have hm : AEStronglyMeasurable (fun x ↦ Real.sqrt (spatialKer hr (y - x)) * |f x|)
          (volume.restrict B₃) :=
        ((hker_cont.comp (continuous_const.sub continuous_id)).sqrt.aestronglyMeasurable).mul
          (continuous_abs.comp_aestronglyMeasurable hf_m)
      rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hm]
      refine hksq_int.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [mul_pow, Real.sq_sqrt (spatialKer_nonneg hr _), sq_abs]
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
      (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ :
        Real.HolderConjugate (2 : ℝ) (2 : ℝ))
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      ha_mem hb_mem
    have hlhs_le : |spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) f y| ≤
        ∫ x in B₃, Real.sqrt (spatialKer hr (y - x)) *
          (Real.sqrt (spatialKer hr (y - x)) * |f x|) := by
      rw [spatialMollify_eq_integral hB₃_m (spatialBump hr)]
      have hsub_int :
          Integrable (fun x ↦ spatialKer hr (y - x) * f x) (volume.restrict B₃) := by
        refine (hf_int.norm.const_mul Mk).mono'
          (((hker_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf_m)
          (Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (spatialKer_nonneg hr _)]
        exact mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hMk (y - x))))
          (norm_nonneg _)
      calc |∫ x in B₃, spatialKer hr (y - x) * f x|
          ≤ ∫ x in B₃, |spatialKer hr (y - x) * f x| := abs_integral_le_integral_abs
        _ = ∫ x in B₃, Real.sqrt (spatialKer hr (y - x)) *
              (Real.sqrt (spatialKer hr (y - x)) * |f x|) := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [abs_mul, abs_of_nonneg (spatialKer_nonneg hr _), ← mul_assoc,
              Real.mul_self_sqrt (spatialKer_nonneg hr _)]
    have hker_le1 : ∫ x in B₃, spatialKer hr (y - x) ≤ 1 :=
      setIntegral_spatialKer_sub_le_one hr B₃ y
    have hhold_sq : (∫ x in B₃, Real.sqrt (spatialKer hr (y - x)) *
          (Real.sqrt (spatialKer hr (y - x)) * |f x|)) ^ 2 ≤
        (∫ x in B₃, spatialKer hr (y - x)) *
          (∫ x in B₃, spatialKer hr (y - x) * f x ^ 2) := by
      have heq1 : (∫ x in B₃, (Real.sqrt (spatialKer hr (y - x))) ^ 2) =
          ∫ x in B₃, spatialKer hr (y - x) :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ Real.sq_sqrt (spatialKer_nonneg hr _))
      have heq2 : (∫ x in B₃, (Real.sqrt (spatialKer hr (y - x)) * |f x|) ^ 2) =
          ∫ x in B₃, spatialKer hr (y - x) * f x ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [mul_pow, Real.sq_sqrt (spatialKer_nonneg hr _), sq_abs])
      simp only [Real.rpow_two, one_div] at hhold
      rw [heq1, heq2] at hhold
      have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))
        hhold 2
      have hnn1 : 0 ≤ ∫ x in B₃, spatialKer hr (y - x) :=
        integral_nonneg fun _ ↦ spatialKer_nonneg hr _
      have hnn2 : 0 ≤ ∫ x in B₃, spatialKer hr (y - x) * f x ^ 2 :=
        integral_nonneg fun _ ↦ mul_nonneg (spatialKer_nonneg hr _) (sq_nonneg _)
      have hrw (t : ℝ) (ht : 0 ≤ t) : (t ^ (2 : ℝ)⁻¹) ^ 2 = t := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht]
        norm_num
      rwa [mul_pow, hrw _ hnn1, hrw _ hnn2] at hsq
    calc spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) f y ^ 2
        = |spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) f y| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ x in B₃, Real.sqrt (spatialKer hr (y - x)) *
            (Real.sqrt (spatialKer hr (y - x)) * |f x|)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hlhs_le 2
      _ ≤ (∫ x in B₃, spatialKer hr (y - x)) *
            (∫ x in B₃, spatialKer hr (y - x) * f x ^ 2) := hhold_sq
      _ ≤ 1 * (∫ x in B₃, spatialKer hr (y - x) * f x ^ 2) :=
          mul_le_mul_of_nonneg_right hker_le1
            (integral_nonneg fun _ ↦ mul_nonneg (spatialKer_nonneg hr _) (sq_nonneg _))
      _ = ∫ x in B₃, spatialKer hr (y - x) * f x ^ 2 := one_mul _
  have hprod : Integrable (fun p : Vec3 × Vec3 ↦ spatialKer hr (p.1 - p.2) * f p.2 ^ 2)
      ((volume.restrict B₂₁).prod (volume.restrict B₃)) := by
    have hm : AEStronglyMeasurable
        (fun p : Vec3 × Vec3 ↦ spatialKer hr (p.1 - p.2) * f p.2 ^ 2)
        ((volume.restrict B₂₁).prod (volume.restrict B₃)) :=
      ((hker_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
        ((hf_m.pow 2).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hm_dom : AEStronglyMeasurable (fun p : Vec3 × Vec3 ↦ Mk * f p.2 ^ 2)
        ((volume.restrict B₂₁).prod (volume.restrict B₃)) :=
      ((hf_m.pow 2).const_mul Mk).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hdom : Integrable (fun p : Vec3 × Vec3 ↦ Mk * f p.2 ^ 2)
        ((volume.restrict B₂₁).prod (volume.restrict B₃)) :=
      (integrable_prod_iff hm_dom).mpr
        ⟨Eventually.of_forall fun _ ↦ hf_sq.const_mul Mk,
          by simpa only using integrable_const (∫ y in B₃, ‖Mk * f y ^ 2‖)⟩
    refine hdom.mono' hm (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (spatialKer_nonneg hr _),
      Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hMk (p.1 - p.2))))
      (sq_nonneg _)
  have hlhs_int : IntegrableOn
      (fun y ↦ spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) f y ^ 2) B₂₁ volume :=
    (((contDiff_spatialMollify hB₃_m (spatialBump hr) hf_int).continuous.pow 2).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 _)).mono_set ball_subset_closedBall
  have hker_le1_x : ∀ x : Vec3, ∫ y in B₂₁, spatialKer hr (y - x) ≤ 1 := fun x ↦ by
    have hsupp : HasCompactSupport (fun y ↦ spatialKer hr (y - x)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r)
        fun y hy ↦ ?_
      rw [mem_closedBall, dist_eq_norm]
      by_contra hlt
      rw [not_le] at hlt
      exact hy (spatialKer_eq_zero_of_le hr hlt.le)
    have hint_full : Integrable (fun y ↦ spatialKer hr (y - x)) volume :=
      (hker_cont.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport hsupp
    calc ∫ y in B₂₁, spatialKer hr (y - x)
        ≤ ∫ y : Vec3, spatialKer hr (y - x) :=
          setIntegral_le_integral hint_full
            (Eventually.of_forall fun _ ↦ spatialKer_nonneg hr _)
      _ = ∫ y : Vec3, spatialKer hr y := by
          simpa using integral_sub_right_eq_self (spatialKer hr) x
      _ = 1 := integral_spatialKer hr
  have hrhs_int : IntegrableOn
      (fun x ↦ f x ^ 2 * ∫ y in B₂₁, spatialKer hr (y - x)) B₃ volume :=
    IntegrableOn.congr_fun (Integrable.integral_prod_right hprod) (fun x _ ↦ by
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)) hB₃_m
  calc ∫ y in B₂₁, spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) f y ^ 2
      ≤ ∫ y in B₂₁, ∫ x in B₃, spatialKer hr (y - x) * f x ^ 2 :=
        setIntegral_mono_on hlhs_int hprod.integral_prod_left hB₂₁_m fun y _ ↦ hpt_y y
    _ = ∫ x in B₃, ∫ y in B₂₁, spatialKer hr (y - x) * f x ^ 2 := by
        simpa only [] using (integral_prod _ hprod).symm.trans (integral_prod_symm _ hprod)
    _ = ∫ x in B₃, f x ^ 2 * ∫ y in B₂₁, spatialKer hr (y - x) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    _ ≤ ∫ x in B₃, f x ^ 2 * 1 := by
        refine setIntegral_mono_on hrhs_int (hf_sq.mul_const 1) hB₃_m fun x _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hker_le1_x x) (sq_nonneg _)
    _ ≤ K_bd := by simpa using hf_bd

private lemma vort_spatialMollify_le {r : ℝ} (hr : 0 < r) (hr32 : r < 1 / 32)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3}
    (hw : HasWeakVelGradOn (euclidBall 0 (3 / 4)) w G)
    (hw_int : ∀ i : Fin 3, IntegrableOn (fun x ↦ w x i) (euclidBall 0 (3 / 4)) volume)
    (hG_int : ∀ i j : Fin 3, IntegrableOn (fun x ↦ G x i j) (euclidBall 0 (3 / 4)) volume)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hvort : ∀ᵐ x ∂volume.restrict (euclidBall 0 (11 / 16)), |G x 1 0 - G x 0 1| ≤ Λ)
    {y : Vec3} (hy : y ∈ euclidBall 0 (21 / 32)) :
    |fderiv ℝ (spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) (fun x ↦ w x 1)) y
          (single 0 1) -
        fderiv ℝ (spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) (fun x ↦ w x 0)) y
          (single 1 1)| ≤ Λ := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let B₁₁ : Set Vec3 := euclidBall 0 (11 / 16)
  have hB₁₁_sub : B₁₁ ⊆ B₃ := ball_subset_ball (by norm_num)
  rw [fderiv_spatialMollify_eq_spatialMollify_grad hr hr32 hw 1 0 (hw_int 1) hy,
    fderiv_spatialMollify_eq_spatialMollify_grad hr hr32 hw 0 1 (hw_int 0) hy,
    spatialMollify_eq_integral (isOpen_euclidBall 0 (3 / 4)).measurableSet (spatialBump hr),
    spatialMollify_eq_integral (isOpen_euclidBall 0 (3 / 4)).measurableSet (spatialBump hr)]
  have hker_cont : Continuous (fun x ↦ spatialKer hr (y - x)) :=
    (contDiff_spatialKer hr).continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨Mk, hMk⟩ := (hasCompactSupport_spatialKer hr).exists_bound_of_continuous
    (contDiff_spatialKer hr).continuous
  have hi_comp (i j : Fin 3) :
      IntegrableOn (fun x ↦ spatialKer hr (y - x) * G x i j) B₃ volume := by
    refine ((hG_int i j).norm.const_mul Mk).mono'
      (hker_cont.aestronglyMeasurable.mul (hG_int i j).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (spatialKer_nonneg hr _)]
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hMk (y - x)))) (norm_nonneg _)
  have hi10 := hi_comp 1 0
  have hi01 := hi_comp 0 1
  rw [← integral_sub hi10 hi01]
  have hker_sub : ∀ x ∉ B₁₁, spatialKer hr (y - x) = 0 := fun x hx ↦
    (notMem_tsupport_iff_eventuallyEq.mp
      fun hm ↦ hx (tsupport_spatialKer_sub_ball hr hr32 hy hm)).eq_of_nhds
  have heq_B₁₁ :
      ∫ x in B₃, spatialKer hr (y - x) * G x 1 0 - spatialKer hr (y - x) * G x 0 1 =
        ∫ x in B₁₁, spatialKer hr (y - x) * (G x 1 0 - G x 0 1) := by
    have heq1 :
        ∫ x in B₃, spatialKer hr (y - x) * G x 1 0 - spatialKer hr (y - x) * G x 0 1 =
          ∫ x in B₃, spatialKer hr (y - x) * (G x 1 0 - G x 0 1) :=
      setIntegral_congr_fun (isOpen_euclidBall 0 (3 / 4)).measurableSet fun x _ ↦ by ring
    rw [heq1]
    exact (setIntegral_eq_of_compl_zero hB₁₁_sub fun x hx ↦ by simp [hker_sub x hx]).symm
  rw [heq_B₁₁]
  have hint_B₁₁ :
      IntegrableOn (fun x ↦ spatialKer hr (y - x) * (G x 1 0 - G x 0 1)) B₁₁ volume :=
    ((hi10.sub hi01).mono_set hB₁₁_sub : IntegrableOn _ B₁₁ volume).congr_fun
      (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring)
      (isOpen_euclidBall 0 (11 / 16)).measurableSet
  have hker_int : IntegrableOn (fun x ↦ spatialKer hr (y - x) * Λ) B₁₁ volume :=
    ((hker_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 _)).mono_set ball_subset_closedBall :
        IntegrableOn _ B₁₁ volume).mul_const Λ
  have hker_le1 : ∫ x in B₁₁, spatialKer hr (y - x) ≤ 1 :=
    setIntegral_spatialKer_sub_le_one hr B₁₁ y
  calc |∫ x in B₁₁, spatialKer hr (y - x) * (G x 1 0 - G x 0 1)|
      ≤ ∫ x in B₁₁, |spatialKer hr (y - x) * (G x 1 0 - G x 0 1)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in B₁₁, spatialKer hr (y - x) * Λ := by
        refine setIntegral_mono_ae_restrict hint_B₁₁.abs hker_int ?_
        filter_upwards [hvort] with x hx
        rw [abs_mul, abs_of_nonneg (spatialKer_nonneg hr _)]
        exact mul_le_mul_of_nonneg_left hx (spatialKer_nonneg hr _)
    _ = (∫ x in B₁₁, spatialKer hr (y - x)) * Λ := integral_mul_const Λ _
    _ ≤ 1 * Λ := mul_le_mul_of_nonneg_right hker_le1 hΛ
    _ = Λ := one_mul Λ

lemma ae_norm_le_phi_of_zero_comp {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ}
    {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v q)
    {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      (∫ x in euclidBall 0 (3 / 4), ‖v (x, t)‖ ^ 2) ≤ E₀ ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) ∧
      IsDistributionalDivFreeOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hmom : IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v H q)
    (hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (3 / 4)), v z 2 = 0) :
    ∃ (C_lin C_pow : ℝ) (gH : ℝ → ℝ),
      0 ≤ C_lin ∧ 0 ≤ C_pow ∧ (∀ t, 0 ≤ gH t) ∧
      IntegrableOn gH (Ioo (-(19 / 32 : ℝ) ^ 2) 0) volume ∧
      ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (19 / 32)),
        ‖v z‖ ≤ C_lin + C_pow * (gH z.2) ^ (1 / 4 : ℝ) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  let B₁₉ : Set Vec3 := euclidBall 0 (19 / 32)
  let I₁₉ : Set ℝ := Ioo (-(19 / 32 : ℝ) ^ 2) 0
  let Q₁₉ : Set Spacetime3 := parabolicCyl (0, 0) (19 / 32)
  let B₁₁ : Set Vec3 := euclidBall 0 (11 / 16)
  let I₁₁ : Set ℝ := Ioo (-(11 / 16 : ℝ) ^ 2) 0
  let Q₁₁ : Set Spacetime3 := parabolicCyl (0, 0) (11 / 16)
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    ext z; simp [Q₃, B₃, I₃, parabolicCyl_def, euclidBall_def]
  have hQ₁₉_eq : Q₁₉ = B₁₉ ×ˢ I₁₉ := by
    ext z; simp [Q₁₉, B₁₉, I₁₉, parabolicCyl_def, euclidBall_def]
  have hQ₁₁_eq : Q₁₁ = B₁₁ ×ˢ I₁₁ := by
    ext z; simp [Q₁₁, B₁₁, I₁₁, parabolicCyl_def, euclidBall_def]
  have hI₁₉_sub_11 : I₁₉ ⊆ I₁₁ := Ioo_subset_Ioo (by norm_num) le_rfl
  have hI₁₁_sub_3 : I₁₁ ⊆ I₃ := Ioo_subset_Ioo (by norm_num) le_rfl
  have hQ₁₉_sub_11 : Q₁₉ ⊆ Q₁₁ := by
    rw [hQ₁₉_eq, hQ₁₁_eq]
    exact Set.prod_mono (ball_subset_ball (by norm_num)) hI₁₉_sub_11
  have hQ₁₉_sub_3 : Q₁₉ ⊆ Q₃ := by
    rw [hQ₁₉_eq, hQ₃_eq]
    exact Set.prod_mono (ball_subset_ball (by norm_num)) (hI₁₉_sub_11.trans hI₁₁_sub_3)
  have hQ₁₁_sub_3 : Q₁₁ ⊆ Q₃ := by
    rw [hQ₁₁_eq, hQ₃_eq]
    exact Set.prod_mono (ball_subset_ball (by norm_num)) hI₁₁_sub_3
  have hslice_vort : ∀ᵐ t ∂volume.restrict I₃,
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict B₃) ∧
      (∫ x in B₃, ‖v (x, t)‖ ^ 2) ≤ (hsw.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn B₃ (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) ∧
      IsDistributionalDivFreeOn B₃ (fun x ↦ v (x, t)) := by
    have hE_eq : ∀ᵐ t ∂volume.restrict I₃,
        (∫ x in B₃, ‖v (x, t)‖ ^ 2) ≤ hsw.2.2.2.2.2.2.2.2.choose :=
      hsw.2.2.2.2.2.2.2.2.choose_spec.choose_spec.2.1.mono fun t ht ↦ ht.2.1
    filter_upwards [hslice, hE_eq] with t ⟨hm, _, hwg, hdiv⟩ hle
    exact ⟨hm, hle, hwg, hdiv⟩
  obtain ⟨Λ, hΛ_pos, hvort_ae⟩ :=
    ae_abs_vorticityComp_le_of_zero_comp hsw hslice_vort hH_meas hH_int hmom hv2
  let χ₀ : ContDiffBump (0 : ℂ) := bumpC (1 / 64) (1 / 32) (by norm_num) (by norm_num)
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ := bumpC_bound_dbar (1 / 64) (1 / 32) (by norm_num) (by norm_num)
  let gH : ℝ → ℝ := fun t ↦ ∫ x in B₃, velGradNormSq (H (x, t))
  have hgH_nn : ∀ t, 0 ≤ gH t := fun t ↦
    setIntegral_nonneg (isOpen_euclidBall 0 (3 / 4)).measurableSet fun _ _ ↦ by
      simp only [velGradNormSq_apply]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod₃ : (volume : Measure Spacetime3).restrict Q₃ =
      (volume.restrict B₃).prod (volume.restrict I₃) := by
    rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have hH_prod : Integrable (fun z ↦ velGradNormSq (H z))
      ((volume.restrict B₃).prod (volume.restrict I₃)) := by
    rwa [IntegrableOn, hprod₃] at hH_int
  have hgH_int_3 : IntegrableOn gH I₃ volume := hH_prod.integral_prod_right
  have hgH_int_19 : IntegrableOn gH I₁₉ volume :=
    hgH_int_3.mono_set (hI₁₉_sub_11.trans hI₁₁_sub_3)
  have hv_m : AEStronglyMeasurable v (volume.restrict Q₃) := by
    rw [hQ₃_eq]; exact (isSuitableWeakSolutionOn_iff.mp hsw).2.2.1
  have hv_bdd : HasSliceL2BoundOn v (0, 0) (3 / 4) :=
    ⟨E₀, hE₀,
      by simpa only [zero_sub] using hslice.mono fun t ⟨hm, hle, _⟩ ↦ ⟨hm, hle⟩⟩
  have hv_103 := integrableOn_parabolicCyl_norm_rpow_ten_div_three (by norm_num) hv_m hv_bdd
    hH_int (by simpa only [zero_sub] using hslice.mono fun t ⟨_, _, hw, _⟩ ↦ hw)
  have : IsFiniteMeasure (volume.restrict Q₃) := ⟨by simp [Q₃, volume_parabolicCyl_lt_top]⟩
  have hv_2 : MemLp v 2 (volume.restrict Q₃) := by
    have hm103 : MemLp v (ENNReal.ofReal (10 / 3)) (volume.restrict Q₃) :=
      (integrable_norm_rpow_iff hv_m (by norm_num) ENNReal.ofReal_ne_top).mp
        (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact hv_103)
    simpa using hm103.mono_exponent
      (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 10 / 3))
  have hv2_prod : (fun z : Spacetime3 ↦ v z 2) =ᵐ[
      (volume.restrict B₃).prod (volume.restrict I₃)] 0 := hprod₃ ▸ hv2
  have hv2_swap : (fun p : ℝ × Vec3 ↦ v (p.2, p.1) 2) =ᵐ[
      (volume.restrict I₃).prod (volume.restrict B₃)] 0 :=
    (Measure.measurePreserving_swap (μ := volume.restrict I₃)
      (ν := volume.restrict B₃)).quasiMeasurePreserving.ae hv2_prod
  have hv2_sl : ∀ᵐ t ∂volume.restrict I₃,
      (fun x ↦ v (x, t) 2) =ᵐ[volume.restrict B₃] 0 := Measure.ae_ae_of_ae_prod hv2_swap
  have hprod₁₁ : (volume : Measure Spacetime3).restrict Q₁₁ =
      (volume.restrict B₁₁).prod (volume.restrict I₁₁) := by
    rw [hQ₁₁_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have hvort_sl : ∀ᵐ t ∂volume.restrict I₁₁,
      ∀ᵐ x ∂volume.restrict B₁₁, |vorticityComp H (x, t)| ≤ Λ := by
    have hsw_ae :
        ∀ᵐ p : ℝ × Vec3 ∂(volume.restrict I₁₁).prod (volume.restrict B₁₁),
          |vorticityComp H (p.2, p.1)| ≤ Λ :=
      (Measure.measurePreserving_swap (μ := volume.restrict I₁₁)
        (ν := volume.restrict B₁₁)).quasiMeasurePreserving.ae (hprod₁₁ ▸ hvort_ae)
    exact Measure.ae_ae_of_ae_prod hsw_ae
  have hH_prod_m :
      AEStronglyMeasurable H ((volume.restrict B₃).prod (volume.restrict I₃)) :=
    hprod₃ ▸ hH_meas
  let H' : Spacetime3 → VelGrad3 := hH_prod_m.mk H
  have hHH'_sl :
      ∀ᵐ t ∂volume.restrict I₃, ∀ᵐ y ∂volume.restrict B₃, H (y, t) = H' (y, t) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := volume.restrict I₃) (ν := volume.restrict B₃)).quasiMeasurePreserving.ae
      hH_prod_m.ae_eq_mk)
  have hH_sl_m : ∀ᵐ t ∂volume.restrict I₃,
      AEStronglyMeasurable (fun x ↦ H (x, t)) (volume.restrict B₃) := by
    filter_upwards [hHH'_sl] with t ht_ae
    have hm' : AEStronglyMeasurable (fun x ↦ H' (x, t)) (volume.restrict B₃) :=
      (hH_prod_m.stronglyMeasurable_mk.comp_measurable
        (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable
    exact hm'.congr (ht_ae.mono fun _ h ↦ h.symm)
  have hB_slice_mem : ∀ᵐ t ∂volume.restrict I₁₉,
      Integrable (fun x ↦ velGradNormSq (H (x, t))) (volume.restrict B₃) :=
    ae_restrict_of_ae_restrict_of_subset (hI₁₉_sub_11.trans hI₁₁_sub_3)
      ((integrable_prod_iff' hH_prod.aestronglyMeasurable).mp hH_prod).1
  let V_D : ℝ := volume.real (closedBall (0 : ℂ) (1 / 32))
  have hVD_eq : ∀ c₀ : ℂ, volume.real (closedBall c₀ (1 / 32)) = V_D := fun c₀ ↦ by
    have hpre :
        closedBall c₀ (1 / 32) = (fun w : ℂ ↦ w - c₀) ⁻¹' closedBall 0 (1 / 32) := by
      ext w; simp [mem_closedBall, dist_eq_norm]
    rw [Measure.real, hpre,
      (measurePreserving_sub_right (volume : Measure ℂ) c₀).measure_preimage
        measurableSet_closedBall.nullMeasurableSet]
    rfl
  let C_lin : ℝ := Λ / 32 + (64 * Mχ / Real.pi) * Real.sqrt V_D * (8 * Real.sqrt E₀)
  let C_pow : ℝ := (64 * Mχ / Real.pi) * Real.sqrt V_D * (2 * E₀ ^ (1 / 4 : ℝ))
  refine ⟨C_lin, C_pow, gH, by positivity, by positivity, hgH_nn, hgH_int_19, ?_⟩
  have hpt_r : ∀ (r : ℝ) (hr : 0 < r) (hr32 : r < 1 / 32),
      ∀ᵐ t ∂volume.restrict I₁₉,
        ∀ x₀ ∈ B₁₉,
          Real.sqrt (sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) (fun z ↦ v z 0) (x₀, t) ^ 2 +
              sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) (fun z ↦ v z 1) (x₀, t) ^ 2) ≤
            C_lin + C_pow * (gH t) ^ (1 / 4 : ℝ) := by
    intro r hr hr32
    have h1 := ae_restrict_of_ae_restrict_of_subset (hI₁₉_sub_11.trans hI₁₁_sub_3) hslice
    have h2 := ae_restrict_of_ae_restrict_of_subset (hI₁₉_sub_11.trans hI₁₁_sub_3) hv2_sl
    have h3 := ae_restrict_of_ae_restrict_of_subset hI₁₉_sub_11 hvort_sl
    have h4 := ae_restrict_of_ae_restrict_of_subset (hI₁₉_sub_11.trans hI₁₁_sub_3) hH_sl_m
    filter_upwards [h1, h2, h3, hB_slice_mem, h4] with t
      ⟨hv_t, hv_E₀, hw_t, hdiv_t⟩ hv2_t hvort_t hH_t hH_tm
    let v0 : Vec3 → ℝ := spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) (fun y ↦ v (y, t) 0)
    let v1 : Vec3 → ℝ := spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) (fun y ↦ v (y, t) 1)
    have hB₃_m : MeasurableSet B₃ := (isOpen_euclidBall 0 (3 / 4)).measurableSet
    have hB₃_fin : volume B₃ < ⊤ := by
      dsimp [B₃]; rw [euclidBall_def]; exact measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict B₃) := ⟨by simp [hB₃_fin]⟩
    have hmem_i (i : Fin 3) : MemLp (fun y ↦ v (y, t) i) 2 (volume.restrict B₃) :=
      (memLp_piLp_iff.mp hv_t) i
    have hv_int_i (i : Fin 3) : IntegrableOn (fun y ↦ v (y, t) i) B₃ volume :=
      ((hmem_i i).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
    have hmem0 : MemLp (fun y ↦ v (y, t) 0) 2 (volume.restrict B₃) := hmem_i 0
    have hmem1 : MemLp (fun y ↦ v (y, t) 1) 2 (volume.restrict B₃) := hmem_i 1
    have hv0_cd : ContDiff ℝ ∞ v0 := contDiff_spatialMollify hB₃_m (spatialBump hr) (hv_int_i 0)
    have hv1_cd : ContDiff ℝ ∞ v1 := contDiff_spatialMollify hB₃_m (spatialBump hr) (hv_int_i 1)
    have hL2_0 : ∫ y in euclidBall 0 (21 / 32), v0 y ^ 2 ≤ E₀ := by
      refine spatialMollify_sq_integral_le hr hmem0.aestronglyMeasurable hmem0.integrable_sq ?_
      refine (setIntegral_mono_on hmem0.integrable_sq hv_t.norm.integrable_sq
        (isOpen_euclidBall 0 (3 / 4)).measurableSet fun y _ ↦ ?_).trans hv_E₀
      simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (PiLp.norm_apply_le (v (y, t)) 0) 2
    have hL2_1 : ∫ y in euclidBall 0 (21 / 32), v1 y ^ 2 ≤ E₀ := by
      refine spatialMollify_sq_integral_le hr hmem1.aestronglyMeasurable hmem1.integrable_sq ?_
      refine (setIntegral_mono_on hmem1.integrable_sq hv_t.norm.integrable_sq
        (isOpen_euclidBall 0 (3 / 4)).measurableSet fun y _ ↦ ?_).trans hv_E₀
      simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (PiLp.norm_apply_le (v (y, t)) 1) 2
    have hH_loc_m (i j : Fin 3) :
        AEStronglyMeasurable (fun y ↦ H (y, t) i j) (volume.restrict B₃) := by
      have hH_ij : Continuous (fun A : VelGrad3 ↦ A i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact hH_ij.comp_aestronglyMeasurable hH_tm
    have hH_sq_le (i j : Fin 3) :
        IntegrableOn (fun y ↦ H (y, t) i j ^ 2) B₃ volume ∧
          ∫ y in B₃, H (y, t) i j ^ 2 ≤ gH t := by
      have hpt : ∀ y : Vec3, H (y, t) i j ^ 2 ≤ velGradNormSq (H (y, t)) := fun y ↦ by
        rw [velGradNormSq_apply]
        exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ i))
      have hi : IntegrableOn (fun y ↦ H (y, t) i j ^ 2) B₃ volume :=
        hH_t.mono' ((hH_loc_m i j).pow 2) (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
      refine ⟨hi, setIntegral_mono_on hi hH_t (isOpen_euclidBall 0 (3 / 4)).measurableSet
        fun y _ ↦ hpt y⟩
    have hG_int (i j : Fin 3) : IntegrableOn (fun y ↦ H (y, t) i j) B₃ volume :=
      (((memLp_two_iff_integrable_sq (hH_loc_m i j)).mpr (hH_sq_le i j).1).mono_exponent
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
    have hd2_0 : ∫ y in euclidBall 0 (21 / 32), (fderiv ℝ v0 y (single 2 1)) ^ 2 ≤ gH t := by
      have heq : EqOn (fun y ↦ (fderiv ℝ v0 y (single 2 1)) ^ 2)
          (fun y ↦ spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr)
            (fun x ↦ H (x, t) 0 2) y ^ 2)
          (euclidBall 0 (21 / 32)) :=
        fun y hy ↦ by
          dsimp only [v0]
          rw [fderiv_spatialMollify_eq_spatialMollify_grad hr hr32 hw_t 0 2 (hv_int_i 0) hy]
      rw [setIntegral_congr_fun (isOpen_euclidBall 0 (21 / 32)).measurableSet heq]
      exact spatialMollify_sq_integral_le hr (hH_loc_m 0 2) (hH_sq_le 0 2).1 (hH_sq_le 0 2).2
    have hd2_1 : ∫ y in euclidBall 0 (21 / 32), (fderiv ℝ v1 y (single 2 1)) ^ 2 ≤ gH t := by
      have heq : EqOn (fun y ↦ (fderiv ℝ v1 y (single 2 1)) ^ 2)
          (fun y ↦ spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr)
            (fun x ↦ H (x, t) 1 2) y ^ 2)
          (euclidBall 0 (21 / 32)) :=
        fun y hy ↦ by
          dsimp only [v1]
          rw [fderiv_spatialMollify_eq_spatialMollify_grad hr hr32 hw_t 1 2 (hv_int_i 1) hy]
      rw [setIntegral_congr_fun (isOpen_euclidBall 0 (21 / 32)).measurableSet heq]
      exact spatialMollify_sq_integral_le hr (hH_loc_m 1 2) (hH_sq_le 1 2).1 (hH_sq_le 1 2).2
    intro x₀ hx₀
    let c₀ : ℂ := (x₀ 0 : ℂ) + Complex.I * (x₀ 1 : ℂ)
    have hz_ball : ∀ z ∈ closedBall c₀ (1 / 32),
        planeEquiv (z, x₀ 2) ∈ euclidBall 0 (21 / 32) := fun z hz ↦ by
      have hx_lt : ‖x₀‖ < 19 / 32 := by
        simpa [B₁₉, mem_euclidBall_iff, dist_zero_right] using hx₀
      rw [euclidBall_def]
      refine planeEquiv_mem_ball_of_dist_add (h := (0 : ℝ)) hz (by simp) ?_
      rw [dist_zero_right]
      linarith
    have hdbar := dbar_plane_slice_bound χ₀ (hv0_cd.of_le (by simp)) (hv1_cd.of_le (by simp))
      (fun z hz ↦ div_spatialMollify_eq_zero hr hr32 hdiv_t hv_int_i hv2_t (hz_ball z hz))
      (fun z hz ↦
        vort_spatialMollify_le hr hr32 hw_t hv_int_i hG_int hΛ_pos.le
          (hvort_t.mono fun x hx ↦ by simpa [vorticityComp_apply] using hx) (hz_ball z hz))
      hMχ
    have hB₂₁_sub_cyl :
        ∀ z ∈ closedBall c₀ (1 / 32), ∀ s ∈ Icc (x₀ 2 - 1 / 64) (x₀ 2 + 1 / 64),
          planeEquiv (z, s) ∈ euclidBall 0 (21 / 32) := fun z hz s hs ↦ by
      have hx_lt : ‖x₀‖ < 19 / 32 := by
        simpa [B₁₉, mem_euclidBall_iff, dist_zero_right] using hx₀
      rw [euclidBall_def]
      refine planeEquiv_mem_ball_of_dist_add hz hs ?_
      rw [dist_zero_right]
      linarith
    have hftc := integral_closedBall_plane_sq_le (hv0_cd.of_le (by simp)) (hv1_cd.of_le (by simp))
      (isOpen_euclidBall 0 (21 / 32)).measurableSet
      (by rw [euclidBall_def]; exact isBounded_ball) (by norm_num : (0 : ℝ) < 1 / 64)
      hB₂₁_sub_cyl hL2_0 hL2_1 hd2_0 hd2_1
    rw [show E₀ / (1 / 64 : ℝ) = 64 * E₀ by ring] at hftc
    have hCS_D : ∫ z in closedBall c₀ (1 / 32),
          ‖(v0 (planeEquiv (z, x₀ 2)) : ℂ) -
            Complex.I * (v1 (planeEquiv (z, x₀ 2)) : ℂ)‖ ≤
        Real.sqrt V_D * Real.sqrt (64 * E₀ + 4 * Real.sqrt E₀ * Real.sqrt (gH t)) := by
      let D : Set ℂ := closedBall c₀ (1 / 32)
      let f_n : ℂ → ℝ := fun z ↦
        ‖(v0 (planeEquiv (z, x₀ 2)) : ℂ) - Complex.I * (v1 (planeEquiv (z, x₀ 2)) : ℂ)‖
      have hD_fin : volume D < ⊤ := measure_closedBall_lt_top
      have : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_fin]⟩
      have hf_cont : Continuous f_n := by
        have hpl : Continuous (fun z : ℂ ↦ planeEquiv (z, x₀ 2)) :=
          planeFun_continuous.comp (continuous_id.prodMk continuous_const)
        exact ((Complex.continuous_ofReal.comp (hv0_cd.continuous.comp hpl)).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (hv1_cd.continuous.comp hpl)))).norm
      have hm1 : MemLp (fun _ : ℂ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict D) :=
        memLp_const 1
      have hm2 : MemLp f_n (ENNReal.ofReal 2) (volume.restrict D) := by
        rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable]
        exact (hf_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
        (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ :
          Real.HolderConjugate (2 : ℝ) (2 : ℝ))
        (Eventually.of_forall fun _ ↦ zero_le_one)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hm1 hm2
      simp only [one_mul, Real.rpow_two, one_pow, setIntegral_const, smul_eq_mul, mul_one] at hhold
      have hsq_eq : ∀ z : ℂ, f_n z ^ 2 =
          v0 (planeEquiv (z, x₀ 2)) ^ 2 + v1 (planeEquiv (z, x₀ 2)) ^ 2 := fun z ↦ by
        dsimp only [f_n]
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.I_re, Complex.I_im, mul_im, mul_zero, zero_mul, sub_zero,
          one_mul]
        ring
      have hint_eq : ∫ z in D, f_n z ^ 2 =
          ∫ z in D, (v0 (planeEquiv (z, x₀ 2)) ^ 2 + v1 (planeEquiv (z, x₀ 2)) ^ 2) :=
        integral_congr_ae (Eventually.of_forall hsq_eq)
      rw [hVD_eq c₀, hint_eq] at hhold
      simp_rw [← Real.sqrt_eq_rpow] at hhold
      exact hhold.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hftc) (Real.sqrt_nonneg _))
    have hsqrt_add :
        Real.sqrt (64 * E₀ + 4 * Real.sqrt E₀ * Real.sqrt (gH t)) ≤
          8 * Real.sqrt E₀ + 2 * E₀ ^ (1 / 4 : ℝ) * (gH t) ^ (1 / 4 : ℝ) := by
      have ha_eq : Real.sqrt (64 * E₀) = 8 * Real.sqrt E₀ := by
        rw [show (64 : ℝ) * E₀ = 8 ^ 2 * E₀ by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      have hb_eq : Real.sqrt (4 * Real.sqrt E₀ * Real.sqrt (gH t)) =
          2 * E₀ ^ (1 / 4 : ℝ) * (gH t) ^ (1 / 4 : ℝ) := by
        have h1 : (E₀ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt E₀ := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hE₀, Real.sqrt_eq_rpow]
          congr 1; norm_num
        have h2 : ((gH t) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (gH t) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hgH_nn t), Real.sqrt_eq_rpow]
          congr 1; norm_num
        refine Real.sqrt_eq_iff_mul_self_eq (by positivity) ?_ |>.mpr ?_
        · exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hE₀ _))
            (Real.rpow_nonneg (hgH_nn t) _)
        · symm
          calc (2 * E₀ ^ (1 / 4 : ℝ) * (gH t) ^ (1 / 4 : ℝ)) *
                (2 * E₀ ^ (1 / 4 : ℝ) * (gH t) ^ (1 / 4 : ℝ))
              = 4 * ((E₀ ^ (1 / 4 : ℝ)) ^ 2) * (((gH t) ^ (1 / 4 : ℝ)) ^ 2) := by ring
            _ = 4 * Real.sqrt E₀ * Real.sqrt (gH t) := by rw [h1, h2]
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hE₀ _))
          (Real.rpow_nonneg (hgH_nn t) _)), ?_⟩
      have hsq1 : Real.sqrt (64 * E₀) ^ 2 = 64 * E₀ := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (4 * Real.sqrt E₀ * Real.sqrt (gH t)) ^ 2 =
          4 * Real.sqrt E₀ * Real.sqrt (gH t) := Real.sq_sqrt (by positivity)
      rw [← ha_eq, ← hb_eq]
      nlinarith [hsq1, hsq2, Real.sqrt_nonneg (64 * E₀),
        Real.sqrt_nonneg (4 * Real.sqrt E₀ * Real.sqrt (gH t))]
    have hx_eq : planeEquiv (c₀, x₀ 2) = x₀ := by
      ext i; fin_cases i <;> simp [planeEquiv_apply, c₀]
    have hW_c0 :
        ‖(v0 (planeEquiv (c₀, x₀ 2)) : ℂ) -
            Complex.I * (v1 (planeEquiv (c₀, x₀ 2)) : ℂ)‖ =
          Real.sqrt (v0 x₀ ^ 2 + v1 x₀ ^ 2) := by
      rw [hx_eq, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_im, mul_zero, zero_mul, sub_zero,
        one_mul]
      congr 1; ring
    have hsc_0 :
        sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) (fun z ↦ v z 0) (x₀, t) = v0 x₀ := by
      rw [sliceConv_apply]
    have hsc_1 :
        sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) (fun z ↦ v z 1) (x₀, t) = v1 x₀ := by
      rw [sliceConv_apply]
    rw [hsc_0, hsc_1, ← hW_c0]
    simp only [χ₀, bumpC_rIn, bumpC_rOut] at hdbar
    have hdbar' :
        ‖(v0 (planeEquiv (c₀, x₀ 2)) : ℂ) - Complex.I * (v1 (planeEquiv (c₀, x₀ 2)) : ℂ)‖ ≤
          Λ / 32 + 64 * Mχ / Real.pi *
            ∫ z in closedBall c₀ (1 / 32),
              ‖(v0 (planeEquiv (z, x₀ 2)) : ℂ) - Complex.I * (v1 (planeEquiv (z, x₀ 2)) : ℂ)‖ :=
      hdbar.trans_eq (by field_simp [Real.pi_ne_zero])
    calc ‖(v0 (planeEquiv (c₀, x₀ 2)) : ℂ) -
            Complex.I * (v1 (planeEquiv (c₀, x₀ 2)) : ℂ)‖
        ≤ Λ / 32 + 64 * Mχ / Real.pi * ∫ z in closedBall c₀ (1 / 32),
            ‖(v0 (planeEquiv (z, x₀ 2)) : ℂ) -
              Complex.I * (v1 (planeEquiv (z, x₀ 2)) : ℂ)‖ := hdbar'
      _ ≤ Λ / 32 + 64 * Mχ / Real.pi *
            (Real.sqrt V_D *
              (8 * Real.sqrt E₀ + 2 * E₀ ^ (1 / 4 : ℝ) * (gH t) ^ (1 / 4 : ℝ))) := by
          gcongr
          exact hCS_D.trans (mul_le_mul_of_nonneg_left hsqrt_add (Real.sqrt_nonneg _))
      _ = C_lin + C_pow * (gH t) ^ (1 / 4 : ℝ) := by dsimp only [C_lin, C_pow]; ring
  let v0_st : Spacetime3 → ℝ := fun z ↦ v z 0
  let v1_st : Spacetime3 → ℝ := fun z ↦ v z 1
  let sc_val : ℝ → (Spacetime3 → ℝ) → Spacetime3 → ℝ :=
    fun r f z ↦ if hr : 0 < r then
      sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z else 0
  have hv0_mem : MemLp v0_st 2 (volume.restrict Q₃) := (memLp_piLp_iff.mp hv_2) 0
  have hv1_mem : MemLp v1_st 2 (volume.restrict Q₃) := (memLp_piLp_iff.mp hv_2) 1
  have hlim0 := tendsto_setIntegral_sq_sliceConv_sub (by norm_num : (0 : ℝ) < 19 / 32)
    (by norm_num) hv0_mem
  have hlim1 := tendsto_setIntegral_sq_sliceConv_sub (by norm_num : (0 : ℝ) < 19 / 32)
    (by norm_num) hv1_mem
  have hQ₁₉_alt :
      euclidBall 0 (19 / 32 : ℝ) ×ˢ Ioo (-(19 / 32 : ℝ) ^ 2) 0 = Q₁₉ := by
    ext z; simp [Q₁₉, parabolicCyl_def, euclidBall_def]
  rw [hQ₁₉_alt] at hlim0 hlim1
  have hlim_sum : Tendsto (fun r : ℝ ↦
      (∫ z in Q₁₉, |sc_val r v0_st z - v0_st z| ^ 2) +
        (∫ z in Q₁₉, |sc_val r v1_st z - v1_st z| ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using hlim0.add hlim1
  have hex_r (n : ℕ) : ∃ r : ℝ, r ∈ Ioo 0 (min (1 / 32 : ℝ) (1 / ((n : ℝ) + 1))) ∧
      (∫ z in Q₁₉, |sc_val r v0_st z - v0_st z| ^ 2) +
        (∫ z in Q₁₉, |sc_val r v1_st z - v1_st z| ^ 2) < (1 / 2 : ℝ) ^ n := by
    have hpos : 0 < min (1 / 32 : ℝ) (1 / ((n : ℝ) + 1)) := lt_min (by norm_num) (by positivity)
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        r ∈ Ioo 0 (min (1 / 32 : ℝ) (1 / ((n : ℝ) + 1))) := Ioo_mem_nhdsGT hpos
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (∫ z in Q₁₉, |sc_val r v0_st z - v0_st z| ^ 2) +
          (∫ z in Q₁₉, |sc_val r v1_st z - v1_st z| ^ 2) < (1 / 2 : ℝ) ^ n :=
      (tendsto_order.1 hlim_sum).2 ((1 / 2 : ℝ) ^ n) (by positivity)
    exact (h1.and h2).exists
  choose rseq hr_mem hr_lt using hex_r
  have hr_pos : ∀ n, 0 < rseq n := fun n ↦ (hr_mem n).1
  have hr_32 : ∀ n, rseq n < 1 / 32 := fun n ↦ (hr_mem n).2.trans_le (min_le_left _ _)
  have : IsFiniteMeasure (volume.restrict Q₃) :=
    ⟨by simp [Q₃, volume_parabolicCyl_lt_top]⟩
  have hB₃_fin : volume B₃ < ⊤ := by
    dsimp only [B₃]; rw [euclidBall_def]; exact measure_ball_lt_top
  have hI₃_fin : volume I₃ < ⊤ := measure_Ioo_lt_top
  have hsc_int : ∀ (f : Spacetime3 → ℝ), MemLp f 2 (volume.restrict Q₃) → ∀ r, 0 < r →
      Integrable (fun z ↦ |sc_val r f z - f z| ^ 2) (volume.restrict Q₁₉) :=
    fun f hf r hr ↦ by
      have hsc := memLp_sliceConv_on_prod (R := 19 / 32) (I := I₁₉)
        (hI₁₉_sub_11.trans hI₁₁_sub_3) hr (hf.integrable one_le_two)
        (memLp_slice_integral_abs_of_memLp_two hB₃_fin hI₃_fin (hQ₃_eq ▸ hf))
      rw [← hQ₁₉_eq] at hsc
      have hsc' : MemLp (sc_val r f) 2 (volume.restrict Q₁₉) :=
        MemLp.ae_eq (Eventually.of_forall fun _ ↦ by simp [sc_val, hr]) hsc
      have hf19 : MemLp f 2 (volume.restrict Q₁₉) :=
        hf.mono_measure (Measure.restrict_mono hQ₁₉_sub_3 le_rfl)
      exact (hsc'.sub hf19).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp [sq_abs])
  let μ := (volume : Measure Spacetime3).restrict Q₁₉
  let g_err : ℕ → Spacetime3 → ℝ := fun n z ↦
    |sc_val (rseq n) v0_st z - v0_st z| ^ 2 + |sc_val (rseq n) v1_st z - v1_st z| ^ 2
  have hg_int (n : ℕ) : Integrable (g_err n) μ :=
    (hsc_int v0_st hv0_mem (rseq n) (hr_pos n)).add (hsc_int v1_st hv1_mem (rseq n) (hr_pos n))
  have hg_nn (n : ℕ) (z : Spacetime3) : 0 ≤ g_err n z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsm (n : ℕ) : AEMeasurable (fun z ↦ ENNReal.ofReal (g_err n z)) μ :=
    (hg_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hint_le (n : ℕ) :
      ∫⁻ z, ENNReal.ofReal (g_err n z) ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n) (Eventually.of_forall (hg_nn n))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add (hsc_int v0_st hv0_mem (rseq n) (hr_pos n))
      (hsc_int v1_st hv1_mem (rseq n) (hr_pos n))]
    exact (hr_lt n).le
  have htsum_lt : ∫⁻ z, ∑' n : ℕ, ENNReal.ofReal (g_err n z) ∂μ < ⊤ := by
    rw [lintegral_tsum hsm]
    calc ∑' n : ℕ, ∫⁻ z, ENNReal.ofReal (g_err n z) ∂μ
        ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := tsum_le_tsum hint_le
      _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_lim : ∀ᵐ z ∂μ,
      Tendsto (fun n ↦ sc_val (rseq n) v0_st z) atTop (𝓝 (v0_st z)) ∧
      Tendsto (fun n ↦ sc_val (rseq n) v1_st z) atTop (𝓝 (v1_st z)) := by
    refine (ae_lt_top' (AEMeasurable.tsum hsm) htsum_lt.ne).mono fun z hz ↦ ?_
    have hlim_en : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (g_err n z)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
    have hlim_g : Tendsto (fun n : ℕ ↦ g_err n z) atTop (𝓝 0) := by
      have htr := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_en).congr
        fun n ↦ ENNReal.toReal_ofReal (hg_nn n z)
      simpa only [ENNReal.toReal_zero] using htr
    have hsub : ∀ i_fun : Spacetime3 → ℝ,
        (∀ n, 0 ≤ |sc_val (rseq n) i_fun z - i_fun z| ^ 2 ∧
          |sc_val (rseq n) i_fun z - i_fun z| ^ 2 ≤ g_err n z) →
        Tendsto (fun n ↦ sc_val (rseq n) i_fun z) atTop (𝓝 (i_fun z)) := fun f_st hbd ↦ by
      have hsq0 : Tendsto (fun n ↦ |sc_val (rseq n) f_st z - f_st z| ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ (hbd n).1) (fun n ↦ (hbd n).2) hlim_g
      have habs0 : Tendsto (fun n ↦ |sc_val (rseq n) f_st z - f_st z|) atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq0 |>.congr
          fun n ↦ Real.sqrt_sq (abs_nonneg _)
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs0)
    exact ⟨hsub v0_st fun n ↦ ⟨sq_nonneg _, le_add_of_nonneg_right (sq_nonneg _)⟩,
      hsub v1_st fun n ↦ ⟨sq_nonneg _, le_add_of_nonneg_left (sq_nonneg _)⟩⟩
  have hae_bd_n : ∀ n : ℕ, ∀ᵐ z ∂μ,
      Real.sqrt (sc_val (rseq n) v0_st z ^ 2 + sc_val (rseq n) v1_st z ^ 2) ≤
        C_lin + C_pow * (gH z.2) ^ (1 / 4 : ℝ) := fun n ↦ by
    have hprod₁₉ : μ = (volume.restrict B₁₉).prod (volume.restrict I₁₉) := by
      dsimp only [μ]; rw [hQ₁₉_eq, Measure.volume_eq_prod, Measure.prod_restrict]
    have hslice_n := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict B₁₉)
      (ν := volume.restrict I₁₉)).ae (hpt_r (rseq n) (hr_pos n) (hr_32 n))
    rw [← hprod₁₉] at hslice_n
    have hmem_Q : ∀ᵐ z ∂μ, z ∈ Q₁₉ :=
      ae_restrict_mem (measurableSet_parabolicCyl (0, 0) (19 / 32))
    filter_upwards [hslice_n, hmem_Q] with z hz_sl hz_mem
    have hx₁₉ : z.1 ∈ B₁₉ := by rw [hQ₁₉_eq] at hz_mem; exact hz_mem.1
    simpa only [sc_val, hr_pos n, ↓reduceDIte] using hz_sl z.1 hx₁₉
  have hae_bd_all : ∀ᵐ z ∂μ, ∀ n : ℕ,
      Real.sqrt (sc_val (rseq n) v0_st z ^ 2 + sc_val (rseq n) v1_st z ^ 2) ≤
        C_lin + C_pow * (gH z.2) ^ (1 / 4 : ℝ) := ae_all_iff.mpr hae_bd_n
  have hv2_19 : ∀ᵐ z ∂μ, v z 2 = 0 :=
    ae_restrict_of_ae_restrict_of_subset hQ₁₉_sub_3 hv2
  filter_upwards [hae_lim, hae_bd_all, hv2_19] with z ⟨hlim0_z, hlim1_z⟩ hbd_z hv2_z
  have hnorm_eq : ‖v z‖ = Real.sqrt (v0_st z ^ 2 + v1_st z ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, v0_st, v1_st, hv2_z]
  have hlim_sqrt : Tendsto (fun n ↦
      Real.sqrt (sc_val (rseq n) v0_st z ^ 2 + sc_val (rseq n) v1_st z ^ 2)) atTop
      (𝓝 (Real.sqrt (v0_st z ^ 2 + v1_st z ^ 2))) :=
    ((hlim0_z.pow 2).add (hlim1_z.pow 2)).sqrt
  rw [hnorm_eq]
  exact le_of_tendsto hlim_sqrt (Eventually.of_forall hbd_z)

end IncompressibleNavierStokes

end
