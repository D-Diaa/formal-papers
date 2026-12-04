module

public import PaperLib.Analysis.PDE.NavierStokesRegularity.SliceCutoff

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.MollifiedPde
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Slice-Mollified Vorticity Energy Identity on Zero-Component Cylinders

Passes $\varepsilon \to 0^+$ in the mollified vorticity PDE tested against
$\theta \psi_{p,M}(\omega_{r,\varepsilon})$, cancels the smooth transport term using
`IsDistributionalDivFreeOn`, and obtains the slice-mollified energy identity on
$B(0, R) \times (-R^2, -\delta)$.
-/

public section

noncomputable section

namespace IncompressibleNavierStokes

open PaperLib.Analysis.IncompressibleNavierStokesRegularity
open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Laplacian RealInnerProductSpace Topology

/-! ### 1. Fixed-$\varepsilon$ IBP identity and $\varepsilon \to 0^+$ limit -/

private lemma stMollify_vorticityComp_energy_eps_eq {v : Spacetime3 → Vec3}
    {q : Spacetime3 → ℝ} {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v q)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      (∫ x in euclidBall 0 (3 / 4), ‖v (x, t)‖ ^ 2) ≤ (hsw.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hmom : IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v H q)
    (hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (3 / 4)), v z 2 = 0)
    {R δ r ε p M : ℝ} (_hR : 0 < R) (_hR₃ : R < 3 / 4) (_hδ : 0 < δ) (_hδR : δ < R ^ 2)
    (hr : 0 < r) (hrR : r < 3 / 4 - R) (hε : 0 < ε) (hε_t : ε < (3 / 4 : ℝ) ^ 2 - R ^ 2)
    (hεδ : ε < δ)
    {χ₁ : Vec3 → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁)
    (hχ₁_sub : tsupport χ₁ ⊆ euclidBall 0 R)
    {χ₂ : ℝ → ℝ} (hχ₂_cd : ContDiff ℝ ∞ χ₂)
    (hχ₂_sub : tsupport χ₂ ⊆ Ioo (-R ^ 2) (-δ)) :
    let vort := vorticityComp H
    let u := stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
      ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ vort
    let F0 := stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
      ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ (fun w ↦ v w 0 * vort w)
    let F1 := stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
      ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ (fun w ↦ v w 1 * vort w)
    let S := euclidBall 0 R ×ˢ Ioo (-R ^ 2) (-δ)
    ∑ j : Fin 3, ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (u z) *
        (fderiv ℝ (fun x ↦ u (x, z.2)) z.1 (single j 1)) ^ 2 =
      (∫ z in S, (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) * vortPhi p M (u z)) -
        ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
          (fderiv ℝ (fun x ↦ F0 (x, z.2)) z.1 (single 0 1) +
            fderiv ℝ (fun x ↦ F1 (x, z.2)) z.1 (single 1 1)) := by
  intro vort u F0 F1 S
  have hQ₃_fin : volume (parabolicCyl (0, 0) (3 / 4)) < ⊤ :=
    volume_parabolicCyl_lt_top (0, 0) (3 / 4)
  have : IsFiniteMeasure (volume.restrict (parabolicCyl (0, 0) (3 / 4))) :=
    ⟨by simp [hQ₃_fin]⟩
  have hQ₃_eq : parabolicCyl (0, 0) (3 / 4) =
      euclidBall 0 (3 / 4) ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) 0 := by
    ext w; simp [parabolicCyl_def, euclidBall_def]
  have hv_m : AEStronglyMeasurable v (volume.restrict (parabolicCyl (0, 0) (3 / 4))) := by
    rw [hQ₃_eq]; exact (isSuitableWeakSolutionOn_iff.mp hsw).2.2.1
  have hv_bdd : HasSliceL2BoundOn v (0, 0) (3 / 4) :=
    ⟨_, hsw.2.2.2.2.2.2.2.2.choose_spec.choose_spec.1, by
      simpa only [zero_sub] using hslice.mono fun t ⟨hm, hle, _⟩ ↦ ⟨hm, hle⟩⟩
  have hv_103 := integrableOn_parabolicCyl_norm_rpow_ten_div_three (by norm_num) hv_m hv_bdd hH_int
    (by simpa only [zero_sub] using hslice.mono fun t ⟨_, _, hw⟩ ↦ hw)
  have hv_2 : MemLp v 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) := by
    have hm103 : MemLp v (ENNReal.ofReal (10 / 3))
        (volume.restrict (parabolicCyl (0, 0) (3 / 4))) :=
      (integrable_norm_rpow_iff hv_m (by norm_num) ENNReal.ofReal_ne_top).mp
        (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact hv_103)
    simpa using hm103.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 10 / 3))
  have hH_2 (i j : Fin 3) :
      MemLp (fun w ↦ H w i j) 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr (hH_int.mono' ?_ ?_)
    · exact ((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable hH_meas
    · exact (((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
        hH_meas).pow 2
    · filter_upwards with w
      rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
  have hω_2 : MemLp vort 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) :=
    (hH_2 1 0).sub (hH_2 0 1)
  have hω_1 : IntegrableOn vort (parabolicCyl (0, 0) (3 / 4)) volume := hω_2.integrable one_le_two
  have hvω_1 (j : Fin 3) :
      IntegrableOn (fun w ↦ v w j * vort w) (parabolicCyl (0, 0) (3 / 4)) volume :=
    ((memLp_piLp_iff.mp hv_2) j).integrable_mul hω_2
  have hu_cd : ContDiff ℝ ∞ u :=
    contDiff_stMollify (measurableSet_parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
      ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ hω_1
  have hF0_cd : ContDiff ℝ ∞ F0 :=
    contDiff_stMollify (measurableSet_parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
      ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ (hvω_1 0)
  have hF1_cd : ContDiff ℝ ∞ F1 :=
    contDiff_stMollify (measurableSet_parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
      ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ (hvω_1 1)
  have hχ₁_cs : HasCompactSupport χ₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (subset_closure.trans (hχ₁_sub.trans
        (by rw [euclidBall_def]; exact ball_subset_closedBall)))
  have hχ₂_cs : HasCompactSupport χ₂ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_closure.trans (hχ₂_sub.trans Ioo_subset_Icc_self))
  have hS_m : MeasurableSet S := measurableSet_ball.prod measurableSet_Ioo
  have hK : IsCompact (closedBall (0 : Vec3) R ×ˢ Icc (-R ^ 2) (-δ)) :=
    (isCompact_closedBall 0 R).prod isCompact_Icc
  have hSK : S ⊆ closedBall (0 : Vec3) R ×ˢ Icc (-R ^ 2) (-δ) :=
    Set.prod_mono (by rw [euclidBall_def]; exact ball_subset_closedBall) Ioo_subset_Icc_self
  have hweak :
      ∀ᵐ t ∂volume.restrict (Ioo (((0 : Vec3), (0 : ℝ)).2 - (3 / 4 : ℝ) ^ 2)
        ((0 : Vec3), (0 : ℝ)).2),
        HasWeakVelGradOn (euclidBall ((0 : Vec3), (0 : ℝ)).1 (3 / 4))
          (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) := by
    simpa only [zero_sub] using hslice.mono fun t ⟨_, _, hw⟩ ↦ hw
  have hpt_pde : ∀ z : Spacetime3,
      (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
        (deriv (fun s ↦ u (z.1, s)) z.2 - Δ (fun x ↦ u (x, z.2)) z.1 +
          fderiv ℝ (fun x ↦ F0 (x, z.2)) z.1 (single 0 1) +
          fderiv ℝ (fun x ↦ F1 (x, z.2)) z.1 (single 1 1)) = 0 := fun z ↦ by
    by_cases hz : z ∈ S
    · have hpde := stMollify_vorticityComp_pde (z₀ := ((0 : Vec3), (0 : ℝ))) (R₀ := 3 / 4)
        (by norm_num) (by simpa only [zero_sub] using hsw) hv_bdd hweak hH_meas hH_int
        (by simpa only [zero_sub] using hmom) hv2 (φ := spatialBump hr)
        (ψ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩) hrR hε_t hεδ hz.1
        (by simpa only [zero_sub] using hz.2)
      change (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * _ = 0
      rw [hpde, mul_zero]
    · have hθ0 : χ₁ z.1 * χ₂ z.2 = 0 := by
        by_cases hz1 : z.1 ∈ euclidBall 0 R
        · have hz2 : z.2 ∉ Ioo (-R ^ 2) (-δ) := fun h2 ↦ hz ⟨hz1, h2⟩
          have h0 : χ₂ z.2 = 0 := by
            by_contra hne
            exact hz2 (hχ₂_sub (subset_closure hne))
          rw [h0, mul_zero]
        · have h0 : χ₁ z.1 = 0 := by
            by_contra hne
            exact hz1 (hχ₁_sub (subset_closure hne))
          rw [h0, zero_mul]
      rw [hθ0, zero_mul, zero_mul]
  have hdt_eq : ∀ z : Spacetime3,
      deriv (fun s ↦ u (z.1, s)) z.2 = fderiv ℝ u z (0, 1) := fun z ↦ by
    have hf := (hu_cd.differentiable (by simp) z).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ (z.1, s)) (0, (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    have hc := hf.comp_hasDerivAt z.2 hline
    change deriv (u ∘ fun s : ℝ ↦ (z.1, s)) z.2 = _
    rw [hc.deriv]
  have hdx_eq (f : Spacetime3 → ℝ) (hf_cd : ContDiff ℝ ∞ f) (j : Fin 3) (z : Spacetime3) :
      fderiv ℝ (fun x ↦ f (x, z.2)) z.1 (single j 1) = fderiv ℝ f z (single j 1, 0) := by
    have hf := (hf_cd.differentiable (by simp) z).hasFDerivAt
    have hline : HasFDerivAt (fun x : Vec3 ↦ (x, z.2))
        (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hc := hf.comp z.1 hline
    change fderiv ℝ (f ∘ fun x : Vec3 ↦ (x, z.2)) z.1 (single j 1) = _
    rw [hc.fderiv]; rfl
  have hlap_cd : ContDiff ℝ ∞ (fun z : Spacetime3 ↦ Δ (fun x ↦ u (x, z.2)) z.1) := by
    have heq : (fun z : Spacetime3 ↦ Δ (fun x ↦ u (x, z.2)) z.1) = fun z ↦
        ∑ j : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ u w (single j 1, 0)) z (single j 1, 0) := by
      ext z
      have hcd_sl : ContDiff ℝ ∞ (fun x ↦ u (x, z.2)) :=
        hu_cd.comp (contDiff_id.prodMk contDiff_const)
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
        ((hcd_sl.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z.1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.basisFun_apply]
      have hsub : (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1)) =
          fun y ↦ fderiv ℝ u (y, z.2) (single j 1, 0) :=
        funext fun y ↦ hdx_eq u hu_cd j (y, z.2)
      rw [hsub]
      exact hdx_eq (fun w ↦ fderiv ℝ u w (single j 1, 0))
        ((hu_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) j z
    rw [heq]
    exact ContDiff.sum fun j _ ↦
      (((hu_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiff_const
  have hInt_all {g : Spacetime3 → ℝ} (hg_c : Continuous g)
      (hg_zero : ∀ z ∉ S, g z = 0) :
      Integrable g volume ∧ ∫ z in S, g z = ∫ z : Spacetime3, g z := by
    have hcs : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ by
        by_contra hn; exact hz (hg_zero z fun hs ↦ hn (hSK hs))
    have hi := hg_c.integrable_of_hasCompactSupport (μ := volume) hcs
    refine ⟨hi, ?_⟩
    rw [← integral_indicator hS_m]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ S
    · simp [hz]
    · simp [hz, hg_zero z hz]
  have hz_out_x {x : Vec3} (hx : x ∉ euclidBall 0 R) :
      χ₁ x = 0 ∧ (∀ v, fderiv ℝ χ₁ x v = 0) ∧ Δ χ₁ x = 0 := by
    have hnot : x ∉ tsupport χ₁ := fun hm ↦ hx (hχ₁_sub hm)
    have h0 : χ₁ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    refine ⟨h0.eq_of_nhds, fun v ↦ by simp [h0.fderiv_eq], ?_⟩
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (TauCeti.tsupport_laplacian_subset _ hm)
  have hz_out_t {t : ℝ} (ht : t ∉ Ioo (-R ^ 2) (-δ)) :
      χ₂ t = 0 ∧ deriv χ₂ t = 0 := by
    have hnot : t ∉ tsupport χ₂ := fun hm ↦ ht (hχ₂_sub hm)
    have h0 : χ₂ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact ⟨h0.eq_of_nhds, by simp [h0.deriv_eq]⟩
  have hz_out_prod (z : Spacetime3) (hz : z ∉ S) : χ₁ z.1 * χ₂ z.2 = 0 := by
    by_cases hx : z.1 ∈ euclidBall 0 R
    · rw [(hz_out_t fun ht ↦ hz ⟨hx, ht⟩).1, mul_zero]
    · rw [(hz_out_x hx).1, zero_mul]
  have hi_t : Integrable (fun z : Spacetime3 ↦
      (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * deriv (fun s ↦ u (z.1, s)) z.2) volume ∧
      ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * deriv (fun s ↦ u (z.1, s)) z.2 =
        ∫ z : Spacetime3,
          (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * deriv (fun s ↦ u (z.1, s)) z.2 := by
    refine hInt_all ?_ fun z hz ↦ by rw [hz_out_prod z hz, zero_mul, zero_mul]
    have hdt_c : Continuous (fun z : Spacetime3 ↦ deriv (fun s ↦ u (z.1, s)) z.2) := by
      rw [show (fun z : Spacetime3 ↦ deriv (fun s ↦ u (z.1, s)) z.2) =
        fun z ↦ fderiv ℝ u z (0, 1) from funext hdt_eq]
      exact ((hu_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
    exact ((hχ₁_cd.continuous.comp continuous_fst).mul
      (hχ₂_cd.continuous.comp continuous_snd)).mul
      ((contDiff_vortPsi p M).continuous.comp hu_cd.continuous) |>.mul hdt_c
  have hi_lap : Integrable (fun z : Spacetime3 ↦
      (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * Δ (fun x ↦ u (x, z.2)) z.1) volume ∧
      ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * Δ (fun x ↦ u (x, z.2)) z.1 =
        ∫ z : Spacetime3,
          (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * Δ (fun x ↦ u (x, z.2)) z.1 :=
    hInt_all (((hχ₁_cd.continuous.comp continuous_fst).mul
      (hχ₂_cd.continuous.comp continuous_snd)).mul
      ((contDiff_vortPsi p M).continuous.comp hu_cd.continuous) |>.mul hlap_cd.continuous)
      fun z hz ↦ by rw [hz_out_prod z hz, zero_mul, zero_mul]
  have hi_F (F : Spacetime3 → ℝ) (hF_cd : ContDiff ℝ ∞ F) (k : Fin 3) :
      Integrable (fun z : Spacetime3 ↦ (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
        fderiv ℝ (fun x ↦ F (x, z.2)) z.1 (single k 1)) volume ∧
      ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
          fderiv ℝ (fun x ↦ F (x, z.2)) z.1 (single k 1) =
        ∫ z : Spacetime3, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
          fderiv ℝ (fun x ↦ F (x, z.2)) z.1 (single k 1) := by
    refine hInt_all ?_ fun z hz ↦ by rw [hz_out_prod z hz, zero_mul, zero_mul]
    have hdk_c : Continuous (fun z : Spacetime3 ↦
        fderiv ℝ (fun x ↦ F (x, z.2)) z.1 (single k 1)) := by
      rw [show (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ F (x, z.2)) z.1 (single k 1)) =
        fun z ↦ fderiv ℝ F z (single k 1, 0) from funext (hdx_eq F hF_cd k)]
      exact ((hF_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
    exact ((hχ₁_cd.continuous.comp continuous_fst).mul
      (hχ₂_cd.continuous.comp continuous_snd)).mul
      ((contDiff_vortPsi p M).continuous.comp hu_cd.continuous) |>.mul hdk_c
  have hi_F0 := hi_F F0 hF0_cd 0
  have hi_F1 := hi_F F1 hF1_cd 1
  have hsum_zero :
      (∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * deriv (fun s ↦ u (z.1, s)) z.2) -
        (∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * Δ (fun x ↦ u (x, z.2)) z.1) +
        ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
          (fderiv ℝ (fun x ↦ F0 (x, z.2)) z.1 (single 0 1) +
            fderiv ℝ (fun x ↦ F1 (x, z.2)) z.1 (single 1 1)) = 0 := by
    have h_add_F : ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
          (fderiv ℝ (fun x ↦ F0 (x, z.2)) z.1 (single 0 1) +
            fderiv ℝ (fun x ↦ F1 (x, z.2)) z.1 (single 1 1)) =
        (∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
          fderiv ℝ (fun x ↦ F0 (x, z.2)) z.1 (single 0 1)) +
        (∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
          fderiv ℝ (fun x ↦ F1 (x, z.2)) z.1 (single 1 1)) := by
      rw [← integral_add hi_F0.1.restrict hi_F1.1.restrict]
      exact setIntegral_congr_fun hS_m fun z _ ↦ by ring
    rw [h_add_F, hi_t.2, hi_lap.2, hi_F0.2, hi_F1.2]
    have hi1 : Integrable (fun z : Spacetime3 ↦
        (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * deriv (fun s ↦ u (z.1, s)) z.2 -
          (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * Δ (fun x ↦ u (x, z.2)) z.1) volume :=
      hi_t.1.sub hi_lap.1
    have hi2 : Integrable (fun z : Spacetime3 ↦
        (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
            fderiv ℝ (fun x ↦ F0 (x, z.2)) z.1 (single 0 1) +
          (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
            fderiv ℝ (fun x ↦ F1 (x, z.2)) z.1 (single 1 1)) volume :=
      hi_F0.1.add hi_F1.1
    rw [← integral_sub hi_t.1 hi_lap.1, ← integral_add hi_F0.1 hi_F1.1,
      ← integral_add hi1 hi2]
    have hcongr : ∀ z : Spacetime3,
        (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * deriv (fun s ↦ u (z.1, s)) z.2 -
          (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * Δ (fun x ↦ u (x, z.2)) z.1 +
          ((χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
            fderiv ℝ (fun x ↦ F0 (x, z.2)) z.1 (single 0 1) +
          (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
            fderiv ℝ (fun x ↦ F1 (x, z.2)) z.1 (single 1 1)) = 0 :=
      fun z ↦ by linear_combination hpt_pde z
    simp only [hcongr, integral_zero]
  have hIBP_t :
      ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * deriv (fun s ↦ u (z.1, s)) z.2 =
      -∫ z in S, (χ₁ z.1 * deriv χ₂ z.2) * vortPhi p M (u z) := by
    have hrhs := hInt_all
      (g := fun z : Spacetime3 ↦ (χ₁ z.1 * deriv χ₂ z.2) * vortPhi p M (u z))
      (((hχ₁_cd.continuous.comp continuous_fst).mul
        ((hχ₂_cd.continuous_deriv (by simp)).comp continuous_snd)).mul
        ((contDiff_vortPhi p M).continuous.comp hu_cd.continuous)) fun z hz ↦ by
      by_cases hx : z.1 ∈ euclidBall 0 R
      · rw [(hz_out_t fun ht ↦ hz ⟨hx, ht⟩).2, mul_zero, zero_mul]
      · rw [(hz_out_x hx).1, zero_mul, zero_mul]
    rw [hi_t.2, hrhs.2, ← integral_neg]
    have hi_t_p : Integrable (fun z : Spacetime3 ↦
        (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * deriv (fun s ↦ u (z.1, s)) z.2)
        ((volume : Measure Vec3).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hi_t.1
    have hrhs_p : Integrable (fun z : Spacetime3 ↦
        -((χ₁ z.1 * deriv χ₂ z.2) * vortPhi p M (u z)))
        ((volume : Measure Vec3).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hrhs.1.neg
    rw [Measure.volume_eq_prod, integral_prod _ hi_t_p, integral_prod _ hrhs_p]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hg_cd : ContDiff ℝ 1 (fun s : ℝ ↦ χ₁ x * χ₂ s * vortPhi p M (u (x, s))) :=
      ((contDiff_const.mul (hχ₂_cd.of_le (by simp))).mul
        (((contDiff_vortPhi p M).of_le (by simp)).comp
          ((hu_cd.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id))))
    have hg_cs : HasCompactSupport (fun s : ℝ ↦ χ₁ x * χ₂ s * vortPhi p M (u (x, s))) :=
      (hχ₂_cs.mul_left).mul_right
    have h0 := integral_deriv_eq_zero_of_hasCompactSupport hg_cd hg_cs
    have hder (s : ℝ) : deriv (fun t ↦ χ₁ x * χ₂ t * vortPhi p M (u (x, t))) s =
        χ₁ x * deriv χ₂ s * vortPhi p M (u (x, s)) +
          (χ₁ x * χ₂ s) * vortPsi p M (u (x, s)) * deriv (fun t ↦ u (x, t)) s := by
      have h1 : HasDerivAt (fun t ↦ χ₁ x * χ₂ t) (χ₁ x * deriv χ₂ s) s :=
        ((hχ₂_cd.differentiable (by simp) s).hasDerivAt.const_mul (χ₁ x))
      have hu_s : HasDerivAt (fun t ↦ u (x, t)) (deriv (fun t ↦ u (x, t)) s) s :=
        ((hu_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s).hasDerivAt
      have h2 : HasDerivAt (vortPhi p M ∘ fun t ↦ u (x, t))
          (vortPsi p M (u (x, s)) * deriv (fun t ↦ u (x, t)) s) s :=
        (hasDerivAt_vortPhi p M (u (x, s))).comp s hu_s
      change HasDerivAt (fun t ↦ vortPhi p M (u (x, t))) _ s at h2
      have hmul := h1.mul h2
      change HasDerivAt (fun t ↦ χ₁ x * χ₂ t * vortPhi p M (u (x, t))) _ s at hmul
      rw [hmul.deriv]; ring
    simp_rw [hder] at h0
    have hint1 :
        Integrable (fun s : ℝ ↦ χ₁ x * deriv χ₂ s * vortPhi p M (u (x, s))) volume := by
      have hc : Continuous (fun s ↦ χ₁ x * deriv χ₂ s * vortPhi p M (u (x, s))) :=
        (continuous_const.mul (hχ₂_cd.continuous_deriv (by simp))).mul
          ((contDiff_vortPhi p M).continuous.comp
            (hu_cd.continuous.comp (continuous_const.prodMk continuous_id)))
      exact hc.integrable_of_hasCompactSupport (hχ₂_cs.deriv.mul_left.mul_right)
    have hint2 : Integrable (fun s : ℝ ↦
        (χ₁ x * χ₂ s) * vortPsi p M (u (x, s)) * deriv (fun t ↦ u (x, t)) s) volume := by
      have hdt_c : Continuous (fun s ↦ deriv (fun t ↦ u (x, t)) s) :=
        ((hu_cd.comp (contDiff_const.prodMk contDiff_id)).continuous_deriv (by simp))
      have hc : Continuous (fun s ↦
          (χ₁ x * χ₂ s) * vortPsi p M (u (x, s)) * deriv (fun t ↦ u (x, t)) s) :=
        ((continuous_const.mul hχ₂_cd.continuous).mul
          ((contDiff_vortPsi p M).continuous.comp
            (hu_cd.continuous.comp (continuous_const.prodMk continuous_id)))).mul hdt_c
      exact hc.integrable_of_hasCompactSupport ((hχ₂_cs.mul_left).mul_right.mul_right)
    rw [integral_add hint1 hint2] at h0
    linarith [integral_neg (μ := volume)
      (fun s ↦ χ₁ x * deriv χ₂ s * vortPhi p M (u (x, s)))]
  have hIBP_lap_j (j : Fin 3) :
      -∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1)) z.1 (single j 1) =
        (∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (u z) *
            (fderiv ℝ (fun x ↦ u (x, z.2)) z.1 (single j 1)) ^ 2) -
          ∫ z in S, fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) z.1 (single j 1) *
            χ₂ z.2 * vortPhi p M (u z) := by
    have hdu_c : Continuous (fun z : Spacetime3 ↦
        fderiv ℝ (fun x ↦ u (x, z.2)) z.1 (single j 1)) := by
      rw [show (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ u (x, z.2)) z.1 (single j 1)) =
        fun z ↦ fderiv ℝ u z (single j 1, 0) from funext (hdx_eq u hu_cd j)]
      exact ((hu_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
    have hddu_c : Continuous (fun z : Spacetime3 ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1))
          z.1 (single j 1)) := by
      have heq : (fun z : Spacetime3 ↦ fderiv ℝ (fun y ↦
            fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1)) z.1 (single j 1)) =
          fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u w (single j 1, 0)) z (single j 1, 0) :=
        funext fun z ↦ by
          have hsub : (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1)) =
              fun y ↦ fderiv ℝ u (y, z.2) (single j 1, 0) :=
            funext fun y ↦ hdx_eq u hu_cd j (y, z.2)
          rw [hsub]
          exact hdx_eq (fun w ↦ fderiv ℝ u w (single j 1, 0))
            ((hu_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) j z
      rw [heq]
      exact ((((hu_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := 1) (by simp)).clm_apply contDiff_const).continuous
    have hi_L := hInt_all (g := fun z : Spacetime3 ↦ (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
        fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1)) z.1 (single j 1))
      (((hχ₁_cd.continuous.comp continuous_fst).mul
        (hχ₂_cd.continuous.comp continuous_snd)).mul
        ((contDiff_vortPsi p M).continuous.comp hu_cd.continuous) |>.mul hddu_c)
      fun z hz ↦ by rw [hz_out_prod z hz, zero_mul, zero_mul]
    have hi_R1 := hInt_all
      (g := fun z : Spacetime3 ↦ (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (u z) *
        (fderiv ℝ (fun x ↦ u (x, z.2)) z.1 (single j 1)) ^ 2)
      (((hχ₁_cd.continuous.comp continuous_fst).mul
        (hχ₂_cd.continuous.comp continuous_snd)).mul
        ((contDiff_vortHWeight p M).continuous.comp hu_cd.continuous) |>.mul (hdu_c.pow 2))
      fun z hz ↦ by rw [hz_out_prod z hz, zero_mul, zero_mul]
    have hd2x_cd : ContDiff ℝ ∞
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) x (single j 1)) :=
      (((hχ₁_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiff_const
    have hd2x_out : ∀ x ∉ euclidBall 0 R,
        fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) x (single j 1) = 0 := fun x hx ↦ by
      have h0 : (fun y ↦ fderiv ℝ χ₁ y (single j 1)) =ᶠ[𝓝 x] 0 := by
        have hnot : x ∉ tsupport χ₁ := fun hm ↦ hx (hχ₁_sub hm)
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).eventually_nhds] with y hy
        have hy' : χ₁ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := hy
        simp [hy'.fderiv_eq]
      simp [h0.fderiv_eq]
    have hi_R2 := hInt_all (g := fun z : Spacetime3 ↦
        fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) z.1 (single j 1) * χ₂ z.2 *
          vortPhi p M (u z))
      (((hd2x_cd.continuous.comp continuous_fst).mul
        (hχ₂_cd.continuous.comp continuous_snd)).mul
        ((contDiff_vortPhi p M).continuous.comp hu_cd.continuous)) fun z hz ↦ by
      by_cases hx : z.1 ∈ euclidBall 0 R
      · rw [(hz_out_t fun ht ↦ hz ⟨hx, ht⟩).1, mul_zero, zero_mul]
      · rw [hd2x_out z.1 hx, zero_mul, zero_mul]
    have hi_Lp : Integrable (fun z : Spacetime3 ↦ -((χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
        fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1)) z.1 (single j 1)))
        ((volume : Measure Vec3).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hi_L.1.neg
    have hi_R1p : Integrable (fun z : Spacetime3 ↦
        (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (u z) *
          (fderiv ℝ (fun x ↦ u (x, z.2)) z.1 (single j 1)) ^ 2)
        ((volume : Measure Vec3).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hi_R1.1
    have hi_R2p : Integrable (fun z : Spacetime3 ↦
        fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) z.1 (single j 1) * χ₂ z.2 *
          vortPhi p M (u z))
        ((volume : Measure Vec3).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hi_R2.1
    refine (congrArg Neg.neg hi_L.2).trans
      (Eq.trans ?_ (congrArg₂ (fun a b : ℝ ↦ a - b) hi_R1.2 hi_R2.2).symm)
    rw [← integral_neg, Measure.volume_eq_prod,
      integral_prod_symm _ hi_Lp, integral_prod_symm _ hi_R1p,
      integral_prod_symm _ hi_R2p, ← integral_sub (hi_R1p.integral_prod_right)
        (hi_R2p.integral_prod_right)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hu_t : ContDiff ℝ ∞ (fun x ↦ u (x, t)) :=
      hu_cd.comp (contDiff_id.prodMk contDiff_const)
    have h1_cd : ContDiff ℝ 1 (fun x ↦ χ₁ x * χ₂ t * vortPsi p M (u (x, t)) *
        fderiv ℝ (fun y ↦ u (y, t)) x (single j 1)) :=
      (((hχ₁_cd.of_le (by simp)).mul contDiff_const).mul
        (((contDiff_vortPsi p M).of_le (by simp)).comp (hu_t.of_le (by simp)))).mul
        (((hu_t.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const))
    have h1_cs : HasCompactSupport (fun x ↦ χ₁ x * χ₂ t * vortPsi p M (u (x, t)) *
        fderiv ℝ (fun y ↦ u (y, t)) x (single j 1)) :=
      (hχ₁_cs.mul_right).mul_right.mul_right
    have h1_int := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := volume) h1_cd h1_cs (single j 1)
    have h2_cd : ContDiff ℝ 1 (fun x ↦
        fderiv ℝ χ₁ x (single j 1) * χ₂ t * vortPhi p M (u (x, t))) :=
      ((((hχ₁_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).mul
        contDiff_const).mul (((contDiff_vortPhi p M).of_le (by simp)).comp (hu_t.of_le (by simp))))
    have h2_cs : HasCompactSupport (fun x ↦
        fderiv ℝ χ₁ x (single j 1) * χ₂ t * vortPhi p M (u (x, t))) :=
      ((hasCompactSupport_fderiv_apply hχ₁_cs (single j 1)).mul_right).mul_right
    have h2_int := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := volume) h2_cd h2_cs (single j 1)
    have hd1 (x : Vec3) : fderiv ℝ (fun y ↦ χ₁ y * χ₂ t * vortPsi p M (u (y, t)) *
          fderiv ℝ (fun z' ↦ u (z', t)) y (single j 1)) x (single j 1) =
        fderiv ℝ χ₁ x (single j 1) * χ₂ t * vortPsi p M (u (x, t)) *
            fderiv ℝ (fun z' ↦ u (z', t)) x (single j 1) +
          (χ₁ x * χ₂ t) * vortHWeight p M (u (x, t)) *
            (fderiv ℝ (fun z' ↦ u (z', t)) x (single j 1)) ^ 2 +
          (χ₁ x * χ₂ t) * vortPsi p M (u (x, t)) * fderiv ℝ (fun y ↦
            fderiv ℝ (fun z' ↦ u (z', t)) y (single j 1)) x (single j 1) := by
      have ha := ((hχ₁_cd.differentiable (by simp) x).hasFDerivAt.mul_const (χ₂ t))
      have hb := ((hasDerivAt_vortPsi p M (u (x, t))).comp_hasFDerivAt x
        ((hu_t.differentiable (by simp) x).hasFDerivAt))
      have hc := (((hu_t.fderiv_right (m := 1) (by simp)).clm_apply
        (contDiff_const (c := single j 1))).differentiable one_ne_zero x).hasFDerivAt
      have hmul : HasFDerivAt (fun y ↦ χ₁ y * χ₂ t * vortPsi p M (u (y, t)) *
          fderiv ℝ (fun z' ↦ u (z', t)) y (single j 1)) _ x := (ha.mul hb).mul hc
      rw [hmul.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply]
      ring
    have hd2 (x : Vec3) : fderiv ℝ (fun y ↦
          fderiv ℝ χ₁ y (single j 1) * χ₂ t * vortPhi p M (u (y, t))) x (single j 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) x (single j 1) * χ₂ t *
            vortPhi p M (u (x, t)) +
          fderiv ℝ χ₁ x (single j 1) * χ₂ t * vortPsi p M (u (x, t)) *
            fderiv ℝ (fun z' ↦ u (z', t)) x (single j 1) := by
      have ha := ((((hχ₁_cd.fderiv_right (m := 1) (by simp)).clm_apply
        (contDiff_const (c := single j 1))).differentiable one_ne_zero x).hasFDerivAt.mul_const
        (χ₂ t))
      have hb := ((hasDerivAt_vortPhi p M (u (x, t))).comp_hasFDerivAt x
        ((hu_t.differentiable (by simp) x).hasFDerivAt))
      have hmul : HasFDerivAt (fun y ↦
          fderiv ℝ χ₁ y (single j 1) * χ₂ t * vortPhi p M (u (y, t))) _ x := ha.mul hb
      rw [hmul.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    simp_rw [hd1] at h1_int
    simp_rw [hd2] at h2_int
    have ha_i : Integrable (fun x : Vec3 ↦ fderiv ℝ χ₁ x (single j 1) * χ₂ t *
        vortPsi p M (u (x, t)) * fderiv ℝ (fun z' ↦ u (z', t)) x (single j 1)) volume :=
      ((((hχ₁_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous.mul
        continuous_const).mul ((contDiff_vortPsi p M).continuous.comp hu_t.continuous) |>.mul
        (((hu_t.fderiv_right (m := 1) (by simp)).clm_apply
          contDiff_const).continuous)).integrable_of_hasCompactSupport
        ((hasCompactSupport_fderiv_apply hχ₁_cs (single j 1)).mul_right.mul_right.mul_right)
    have hb_i : Integrable (fun x : Vec3 ↦ (χ₁ x * χ₂ t) * vortHWeight p M (u (x, t)) *
        (fderiv ℝ (fun z' ↦ u (z', t)) x (single j 1)) ^ 2) volume :=
      (((hχ₁_cd.continuous.mul continuous_const).mul
        ((contDiff_vortHWeight p M).continuous.comp hu_t.continuous)).mul
        (((hu_t.fderiv_right (m := 1) (by simp)).clm_apply
          contDiff_const).continuous.pow 2)).integrable_of_hasCompactSupport
        ((hχ₁_cs.mul_right).mul_right.mul_right)
    have hc_i : Integrable (fun x : Vec3 ↦ (χ₁ x * χ₂ t) * vortPsi p M (u (x, t)) *
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z' ↦ u (z', t)) y (single j 1)) x (single j 1))
        volume :=
      (((hχ₁_cd.continuous.comp continuous_id |>.mul continuous_const).mul
        ((contDiff_vortPsi p M).continuous.comp hu_t.continuous)).mul
        ((((hu_t.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
          (m := 1) (by simp)).clm_apply contDiff_const).continuous).integrable_of_hasCompactSupport
        ((hχ₁_cs.mul_right).mul_right.mul_right)
    have hd_i : Integrable (fun x : Vec3 ↦
        fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) x (single j 1) * χ₂ t *
          vortPhi p M (u (x, t))) volume :=
      ((hd2x_cd.continuous.mul continuous_const).mul
        ((contDiff_vortPhi p M).continuous.comp hu_t.continuous)).integrable_of_hasCompactSupport
        ((hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hχ₁_cs (single j 1))
          (single j 1)).mul_right.mul_right)
    have hadd1 := integral_add ha_i hb_i
    have hadd2 := integral_add (ha_i.add hb_i) hc_i
    have hadd3 := integral_add hd_i ha_i
    simp only [Pi.add_apply] at hadd1 hadd2 hadd3
    dsimp only at hadd1 hadd2 hadd3 ⊢
    rw [hadd2, hadd1] at h1_int
    rw [hadd3] at h2_int
    linarith [integral_neg (μ := volume) (fun x ↦ (χ₁ x * χ₂ t) * vortPsi p M (u (x, t)) *
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z' ↦ u (z', t)) y (single j 1)) x (single j 1))]
  have hIBP_lap :
      -∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * Δ (fun x ↦ u (x, z.2)) z.1 =
        (∑ j : Fin 3, ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (u z) *
            (fderiv ℝ (fun x ↦ u (x, z.2)) z.1 (single j 1)) ^ 2) -
          ∫ z in S, Δ χ₁ z.1 * χ₂ z.2 * vortPhi p M (u z) := by
    have hL_sum :
        -∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * Δ (fun x ↦ u (x, z.2)) z.1 =
          ∑ j : Fin 3, -∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1))
              z.1 (single j 1) := by
      have hcongr : ∀ z : Spacetime3,
          (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) * Δ (fun x ↦ u (x, z.2)) z.1 =
            ∑ j : Fin 3, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
              fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1))
                z.1 (single j 1) := fun z ↦ by
        have hu_sl : ContDiff ℝ ∞ (fun x ↦ u (x, z.2)) :=
          hu_cd.comp (contDiff_id.prodMk contDiff_const)
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
          ((hu_sl.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z.1),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.basisFun_apply]
      rw [Finset.sum_neg_distrib]
      congr 1
      have hi_j (j : Fin 3) : IntegrableOn (fun z : Spacetime3 ↦
          (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1))
              z.1 (single j 1)) S volume := by
        refine (hInt_all (g := fun z : Spacetime3 ↦ (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1)) z.1
              (single j 1))
            ?_ fun z hz ↦ by rw [hz_out_prod z hz, zero_mul, zero_mul]).1.restrict
        have heq : (fun z : Spacetime3 ↦ fderiv ℝ (fun y ↦
              fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1)) z.1 (single j 1)) =
            fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u w (single j 1, 0)) z (single j 1, 0) :=
          funext fun z ↦ by
            have hsub : (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1)) =
                fun y ↦ fderiv ℝ u (y, z.2) (single j 1, 0) :=
              funext fun y ↦ hdx_eq u hu_cd j (y, z.2)
            rw [hsub]
            exact hdx_eq (fun w ↦ fderiv ℝ u w (single j 1, 0))
              ((hu_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) j z
        have hdd_cont : Continuous (fun z ↦
            fderiv ℝ (fun w ↦ fderiv ℝ u w (single j 1, 0)) z (single j 1, 0)) :=
          ((((hu_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
            (m := 1) (by simp)).clm_apply contDiff_const).continuous
        exact ((hχ₁_cd.continuous.comp continuous_fst).mul
          (hχ₂_cd.continuous.comp continuous_snd)).mul
          ((contDiff_vortPsi p M).continuous.comp hu_cd.continuous) |>.mul (heq ▸ hdd_cont)
      have hi01 : IntegrableOn (fun z : Spacetime3 ↦
          (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
              fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single 0 1))
                z.1 (single 0 1) +
            (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
              fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single 1 1))
                z.1 (single 1 1))
          S volume := (hi_j 0).add (hi_j 1)
      rw [Fin.sum_univ_three, ← integral_add (hi_j 0) (hi_j 1), ← integral_add hi01 (hi_j 2)]
      exact setIntegral_congr_fun hS_m fun z _ ↦ by rw [hcongr z, Fin.sum_univ_three]
    have hR_sum : ∫ z in S, Δ χ₁ z.1 * χ₂ z.2 * vortPhi p M (u z) =
        ∑ j : Fin 3, ∫ z in S,
          fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) z.1 (single j 1) *
            χ₂ z.2 * vortPhi p M (u z) := by
      have hi_j (j : Fin 3) : IntegrableOn (fun z : Spacetime3 ↦
          fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) z.1 (single j 1) *
            χ₂ z.2 * vortPhi p M (u z)) S volume := by
        have hd2x_cd : ContDiff ℝ ∞
            (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) x (single j 1)) :=
          (((hχ₁_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
            (m := ∞) (by simp)).clm_apply contDiff_const
        have hd2x_out : ∀ x ∉ euclidBall 0 R, fderiv ℝ (fun y ↦
              fderiv ℝ χ₁ y (single j 1)) x (single j 1) = 0 := fun x hx ↦ by
          have h0 : (fun y ↦ fderiv ℝ χ₁ y (single j 1)) =ᶠ[𝓝 x] 0 := by
            have hnot : x ∉ tsupport χ₁ := fun hm ↦ hx (hχ₁_sub hm)
            filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).eventually_nhds] with y hy
            have hy' : χ₁ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := hy
            simp [hy'.fderiv_eq]
          simp [h0.fderiv_eq]
        refine (hInt_all (g := fun z : Spacetime3 ↦ fderiv ℝ (fun y ↦
              fderiv ℝ χ₁ y (single j 1)) z.1 (single j 1) * χ₂ z.2 * vortPhi p M (u z))
            (((hd2x_cd.continuous.comp continuous_fst).mul
              (hχ₂_cd.continuous.comp continuous_snd)).mul
              ((contDiff_vortPhi p M).continuous.comp hu_cd.continuous)) fun z hz ↦ by
          by_cases hx : z.1 ∈ euclidBall 0 R
          · rw [(hz_out_t fun ht ↦ hz ⟨hx, ht⟩).1, mul_zero, zero_mul]
          · rw [hd2x_out z.1 hx, zero_mul, zero_mul]).1.restrict
      have hi01 : IntegrableOn (fun z : Spacetime3 ↦
          fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single 0 1)) z.1 (single 0 1) *
              χ₂ z.2 * vortPhi p M (u z) +
            fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single 1 1)) z.1 (single 1 1) *
              χ₂ z.2 * vortPhi p M (u z)) S volume := (hi_j 0).add (hi_j 1)
      rw [Fin.sum_univ_three, ← integral_add (hi_j 0) (hi_j 1), ← integral_add hi01 (hi_j 2)]
      refine setIntegral_congr_fun hS_m fun z _ ↦ ?_
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
        ((hχ₁_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z.1),
        Fin.sum_univ_three]
      simp only [EuclideanSpace.basisFun_apply]; ring
    have hL' :
        ∑ j : Fin 3, -∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u z) *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (single j 1))
              z.1 (single j 1) =
          ∑ j : Fin 3, ((∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (u z) *
              (fderiv ℝ (fun x ↦ u (x, z.2)) z.1 (single j 1)) ^ 2) -
            ∫ z in S, fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) z.1 (single j 1) *
              χ₂ z.2 * vortPhi p M (u z)) :=
      Finset.sum_congr rfl fun j _ ↦ hIBP_lap_j j
    rw [hL_sum, hR_sum, hL', Finset.sum_sub_distrib]
  have hΔχ₁_c : Continuous (Δ χ₁) := by
    have heq : Δ χ₁ = fun x ↦
        ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) x (single j 1) := by
      ext x
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
        ((hχ₁_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [EuclideanSpace.basisFun_apply]
    have hjc (j : Fin 3) : Continuous (fun x ↦
        fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) x (single j 1)) :=
      ((((hχ₁_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := 1) (by simp)).clm_apply contDiff_const).continuous
    rw [heq]
    simp only [Fin.sum_univ_three]
    exact ((hjc 0).add (hjc 1)).add (hjc 2)
  have hrhs_split :
      ∫ z in S, (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) * vortPhi p M (u z) =
        (∫ z in S, (χ₁ z.1 * deriv χ₂ z.2) * vortPhi p M (u z)) +
          ∫ z in S, Δ χ₁ z.1 * χ₂ z.2 * vortPhi p M (u z) := by
    have h1 : IntegrableOn (fun z : Spacetime3 ↦
        (χ₁ z.1 * deriv χ₂ z.2) * vortPhi p M (u z)) S volume :=
      (hInt_all (g := fun z : Spacetime3 ↦ (χ₁ z.1 * deriv χ₂ z.2) * vortPhi p M (u z))
        (((hχ₁_cd.continuous.comp continuous_fst).mul
          ((hχ₂_cd.continuous_deriv (by simp)).comp continuous_snd)).mul
          ((contDiff_vortPhi p M).continuous.comp hu_cd.continuous)) fun z hz ↦ by
        by_cases hx : z.1 ∈ euclidBall 0 R
        · rw [(hz_out_t fun ht ↦ hz ⟨hx, ht⟩).2, mul_zero, zero_mul]
        · rw [(hz_out_x hx).1, zero_mul, zero_mul]).1.restrict
    have h2 : IntegrableOn (fun z : Spacetime3 ↦ Δ χ₁ z.1 * χ₂ z.2 * vortPhi p M (u z))
        S volume :=
      (hInt_all (g := fun z : Spacetime3 ↦ Δ χ₁ z.1 * χ₂ z.2 * vortPhi p M (u z))
        (((hΔχ₁_c.comp continuous_fst).mul (hχ₂_cd.continuous.comp continuous_snd)).mul
          ((contDiff_vortPhi p M).continuous.comp hu_cd.continuous)) fun z hz ↦ by
        by_cases hx : z.1 ∈ euclidBall 0 R
        · rw [(hz_out_t fun ht ↦ hz ⟨hx, ht⟩).1, mul_zero, zero_mul]
        · rw [(hz_out_x hx).2.2, zero_mul, zero_mul]).1.restrict
    rw [← integral_add h1 h2]
    exact setIntegral_congr_fun hS_m fun z _ ↦ by ring
  rw [hrhs_split]
  linarith [hsum_zero, hIBP_t, hIBP_lap]

lemma vorticityComp_zero_vel (z : Spacetime3) : vorticityComp 0 z = 0 := by
  simp [vorticityComp_apply]

@[simp] lemma sliceConv_neg {r : ℝ} (hr : 0 < r) (f : Spacetime3 → ℝ) (z : Spacetime3) :
    sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) (-f) z =
      -sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z := by
  have hmB₃ : MeasurableSet (euclidBall (0 : Vec3) (3 / 4)) :=
    (isOpen_euclidBall 0 (3 / 4)).measurableSet
  rw [sliceConv_eq_integral hmB₃ (spatialBump hr),
    sliceConv_eq_integral hmB₃ (spatialBump hr), ← integral_neg]
  refine setIntegral_congr_fun hmB₃ fun y _ ↦ ?_
  simp [mul_neg]

theorem energy_eq_sliceConv {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ}
    {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v q)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      (∫ x in euclidBall 0 (3 / 4), ‖v (x, t)‖ ^ 2) ≤ (hsw.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) ∧
      IsDistributionalDivFreeOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hmom : IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v H q)
    (hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (3 / 4)), v z 2 = 0)
    {R δ r p M : ℝ} (hR : 0 < R) (hR₃ : R < 3 / 4) (hδ : 0 < δ) (hδR : δ < R ^ 2)
    (hr : 0 < r) (hrR : r < 3 / 4 - R) (hp : 7 / 5 ≤ p) (hM : 0 < M)
    {χ₁ : Vec3 → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁)
    (hχ₁_sub : tsupport χ₁ ⊆ euclidBall 0 R)
    {χ₂ : ℝ → ℝ} (hχ₂_cd : ContDiff ℝ ∞ χ₂)
    (hχ₂_sub : tsupport χ₂ ⊆ Ioo (-R ^ 2) (-δ)) :
    let vort := vorticityComp H
    let vort_r := sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) vort
    let S := euclidBall 0 R ×ˢ Ioo (-R ^ 2) (-δ)
    ∑ j : Fin 3, ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (vort_r z) *
        (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 =
      (∫ z in S, (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2 +
          (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
            v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2) * vortPhi p M (vort_r z)) -
        ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) *
          (spatialComm (euclidBall 0 (3 / 4)) hr 0
              (fun y ↦ v (y, z.2) 0) (fun y ↦ vort (y, z.2)) z.1 +
            spatialComm (euclidBall 0 (3 / 4)) hr 1
              (fun y ↦ v (y, z.2) 1) (fun y ↦ vort (y, z.2)) z.1) := by
  intro vort vort_r S
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  let I_R : Set ℝ := Ioo (-R ^ 2) (-δ)
  have hQ₃_fin : volume Q₃ < ⊤ := volume_parabolicCyl_lt_top (0, 0) (3 / 4)
  have : IsFiniteMeasure (volume.restrict Q₃) := ⟨by simp [hQ₃_fin]⟩
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    ext w; simp [Q₃, B₃, I₃, parabolicCyl_def, euclidBall_def]
  have hB₃_fin : volume B₃ < ⊤ := by
    dsimp only [B₃]; rw [euclidBall_def]; exact measure_ball_lt_top
  have hI₃_fin : volume I₃ < ⊤ := measure_Ioo_lt_top
  have hS_m : MeasurableSet S := measurableSet_ball.prod measurableSet_Ioo
  have hS_fin : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by rw [euclidBall_def]; exact measure_ball_lt_top)
      measure_Ioo_lt_top
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS_fin]⟩
  have hv_m : AEStronglyMeasurable v (volume.restrict Q₃) := by
    rw [hQ₃_eq]; exact (isSuitableWeakSolutionOn_iff.mp hsw).2.2.1
  have hv_bdd : HasSliceL2BoundOn v (0, 0) (3 / 4) :=
    ⟨_, hsw.2.2.2.2.2.2.2.2.choose_spec.choose_spec.1, by
      simpa only [zero_sub] using hslice.mono fun t ⟨hm, hle, _⟩ ↦ ⟨hm, hle⟩⟩
  have hv_103 := integrableOn_parabolicCyl_norm_rpow_ten_div_three (by norm_num) hv_m hv_bdd hH_int
    (by simpa only [zero_sub] using hslice.mono fun t ⟨_, _, hw, _⟩ ↦ hw)
  have hv_2 : MemLp v 2 (volume.restrict Q₃) := by
    have hm103 : MemLp v (ENNReal.ofReal (10 / 3)) (volume.restrict Q₃) :=
      (integrable_norm_rpow_iff hv_m (by norm_num) ENNReal.ofReal_ne_top).mp
        (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact hv_103)
    simpa using hm103.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 10 / 3))
  have hH_2 (i j : Fin 3) : MemLp (fun w ↦ H w i j) 2 (volume.restrict Q₃) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr (hH_int.mono' ?_ ?_)
    · exact ((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable hH_meas
    · exact (((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
        hH_meas).pow 2
    · filter_upwards with w
      rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
  have hω_2 : MemLp vort 2 (volume.restrict Q₃) := (hH_2 1 0).sub (hH_2 0 1)
  have hω_1 : IntegrableOn vort Q₃ volume := hω_2.integrable one_le_two
  have hω_sl : MemLp (fun s ↦ ∫ y in B₃, |vort (y, s)|) 2 (volume.restrict I₃) :=
    memLp_slice_integral_abs_of_memLp_two hB₃_fin hI₃_fin (hQ₃_eq ▸ hω_2)
  have hvω_1 (j : Fin 3) : IntegrableOn (fun w ↦ v w j * vort w) Q₃ volume :=
    ((memLp_piLp_iff.mp hv_2) j).integrable_mul hω_2
  have hvω_sl (j : Fin 3) :
      MemLp (fun s ↦ ∫ y in B₃, |v (y, s) j * vort (y, s)|) 2 (volume.restrict I₃) := by
    simpa only [zero_sub] using
      memLp_slice_integral_abs_mul (z₀ := ((0 : Vec3), (0 : ℝ))) (R₀ := 3 / 4) hv_m hv_bdd hω_2 j
  have hslice' : ∀ᵐ t ∂volume.restrict I₃,
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict B₃) ∧
      (∫ x in B₃, ‖v (x, t)‖ ^ 2) ≤ (hsw.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn B₃ (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) :=
    hslice.mono fun t ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩
  let ε₀ : ℝ := min ((3 / 4 : ℝ) ^ 2 - R ^ 2) δ
  have hε₀ : 0 < ε₀ := lt_min (by nlinarith) hδ
  have hI_sub : I_R ⊆ I₃ := fun s hs ↦ by
    have hR2 : R ^ 2 < (3 / 4 : ℝ) ^ 2 := by nlinarith
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hS_sub : S ⊆ Q₃ := by
    rw [hQ₃_eq]
    exact Set.prod_mono (by
      dsimp only [B₃]; rw [euclidBall_def, euclidBall_def]
      exact Metric.ball_subset_ball hR₃.le) hI_sub
  let u_eps (ε : ℝ) (z : Spacetime3) : ℝ :=
    if hε : 0 < ε then
      stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
        ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ vort z
    else 0
  let du_eps (j : Fin 3) (ε : ℝ) (z : Spacetime3) : ℝ :=
    if hε : 0 < ε then
      fderiv ℝ (fun x ↦
        stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
          ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ vort (x, z.2)) z.1 (single j 1)
    else 0
  let dF_eps (k : Fin 3) (ε : ℝ) (z : Spacetime3) : ℝ :=
    if hε : 0 < ε then
      fderiv ℝ (fun x ↦
        stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
          ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ (fun w ↦ v w k * vort w)
          (x, z.2)) z.1 (single k 1)
    else 0
  have hχ₁_cs : HasCompactSupport χ₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (subset_closure.trans (hχ₁_sub.trans
        (by rw [euclidBall_def]; exact ball_subset_closedBall)))
  have hχ₂_cs : HasCompactSupport χ₂ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_closure.trans (hχ₂_sub.trans Ioo_subset_Icc_self))
  have h_eq_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ j : Fin 3, ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (u_eps ε z) *
          (du_eps j ε z) ^ 2 =
        (∫ z in S, (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) *
            vortPhi p M (u_eps ε z)) -
          ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u_eps ε z) *
            (dF_eps 0 ε z + dF_eps 1 ε z) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε ⟨hε, hε_lt⟩
    simpa only [u_eps, du_eps, dF_eps, hε, ↓reduceDIte] using
      stMollify_vorticityComp_energy_eps_eq (p := p) (M := M) hsw hslice' hH_meas hH_int hmom hv2
        hR hR₃ hδ hδR hr hrR hε (hε_lt.trans_le (min_le_left _ _))
        (hε_lt.trans_le (min_le_right _ _)) hχ₁_cd hχ₁_sub hχ₂_cd hχ₂_sub
  have hu_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (u_eps ε) 2 (volume.restrict S) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact memLp_two_of_continuousOn_subset
      (by
        simpa [u_eps, hε] using (contDiff_stMollify (measurableSet_parabolicCyl (0, 0) (3 / 4))
          (spatialBump hr) ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ hω_1).continuous)
      measurableSet_Ioo hI_sub
  have hdu_mem (j : Fin 3) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      MemLp (du_eps j ε) 2 (volume.restrict S) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hu_cd := contDiff_stMollify (measurableSet_parabolicCyl (0, 0) (3 / 4))
      (spatialBump hr) ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ hω_1
    have hc : Continuous (fun z : Spacetime3 ↦
        fderiv ℝ (fun x ↦
          stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ vort (x, z.2)) z.1 (single j 1)) := by
      have heq : (fun z : Spacetime3 ↦
          fderiv ℝ (fun x ↦
            stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
              ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ vort (x, z.2)) z.1 (single j 1)) =
          fun z ↦ fderiv ℝ (stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ vort) z (single j 1, 0) :=
        funext fun z ↦ by
          have h1 := (hu_cd.differentiable (by simp) z).hasFDerivAt
          have h2 : HasFDerivAt (fun x : Vec3 ↦ (x, z.2))
              (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
            (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
          change fderiv ℝ (stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ vort ∘ fun x ↦ (x, z.2))
            z.1 (single j 1) = _
          rw [(h1.comp z.1 h2).fderiv]; rfl
      rw [heq]
      exact ((hu_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
    exact memLp_two_of_continuousOn_subset (by simpa [du_eps, hε] using hc)
      measurableSet_Ioo hI_sub
  have hdF_mem (k : Fin 3) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      MemLp (dF_eps k ε) 2 (volume.restrict S) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hF_cd := contDiff_stMollify (measurableSet_parabolicCyl (0, 0) (3 / 4))
      (spatialBump hr) ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ (hvω_1 k)
    have hc : Continuous (fun z : Spacetime3 ↦
        fderiv ℝ (fun x ↦
          stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ (fun w ↦ v w k * vort w) (x, z.2))
          z.1 (single k 1)) := by
      have heq : (fun z : Spacetime3 ↦
          fderiv ℝ (fun x ↦
            stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
              ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ (fun w ↦ v w k * vort w) (x, z.2))
            z.1 (single k 1)) =
          fun z ↦ fderiv ℝ (stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ (fun w ↦ v w k * vort w))
            z (single k 1, 0) :=
        funext fun z ↦ by
          have h1 := (hF_cd.differentiable (by simp) z).hasFDerivAt
          have h2 : HasFDerivAt (fun x : Vec3 ↦ (x, z.2))
              (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
            (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
          change fderiv ℝ (stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ (fun w ↦ v w k * vort w) ∘
              fun x ↦ (x, z.2))
            z.1 (single k 1) = _
          rw [(h1.comp z.1 h2).fderiv]; rfl
      rw [heq]
      exact ((hF_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
    exact memLp_two_of_continuousOn_subset (by simpa [dF_eps, hε] using hc)
      measurableSet_Ioo hI_sub
  have hω_r_mem : MemLp vort_r 2 (volume.restrict S) :=
    memLp_sliceConv_on_prod hI_sub hr hω_1 hω_sl
  have hdu_0_mem (j : Fin 3) :
      MemLp (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j) 2
        (volume.restrict S) :=
    memLp_sliceConvDeriv_on_prod hI_sub hr hω_1 hω_sl j
  have hdF_0_mem (k : Fin 3) :
      MemLp (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
        (fun w ↦ v w k * vort w) k) 2 (volume.restrict S) :=
    memLp_sliceConvDeriv_on_prod hI_sub hr (hvω_1 k) (hvω_sl k) k
  have hu_lim : Tendsto (fun ε ↦ ∫ z in S, |u_eps ε z - vort_r z| ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_sq_stMollify_sub_sliceConv_on hR hr measurableSet_Ioo hI_sub hω_1 hω_sl
  have hdu_lim (j : Fin 3) :
      Tendsto (fun ε ↦ ∫ z in S,
          |du_eps j ε z - sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z| ^ 2)
        (𝓝[>] 0) (𝓝 0) :=
    tendsto_sq_fderiv_stMollify_sub_sliceConvDeriv_on hR hr measurableSet_Ioo hI_sub hω_1
      hω_sl j
  have hdF_lim (k : Fin 3) :
      Tendsto (fun ε ↦ ∫ z in S,
          |dF_eps k ε z - sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
            (fun w ↦ v w k * vort w) k z| ^ 2)
        (𝓝[>] 0) (𝓝 0) :=
    tendsto_sq_fderiv_stMollify_sub_sliceConvDeriv_on hR hr measurableSet_Ioo hI_sub
      (hvω_1 k) (hvω_sl k) k
  have hθ_c : Continuous (fun z : Spacetime3 ↦ χ₁ z.1 * χ₂ z.2) :=
    (hχ₁_cd.continuous.comp continuous_fst).mul (hχ₂_cd.continuous.comp continuous_snd)
  have hK : IsCompact (closedBall (0 : Vec3) R ×ˢ Icc (-R ^ 2) (-δ)) :=
    (isCompact_closedBall 0 R).prod isCompact_Icc
  have hSK : S ⊆ closedBall (0 : Vec3) R ×ˢ Icc (-R ^ 2) (-δ) :=
    Set.prod_mono (by rw [euclidBall_def]; exact ball_subset_closedBall) Ioo_subset_Icc_self
  have hθ_cs : HasCompactSupport (fun z : Spacetime3 ↦ χ₁ z.1 * χ₂ z.2) :=
    HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ by
      have hne : χ₁ z.1 ≠ 0 ∧ χ₂ z.2 ≠ 0 := by simpa [Function.mem_support] using hz
      exact ⟨ball_subset_closedBall
          (by simpa [euclidBall_def] using hχ₁_sub (subset_closure hne.1)),
        Ioo_subset_Icc_self (hχ₂_sub (subset_closure hne.2))⟩
  obtain ⟨Cθ', hCθ'⟩ := hθ_cs.exists_bound_of_continuous hθ_c
  let Cθ : ℝ := max Cθ' 0
  have hCθ_nn : 0 ≤ Cθ := le_max_right _ _
  have hθ_bdd : ∀ z : Spacetime3, |χ₁ z.1 * χ₂ z.2| ≤ Cθ := fun z ↦
    le_trans (by simpa [Real.norm_eq_abs] using hCθ' z) (le_max_left _ _)
  obtain ⟨CH, LH, _, _, hH_bdd, hH_lip⟩ := vortHWeight_bdd_lip hp hM
  have hLHS_lim :
      Tendsto (fun ε ↦ ∑ j : Fin 3,
          ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (u_eps ε z) * (du_eps j ε z) ^ 2)
        (𝓝[>] 0)
        (𝓝 (∑ j : Fin 3, ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2)) := by
    have htj (j : Fin 3) :=
      tendsto_setIntegral_bdd_lip_sq_of_l2 hS_m hS_fin hθ_c.aestronglyMeasurable hθ_bdd
        (contDiff_vortHWeight p M).continuous hH_bdd hH_lip hu_mem (hdu_mem j) hω_r_mem
        (hdu_0_mem j) hu_lim (hdu_lim j)
    simp only [Fin.sum_univ_three]
    exact ((htj 0).add (htj 1)).add (htj 2)
  obtain ⟨LΦ, hLΦ, hΦ_lip⟩ := vortPhi_lipschitz hp hM
  have hΦ_mem (f : Spacetime3 → ℝ) (hf : MemLp f 2 (volume.restrict S)) :
      MemLp (fun z ↦ vortPhi p M (f z)) 2 (volume.restrict S) := by
    have hm := (contDiff_vortPhi p M).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
    refine ((memLp_const |vortPhi p M 0|).add (hf.norm.const_mul LΦ)).mono' hm ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have hbd := hΦ_lip (f z) 0
    rw [sub_zero] at hbd
    have htri : |vortPhi p M (f z)| - |vortPhi p M 0| ≤ |vortPhi p M (f z) - vortPhi p M 0| :=
      abs_sub_abs_le_abs_sub _ _
    change |vortPhi p M (f z)| ≤ |vortPhi p M 0| + LΦ * ‖f z‖
    rw [Real.norm_eq_abs]
    linarith
  have hΔχ₁_c : Continuous (Δ χ₁) := by
    have heq : Δ χ₁ = fun x ↦
        ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) x (single j 1) := by
      ext x
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
        ((hχ₁_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [EuclideanSpace.basisFun_apply]
    have hjc (j : Fin 3) : Continuous (fun x ↦
        fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) x (single j 1)) :=
      ((((hχ₁_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := 1) (by simp)).clm_apply contDiff_const).continuous
    rw [heq]
    simp only [Fin.sum_univ_three]
    exact ((hjc 0).add (hjc 1)).add (hjc 2)
  have hRHS1_lim :
      Tendsto (fun ε ↦ ∫ z in S,
          (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) * vortPhi p M (u_eps ε z))
        (𝓝[>] 0)
        (𝓝 (∫ z in S,
          (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) * vortPhi p M (vort_r z))) := by
    let g₁ : Spacetime3 → ℝ :=
      fun z ↦ χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2
    have hg₁_c : Continuous g₁ :=
      ((hχ₁_cd.continuous.comp continuous_fst).mul
        ((hχ₂_cd.continuous_deriv (by simp)).comp continuous_snd)).add
        ((hΔχ₁_c.comp continuous_fst).mul (hχ₂_cd.continuous.comp continuous_snd))
    have hg₁_mem : MemLp g₁ 2 (volume.restrict S) :=
      memLp_two_of_continuousOn_subset hg₁_c measurableSet_Ioo hI_sub
    have hu_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntegrableOn (fun z ↦ |u_eps ε z - vort_r z| ^ 2) S volume :=
      hu_mem.mono fun _ h ↦ by
        simpa [IntegrableOn, Real.norm_eq_abs] using (h.sub hω_r_mem).integrable_sq
    have hΦ_lim : Tendsto
        (fun ε ↦ ∫ z in S, |vortPhi p M (u_eps ε z) - vortPhi p M (vort_r z)| ^ 2)
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_setIntegral_lip_comp_sq hS_m hLΦ hΦ_lip hu_lim hu_int
    have hmul := tendsto_setIntegral_mul_of_l2 hS_m (hu_mem.mono fun _ h ↦ hΦ_mem _ h)
      (hΦ_mem _ hω_r_mem) hg₁_mem hΦ_lim
    have heq_seq (ε : ℝ) :
        (∫ z in S, g₁ z * vortPhi p M (u_eps ε z)) =
          ∫ z in S, vortPhi p M (u_eps ε z) * g₁ z :=
      setIntegral_congr_fun hS_m fun _ _ ↦ mul_comm _ _
    have heq_lim :
        (∫ z in S, g₁ z * vortPhi p M (vort_r z)) =
          ∫ z in S, vortPhi p M (vort_r z) * g₁ z :=
      setIntegral_congr_fun hS_m fun _ _ ↦ mul_comm _ _
    change Tendsto (fun ε ↦ ∫ z in S, g₁ z * vortPhi p M (u_eps ε z)) (𝓝[>] 0)
      (𝓝 (∫ z in S, g₁ z * vortPhi p M (vort_r z)))
    simpa only [heq_seq, heq_lim] using hmul
  obtain ⟨Cψ, hCψ, hψ_bdd⟩ := vortPsi_bdd hp hM
  obtain ⟨LΨ, hLΨ, _, hΨ_lip⟩ := vortPsi_lipschitz hp hM
  have hRHS2_lim :
      Tendsto (fun ε ↦ ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u_eps ε z) *
          (dF_eps 0 ε z + dF_eps 1 ε z))
        (𝓝[>] 0)
        (𝓝 (∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) (fun w ↦ v w 0 * vort w) 0 z +
            sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
              (fun w ↦ v w 1 * vort w) 1 z))) := by
    let f₂ (ε : ℝ) (z : Spacetime3) : ℝ := (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u_eps ε z)
    let f₂₀ (z : Spacetime3) : ℝ := (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z)
    let g₂ (ε : ℝ) (z : Spacetime3) : ℝ := dF_eps 0 ε z + dF_eps 1 ε z
    let g₂₀ (z : Spacetime3) : ℝ :=
      sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) (fun w ↦ v w 0 * vort w) 0 z +
        sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) (fun w ↦ v w 1 * vort w) 1 z
    have hf₂_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (f₂ ε) 2 (volume.restrict S) :=
      hu_mem.mono fun ε hε ↦ MemLp.of_bound
        (hθ_c.aestronglyMeasurable.mul
          ((contDiff_vortPsi p M).continuous.comp_aestronglyMeasurable hε.aestronglyMeasurable))
        (Cθ * Cψ) (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hθ_bdd z) (hψ_bdd _) (abs_nonneg _) hCθ_nn)
    have hf₂₀_mem : MemLp f₂₀ 2 (volume.restrict S) :=
      MemLp.of_bound
        (hθ_c.aestronglyMeasurable.mul
          ((contDiff_vortPsi p M).continuous.comp_aestronglyMeasurable
            hω_r_mem.aestronglyMeasurable))
        (Cθ * Cψ) (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hθ_bdd z) (hψ_bdd _) (abs_nonneg _) hCθ_nn)
    have hg₂_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (g₂ ε) 2 (volume.restrict S) :=
      (hdF_mem 0).and (hdF_mem 1) |>.mono fun _ ⟨h0, h1⟩ ↦ h0.add h1
    have hg₂₀_mem : MemLp g₂₀ 2 (volume.restrict S) := (hdF_0_mem 0).add (hdF_0_mem 1)
    have hf₂_lim :
        Tendsto (fun ε ↦ ∫ z in S, |f₂ ε z - f₂₀ z| ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hψ_lim : Tendsto (fun ε ↦ ∫ z in S,
          |vortPsi p M (u_eps ε z) - vortPsi p M (vort_r z)| ^ 2) (𝓝[>] 0) (𝓝 0) :=
        tendsto_setIntegral_lip_comp_sq hS_m hLΨ hΨ_lip hu_lim
          (hu_mem.mono fun _ h ↦ by
            simpa [IntegrableOn, Real.norm_eq_abs] using (h.sub hω_r_mem).integrable_sq)
      have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∫ z in S, |f₂ ε z - f₂₀ z| ^ 2 ≤
            Cθ ^ 2 * ∫ z in S, |vortPsi p M (u_eps ε z) - vortPsi p M (vort_r z)| ^ 2 := by
        filter_upwards [hf₂_mem, hu_mem] with ε hfε huε
        have hi1 : IntegrableOn (fun z ↦ |f₂ ε z - f₂₀ z| ^ 2) S volume := by
          simpa [IntegrableOn, Real.norm_eq_abs] using (hfε.sub hf₂₀_mem).integrable_sq
        have hi2 : IntegrableOn
            (fun z ↦ |vortPsi p M (u_eps ε z) - vortPsi p M (vort_r z)| ^ 2) S volume := by
          refine ((huε.sub hω_r_mem).integrable_sq.norm.const_mul (LΨ ^ 2)).mono' ?_ ?_
          · exact (continuous_abs.comp_aestronglyMeasurable
              (((contDiff_vortPsi p M).continuous.comp_aestronglyMeasurable
                huε.aestronglyMeasurable).sub
                ((contDiff_vortPsi p M).continuous.comp_aestronglyMeasurable
                  hω_r_mem.aestronglyMeasurable))).pow 2
          · filter_upwards with z
            rw [Real.norm_of_nonneg (sq_nonneg _), Pi.sub_apply, Real.norm_eq_abs, abs_pow]
            calc |vortPsi p M (u_eps ε z) - vortPsi p M (vort_r z)| ^ 2
                ≤ (LΨ * |u_eps ε z - vort_r z|) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hΨ_lip _ _) 2
              _ = LΨ ^ 2 * |u_eps ε z - vort_r z| ^ 2 := by ring
        rw [← integral_const_mul]
        refine integral_mono hi1 (hi2.const_mul (Cθ ^ 2)) fun z ↦ ?_
        have hfac : f₂ ε z - f₂₀ z =
            (χ₁ z.1 * χ₂ z.2) * (vortPsi p M (u_eps ε z) - vortPsi p M (vort_r z)) := by
          dsimp only [f₂, f₂₀]; ring
        rw [hfac, abs_mul]
        calc (|χ₁ z.1 * χ₂ z.2| * |vortPsi p M (u_eps ε z) - vortPsi p M (vort_r z)|) ^ 2
            ≤ (Cθ * |vortPsi p M (u_eps ε z) - vortPsi p M (vort_r z)|) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (hθ_bdd z) (abs_nonneg _)) 2
          _ = Cθ ^ 2 * |vortPsi p M (u_eps ε z) - vortPsi p M (vort_r z)| ^ 2 := by ring
      refine squeeze_zero' (Eventually.of_forall fun _ ↦
        setIntegral_nonneg hS_m fun _ _ ↦ sq_nonneg _) hle ?_
      simpa using hψ_lim.const_mul (Cθ ^ 2)
    have hg₂_lim :
        Tendsto (fun ε ↦ ∫ z in S, |g₂ ε z - g₂₀ z| ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∫ z in S, |g₂ ε z - g₂₀ z| ^ 2 ≤
            2 * ((∫ z in S,
                |dF_eps 0 ε z -
                  sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                    (fun w ↦ v w 0 * vort w) 0 z| ^ 2) +
              ∫ z in S,
                |dF_eps 1 ε z -
                  sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                    (fun w ↦ v w 1 * vort w) 1 z| ^ 2) := by
        filter_upwards [hg₂_mem, hdF_mem 0, hdF_mem 1] with ε hgε h0 h1
        have hi : IntegrableOn (fun z ↦ |g₂ ε z - g₂₀ z| ^ 2) S volume := by
          simpa [IntegrableOn, Real.norm_eq_abs] using (hgε.sub hg₂₀_mem).integrable_sq
        have hi0 : IntegrableOn (fun z ↦
            |dF_eps 0 ε z -
              sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                (fun w ↦ v w 0 * vort w) 0 z| ^ 2) S volume := by
          simpa [IntegrableOn, Real.norm_eq_abs] using (h0.sub (hdF_0_mem 0)).integrable_sq
        have hi1 : IntegrableOn (fun z ↦
            |dF_eps 1 ε z -
              sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                (fun w ↦ v w 1 * vort w) 1 z| ^ 2) S volume := by
          simpa [IntegrableOn, Real.norm_eq_abs] using (h1.sub (hdF_0_mem 1)).integrable_sq
        rw [← integral_add hi0 hi1, ← integral_const_mul]
        refine integral_mono hi ((hi0.add hi1).const_mul 2) fun z ↦ ?_
        have htri : |g₂ ε z - g₂₀ z| ≤
            |dF_eps 0 ε z -
              sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                (fun w ↦ v w 0 * vort w) 0 z| +
              |dF_eps 1 ε z -
                sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                  (fun w ↦ v w 1 * vort w) 1 z| := by
          have heq : g₂ ε z - g₂₀ z =
              (dF_eps 0 ε z -
                sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                  (fun w ↦ v w 0 * vort w) 0 z) +
                (dF_eps 1 ε z -
                  sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                    (fun w ↦ v w 1 * vort w) 1 z) := by
            dsimp only [g₂, g₂₀]; ring
          rw [heq]; exact abs_add_le _ _
        have ha : 0 ≤ |dF_eps 0 ε z -
            sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
              (fun w ↦ v w 0 * vort w) 0 z| :=
          abs_nonneg _
        have hb : 0 ≤ |dF_eps 1 ε z -
            sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
              (fun w ↦ v w 1 * vort w) 1 z| :=
          abs_nonneg _
        nlinarith [sq_nonneg (|dF_eps 0 ε z -
            sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
              (fun w ↦ v w 0 * vort w) 0 z| -
          |dF_eps 1 ε z -
            sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
              (fun w ↦ v w 1 * vort w) 1 z|),
          abs_nonneg (g₂ ε z - g₂₀ z)]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦
        setIntegral_nonneg hS_m fun _ _ ↦ sq_nonneg _) hle ?_
      simpa using ((hdF_lim 0).add (hdF_lim 1)).const_mul 2
    exact tendsto_setIntegral_mul_of_l2_both hS_m hf₂_mem hg₂_mem hf₂₀_mem hg₂₀_mem
      hf₂_lim hg₂_lim
  have hRHS_lim :
      Tendsto (fun ε ↦ (∫ z in S,
            (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) * vortPhi p M (u_eps ε z)) -
          ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (u_eps ε z) *
            (dF_eps 0 ε z + dF_eps 1 ε z))
        (𝓝[>] 0)
        (𝓝 ((∫ z in S,
            (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) * vortPhi p M (vort_r z)) -
          ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                (fun w ↦ v w 0 * vort w) 0 z +
              sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                (fun w ↦ v w 1 * vort w) 1 z))) :=
    hRHS1_lim.sub hRHS2_lim
  have h_sliceConv_id :
      ∑ j : Fin 3, ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 =
        (∫ z in S,
            (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) * vortPhi p M (vort_r z)) -
          ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                (fun w ↦ v w 0 * vort w) 0 z +
              sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
                (fun w ↦ v w 1 * vort w) 1 z) :=
    tendsto_nhds_unique (hLHS_lim.congr' h_eq_ev) hRHS_lim
  have hv_S (j : Fin 3) : MemLp (fun z ↦ v z j) 2 (volume.restrict S) :=
    ((memLp_piLp_iff.mp hv_2) j).mono_measure (Measure.restrict_mono hS_sub le_rfl)
  have h_comm_def (z : Spacetime3) (k : Fin 3) :
      sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) (fun w ↦ v w k * vort w) k z =
        spatialComm (euclidBall 0 (3 / 4)) hr k
            (fun y ↦ v (y, z.2) k) (fun y ↦ vort (y, z.2)) z.1 +
          v z k * sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort k z := by
    simp only [spatialComm_def, spatialMollifyOn_def, sliceConvDeriv_apply,
      spatialMollify_eq_convolution]
    ring
  let g_comm (z : Spacetime3) : ℝ :=
    (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) *
      (spatialComm (euclidBall 0 (3 / 4)) hr 0
          (fun y ↦ v (y, z.2) 0) (fun y ↦ vort (y, z.2)) z.1 +
        spatialComm (euclidBall 0 (3 / 4)) hr 1
          (fun y ↦ v (y, z.2) 1) (fun y ↦ vort (y, z.2)) z.1)
  let g_adv (z : Spacetime3) : ℝ :=
    (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) *
      (v z 0 * sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort 0 z +
        v z 1 * sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort 1 z)
  let g_cut (z : Spacetime3) : ℝ :=
    (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) + v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) *
      χ₂ z.2 * vortPhi p M (vort_r z)
  have hψ_bdd_int {h : Spacetime3 → ℝ} (hh : IntegrableOn h S volume) :
      IntegrableOn (fun z ↦ (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) * h z) S volume := by
    have hψ_m : AEStronglyMeasurable (fun z ↦ (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z))
        (volume.restrict S) :=
      hθ_c.aestronglyMeasurable.mul
        ((contDiff_vortPsi p M).continuous.comp_aestronglyMeasurable
          hω_r_mem.aestronglyMeasurable)
    refine (hh.norm.const_mul (Cθ * Cψ)).mono' (hψ_m.mul hh.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hθ_bdd z) (hψ_bdd _) (abs_nonneg _) hCθ_nn) (abs_nonneg _)
  have hi_adv : IntegrableOn g_adv S volume :=
    hψ_bdd_int (((hv_S 0).integrable_mul (hdu_0_mem 0)).add
      ((hv_S 1).integrable_mul (hdu_0_mem 1)))
  have hi_dF_prod : IntegrableOn (fun z ↦ (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) *
      (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) (fun w ↦ v w 0 * vort w) 0 z +
        sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
          (fun w ↦ v w 1 * vort w) 1 z)) S volume :=
    hψ_bdd_int (((hdF_0_mem 0).add (hdF_0_mem 1)).integrable one_le_two)
  have hi_comm : IntegrableOn g_comm S volume := by
    have heq : g_comm = fun z ↦ (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) *
        (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) (fun w ↦ v w 0 * vort w) 0 z +
          sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
            (fun w ↦ v w 1 * vort w) 1 z) - g_adv z := funext fun z ↦ by
      dsimp only [g_comm, g_adv]
      rw [h_comm_def z 0, h_comm_def z 1]
      ring
    rw [heq]; exact hi_dF_prod.sub hi_adv
  have hi_cut : IntegrableOn g_cut S volume := by
    have hΦ_m := hΦ_mem _ hω_r_mem
    have hterm (k : Fin 3) : IntegrableOn (fun z : Spacetime3 ↦
        (fderiv ℝ χ₁ z.1 (single k 1) * χ₂ z.2) * (v z k * vortPhi p M (vort_r z)))
        S volume := by
      have hc : Continuous (fun z : Spacetime3 ↦ fderiv ℝ χ₁ z.1 (single k 1) * χ₂ z.2) :=
        (((hχ₁_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous.comp
          continuous_fst).mul (hχ₂_cd.continuous.comp continuous_snd)
      have hcs : HasCompactSupport
          (fun z : Spacetime3 ↦ fderiv ℝ χ₁ z.1 (single k 1) * χ₂ z.2) :=
        HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ by
          have hne : fderiv ℝ χ₁ z.1 (single k 1) ≠ 0 ∧ χ₂ z.2 ≠ 0 := by
            simpa [Function.mem_support] using hz
          have hx1 : z.1 ∈ closedBall (0 : Vec3) R := by
            by_contra hx
            have hnot : z.1 ∉ tsupport χ₁ := fun h ↦
              hx (ball_subset_closedBall (by simpa [euclidBall_def] using hχ₁_sub h))
            have h0 : χ₁ =ᶠ[𝓝 z.1] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
            exact hne.1 (by simp [h0.fderiv_eq])
          exact ⟨hx1, Ioo_subset_Icc_self (hχ₂_sub (subset_closure hne.2))⟩
      obtain ⟨C', hC'⟩ := hcs.exists_bound_of_continuous hc
      let C : ℝ := max C' 0
      have hi_vΦ : IntegrableOn (fun z ↦ v z k * vortPhi p M (vort_r z)) S volume :=
        (hv_S k).integrable_mul hΦ_m
      refine (hi_vΦ.norm.const_mul C).mono'
        (hc.aestronglyMeasurable.mul hi_vΦ.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((show |fderiv ℝ χ₁ z.1 (single k 1) * χ₂ z.2| ≤ C' from by
          simpa [Real.norm_eq_abs] using hC' z).trans (le_max_left _ _)) (abs_nonneg _)
    have heq : g_cut = fun z ↦
        (fderiv ℝ χ₁ z.1 (single 0 1) * χ₂ z.2) * (v z 0 * vortPhi p M (vort_r z)) +
          (fderiv ℝ χ₁ z.1 (single 1 1) * χ₂ z.2) * (v z 1 * vortPhi p M (vort_r z)) :=
      funext fun z ↦ by dsimp only [g_cut]; ring
    rw [heq]; exact (hterm 0).add (hterm 1)
  have hdiv_cancel : ∫ z in S, (g_adv z + g_cut z) = 0 := by
    have hprod₃ : (volume : Measure Spacetime3).restrict Q₃ =
        (volume.restrict B₃).prod (volume.restrict I₃) := by
      rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
    have hω_prod : Integrable vort ((volume.restrict B₃).prod (volume.restrict I₃)) := by
      rwa [IntegrableOn, hprod₃] at hω_1
    have hω_slice_int : ∀ᵐ t ∂volume.restrict I₃,
        IntegrableOn (fun x ↦ vort (x, t)) B₃ volume :=
      ((integrable_prod_iff' hω_prod.aestronglyMeasurable).mp hω_prod).1
    have hv2' : ∀ᵐ z ∂(volume.restrict B₃).prod (volume.restrict I₃), v z 2 = 0 := by
      rwa [← hprod₃]
    have hv2_slice :
        ∀ᵐ t ∂volume.restrict I₃, ∀ᵐ x ∂volume.restrict B₃, v (x, t) 2 = 0 :=
      Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := volume.restrict I₃)
        (ν := volume.restrict B₃)).quasiMeasurePreserving.ae hv2')
    have hgood_t : ∀ᵐ t ∂volume.restrict I_R,
        (MemLp (fun x ↦ v (x, t)) 2 (volume.restrict B₃) ∧
          IsDistributionalDivFreeOn B₃ (fun x ↦ v (x, t))) ∧
        IntegrableOn (fun x ↦ vort (x, t)) B₃ volume ∧
        (∀ᵐ x ∂volume.restrict B₃, v (x, t) 2 = 0) :=
      ae_restrict_of_ae_restrict_of_subset hI_sub
        ((hslice.mono fun t ⟨hm, _, _, hd⟩ ↦ ⟨hm, hd⟩).and (hω_slice_int.and hv2_slice))
    have hprodS : (volume : Measure Spacetime3).restrict S =
        (volume.restrict (euclidBall 0 R)).prod (volume.restrict I_R) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hi_prod : Integrable (fun z ↦ g_adv z + g_cut z)
        ((volume.restrict (euclidBall 0 R)).prod (volume.restrict I_R)) := by
      rw [← hprodS]
      exact (hi_adv.add hi_cut : Integrable (fun z ↦ g_adv z + g_cut z) (volume.restrict S))
    have hFub : ∫ z in S, (g_adv z + g_cut z) =
        ∫ t in I_R, ∫ x in euclidBall 0 R, (g_adv (x, t) + g_cut (x, t)) := by
      rw [hprodS]
      exact integral_prod_symm (fun z ↦ g_adv z + g_cut z) hi_prod
    rw [hFub]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgood_t] with t ⟨⟨hv_t, hdiv_t⟩, hω_t, hv2_t⟩
    let φ : Vec3 → ℝ := fun x ↦ χ₁ x * vortPhi p M (vort_r (x, t))
    have hωr_eq : (fun x ↦ vort_r (x, t)) =
        spatialMollify (euclidBall 0 (3 / 4)) (spatialBump hr) (fun y ↦ vort (y, t)) :=
      funext fun x ↦ sliceConv_apply _ _ _ _
    have hωr_cd : ContDiff ℝ ∞ (fun x ↦ vort_r (x, t)) := by
      rw [hωr_eq]
      exact contDiff_spatialMollify (isOpen_euclidBall 0 (3 / 4)).measurableSet
        (spatialBump hr) hω_t
    have hφ_cd : ContDiff ℝ ∞ φ :=
      hχ₁_cd.mul ((contDiff_vortPhi p M).comp hωr_cd)
    have hφ_cs : HasCompactSupport φ := hχ₁_cs.mul_right
    have hBR_sub : euclidBall 0 R ⊆ B₃ := by
      dsimp only [B₃]; rw [euclidBall_def, euclidBall_def]; exact Metric.ball_subset_ball hR₃.le
    have hφ_subR : tsupport φ ⊆ euclidBall 0 R :=
      (tsupport_mul_subset_left).trans hχ₁_sub
    have hφ_sub : tsupport φ ⊆ B₃ := hφ_subR.trans hBR_sub
    have hdiv0 : ∫ x in B₃, ⟪v (x, t), ∇ φ x⟫ = 0 := hdiv_t.2 φ hφ_cd hφ_cs hφ_sub
    have hout : ∀ x ∉ euclidBall 0 R, ⟪v (x, t), ∇ φ x⟫ = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport φ := fun hm ↦ hx (hφ_subR hm)
      simp [TauCeti.gradient_of_notMem_tsupport hnot]
    have hBR_eq_B3 : ∫ x in euclidBall 0 R, ⟪v (x, t), ∇ φ x⟫ =
        ∫ x in B₃, ⟪v (x, t), ∇ φ x⟫ := by
      have hmR : MeasurableSet (euclidBall (0 : Vec3) R) := by
        rw [euclidBall_def]; exact measurableSet_ball
      have hm3 : MeasurableSet B₃ := by
        dsimp only [B₃]; rw [euclidBall_def]; exact measurableSet_ball
      rw [← integral_indicator hmR, ← integral_indicator hm3]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ euclidBall 0 R
      · simp [hx, hBR_sub hx]
      · by_cases hx3 : x ∈ B₃
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hx3, hout x hx]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx3]
    have hR0 : ∫ x in euclidBall 0 R, ⟪v (x, t), ∇ φ x⟫ = 0 := hBR_eq_B3.trans hdiv0
    have hder_φ (x : Vec3) (j : Fin 3) :
        fderiv ℝ φ x (single j 1) =
          fderiv ℝ χ₁ x (single j 1) * vortPhi p M (vort_r (x, t)) +
            χ₁ x * vortPsi p M (vort_r (x, t)) *
              sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j (x, t) := by
      have ha := (hχ₁_cd.differentiable (by simp) x).hasFDerivAt
      have hb : HasFDerivAt (vortPhi p M ∘ fun y ↦ vort_r (y, t))
          (vortPsi p M (vort_r (x, t)) • fderiv ℝ (fun y ↦ vort_r (y, t)) x) x :=
        (hasDerivAt_vortPhi p M (vort_r (x, t))).comp_hasFDerivAt x
          ((hωr_cd.differentiable (by simp) x).hasFDerivAt)
      change HasFDerivAt (fun y ↦ vortPhi p M (vort_r (y, t))) _ x at hb
      have hab := ha.mul hb
      change HasFDerivAt φ _ x at hab
      rw [hab.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [sliceConvDeriv_apply, ← hωr_eq]
      ring
    have hinner (x : Vec3) :
        ⟪v (x, t), ∇ φ x⟫ = ∑ j : Fin 3, v (x, t) j * fderiv ℝ φ x (single j 1) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hm : ∇ φ x j = ⟪∇ φ x, single j (1 : ℝ)⟫ := by rw [PiLp.inner_apply]; simp
      rw [RCLike.inner_apply, conj_trivial, hm, inner_gradient_left]; ring
    have hv2_R : ∀ᵐ x ∂volume.restrict (euclidBall 0 R), v (x, t) 2 = 0 :=
      ae_restrict_of_ae_restrict_of_subset hBR_sub hv2_t
    have hcongr_x : (fun x ↦ g_adv (x, t) + g_cut (x, t)) =ᵐ[volume.restrict (euclidBall 0 R)]
        fun x ↦ χ₂ t * ⟪v (x, t), ∇ φ x⟫ := by
      filter_upwards [hv2_R] with x hx2
      rw [hinner x, Fin.sum_univ_three, hx2, zero_mul, add_zero, hder_φ x 0, hder_φ x 1]
      dsimp only [g_adv, g_cut]
      ring
    rw [integral_congr_ae hcongr_x, integral_const_mul, hR0, mul_zero]
    simp only [Pi.zero_apply]
  have hi_cut' : IntegrableOn (fun z ↦ (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
      v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2 * vortPhi p M (vort_r z))
      S volume := hi_cut
  have hi_term1 : IntegrableOn (fun z ↦
      (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) * vortPhi p M (vort_r z))
      S volume := by
    let g₁ : Spacetime3 → ℝ :=
      fun z ↦ χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2
    have hg₁_c : Continuous g₁ :=
      ((hχ₁_cd.continuous.comp continuous_fst).mul
        ((hχ₂_cd.continuous_deriv (by simp)).comp continuous_snd)).add
        ((hΔχ₁_c.comp continuous_fst).mul (hχ₂_cd.continuous.comp continuous_snd))
    exact (memLp_two_of_continuousOn_subset hg₁_c measurableSet_Ioo hI_sub).integrable_mul
      (hΦ_mem _ hω_r_mem)
  have hsplit_dF :
      ∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
              (fun w ↦ v w 0 * vort w) 0 z +
            sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr)
              (fun w ↦ v w 1 * vort w) 1 z) =
        (∫ z in S, g_comm z) + ∫ z in S, g_adv z := by
    rw [← integral_add hi_comm hi_adv]
    refine setIntegral_congr_fun hS_m fun z _ ↦ ?_
    dsimp only [g_comm, g_adv]
    rw [h_comm_def z 0, h_comm_def z 1]
    ring
  have hadv_neg : ∫ z in S, g_adv z = -∫ z in S, g_cut z := by
    rw [integral_add hi_adv hi_cut] at hdiv_cancel
    linarith
  have hRHS1_add :
      ∫ z in S, (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2 +
          (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
            v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2) * vortPhi p M (vort_r z) =
        (∫ z in S,
            (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) * vortPhi p M (vort_r z)) +
          ∫ z in S, g_cut z := by
    rw [← integral_add hi_term1 hi_cut']
    refine setIntegral_congr_fun hS_m fun z _ ↦ ?_
    dsimp only [g_cut]; ring
  rw [h_sliceConv_id, hsplit_dF, hadv_neg]
  calc (∫ z in S, (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) *
          vortPhi p M (vort_r z)) -
        ((∫ z in S, g_comm z) + -∫ z in S, g_cut z)
      = ((∫ z in S,
          (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2) * vortPhi p M (vort_r z)) +
          ∫ z in S, g_cut z) - ∫ z in S, g_comm z := by ring
    _ = _ := congrArg₂ HSub.hSub hRHS1_add.symm (by dsimp only [g_comm])

end IncompressibleNavierStokes

end
