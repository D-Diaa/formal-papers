module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.LipschitzMaxwellRegularity.ChartGeometry
import PaperLib.Analysis.LipschitzMaxwellRegularity.GagliardoHalfSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.GraphFlattening
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Single-Side $C^{1,1}$ Flux Trace and Gauss--Green Pairing on $\mathbb{R}^3$

This module constructs the single-side normal-flux trace operator from whole-space Sobolev fields
$u \in W^{1,2}(\mathbb{R}^3)$ to the boundary Gagliardo--Slobodeckij space
$H^{1/2}(\partial U_1, \sigma_{\partial U_1})$ on an open domain $U_1 \subseteq \mathbb{R}^3$
with uniformly $C^{1,1}$ boundary and far-field integrability
$(1 + \|y\|)^{-3} \in L^1(\partial U_1, \sigma_{\partial U_1})$.

## Main declarations

* `MeasureTheory.exists_singleSide_fluxTrace_of_hasCkHolderBoundary_one_one`: for a fixed smooth
  compactly supported cutoff $\chi$, produces a uniform $H^{1/2}(\partial U_1)$ trace bound and
  Gauss--Green pairing identity on $U_1$ for all directional components $j \in \mathrm{Fin}\,3$ and
  all $u \in W^{1,2}(\mathbb{R}^3)$.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal
open scoped RealInnerProductSpace

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-! ### Single-chart $H^{1/2}(\partial U_1)$ trace and Gauss--Green theorem -/

private abbrev gagliardoKernel3 (g : Euclid3 → ℝ) (z : Euclid3 × Euclid3) : ℝ≥0∞ :=
  ENNReal.ofReal (|g z.1 - g z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3)

private lemma measurable_gagliardoKernel3 {g : Euclid3 → ℝ} (hg : Measurable g) :
    Measurable (gagliardoKernel3 g) :=
  (((continuous_abs.measurable.comp
    ((hg.comp measurable_fst).sub (hg.comp measurable_snd))).pow_const 2).div
    (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).ennreal_ofReal

private lemma singleChart_gagliardo_near_le
    {U₁ : Set Euclid3} [SigmaFinite (frontierSurfaceMeasure U₁)] {M : ℝ}
    (C : BoundaryGraphChart 3) (hφ_lip : LipschitzWith M.toNNReal C.profile)
    {Γin : Set Euclid3} {cMeas : ℝ≥0∞}
    (hdom_Γ : (frontierSurfaceMeasure U₁).restrict Γin ≤
      cMeas • Measure.map (fun y' : Plane2 ↦
        (chartAffEquiv C).symm (normalGraphEmbedding C.profile y')) volume)
    {g : Euclid3 → ℝ} (hg_meas : Measurable g)
    {a : Plane2 → ℝ} {A₀ L₀ normSq : ℝ} (hL₀_nn : 0 ≤ L₀)
    (ha_bd : ∀ y' : Plane2, |a y'| ≤ A₀)
    (ha_lip : ∀ x y : Plane2, |a x - a y| ≤ L₀ * ‖x - y‖)
    {h : Lp ℝ 2 (volume : Measure Plane2)}
    (hgΦ_ae : (fun y' : Plane2 ↦
        g ((chartAffEquiv C).symm (normalGraphEmbedding C.profile y'))) =ᵐ[volume]
      fun y' ↦ a y' * h y')
    (hh_norm_sq : (∫⁻ y' : Plane2, ENNReal.ofReal (|h y'| ^ 2)) ≤
      ENNReal.ofReal (2 * normSq))
    (htr_gag : gagliardoSeminorm 2 (1 / 2) 2 univ volume h ^ (2 : ℝ) ≤
      27 * (volume : Measure Plane2).toSphere univ * ENNReal.ofReal normSq) :
    (∫⁻ z in Γin ×ˢ Γin,
        ENNReal.ofReal (|g z.1 - g z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3)
          ∂((frontierSurfaceMeasure U₁).prod (frontierSurfaceMeasure U₁))) ≤
      cMeas * cMeas *
        (ENNReal.ofReal (2 * A₀ ^ 2) * (27 * (volume : Measure Plane2).toSphere univ) +
          ENNReal.ofReal (4 * (L₀ ^ 2 + 4 * A₀ ^ 2)) *
            (volume : Measure Plane2).toSphere univ) *
        ENNReal.ofReal normSq := by
  let σ : Measure Euclid3 := frontierSurfaceMeasure U₁
  let e := chartAffEquiv C
  let Φ : Plane2 → Euclid3 := fun y' ↦ e.symm (normalGraphEmbedding C.profile y')
  have hΦ_meas : Measurable Φ :=
    (e.symm.continuous.comp hφ_lip.normalGraphEmbedding.continuous).measurable
  let sph : ℝ≥0∞ := (volume : Measure Plane2).toSphere univ
  let K_g : Euclid3 × Euclid3 → ℝ≥0∞ := gagliardoKernel3 g
  have hKg_meas : Measurable K_g := measurable_gagliardoKernel3 hg_meas
  rw [← Measure.prod_restrict, lintegral_prod _ hKg_meas.aemeasurable]
  have hinner : ∀ x : Euclid3, (∫⁻ y in Γin, K_g (x, y) ∂σ) ≤
      cMeas * ∫⁻ y' : Plane2, K_g (x, Φ y') := fun x ↦ by
    have hm_y : Measurable fun y : Euclid3 ↦ K_g (x, y) :=
      hKg_meas.comp (measurable_const.prodMk measurable_id)
    calc (∫⁻ y in Γin, K_g (x, y) ∂σ)
        ≤ ∫⁻ y, K_g (x, y) ∂(cMeas • Measure.map Φ volume) :=
          lintegral_mono' hdom_Γ le_rfl
      _ = cMeas * ∫⁻ y' : Plane2, K_g (x, Φ y') := by
          rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hm_y hΦ_meas]
  have hm_outer : Measurable fun x : Euclid3 ↦ ∫⁻ y' : Plane2, K_g (x, Φ y') :=
    (show Measurable (Function.uncurry fun (x : Euclid3) (y' : Plane2) ↦ K_g (x, Φ y')) from
      hKg_meas.comp (measurable_fst.prodMk (hΦ_meas.comp measurable_snd))).lintegral_prod_right
  have hstep1 : (∫⁻ x in Γin, ∫⁻ y in Γin, K_g (x, y) ∂σ ∂σ) ≤
      cMeas * cMeas * ∫⁻ p : Plane2 × Plane2,
        ENNReal.ofReal (|g (Φ p.1) - g (Φ p.2)| ^ 2 / ‖p.1 - p.2‖ ^ 3)
          ∂(volume.prod volume) := by
    calc (∫⁻ x in Γin, ∫⁻ y in Γin, K_g (x, y) ∂σ ∂σ)
        ≤ ∫⁻ x in Γin, (cMeas * ∫⁻ y' : Plane2, K_g (x, Φ y')) ∂σ :=
          lintegral_mono hinner
      _ = cMeas * ∫⁻ x in Γin, (∫⁻ y' : Plane2, K_g (x, Φ y')) ∂σ :=
          lintegral_const_mul _ hm_outer
      _ ≤ cMeas * ∫⁻ x, (∫⁻ y' : Plane2, K_g (x, Φ y'))
            ∂(cMeas • Measure.map Φ volume) := by gcongr
      _ = cMeas * (cMeas * ∫⁻ x' : Plane2, ∫⁻ y' : Plane2, K_g (Φ x', Φ y')) := by
          rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hm_outer hΦ_meas]
      _ = cMeas * cMeas *
            ∫⁻ p : Plane2 × Plane2, K_g (Φ p.1, Φ p.2) ∂(volume.prod volume) := by
          rw [← mul_assoc]
          congr 1
          exact (lintegral_prod (fun p : Plane2 × Plane2 ↦ K_g (Φ p.1, Φ p.2))
            (hKg_meas.comp ((hΦ_meas.comp measurable_fst).prodMk
              (hΦ_meas.comp measurable_snd))).aemeasurable).symm
      _ ≤ cMeas * cMeas * ∫⁻ p : Plane2 × Plane2,
            ENNReal.ofReal (|g (Φ p.1) - g (Φ p.2)| ^ 2 / ‖p.1 - p.2‖ ^ 3)
              ∂(volume.prod volume) := by
          gcongr with p
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hpeq : p.1 = p.2
          · simp [hpeq]
          · have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpeq)
            have hle : ‖p.1 - p.2‖ ≤ ‖Φ p.1 - Φ p.2‖ := by
              have hd : ‖Φ p.1 - Φ p.2‖ =
                  ‖normalGraphEmbedding C.profile p.1 -
                    normalGraphEmbedding C.profile p.2‖ := by
                rw [← dist_eq_norm, ← dist_eq_norm, ← e.isometry.dist_eq]
                simp [Φ]
              rw [hd]
              simpa [normalGraphEmbedding_snd] using WithLp.norm_snd_le
                (x := normalGraphEmbedding C.profile p.1 -
                  normalGraphEmbedding C.profile p.2)
            exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hpos 3)
              (pow_le_pow_left₀ hpos.le hle 3)
  have hcongr_plane : (∫⁻ p : Plane2 × Plane2,
        ENNReal.ofReal (|g (Φ p.1) - g (Φ p.2)| ^ 2 / ‖p.1 - p.2‖ ^ 3)
          ∂(volume.prod volume)) =
      gagliardoSeminorm 2 (1 / 2) 2 univ volume (fun y' : Plane2 ↦ a y' * h y') ^ (2 : ℝ) := by
    rw [gagliardoSeminorm_half_two_sq volume (fun y' : Plane2 ↦ a y' * h y')]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgΦ_ae,
      Measure.quasiMeasurePreserving_snd.ae hgΦ_ae] with p h1 h2
    rw [h1, h2]
  have hmul := gagliardoHalfSpaceLintegral_mul_le (a := a) (h := h)
    hL₀_nn ha_bd ha_lip (Lp.aestronglyMeasurable h).aemeasurable
  refine hstep1.trans ?_
  rw [hcongr_plane]
  calc cMeas * cMeas *
        gagliardoSeminorm 2 (1 / 2) 2 univ volume (fun y' : Plane2 ↦ a y' * h y') ^ (2 : ℝ)
      ≤ cMeas * cMeas *
          (ENNReal.ofReal (2 * A₀ ^ 2) *
              gagliardoSeminorm 2 (1 / 2) 2 univ volume h ^ (2 : ℝ) +
            ENNReal.ofReal (2 * (L₀ ^ 2 + 4 * A₀ ^ 2)) * sph *
              ∫⁻ y' : Plane2, ENNReal.ofReal (|h y'| ^ 2)) := by gcongr
    _ ≤ cMeas * cMeas *
          (ENNReal.ofReal (2 * A₀ ^ 2) * (27 * sph * ENNReal.ofReal normSq) +
            ENNReal.ofReal (2 * (L₀ ^ 2 + 4 * A₀ ^ 2)) * sph *
              ENNReal.ofReal (2 * normSq)) := by gcongr
    _ = cMeas * cMeas *
          (ENNReal.ofReal (2 * A₀ ^ 2) * (27 * sph) +
            ENNReal.ofReal (4 * (L₀ ^ 2 + 4 * A₀ ^ 2)) * sph) *
          ENNReal.ofReal normSq := by
        have h2mul : ENNReal.ofReal (2 * (L₀ ^ 2 + 4 * A₀ ^ 2)) * sph *
              ENNReal.ofReal (2 * normSq) =
            ENNReal.ofReal (4 * (L₀ ^ 2 + 4 * A₀ ^ 2)) * sph * ENNReal.ofReal normSq := by
          rw [mul_assoc, mul_comm sph, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (L₀ ^ 2 + 4 * A₀ ^ 2)),
            show 2 * (L₀ ^ 2 + 4 * A₀ ^ 2) * (2 * normSq) =
              (4 * (L₀ ^ 2 + 4 * A₀ ^ 2)) * normSq by ring,
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * (L₀ ^ 2 + 4 * A₀ ^ 2))]
          ring
        rw [h2mul]
        ring

private lemma singleChart_gagliardo_far_le
    {U₁ : Set Euclid3} [SigmaFinite (frontierSurfaceMeasure U₁)]
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (C : BoundaryGraphChart 3) (h0 : C.profile 0 = 0)
    (hclip : ∀ a b : Plane2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hC_match : C.MatchesCylinder r₀ M U₁)
    {g : Euclid3 → ℝ} (hg_meas : Measurable g)
    (hg_zero : ∀ y ∉ frontier U₁ ∩
      (ball C.center r₀ ∩ {x | ‖(chartAffEquiv C x).snd‖ < r₀ / (4 * (M + 1))}), g y = 0)
    {B : ℝ≥0∞}
    (hg_L2_sq :
      (∫⁻ x : Euclid3, ENNReal.ofReal (|g x| ^ 2) ∂(frontierSurfaceMeasure U₁)) ≤ B) :
    (∫⁻ z in
        (frontier U₁ ∩ (ball C.center r₀ ∩
          {x | ‖(chartAffEquiv C x).snd‖ < r₀ / (4 * (M + 1))})) ×ˢ
        (frontier U₁ \ (frontier U₁ ∩ (ball C.center r₀ ∩
          {x | ‖(chartAffEquiv C x).snd‖ < 2 * (r₀ / (4 * (M + 1)))}))),
        ENNReal.ofReal (|g z.1 - g z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3)
          ∂((frontierSurfaceMeasure U₁).prod (frontierSurfaceMeasure U₁))) ≤
      ENNReal.ofReal (((‖C.center‖ + r₀ / 4 + 1) / (r₀ / (4 * (M + 1))) + 1) ^ 3) *
        (∫⁻ y : Euclid3,
          ENNReal.ofReal ((1 + ‖y‖) ^ (-3 : ℝ)) ∂(frontierSurfaceMeasure U₁)) * B := by
  let σ : Measure Euclid3 := frontierSurfaceMeasure U₁
  let e := chartAffEquiv C
  let rStar : ℝ := r₀ / (4 * (M + 1))
  have hrStar_pos : 0 < rStar := div_pos hr₀ (by positivity)
  let S₁ : Set Euclid3 := frontier U₁ ∩ (ball C.center r₀ ∩ {x | ‖(e x).snd‖ < rStar})
  let Γin : Set Euclid3 := frontier U₁ ∩ (ball C.center r₀ ∩ {x | ‖(e x).snd‖ < 2 * rStar})
  have hS₁_meas : MeasurableSet S₁ :=
    isClosed_frontier.measurableSet.inter (isOpen_ball.measurableSet.inter
      (isOpen_lt (((WithLp.sndL 2 ℝ ℝ Plane2).continuous.comp e.continuous).norm)
        continuous_const).measurableSet)
  have hΓ_meas : MeasurableSet Γin :=
    isClosed_frontier.measurableSet.inter (isOpen_ball.measurableSet.inter
      (isOpen_lt (((WithLp.sndL 2 ℝ ℝ Plane2).continuous.comp e.continuous).norm)
        continuous_const).measurableSet)
  have hS₁_sub_Γ : S₁ ⊆ Γin := fun x ⟨h1, h2, h3⟩ ↦
    ⟨h1, h2, by change ‖(e x).snd‖ < rStar at h3; change ‖(e x).snd‖ < 2 * rStar; linarith⟩
  let K_far : ℝ := (‖C.center‖ + r₀ / 4 + 1) / rStar + 1
  have hK_far_nn : 0 ≤ K_far := by positivity
  let I_tail : ℝ≥0∞ := ∫⁻ y : Euclid3, ENNReal.ofReal ((1 + ‖y‖) ^ (-3 : ℝ)) ∂σ
  let K_g : Euclid3 × Euclid3 → ℝ≥0∞ := gagliardoKernel3 g
  have hKg_meas : Measurable K_g := measurable_gagliardoKernel3 hg_meas
  have hfar_dist := singleChart_far_dist_lower hr₀ hM C h0 hclip hC_match
  rw [← Measure.prod_restrict, lintegral_prod _ hKg_meas.aemeasurable]
  have hinner : ∀ x ∈ S₁,
      (∫⁻ y in frontier U₁ \ Γin, K_g (x, y) ∂σ) ≤
        ENNReal.ofReal (|g x| ^ 2) * (ENNReal.ofReal (K_far ^ 3) * I_tail) := fun x hx ↦ by
    have hpt : ∀ y ∈ frontier U₁ \ Γin,
        K_g (x, y) ≤ ENNReal.ofReal (|g x| ^ 2) *
          (ENNReal.ofReal (K_far ^ 3) *
            ENNReal.ofReal ((1 + ‖y‖) ^ (-3 : ℝ))) := fun y hy ↦ by
      have hy_notS₁ : y ∉ S₁ := fun hm ↦ hy.2 (hS₁_sub_Γ hm)
      have hgy : g y = 0 := hg_zero y hy_notS₁
      have ⟨hxy_ge, h1y⟩ := hfar_dist x hx y hy
      have hxy_pos : 0 < ‖x - y‖ := hrStar_pos.trans_le hxy_ge
      have h1y_pos : 0 < 1 + ‖y‖ := by positivity
      have hinv : ‖x - y‖⁻¹ ≤ K_far * (1 + ‖y‖)⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hxy_pos h1y_pos, one_mul]
        exact h1y
      have hpow : (‖x - y‖ ^ 3)⁻¹ ≤ K_far ^ 3 * (1 + ‖y‖) ^ (-3 : ℝ) := by
        have h1 : (‖x - y‖⁻¹) ^ 3 ≤ (K_far * (1 + ‖y‖)⁻¹) ^ 3 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hxy_pos.le) hinv 3
        rw [inv_pow, mul_pow, inv_pow] at h1
        rw [Real.rpow_neg h1y_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h1
      rw [← ENNReal.ofReal_mul (pow_nonneg hK_far_nn 3), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hgy, sub_zero, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    have hset_le : (∫⁻ y in frontier U₁ \ Γin, K_g (x, y) ∂σ) ≤
        ∫⁻ y in frontier U₁ \ Γin, ENNReal.ofReal (|g x| ^ 2) *
          (ENNReal.ofReal (K_far ^ 3) * ENNReal.ofReal ((1 + ‖y‖) ^ (-3 : ℝ))) ∂σ :=
      setLIntegral_mono_ae' (isClosed_frontier.measurableSet.diff hΓ_meas)
        (Eventually.of_forall hpt)
    refine hset_le.trans ?_
    have hm_tail : Measurable fun y : Euclid3 ↦
        ENNReal.ofReal (K_far ^ 3) * ENNReal.ofReal ((1 + ‖y‖) ^ (-3 : ℝ)) :=
      measurable_const.mul
        (((continuous_const.add continuous_norm).measurable.pow_const _).ennreal_ofReal)
    rw [lintegral_const_mul _ hm_tail, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact setLIntegral_le_lintegral _ _
  calc (∫⁻ x in S₁, ∫⁻ y in frontier U₁ \ Γin, K_g (x, y) ∂σ ∂σ)
      ≤ ∫⁻ x in S₁,
          ENNReal.ofReal (|g x| ^ 2) * (ENNReal.ofReal (K_far ^ 3) * I_tail) ∂σ :=
        setLIntegral_mono_ae' hS₁_meas (Eventually.of_forall hinner)
    _ = (∫⁻ x in S₁, ENNReal.ofReal (|g x| ^ 2) ∂σ) *
          (ENNReal.ofReal (K_far ^ 3) * I_tail) :=
        lintegral_mul_const _
          (((continuous_abs.measurable.comp hg_meas).pow_const 2).ennreal_ofReal)
    _ ≤ (∫⁻ x : Euclid3, ENNReal.ofReal (|g x| ^ 2) ∂σ) *
          (ENNReal.ofReal (K_far ^ 3) * I_tail) := by
        gcongr; exact Measure.restrict_le_self
    _ ≤ B * (ENNReal.ofReal (K_far ^ 3) * I_tail) := by gcongr
    _ = ENNReal.ofReal (K_far ^ 3) * I_tail * B := by ring

private lemma singleChart_pairing_eq
    {U₁ : Set Euclid3} (hU₁ : IsOpen U₁) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (C : BoundaryGraphChart 3) (hC_cd : ContDiff ℝ 1 C.profile)
    (hφ_lip : LipschitzWith M.toNNReal C.profile)
    (hC_match : C.MatchesCylinder r₀ M U₁)
    {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_sub : tsupport η ⊆ ball C.center (r₀ / (4 * (M + 1))))
    (T_tr : W1p (volume : Measure Euclid3) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure Plane2))
    (hT_tr_test : ∀ ξ : 𝓓((⊤ : Opens Euclid3), ℝ),
      (T_tr (W1p.ofTestFunctionₗ volume ⊤ 2 ξ) : Plane2 → ℝ) =ᵐ[volume]
        fun y' ↦ η ((chartAffEquiv C).symm (normalGraphEmbedding C.profile y')) *
          ξ ((chartAffEquiv C).symm (normalGraphEmbedding C.profile y')))
    (j : Fin 3) (u : W1p (volume : Measure Euclid3) ⊤ 2)
    {h_m : Plane2 → ℝ} (hh_ae : (T_tr u : Plane2 → ℝ) =ᵐ[volume] h_m)
    {ψ : Euclid3 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    ∫ x in U₁,
        (W1p.value u x * partialDerivReal j (fun y ↦ η y * ψ y) x +
          ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ * (η x * ψ x)) =
      ∫ y' in ball (0 : Plane2) (r₀ / (4 * (M + 1))),
        (fderiv ℝ C.profile y'
            ((chartAffEquiv C).linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ))).snd -
          ((chartAffEquiv C).linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ))).fst) *
          h_m y' * ψ ((chartAffEquiv C).symm (normalGraphEmbedding C.profile y')) := by
  let e := chartAffEquiv C
  let v : WithLp 2 (ℝ × Plane2) := e.linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ))
  let Φ : Plane2 → Euclid3 := fun y' ↦ e.symm (normalGraphEmbedding C.profile y')
  let rStar : ℝ := r₀ / (4 * (M + 1))
  have hball_meas : MeasurableSet (ball (0 : Plane2) rStar) := isOpen_ball.measurableSet
  let w_b : Plane2 → ℝ := (ball (0 : Plane2) rStar).indicator
    fun y' ↦ (fderiv ℝ C.profile y' v.snd - v.fst) * ψ (Φ y')
  have hsurf_eq :
      (∫ y' in ball (0 : Plane2) rStar,
        (fderiv ℝ C.profile y' v.snd - v.fst) * h_m y' * ψ (Φ y')) =
      ∫ y' : Plane2, w_b y' * (T_tr u) y' := by
    rw [← integral_indicator hball_meas]
    refine integral_congr_ae ?_
    filter_upwards [hh_ae] with y' hy'
    dsimp only [w_b]
    by_cases hy : y' ∈ ball (0 : Plane2) rStar
    · simp only [indicator_of_mem hy, hy']; ring
    · simp only [indicator_of_notMem hy, zero_mul]
  rw [hsurf_eq]
  have hw_mem : MemLp w_b 2 (volume : Measure Plane2) := by
    have hcont : Continuous fun y' : Plane2 ↦
        (fderiv ℝ C.profile y' v.snd - v.fst) * ψ (Φ y') :=
      (((hC_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
        continuous_const).mul
        (hψ_cd.continuous.comp (e.symm.continuous.comp hφ_lip.normalGraphEmbedding.continuous))
    obtain ⟨B, hB⟩ := isCompact_closedBall (0 : Plane2) rStar |>.exists_bound_of_continuousOn
      hcont.continuousOn
    have hfin : (volume : Measure Plane2) (ball (0 : Plane2) rStar) < ⊤ := measure_ball_lt_top
    have _ : IsFiniteMeasure ((volume : Measure Plane2).restrict (ball (0 : Plane2) rStar)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hmem_on : MemLp (fun y' : Plane2 ↦
        (fderiv ℝ C.profile y' v.snd - v.fst) * ψ (Φ y'))
        2 ((volume : Measure Plane2).restrict (ball (0 : Plane2) rStar)) :=
      MemLp.of_bound hcont.aestronglyMeasurable B
        ((ae_restrict_mem hball_meas).mono fun y' hy' ↦ hB y' (ball_subset_closedBall hy'))
    exact (memLp_indicator_iff_restrict hball_meas.nullMeasurableSet).mpr hmem_on
  have hcL : Continuous fun w : W1p (volume : Measure Euclid3) ⊤ 2 ↦
      ∫ x in U₁, (W1p.value w x * partialDerivReal j (fun y ↦ η y * ψ y) x +
        ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient w x⟫_ℝ * (η x * ψ x)) :=
    continuous_bulkPairing_euclid3 hU₁ j ((hη_cd.mul hψ_cd).of_le (by simp)) hψ_cs.mul_left
  have hcR : Continuous fun w : W1p (volume : Measure Euclid3) ⊤ 2 ↦
      ∫ y' : Plane2, w_b y' * (T_tr w) y' := by
    let wLp : Lp ℝ 2 (volume : Measure Plane2) := hw_mem.toLp w_b
    have hR_eq : ∀ w : W1p (volume : Measure Euclid3) ⊤ 2,
        (∫ y' : Plane2, w_b y' * (T_tr w) y') = ⟪wLp, T_tr w⟫_ℝ := fun w ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw_mem.coeFn_toLp] with y' hy'
      rw [hy', RCLike.inner_apply, conj_trivial, mul_comm]
    simp_rw [hR_eq]
    exact continuous_const.inner T_tr.continuous
  refine eq_of_dense_testFunction_top hcL hcR (fun ξ ↦ ?_) u
  have hL_test : (∫ x in U₁,
        (W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 ξ) x *
            partialDerivReal j (fun y ↦ η y * ψ y) x +
          ⟪EuclideanSpace.single j (1 : ℝ),
            W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 ξ) x⟫_ℝ * (η x * ψ x))) =
      ∫ x in U₁, (ξ x * partialDerivReal j (fun y ↦ η y * ψ y) x +
        ⟪EuclideanSpace.single j (1 : ℝ),
          ∇ (ξ : Euclid3 → ℝ) x⟫_ℝ * (η x * ψ x)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (W1p.value_ofTestFunctionₗ_top_ae (p := 2) ξ),
      ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) ξ)] with x hx hg
    rw [hx, hg]
  rw [hL_test, singleChart_bulk_eq_plane_of_testFunction hU₁ hr₀ hM C hC_cd hC_match hη_cd
    hη_sub hψ_cd j ξ]
  refine integral_congr_ae ?_
  filter_upwards [hT_tr_test ξ] with y' hy'
  rw [hy']
  dsimp only [w_b]
  by_cases hy : y' ∈ ball (0 : Plane2) rStar
  · simp only [indicator_of_mem hy]; ring
  · have hnot_ball : Φ y' ∉ ball C.center rStar := by
      rw [mem_ball_zero_iff, not_lt] at hy
      rw [mem_ball, not_lt]
      have hd : dist (Φ y') C.center = ‖normalGraphEmbedding C.profile y'‖ :=
        calc dist (Φ y') C.center
            = dist (e (Φ y')) (e C.center) := (e.isometry.dist_eq _ _).symm
          _ = dist (normalGraphEmbedding C.profile y') 0 := by
              rw [show e (Φ y') = normalGraphEmbedding C.profile y' from e.apply_symm_apply _,
                chartAffEquiv_center]
          _ = ‖normalGraphEmbedding C.profile y'‖ := dist_zero_right _
      rw [hd]
      refine hy.trans ?_
      simpa [normalGraphEmbedding_snd] using
        WithLp.norm_snd_le (x := normalGraphEmbedding C.profile y')
    have hη0 : η (Φ y') = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot_ball (hη_sub hm)
    dsimp only [Φ, e] at hη0
    simp only [indicator_of_notMem hy, zero_mul, hη0, mul_zero]

private lemma lintegral_hyperplaneTrace_sq_le
    (w : W1p (volume : Measure (WithLp 2 (ℝ × Plane2))) ⊤ 2) :
    (∫⁻ y' : Plane2, ENNReal.ofReal
        (|(W1p.hyperplaneTrace (E := Plane2) (p := 2) ENNReal.ofNat_ne_top 0 w) y'| ^ 2)) ≤
      ENNReal.ofReal (2 * ‖w‖ ^ 2) := by
  let h : Lp ℝ 2 (volume : Measure Plane2) :=
    W1p.hyperplaneTrace (E := Plane2) (p := 2) ENNReal.ofNat_ne_top 0 w
  have hnorm_le : ‖h‖ ≤ (2 : ℝ) ^ ((2 : ℝ)⁻¹) * ‖w‖ :=
    W1p.norm_hyperplaneTrace_le (p := 2) ENNReal.ofNat_ne_top 0 w
  have hsq_le : ‖h‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
    calc ‖h‖ ^ 2 ≤ ((2 : ℝ) ^ ((2 : ℝ)⁻¹) * ‖w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = ((2 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ 2
      _ = 2 * ‖w‖ ^ 2 := by rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]
  have he : eLpNorm (h : Plane2 → ℝ) 2 volume ^ (2 : ℝ) =
      ∫⁻ y' : Plane2, ENNReal.ofReal (|h y'| ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable h), ← ENNReal.rpow_mul]
    simp only [ENNReal.toReal_ofNat, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one]
    exact lintegral_congr fun y' ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two]
  have hl2 : (∫⁻ y' : Plane2, ENNReal.ofReal (|h y'| ^ 2)) = ENNReal.ofReal (‖h‖ ^ 2) := by
    rw [Lp.norm_def, ← Real.rpow_two, ENNReal.toReal_rpow, he,
      ENNReal.ofReal_toReal (by
        rw [← he]
        exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top h))]
  rw [hl2]
  exact ENNReal.ofReal_le_ofReal hsq_le

private noncomputable def singleChartSMulCLM
    {Mη : ℝ} (hMη : 0 ≤ Mη) {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_bd : ∀ x : Euclid3, |η x| ≤ Mη) (hη_gbd : ∀ x : Euclid3, ‖gradient η x‖ ≤ Mη) :
    W1p (volume : Measure Euclid3) ⊤ 2 →L[ℝ] W1p (volume : Measure Euclid3) ⊤ 2 :=
  W1p.contDiffSMulL (p := 2) (Omega := ⊤) η hη_cd hMη (fun x _ ↦ hη_bd x) (fun x _ ↦ hη_gbd x)

private noncomputable def singleChartRotCLM (C : BoundaryGraphChart 3) :
    W1p (volume : Measure Euclid3) ⊤ 2 →L[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × Plane2))) ⊤ 2 :=
  W1p.compAffineIsometryEquivL (p := 2) (U := ⊤) (V := ⊤) (chartAffEquiv C).symm (by simp)

private noncomputable def singleChartFlatMapCLM
    {M : ℝ} (C : BoundaryGraphChart 3) (hC_cd : ContDiff ℝ 1 C.profile)
    (hfd_bd : ∀ y' : Plane2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hφ_lip : LipschitzWith M.toNNReal C.profile) :
    W1p (volume : Measure (WithLp 2 (ℝ × Plane2))) ⊤ 2 →L[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × Plane2))) ⊤ 2 :=
  W1p.compMeasurePreservingL (p := 2) (U := ⊤) (V := ⊤) (M := 1 + M)
    (measurePreserving_graphFlattening_symm C.profile hC_cd.continuous) (by simp)
    (lipschitzWith_graphFlattening_symm hφ_lip).locallyLipschitz.locallyLipschitzOn
    (fun q _ ↦ (norm_fderiv_graphFlattening_symm_le hC_cd.continuous
      (hC_cd.differentiable one_ne_zero q.snd)).trans (add_le_add le_rfl (hfd_bd q.snd)))

private noncomputable def singleChartFlatCLM
    {M Mη : ℝ} (hMη : 0 ≤ Mη)
    (C : BoundaryGraphChart 3) (hC_cd : ContDiff ℝ 1 C.profile)
    (hfd_bd : ∀ y' : Plane2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hφ_lip : LipschitzWith M.toNNReal C.profile)
    {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_bd : ∀ x : Euclid3, |η x| ≤ Mη)
    (hη_gbd : ∀ x : Euclid3, ‖gradient η x‖ ≤ Mη) :
    W1p (volume : Measure Euclid3) ⊤ 2 →L[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × Plane2))) ⊤ 2 :=
  (singleChartFlatMapCLM C hC_cd hfd_bd hφ_lip).comp
    ((singleChartRotCLM C).comp (singleChartSMulCLM hMη hη_cd hη_bd hη_gbd))

private lemma singleChartFlatCLM_norm_le
    {M Mη : ℝ} (hM : 0 < M) (hMη : 0 ≤ Mη)
    (C : BoundaryGraphChart 3) (hC_cd : ContDiff ℝ 1 C.profile)
    (hfd_bd : ∀ y' : Plane2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hφ_lip : LipschitzWith M.toNNReal C.profile)
    {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_bd : ∀ x : Euclid3, |η x| ≤ Mη)
    (hη_gbd : ∀ x : Euclid3, ‖gradient η x‖ ≤ Mη)
    (u : W1p (volume : Measure Euclid3) ⊤ 2) :
    ‖singleChartFlatCLM hMη C hC_cd hfd_bd hφ_lip hη_cd hη_bd hη_gbd u‖ ≤
      (1 + M) * (2 * Mη) * ‖u‖ := by
  have h1 : ‖singleChartSMulCLM hMη hη_cd hη_bd hη_gbd u‖ ≤ 2 * Mη * ‖u‖ := by
    rw [singleChartSMulCLM, W1p.contDiffSMulL_apply]
    exact W1p.norm_contDiffSMul_le hη_cd hMη (fun x _ ↦ hη_bd x) (fun x _ ↦ hη_gbd x) u
  have h2 : ‖singleChartRotCLM C (singleChartSMulCLM hMη hη_cd hη_bd hη_gbd u)‖ ≤
      ‖singleChartSMulCLM hMη hη_cd hη_bd hη_gbd u‖ :=
    W1p.norm_compAffineIsometryEquivL_le (p := 2) (U := ⊤) (V := ⊤) _ _ _
  have h3 : ‖singleChartFlatMapCLM C hC_cd hfd_bd hφ_lip‖ ≤ 1 + M :=
    (W1p.norm_compMeasurePreservingL_le (p := 2) (U := ⊤) (V := ⊤) (M := 1 + M) _ _ _ _).trans_eq
      (max_eq_right (by linarith))
  have h3a : ‖singleChartFlatMapCLM C hC_cd hfd_bd hφ_lip
      (singleChartRotCLM C (singleChartSMulCLM hMη hη_cd hη_bd hη_gbd u))‖ ≤
      (1 + M) * ‖singleChartRotCLM C (singleChartSMulCLM hMη hη_cd hη_bd hη_gbd u)‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ h3 _
  change ‖singleChartFlatMapCLM C hC_cd hfd_bd hφ_lip
    (singleChartRotCLM C (singleChartSMulCLM hMη hη_cd hη_bd hη_gbd u))‖ ≤ _
  calc _ ≤ (1 + M) * ‖singleChartRotCLM C (singleChartSMulCLM hMη hη_cd hη_bd hη_gbd u)‖ := h3a
    _ ≤ (1 + M) * ‖singleChartSMulCLM hMη hη_cd hη_bd hη_gbd u‖ :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ (1 + M) * (2 * Mη * ‖u‖) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (1 + M) * (2 * Mη) * ‖u‖ := by ring

private lemma singleChartFlatCLM_trace_test
    {M Mη : ℝ} (hMη : 0 ≤ Mη)
    (C : BoundaryGraphChart 3) (hC_cd : ContDiff ℝ 1 C.profile)
    (hfd_bd : ∀ y' : Plane2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hφ_lip : LipschitzWith M.toNNReal C.profile)
    {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_bd : ∀ x : Euclid3, |η x| ≤ Mη)
    (hη_gbd : ∀ x : Euclid3, ‖gradient η x‖ ≤ Mη)
    (ξ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    ∀ᵐ y' ∂(volume : Measure Plane2),
      W1p.hyperplaneTrace (E := Plane2) (p := 2) ENNReal.ofNat_ne_top 0
        (singleChartFlatCLM hMη C hC_cd hfd_bd hφ_lip hη_cd hη_bd hη_gbd
          (W1p.ofTestFunctionₗ volume ⊤ 2 ξ)) y' =
        η ((chartAffEquiv C).symm (normalGraphEmbedding C.profile y')) *
          ξ ((chartAffEquiv C).symm (normalGraphEmbedding C.profile y')) := by
  let e := chartAffEquiv C
  let T₁ := W1p.contDiffSMulL (mu := volume) (p := 2) (Omega := ⊤) η hη_cd hMη (fun x _ ↦ hη_bd x)
    (fun x _ ↦ hη_gbd x)
  let T₂ := W1p.compAffineIsometryEquivL (p := 2) (U := ⊤) (V := ⊤) e.symm (by simp)
  have hmpF := measurePreserving_graphFlattening_symm C.profile hC_cd.continuous
  have hlocF :=
    (lipschitzWith_graphFlattening_symm hφ_lip).locallyLipschitz.locallyLipschitzOn (s := univ)
  have hfdF : ∀ q ∈ ((⊤ : Opens (WithLp 2 (ℝ × Plane2))) : Set (WithLp 2 (ℝ × Plane2))),
      ‖fderiv ℝ (graphFlattening C.profile hC_cd.continuous).symm q‖ ≤ 1 + M :=
    fun q _ ↦ (norm_fderiv_graphFlattening_symm_le hC_cd.continuous
      (hC_cd.differentiable one_ne_zero q.snd)).trans (add_le_add le_rfl (hfd_bd q.snd))
  let F := graphFlattening C.profile hC_cd.continuous
  let Ψmap : WithLp 2 (ℝ × Plane2) ≃ₜ Euclid3 := F.symm.trans e.symm.toHomeomorph
  have hval1 : W1p.value (T₁ (W1p.ofTestFunctionₗ volume ⊤ 2 ξ)) =ᵐ[volume]
      fun x ↦ η x * ξ x := by
    have hv := W1p.value_contDiffSMul_ae (p := 2) hη_cd hMη (fun x _ ↦ hη_bd x)
      (fun x _ ↦ hη_gbd x) (W1p.ofTestFunctionₗ volume ⊤ 2 ξ)
    simp only [Opens.coe_top, Measure.restrict_univ] at hv
    filter_upwards [hv, W1p.value_ofTestFunctionₗ_top_ae (p := 2) ξ] with x h1 h2
    dsimp only [T₁]
    rw [W1p.contDiffSMulL_apply, h1, h2, smul_eq_mul]
  have hval2 : W1p.value (T₂ (T₁ (W1p.ofTestFunctionₗ volume ⊤ 2 ξ))) =ᵐ[volume]
      fun p ↦ η (e.symm p) * ξ (e.symm p) := by
    have hv := W1p.value_compAffineIsometryEquivL_ae (p := 2) (U := ⊤) (V := ⊤) e.symm
      (by simp) (T₁ (W1p.ofTestFunctionₗ volume ⊤ 2 ξ))
    simp only [Opens.coe_top, Measure.restrict_univ] at hv
    filter_upwards [hv, e.symm.measurePreserving.quasiMeasurePreserving.ae hval1] with p h1 h2
    exact h1.trans h2
  have hval3 : W1p.value (singleChartFlatCLM hMη C hC_cd hfd_bd hφ_lip hη_cd hη_bd hη_gbd
      (W1p.ofTestFunctionₗ volume ⊤ 2 ξ)) =ᵐ[volume] fun q ↦ η (Ψmap q) * ξ (Ψmap q) := by
    have hv := W1p.value_compMeasurePreservingL_ae (p := 2) (U := ⊤) (V := ⊤) (M := 1 + M)
      hmpF (by simp) hlocF hfdF (T₂ (T₁ (W1p.ofTestFunctionₗ volume ⊤ 2 ξ)))
    simp only [Opens.coe_top, Measure.restrict_univ] at hv
    filter_upwards [hv, hmpF.quasiMeasurePreserving.ae hval2] with q h1 h2
    exact h1.trans h2
  have hcont : Continuous fun q : WithLp 2 (ℝ × Plane2) ↦ η (Ψmap q) * ξ (Ψmap q) :=
    (hη_cd.continuous.comp Ψmap.continuous).mul (ξ.continuous.comp Ψmap.continuous)
  filter_upwards [W1p.hyperplaneTrace_apply_ae_of_continuous ENNReal.ofNat_ne_top 0
    hcont hval3] with y' hy'
  have hΨ0 : Ψmap (WithLp.toLp 2 (0, y')) = e.symm (normalGraphEmbedding C.profile y') := by
    have hF0 : F.symm (WithLp.toLp 2 (0, y')) = normalGraphEmbedding C.profile y' := by
      apply (WithLp.ext_iff 2).2
      exact Prod.ext (by simp [F]) (by simp [F])
    simp [Ψmap, Homeomorph.trans_apply, hF0]
  rw [hy', hΨ0]

private lemma singleChartFlatCLM_trace_zero_out
    {r₀ M Mη : ℝ} (hMη : 0 ≤ Mη)
    (C : BoundaryGraphChart 3) (hC_cd : ContDiff ℝ 1 C.profile)
    (hfd_bd : ∀ y' : Plane2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hφ_lip : LipschitzWith M.toNNReal C.profile)
    {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_bd : ∀ x : Euclid3, |η x| ≤ Mη)
    (hη_gbd : ∀ x : Euclid3, ‖gradient η x‖ ≤ Mη)
    (hη_sub : tsupport η ⊆ ball C.center (r₀ / (4 * (M + 1))))
    (u : W1p (volume : Measure Euclid3) ⊤ 2) :
    ∀ᵐ y' ∂(volume : Measure Plane2),
      y' ∉ ball (0 : Plane2) (r₀ / (4 * (M + 1))) →
        W1p.hyperplaneTrace (E := Plane2) (p := 2) ENNReal.ofNat_ne_top 0
          (singleChartFlatCLM hMη C hC_cd hfd_bd hφ_lip hη_cd hη_bd hη_gbd u) y' = 0 := by
  let e := chartAffEquiv C
  let Φ : Plane2 → Euclid3 := fun y' ↦ e.symm (normalGraphEmbedding C.profile y')
  let rStar : ℝ := r₀ / (4 * (M + 1))
  let T_tr : W1p (volume : Measure Euclid3) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure Plane2) :=
    (W1p.hyperplaneTrace (E := Plane2) (p := 2) ENNReal.ofNat_ne_top 0).comp
      (singleChartFlatCLM hMη C hC_cd hfd_bd hφ_lip hη_cd hη_bd hη_gbd)
  refine ae_zero_outside_of_dense_testFunction_top T_tr (ball (0 : Plane2) rStar)
    (fun ξ ↦ ?_) u
  filter_upwards [singleChartFlatCLM_trace_test hMη C hC_cd hfd_bd hφ_lip hη_cd hη_bd hη_gbd ξ]
    with y' hy' hnot
  dsimp only [T_tr, ContinuousLinearMap.comp_apply]
  rw [hy']
  have hnot_ball : Φ y' ∉ ball C.center rStar := by
    rw [mem_ball_zero_iff, not_lt] at hnot
    rw [mem_ball, not_lt]
    have hd : dist (Φ y') C.center = ‖normalGraphEmbedding C.profile y'‖ :=
      calc dist (Φ y') C.center
          = dist (e (Φ y')) (e C.center) := (e.isometry.dist_eq _ _).symm
        _ = dist (normalGraphEmbedding C.profile y') 0 := by
            rw [show e (Φ y') = normalGraphEmbedding C.profile y' from e.apply_symm_apply _,
              chartAffEquiv_center]
        _ = ‖normalGraphEmbedding C.profile y'‖ := dist_zero_right _
    rw [hd]
    refine hnot.trans ?_
    simpa [normalGraphEmbedding_snd] using
      WithLp.norm_snd_le (x := normalGraphEmbedding C.profile y')
  have hη0 : η (Φ y') = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot_ball (hη_sub hm)
  rw [hη0, zero_mul]

private lemma singleChart_g_slob_bound
    {U₁ : Set Euclid3} [SigmaFinite (frontierSurfaceMeasure U₁)]
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (htail : Integrable (fun y : Euclid3 ↦ (1 + ‖y‖) ^ (-3 : ℝ))
      (frontierSurfaceMeasure U₁))
    (C : BoundaryGraphChart 3) (h0 : C.profile 0 = 0)
    (hclip : ∀ a b : Plane2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hφ_lip : LipschitzWith M.toNNReal C.profile)
    (hC_match : C.MatchesCylinder r₀ M U₁)
    {A₀ L₀ : ℝ} (hL₀_nn : 0 ≤ L₀) :
    ∃ C_slob : ℝ, 0 ≤ C_slob ∧
      ∀ (a : Plane2 → ℝ) (h : Lp ℝ 2 (volume : Measure Plane2)) (g : Euclid3 → ℝ) (normVal : ℝ),
        (∀ y' : Plane2, |a y'| ≤ A₀) →
        (∀ x y : Plane2, |a x - a y| ≤ L₀ * ‖x - y‖) →
        Measurable g →
        (∀ y ∉ frontier U₁ ∩
          (ball C.center r₀ ∩ {x | ‖(chartAffEquiv C x).snd‖ < r₀ / (4 * (M + 1))}), g y = 0) →
        ((fun y' : Plane2 ↦
            g ((chartAffEquiv C).symm (normalGraphEmbedding C.profile y'))) =ᵐ[volume]
          fun y' ↦ a y' * h y') →
        0 ≤ normVal →
        ((∫⁻ y' : Plane2, ENNReal.ofReal (|h y'| ^ 2)) ≤ ENNReal.ofReal (2 * normVal ^ 2)) →
        (gagliardoSeminorm 2 (1 / 2) 2 univ volume h ^ (2 : ℝ) ≤
          27 * (volume : Measure Plane2).toSphere univ * ENNReal.ofReal (normVal ^ 2)) →
        MemBoundarySlobodeckij (1 / 2) 2 U₁ g ∧
          Integrable g (frontierSurfaceMeasure U₁) ∧
          boundarySlobodeckijNorm (1 / 2) 2 U₁ g ≤ C_slob * normVal := by
  let cMeas : ℝ≥0∞ := planeBallNormConst⁻¹ * ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2
  let sph : ℝ≥0∞ := (volume : Measure Plane2).toSphere univ
  let K_far : ℝ := (‖C.center‖ + r₀ / 4 + 1) / (r₀ / (4 * (M + 1))) + 1
  let I_tail : ℝ≥0∞ :=
    ∫⁻ y : Euclid3, ENNReal.ofReal ((1 + ‖y‖) ^ (-3 : ℝ)) ∂(frontierSurfaceMeasure U₁)
  let C_L2sq : ℝ≥0∞ := cMeas * ENNReal.ofReal (2 * A₀ ^ 2)
  let C_near : ℝ≥0∞ := cMeas * cMeas *
    (ENNReal.ofReal (2 * A₀ ^ 2) * (27 * sph) +
      ENNReal.ofReal (4 * (L₀ ^ 2 + 4 * A₀ ^ 2)) * sph)
  let C_far : ℝ≥0∞ := 2 * ENNReal.ofReal (K_far ^ 3) * I_tail * C_L2sq
  let σ : Measure Euclid3 := frontierSurfaceMeasure U₁
  let e := chartAffEquiv C
  let rStar : ℝ := r₀ / (4 * (M + 1))
  have hrStar_pos : 0 < rStar := div_pos hr₀ (by positivity)
  let Φ : Plane2 → Euclid3 := fun y' ↦ e.symm (normalGraphEmbedding C.profile y')
  have hΦ_meas : Measurable Φ :=
    e.symm.continuous.measurable.comp hφ_lip.normalGraphEmbedding.continuous.measurable
  have hcMeas_ne_top : cMeas ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr planeBallNormConst_ne_zero)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  let S₁ : Set Euclid3 := frontier U₁ ∩ (ball C.center r₀ ∩ {x | ‖(e x).snd‖ < rStar})
  let Γin : Set Euclid3 := frontier U₁ ∩ (ball C.center r₀ ∩ {x | ‖(e x).snd‖ < 2 * rStar})
  have hS₁_meas : MeasurableSet S₁ :=
    isClosed_frontier.measurableSet.inter (isOpen_ball.measurableSet.inter
      (isOpen_lt (((WithLp.sndL 2 ℝ ℝ Plane2).continuous.comp e.continuous).norm)
        continuous_const).measurableSet)
  have hΓ_meas : MeasurableSet Γin :=
    isClosed_frontier.measurableSet.inter (isOpen_ball.measurableSet.inter
      (isOpen_lt (((WithLp.sndL 2 ℝ ℝ Plane2).continuous.comp e.continuous).norm)
        continuous_const).measurableSet)
  have hS₁_sub_Γ : S₁ ⊆ Γin := fun x ⟨h1, h2, h3⟩ ↦
    ⟨h1, h2, by change ‖(e x).snd‖ < rStar at h3; change ‖(e x).snd‖ < 2 * rStar; linarith⟩
  have hS₁_eq : S₁ = Φ '' ball (0 : Plane2) rStar :=
    singleChart_patch_eq_image hr₀ hM C h0 hclip hC_match (by
      dsimp only [rStar]; field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]; linarith)
  have hΓ_eq : Γin = Φ '' ball (0 : Plane2) (2 * rStar) :=
    singleChart_patch_eq_image hr₀ hM C h0 hclip hC_match (by
      dsimp only [rStar]; field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]; linarith)
  have hdom_S₁ : σ.restrict S₁ ≤ cMeas • Measure.map Φ volume :=
    frontierSurfaceMeasure_restrict_le_map_graph C hφ_lip
      (by rw [hS₁_eq]; exact image_subset_range Φ _)
  have hdom_Γ : σ.restrict Γin ≤ cMeas • Measure.map Φ volume :=
    frontierSurfaceMeasure_restrict_le_map_graph C hφ_lip
      (by rw [hΓ_eq]; exact image_subset_range Φ _)
  have hI_tail_lt : I_tail < ⊤ := by
    have hnn : ∀ y : Euclid3, 0 ≤ (1 + ‖y‖) ^ (-3 : ℝ) := fun y ↦
      Real.rpow_nonneg (by positivity) _
    rw [show I_tail = ENNReal.ofReal (∫ y : Euclid3, (1 + ‖y‖) ^ (-3 : ℝ) ∂σ) from
      (ofReal_integral_eq_lintegral_ofReal htail (Eventually.of_forall hnn)).symm]
    exact ENNReal.ofReal_lt_top
  have hsph_lt : sph < ⊤ := measure_lt_top _ _
  have hCL2_ne : C_L2sq ≠ ⊤ := ENNReal.mul_ne_top hcMeas_ne_top ENNReal.ofReal_ne_top
  have hCnear_ne : C_near ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hcMeas_ne_top hcMeas_ne_top)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hsph_lt.ne),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsph_lt.ne⟩)
  have hCfar_ne : C_far ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
        hI_tail_lt.ne) hCL2_ne
  refine ⟨Real.sqrt (C_L2sq.toReal + (C_near + C_far).toReal), Real.sqrt_nonneg _,
    fun a h g normVal ha_bd ha_lip hg_meas hg_zero hgΦ_ae hnorm_nn hh_norm_sq htr_gag ↦ ?_⟩
  have hg_L2_sq : (∫⁻ x : Euclid3, ENNReal.ofReal (|g x| ^ 2) ∂σ) ≤
      C_L2sq * ENNReal.ofReal (normVal ^ 2) := by
    have hm_sq : Measurable fun x : Euclid3 ↦ ENNReal.ofReal (|g x| ^ 2) :=
      ((continuous_abs.measurable.comp hg_meas).pow_const 2).ennreal_ofReal
    have hrestrict : (∫⁻ x : Euclid3, ENNReal.ofReal (|g x| ^ 2) ∂σ) =
        ∫⁻ x in S₁, ENNReal.ofReal (|g x| ^ 2) ∂σ := by
      rw [← lintegral_indicator hS₁_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S₁
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx, hg_zero x hx, abs_zero, sq, mul_zero,
          ENNReal.ofReal_zero]
    rw [hrestrict]
    calc (∫⁻ x in S₁, ENNReal.ofReal (|g x| ^ 2) ∂σ)
        ≤ ∫⁻ x, ENNReal.ofReal (|g x| ^ 2) ∂(cMeas • Measure.map Φ volume) :=
          lintegral_mono' hdom_S₁ le_rfl
      _ = cMeas * ∫⁻ y' : Plane2, ENNReal.ofReal (|g (Φ y')| ^ 2) := by
          rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hm_sq hΦ_meas]
      _ = cMeas * ∫⁻ y' : Plane2, ENNReal.ofReal (|a y' * h y'| ^ 2) := by
          congr 1
          exact lintegral_congr_ae
            (hgΦ_ae.mono fun y' hy' ↦ congrArg (fun t ↦ ENNReal.ofReal (|t| ^ 2)) hy')
      _ ≤ cMeas *
            ∫⁻ y' : Plane2, ENNReal.ofReal (A₀ ^ 2) * ENNReal.ofReal (|h y'| ^ 2) := by
          gcongr with y'
          rw [← ENNReal.ofReal_mul (sq_nonneg A₀)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (ha_bd y') 2) (sq_nonneg _)
      _ = cMeas *
            (ENNReal.ofReal (A₀ ^ 2) * ∫⁻ y' : Plane2, ENNReal.ofReal (|h y'| ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ cMeas * (ENNReal.ofReal (A₀ ^ 2) * ENNReal.ofReal (2 * normVal ^ 2)) := by
          gcongr
      _ = C_L2sq * ENNReal.ofReal (normVal ^ 2) := by
          dsimp only [C_L2sq]
          rw [← ENNReal.ofReal_mul (sq_nonneg A₀), mul_assoc cMeas,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hlenorm_sq : (∫⁻ x : Euclid3, ‖g x‖ₑ ^ (2 : ℝ) ∂σ) =
      ∫⁻ x : Euclid3, ENNReal.ofReal (|g x| ^ 2) ∂σ :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two]
  have hg_memLp : MemLp g 2 σ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hg_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [hlenorm_sq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hg_L2_sq.trans_lt (ENNReal.mul_lt_top hCL2_ne.lt_top ENNReal.ofReal_lt_top)).ne
  have hg_int : Integrable g σ := by
    have hσS₁ : σ S₁ < ⊤ := by
      have hle : σ S₁ ≤ (cMeas • Measure.map Φ volume) S₁ := by
        simpa [Measure.restrict_apply hS₁_meas, inter_self] using hdom_S₁ S₁
      refine hle.trans_lt ?_
      rw [_root_.smul_apply, smul_eq_mul, Measure.map_apply hΦ_meas hS₁_meas]
      have hpre_sub : Φ ⁻¹' S₁ ⊆ ball (0 : Plane2) rStar := by
        intro y' hy'
        rw [mem_preimage, hS₁_eq] at hy'
        rcases hy' with ⟨w, hw, hw_eq⟩
        have : w = y' := by
          have := congrArg (fun p : Euclid3 ↦ (e p).snd) hw_eq
          simpa [Φ, normalGraphEmbedding_snd] using this
        exact this ▸ hw
      exact ENNReal.mul_lt_top hcMeas_ne_top.lt_top
        ((measure_mono hpre_sub).trans_lt measure_ball_lt_top)
    have _ : IsFiniteMeasure (σ.restrict S₁) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hint_S₁ : IntegrableOn g S₁ σ := (hg_memLp.restrict S₁).integrable one_le_two
    have hg_ind : S₁.indicator g = g := funext fun x ↦ by
      by_cases hx : x ∈ S₁
      · exact indicator_of_mem hx g
      · rw [indicator_of_notMem hx, hg_zero x hx]
    rw [← hg_ind, integrable_indicator_iff hS₁_meas]
    exact hint_S₁
  let K_g : Euclid3 × Euclid3 → ℝ≥0∞ := gagliardoKernel3 g
  have hKg_meas : Measurable K_g := measurable_gagliardoKernel3 hg_meas
  have hnear_bound : (∫⁻ z in Γin ×ˢ Γin, K_g z ∂(σ.prod σ)) ≤
      C_near * ENNReal.ofReal (normVal ^ 2) :=
    singleChart_gagliardo_near_le C hφ_lip hdom_Γ hg_meas hL₀_nn ha_bd ha_lip hgΦ_ae hh_norm_sq
      htr_gag
  have hfar_bound : (∫⁻ z in S₁ ×ˢ (frontier U₁ \ Γin), K_g z ∂(σ.prod σ)) ≤
      ENNReal.ofReal (K_far ^ 3) * I_tail * (C_L2sq * ENNReal.ofReal (normVal ^ 2)) :=
    singleChart_gagliardo_far_le hr₀ hM C h0 hclip hC_match hg_meas hg_zero hg_L2_sq
  have hfar_symm : (∫⁻ z in (frontier U₁ \ Γin) ×ˢ S₁, K_g z ∂(σ.prod σ)) =
      ∫⁻ z in S₁ ×ˢ (frontier U₁ \ Γin), K_g z ∂(σ.prod σ) := by
    rw [← Measure.prod_restrict, ← Measure.prod_restrict,
      lintegral_prod_symm _ hKg_meas.aemeasurable, lintegral_prod _ hKg_meas.aemeasurable]
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    simp only [K_g, gagliardoKernel3, abs_sub_comm (g y) (g x), norm_sub_rev y x]
  have hgag_sq : gagliardoSeminorm 2 (1 / 2) 2 univ σ g ^ (2 : ℝ) ≤
      (C_near + C_far) * ENNReal.ofReal (normVal ^ 2) := by
    rw [gagliardoSeminorm_half_two_sq σ g]
    have hsupp_prod : (∫⁻ z : Euclid3 × Euclid3, K_g z ∂(σ.prod σ)) =
        ∫⁻ z in frontier U₁ ×ˢ frontier U₁, K_g z ∂(σ.prod σ) := by
      have hres : (σ.prod σ).restrict (frontier U₁ ×ˢ frontier U₁) = σ.prod σ := by
        rw [← Measure.prod_restrict]
        have hσ_res : σ.restrict (frontier U₁) = σ := by
          dsimp only [σ]
          rw [frontierSurfaceMeasure_def, Measure.restrict_restrict_of_subset Subset.rfl]
        rw [hσ_res]
      rw [hres]
    rw [hsupp_prod]
    have hcov : frontier U₁ ×ˢ frontier U₁ ⊆
        (Γin ×ˢ Γin) ∪ (S₁ ×ˢ (frontier U₁ \ Γin)) ∪
          ((frontier U₁ \ Γin) ×ˢ S₁) ∪
          ((frontier U₁ \ S₁) ×ˢ (frontier U₁ \ S₁)) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      by_cases hxΓ : x ∈ Γin
      · by_cases hyΓ : y ∈ Γin
        · exact Or.inl (Or.inl (Or.inl ⟨hxΓ, hyΓ⟩))
        · by_cases hxS : x ∈ S₁
          · exact Or.inl (Or.inl (Or.inr ⟨hxS, hy, hyΓ⟩))
          · exact Or.inr ⟨⟨hx, hxS⟩, ⟨hy, fun hm ↦ hyΓ (hS₁_sub_Γ hm)⟩⟩
      · by_cases hyS : y ∈ S₁
        · exact Or.inl (Or.inr ⟨⟨hx, hxΓ⟩, hyS⟩)
        · exact Or.inr ⟨⟨hx, fun hm ↦ hxΓ (hS₁_sub_Γ hm)⟩, ⟨hy, hyS⟩⟩
    have hoff_zero : (∫⁻ z in (frontier U₁ \ S₁) ×ˢ (frontier U₁ \ S₁),
        K_g z ∂(σ.prod σ)) = 0 := by
      refine setLIntegral_eq_zero ((isClosed_frontier.measurableSet.diff hS₁_meas).prod
        (isClosed_frontier.measurableSet.diff hS₁_meas)) fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
      simp [K_g, gagliardoKernel3, hg_zero x hx.2, hg_zero y hy.2]
    calc (∫⁻ z in frontier U₁ ×ˢ frontier U₁, K_g z ∂(σ.prod σ))
        ≤ (∫⁻ z in Γin ×ˢ Γin, K_g z ∂(σ.prod σ)) +
          (∫⁻ z in S₁ ×ˢ (frontier U₁ \ Γin), K_g z ∂(σ.prod σ)) +
          (∫⁻ z in (frontier U₁ \ Γin) ×ˢ S₁, K_g z ∂(σ.prod σ)) +
          (∫⁻ z in (frontier U₁ \ S₁) ×ˢ (frontier U₁ \ S₁), K_g z ∂(σ.prod σ)) := by
            refine (lintegral_mono_set hcov).trans ?_
            refine (lintegral_union_le _ _ _).trans ?_
            refine add_le_add ((lintegral_union_le _ _ _).trans
              (add_le_add (lintegral_union_le _ _ _) le_rfl)) le_rfl
      _ = (∫⁻ z in Γin ×ˢ Γin, K_g z ∂(σ.prod σ)) +
          2 * (∫⁻ z in S₁ ×ˢ (frontier U₁ \ Γin), K_g z ∂(σ.prod σ)) := by
            rw [hoff_zero, add_zero, hfar_symm, two_mul, add_assoc]
      _ ≤ C_near * ENNReal.ofReal (normVal ^ 2) +
          2 * (ENNReal.ofReal (K_far ^ 3) * I_tail *
            (C_L2sq * ENNReal.ofReal (normVal ^ 2))) := by gcongr
      _ = (C_near + C_far) * ENNReal.ofReal (normVal ^ 2) := by
            dsimp only [C_far]; ring
  have hgag_lt_top : gagliardoSeminorm 2 (1 / 2) 2 univ σ g < ⊤ := by
    have hsq_lt : gagliardoSeminorm 2 (1 / 2) 2 univ σ g ^ (2 : ℝ) < ⊤ :=
      hgag_sq.trans_lt (ENNReal.mul_lt_top (ENNReal.add_ne_top.mpr ⟨hCnear_ne, hCfar_ne⟩).lt_top
        ENNReal.ofReal_lt_top)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hsq_lt
    exact lt_irrefl ⊤ hsq_lt
  have hmem_slob : MemBoundarySlobodeckij (1 / 2) 2 U₁ g := by
    rw [memBoundarySlobodeckij_iff, memSlobodeckij_iff, Measure.restrict_univ,
      show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact ⟨hg_memLp, hgag_lt_top⟩
  refine ⟨hmem_slob, hg_int, ?_⟩
  rw [boundarySlobodeckijNorm_apply]
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hlp_sq : (eLpNorm g (ENNReal.ofReal 2) σ).toReal ^ 2 ≤ C_L2sq.toReal * normVal ^ 2 := by
    have he_sq : eLpNorm g 2 σ ^ (2 : ℝ) = ∫⁻ x : Euclid3, ENNReal.ofReal (|g x| ^ 2) ∂σ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hg_meas.aestronglyMeasurable, ← ENNReal.rpow_mul]
      simp only [ENNReal.toReal_ofNat, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one]
      exact hlenorm_sq
    rw [h2, ← Real.rpow_two, ENNReal.toReal_rpow, he_sq,
      ← ENNReal.toReal_ofReal (sq_nonneg normVal), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hCL2_ne ENNReal.ofReal_ne_top) hg_L2_sq
  have hgag_real_sq : (gagliardoSeminorm 2 (1 / 2) 2 univ σ g).toReal ^ 2 ≤
      (C_near + C_far).toReal * normVal ^ 2 := by
    rw [← Real.rpow_two, ENNReal.toReal_rpow,
      ← ENNReal.toReal_ofReal (sq_nonneg normVal), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hCnear_ne, hCfar_ne⟩)
        ENNReal.ofReal_ne_top) hgag_sq
  calc Real.sqrt ((eLpNorm g (ENNReal.ofReal 2) σ).toReal ^ 2 +
          (gagliardoSeminorm 2 (1 / 2) 2 univ σ g).toReal ^ 2)
      ≤ Real.sqrt ((C_L2sq.toReal + (C_near + C_far).toReal) * normVal ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt (C_L2sq.toReal + (C_near + C_far).toReal) * normVal := by
        rw [Real.sqrt_mul (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          Real.sqrt_sq hnorm_nn]

private lemma singleChart_fluxTrace
    {U₁ : Set Euclid3} {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (hU₁_lip : HasLipschitzBoundary r₀ M U₁)
    (htail : Integrable (fun y : Euclid3 ↦ (1 + ‖y‖) ^ (-3 : ℝ))
      (frontierSurfaceMeasure U₁))
    (C : BoundaryGraphChart 3) (h0 : C.profile 0 = 0) (hC_cd : ContDiff ℝ 1 C.profile)
    (hfd_bd : ∀ y' : Plane2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hfd_lip : ∀ a b : Plane2,
      ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖)
    (hC_match : C.MatchesCylinder r₀ M U₁)
    {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_sub : tsupport η ⊆ ball C.center (r₀ / (4 * (M + 1)))) :
    ∃ C_ch : ℝ, 0 ≤ C_ch ∧
      ∀ (j : Fin 3) (u : W1p (volume : Measure Euclid3) ⊤ 2),
        ∃ g : Euclid3 → ℝ,
          MemBoundarySlobodeckij (1 / 2) 2 U₁ g ∧
          Integrable g (frontierSurfaceMeasure U₁) ∧
          boundarySlobodeckijNorm (1 / 2) 2 U₁ g ≤ C_ch * ‖u‖ ∧
          ∀ ψ : Euclid3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            ∫ x in U₁, (W1p.value u x * partialDerivReal j (fun y ↦ η y * ψ y) x +
                ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ * (η x * ψ x)) =
              ∫ x, g x * ψ x ∂(frontierSurfaceMeasure U₁) := by
  have hU₁ : IsOpen U₁ := hU₁_lip.isOpen
  have _ : SigmaFinite (frontierSurfaceMeasure U₁) :=
    sigmaFinite_frontierSurfaceMeasure_of_hasLipschitzBoundary hU₁_lip
  let e := chartAffEquiv C
  let rStar : ℝ := r₀ / (4 * (M + 1))
  have hclip : ∀ a b : Plane2, |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hC_cd.differentiable one_ne_zero x) (fun x _ ↦ hfd_bd x)
        (mem_univ b) (mem_univ a)
  have hφ_lip : LipschitzWith M.toNNReal C.profile :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]
      exact hclip a b
  let Φ : Plane2 → Euclid3 := fun y' ↦ e.symm (normalGraphEmbedding C.profile y')
  have hη_cs : HasCompactSupport η :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport η) (isBounded_ball.subset hη_sub)
  obtain ⟨Mη, hMη, hη_bd, hη_gbd⟩ :=
    (hη_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hη_cs
  let T_flat := singleChartFlatCLM hMη C hC_cd hfd_bd hφ_lip hη_cd hη_bd hη_gbd
  let C_flat : ℝ := (1 + M) * (2 * Mη)
  have hC_flat_nn : 0 ≤ C_flat := by positivity
  have hT_flat_norm :=
    singleChartFlatCLM_norm_le hM hMη C hC_cd hfd_bd hφ_lip hη_cd hη_bd hη_gbd
  have hT_tr_test :=
    singleChartFlatCLM_trace_test hMη C hC_cd hfd_bd hφ_lip hη_cd hη_bd hη_gbd
  have hT_tr_zero_out :=
    singleChartFlatCLM_trace_zero_out hMη C hC_cd hfd_bd hφ_lip hη_cd hη_bd hη_gbd hη_sub
  let T_tr : W1p (volume : Measure Euclid3) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure Plane2) :=
    (W1p.hyperplaneTrace (E := Plane2) (p := 2) ENNReal.ofNat_ne_top 0).comp T_flat
  let c₂ : ℝ := planeBallNormConst.toReal
  have hc₂_pos : 0 < c₂ := planeBallNormConst_toReal_pos
  let A₀ : ℝ := c₂ * (M + 1)
  let L₀ : ℝ := c₂ * (M + (M + 1) * M)
  have hL₀_nn : 0 ≤ L₀ := by positivity
  obtain ⟨C_slob, hC_slob_nn, hC_slob⟩ :=
    singleChart_g_slob_bound hr₀ hM htail C h0 hclip hφ_lip hC_match (A₀ := A₀) hL₀_nn
  let S₁ : Set Euclid3 := frontier U₁ ∩ (ball C.center r₀ ∩ {x | ‖(e x).snd‖ < rStar})
  have hS₁_meas : MeasurableSet S₁ :=
    isClosed_frontier.measurableSet.inter (isOpen_ball.measurableSet.inter
      (isOpen_lt (((WithLp.sndL 2 ℝ ℝ Plane2).continuous.comp e.continuous).norm)
        continuous_const).measurableSet)
  have hS₁_eq : S₁ = Φ '' ball (0 : Plane2) rStar :=
    singleChart_patch_eq_image hr₀ hM C h0 hclip hC_match (by
      dsimp only [rStar]; field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]; linarith)
  refine ⟨C_slob * C_flat, mul_nonneg hC_slob_nn hC_flat_nn, fun j u ↦ ?_⟩
  let v : WithLp 2 (ℝ × Plane2) := e.linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ))
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hv_snd : ‖v.snd‖ ≤ 1 := (WithLp.norm_snd_le (x := v)).trans_eq hv_norm
  have hv_fst : |v.fst| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (WithLp.norm_fst_le (x := v)).trans_eq hv_norm
  let a : Plane2 → ℝ := fun y' ↦
    (fderiv ℝ C.profile y' v.snd - v.fst) / Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)
  have ha_props := normalWeight_bound_and_lipschitz hM.le hfd_bd hfd_lip v.fst v.snd
  have ha_bd : ∀ y' : Plane2, |c₂ * a y'| ≤ A₀ := fun y' ↦ by
    rw [abs_mul, abs_of_pos hc₂_pos]
    calc c₂ * |a y'| ≤ c₂ * (M * ‖v.snd‖ + |v.fst|) :=
          mul_le_mul_of_nonneg_left (ha_props.1 y') hc₂_pos.le
      _ ≤ c₂ * (M * 1 + 1) := by gcongr
      _ = A₀ := by dsimp only [A₀]; ring
  have ha_lip : ∀ x y : Plane2, |c₂ * a x - c₂ * a y| ≤ L₀ * ‖x - y‖ := fun x y ↦ by
    rw [← mul_sub, abs_mul, abs_of_pos hc₂_pos]
    calc c₂ * |a x - a y|
        ≤ c₂ * ((M * ‖v.snd‖ + (M * ‖v.snd‖ + |v.fst|) * M) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (ha_props.2 x y) hc₂_pos.le
      _ ≤ c₂ * ((M * 1 + (M * 1 + 1) * M) * ‖x - y‖) := by gcongr
      _ = L₀ * ‖x - y‖ := by dsimp only [L₀]; ring
  have ha_cont : Continuous (fun y' ↦ c₂ * a y') :=
    (LipschitzWith.of_dist_le_mul (K := L₀.toNNReal) fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L₀ hL₀_nn]
      exact ha_lip x y).continuous
  let h : Lp ℝ 2 (volume : Measure Plane2) := T_tr u
  let h_m : Plane2 → ℝ := (Lp.aestronglyMeasurable h).aemeasurable.mk h
  have hh_m_meas : Measurable h_m := (Lp.aestronglyMeasurable h).aemeasurable.measurable_mk
  have hh_ae : (h : Plane2 → ℝ) =ᵐ[volume] h_m :=
    (Lp.aestronglyMeasurable h).aemeasurable.ae_eq_mk
  let g : Euclid3 → ℝ := S₁.indicator fun x ↦ c₂ * a (e x).snd * h_m (e x).snd
  have hg_meas : Measurable g :=
    ((ha_cont.measurable.comp
      ((WithLp.sndL 2 ℝ ℝ Plane2).continuous.comp e.continuous).measurable).mul
      (hh_m_meas.comp ((WithLp.sndL 2 ℝ ℝ Plane2).continuous.comp e.continuous).measurable)
      |>.indicator hS₁_meas)
  have hgΦ_ae : (fun y' : Plane2 ↦ g (Φ y')) =ᵐ[volume] fun y' ↦ (c₂ * a y') * h y' := by
    filter_upwards [hh_ae, hT_tr_zero_out u] with y' hy_eq hy_out
    by_cases hy' : y' ∈ ball (0 : Plane2) rStar
    · have hmem : Φ y' ∈ S₁ := by rw [hS₁_eq]; exact mem_image_of_mem Φ hy'
      simp only [g, indicator_of_mem hmem, Φ, AffineIsometryEquiv.apply_symm_apply,
        normalGraphEmbedding_snd, hy_eq]
    · have hnot : Φ y' ∉ S₁ := by
        rw [hS₁_eq]
        rintro ⟨w, hw, hw_eq⟩
        have : w = y' := by
          have := congrArg (fun p : Euclid3 ↦ (e p).snd) hw_eq
          simpa [Φ, normalGraphEmbedding_snd] using this
        exact hy' (this ▸ hw)
      have h0 : h y' = 0 := hy_out hy'
      simp only [g, indicator_of_notMem hnot, h0, mul_zero]
  obtain ⟨hmem_slob, hg_int, hnorm_flat⟩ :=
    hC_slob (fun y' ↦ c₂ * a y') h g ‖T_flat u‖ ha_bd ha_lip hg_meas
      (fun y hy ↦ by dsimp only [g]; exact indicator_of_notMem hy _) hgΦ_ae
      (norm_nonneg (T_flat u)) (lintegral_hyperplaneTrace_sq_le (T_flat u))
      (gagliardoHalfSpaceLintegral_hyperplaneTrace_le (T_flat u))
  have hnorm_bound : boundarySlobodeckijNorm (1 / 2) 2 U₁ g ≤ C_slob * C_flat * ‖u‖ :=
    hnorm_flat.trans ((mul_le_mul_of_nonneg_left (hT_flat_norm u) hC_slob_nn).trans_eq
      (mul_assoc _ _ _).symm)
  refine ⟨g, hmem_slob, hg_int, hnorm_bound, fun ψ hψ_cd hψ_cs ↦ ?_⟩
  rw [singleChart_pairing_eq hU₁ hr₀ hM C hC_cd hφ_lip hC_match hη_cd hη_sub
    T_tr hT_tr_test j u hh_ae hψ_cd hψ_cs]
  exact (singleChart_surface_integral_eq_plane hr₀ hM C h0 hC_cd hclip hC_match j ψ).symm

/-! ### Global partition-of-unity assembly on $U_1$ -/

/-- **Single-side $C^{1,1}$ flux trace and Gauss--Green theorem.** Given an open domain
$U_1 \subseteq \mathbb{R}^3$ with uniformly $C^{1,1}$ boundary and far-field integrability
$(1 + \|y\|)^{-3} \in L^1(\partial U_1, \sigma_{\partial U_1})$, and a fixed smooth compactly
supported cutoff $\chi \in C_c^\infty(\mathbb{R}^3)$, there is a uniform constant $C \ge 0$ such
that for every coordinate direction $j \in \mathrm{Fin}\,3$ and every $u \in W^{1,2}(\mathbb{R}^3)$,
there exists $g \in H^{1/2}(\partial U_1) \cap L^1(\partial U_1)$ with
$\|g\|_{H^{1/2}(\partial U_1)} \le C \|u\|_{W^{1,2}}$ satisfying the Gauss--Green identity on $U_1$
against all test functions $\psi \in C_c^\infty(\mathbb{R}^3)$ with $\chi = 1$ on
$\mathrm{supp}\,\psi$. -/
theorem exists_singleSide_fluxTrace_of_hasCkHolderBoundary_one_one
    {U₁ : Set Euclid3} {r₀ M : ℝ}
    (hU₁ : HasCkHolderBoundary 1 1 r₀ M U₁)
    (htail : Integrable (fun y : Euclid3 ↦ (1 + ‖y‖) ^ (-3 : ℝ))
      (frontierSurfaceMeasure U₁))
    {χ : Euclid3 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : Fin 3) (u : W1p (volume : Measure Euclid3) ⊤ 2),
        ∃ g : Euclid3 → ℝ,
          MemBoundarySlobodeckij (1 / 2) 2 U₁ g ∧
          Integrable g (frontierSurfaceMeasure U₁) ∧
          boundarySlobodeckijNorm (1 / 2) 2 U₁ g ≤ C * ‖u‖ ∧
          ∀ ψ : Euclid3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            (∀ x ∈ tsupport ψ, χ x = 1) →
            ∫ x in U₁, (W1p.value u x * partialDerivReal j ψ x +
                ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ * ψ x) =
              ∫ x, g x * ψ x ∂(frontierSurfaceMeasure U₁) := by
  classical
  have hU₁_lip : HasLipschitzBoundary r₀ M U₁ := hU₁.hasLipschitzBoundary
  rcases hasCkHolderBoundary_iff.mp hU₁ with ⟨_, _, _, _, hr₀, hM, hU₁_open, hcharts⟩
  let rStar : ℝ := r₀ / (4 * (M + 1))
  have hrStar_pos : 0 < rStar := div_pos hr₀ (by positivity)
  let K : Set Euclid3 := tsupport χ
  have hK_cpt : IsCompact K := hχ_cs.isCompact
  have hK_fr_cpt : IsCompact (K ∩ frontier U₁) := hK_cpt.inter_right isClosed_frontier
  obtain ⟨t, ht_cov⟩ := hK_fr_cpt.elim_finite_subcover
    (fun z : ↥(K ∩ frontier U₁) ↦ ball z.1 rStar) (fun _ ↦ isOpen_ball)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self hrStar_pos⟩)
  let V : Option t → Set Euclid3 := fun a ↦
    match a with
    | none => (frontier U₁)ᶜ
    | some i => ball i.1.1 rStar
  have hV_open : ∀ a : Option t, IsOpen (V a) := fun a ↦ by
    cases a with
    | none => exact isClosed_frontier.isOpen_compl
    | some _ => exact isOpen_ball
  have hV_cov : K ⊆ ⋃ a : Option t, V a := fun x hx ↦ by
    by_cases hfr : x ∈ frontier U₁
    · rcases mem_iUnion₂.mp (ht_cov ⟨hx, hfr⟩) with ⟨z, hzt, hzb⟩
      exact mem_iUnion.mpr ⟨some ⟨z, hzt⟩, hzb⟩
    · exact mem_iUnion.mpr ⟨none, hfr⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Euclid3))
    (isClosed_tsupport χ) V hV_open hV_cov
  let η : Option t → Euclid3 → ℝ := fun a x ↦ χ x * ρ a x
  have hη_cd : ∀ a : Option t, ContDiff ℝ ∞ (η a) := fun a ↦
    hχ_cd.mul (contMDiff_iff_contDiff.mp (ρ a).contMDiff)
  have hη_sub : ∀ a : Option t, tsupport (η a) ⊆ V a := fun a ↦
    (tsupport_mul_subset_right (f := χ) (g := ρ a)).trans (hρ_sub a)
  have hη_sum : ∀ x : Euclid3, ∑ a : Option t, η a x = χ x := fun x ↦ by
    by_cases hx : x ∈ tsupport χ
    · dsimp only [η]
      rw [← Finset.mul_sum]
      have hone := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at hone
      rw [hone, mul_one]
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [η, hχ0]
  -- Extract a single-chart trace operator for each boundary patch `i : t`.
  have hchart_ex : ∀ i : t, ∃ C_i : ℝ, 0 ≤ C_i ∧
      ∀ (j : Fin 3) (u : W1p (volume : Measure Euclid3) ⊤ 2),
        ∃ g : Euclid3 → ℝ,
          MemBoundarySlobodeckij (1 / 2) 2 U₁ g ∧
          Integrable g (frontierSurfaceMeasure U₁) ∧
          boundarySlobodeckijNorm (1 / 2) 2 U₁ g ≤ C_i * ‖u‖ ∧
          ∀ ψ : Euclid3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            ∫ x in U₁, (W1p.value u x * partialDerivReal j (fun y ↦ η (some i) y * ψ y) x +
                ⟪EuclideanSpace.single j (1 : ℝ),
                  W1p.gradient u x⟫_ℝ * (η (some i) x * ψ x)) =
              ∫ x, g x * ψ x ∂(frontierSurfaceMeasure U₁) := by
    intro i
    obtain ⟨Ci, hcent, h0, hcd, hbd, hlip1, hmatch⟩ := hcharts i.1.1 i.1.2.2
    have hfd_bd : ∀ y' : Plane2, ‖fderiv ℝ Ci.profile y'‖ ≤ M := fun y' ↦ by
      rw [← norm_iteratedFDeriv_one]; exact hbd 1 le_rfl y'
    have hfd_lip : ∀ a b : Plane2,
        ‖fderiv ℝ Ci.profile a - fderiv ℝ Ci.profile b‖ ≤ M * ‖a - b‖ := by
      intro a b
      have h1 := hlip1 zero_lt_one a b
      rw [Real.rpow_one] at h1
      have hlin : ‖fderiv ℝ Ci.profile a - fderiv ℝ Ci.profile b‖ =
          ‖iteratedFDeriv ℝ 1 Ci.profile a - iteratedFDeriv ℝ 1 Ci.profile b‖ := by
        have heq : (continuousMultilinearCurryFin1 ℝ Plane2 ℝ)
            (iteratedFDeriv ℝ 1 Ci.profile a - iteratedFDeriv ℝ 1 Ci.profile b) =
            fderiv ℝ Ci.profile a - fderiv ℝ Ci.profile b := by
          ext v
          simp [iteratedFDeriv_one_apply]
        rw [← heq, LinearIsometryEquiv.norm_map]
      rwa [hlin]
    refine singleChart_fluxTrace hr₀ hM hU₁_lip htail Ci h0 hcd hfd_bd hfd_lip hmatch
      (hη_cd (some i)) ?_
    rw [hcent]
    exact hη_sub (some i)
  choose C_i hC_i_nn hC_i using hchart_ex
  refine ⟨∑ i : t, C_i i, Finset.sum_nonneg fun i _ ↦ hC_i_nn i, fun j u ↦ ?_⟩
  choose g_i hg_mem hg_int hg_norm hg_gg using fun i : t ↦ hC_i i j u
  let g : Euclid3 → ℝ := fun x ↦ ∑ i : t, g_i i x
  refine ⟨g, memBoundarySlobodeckij_two_sum Finset.univ fun i _ ↦ hg_mem i,
    integrable_finsetSum Finset.univ fun i _ ↦ hg_int i, ?_,
    fun ψ hψ_cd hψ_cs hψ_one ↦ ?_⟩
  · calc boundarySlobodeckijNorm (1 / 2) 2 U₁ g
        ≤ ∑ i : t, boundarySlobodeckijNorm (1 / 2) 2 U₁ (g_i i) :=
          boundarySlobodeckijNorm_two_sum_le Finset.univ fun i _ ↦ hg_mem i
      _ ≤ ∑ i : t, C_i i * ‖u‖ := Finset.sum_le_sum fun i _ ↦ hg_norm i
      _ = (∑ i : t, C_i i) * ‖u‖ := (Finset.sum_mul _ _ _).symm
  · have hψ_sum : ∀ x : Euclid3, (∑ a : Option t, η a x * ψ x) = ψ x := fun x ↦ by
      rw [← Finset.sum_mul, hη_sum x]
      by_cases hx : x ∈ tsupport ψ
      · rw [hψ_one x hx, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    have hψ_deriv_sum : ∀ x : Euclid3,
        (∑ a : Option t, partialDerivReal j (fun y ↦ η a y * ψ y) x) =
          partialDerivReal j ψ x := by
      intro x
      have hfd_sum : HasFDerivAt (fun y : Euclid3 ↦ ∑ a : Option t, η a y * ψ y)
          (∑ a : Option t, fderiv ℝ (fun y ↦ η a y * ψ y) x) x :=
        HasFDerivAt.fun_sum fun a _ ↦
          (((hη_cd a).mul hψ_cd).differentiable (by simp) x).hasFDerivAt
      have heq_fun : (fun y : Euclid3 ↦ ∑ a : Option t, η a y * ψ y) = ψ := funext hψ_sum
      rw [heq_fun] at hfd_sum
      rw [partialDerivReal_apply, hfd_sum.fderiv, sum_apply]
      rfl
    have hbulk_split : (∫ x in U₁, (W1p.value u x * partialDerivReal j ψ x +
          ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ * ψ x)) =
        ∑ a : Option t, ∫ x in U₁,
          (W1p.value u x * partialDerivReal j (fun y ↦ η a y * ψ y) x +
            ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ * (η a x * ψ x)) := by
      rw [← integral_finsetSum Finset.univ fun a _ ↦
        integrableOn_bulk_term j ((hη_cd a).mul hψ_cd) hψ_cs.mul_left u]
      refine setIntegral_congr_fun hU₁_open.measurableSet fun x _ ↦ ?_
      conv_lhs => rw [← hψ_sum x, ← hψ_deriv_sum x]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hbulk_split, Fintype.sum_option,
      setIntegral_interior_cutoff_eq_zero hU₁_open (hη_cd none) (hη_sub none) hψ_cd hψ_cs u,
      zero_add]
    obtain ⟨B, hB⟩ :=
      hψ_cs.isCompact.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
    have hψ_bd : ∀ x : Euclid3, ‖ψ x‖ ≤ max B 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport ψ
      · exact (hB x hx).trans (le_max_left B 0)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
        exact le_max_right B 0
    have hgψ_int : ∀ i : t,
        Integrable (fun x ↦ g_i i x * ψ x) (frontierSurfaceMeasure U₁) := fun i ↦ by
      refine ((hg_int i).bdd_mul hψ_cd.continuous.aestronglyMeasurable
        (Eventually.of_forall hψ_bd)).congr (Eventually.of_forall fun x ↦ mul_comm _ _)
    calc (∑ i : t, ∫ x in U₁,
            (W1p.value u x * partialDerivReal j (fun y ↦ η (some i) y * ψ y) x +
              ⟪EuclideanSpace.single j (1 : ℝ),
                W1p.gradient u x⟫_ℝ * (η (some i) x * ψ x)))
        = ∑ i : t, ∫ x, g_i i x * ψ x ∂(frontierSurfaceMeasure U₁) :=
          Finset.sum_congr rfl fun i _ ↦ hg_gg i ψ hψ_cd hψ_cs
      _ = ∫ x, (∑ i : t, g_i i x * ψ x) ∂(frontierSurfaceMeasure U₁) :=
          (integral_finsetSum Finset.univ fun i _ ↦ hgψ_int i).symm
      _ = ∫ x, g x * ψ x ∂(frontierSurfaceMeasure U₁) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only [g]
          rw [Finset.sum_mul]

end MeasureTheory

end
