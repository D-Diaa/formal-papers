module

public import PaperLib.Topology.SurfaceMappingClass.RibbonOneEmbed

import PaperLib.Topology.SurfaceMappingClass.HyperbolicPrimitive
import PaperLib.Topology.SurfaceMappingClass.PlanarThreeHole

/-!
# Tubular Ribbon Neighborhood for Two Once-Intersecting Simple Closed Geodesics

Constructs the single boundary curve with nontrivial commutator equivariant hyperbolic lift, the
inner sub-ribbon `N` and outer collar `O`, the raw ribbon theorem
`exists_ribbon_inter_eq_one_raw`, and the 2-call geodesic-avoiding bootstrap
`exists_ribbon_inter_eq_one`.

## Main declarations

- `TopologicalSpace.exists_ribbon_inter_eq_one_raw`
- `TopologicalSpace.exists_ribbon_inter_eq_one`
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Outer Boundary Lift and `B`-Intersection Lemma for `OneCrossRibbon` -/

namespace OneCrossRibbon

variable {g : ℕ} {hg : 2 ≤ g} {γA γB : PSL(2, ℝ)}
  {hγA : γA ∈ hyperbolicSurfaceGroup g hg} {hneA : γA ≠ 1}
  {hγB : γB ∈ hyperbolicSurfaceGroup g hg} {hneB : γB ≠ 1}
  {U_avoid : Set (HyperbolicSurface g hg)} {δ₀ : PSL(2, ℝ)}
  {hne₀ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
    Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))}
  {hint₀ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
    Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty}
  (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)

private lemma psi_mem_B_imp {z : ℂ} (hz : z ∈ rectModelOne)
    (hB : ctx.psi z ∈ closedGeodesicSet hg γB hγB hneB) :
    |z.re| < 2 ∧ z.im = 0 := by
  rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hB
  obtain ⟨w, hw, hpw⟩ := hB
  have hwr : geodesicCoordR ctx.hB w = 0 := (mem_range_geodesicLine_iff ctx.hB w).mp hw
  by_cases hre : |z.re| ≤ 1
  · rw [psi_def, ite_eq_left hre] at hpw
    have h0 := mem_rectOpen_one.mp hz.1; simp only [zero_re, zero_im, sub_zero] at h0
    have hρz : |-ctx.sigma * (ctx.δ / 2) * z.im| < ctx.δ := by
      rw [abs_mul, abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_of_pos (half_pos ctx.hδ)]
      nlinarith [ctx.hδ, h0.2]
    have hreq := (ctx.eq_of_proj_collarB
      (by rw [geodesicCoordR_geodesicCoordInv]; linarith [ctx.hδ])
      (by rw [hwr, abs_zero]; linarith [ctx.hδ]) hpw.symm).1
    rw [geodesicCoordR_geodesicCoordInv, hwr] at hreq
    dsimp only at hreq
    have him : z.im = 0 := (mul_eq_zero.mp hreq).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr ctx.sigma_ne_zero) (half_pos ctx.hδ).ne')
    exact ⟨by linarith, him⟩
  · push Not at hre
    rw [ctx.psi_eq_ann_of_abs_re_ge_one hz hre.le] at hpw
    have hsc_gt1 := annScale_gt_one_of_mem hz
    have hsc_lt2 := annScale_lt_two_of_mem hz hre
    have hrb := ctx.rAnn_abs_bounds hz hre.le
    have hbox : hyperbolicSurfaceProj g hg w ∈
        geodesicCollarSet hg hγA hneA (2 * ctx.ε) ∩ geodesicCollarSet hg hγB hneB (2 * ctx.δ) :=
      ⟨⟨geodesicCoordInv ctx.hA (_, ctx.rAnn z),
          by change |geodesicCoordR ctx.hA _| < 2 * ctx.ε
             rw [geodesicCoordR_geodesicCoordInv]; linarith [hrb.2, ctx.hε], hpw.symm⟩,
        ⟨w, by change |geodesicCoordR ctx.hB w| < 2 * ctx.δ
               rw [hwr, abs_zero]; linarith [ctx.hδ], rfl⟩⟩
    rw [ctx.hinter] at hbox
    obtain ⟨_, ⟨p, hp_box, rfl⟩, hpeq⟩ := hbox
    have hp1_eq : ctx.rAnn z = p.1 := by
      have h := (ctx.eq_of_proj_collarA
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hrb.2, ctx.hε])
        (by rw [geodesicCoordR_crossCoordsHomeo_left]; exact abs_lt.mpr hp_box.1)
        (hpw.symm.trans hpeq.symm)).1
      rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_crossCoordsHomeo_left] at h
      exact h
    have hp2_eq : p.2 = 0 := by
      have hpb : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sB p.1 p.2, p.2)) =
          hyperbolicSurfaceProj g hg w := by
        rw [← hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩]
        change hyperbolicSurfaceProj g hg (δ₀ • _) = _
        rw [ctx.smul_coordInv_B]; exact hpeq
      have h := (ctx.eq_of_proj_collarB
        (by rw [geodesicCoordR_geodesicCoordInv]; exact abs_lt.mpr hp_box.2)
        (by rw [hwr, abs_zero]; linarith [ctx.hδ]) hpb).1
      rw [geodesicCoordR_geodesicCoordInv, hwr] at h
      exact h
    have hpa : hyperbolicSurfaceProj g hg
        (geodesicCoordInv ctx.hA
          (ctx.sALoop (ctx.rAnn z) ((3 - |z.re|) / annScale z) (z.im / annScale z), ctx.rAnn z)) =
        hyperbolicSurfaceProj g hg
          (geodesicCoordInv ctx.hA (ctx.sA (ctx.rAnn z) 0, ctx.rAnn z)) := by
      rw [ctx.coordInv_A]
      have h1 : ctx.Φ (ctx.rAnn z, 0) = ctx.Φ p := by rw [hp1_eq, ← hp2_eq]
      rw [h1]; exact hpw.symm.trans hpeq.symm
    obtain ⟨_, n, hn⟩ := ctx.eq_of_proj_collarA
      (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hrb.2, ctx.hε])
      (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hrb.2, ctx.hε]) hpa
    rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv] at hn
    dsimp only at hn
    let wp : ℂ := ⟨1, 0⟩
    have hwp_bd : wp ∈ rectBoundary 0 1 1 := by
      rw [mem_rectBoundary_one]; norm_num [wp]
    have hwp_val : ctx.sALoop (ctx.rAnn z) wp.re wp.im = ctx.sA (ctx.rAnn z) 0 := by
      rw [sALoop_def, ite_eq_left (by norm_num [wp])]
      simp [wp]
    let wz : ℂ := ⟨(3 - |z.re|) / annScale z, z.im / annScale z⟩
    have hwz_bd : wz ∈ rectBoundary 0 1 1 := by
      have hpos : 0 < annScale z := lt_trans zero_lt_one hsc_gt1
      rw [mem_rectBoundary_one]
      simp only [zero_re, zero_im, sub_zero, div_one, wz, abs_div, abs_of_pos hpos]
      rw [div_eq_mul_inv, div_eq_mul_inv, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr hpos.le),
        ← annScale_def, mul_inv_cancel₀ hpos.ne']
    have hbij := ctx.sALoop_bijective (by linarith [hrb.2, ctx.hε] : |ctx.rAnn z| ≤ 2 * ctx.ε)
    have hb1 := hbij.1 wz hwz_bd
    have hb2 := hbij.1 wp hwp_bd
    rw [hwp_val] at hb2
    have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
    have hn0 : n = 0 := int_eq_of_mul_between_one hℓA
      (by push_cast; linarith [hb1.1, hb1.2, hb2.1, hb2.2])
      (by push_cast; linarith [hb1.1, hb1.2, hb2.1, hb2.2])
    subst hn0; simp only [Int.cast_zero, zero_mul, add_zero] at hn
    have hw_eq : wz = wp := hbij.2.1 hwz_bd hwp_bd (hn.trans hwp_val.symm)
    have hsc_pos : 0 < annScale z := lt_trans zero_lt_one hsc_gt1
    have hre_eq : 3 - |z.re| = annScale z := by
      have h := congrArg Complex.re hw_eq; dsimp only [wz, wp] at h
      exact (div_eq_one_iff_eq hsc_pos.ne').mp h
    have him_eq : z.im = 0 := by
      have h := congrArg Complex.im hw_eq; dsimp only [wz, wp] at h
      exact (div_eq_zero_iff.mp h).resolve_right hsc_pos.ne'
    exact ⟨by linarith, him_eq⟩

private def outerLiftR (s : ℝ) : ℍ :=
  if s ≤ 5 / 2 then
    geodesicCoordInv ctx.hA
      (ctx.sA (-ctx.sigma * ctx.ε * (3 - s)) (-ctx.sigma * ctx.δ * (-(3 / 2) / (4 - s))),
        -ctx.sigma * ctx.ε * (3 - s))
  else if s ≤ 23 / 2 then
    geodesicCoordInv ctx.hA
      ((1 - (23 - 2 * s) / 18) * ctx.sA (-ctx.sigma * ctx.ε / 2) (-ctx.sigma * ctx.δ) +
          ((23 - 2 * s) / 18) * (ctx.sA (-ctx.sigma * ctx.ε / 2) (ctx.sigma * ctx.δ) + ctx.ℓA) -
          ctx.ℓA, -ctx.sigma * ctx.ε / 2)
  else
    geodesicCoordInv ctx.hA
      (ctx.sA (-ctx.sigma * ctx.ε * (s - 11)) (-ctx.sigma * ctx.δ * ((3 / 2) / (s - 10))) -
          ctx.ℓA, -ctx.sigma * ctx.ε * (s - 11))

private def outerLiftL (s : ℝ) : ℍ :=
  if s ≤ 5 / 2 then
    geodesicCoordInv ctx.hA
      (ctx.sA (ctx.sigma * ctx.ε * (3 - s)) (-ctx.sigma * ctx.δ * ((3 / 2) / (4 - s))),
        ctx.sigma * ctx.ε * (3 - s))
  else if s ≤ 23 / 2 then
    geodesicCoordInv ctx.hA
      ((1 - (2 * s - 5) / 18) * ctx.sA (ctx.sigma * ctx.ε / 2) (-ctx.sigma * ctx.δ) +
          ((2 * s - 5) / 18) * (ctx.sA (ctx.sigma * ctx.ε / 2) (ctx.sigma * ctx.δ) + ctx.ℓA),
        ctx.sigma * ctx.ε / 2)
  else
    geodesicCoordInv ctx.hA
      (ctx.sA (ctx.sigma * ctx.ε * (s - 11)) (-ctx.sigma * ctx.δ * (-(3 / 2) / (s - 10))) +
          ctx.ℓA, ctx.sigma * ctx.ε * (s - 11))

private def outerLift (t : ℝ) : ℍ :=
  let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
  let ρ₀ : ℝ := ctx.sigma * (3 * ctx.δ / 4)
  if t ≤ 1 / 12 then
    δ₀ • geodesicCoordInv ctx.hB (ctx.sBBridge (24 * t - 1) (-(3 / 2)), ρ₀)
  else if t ≤ 1 / 2 then gB • ctx.outerLiftR (24 * t)
  else if t ≤ 7 / 12 then
    (gB * ⟨γA, hγA⟩⁻¹) •
      (δ₀ • geodesicCoordInv ctx.hB (ctx.sBBridge (13 - 24 * t) (3 / 2) - ctx.ℓB, -ρ₀))
  else (gB * ⟨γA, hγA⟩⁻¹ * gB⁻¹) • ctx.outerLiftL (24 * t - 12)

private lemma continuousOn_Icc_glue {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y}
    {a b c : ℝ} (hf1 : ContinuousOn f (Icc a b)) (hf2 : ContinuousOn f (Icc b c)) :
    ContinuousOn f (Icc a c) :=
  continuousOn_of_closed_cover_one (A := Iic b) (B := Ici b) isClosed_Iic isClosed_Ici
    (fun t _ ↦ le_total t b) (hf1.mono (by rintro t ⟨⟨ha, _⟩, hb⟩; exact ⟨ha, hb⟩))
    (hf2.mono (by rintro t ⟨⟨_, hc⟩, hb⟩; exact ⟨hb, hc⟩))

private lemma continuousOn_outerLiftR : ContinuousOn ctx.outerLiftR (Icc 2 12) := by
  have hcsA : Continuous (fun p : ℝ × ℝ ↦ ctx.sA p.1 p.2) :=
    (continuous_fst.comp (geodesicCoordsHomeo ctx.hA).continuous).comp ctx.Φ.continuous
  have h1 : ContinuousOn ctx.outerLiftR (Icc 2 (5 / 2)) := by
    have hr : ContinuousOn (fun s : ℝ ↦ -ctx.sigma * ctx.ε * (3 - s)) (Icc 2 (5 / 2)) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    have hρ : ContinuousOn (fun s : ℝ ↦ -ctx.sigma * ctx.δ * (-(3 / 2) / (4 - s)))
        (Icc 2 (5 / 2)) := continuousOn_const.mul (continuousOn_const.div
      (continuous_const.sub continuous_id).continuousOn fun s hs ↦ by linarith [hs.2])
    exact ((geodesicCoordsHomeo ctx.hA).symm.continuous.comp_continuousOn
      ((hcsA.comp_continuousOn (hr.prodMk hρ)).prodMk hr)).congr
      fun s hs ↦ by rw [outerLiftR, ite_eq_left hs.2]; rfl
  have h2 : ContinuousOn ctx.outerLiftR (Icc (5 / 2) (23 / 2)) := by
    have hq : Continuous (fun s : ℝ ↦ (23 - 2 * s) / 18) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).div_const 18
    have hc : ContinuousOn (fun s : ℝ ↦ geodesicCoordInv ctx.hA
        ((1 - (23 - 2 * s) / 18) * ctx.sA (-ctx.sigma * ctx.ε / 2) (-ctx.sigma * ctx.δ) +
          ((23 - 2 * s) / 18) * (ctx.sA (-ctx.sigma * ctx.ε / 2) (ctx.sigma * ctx.δ) + ctx.ℓA) -
          ctx.ℓA, -ctx.sigma * ctx.ε / 2)) (Icc (5 / 2) (23 / 2)) :=
      (geodesicCoordsHomeo ctx.hA).symm.continuous.comp_continuousOn
        (((((continuous_const.sub hq).mul continuous_const).add
          (hq.mul continuous_const)).sub continuous_const).prodMk continuous_const).continuousOn
    refine hc.congr fun s hs ↦ ?_; rw [outerLiftR]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_left le_rfl]; congr 1; refine Prod.ext ?_ (by ring)
      rw [show (23 - 2 * (5 / 2 : ℝ)) / 18 = 1 by norm_num, sub_self, zero_mul, zero_add,
        one_mul, add_sub_cancel_right,
        show -ctx.sigma * ctx.ε * (3 - 5 / 2) = -ctx.sigma * ctx.ε / 2 by ring,
        show -ctx.sigma * ctx.δ * (-(3 / 2) / (4 - 5 / 2)) = ctx.sigma * ctx.δ by ring]
    · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hs.2]
  have h3 : ContinuousOn ctx.outerLiftR (Icc (23 / 2) 12) := by
    have hr : ContinuousOn (fun s : ℝ ↦ -ctx.sigma * ctx.ε * (s - 11)) (Icc (23 / 2) 12) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    have hρ : ContinuousOn (fun s : ℝ ↦ -ctx.sigma * ctx.δ * ((3 / 2) / (s - 10)))
        (Icc (23 / 2) 12) := continuousOn_const.mul (continuousOn_const.div
      (continuous_id.sub continuous_const).continuousOn fun s hs ↦ by linarith [hs.1])
    have hc : ContinuousOn (fun s : ℝ ↦ geodesicCoordInv ctx.hA
        (ctx.sA (-ctx.sigma * ctx.ε * (s - 11)) (-ctx.sigma * ctx.δ * ((3 / 2) / (s - 10))) -
          ctx.ℓA, -ctx.sigma * ctx.ε * (s - 11))) (Icc (23 / 2) 12) :=
      (geodesicCoordsHomeo ctx.hA).symm.continuous.comp_continuousOn
        (((hcsA.comp_continuousOn (hr.prodMk hρ)).sub continuousOn_const).prodMk hr)
    refine hc.congr fun s hs ↦ ?_; rw [outerLiftR]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]; congr 1; refine Prod.ext ?_ (by ring)
      rw [show (23 - 2 * (23 / 2 : ℝ)) / 18 = 0 by norm_num, sub_zero, one_mul, zero_mul,
        add_zero, show -ctx.sigma * ctx.ε * (23 / 2 - 11) = -ctx.sigma * ctx.ε / 2 by ring,
        show -ctx.sigma * ctx.δ * ((3 / 2) / (23 / 2 - 10)) = -ctx.sigma * ctx.δ by ring]
    · rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]
  exact continuousOn_Icc_glue h1 (continuousOn_Icc_glue h2 h3)

private lemma continuousOn_outerLiftL : ContinuousOn ctx.outerLiftL (Icc 2 12) := by
  have hcsA : Continuous (fun p : ℝ × ℝ ↦ ctx.sA p.1 p.2) :=
    (continuous_fst.comp (geodesicCoordsHomeo ctx.hA).continuous).comp ctx.Φ.continuous
  have h1 : ContinuousOn ctx.outerLiftL (Icc 2 (5 / 2)) := by
    have hr : ContinuousOn (fun s : ℝ ↦ ctx.sigma * ctx.ε * (3 - s)) (Icc 2 (5 / 2)) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    have hρ : ContinuousOn (fun s : ℝ ↦ -ctx.sigma * ctx.δ * ((3 / 2) / (4 - s)))
        (Icc 2 (5 / 2)) := continuousOn_const.mul (continuousOn_const.div
      (continuous_const.sub continuous_id).continuousOn fun s hs ↦ by linarith [hs.2])
    exact ((geodesicCoordsHomeo ctx.hA).symm.continuous.comp_continuousOn
      ((hcsA.comp_continuousOn (hr.prodMk hρ)).prodMk hr)).congr
      fun s hs ↦ by rw [outerLiftL, ite_eq_left hs.2]; rfl
  have h2 : ContinuousOn ctx.outerLiftL (Icc (5 / 2) (23 / 2)) := by
    have hq : Continuous (fun s : ℝ ↦ (2 * s - 5) / 18) :=
      ((continuous_const.mul continuous_id).sub continuous_const).div_const 18
    have hc : ContinuousOn (fun s : ℝ ↦ geodesicCoordInv ctx.hA
        ((1 - (2 * s - 5) / 18) * ctx.sA (ctx.sigma * ctx.ε / 2) (-ctx.sigma * ctx.δ) +
          ((2 * s - 5) / 18) * (ctx.sA (ctx.sigma * ctx.ε / 2) (ctx.sigma * ctx.δ) + ctx.ℓA),
          ctx.sigma * ctx.ε / 2)) (Icc (5 / 2) (23 / 2)) :=
      (geodesicCoordsHomeo ctx.hA).symm.continuous.comp_continuousOn
        ((((continuous_const.sub hq).mul continuous_const).add
          (hq.mul continuous_const)).prodMk continuous_const).continuousOn
    refine hc.congr fun s hs ↦ ?_; rw [outerLiftL]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_left le_rfl]; congr 1; refine Prod.ext ?_ (by ring)
      rw [show (2 * (5 / 2 : ℝ) - 5) / 18 = 0 by norm_num, sub_zero, one_mul, zero_mul,
        add_zero, show ctx.sigma * ctx.ε * (3 - 5 / 2) = ctx.sigma * ctx.ε / 2 by ring,
        show -ctx.sigma * ctx.δ * ((3 / 2) / (4 - 5 / 2)) = -ctx.sigma * ctx.δ by ring]
    · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hs.2]
  have h3 : ContinuousOn ctx.outerLiftL (Icc (23 / 2) 12) := by
    have hr : ContinuousOn (fun s : ℝ ↦ ctx.sigma * ctx.ε * (s - 11)) (Icc (23 / 2) 12) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    have hρ : ContinuousOn (fun s : ℝ ↦ -ctx.sigma * ctx.δ * (-(3 / 2) / (s - 10)))
        (Icc (23 / 2) 12) := continuousOn_const.mul (continuousOn_const.div
      (continuous_id.sub continuous_const).continuousOn fun s hs ↦ by linarith [hs.1])
    have hc : ContinuousOn (fun s : ℝ ↦ geodesicCoordInv ctx.hA
        (ctx.sA (ctx.sigma * ctx.ε * (s - 11)) (-ctx.sigma * ctx.δ * (-(3 / 2) / (s - 10))) +
          ctx.ℓA, ctx.sigma * ctx.ε * (s - 11))) (Icc (23 / 2) 12) :=
      (geodesicCoordsHomeo ctx.hA).symm.continuous.comp_continuousOn
        (((hcsA.comp_continuousOn (hr.prodMk hρ)).add continuousOn_const).prodMk hr)
    refine hc.congr fun s hs ↦ ?_; rw [outerLiftL]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]; congr 1; refine Prod.ext ?_ (by ring)
      rw [show (2 * (23 / 2 : ℝ) - 5) / 18 = 1 by norm_num, sub_self, zero_mul, zero_add,
        one_mul, show ctx.sigma * ctx.ε * (23 / 2 - 11) = ctx.sigma * ctx.ε / 2 by ring,
        show -ctx.sigma * ctx.δ * (-(3 / 2) / (23 / 2 - 10)) = ctx.sigma * ctx.δ by ring]
    · rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]
  exact continuousOn_Icc_glue h1 (continuousOn_Icc_glue h2 h3)

private lemma outerLift_join1 :
    let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
    let ρ₀ : ℝ := ctx.sigma * (3 * ctx.δ / 4)
    δ₀ • geodesicCoordInv ctx.hB (ctx.sBBridge 1 (-(3 / 2)), ρ₀) = gB • ctx.outerLiftR 2 := by
  intro gB ρ₀
  have hρ₀_neg : -ctx.sigma * (ctx.δ / 2) * (-(3 / 2)) = ρ₀ := by dsimp [ρ₀]; ring
  rw [sBBridge_def, hρ₀_neg, show (1 + (1 : ℝ)) / 2 = 1 by norm_num, sub_self, zero_mul,
    zero_add, one_mul]
  have hadd : ctx.sB (-ctx.sigma * ctx.ε) ρ₀ + ctx.ℓB =
      ctx.sB (-ctx.sigma * ctx.ε) ρ₀ + ((1 : ℤ) : ℝ) * ctx.ℓB := by simp
  rw [hadd, geodesicCoordInv_add_zpow_one hg hγB hneB 1, zpow_one, outerLiftR,
    ite_eq_left (by norm_num),
    show -ctx.sigma * ctx.ε * (3 - 2) = -ctx.sigma * ctx.ε by ring,
    show -ctx.sigma * ctx.δ * (-(3 / 2) / (4 - 2)) = ρ₀ by dsimp [ρ₀]; ring,
    ctx.coordInv_A, ← ctx.smul_coordInv_B]
  simp only [gB, Subgroup.smul_def, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul]
  congr 1; group

private lemma outerLift_join2 :
    let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
    let ρ₀ : ℝ := ctx.sigma * (3 * ctx.δ / 4)
    gB • ctx.outerLiftR 12 = (gB * ⟨γA, hγA⟩⁻¹) •
      (δ₀ • geodesicCoordInv ctx.hB (ctx.sBBridge 1 (3 / 2) - ctx.ℓB, -ρ₀)) := by
  intro gB ρ₀
  have hρ₀_pos : -ctx.sigma * (ctx.δ / 2) * (3 / 2) = -ρ₀ := by dsimp [ρ₀]; ring
  rw [sBBridge_def, hρ₀_pos, show (1 + (1 : ℝ)) / 2 = 1 by norm_num, sub_self, zero_mul,
    zero_add, one_mul, add_sub_cancel_right, ctx.smul_coordInv_B, ← ctx.coordInv_A,
    outerLiftR, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    show -ctx.sigma * ctx.ε * (12 - 11) = -ctx.sigma * ctx.ε by ring,
    show -ctx.sigma * ctx.δ * ((3 / 2) / (12 - 10)) = -ρ₀ by dsimp [ρ₀]; ring]
  have hsub : ctx.sA (-ctx.sigma * ctx.ε) (-ρ₀) - ctx.ℓA =
      ctx.sA (-ctx.sigma * ctx.ε) (-ρ₀) + ((-1 : ℤ) : ℝ) * ctx.ℓA := by simp; ring
  rw [hsub, geodesicCoordInv_add_zpow_one hg hγA hneA (-1), zpow_neg_one]
  simp only [Subgroup.smul_def, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul]

private lemma outerLift_join3 :
    let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
    let ρ₀ : ℝ := ctx.sigma * (3 * ctx.δ / 4)
    (gB * ⟨γA, hγA⟩⁻¹) •
      (δ₀ • geodesicCoordInv ctx.hB (ctx.sBBridge (-1) (3 / 2) - ctx.ℓB, -ρ₀)) =
      (gB * ⟨γA, hγA⟩⁻¹ * gB⁻¹) • ctx.outerLiftL 2 := by
  intro gB ρ₀
  have hρ₀_pos : -ctx.sigma * (ctx.δ / 2) * (3 / 2) = -ρ₀ := by dsimp [ρ₀]; ring
  rw [sBBridge_def, hρ₀_pos, show (-1 + (1 : ℝ)) / 2 = 0 by norm_num, sub_zero, one_mul,
    zero_mul, add_zero]
  have hsub : ctx.sB (ctx.sigma * ctx.ε) (-ρ₀) - ctx.ℓB =
      ctx.sB (ctx.sigma * ctx.ε) (-ρ₀) + ((-1 : ℤ) : ℝ) * ctx.ℓB := by simp; ring
  rw [hsub, geodesicCoordInv_add_zpow_one hg hγB hneB (-1), zpow_neg_one, outerLiftL,
    ite_eq_left (by norm_num),
    show ctx.sigma * ctx.ε * (3 - 2) = ctx.sigma * ctx.ε by ring,
    show -ctx.sigma * ctx.δ * ((3 / 2) / (4 - 2)) = -ρ₀ by dsimp [ρ₀]; ring,
    ctx.coordInv_A, ← ctx.smul_coordInv_B]
  simp only [gB, Subgroup.smul_def, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul]
  congr 1; group

private lemma continuous_sBBridge_left (y : ℝ) : Continuous (fun x : ℝ ↦ ctx.sBBridge x y) := by
  have heq : (fun x : ℝ ↦ ctx.sBBridge x y) = fun x : ℝ ↦
      (1 - (x + 1) / 2) * ctx.sB (ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * y) +
        ((x + 1) / 2) * (ctx.sB (-ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * y) + ctx.ℓB) :=
    funext fun x ↦ ctx.sBBridge_def x y
  rw [heq]
  exact ((continuous_const.sub ((continuous_id.add continuous_const).div_const 2)).mul
    continuous_const).add (((continuous_id.add continuous_const).div_const 2).mul continuous_const)

private lemma continuousOn_outerLift_p1 : ContinuousOn ctx.outerLift (Icc 0 (1 / 12)) := by
  let ρ₀ : ℝ := ctx.sigma * (3 * ctx.δ / 4)
  have hc : Continuous (fun t : ℝ ↦
      δ₀ • geodesicCoordInv ctx.hB (ctx.sBBridge (24 * t - 1) (-(3 / 2)), ρ₀)) :=
    (continuous_const_smul δ₀).comp ((geodesicCoordsHomeo ctx.hB).symm.continuous.comp
      (((ctx.continuous_sBBridge_left (-(3 / 2))).comp
        ((continuous_const.mul continuous_id).sub continuous_const)).prodMk continuous_const))
  exact hc.continuousOn.congr fun t ht ↦ by rw [outerLift, ite_eq_left ht.2]

private lemma continuousOn_outerLift_p2 : ContinuousOn ctx.outerLift (Icc (1 / 12) (1 / 2)) := by
  let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
  have hc : ContinuousOn (fun t : ℝ ↦ gB • ctx.outerLiftR (24 * t)) (Icc (1 / 12) (1 / 2)) :=
    (continuous_const_smul (gB : PSL(2, ℝ))).comp_continuousOn (ctx.continuousOn_outerLiftR.comp
      (continuous_const.mul continuous_id).continuousOn
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine hc.congr fun t ht ↦ ?_; rw [outerLift]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [ite_eq_left le_rfl]; dsimp only
    rw [show (24 : ℝ) * (1 / 12) = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num]
    exact ctx.outerLift_join1
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left ht.2]

private lemma continuousOn_outerLift_p3 : ContinuousOn ctx.outerLift (Icc (1 / 2) (7 / 12)) := by
  let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
  let ρ₀ : ℝ := ctx.sigma * (3 * ctx.δ / 4)
  have hc : Continuous (fun t : ℝ ↦ (gB * ⟨γA, hγA⟩⁻¹) •
      (δ₀ • geodesicCoordInv ctx.hB (ctx.sBBridge (13 - 24 * t) (3 / 2) - ctx.ℓB, -ρ₀))) :=
    (continuous_const_smul ((gB * ⟨γA, hγA⟩⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ))).comp
      ((continuous_const_smul δ₀).comp ((geodesicCoordsHomeo ctx.hB).symm.continuous.comp
        ((((ctx.continuous_sBBridge_left (3 / 2)).comp
          (continuous_const.sub (continuous_const.mul continuous_id))).sub
            continuous_const).prodMk continuous_const)))
  refine hc.continuousOn.congr fun t ht ↦ ?_; rw [outerLift]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]; dsimp only
    rw [show (24 : ℝ) * (1 / 2) = 12 by norm_num, show (13 : ℝ) - 12 = 1 by norm_num]
    exact ctx.outerLift_join2
  · rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt), ite_eq_left ht.2]

private lemma continuousOn_outerLift_p4 : ContinuousOn ctx.outerLift (Icc (7 / 12) 1) := by
  let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
  let η : hyperbolicSurfaceGroup g hg := gB * ⟨γA, hγA⟩⁻¹ * gB⁻¹
  have hη : Continuous (fun w : ℍ ↦ η • w) := continuous_const_smul (η : PSL(2, ℝ))
  have hc : ContinuousOn (fun t : ℝ ↦ η • ctx.outerLiftL (24 * t - 12)) (Icc (7 / 12) 1) :=
    hη.comp_continuousOn (ctx.continuousOn_outerLiftL.comp
      ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine hc.congr fun t ht ↦ ?_; rw [outerLift]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left le_rfl]; dsimp only
    rw [show (24 : ℝ) * (7 / 12) - 12 = 2 by norm_num,
      show (13 : ℝ) - 24 * (7 / 12) = -1 by norm_num]
    exact ctx.outerLift_join3
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]

private lemma continuousOn_outerLift : ContinuousOn ctx.outerLift (Icc 0 1) :=
  continuousOn_Icc_glue ctx.continuousOn_outerLift_p1
    (continuousOn_Icc_glue ctx.continuousOn_outerLift_p2
      (continuousOn_Icc_glue ctx.continuousOn_outerLift_p3 ctx.continuousOn_outerLift_p4))

private lemma outerLift_end :
    let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
    let γ : hyperbolicSurfaceGroup g hg := gB * ⟨γA, hγA⟩⁻¹ * gB⁻¹ * ⟨γA, hγA⟩
    ctx.outerLift 1 = γ • ctx.outerLift 0 := by
  intro gB γ
  let ρ₀ : ℝ := ctx.sigma * (3 * ctx.δ / 4)
  have hρ₀_neg : -ctx.sigma * (ctx.δ / 2) * (-(3 / 2)) = ρ₀ := by dsimp [ρ₀]; ring
  rw [outerLift, outerLift, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_left (by norm_num),
    show (24 : ℝ) * 1 - 12 = 12 by norm_num, outerLiftL,
    ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    show (24 : ℝ) * 0 - 1 = -1 by norm_num, sBBridge_def, hρ₀_neg,
    show (-1 + (1 : ℝ)) / 2 = 0 by norm_num, sub_zero, one_mul, zero_mul, add_zero,
    ctx.smul_coordInv_B, ← ctx.coordInv_A,
    show ctx.sigma * ctx.ε * (12 - 11) = ctx.sigma * ctx.ε by ring,
    show -ctx.sigma * ctx.δ * (-(3 / 2) / (12 - 10)) = ρ₀ by dsimp [ρ₀]; ring]
  have hadd : ctx.sA (ctx.sigma * ctx.ε) ρ₀ + ctx.ℓA =
      ctx.sA (ctx.sigma * ctx.ε) ρ₀ + ((1 : ℤ) : ℝ) * ctx.ℓA := by simp
  rw [hadd, geodesicCoordInv_add_zpow_one hg hγA hneA 1, zpow_one]
  simp only [γ, gB, Subgroup.smul_def, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul]

private lemma proj_outerLift {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hyperbolicSurfaceProj g hg (ctx.outerLift t) = ctx.psi (loopJout t) := by
  let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
  let ρ₀ : ℝ := ctx.sigma * (3 * ctx.δ / 4)
  have hρ₀_neg : -ctx.sigma * (ctx.δ / 2) * (-(3 / 2)) = ρ₀ := by dsimp [ρ₀]; ring
  have hρ₀_pos : -ctx.sigma * (ctx.δ / 2) * (3 / 2) = -ρ₀ := by dsimp [ρ₀]; ring
  have hJ_mem : loopJout t ∈ rectModelOne :=
    rectBoundary_outer_subset_modelOne (image_loopJout_Icc ▸ ⟨t, ht, rfl⟩)
  rw [outerLift]
  split_ifs with h1 h2 h3
  · rw [loopJout_def, ite_eq_left (by linarith), loopJoutHalf_def, ite_eq_left (by linarith),
      psi_def, ite_eq_left (by simp only; exact abs_le.mpr ⟨by linarith [ht.1], by linarith⟩)]
    change hyperbolicSurfaceProj g hg ((⟨δ₀, ctx.hδ₀⟩ : hyperbolicSurfaceGroup g hg) • _) = _
    rw [hyperbolicSurfaceProj_smul]
    congr 2; exact Prod.ext (by dsimp only; congr 1; ring) (by dsimp [ρ₀]; ring)
  · push Not at h1
    set s := 24 * t
    have hs : 2 < s ∧ s ≤ 12 := ⟨by linarith, by linarith⟩
    have hz_eq : loopJout t = loopJoutHalf s := by rw [loopJout_def, ite_eq_left h2]
    have hz_re_ge : 1 ≤ |(loopJoutHalf s).re| := by
      rw [loopJoutHalf_def]; split_ifs <;> dsimp only <;>
        rw [abs_of_nonneg (by linarith)] <;> linarith
    have hz_re_pos : ¬ (loopJoutHalf s).re ≤ 0 := by
      rw [loopJoutHalf_def]; split_ifs <;> dsimp only <;> linarith
    rw [hz_eq, ctx.psi_eq_ann_of_abs_re_ge_one (hz_eq ▸ hJ_mem) hz_re_ge,
      hyperbolicSurfaceProj_smul g hg gB, outerLiftR]
    split_ifs with hs1 hs2
    · have hz : loopJoutHalf s = ⟨s - 1, -3 / 2⟩ := by
        rw [loopJoutHalf_def, ite_eq_left (by linarith)]
      have hsc : annScale (loopJoutHalf s) = 4 - s := by
        rw [hz, annScale_def]; dsimp only
        rw [abs_of_nonneg (by linarith [hs.1] : 0 ≤ s - 1),
          abs_of_nonneg (by linarith : 0 ≤ 3 - (s - 1)),
          show |-(3 : ℝ) / 2| = 3 / 2 by norm_num]
        rw [max_eq_left (by linarith)]; ring
      have hr : ctx.rAnn (loopJoutHalf s) = -ctx.sigma * ctx.ε * (3 - s) := by
        rw [rAnn_def, ite_eq_right hz_re_pos, hsc]; ring
      have hu : (3 - |(loopJoutHalf s).re|) / annScale (loopJoutHalf s) = 1 := by
        rw [hsc, hz]; dsimp only
        rw [abs_of_nonneg (by linarith [hs.1] : 0 ≤ s - 1), show 3 - (s - 1) = 4 - s by ring,
          div_self (by linarith)]
      have hv : (loopJoutHalf s).im / annScale (loopJoutHalf s) = -(3 / 2) / (4 - s) := by
        rw [hsc, hz]; dsimp only; ring
      rw [hr, hu, hv, sALoop_def]
      by_cases hlt : s < 5 / 2
      · have hv_lt : |-(3 / 2) / (4 - s)| < 1 := by
          rw [abs_div, abs_of_pos (by linarith : 0 < 4 - s),
            show |-(3 / 2 : ℝ)| = 3 / 2 by norm_num]
          exact (div_lt_one (by linarith)).mpr (by linarith)
        rw [ite_eq_left ⟨rfl, hv_lt⟩]
      · have hs_eq : s = 5 / 2 := le_antisymm hs1 (not_lt.mp hlt)
        rw [hs_eq]
        have hv1 : -(3 / 2 : ℝ) / (4 - 5 / 2) = -1 := by norm_num
        rw [hv1, ite_eq_right (by norm_num), squareParam_def, ite_eq_right (by norm_num),
          show (4 + (1 : ℝ) - -1) / 6 = 1 by norm_num, sub_self, zero_mul, zero_add, one_mul]
        have hadd : ctx.sA (-ctx.sigma * ctx.ε * (3 - 5 / 2)) (ctx.sigma * ctx.δ) + ctx.ℓA =
            ctx.sA (-ctx.sigma * ctx.ε * (3 - 5 / 2)) (ctx.sigma * ctx.δ) +
              ((1 : ℤ) : ℝ) * ctx.ℓA := by simp
        rw [hadd, geodesicCoordInv_add_zpow_one hg hγA hneA 1, zpow_one]
        change _ = hyperbolicSurfaceProj g hg ((⟨γA, hγA⟩ : hyperbolicSurfaceGroup g hg) • _)
        rw [hyperbolicSurfaceProj_smul g hg ⟨γA, hγA⟩]
        congr 2; exact Prod.ext (by congr 1; ring) rfl
    · push Not at hs1
      have hsc : annScale (loopJoutHalf s) = 3 / 2 := by
        rw [annScale_def, loopJoutHalf_def]
        split_ifs <;> dsimp only
        · rw [abs_of_nonneg (by linarith : 0 ≤ s - 1), show |-(3 : ℝ) / 2| = 3 / 2 by norm_num]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [show |(9 : ℝ) / 2| = 9 / 2 by norm_num,
            show abs ((3 : ℝ) - 9 / 2) = 3 / 2 by norm_num]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [abs_of_nonneg (by linarith : 0 ≤ 13 - s), show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hr : ctx.rAnn (loopJoutHalf s) = -ctx.sigma * ctx.ε / 2 := by
        rw [rAnn_def, ite_eq_right hz_re_pos, hsc]; ring
      have hnot : ¬ ((3 - |(loopJoutHalf s).re|) / annScale (loopJoutHalf s) = 1 ∧
          |(loopJoutHalf s).im / annScale (loopJoutHalf s)| < 1) := by
        rw [hsc, loopJoutHalf_def]
        split_ifs <;> dsimp only <;> intro ⟨hu, hv⟩
        · rw [show |-(3 : ℝ) / 2 / (3 / 2)| = 1 by norm_num] at hv; exact lt_irrefl 1 hv
        · rw [show (3 - |(9 : ℝ) / 2|) / (3 / 2) = -1 by norm_num] at hu; norm_num at hu
        · rw [show |(3 : ℝ) / 2 / (3 / 2)| = 1 by norm_num] at hv; exact lt_irrefl 1 hv
      have hsq : squareParam ((3 - |(loopJoutHalf s).re|) / annScale (loopJoutHalf s))
          ((loopJoutHalf s).im / annScale (loopJoutHalf s)) = (23 - 2 * s) / 18 := by
        rw [hsc, squareParam_def, loopJoutHalf_def]
        split_ifs <;> dsimp only at *
        · linarith
        · rw [abs_of_nonneg (by linarith)]; ring
        · rw [show |(9 : ℝ) / 2| = 9 / 2 by norm_num]; ring
        · rw [show |(9 : ℝ) / 2| = 9 / 2 by norm_num]; ring
        · rw [abs_of_nonneg (by linarith)]; ring
        · linarith
      rw [hr, sALoop_def, ite_eq_right hnot, hsq]
      set val := (1 - (23 - 2 * s) / 18) * ctx.sA (-ctx.sigma * ctx.ε / 2) (-ctx.sigma * ctx.δ) +
        (23 - 2 * s) / 18 * (ctx.sA (-ctx.sigma * ctx.ε / 2) (ctx.sigma * ctx.δ) + ctx.ℓA)
      have hsub : val - ctx.ℓA = val + ((-1 : ℤ) : ℝ) * ctx.ℓA := by simp; ring
      rw [hsub, geodesicCoordInv_add_zpow_one hg hγA hneA (-1), zpow_neg_one]
      change hyperbolicSurfaceProj g hg
        ((⟨γA⁻¹, Subgroup.inv_mem _ hγA⟩ : hyperbolicSurfaceGroup g hg) • _) = _
      rw [hyperbolicSurfaceProj_smul]
    · push Not at hs1 hs2
      have hz : loopJoutHalf s = ⟨13 - s, 3 / 2⟩ := by
        rw [loopJoutHalf_def, ite_eq_right (by linarith), ite_eq_right (by linarith)]
      have hsc : annScale (loopJoutHalf s) = s - 10 := by
        rw [hz, annScale_def]; dsimp only
        rw [abs_of_nonneg (by linarith [hs.2] : 0 ≤ 13 - s),
          abs_of_nonneg (by linarith : 0 ≤ 3 - (13 - s)),
          show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
        rw [max_eq_left (by linarith)]; ring
      have hr : ctx.rAnn (loopJoutHalf s) = -ctx.sigma * ctx.ε * (s - 11) := by
        rw [rAnn_def, ite_eq_right hz_re_pos, hsc]; ring
      have hu : (3 - |(loopJoutHalf s).re|) / annScale (loopJoutHalf s) = 1 := by
        rw [hsc, hz]; dsimp only
        rw [abs_of_nonneg (by linarith [hs.2] : 0 ≤ 13 - s), show 3 - (13 - s) = s - 10 by ring,
          div_self (by linarith)]
      have hv : (loopJoutHalf s).im / annScale (loopJoutHalf s) = (3 / 2) / (s - 10) := by
        rw [hsc, hz]
      have hv_lt : |(3 / 2) / (s - 10)| < 1 := by
        rw [abs_div, abs_of_pos (by linarith : 0 < s - 10),
          show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
        exact (div_lt_one (by linarith)).mpr (by linarith)
      rw [hr, hu, hv, sALoop_def, ite_eq_left ⟨rfl, hv_lt⟩]
      set val := ctx.sA (-ctx.sigma * ctx.ε * (s - 11))
        (-ctx.sigma * ctx.δ * ((3 / 2) / (s - 10)))
      have hsub : val - ctx.ℓA = val + ((-1 : ℤ) : ℝ) * ctx.ℓA := by simp; ring
      rw [hsub, geodesicCoordInv_add_zpow_one hg hγA hneA (-1), zpow_neg_one]
      change hyperbolicSurfaceProj g hg
        ((⟨γA⁻¹, Subgroup.inv_mem _ hγA⟩ : hyperbolicSurfaceGroup g hg) • _) = _
      rw [hyperbolicSurfaceProj_smul]
  · push Not at h1 h2
    rw [loopJout_def, ite_eq_right (not_le.mpr h2), loopJoutHalf_def, ite_eq_left (by linarith),
      psi_def, ite_eq_left (by simp only [neg_re]; exact abs_le.mpr ⟨by linarith, by linarith⟩),
      hyperbolicSurfaceProj_smul g hg (gB * ⟨γA, hγA⟩⁻¹)]
    change hyperbolicSurfaceProj g hg ((⟨δ₀, ctx.hδ₀⟩ : hyperbolicSurfaceGroup g hg) • _) = _
    rw [hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩]
    have hsub : ctx.sBBridge (13 - 24 * t) (3 / 2) - ctx.ℓB =
        ctx.sBBridge (13 - 24 * t) (3 / 2) + ((-1 : ℤ) : ℝ) * ctx.ℓB := by simp; ring
    rw [hsub, geodesicCoordInv_add_zpow_one hg hγB hneB (-1), zpow_neg_one]
    change hyperbolicSurfaceProj g hg
      ((⟨γB⁻¹, Subgroup.inv_mem _ hγB⟩ : hyperbolicSurfaceGroup g hg) • _) = _
    rw [hyperbolicSurfaceProj_smul]
    congr 2; exact Prod.ext (by simp; congr 1 <;> ring) (by dsimp [ρ₀]; ring)
  · push Not at h1 h2 h3
    set s := 24 * t - 12
    have hs : 2 < s ∧ s ≤ 12 := ⟨by linarith, by linarith [ht.2]⟩
    have hz_eq : loopJout t = -loopJoutHalf s := by
      rw [loopJout_def, ite_eq_right (not_le.mpr h2)]
    have hz_re_ge : 1 ≤ |(-loopJoutHalf s).re| := by
      rw [neg_re, abs_neg, loopJoutHalf_def]; split_ifs <;> dsimp only <;>
        rw [abs_of_nonneg (by linarith)] <;> linarith
    have hz_re_le : (-loopJoutHalf s).re ≤ 0 := by
      rw [neg_re, loopJoutHalf_def]; split_ifs <;> dsimp only <;> linarith
    rw [hz_eq, ctx.psi_eq_ann_of_abs_re_ge_one (hz_eq ▸ hJ_mem) hz_re_ge,
      hyperbolicSurfaceProj_smul g hg (gB * ⟨γA, hγA⟩⁻¹ * gB⁻¹), outerLiftL]
    split_ifs with hs1 hs2
    · have hz : -loopJoutHalf s = ⟨1 - s, 3 / 2⟩ := by
        rw [loopJoutHalf_def, ite_eq_left (by linarith)]
        exact Complex.ext (by dsimp; ring) (by dsimp; ring)
      have hsc : annScale (-loopJoutHalf s) = 4 - s := by
        rw [hz, annScale_def]; dsimp only
        rw [abs_of_nonpos (by linarith [hs.1] : 1 - s ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ 3 - -(1 - s)),
          show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
        rw [max_eq_left (by linarith)]; ring
      have hr : ctx.rAnn (-loopJoutHalf s) = ctx.sigma * ctx.ε * (3 - s) := by
        rw [rAnn_def, ite_eq_left hz_re_le, hsc]; ring
      have hu : (3 - |(-loopJoutHalf s).re|) / annScale (-loopJoutHalf s) = 1 := by
        rw [hsc, hz]; dsimp only
        rw [abs_of_nonpos (by linarith [hs.1] : 1 - s ≤ 0), show 3 - -(1 - s) = 4 - s by ring,
          div_self (by linarith)]
      have hv : (-loopJoutHalf s).im / annScale (-loopJoutHalf s) = (3 / 2) / (4 - s) := by
        rw [hsc, hz]
      rw [hr, hu, hv, sALoop_def]
      by_cases hlt : s < 5 / 2
      · have hv_lt : |(3 / 2) / (4 - s)| < 1 := by
          rw [abs_div, abs_of_pos (by linarith : 0 < 4 - s),
            show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
          exact (div_lt_one (by linarith)).mpr (by linarith)
        rw [ite_eq_left ⟨rfl, hv_lt⟩]
      · have hs_eq : s = 5 / 2 := le_antisymm hs1 (not_lt.mp hlt)
        rw [hs_eq]
        have hv1 : (3 / 2 : ℝ) / (4 - 5 / 2) = 1 := by norm_num
        rw [hv1, ite_eq_right (by norm_num), squareParam_def, ite_eq_left (by norm_num),
          show (2 - (1 : ℝ) - 1) / 6 = 0 by norm_num, sub_zero, one_mul, zero_mul, add_zero,
          mul_one]
    · push Not at hs1
      have hsc : annScale (-loopJoutHalf s) = 3 / 2 := by
        rw [annScale_neg, annScale_def, loopJoutHalf_def]
        split_ifs <;> dsimp only
        · rw [abs_of_nonneg (by linarith : 0 ≤ s - 1), show |-(3 : ℝ) / 2| = 3 / 2 by norm_num]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [show |(9 : ℝ) / 2| = 9 / 2 by norm_num,
            show abs ((3 : ℝ) - 9 / 2) = 3 / 2 by norm_num]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [abs_of_nonneg (by linarith : 0 ≤ 13 - s), show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hr : ctx.rAnn (-loopJoutHalf s) = ctx.sigma * ctx.ε / 2 := by
        rw [rAnn_def, ite_eq_left hz_re_le, hsc]; ring
      have hnot : ¬ ((3 - |(-loopJoutHalf s).re|) / annScale (-loopJoutHalf s) = 1 ∧
          |(-loopJoutHalf s).im / annScale (-loopJoutHalf s)| < 1) := by
        rw [hsc, neg_re, abs_neg, neg_im, loopJoutHalf_def]
        split_ifs <;> dsimp only <;> intro ⟨hu, hv⟩
        · rw [show |-(-(3 : ℝ) / 2) / (3 / 2)| = 1 by norm_num] at hv; exact lt_irrefl 1 hv
        · rw [show (3 - |(9 : ℝ) / 2|) / (3 / 2) = -1 by norm_num] at hu; norm_num at hu
        · rw [show |-(3 / 2 : ℝ) / (3 / 2)| = 1 by norm_num] at hv; exact lt_irrefl 1 hv
      have hsq : squareParam ((3 - |(-loopJoutHalf s).re|) / annScale (-loopJoutHalf s))
          ((-loopJoutHalf s).im / annScale (-loopJoutHalf s)) = (2 * s - 5) / 18 := by
        rw [hsc, squareParam_def, neg_re, abs_neg, neg_im, loopJoutHalf_def]
        split_ifs <;> dsimp only at *
        · rw [abs_of_nonneg (by linarith)]; ring
        · linarith
        · rw [show |(9 : ℝ) / 2| = 9 / 2 by norm_num]; ring
        · rw [show |(9 : ℝ) / 2| = 9 / 2 by norm_num]; ring
        · linarith
        · rw [abs_of_nonneg (by linarith)]; ring
      rw [hr, sALoop_def, ite_eq_right hnot, hsq]
    · push Not at hs1 hs2
      have hz : -loopJoutHalf s = ⟨s - 13, -3 / 2⟩ := by
        rw [loopJoutHalf_def, ite_eq_right (by linarith), ite_eq_right (by linarith)]
        exact Complex.ext (by dsimp; ring) (by dsimp; ring)
      have hsc : annScale (-loopJoutHalf s) = s - 10 := by
        rw [hz, annScale_def]; dsimp only
        rw [abs_of_nonpos (by linarith [hs.2] : s - 13 ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ 3 - -(s - 13)),
          show |-(3 : ℝ) / 2| = 3 / 2 by norm_num]
        rw [max_eq_left (by linarith)]; ring
      have hr : ctx.rAnn (-loopJoutHalf s) = ctx.sigma * ctx.ε * (s - 11) := by
        rw [rAnn_def, ite_eq_left hz_re_le, hsc]; ring
      have hu : (3 - |(-loopJoutHalf s).re|) / annScale (-loopJoutHalf s) = 1 := by
        rw [hsc, hz]; dsimp only
        rw [abs_of_nonpos (by linarith [hs.2] : s - 13 ≤ 0), show 3 - -(s - 13) = s - 10 by ring,
          div_self (by linarith)]
      have hv : (-loopJoutHalf s).im / annScale (-loopJoutHalf s) = -(3 / 2) / (s - 10) := by
        rw [hsc, hz]; dsimp only; ring
      have hv_lt : |-(3 / 2) / (s - 10)| < 1 := by
        rw [abs_div, abs_of_pos (by linarith : 0 < s - 10),
          show |-(3 / 2 : ℝ)| = 3 / 2 by norm_num]
        exact (div_lt_one (by linarith)).mpr (by linarith)
      rw [hr, hu, hv, sALoop_def, ite_eq_left ⟨rfl, hv_lt⟩]
      set val := ctx.sA (ctx.sigma * ctx.ε * (s - 11))
        (-ctx.sigma * ctx.δ * (-(3 / 2) / (s - 10)))
      have hadd : val + ctx.ℓA = val + ((1 : ℤ) : ℝ) * ctx.ℓA := by simp
      rw [hadd, geodesicCoordInv_add_zpow_one hg hγA hneA 1, zpow_one]
      change hyperbolicSurfaceProj g hg ((⟨γA, hγA⟩ : hyperbolicSurfaceGroup g hg) • _) = _
      rw [hyperbolicSurfaceProj_smul]

private lemma exists_outer_boundary_curve :
    let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
    let γ : hyperbolicSurfaceGroup g hg := gB * ⟨γA, hγA⟩⁻¹ * gB⁻¹ * ⟨γA, hγA⟩
    ∃ (c : C(ℝ, ℍ)) (f : C(Circle, HyperbolicSurface g hg)),
      Function.Injective f ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c (t + 1) = γ • c t) ∧
      Set.range f = ctx.psi '' rectBoundary 0 (9 / 2) (3 / 2) := by
  intro gB γ
  have hc₀_inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t →
      hyperbolicSurfaceProj g hg (ctx.outerLift s) =
        hyperbolicSurfaceProj g hg (ctx.outerLift t) → s = 0 ∧ t = 1 := by
    intro s hs t ht hlt hp
    rw [ctx.proj_outerLift hs, ctx.proj_outerLift ht] at hp
    exact loopJout_inj_Icc hs ht hlt
      (ctx.injOn_psi (rectBoundary_outer_subset_modelOne (image_loopJout_Icc ▸ ⟨s, hs, rfl⟩))
        (rectBoundary_outer_subset_modelOne (image_loopJout_Icc ▸ ⟨t, ht, rfl⟩)) hp)
  obtain ⟨c, f, hfinj, hproj, hper, hrng⟩ := equivariantLift_of_unitPath_one hg
    ctx.continuousOn_outerLift ctx.outerLift_end hc₀_inj
  refine ⟨c, f, hfinj, hproj, hper, ?_⟩
  rw [hrng, ← image_loopJout_Icc]
  ext x; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨loopJout t, ⟨t, ht, rfl⟩, (ctx.proj_outerLift ht).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨ctx.outerLift t, ⟨t, ht, rfl⟩, ctx.proj_outerLift ht⟩

end OneCrossRibbon

/-! ### Section 2: Construction of `OneCrossRibbon` and Main Ribbon Theorems -/

private lemma exists_oneCrossRibbon {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1) (hprimA : IsPrimitiveHyp g hg γA)
    (hdisjA : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA ∨
        Disjoint (η • hyperbolicAxis g hg γA hγA hneA) (hyperbolicAxis g hg γA hγA hneA))
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1) (hprimB : IsPrimitiveHyp g hg γB)
    (hdisjB : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γB hγB hneB = hyperbolicAxis g hg γB hγB hneB ∨
        Disjoint (η • hyperbolicAxis g hg γB hγB hneB) (hyperbolicAxis g hg γB hγB hneB))
    {U_avoid : Set (HyperbolicSurface g hg)} (hU_open : IsOpen U_avoid)
    (hAB_sub : closedGeodesicSet hg γA hγA hneA ∪ closedGeodesicSet hg γB hγB hneB ⊆ U_avoid)
    {δ₀ : PSL(2, ℝ)} (hδ₀ : δ₀ ∈ hyperbolicSurfaceGroup g hg)
    (hne₀ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₀ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty)
    (hcover : closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ⊆
      {hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
        (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB) hne₀ hint₀ (0, 0))}) :
    Nonempty (OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) := by
  have hcov : closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ⊆
      ⋃ _ : Unit, Set.singleton (hyperbolicSurfaceProj g hg (crossCoordsHomeo
        (hyperbolicAxisFrame g hg γA hγA hneA)
        (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB) hne₀ hint₀ (0, 0))) := by
    rw [iUnion_const]; exact hcover
  obtain ⟨ε₀, hε₀, δ₁, hδ₁, hembA, hembB, hUA, hUB, hosc, hinter⟩ :=
    exists_collar_crossing_boxes hg hγA hneA hprimA hdisjA hγB hneB hprimB hdisjB
      (ι := Unit) (fun _ ↦ δ₀) (fun _ ↦ hδ₀) (fun _ ↦ hne₀) (fun _ ↦ hint₀) hcov hU_open hAB_sub
      (div_pos (hyperbolicTranslationLength_pos g hg γA hγA hneA) (by norm_num : (0 : ℝ) < 4))
      (div_pos (hyperbolicTranslationLength_pos g hg γB hγB hneB) (by norm_num : (0 : ℝ) < 4))
  by_cases hsgn : crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB)
  · exact ⟨⟨hδ₀, true, by simpa using hsgn, ε₀, δ₁, hε₀, hδ₁, hembA, hembB, hUA, hUB,
      fun p hp1 hp2 ↦ hosc () p hp1 hp2, by simpa only [iUnion_const] using hinter⟩⟩
  · exact ⟨⟨hδ₀, false, by simpa using hsgn, ε₀, δ₁, hε₀, hδ₁, hembA, hembB, hUA, hUB,
      fun p hp1 hp2 ↦ hosc () p hp1 hp2, by simpa only [iUnion_const] using hinter⟩⟩

/-- Raw tubular ribbon theorem for two once-intersecting simple closed geodesics `A, B` on
`HyperbolicSurface g hg` (`g ≥ 2`): produces a single nontrivial commutator deck element `γ ≠ 1`
independent of any open avoiding neighborhood `U_avoid ⊇ A ∪ B`, together with an open ribbon
`R_open ⊆ U_avoid`, a connected open inner sub-ribbon `N ⊇ A ∪ B` with `frontier N = Set.range f`,
an outer collar `O`, an injective boundary curve `f` with `γ`-equivariant hyperbolic lift `c`, and
classification of every essential simple closed curve in `R_open \ A` up to ambient isotopy. -/
theorem exists_ribbon_inter_eq_one_raw {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1) (hprimA : IsPrimitiveHyp g hg γA)
    (hdisjA : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA ∨
        Disjoint (η • hyperbolicAxis g hg γA hγA hneA) (hyperbolicAxis g hg γA hγA hneA))
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1) (hprimB : IsPrimitiveHyp g hg γB)
    (hdisjB : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γB hγB hneB = hyperbolicAxis g hg γB hγB hneB ∨
        Disjoint (η • hyperbolicAxis g hg γB hγB hneB) (hyperbolicAxis g hg γB hγB hneB))
    {δ₀ : PSL(2, ℝ)} (hδ₀ : δ₀ ∈ hyperbolicSurfaceGroup g hg)
    (hne₀ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₀ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty)
    (hcover : closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ⊆
      {hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
        (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB) hne₀ hint₀ (0, 0))}) :
    let A := closedGeodesicSet hg γA hγA hneA
    let B := closedGeodesicSet hg γB hγB hneB
    ∃ (γ : hyperbolicSurfaceGroup g hg), (γ : PSL(2, ℝ)) ≠ 1 ∧
      ∀ {U_avoid : Set (HyperbolicSurface g hg)}, IsOpen U_avoid → A ∪ B ⊆ U_avoid →
        ∃ (R_open N : Set (HyperbolicSurface g hg))
          (f : C(Circle, HyperbolicSurface g hg)) (c : C(ℝ, ℍ)) (O : Set (HyperbolicSurface g hg)),
          IsOpen R_open ∧ R_open ⊆ U_avoid ∧ IsOpen N ∧ IsConnected N ∧ A ∪ B ⊆ N ∧ N ⊆ R_open ∧
          Function.Injective f ∧
          (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) ∧
          (∀ t : ℝ, c (t + 1) = γ • c t) ∧
          Set.range f ⊆ R_open ∧ Disjoint (Set.range f) (A ∪ B) ∧ frontier N = Set.range f ∧
          IsOpen O ∧ IsConnected O ∧ O ⊆ R_open ∧ Disjoint O N ∧ Disjoint O (Set.range f) ∧
          R_open = N ∪ Set.range f ∪ O ∧
          (∀ D : Set (HyperbolicSurface g hg), IsEssentialSimpleClosedCurve D → D ⊆ R_open \ A →
            IsAmbientlyIsotopicSet D A ∨ IsAmbientlyIsotopicSet D (Set.range f)) := by
  intro A B
  let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, hδ₀⟩⁻¹
  let γ : hyperbolicSurfaceGroup g hg := gB * ⟨γA, hγA⟩⁻¹ * gB⁻¹ * ⟨γA, hγA⟩
  have hgB_ne : (gB : PSL(2, ℝ)) ≠ 1 := fun h ↦ hneB <| by
    have h1 : δ₀ * γB * δ₀⁻¹ = 1 := h
    have h2 : γB = δ₀⁻¹ * (δ₀ * γB * δ₀⁻¹) * δ₀ := by group
    rw [h2, h1]; group
  have hγA_inv_ne : γA⁻¹ ≠ 1 := inv_ne_one.mpr hneA
  have hγA_inv_mem : γA⁻¹ ∈ hyperbolicSurfaceGroup g hg := Subgroup.inv_mem _ hγA
  have hsmul_rng : δ₀ • hyperbolicAxis g hg γB hγB hneB =
      Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB)) := by
    ext w; constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (smul_geodesicLine δ₀ _ t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨geodesicLine (hyperbolicAxisFrame g hg γB hγB hneB) t, ⟨t, rfl⟩,
        smul_geodesicLine δ₀ _ t⟩
  have hax_gB : hyperbolicAxis g hg (gB : PSL(2, ℝ)) gB.2 hgB_ne =
      Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB)) :=
    (hyperbolicAxis_eq_of_smul_eq hg gB.2 hgB_ne (by
      rw [← hsmul_rng, ← mul_smul]
      change (δ₀ * γB * δ₀⁻¹ * δ₀) • hyperbolicAxis g hg γB hγB hneB = _
      rw [show δ₀ * γB * δ₀⁻¹ * δ₀ = δ₀ * γB by group, mul_smul, smul_hyperbolicAxis_self])).symm
  have hax_Ainv : hyperbolicAxis g hg γA⁻¹ hγA_inv_mem hγA_inv_ne =
      Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) :=
    (hyperbolicAxis_eq_of_smul_eq hg hγA_inv_mem hγA_inv_ne (by
      have h2 := congrArg (fun S ↦ γA⁻¹ • S) (smul_hyperbolicAxis_self g hg γA hγA hneA)
      rw [inv_smul_smul] at h2; exact h2.symm)).symm
  have hγ_ne : (γ : PSL(2, ℝ)) ≠ 1 := by
    have hcomm := commutator_ne_one_of_distinct_axes hg gB.2 hgB_ne hγA_inv_mem hγA_inv_ne
      (by rw [hax_gB, hax_Ainv]; exact hne₀.symm)
    rw [inv_inv] at hcomm; exact hcomm
  refine ⟨γ, hγ_ne, fun {U_avoid} hU_open hAB_sub ↦ ?_⟩
  obtain ⟨ctx⟩ := exists_oneCrossRibbon hg hγA hneA hprimA hdisjA hγB hneB hprimB hdisjB
    hU_open hAB_sub hδ₀ hne₀ hint₀ hcover
  obtain ⟨c, f, hfinj, hproj, hper, hrng_eq⟩ := ctx.exists_outer_boundary_curve
  let R_open : Set (HyperbolicSurface g hg) :=
    geodesicCollarSet hg hγA hneA ctx.ε ∪ geodesicCollarSet hg hγB hneB ctx.δ
  let N : Set (HyperbolicSurface g hg) := A ∪ ctx.psi '' rectModelOneInner
  let O : Set (HyperbolicSurface g hg) := ctx.psi '' rectModelOneOuter
  have hR_open : IsOpen R_open :=
    ((isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp
        (geodesicCoordsHomeo ctx.hA).continuous)) continuous_const)).union
    ((isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp
        (geodesicCoordsHomeo ctx.hB).continuous)) continuous_const))
  have hR_sub_U : R_open ⊆ U_avoid := by
    rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ctx.hUA ⟨w, by change |geodesicCoordR ctx.hA w| < 2 * ctx.ε
                           have h : |geodesicCoordR ctx.hA w| < ctx.ε := hw; linarith [ctx.hε], rfl⟩
    · exact ctx.hUB ⟨w, by change |geodesicCoordR ctx.hB w| < 2 * ctx.δ
                           have h : |geodesicCoordR ctx.hB w| < ctx.δ := hw; linarith [ctx.hδ], rfl⟩
  have hcol_q_sub : ∀ {r : ℝ}, r ≤ ctx.ε / 4 →
      annularCoverProj hg γA hγA hneA ''
        ((annularCoverHomeo hg γA hγA hneA) ⁻¹' (Set.univ ×ˢ Icc (-r) r)) ⊆ N := by
    intro r hr; rintro _ ⟨q, hq, rfl⟩
    obtain ⟨w, hw⟩ := Quotient.exists_rep q
    change annularCoverQuot hg γA hγA hneA w = q at hw; subst hw
    have hwr : |geodesicCoordR ctx.hA w| ≤ r := by
      have h := hq.2; rw [annularCoverHomeo_apply_geodesicCoord] at h; exact abs_le.mpr h
    by_cases h0 : geodesicCoordR ctx.hA w = 0
    · left; dsimp only [A]; rw [annularCoverProj_quot, closedGeodesicSet_eq_image_hyperbolicAxis]
      exact ⟨w, (mem_range_geodesicLine_iff ctx.hA w).mpr h0, rfl⟩
    · have hx_img : hyperbolicSurfaceProj g hg w ∈ ctx.psi '' rectModelOne := by
        rw [ctx.image_psi_eq]
        refine ⟨Or.inl ⟨w, by change |geodesicCoordR ctx.hA w| < ctx.ε; linarith [ctx.hε], rfl⟩,
          fun hA ↦ h0 ?_⟩
        rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hA
        obtain ⟨v, hv, hpv⟩ := hA
        have hvr := (mem_range_geodesicLine_iff ctx.hA v).mp hv
        have hreq := (ctx.eq_of_proj_collarA (by linarith [ctx.hε])
          (by rw [hvr, abs_zero]; linarith [ctx.hε]) hpv.symm).1
        rwa [hvr] at hreq
      obtain ⟨z, hz, hzx⟩ := hx_img
      have hre1 : 1 ≤ |z.re| := by
        by_contra hlt; push Not at hlt
        rw [ctx.psi_def, ite_eq_left hlt.le] at hzx
        have h0z := mem_rectOpen_one.mp hz.1; simp only [zero_re, zero_im, sub_zero] at h0z
        have hρ : |-ctx.sigma * (ctx.δ / 2) * z.im| < ctx.δ := by
          rw [abs_mul, abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_of_pos (half_pos ctx.hδ)]
          nlinarith [ctx.hδ, h0z.2]
        have hsp := ctx.sB_bridge_nonempty
          (by linarith [ctx.hδ] : |-ctx.sigma * (ctx.δ / 2) * z.im| ≤ 2 * ctx.δ)
        have hxz := abs_lt.mp hlt
        have hbr : ctx.sB (ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * z.im) <
            ctx.sBBridge z.re z.im ∧ ctx.sBBridge z.re z.im <
              ctx.sB (-ctx.sigma * ctx.ε) (-ctx.sigma * (ctx.δ / 2) * z.im) + ctx.ℓB := by
          rw [ctx.sBBridge_def]; exact ⟨by nlinarith, by nlinarith⟩
        linarith [ctx.bridge_strict_collarA hρ hbr (by linarith [ctx.hε]) hzx, ctx.hε]
      rw [ctx.psi_eq_ann_of_abs_re_ge_one hz hre1] at hzx
      have hrb := ctx.rAnn_abs_bounds hz hre1
      have hreq := (ctx.eq_of_proj_collarA
        (by rw [geodesicCoordR_geodesicCoordInv]; linarith [hrb.2, ctx.hε])
        (by linarith [ctx.hε]) hzx).1
      rw [geodesicCoordR_geodesicCoordInv] at hreq; dsimp only at hreq
      have hsc_le : annScale z ≤ 5 / 4 := by
        have habs : |geodesicCoordR ctx.hA w| = ctx.ε * (annScale z - 1) := by
          rw [← hreq, ctx.rAnn_def, abs_mul, abs_mul, abs_of_pos ctx.hε,
            abs_of_pos (sub_pos.mpr (annScale_gt_one_of_mem hz))]
          split_ifs <;> simp [ctx.abs_sigma]
        rw [habs] at hwr; nlinarith [ctx.hε]
      rw [annScale_def] at hsc_le
      have hre_bd := abs_le.mp ((le_max_left _ _).trans hsc_le)
      have him_bd := (le_max_right _ _).trans hsc_le
      right; rw [annularCoverProj_quot]
      refine ⟨z, by rw [rectModelOneInner_def]
                    exact ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
                              exact ⟨by linarith, by linarith⟩, hz.2⟩,
        by rw [ctx.psi_eq_ann_of_abs_re_ge_one hz hre1]; exact hzx⟩
  have hU_q_sub : geodesicCollarSet hg hγA hneA (ctx.ε / 4) ⊆ N := by
    rintro _ ⟨w, hw, rfl⟩; have hwl : |geodesicCoordR ctx.hA w| < ctx.ε / 4 := hw
    exact hcol_q_sub le_rfl ⟨annularCoverQuot hg γA hγA hneA w,
      ⟨trivial, by rw [annularCoverHomeo_apply_geodesicCoord]; exact abs_le.mp hwl.le⟩, rfl⟩
  have hN_eq_open : N = geodesicCollarSet hg hγA hneA (ctx.ε / 4) ∪
      ctx.psi '' rectModelOneInner := by
    refine Subset.antisymm (fun x hx ↦ hx.elim (fun hxA ↦ Or.inl ?_) Or.inr)
      (fun x hx ↦ hx.elim (fun h ↦ hU_q_sub h) Or.inr)
    dsimp only [A] at hxA; rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxA
    obtain ⟨w, hw, rfl⟩ := hxA
    exact ⟨w, by change |geodesicCoordR ctx.hA w| < ctx.ε / 4
                 rw [(mem_range_geodesicLine_iff ctx.hA w).mp hw, abs_zero]; linarith [ctx.hε], rfl⟩
  have hpsi_open_of : ∀ {W : Set ℂ}, IsOpen W → W ⊆ rectModelOne → IsOpen (ctx.psi '' W) := by
    intro W hW hWsub
    have heq : ctx.psi '' W = (rectModelOne.domRestrict ctx.psi) '' ((↑) ⁻¹' W) := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hWsub hz⟩, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.1, hz, rfl⟩
    rw [heq]; exact ctx.isOpenEmbedding_psi.isOpenMap _ (hW.preimage continuous_subtype_val)
  have hN_open : IsOpen N := by
    rw [hN_eq_open]
    exact ((isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp
        (geodesicCoordsHomeo ctx.hA).continuous)) continuous_const)).union
      (hpsi_open_of isOpen_rectModelOneInner rectModelOneInner_subset)
  have hN_conn : IsConnected N := by
    rw [hN_eq_open]
    have hU_conn : IsConnected (geodesicCollarSet hg hγA hneA (ctx.ε / 4)) := by
      have heq : geodesicCollarSet hg hγA hneA (ctx.ε / 4) =
          (fun p : Circle × ℝ ↦ annularCoverProj hg γA hγA hneA
            ((annularCoverHomeo hg γA hγA hneA).symm p)) ''
            (Set.univ ×ˢ Set.Ioo (-(ctx.ε / 4)) (ctx.ε / 4)) := by
        ext x; constructor
        · rintro ⟨w, hw, rfl⟩; have hwl : |geodesicCoordR ctx.hA w| < ctx.ε / 4 := hw
          refine ⟨annularCoverHomeo hg γA hγA hneA (annularCoverQuot hg γA hγA hneA w),
            ⟨trivial, by rw [annularCoverHomeo_apply_geodesicCoord]; exact abs_lt.mp hwl⟩,
            by dsimp only; rw [Homeomorph.symm_apply_apply]; rfl⟩
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨w, hw⟩ := Quotient.exists_rep ((annularCoverHomeo hg γA hγA hneA).symm p)
          change annularCoverQuot hg γA hγA hneA w = _ at hw
          refine ⟨w, ?_, by dsimp only; rw [← hw]; rfl⟩
          have h1 : annularCoverHomeo hg γA hγA hneA (annularCoverQuot hg γA hγA hneA w) = p := by
            rw [hw, Homeomorph.apply_symm_apply]
          have h2 := congrArg Prod.snd h1; rw [annularCoverHomeo_apply_geodesicCoord] at h2
          change |geodesicCoordR ctx.hA w| < ctx.ε / 4; dsimp only at h2; rw [h2]
          exact abs_lt.mpr hp.2
      rw [heq]
      exact (isConnected_univ.prod (isConnected_Ioo (by linarith [ctx.hε]))).image _
        ((isCoveringMap_annularCoverProj hg hγA hneA).continuous.comp
          (annularCoverHomeo hg γA hγA hneA).symm.continuous).continuousOn
    have hI_conn : IsConnected (ctx.psi '' rectModelOneInner) :=
      isConnected_rectModelOneInner.image _ (ctx.continuousOn_psi.mono rectModelOneInner_subset)
    let z₀ : ℂ := ⟨-3, 9 / 8⟩
    have hz₀_in : z₀ ∈ rectModelOneInner := by
      rw [rectModelOneInner_def]
      refine ⟨by rw [mem_rectOpen_one]; norm_num [z₀], fun h ↦ ?_⟩
      rcases h with h1 | h1 <;> rw [mem_rectClosed_one] at h1 <;> norm_num [z₀] at h1
    have hz₀_U : ctx.psi z₀ ∈ geodesicCollarSet hg hγA hneA (ctx.ε / 4) := by
      have hsc : annScale z₀ = 9 / 8 := by rw [annScale_def]; norm_num [z₀]
      rw [ctx.psi_eq_ann_of_abs_re_ge_one (rectModelOneInner_subset hz₀_in) (by norm_num [z₀])]
      refine ⟨geodesicCoordInv ctx.hA _, ?_, rfl⟩
      change |geodesicCoordR ctx.hA _| < ctx.ε / 4
      rw [geodesicCoordR_geodesicCoordInv, ctx.rAnn_def, hsc, ite_eq_left (by norm_num [z₀]),
        abs_mul, abs_mul, ctx.abs_sigma, one_mul, abs_of_pos ctx.hε,
        abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8 - 1)]
      linarith [ctx.hε]
    exact ⟨hU_conn.1.mono Set.subset_union_left,
      hU_conn.2.union' ⟨ctx.psi z₀, hz₀_U, ⟨z₀, hz₀_in, rfl⟩⟩ hI_conn.2⟩
  have hAB_N : A ∪ B ⊆ N := by
    rintro x (hxA | hxB)
    · exact Or.inl hxA
    · by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · have hxR : x ∈ R_open \ A := ⟨Or.inr (by
          dsimp only [B] at hxB; rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxB
          obtain ⟨w, hw, rfl⟩ := hxB
          exact ⟨w, by change |geodesicCoordR ctx.hB w| < ctx.δ
                       rw [(mem_range_geodesicLine_iff ctx.hB w).mp hw, abs_zero]
                       exact ctx.hδ, rfl⟩), hxA⟩
        rw [← ctx.image_psi_eq] at hxR
        obtain ⟨z, hz, rfl⟩ := hxR
        have hzb := ctx.psi_mem_B_imp hz hxB
        refine Or.inr ⟨z, ?_, rfl⟩
        rw [rectModelOneInner_def]
        exact ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
                  exact ⟨by linarith [hzb.1], by rw [hzb.2, abs_zero]; norm_num⟩, hz.2⟩
  have hN_sub_R : N ⊆ R_open := by
    rintro x (hxA | ⟨z, hz, rfl⟩)
    · left; dsimp only [A] at hxA; rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxA
      obtain ⟨w, hw, rfl⟩ := hxA
      exact ⟨w, by change |geodesicCoordR ctx.hA w| < ctx.ε
                   rw [(mem_range_geodesicLine_iff ctx.hA w).mp hw, abs_zero]; exact ctx.hε, rfl⟩
    · exact (ctx.image_psi_eq ▸ ⟨z, rectModelOneInner_subset hz, rfl⟩ : ctx.psi z ∈ R_open \ A).1
  have hf_sub_R : Set.range f ⊆ R_open := by
    rw [hrng_eq]; rintro _ ⟨z, hz, rfl⟩
    exact (ctx.image_psi_eq ▸ ⟨z, rectBoundary_outer_subset_modelOne hz, rfl⟩ :
      ctx.psi z ∈ R_open \ A).1
  have hf_disj_AB : Disjoint (Set.range f) (A ∪ B) := by
    rw [hrng_eq, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (hxA | hxB)
    · exact (ctx.image_psi_eq ▸ ⟨z, rectBoundary_outer_subset_modelOne hz, rfl⟩ :
        ctx.psi z ∈ R_open \ A).2 hxA
    · have hzb := ctx.psi_mem_B_imp (rectBoundary_outer_subset_modelOne hz) hxB
      have hm := mem_rectBoundary_one.mp hz
      simp only [zero_re, zero_im, sub_zero, hzb.2, abs_zero, zero_div] at hm
      rw [max_eq_left (div_nonneg (abs_nonneg _) (by norm_num))] at hm
      have hre : |z.re| = 9 / 2 := (div_eq_one_iff_eq (by norm_num : (9 : ℝ) / 2 ≠ 0)).mp hm
      linarith [hzb.1]
  have hdisj_plane : ∀ {U₁ U₂ : Set ℂ}, U₁ ⊆ rectModelOne → U₂ ⊆ rectModelOne → Disjoint U₁ U₂ →
      Disjoint (ctx.psi '' U₁) (ctx.psi '' U₂) := fun h1 h2 h12 ↦
    Set.disjoint_left.mpr fun _ ⟨z₁, hz₁, heq⟩ ⟨z₂, hz₂, heq2⟩ ↦
      Set.disjoint_left.mp h12 hz₁
        ((ctx.injOn_psi (h1 hz₁) (h2 hz₂) (heq.trans heq2.symm)) ▸ hz₂)
  have hf_disj_N : Disjoint (Set.range f) N := by
    rw [hrng_eq, Set.disjoint_left]
    rintro x ⟨z, hz, rfl⟩ (hxA | hxI)
    · exact (ctx.image_psi_eq ▸ ⟨z, rectBoundary_outer_subset_modelOne hz, rfl⟩ :
        ctx.psi z ∈ R_open \ A).2 hxA
    · exact Set.disjoint_left.mp (hdisj_plane rectBoundary_outer_subset_modelOne
        rectModelOneInner_subset (Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
          rw [rectModelOneInner_def] at hw2
          have hm := mem_rectBoundary_one.mp hw1; have ho := mem_rectOpen_one.mp hw2.1
          simp only [zero_re, zero_im, sub_zero] at hm ho
          have h1 : |w.re| / (9 / 2) < 1 := (div_lt_one (by norm_num)).mpr ho.1
          have h2 : |w.im| / (3 / 2) < 1 := (div_lt_one (by norm_num)).mpr ho.2
          linarith [max_lt h1 h2])) ⟨z, hz, rfl⟩ hxI
  have hfront : frontier N = Set.range f := by
    have hNf_closed : IsClosed (N ∪ Set.range f) := by
      let K₀ : Set (HyperbolicSurface g hg) := annularCoverProj hg γA hγA hneA ''
        ((annularCoverHomeo hg γA hγA hneA) ⁻¹' (Set.univ ×ˢ Icc (-(ctx.ε / 4)) (ctx.ε / 4)))
      let Kc : Set ℂ := rectClosed 0 (9 / 2) (3 / 2) \
        (rectOpen (-3) (5 / 4) (5 / 4) ∪ rectOpen 3 (5 / 4) (5 / 4))
      have hKc_sub : Kc ⊆ rectModelOne := fun z ⟨hc, hnot⟩ ↦ by
        rw [mem_rectClosed_one] at hc; simp only [zero_re, zero_im, sub_zero] at hc
        refine ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
                   exact ⟨by linarith [hc.1], by linarith [hc.2]⟩, fun h ↦ hnot ?_⟩
        rcases h with h1 | h1 <;> rw [mem_rectClosed_one] at h1
        · exact Or.inl (by rw [mem_rectOpen_one]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
        · exact Or.inr (by rw [mem_rectOpen_one]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      have hKc_comp : IsCompact Kc :=
        (isCompact_rectClosed_one 0 (9 / 2) (3 / 2)).diff
          ((isOpen_rectOpen (-3) (by norm_num) (by norm_num)).union
            (isOpen_rectOpen 3 (by norm_num) (by norm_num)))
      have hK₀_comp : IsCompact K₀ := by
        have heq : K₀ = (fun p : Circle × ℝ ↦ annularCoverProj hg γA hγA hneA
            ((annularCoverHomeo hg γA hγA hneA).symm p)) ''
            (Set.univ ×ˢ Icc (-(ctx.ε / 4)) (ctx.ε / 4)) := by
          ext x; constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨annularCoverHomeo hg γA hγA hneA q, hq, by
              dsimp only; rw [Homeomorph.symm_apply_apply]⟩
          · rintro ⟨p, hp, rfl⟩
            exact ⟨(annularCoverHomeo hg γA hγA hneA).symm p, by
              rw [mem_preimage, Homeomorph.apply_symm_apply]; exact hp, rfl⟩
        rw [heq]
        exact (isCompact_univ.prod isCompact_Icc).image
          ((isCoveringMap_annularCoverProj hg hγA hneA).continuous.comp
            (annularCoverHomeo hg γA hγA hneA).symm.continuous)
      have heq_cl : N ∪ Set.range f = K₀ ∪ ctx.psi '' Kc := by
        rw [hrng_eq]; apply Subset.antisymm
        · rintro x ((hxA | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
          · left; dsimp only [A] at hxA; rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxA
            obtain ⟨w, hw, rfl⟩ := hxA
            refine ⟨annularCoverQuot hg γA hγA hneA w, ⟨trivial, ?_⟩, rfl⟩
            rw [annularCoverHomeo_apply_geodesicCoord, (mem_range_geodesicLine_iff ctx.hA w).mp hw]
            exact ⟨by linarith [ctx.hε], by linarith [ctx.hε]⟩
          · by_cases hhole : z ∈ rectOpen (-3) (5 / 4) (5 / 4) ∪ rectOpen 3 (5 / 4) (5 / 4)
            · left
              have hsc_lt : annScale z < 5 / 4 ∧ 7 / 4 < |z.re| := by
                rcases hhole with h1 | h1 <;> rw [mem_rectOpen_one] at h1 <;>
                  simp only [neg_re, neg_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat,
                    sub_zero] at h1 <;> have hx := abs_lt.mp h1.1
                · have hneg : z.re < 0 := by linarith
                  rw [annScale_def, abs_of_neg hneg]
                  exact ⟨max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) h1.2, by linarith⟩
                · have hpos : 0 < z.re := by linarith
                  rw [annScale_def, abs_of_pos hpos]
                  exact ⟨max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) h1.2, by linarith⟩
              rw [ctx.psi_eq_ann_of_abs_re_ge_one (rectModelOneInner_subset hz) (by linarith)]
              refine ⟨annularCoverQuot hg γA hγA hneA (geodesicCoordInv ctx.hA _), ⟨trivial, ?_⟩,
                rfl⟩
              rw [annularCoverHomeo_apply_geodesicCoord, geodesicCoordR_geodesicCoordInv]
              refine abs_le.mp ?_
              rw [ctx.rAnn_def, abs_mul, abs_mul, abs_of_pos ctx.hε,
                abs_of_pos (sub_pos.mpr (annScale_gt_one_of_mem (rectModelOneInner_subset hz)))]
              split_ifs <;> simp only [abs_neg, ctx.abs_sigma, one_mul] <;> nlinarith [ctx.hε]
            · right; refine ⟨z, ⟨?_, hhole⟩, rfl⟩
              rw [rectModelOneInner_def] at hz
              have ho := mem_rectOpen_one.mp hz.1
              exact mem_rectClosed_one.mpr ⟨ho.1.le, ho.2.le⟩
          · right; refine ⟨z, ⟨?_, fun hhole ↦ ?_⟩, rfl⟩
            · have hm := mem_rectBoundary_one.mp hz
              simp only [zero_re, zero_im, sub_zero] at hm
              rw [mem_rectClosed_one]; simp only [zero_re, zero_im, sub_zero]
              exact ⟨(div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le),
                (div_le_one (by norm_num)).mp ((le_max_right _ _).trans hm.le)⟩
            · have hm := mem_rectBoundary_one.mp hz; simp only [zero_re, zero_im, sub_zero] at hm
              rcases hhole with h1 | h1 <;> rw [mem_rectOpen_one] at h1 <;>
                simp only [neg_re, neg_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat,
                  sub_zero] at h1 <;> have hx := abs_lt.mp h1.1 <;>
                have h1' : |z.re| / (9 / 2) < 1 := (div_lt_one (by norm_num)).mpr
                  (abs_lt.mpr ⟨by linarith, by linarith⟩) <;>
                have h2' : |z.im| / (3 / 2) < 1 :=
                  (div_lt_one (by norm_num)).mpr (by linarith [h1.2]) <;>
                linarith [max_lt h1' h2']
        · rintro x (hxK₀ | ⟨z, hzKc, rfl⟩)
          · exact Or.inl (hcol_q_sub le_rfl hxK₀)
          · by_cases hbd : z ∈ rectBoundary 0 (9 / 2) (3 / 2)
            · exact Or.inr ⟨z, hbd, rfl⟩
            · left; right
              have hc := mem_rectClosed_one.mp hzKc.1; simp only [zero_re, zero_im, sub_zero] at hc
              have hm_ne : max (|z.re| / (9 / 2)) (|z.im| / (3 / 2)) ≠ 1 := fun h ↦ hbd <| by
                rw [mem_rectBoundary_one]; simp only [zero_re, zero_im, sub_zero]; exact h
              have hm_le : max (|z.re| / (9 / 2)) (|z.im| / (3 / 2)) ≤ 1 :=
                max_le ((div_le_one (by norm_num)).mpr hc.1) ((div_le_one (by norm_num)).mpr hc.2)
              have hm_lt := lt_of_le_of_ne hm_le hm_ne
              refine ⟨z, by rw [rectModelOneInner_def]
                            exact ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
                                      exact ⟨(div_lt_one (by norm_num)).mp
                                        ((le_max_left _ _).trans_lt hm_lt),
                                        (div_lt_one (by norm_num)).mp
                                        ((le_max_right _ _).trans_lt hm_lt)⟩,
                                   (hKc_sub hzKc).2⟩, rfl⟩
      rw [heq_cl]
      exact hK₀_comp.isClosed.union (hKc_comp.image_of_continuousOn
        (ctx.continuousOn_psi.mono hKc_sub)).isClosed
    apply Subset.antisymm
    · intro x hx
      rw [frontier, hN_open.interior_eq] at hx
      exact (hNf_closed.closure_subset_iff.mpr Set.subset_union_left hx.1).resolve_left hx.2
    · intro x hx
      rw [frontier, hN_open.interior_eq]
      refine ⟨?_, fun hxN ↦ Set.disjoint_left.mp hf_disj_N hx hxN⟩
      rw [hrng_eq] at hx; obtain ⟨z, hz, rfl⟩ := hx
      have hzM : z ∈ rectModelOne := rectBoundary_outer_subset_modelOne hz
      have hseq : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2)) : ℝ) • z) atTop (𝓝 z) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun n ↦ by
              dsimp only [Function.comp_apply]; rw [one_div]; push_cast; ring
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hdiv
        simpa only [sub_zero, one_smul] using h1.smul_const z
      have hclosed_holes : IsClosed (rectClosed (-3) 1 1 ∪ rectClosed 3 1 1) :=
        (isCompact_rectClosed_one (-3) 1 1).isClosed.union (isCompact_rectClosed_one 3 1 1).isClosed
      have hev : ∀ᶠ n : ℕ in atTop, ((1 - 1 / ((n : ℝ) + 2)) : ℝ) • z ∈ rectModelOneInner := by
        filter_upwards [hseq.eventually (hclosed_holes.isOpen_compl.mem_nhds hzM.2)] with n hn
        have hm := mem_rectBoundary_one.mp hz; simp only [zero_re, zero_im, sub_zero] at hm
        have hre_le : |z.re| ≤ 9 / 2 :=
          (div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le)
        have him_le : |z.im| ≤ 3 / 2 :=
          (div_le_one (by norm_num)).mp ((le_max_right _ _).trans hm.le)
        have ht_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
          have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
          linarith
        have ht_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
          have : 0 < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        rw [rectModelOneInner_def]
        refine ⟨by rw [mem_rectOpen_one]
                   simp only [zero_re, zero_im, sub_zero, Complex.real_smul, Complex.mul_re,
                     Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                     add_zero, abs_mul, abs_of_pos ht_pos]
                   exact ⟨by nlinarith, by nlinarith⟩, hn⟩
      have hcont_at : ContinuousWithinAt ctx.psi rectModelOne z := ctx.continuousOn_psi z hzM
      have hlim : Tendsto (fun n : ℕ ↦ ctx.psi (((1 - 1 / ((n : ℝ) + 2)) : ℝ) • z)) atTop
          (𝓝 (ctx.psi z)) :=
        hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (hev.mono fun n hn ↦ rectModelOneInner_subset hn))
      exact mem_closure_of_tendsto hlim (hev.mono fun n hn ↦ Or.inr ⟨_, hn, rfl⟩)
  have hO_open : IsOpen O := hpsi_open_of isOpen_rectModelOneOuter rectModelOneOuter_subset
  have hO_conn : IsConnected O :=
    isConnected_rectModelOneOuter.image _ (ctx.continuousOn_psi.mono rectModelOneOuter_subset)
  have hO_sub_R : O ⊆ R_open := by
    rintro _ ⟨z, hz, rfl⟩
    exact (ctx.image_psi_eq ▸ ⟨z, rectModelOneOuter_subset hz, rfl⟩ : ctx.psi z ∈ R_open \ A).1
  have hO_disj_N : Disjoint O N := by
    rw [Set.disjoint_left]
    rintro x ⟨z, hz, rfl⟩ (hxA | hxI)
    · exact (ctx.image_psi_eq ▸ ⟨z, rectModelOneOuter_subset hz, rfl⟩ :
        ctx.psi z ∈ R_open \ A).2 hxA
    · exact Set.disjoint_left.mp (hdisj_plane rectModelOneOuter_subset rectModelOneInner_subset
        (Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
          rw [rectModelOneOuter_def] at hw1; rw [rectModelOneInner_def] at hw2
          have ho := mem_rectOpen_one.mp hw2.1
          exact hw1.2 (mem_rectClosed_one.mpr ⟨ho.1.le, ho.2.le⟩))) ⟨z, hz, rfl⟩ hxI
  have hO_disj_f : Disjoint O (Set.range f) := by
    rw [hrng_eq]
    exact hdisj_plane rectModelOneOuter_subset rectBoundary_outer_subset_modelOne
      (Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
        rw [rectModelOneOuter_def] at hw1
        have hm := mem_rectBoundary_one.mp hw2; simp only [zero_re, zero_im, sub_zero] at hm
        exact hw1.2 (by rw [mem_rectClosed_one]; simp only [zero_re, zero_im, sub_zero]
                        exact ⟨(div_le_one (by norm_num)).mp ((le_max_left _ _).trans hm.le),
                          (div_le_one (by norm_num)).mp ((le_max_right _ _).trans hm.le)⟩))
  have hpart_S : R_open = N ∪ Set.range f ∪ O := by
    rw [hrng_eq]; apply Subset.antisymm
    · intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl (Or.inl (Or.inl hxA))
      · have hxM : x ∈ ctx.psi '' rectModelOne := by rw [ctx.image_psi_eq]; exact ⟨hx, hxA⟩
        obtain ⟨z, hz, rfl⟩ := hxM
        rw [rectModelOne_partition] at hz
        rcases hz with (hz | hz) | hz
        · exact Or.inl (Or.inl (Or.inr ⟨z, hz, rfl⟩))
        · exact Or.inl (Or.inr ⟨z, hz, rfl⟩)
        · exact Or.inr ⟨z, hz, rfl⟩
    · rintro x ((hx | hx) | hx)
      · exact hN_sub_R hx
      · exact hf_sub_R (hrng_eq ▸ hx)
      · exact hO_sub_R hx
  have hess : ∀ D : Set (HyperbolicSurface g hg), IsEssentialSimpleClosedCurve D → D ⊆ R_open \ A →
      IsAmbientlyIsotopicSet D A ∨ IsAmbientlyIsotopicSet D (Set.range f) := by
    intro D hD hD_sub
    have hhole_sub : ∀ left : Bool,
        rectBoundary (if left then (-3 : ℂ) else 3) (5 / 4) (5 / 4) ⊆ rectModelOne :=
      fun left z hz ↦ by
      have hm := mem_rectBoundary_one.mp hz
      have hle : ∀ {c₀ : ℂ}, max (|z.re - c₀.re| / (5 / 4)) (|z.im - c₀.im| / (5 / 4)) = 1 →
          |z.re - c₀.re| ≤ 5 / 4 ∧ |z.im - c₀.im| ≤ 5 / 4 ∧
            (5 / 4 ≤ |z.re - c₀.re| ∨ 5 / 4 ≤ |z.im - c₀.im|) := fun {c₀} h ↦ by
        refine ⟨(div_le_one (by norm_num)).mp ((le_max_left _ _).trans h.le),
          (div_le_one (by norm_num)).mp ((le_max_right _ _).trans h.le), ?_⟩
        rcases max_choice (|z.re - c₀.re| / (5 / 4)) (|z.im - c₀.im| / (5 / 4)) with h' | h'
        · left; rw [h'] at h; linarith [(div_eq_one_iff_eq (by norm_num : (5 : ℝ) / 4 ≠ 0)).mp h]
        · right; rw [h'] at h; linarith [(div_eq_one_iff_eq (by norm_num : (5 : ℝ) / 4 ≠ 0)).mp h]
      cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;>
        obtain ⟨h1, h2, h3⟩ := hle hm <;>
        simp only [neg_re, neg_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat,
          sub_zero] at h1 h2 h3 <;>
        have hx := abs_le.mp h1 <;>
        refine ⟨by rw [mem_rectOpen_one]; simp only [zero_re, zero_im, sub_zero]
                   exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩, fun hc ↦ ?_⟩ <;>
        (rcases hc with h' | h' <;> rw [mem_rectClosed_one] at h' <;>
          simp only [neg_re, neg_im, neg_zero, Complex.re_ofNat, Complex.im_ofNat,
            sub_zero] at h' <;>
          have hx' := abs_le.mp h'.1 <;> rcases h3 with h3 | h3 <;> linarith)
    have hdisj_LR : Disjoint (filledHull (rectBoundary 3 1 1))
        (filledHull (rectBoundary (-3) (5 / 4) (5 / 4))) := by
      rw [filledHull_rectBoundary 3 (by norm_num) (by norm_num),
        filledHull_rectBoundary (-3) (by norm_num) (by norm_num)]
      exact Set.disjoint_left.mpr fun z h1 h2 ↦ by
        rw [mem_rectClosed_one] at h1 h2; simp only [neg_re, Complex.re_ofNat] at h1 h2
        have hx1 := abs_le.mp h1.1; have hx2 := abs_le.mp h2.1; linarith
    have hdisj_RL : Disjoint (filledHull (rectBoundary (-3) 1 1))
        (filledHull (rectBoundary 3 (5 / 4) (5 / 4))) := by
      rw [filledHull_rectBoundary (-3) (by norm_num) (by norm_num),
        filledHull_rectBoundary 3 (by norm_num) (by norm_num)]
      exact Set.disjoint_left.mpr fun z h1 h2 ↦ by
        rw [mem_rectClosed_one] at h1 h2; simp only [neg_re, Complex.re_ofNat] at h1 h2
        have hx1 := abs_le.mp h1.1; have hx2 := abs_le.mp h2.1; linarith
    have htri := planarThreeHole_openEmbedding_essentialCurve_eq
      (isJordanCurve_rectBoundary (-3) (by norm_num) (by norm_num))
      (isJordanCurve_rectBoundary 3 (by norm_num) (by norm_num))
      (isJordanCurve_rectBoundary 0 (by norm_num) (by norm_num))
      (isJordanCurve_rectBoundary (-3) (by norm_num) (by norm_num))
      (isJordanCurve_rectBoundary 3 (by norm_num) (by norm_num))
      (isJordanCurve_rectBoundary 0 (by norm_num) (by norm_num))
      (rectModelOne_eq_threeHole ▸ hhole_sub true)
      (jordanStrictlyEncloses_rectBoundary (by norm_num) (by norm_num)
        (rectBoundary_subset_rectOpen (by norm_num) (by norm_num) (by simp; norm_num)
          (by simp; norm_num))) hdisj_LR
      (rectModelOne_eq_threeHole ▸ hhole_sub false)
      (jordanStrictlyEncloses_rectBoundary (by norm_num) (by norm_num)
        (rectBoundary_subset_rectOpen (by norm_num) (by norm_num) (by simp; norm_num)
          (by simp; norm_num))) hdisj_RL
      (rectModelOne_eq_threeHole ▸ rectBoundary_outer_subset_modelOne)
      (jordanStrictlyEncloses_rectBoundary (by norm_num) (by norm_num)
        (rectBoundary_subset_rectOpen (by norm_num) (by norm_num) (by simp; norm_num)
          (by simp; norm_num)))
      (jordanStrictlyEncloses_rectBoundary (by norm_num) (by norm_num)
        (rectBoundary_subset_rectOpen (by norm_num) (by norm_num) (by simp; norm_num)
          (by simp; norm_num)))
      (rectModelOne_eq_threeHole ▸ ctx.isOpenEmbedding_psi) hD
      (rectModelOne_eq_threeHole ▸ ctx.image_psi_eq.symm ▸ hD_sub)
    rcases htri with h1 | h2 | h3
    · exact Or.inl (h1.trans (ctx.isAmbientlyIsotopicSet_psi_hole true))
    · exact Or.inl (h2.trans (ctx.isAmbientlyIsotopicSet_psi_hole false))
    · exact Or.inr (hrng_eq.symm ▸ h3)
  exact ⟨R_open, N, f, c, O, hR_open, hR_sub_U, hN_open, hN_conn, hAB_N, hN_sub_R,
    hfinj, hproj, hper, hf_sub_R, hf_disj_AB, hfront, hO_open, hO_conn, hO_sub_R, hO_disj_N,
    hO_disj_f, hpart_S, hess⟩

/-- Full tubular ribbon theorem for two once-intersecting simple closed geodesics `A, B` on
`HyperbolicSurface g hg` (`g ≥ 2`): produces a ribbon neighborhood `R_open = N ∪ Set.range f ∪ O`
disjoint from the tightened separating closed geodesic `G = closedGeodesicSet γ`, with `Set.range f`
ambiently isotopic to `G`, `G` an essential simple closed curve, `frontier N = Set.range f`, and
every essential simple closed curve in `R_open \ A` ambiently isotopic to `A` or `G`. -/
theorem exists_ribbon_inter_eq_one {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1) (hprimA : IsPrimitiveHyp g hg γA)
    (hdisjA : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA ∨
        Disjoint (η • hyperbolicAxis g hg γA hγA hneA) (hyperbolicAxis g hg γA hγA hneA))
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1) (hprimB : IsPrimitiveHyp g hg γB)
    (hdisjB : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γB hγB hneB = hyperbolicAxis g hg γB hγB hneB ∨
        Disjoint (η • hyperbolicAxis g hg γB hγB hneB) (hyperbolicAxis g hg γB hγB hneB))
    {δ₀ : PSL(2, ℝ)} (hδ₀ : δ₀ ∈ hyperbolicSurfaceGroup g hg)
    (hne₀ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint₀ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty)
    (hcover : closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ⊆
      {hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
        (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB) hne₀ hint₀ (0, 0))}) :
    let A := closedGeodesicSet hg γA hγA hneA
    let B := closedGeodesicSet hg γB hγB hneB
    ∃ (R_open N : Set (HyperbolicSurface g hg)) (f : C(Circle, HyperbolicSurface g hg))
      (c : C(ℝ, ℍ)) (γ : hyperbolicSurfaceGroup g hg) (hne : (γ : PSL(2, ℝ)) ≠ 1)
      (O : Set (HyperbolicSurface g hg)),
      let G : Set (HyperbolicSurface g hg) := closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
      IsOpen R_open ∧ IsOpen N ∧ IsConnected N ∧ A ∪ B ⊆ N ∧ N ⊆ R_open ∧
      Function.Injective f ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c (t + 1) = γ • c t) ∧ Set.range f ⊆ R_open ∧ Disjoint R_open G ∧
      IsAmbientlyIsotopicSet (Set.range f) G ∧ IsEssentialSimpleClosedCurve G ∧
      frontier N = Set.range f ∧ IsOpen O ∧ IsConnected O ∧ O ⊆ R_open ∧
      Disjoint O N ∧ Disjoint O (Set.range f) ∧ R_open = N ∪ Set.range f ∪ O ∧
      (∀ D : Set (HyperbolicSurface g hg), IsEssentialSimpleClosedCurve D → D ⊆ R_open \ A →
        IsAmbientlyIsotopicSet D A ∨ IsAmbientlyIsotopicSet D G) := by
  intro A B
  obtain ⟨γ, hne, hraw⟩ := exists_ribbon_inter_eq_one_raw hg hγA hneA hprimA hdisjA
    hγB hneB hprimB hdisjB hδ₀ hne₀ hint₀ hcover
  let G : Set (HyperbolicSurface g hg) := closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
  obtain ⟨_, _, f₀, c₀, _, _, _, _, _, _, _, _, hf₀_proj, hf₀_per, _, hf₀_disj,
      _, _, _, _, _, _, _, _⟩ := hraw isOpen_univ (Set.subset_univ _)
  have hA_ne_B : A ≠ B := fun hAB ↦ by
    have hinjA := closedGeodesicMap_injective_of_axis_disjoint hg hγA hneA hprimA hdisjA
    have h1 : closedGeodesicMap hg γA hγA hneA 1 ∈ A ∩ B := ⟨⟨1, rfl⟩, hAB ▸ ⟨1, rfl⟩⟩
    have h2 : closedGeodesicMap hg γA hγA hneA (-1) ∈ A ∩ B := ⟨⟨-1, rfl⟩, hAB ▸ ⟨-1, rfl⟩⟩
    exact (fun h : (1 : Circle) = -1 ↦ by have := congrArg Subtype.val h; norm_num at this)
      (hinjA ((hcover h1).trans (hcover h2).symm))
  have hp₀_mem : hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB) hne₀ hint₀ (0, 0)) ∈ A ∩ B := by
    set z₀ := crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB) hne₀ hint₀ (0, 0)
    refine ⟨by dsimp only [A]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
               exact ⟨z₀, (mem_range_geodesicLine_iff _ _).mpr
                 (geodesicCoordR_crossCoordsHomeo_left _ _ _), rfl⟩,
            by dsimp only [B]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
               refine ⟨δ₀⁻¹ • z₀, (mem_range_geodesicLine_iff _ _).mpr ?_,
                 hyperbolicSurfaceProj_smul g hg ⟨δ₀⁻¹, Subgroup.inv_mem _ hδ₀⟩ z₀⟩
               rw [← geodesicCoordR_mul_smul δ₀, smul_inv_smul,
                 geodesicCoordR_crossCoordsHomeo_right]⟩
  have hG_disj_AB : Disjoint G (A ∪ B) := by
    have hcont_gl : ∀ h : PSL(2, ℝ), Continuous (geodesicLine h) := fun h ↦ by
      rw [show geodesicLine h = fun s ↦ geodesicCoordInv h (s, 0) from
        funext fun s ↦ (geodesicCoordInv_zero h s).symm]
      exact (geodesicCoordsHomeo h).symm.continuous.comp (continuous_id.prodMk continuous_const)
    let cA : C(ℝ, ℍ) := ⟨fun t ↦ geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)
      (t * hyperbolicTranslationLength g hg γA hγA hneA),
      (hcont_gl _).comp (continuous_id.mul continuous_const)⟩
    let cB : C(ℝ, ℍ) := ⟨fun t ↦ geodesicLine (hyperbolicAxisFrame g hg γB hγB hneB)
      (t * hyperbolicTranslationLength g hg γB hγB hneB),
      (hcont_gl _).comp (continuous_id.mul continuous_const)⟩
    have hprojA : ∀ t : ℝ, hyperbolicSurfaceProj g hg (cA t) =
        closedGeodesicMap hg γA hγA hneA (Circle.exp (2 * Real.pi * t)) := fun t ↦ by
      change hyperbolicSurfaceProj g hg (geodesicLine _ _) = _; rw [closedGeodesicMap_apply_exp]
    have hperA : ∀ t : ℝ, cA (t + 1) = (⟨γA, hγA⟩ : hyperbolicSurfaceGroup g hg) • cA t :=
      fun t ↦ by
        change geodesicLine _ ((t + 1) * _) =
          (⟨γA, hγA⟩ : hyperbolicSurfaceGroup g hg) • geodesicLine _ (t * _)
        rw [add_mul, one_mul, Subgroup.smul_def]
        simpa only [zpow_one, Int.cast_one, one_mul] using
          (zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγA hneA 1 _).symm
    have hprojB : ∀ t : ℝ, hyperbolicSurfaceProj g hg (cB t) =
        closedGeodesicMap hg γB hγB hneB (Circle.exp (2 * Real.pi * t)) := fun t ↦ by
      change hyperbolicSurfaceProj g hg (geodesicLine _ _) = _; rw [closedGeodesicMap_apply_exp]
    have hperB : ∀ t : ℝ, cB (t + 1) = (⟨γB, hγB⟩ : hyperbolicSurfaceGroup g hg) • cB t :=
      fun t ↦ by
        change geodesicLine _ ((t + 1) * _) =
          (⟨γB, hγB⟩ : hyperbolicSurfaceGroup g hg) • geodesicLine _ (t * _)
        rw [add_mul, one_mul, Subgroup.smul_def]
        simpa only [zpow_one, Int.cast_one, one_mul] using
          (zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγB hneB 1 _).symm
    have hGA : G = A ∨ Disjoint G A := closedGeodesicSet_eq_or_disjoint_of_disjoint_ranges hg
      (hf₀_disj.mono_right Set.subset_union_left) hne hneA hf₀_proj hprojA hf₀_per hperA
    have hGB : G = B ∨ Disjoint G B := closedGeodesicSet_eq_or_disjoint_of_disjoint_ranges hg
      (hf₀_disj.mono_right Set.subset_union_right) hne hneB hf₀_proj hprojB hf₀_per hperB
    have hneGA : G ≠ A := fun h ↦ hA_ne_B <| hGB.elim (fun h' ↦ h.symm.trans h') fun hd ↦
      absurd hp₀_mem.2 (Set.disjoint_left.mp hd (h.symm ▸ hp₀_mem.1))
    have hneGB : G ≠ B := fun h ↦ hA_ne_B <| hGA.elim (fun h' ↦ h'.symm.trans h) fun hd ↦
      absurd hp₀_mem.1 (Set.disjoint_left.mp hd (h.symm ▸ hp₀_mem.2))
    exact Set.disjoint_union_right.mpr ⟨hGA.resolve_left hneGA, hGB.resolve_left hneGB⟩
  have hU_open : IsOpen Gᶜ := by
    have h := (isCompact_univ.image
      (closedGeodesicMap hg (γ : PSL(2, ℝ)) γ.2 hne).continuous).isClosed
    exact (by dsimp only [G]; rw [closedGeodesicSet_eq_range]
              simpa only [Set.image_univ] using h : IsClosed G).isOpen_compl
  have hAB_sub : A ∪ B ⊆ Gᶜ := fun x hx hmem ↦ Set.disjoint_left.mp hG_disj_AB hmem hx
  obtain ⟨R_open, N, f, c, O, hRo, hR_sub, hNo, hNc, hAB_N, hNR, hfinj, hproj, hper, hfR, _,
      hfr, hOo, hOc, hOR, hON, hOf, hpart, hess⟩ := hraw hU_open hAB_sub
  have hR_disj : Disjoint R_open G := Set.disjoint_left.mpr fun x hxR hxG ↦ hR_sub hxR hxG
  obtain ⟨_, _, _, _, _, _, hf_iso, _⟩ := exists_embedded_annulus_between_curve_and_geodesic hg
    hfinj hne hproj hper (hR_disj.mono_left hfR)
  have hG_ess : IsEssentialSimpleClosedCurve G :=
    isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg γ.2 hne
      (isPrimitiveHyp_of_injective_circleMap hg hfinj hne hproj hper)
      (axis_disjoint_of_injective_circleMap hg hfinj hne hproj hper)
  refine ⟨R_open, N, f, c, γ, hne, O, hRo, hNo, hNc, hAB_N, hNR, hfinj, hproj, hper, hfR,
    hR_disj, hf_iso, hG_ess, hfr, hOo, hOc, hOR, hON, hOf, hpart, fun D hD hDsub ↦
      (hess D hD hDsub).elim Or.inl fun hf ↦ Or.inr (hf.trans hf_iso)⟩

end TopologicalSpace
