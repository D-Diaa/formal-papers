module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.CotangentIndex
public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodeBlowup
public import TauCeti.Geometry.Manifold.Instances.PunctureFilling

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Compact Riemann Surface Normalization of Nodal Real Plane Curves

Using the smooth locus manifold (`SmoothLocus.lean`) and local ordinary-node blow-up data
(`NodeBlowup.lean`), this module constructs the compact Hausdorff Riemann surface normalization
`C.Normalization := TauCeti.PunctureFilling C.branchMap` of any `NodalPlaneCurve`, establishes its
continuous resolution map `C.resolve : C.Normalization → ℙ ℂ (Fin 3 → ℂ)`, and constructs local
holomorphic immersion lifts (`LocalImmersion`) at every point of `C.Normalization`.

## Main declarations

* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.branchMap`: the `2 N(F)` holomorphic
  punctured-disc embeddings `𝔻* → C.SmoothLocus` at all ordinary nodes.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.Normalization`: the compact Hausdorff
  Riemann surface normalization `TauCeti.PunctureFilling C.branchMap` with `T2Space`,
  `CompactSpace`, `SecondCountableTopology`, `ChartedSpace ℂ`, and `IsManifold 𝓘(ℂ, ℂ) ∞`.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.resolve`: continuous resolution map
  `C.Normalization → ℙ ℂ (Fin 3 → ℂ)`.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.LocalImmersion`: local holomorphic
  immersion lifts at every point of `C.Normalization`.
-/

public section

noncomputable section

open Complex Filter Metric MvPolynomial Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization ComplexConjugate

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-- The unit disc of `ℂ`, as a subtype. -/
local notation "𝔻" => Set.Elem (ball (0 : ℂ) 1)

/-- The punctured unit disc of `ℂ`, as a subtype. -/
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- Punctured-disc holomorphic embedding `φ_i : 𝔻* → C.SmoothLocus` for each node branch `i`. -/
def NodalPlaneCurve.branchMap (C : NodalPlaneCurve) (i : C.BranchIdx) (z : 𝔻*) : C.SmoothLocus :=
  let D := nodeData C i.1
  let u : ℂ := (D.ρ : ℂ) * (z : ℂ)
  have hu_ball : u ∈ ball (0 : ℂ) D.ρ := by
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg D.hρ.le]
    have hz : ‖(z : ℂ)‖ < 1 := by simpa [mem_ball, dist_zero_right] using z.2.1
    nlinarith [D.hρ]
  have hu_ne : u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr D.hρ.ne') z.2.2
  ⟨D.projPt u (u * D.g i.2 u),
    by
      rw [NodeBlowupChart.projPt_eq]
      exact (C.mem_complexCurveSet_mk _ _).mpr (D.hg_zero i.2 u hu_ball),
    fun hs ↦ by
      have hmemV : D.projPt u (u * D.g i.2 u) ∈ singNhds C i.1 := by
        rw [NodeBlowupChart.projPt_eq]
        exact D.hbox_sub u hu_ball (u * D.g i.2 u)
          (by simpa [mem_ball, dist_zero_right] using (D.hg_maps i.2 u hu_ball).2)
      have hne : D.projPt u (u * D.g i.2 u) ≠ i.1.1 := D.projPt_ne_q hu_ne
      exact Set.disjoint_left.mp
        (pairwise_disjoint_singNhds C (Subtype.coe_ne_coe.mp hne))
        (mem_singNhds C ⟨D.projPt u (u * D.g i.2 u), hs⟩) hmemV⟩

theorem branchMap_val_eq (C : NodalPlaneCurve) (i : C.BranchIdx) (z : 𝔻*) :
    (C.branchMap i z).1 =
      (nodeData C i.1).projPt ((nodeData C i.1).ρ * (z : ℂ))
        (((nodeData C i.1).ρ * (z : ℂ)) *
          (nodeData C i.1).g i.2 ((nodeData C i.1).ρ * (z : ℂ))) := by
  unfold NodalPlaneCurve.branchMap; rfl

private theorem invCoord_branchMap (C : NodalPlaneCurve) (i : C.BranchIdx) (z : 𝔻*) :
    (nodeData C i.1).invCoord (C.branchMap i z).1 =
      ((nodeData C i.1).ρ * (z : ℂ),
        ((nodeData C i.1).ρ * (z : ℂ)) *
          (nodeData C i.1).g i.2 ((nodeData C i.1).ρ * (z : ℂ))) :=
  (nodeData C i.1).invCoord_projPt _ _

/-- Each `C.branchMap i : 𝔻* → C.SmoothLocus` is an open embedding. -/
theorem NodalPlaneCurve.isOpenEmbedding_branchMap (C : NodalPlaneCurve) (i : C.BranchIdx) :
    IsOpenEmbedding (C.branchMap i) := by
  let D := nodeData C i.1
  have hcont_g : ContinuousOn (D.g i.2) (ball 0 D.ρ) := fun u hu ↦
    (D.hg_anal i.2 u hu).continuousAt.continuousWithinAt
  have hcont_u : Continuous (fun z : 𝔻* ↦ ((D.ρ : ℂ) * (z : ℂ))) :=
    continuous_const.mul continuous_subtype_val
  have hmaps_u : ∀ z : 𝔻*, ((D.ρ : ℂ) * (z : ℂ)) ∈ ball (0 : ℂ) D.ρ := fun z ↦ by
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg D.hρ.le]
    have hz : ‖(z : ℂ)‖ < 1 := by simpa [mem_ball, dist_zero_right] using z.2.1
    nlinarith [D.hρ]
  have hcont_g_comp : Continuous (fun z : 𝔻* ↦ D.g i.2 ((D.ρ : ℂ) * (z : ℂ))) :=
    hcont_g.comp_continuous hcont_u hmaps_u
  have hcont_φ : Continuous (C.branchMap i) := by
    refine Continuous.subtype_mk ?_ _
    have hpair : Continuous (fun z : 𝔻* ↦
        (D.x₀ + ((D.a : ℂ) * ((D.ρ : ℂ) * (z : ℂ)) +
          (D.b : ℂ) * (((D.ρ : ℂ) * (z : ℂ)) * D.g i.2 ((D.ρ : ℂ) * (z : ℂ)))),
         D.y₀ + ((D.c : ℂ) * ((D.ρ : ℂ) * (z : ℂ)) +
          (D.d' : ℂ) * (((D.ρ : ℂ) * (z : ℂ)) * D.g i.2 ((D.ρ : ℂ) * (z : ℂ)))))) :=
      (continuous_const.add ((continuous_const.mul hcont_u).add
        (continuous_const.mul (hcont_u.mul hcont_g_comp)))).prodMk
        (continuous_const.add ((continuous_const.mul hcont_u).add
          (continuous_const.mul (hcont_u.mul hcont_g_comp))))
    have hcomp := (permAffineChart D.σ).continuousOn_invFun.comp_continuous hpair
      (fun _ ↦ by rw [permAffineChart_target]; trivial)
    exact hcomp.congr fun z ↦ by
      simp [D, NodeBlowupChart.projPt_eq, permAffineChart_symm_apply]
  have hcont_inv : ContinuousOn D.invCoord (permAffineChart D.σ).source := by
    have hch := (permAffineChart D.σ).continuousOn_toFun
    refine (ContinuousOn.prodMk ?_ ?_).congr (fun p _ ↦ D.invCoord_eq p)
    · exact ((((continuousOn_const.mul ((continuous_fst.continuousOn.comp hch
        (fun _ _ ↦ mem_univ _)).sub continuousOn_const)).sub
        (continuousOn_const.mul ((continuous_snd.continuousOn.comp hch
        (fun _ _ ↦ mem_univ _)).sub continuousOn_const))).div_const _))
    · exact ((((continuousOn_const.mul ((continuous_fst.continuousOn.comp hch
        (fun _ _ ↦ mem_univ _)).sub continuousOn_const)).add
        (continuousOn_const.mul ((continuous_snd.continuousOn.comp hch
        (fun _ _ ↦ mem_univ _)).sub continuousOn_const))).div_const _))
  let W : Set (ℙ ℂ (Fin 3 → ℂ)) :=
    {p | p ∈ (permAffineChart D.σ).source ∧
      (D.invCoord p).1 ∈ ball (0 : ℂ) D.ρ ∧ (D.invCoord p).1 ≠ 0 ∧
      (D.invCoord p).2 ∈ ball (0 : ℂ) D.δ ∧
      (D.invCoord p).2 / (D.invCoord p).1 ∈ ball (D.slope i.2) D.ε}
  have hW_open : IsOpen W := by
    let W1 : Set (ℙ ℂ (Fin 3 → ℂ)) :=
      {p | p ∈ (permAffineChart D.σ).source ∧
        (D.invCoord p).1 ∈ ball (0 : ℂ) D.ρ \ {0} ∧ (D.invCoord p).2 ∈ ball (0 : ℂ) D.δ}
    have hW1 : IsOpen W1 := by
      have hopenP : IsOpen ((ball (0 : ℂ) D.ρ \ {0}) ×ˢ ball (0 : ℂ) D.δ) :=
        (isOpen_ball.sdiff isClosed_singleton).prod isOpen_ball
      have heq : W1 = (permAffineChart D.σ).source ∩
          D.invCoord ⁻¹' ((ball (0 : ℂ) D.ρ \ {0}) ×ˢ ball (0 : ℂ) D.δ) := by
        ext p; simp only [W1, mem_inter_iff, mem_preimage, mem_prod, Set.mem_ofPred_eq]
      rw [heq]
      exact hcont_inv.isOpen_inter_preimage (permAffineChart D.σ).open_source hopenP
    have hcont_div : ContinuousOn (fun p ↦ (D.invCoord p).2 / (D.invCoord p).1) W1 :=
      (continuous_snd.continuousOn.comp (hcont_inv.mono (fun p (hp : p ∈ W1) ↦ hp.1))
        (fun _ _ ↦ mem_univ _)).div
        (continuous_fst.continuousOn.comp (hcont_inv.mono (fun p (hp : p ∈ W1) ↦ hp.1))
        (fun _ _ ↦ mem_univ _))
        (fun p (hp : p ∈ W1) ↦ hp.2.1.2)
    have heqW : W = W1 ∩ (fun p ↦ (D.invCoord p).2 / (D.invCoord p).1) ⁻¹'
        ball (D.slope i.2) D.ε := by
      ext p; simp only [W, W1, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_singleton_iff,
        Set.mem_ofPred_eq, and_assoc]
    rw [heqW]
    exact hcont_div.isOpen_inter_preimage hW1 isOpen_ball
  have hrange : range (C.branchMap i) = Subtype.val ⁻¹' W := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      have hu_ball := hmaps_u z
      have hu_ne : (D.ρ : ℂ) * (z : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr D.hρ.ne') z.2.2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [permAffineChart_source, branchMap_val_eq, NodeBlowupChart.projPt_eq,
          Projectivization.mk_mem_affineOpen_iff, permVec_apply_two]
        exact one_ne_zero
      · dsimp only [D]; rw [invCoord_branchMap]; exact hu_ball
      · dsimp only [D]; rw [invCoord_branchMap]; exact hu_ne
      · dsimp only [D]; rw [invCoord_branchMap]
        simpa [mem_ball, dist_zero_right] using (D.hg_maps i.2 _ hu_ball).2
      · dsimp only [D]; rw [invCoord_branchMap]
        dsimp only
        rw [mul_div_cancel_left₀ _ hu_ne]
        exact (D.hg_maps i.2 _ hu_ball).1
    · rintro ⟨hp_src, hu_ball, hu_ne, hw_ball, hratio⟩
      set u := (D.invCoord y.1).1
      set w := (D.invCoord y.1).2
      have hproj : D.projPt u w = y.1 := D.projPt_invCoord hp_src
      have hF0 : eval (permVec D.σ (D.x₀ + ((D.a : ℂ) * u + (D.b : ℂ) * w))
          (D.y₀ + ((D.c : ℂ) * u + (D.d' : ℂ) * w))) C.FC = 0 := by
        have hyC : D.projPt u w ∈ C.complexCurveSet := hproj ▸ y.2.1
        rw [NodeBlowupChart.projPt_eq] at hyC
        exact (C.mem_complexCurveSet_mk _ _).mp hyC
      obtain ⟨_, sb, hsb_ball, hw_eq⟩ := D.hexhaust u hu_ball w hw_ball (Or.inl hu_ne) hF0
      have hsb_eq : sb = i.2 := by
        by_contra hne
        cases hsbi : i.2 <;> cases hsb : sb
        · exact hne (hsb.trans hsbi.symm)
        · rw [hsbi] at hratio; rw [hsb] at hsb_ball
          exact Set.disjoint_left.mp D.hball_disj hratio hsb_ball
        · rw [hsbi] at hratio; rw [hsb] at hsb_ball
          exact Set.disjoint_left.mp D.hball_disj hsb_ball hratio
        · exact hne (hsb.trans hsbi.symm)
      subst hsb_eq
      have hz_mem : u / (D.ρ : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := by
        refine ⟨?_, div_ne_zero hu_ne (Complex.ofReal_ne_zero.mpr D.hρ.ne')⟩
        rw [mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg D.hρ.le,
          div_lt_one D.hρ]
        simpa [mem_ball, dist_zero_right] using hu_ball
      refine ⟨⟨u / (D.ρ : ℂ), hz_mem⟩, Subtype.ext ?_⟩
      have hmul : (D.ρ : ℂ) * (u / (D.ρ : ℂ)) = u :=
        mul_div_cancel₀ u (Complex.ofReal_ne_zero.mpr D.hρ.ne')
      rw [branchMap_val_eq]
      dsimp only [D] at hmul hw_eq hproj
      rw [hmul, ← hw_eq, hproj]
  have hinj : Function.Injective (C.branchMap i) := fun z₁ z₂ h ↦ by
    have h1 := congrArg (fun y : C.SmoothLocus ↦ (D.invCoord y.1).1) h
    dsimp only [D] at h1
    rw [invCoord_branchMap, invCoord_branchMap] at h1
    dsimp only at h1
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr D.hρ.ne') h1)
  have hopen_map : IsOpenMap (C.branchMap i) := by
    intro U hU
    have hU_eq : C.branchMap i '' U =
        Subtype.val ⁻¹' W ∩ (fun y : C.SmoothLocus ↦ (D.invCoord y.1).1 / (D.ρ : ℂ)) ⁻¹'
          (Subtype.val '' U) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨hrange ▸ mem_range_self z, ?_⟩
        rw [mem_preimage]
        dsimp only [D]
        rw [invCoord_branchMap]
        dsimp only
        rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr D.hρ.ne')]
        exact mem_image_of_mem _ hz
      · rintro ⟨hyW, hyU⟩
        obtain ⟨z, rfl⟩ := hrange.symm ▸ hyW
        rw [mem_preimage] at hyU
        dsimp only [D] at hyU
        rw [invCoord_branchMap] at hyU
        dsimp only at hyU
        rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr D.hρ.ne')] at hyU
        obtain ⟨z', hz', hz'eq⟩ := hyU
        exact ⟨z', hz', by rw [Subtype.ext hz'eq]⟩
    rw [hU_eq]
    have hU_openC : IsOpen (Subtype.val '' U : Set ℂ) :=
      (isOpen_ball.sdiff isClosed_singleton).isOpenEmbedding_subtypeVal.isOpenMap U hU
    have hcont_coord : ContinuousOn (fun y : C.SmoothLocus ↦ (D.invCoord y.1).1 / (D.ρ : ℂ))
        (Subtype.val ⁻¹' W) := by
      have hinv_sub : ContinuousOn (fun y : C.SmoothLocus ↦ D.invCoord y.1) (Subtype.val ⁻¹' W) :=
        hcont_inv.comp continuous_subtype_val.continuousOn
          (fun y (hy : y ∈ Subtype.val ⁻¹' W) ↦ hy.1)
      exact (continuous_fst.continuousOn.comp hinv_sub (fun _ _ ↦ mem_univ _)).div_const _
    exact hcont_coord.isOpen_inter_preimage (hW_open.preimage continuous_subtype_val) hU_openC
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hcont_φ hinj hopen_map

/-- Each `puncturedDiscChart (C.isOpenEmbedding_branchMap i)` belongs to the holomorphic maximal
atlas of `C.SmoothLocus`. -/
theorem puncturedDiscChart_mem_maximalAtlas (C : NodalPlaneCurve) (i : C.BranchIdx) :
    TauCeti.PunctureFilling.puncturedDiscChart (C.isOpenEmbedding_branchMap i) ∈
      IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ C.SmoothLocus := by
  let D := nodeData C i.1
  let e := TauCeti.PunctureFilling.puncturedDiscChart (C.isOpenEmbedding_branchMap i)
  rw [IsManifold.mem_maximalAtlas_iff]
  rintro _ ⟨x, rfl⟩
  rw [smoothChart_eq]
  let Dx := mkSmoothLocalChart C x
  have hmem : (Dx.toChart.symm ≫ₕ e) ∈ contDiffGroupoid ∞ 𝓘(ℂ, ℂ) := by
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, range_id,
      inter_univ, preimage_id_eq, id_eq]
    refine ⟨?_, ?_⟩
    · intro z hz
      have hz_ball : z ∈ ball Dx.z₀ Dx.r := by simpa using hz.1
      have hz_range : Dx.toChart.symm z ∈ range (C.branchMap i) := by
        simpa [e] using hz.2
      have hval : (Dx.toChart.symm z).1 =
          Projectivization.mk ℂ (permVec Dx.σ z (Dx.h z)) (permVec_ne_zero Dx.σ z (Dx.h z)) := by
        rw [Dx.toChart_symm_apply hz_ball, Dx.pt_val]
      have hden : permVec Dx.σ z (Dx.h z) (D.σ 2) ≠ 0 := by
        obtain ⟨w, hw⟩ := hz_range
        have hmem : (Dx.toChart.symm z).1 ∈ (permAffineChart D.σ).source := by
          rw [← hw, permAffineChart_source, branchMap_val_eq, NodeBlowupChart.projPt_eq,
            Projectivization.mk_mem_affineOpen_iff, permVec_apply_two]
          exact one_ne_zero
        rw [permAffineChart_source, hval, Projectivization.mk_mem_affineOpen_iff] at hmem
        exact hmem
      have hch : ContDiffAt ℂ ∞ Dx.h z := (Dx.h_anal z hz_ball).contDiffAt.of_le le_top
      let f0 : ℂ → ℂ := fun z' ↦
        permVec Dx.σ z' (Dx.h z') (D.σ 0) / permVec Dx.σ z' (Dx.h z') (D.σ 2)
      let f1 : ℂ → ℂ := fun z' ↦
        permVec Dx.σ z' (Dx.h z') (D.σ 1) / permVec Dx.σ z' (Dx.h z') (D.σ 2)
      let f : ℂ → ℂ := fun z' ↦
        (((D.d' : ℂ) * (f0 z' - D.x₀) - (D.b : ℂ) * (f1 z' - D.y₀)) /
          ((D.a * D.d' - D.b * D.c : ℝ) : ℂ)) / (D.ρ : ℂ)
      have hf0 : ContDiffAt ℂ ∞ f0 z :=
        (contDiffAt_permVec_apply Dx.σ hch (D.σ 0)).div
          (contDiffAt_permVec_apply Dx.σ hch (D.σ 2)) hden
      have hf1 : ContDiffAt ℂ ∞ f1 z :=
        (contDiffAt_permVec_apply Dx.σ hch (D.σ 1)).div
          (contDiffAt_permVec_apply Dx.σ hch (D.σ 2)) hden
      have hf : ContDiffAt ℂ ∞ f z :=
        ((((contDiffAt_const.mul (hf0.sub contDiffAt_const)).sub
          (contDiffAt_const.mul (hf1.sub contDiffAt_const))).div_const _).div_const _)
      refine hf.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds ((Dx.toChart.symm ≫ₕ e).open_source.mem_nhds hz)]
          with z' hz'
        have hz'_ball : z' ∈ ball Dx.z₀ Dx.r := by simpa using hz'.1
        obtain ⟨w', hw'⟩ : Dx.toChart.symm z' ∈ range (C.branchMap i) := by
          simpa [e] using hz'.2
        have h1 : e (Dx.toChart.symm z') = (w' : ℂ) := by
          rw [← hw']; exact TauCeti.PunctureFilling.puncturedDiscChart_apply _ w'
        have h2 : (D.invCoord (Dx.toChart.symm z').1).1 / (D.ρ : ℂ) = (w' : ℂ) := by
          rw [← hw']; dsimp only [D]; rw [invCoord_branchMap]
          dsimp only
          exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr D.hρ.ne')
        have hval' : (Dx.toChart.symm z').1 =
            Projectivization.mk ℂ (permVec Dx.σ z' (Dx.h z'))
              (permVec_ne_zero Dx.σ z' (Dx.h z')) := by
          rw [Dx.toChart_symm_apply hz'_ball, Dx.pt_val]
        have h3 : (D.invCoord (Dx.toChart.symm z').1).1 / (D.ρ : ℂ) = f z' := by
          simp [f, f0, f1, NodeBlowupChart.invCoord_eq, hval', permAffineChart_apply_mk]
        simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, id_eq]
        rw [h1, ← h2, h3]
      · obtain ⟨w, hw⟩ := hz_range
        have h1 : e (Dx.toChart.symm z) = (w : ℂ) := by
          rw [← hw]; exact TauCeti.PunctureFilling.puncturedDiscChart_apply _ w
        have h2 : (D.invCoord (Dx.toChart.symm z).1).1 / (D.ρ : ℂ) = (w : ℂ) := by
          rw [← hw]; dsimp only [D]; rw [invCoord_branchMap]
          dsimp only
          exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr D.hρ.ne')
        have h3 : (D.invCoord (Dx.toChart.symm z).1).1 / (D.ρ : ℂ) = f z := by
          simp [f, f0, f1, NodeBlowupChart.invCoord_eq, hval, permAffineChart_apply_mk]
        simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, id_eq]
        rw [h1, ← h2, h3]
    · intro w hw
      have hw_mem : w ∈ ball (0 : ℂ) 1 \ {0} := by simpa [e] using hw.1
      have hw_src : e.symm w ∈ Dx.toChart.source := hw.2
      have hu_ball : (D.ρ : ℂ) * w ∈ ball (0 : ℂ) D.ρ := by
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg D.hρ.le]
        have : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw_mem.1
        nlinarith [D.hρ]
      let X : ℂ → ℂ := fun w' ↦
        D.x₀ + ((D.a : ℂ) * ((D.ρ : ℂ) * w') +
          (D.b : ℂ) * (((D.ρ : ℂ) * w') * D.g i.2 ((D.ρ : ℂ) * w')))
      let Y : ℂ → ℂ := fun w' ↦
        D.y₀ + ((D.c : ℂ) * ((D.ρ : ℂ) * w') +
          (D.d' : ℂ) * (((D.ρ : ℂ) * w') * D.g i.2 ((D.ρ : ℂ) * w')))
      have hval : (e.symm w).1 =
          Projectivization.mk ℂ (permVec D.σ (X w) (Y w)) (permVec_ne_zero D.σ _ _) := by
        have hsymm := TauCeti.PunctureFilling.puncturedDiscChart_symm_apply
          (C.isOpenEmbedding_branchMap i) ⟨w, hw_mem⟩
        simpa [e, D, branchMap_val_eq, NodeBlowupChart.projPt_eq, X, Y] using
          congrArg Subtype.val hsymm
      have hden : permVec D.σ (X w) (Y w) (Dx.σ 2) ≠ 0 := by
        have hmem_src : (e.symm w).1 ∈ (permAffineChart Dx.σ).source :=
          Dx.toChart_source_subset hw_src
        rw [permAffineChart_source, hval, Projectivization.mk_mem_affineOpen_iff] at hmem_src
        exact hmem_src
      have hg_cd : ContDiffAt ℂ ∞ (fun w' ↦ D.g i.2 ((D.ρ : ℂ) * w')) w :=
        ((D.hg_anal i.2 _ hu_ball).contDiffAt.of_le le_top).comp w
          (contDiffAt_const.mul contDiffAt_id)
      have hX_cd : ContDiffAt ℂ ∞ X w :=
        contDiffAt_const.add ((contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id)).add
          (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).mul hg_cd)))
      have hY_cd : ContDiffAt ℂ ∞ Y w :=
        contDiffAt_const.add ((contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id)).add
          (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).mul hg_cd)))
      have hcomp_cd : ∀ k : Fin 3, ContDiffAt ℂ ∞ (fun w' ↦ permVec D.σ (X w') (Y w') k) w :=
        fun k ↦ by
          have hk := D.σ.apply_symm_apply k
          generalize D.σ.symm k = m at hk
          subst hk
          fin_cases m
          · simpa using hX_cd
          · simpa using hY_cd
          · simpa using contDiffAt_const (c := (1 : ℂ))
      have hdiv : ContDiffAt ℂ ∞
          (fun w' ↦ permVec D.σ (X w') (Y w') (Dx.σ 0) / permVec D.σ (X w') (Y w') (Dx.σ 2)) w :=
        (hcomp_cd (Dx.σ 0)).div (hcomp_cd (Dx.σ 2)) hden
      refine hdiv.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds ((e.symm ≫ₕ Dx.toChart).open_source.mem_nhds hw)]
          with w' hw'
        have hw'_mem : w' ∈ ball (0 : ℂ) 1 \ {0} := by simpa [e] using hw'.1
        have hsymm' := TauCeti.PunctureFilling.puncturedDiscChart_symm_apply
          (C.isOpenEmbedding_branchMap i) ⟨w', hw'_mem⟩
        have hval' : (e.symm w').1 =
            Projectivization.mk ℂ (permVec D.σ (X w') (Y w')) (permVec_ne_zero D.σ _ _) := by
          simpa [e, D, branchMap_val_eq, NodeBlowupChart.projPt_eq, X, Y] using
            congrArg Subtype.val hsymm'
        simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
          id_eq, SmoothLocalChart.toChart_apply, hval', permAffineChart_apply_mk]
      · simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
          id_eq, SmoothLocalChart.toChart_apply, hval, permAffineChart_apply_mk]
  have hsymm := (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)).symm hmem
  exact ⟨by simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using hsymm, hmem⟩

/-! ### The compact Riemann surface normalization `C.Normalization` -/

/-- The analytic normalization $\widetilde{C}$ of a nodal real plane curve $C$, constructed as the
puncture filling of `C.SmoothLocus` along the $2 N(F)$ node branch embeddings `C.branchMap`. -/
abbrev NodalPlaneCurve.Normalization (C : NodalPlaneCurve) : Type :=
  TauCeti.PunctureFilling C.branchMap

/-- Convergence of `Subtype.val ∘ C.branchMap i` to the node `i.1.1` as `w → 0`. -/
private theorem tendsto_branchMap_val (C : NodalPlaneCurve) (i : C.BranchIdx) :
    Tendsto (Subtype.val ∘ C.branchMap i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 i.1.1) := by
  let D := nodeData C i.1
  let f : ℂ → ℙ ℂ (Fin 3 → ℂ) := fun z ↦
    (permAffineChart D.σ).symm
      (D.x₀ + ((D.a : ℂ) * ((D.ρ : ℂ) * z) +
        (D.b : ℂ) * (((D.ρ : ℂ) * z) * D.g i.2 ((D.ρ : ℂ) * z))),
       D.y₀ + ((D.c : ℂ) * ((D.ρ : ℂ) * z) +
        (D.d' : ℂ) * (((D.ρ : ℂ) * z) * D.g i.2 ((D.ρ : ℂ) * z))))
  have hg_cont : ContinuousAt (fun z : ℂ ↦ D.g i.2 ((D.ρ : ℂ) * z)) 0 := by
    have h1 : ContinuousAt (D.g i.2) ((D.ρ : ℂ) * (0 : ℂ)) := by
      rw [mul_zero]; exact (D.hg_anal i.2 0 (mem_ball_self D.hρ)).continuousAt
    exact ContinuousAt.comp (g := D.g i.2) (f := fun z : ℂ ↦ (D.ρ : ℂ) * z) h1
      (continuousAt_const.mul continuousAt_id)
  have hf_cont : ContinuousAt f 0 := by
    have hpair : ContinuousAt (fun z : ℂ ↦
        (D.x₀ + ((D.a : ℂ) * ((D.ρ : ℂ) * z) +
          (D.b : ℂ) * (((D.ρ : ℂ) * z) * D.g i.2 ((D.ρ : ℂ) * z))),
         D.y₀ + ((D.c : ℂ) * ((D.ρ : ℂ) * z) +
          (D.d' : ℂ) * (((D.ρ : ℂ) * z) * D.g i.2 ((D.ρ : ℂ) * z))))) 0 :=
      (continuousAt_const.add
        ((continuousAt_const.mul (continuousAt_const.mul continuousAt_id)).add
          (continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).mul hg_cont)))).prodMk
        (continuousAt_const.add
          ((continuousAt_const.mul (continuousAt_const.mul continuousAt_id)).add
            (continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).mul hg_cont))))
    exact ((permAffineChart D.σ).continuousOn_invFun.continuousAt
      (by rw [permAffineChart_target]; exact univ_mem)).comp hpair
  have hf0 : f 0 = i.1.1 := by
    simp [f, permAffineChart_symm_apply, D.hq]
  have heq : (Subtype.val ∘ C.branchMap i) = f ∘ ((↑) : 𝔻* → ℂ) := by
    ext z
    simp [f, D, branchMap_val_eq, NodeBlowupChart.projPt_eq, permAffineChart_symm_apply]
  rw [heq]
  exact (hf0 ▸ hf_cont.tendsto).comp tendsto_comap

instance NodalPlaneCurve.instT2SpaceNormalization (C : NodalPlaneCurve) :
    T2Space C.Normalization := by
  refine TauCeti.PunctureFilling.t2Space (fun i ↦ (C.isOpenEmbedding_branchMap i).continuous)
    (fun i ↦ (C.isOpenEmbedding_branchMap i).isOpenMap) ?_ ?_
  · intro i x
    have hne : x.1 ≠ i.1.1 := fun h ↦ x.2.2 (h ▸ i.1.2)
    obtain ⟨U, V, hU, hV, hxU, hiV, hdisj⟩ := t2_separation hne
    refine Filter.disjoint_of_disjoint_of_mem (s := Subtype.val ⁻¹' U) (t := Subtype.val ⁻¹' V)
      (hdisj.preimage Subtype.val) ((hU.preimage continuous_subtype_val).mem_nhds hxU) ?_
    exact (tendsto_branchMap_val C i) (hV.mem_nhds hiV)
  · intro i j hij
    by_cases hq : i.1 = j.1
    · rcases i with ⟨q, bi⟩; rcases j with ⟨q', bj⟩
      dsimp only at hq; subst hq
      have hbi : bi ≠ bj := fun h ↦ hij (by rw [h])
      let D := nodeData C q
      have hdisj_range : Disjoint (range (C.branchMap (q, bi))) (range (C.branchMap (q, bj))) := by
        rw [Set.disjoint_left]
        rintro y ⟨zi, rfl⟩ ⟨zj, hzj⟩
        have hinv := congrArg (fun p : C.SmoothLocus ↦ D.invCoord p.1) hzj
        have hinv_bj := invCoord_branchMap C (q, bj) zj
        have hinv_bi := invCoord_branchMap C (q, bi) zi
        dsimp only at hinv_bj hinv_bi
        dsimp only [D] at hinv
        rw [hinv_bj, hinv_bi] at hinv
        have hu : (D.ρ : ℂ) * (zj : ℂ) = (D.ρ : ℂ) * (zi : ℂ) := congrArg Prod.fst hinv
        have hw := congrArg Prod.snd hinv
        rw [hu] at hw
        have hu_ne : (D.ρ : ℂ) * (zi : ℂ) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr D.hρ.ne') zi.2.2
        have hg_eq : D.g bj ((D.ρ : ℂ) * (zi : ℂ)) = D.g bi ((D.ρ : ℂ) * (zi : ℂ)) :=
          mul_left_cancel₀ hu_ne hw
        have hu_ball : (D.ρ : ℂ) * (zi : ℂ) ∈ ball (0 : ℂ) D.ρ := by
          rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg D.hρ.le]
          have : ‖(zi : ℂ)‖ < 1 := by simpa [mem_ball, dist_zero_right] using zi.2.1
          nlinarith [D.hρ]
        have hi_mem := (D.hg_maps bi _ hu_ball).1
        have hj_mem := (D.hg_maps bj _ hu_ball).1
        rw [hg_eq] at hj_mem
        cases bi <;> cases bj
        · exact hbi rfl
        · exact Set.disjoint_left.mp D.hball_disj hi_mem hj_mem
        · exact Set.disjoint_left.mp D.hball_disj hj_mem hi_mem
        · exact hbi rfl
      exact Filter.disjoint_of_disjoint_of_mem hdisj_range Filter.range_mem_map Filter.range_mem_map
    · refine Filter.disjoint_of_disjoint_of_mem
        ((pairwise_disjoint_singNhds C hq).preimage Subtype.val)
        ((tendsto_branchMap_val C i) ((isOpen_singNhds C i.1).mem_nhds (mem_singNhds C i.1)))
        ((tendsto_branchMap_val C j) ((isOpen_singNhds C j.1).mem_nhds (mem_singNhds C j.1)))

instance NodalPlaneCurve.instCompactSpaceNormalization (C : NodalPlaneCurve) :
    CompactSpace C.Normalization := by
  refine TauCeti.PunctureFilling.compactSpace (r := 1 / 2) (by norm_num) ?_
  -- Build an open neighborhood `W q` of each singular point `q` whose smooth part lies inside
  -- the radius-`1/2` branch discs at `q`.
  let W : {q // q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F} → Set (ℙ ℂ (Fin 3 → ℂ)) :=
    fun q ↦
      let D := nodeData C q
      {p | p ∈ (permAffineChart D.σ).source ∧
        (D.invCoord p).1 ∈ ball (0 : ℂ) (D.ρ / 2) ∧ (D.invCoord p).2 ∈ ball (0 : ℂ) D.δ}
  have hW_open : ∀ q, IsOpen (W q) := fun q ↦ by
    let D := nodeData C q
    have hch := (permAffineChart D.σ).continuousOn_toFun
    have hcont_inv : ContinuousOn D.invCoord (permAffineChart D.σ).source := by
      refine (ContinuousOn.prodMk ?_ ?_).congr (fun p _ ↦ D.invCoord_eq p)
      · exact ((((continuousOn_const.mul ((continuous_fst.continuousOn.comp hch
          (fun _ _ ↦ mem_univ _)).sub continuousOn_const)).sub
          (continuousOn_const.mul ((continuous_snd.continuousOn.comp hch
          (fun _ _ ↦ mem_univ _)).sub continuousOn_const))).div_const _))
      · exact ((((continuousOn_const.mul ((continuous_fst.continuousOn.comp hch
          (fun _ _ ↦ mem_univ _)).sub continuousOn_const)).add
          (continuousOn_const.mul ((continuous_snd.continuousOn.comp hch
          (fun _ _ ↦ mem_univ _)).sub continuousOn_const))).div_const _))
    have heq : W q = (permAffineChart D.σ).source ∩
        D.invCoord ⁻¹' (ball (0 : ℂ) (D.ρ / 2) ×ˢ ball (0 : ℂ) D.δ) := by
      ext p; simp only [W, D, mem_inter_iff, mem_preimage, mem_prod, Set.mem_ofPred_eq]
    rw [heq]
    exact hcont_inv.isOpen_inter_preimage (permAffineChart D.σ).open_source
      (isOpen_ball.prod isOpen_ball)
  have hW_mem : ∀ q, q.1 ∈ W q := fun q ↦ by
    let D := nodeData C q
    have hq0 : D.projPt 0 0 = q.1 := by simp [NodeBlowupChart.projPt_eq, D.hq]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hq0, permAffineChart_source, NodeBlowupChart.projPt_eq,
        Projectivization.mk_mem_affineOpen_iff, permVec_apply_two]
      exact one_ne_zero
    · rw [← hq0, D.invCoord_projPt]; exact mem_ball_self (half_pos D.hρ)
    · rw [← hq0, D.invCoord_projPt]; exact mem_ball_self D.hδ
  let K : Set (ℙ ℂ (Fin 3 → ℂ)) := C.complexCurveSet \ ⋃ q, W q
  have hK_compact : IsCompact K :=
    C.isClosed_complexCurveSet.isCompact.diff (isOpen_iUnion hW_open)
  have hK_sub : K ⊆ range (Subtype.val : C.SmoothLocus → ℙ ℂ (Fin 3 → ℂ)) := by
    intro p ⟨hpC, hpW⟩
    have hpNS : p ∉ _root_.AlgebraicGeometry.projComplexSingularSet C.F := fun hs ↦
      hpW (mem_iUnion.mpr ⟨⟨p, hs⟩, hW_mem ⟨p, hs⟩⟩)
    exact ⟨⟨p, hpC, hpNS⟩, rfl⟩
  have hpreK_compact : IsCompact (Subtype.val ⁻¹' K : Set C.SmoothLocus) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hK_compact
      (by simpa [Subtype.range_coe_subtype] using hK_sub))
  -- Show `(⋃ i, C.branchMap i '' {w | ‖(w : ℂ)‖ < 1 / 2})ᶜ` is a closed subset of
  -- `Subtype.val ⁻¹' K`.
  have hclosed : IsClosed (⋃ i, C.branchMap i '' {w : 𝔻* | ‖(w : ℂ)‖ < 1 / 2})ᶜ := by
    rw [isClosed_compl_iff]
    refine isOpen_iUnion fun i ↦ (C.isOpenEmbedding_branchMap i).isOpenMap _ ?_
    exact isOpen_lt continuous_subtype_val.norm continuous_const
  refine hpreK_compact.of_isClosed_subset hclosed fun y hy ↦ ?_
  refine ⟨y.2.1, fun hpW ↦ hy ?_⟩
  obtain ⟨q, hqW⟩ := mem_iUnion.mp hpW
  let D := nodeData C q
  set u := (D.invCoord y.1).1
  set w := (D.invCoord y.1).2
  have hu_half : u ∈ ball (0 : ℂ) (D.ρ / 2) := hqW.2.1
  have hu_ball : u ∈ ball (0 : ℂ) D.ρ := ball_subset_ball (by linarith [D.hρ]) hu_half
  have hw_ball : w ∈ ball (0 : ℂ) D.δ := hqW.2.2
  have hproj : D.projPt u w = y.1 := D.projPt_invCoord hqW.1
  have huw_ne : u ≠ 0 ∨ w ≠ 0 := by
    by_contra h0
    push Not at h0
    have hyq : y.1 = q.1 := by
      rw [← hproj, h0.1, h0.2]; simp [NodeBlowupChart.projPt_eq, D.hq]
    exact y.2.2 (hyq ▸ q.2)
  have hF0 : eval (permVec D.σ (D.x₀ + ((D.a : ℂ) * u + (D.b : ℂ) * w))
      (D.y₀ + ((D.c : ℂ) * u + (D.d' : ℂ) * w))) C.FC = 0 := by
    have hyC : D.projPt u w ∈ C.complexCurveSet := hproj ▸ y.2.1
    rw [NodeBlowupChart.projPt_eq] at hyC
    exact (C.mem_complexCurveSet_mk _ _).mp hyC
  obtain ⟨hu_ne, sb, _, hw_eq⟩ := D.hexhaust u hu_ball w hw_ball huw_ne hF0
  have hz_norm : ‖u / (D.ρ : ℂ)‖ < 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg D.hρ.le, div_lt_iff₀ D.hρ]
    have : ‖u‖ < D.ρ / 2 := by simpa [mem_ball, dist_zero_right] using hu_half
    linarith
  have hz_mem : u / (D.ρ : ℂ) ∈ ball (0 : ℂ) 1 \ {0} :=
    ⟨by rw [mem_ball, dist_zero_right]; linarith,
      div_ne_zero hu_ne (Complex.ofReal_ne_zero.mpr D.hρ.ne')⟩
  refine mem_iUnion.mpr ⟨(q, sb), ⟨⟨u / (D.ρ : ℂ), hz_mem⟩, hz_norm, Subtype.ext ?_⟩⟩
  have hmul : (D.ρ : ℂ) * (u / (D.ρ : ℂ)) = u :=
    mul_div_cancel₀ u (Complex.ofReal_ne_zero.mpr D.hρ.ne')
  rw [branchMap_val_eq]
  dsimp only [D]
  rw [hmul, ← hw_eq, hproj]

instance NodalPlaneCurve.instSecondCountableNormalization (C : NodalPlaneCurve) :
    SecondCountableTopology C.Normalization :=
  TauCeti.PunctureFilling.secondCountableTopology C.isOpenEmbedding_branchMap

instance NodalPlaneCurve.instChartedSpaceNormalization (C : NodalPlaneCurve) :
    ChartedSpace ℂ C.Normalization :=
  TauCeti.PunctureFilling.chartedSpace C.isOpenEmbedding_branchMap

instance NodalPlaneCurve.instIsManifoldNormalization (C : NodalPlaneCurve) :
    IsManifold 𝓘(ℂ, ℂ) ∞ C.Normalization :=
  TauCeti.PunctureFilling.isManifold C.isOpenEmbedding_branchMap
    (puncturedDiscChart_mem_maximalAtlas C)

/-- The canonical continuous resolution map $\nu : \widetilde{C} \to \mathbb{P}^2(\mathbb{C})$. -/
def NodalPlaneCurve.resolve (C : NodalPlaneCurve) : C.Normalization → ℙ ℂ (Fin 3 → ℂ) :=
  TauCeti.PunctureFilling.extend Subtype.val (fun i ↦ i.1.1)

@[simp]
theorem NodalPlaneCurve.resolve_incl (C : NodalPlaneCurve) (x : C.SmoothLocus) :
    C.resolve (TauCeti.PunctureFilling.incl C.branchMap x) = x.1 := by
  unfold NodalPlaneCurve.resolve
  exact TauCeti.PunctureFilling.extend_incl Subtype.val (fun i : C.BranchIdx ↦ i.1.1) x

@[simp]
theorem NodalPlaneCurve.resolve_center (C : NodalPlaneCurve) (i : C.BranchIdx) :
    C.resolve (TauCeti.PunctureFilling.center C.branchMap i) = i.1.1 := by
  unfold NodalPlaneCurve.resolve
  exact TauCeti.PunctureFilling.extend_center Subtype.val (fun j : C.BranchIdx ↦ j.1.1) i

theorem NodalPlaneCurve.continuous_resolve (C : NodalPlaneCurve) : Continuous C.resolve :=
  TauCeti.PunctureFilling.continuous_extend_iff.mpr
    ⟨continuous_subtype_val, fun i ↦
      ⟨continuous_subtype_val.comp (C.isOpenEmbedding_branchMap i).continuous,
        tendsto_branchMap_val C i⟩⟩

theorem NodalPlaneCurve.resolve_mem_complexCurveSet (C : NodalPlaneCurve) (y : C.Normalization) :
    C.resolve y ∈ C.complexCurveSet := by
  induction y using TauCeti.PunctureFilling.induction with
  | incl x => rw [C.resolve_incl]; exact x.2.1
  | center i => rw [C.resolve_center]; exact C.sing_subset_complexCurveSet i.1.2

theorem NodalPlaneCurve.range_resolve (C : NodalPlaneCurve) :
    range C.resolve = C.complexCurveSet := by
  ext p
  refine ⟨by rintro ⟨y, rfl⟩; exact C.resolve_mem_complexCurveSet y, fun hp ↦ ?_⟩
  by_cases hs : p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F
  · exact ⟨TauCeti.PunctureFilling.center C.branchMap (⟨p, hs⟩, false), C.resolve_center _⟩
  · exact ⟨TauCeti.PunctureFilling.incl C.branchMap ⟨p, hp, hs⟩, C.resolve_incl _⟩

/-! ### Local holomorphic immersion lifts -/

/-- A local holomorphic immersion lift of `C.resolve` in a holomorphic chart centered at `y`. -/
structure NodalPlaneCurve.LocalImmersion (C : NodalPlaneCurve) (y : C.Normalization) where
  /-- Holomorphic chart in the maximal atlas of `C.Normalization`. -/
  φ : HolChart C.Normalization
  /-- `y` lies in the chart source. -/
  hy : y ∈ φ.1.source
  /-- The chart sends `y` to `0`. -/
  hφy : φ.1 y = 0
  /-- Local homogeneous coordinate lift `γ : ℂ → Fin 3 → ℂ`. -/
  γ : ℂ → Fin 3 → ℂ
  /-- Each component of `γ` is analytic at `0`. -/
  hγ_anal : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ γ z k) 0
  /-- `γ 0 ≠ 0`. -/
  hγ0_ne : γ 0 ≠ 0
  /-- `[γ 0] = C.resolve y`. -/
  hγ0_eq : Projectivization.mk ℂ (γ 0) hγ0_ne = C.resolve y
  /-- Near `0`, `γ z` lifts `C.resolve (φ.1.symm z)`. -/
  hγ_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ φ.1.target ∧ ∃ hne : γ z ≠ 0,
    C.resolve (φ.1.symm z) = Projectivization.mk ℂ (γ z) hne
  /-- `γ` is an immersion into `ℙ²(ℂ)` at `0`: `γ 0` and `deriv γ 0` are `ℂ`-linearly
  independent. -/
  hγ_li : LinearIndependent ℂ ![γ 0, deriv γ 0]

/-- Translating a holomorphic chart by a constant stays in the holomorphic maximal atlas. -/
def holChartTranslate {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ∞ M] (φ : HolChart M) (c : ℂ) :
    HolChart M :=
  ⟨φ.1.transHomeomorph (Homeomorph.subRight c), by
    rw [IsManifold.mem_maximalAtlas_iff]
    intro e he
    have hcomp := (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)).compatible_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he) φ.2
    have htr : (Homeomorph.subRight c).toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ 𝓘(ℂ, ℂ) := by
      simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, range_id, inter_univ, preimage_id_eq, id_eq]
      exact ⟨(contDiff_id.sub contDiff_const).contDiffOn,
        (contDiff_id.add contDiff_const).contDiffOn⟩
    have h1 : (e.symm ≫ₕ φ.1.transHomeomorph (Homeomorph.subRight c)) =
        (e.symm ≫ₕ φ.1) ≫ₕ (Homeomorph.subRight c).toOpenPartialHomeomorph := by
      ext x <;> simp [OpenPartialHomeomorph.trans_assoc]
    have hmem : (e.symm ≫ₕ φ.1.transHomeomorph (Homeomorph.subRight c)) ∈
        contDiffGroupoid ∞ 𝓘(ℂ, ℂ) := by
      rw [h1]
      exact (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)).trans hcomp htr
    exact ⟨by simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
      (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)).symm hmem, hmem⟩⟩

@[simp]
theorem holChartTranslate_val {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ∞ M] (φ : HolChart M) (c : ℂ) :
    (holChartTranslate φ c).1 = φ.1.transHomeomorph (Homeomorph.subRight c) := by
  unfold holChartTranslate; rfl

/-- Componentwise derivative of a function `γ : ℂ → Fin 3 → ℂ` with analytic components. -/
theorem deriv_pi_apply {γ : ℂ → Fin 3 → ℂ} {z : ℂ}
    (hγ : ∀ k : Fin 3, DifferentiableAt ℂ (fun w ↦ γ w k) z) (k : Fin 3) :
    deriv γ z k = deriv (fun w ↦ γ w k) z := by
  have hd : HasDerivAt γ (fun j ↦ deriv (fun w ↦ γ w j) z) z :=
    hasDerivAt_pi.mpr fun j ↦ (hγ j).hasDerivAt
  exact congr_fun hd.deriv k

/-- Every point `y : C.Normalization` admits a `LocalImmersion C y`. -/
theorem NodalPlaneCurve.exists_localImmersion (C : NodalPlaneCurve) (y : C.Normalization) :
    Nonempty (C.LocalImmersion y) := by
  induction y using TauCeti.PunctureFilling.induction with
  | incl x =>
    let D := mkSmoothLocalChart C x
    have hch_eq : chartAt ℂ x = D.toChart := smoothChart_eq C x
    let φ0 : HolChart C.Normalization :=
      ⟨@chartAt ℂ _ _ _ C.instChartedSpaceNormalization
          (TauCeti.PunctureFilling.incl C.branchMap x),
        IsManifold.chart_mem_maximalAtlas _⟩
    let φ := holChartTranslate φ0 D.z₀
    let γ : ℂ → Fin 3 → ℂ := fun z ↦ permVec D.σ (D.z₀ + z) (D.h (D.z₀ + z))
    have hsrc_x : TauCeti.PunctureFilling.incl C.branchMap x ∈ φ.1.source := by
      simp [φ, φ0, mem_chart_source]
    have hφx : φ.1 (TauCeti.PunctureFilling.incl C.branchMap x) = 0 := by
      have hch : chartAt ℂ x x = D.z₀ := by
        rw [hch_eq, D.toChart_apply, D.hx, permAffineChart_apply_mk, permVec_apply_zero,
          permVec_apply_two, div_one]
      simp [φ, φ0, TauCeti.PunctureFilling.chartAt_incl_apply_incl, hch]
    have hγ_anal : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ γ z k) 0 := fun k ↦ by
      have hlin : AnalyticAt ℂ (fun z : ℂ ↦ D.z₀ + z) 0 := analyticAt_const.add analyticAt_id
      have hh : AnalyticAt ℂ (fun z ↦ D.h (D.z₀ + z)) 0 := by
        have h1 : AnalyticAt ℂ D.h (D.z₀ + (0 : ℂ)) := by
          rw [add_zero]; exact D.h_anal D.z₀ (mem_ball_self D.hr)
        exact AnalyticAt.comp (g := D.h) (f := fun z : ℂ ↦ D.z₀ + z) h1 hlin
      have hk := D.σ.apply_symm_apply k
      generalize D.σ.symm k = m at hk
      subst hk
      fin_cases m
      · exact hlin.congr (Filter.Eventually.of_forall fun z ↦ by simp [γ])
      · exact hh.congr (Filter.Eventually.of_forall fun z ↦ by simp [γ])
      · exact (analyticAt_const (v := (1 : ℂ))).congr
          (Filter.Eventually.of_forall fun z ↦ by simp [γ])
    have hγ0_ne : γ 0 ≠ 0 := permVec_ne_zero D.σ _ _
    have hγ0_eq : Projectivization.mk ℂ (γ 0) hγ0_ne =
        C.resolve (TauCeti.PunctureFilling.incl C.branchMap x) := by
      simp [γ, D.hz₀, D.hx]
    have hγ_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ φ.1.target ∧ ∃ hne : γ z ≠ 0,
        C.resolve (φ.1.symm z) = Projectivization.mk ℂ (γ z) hne := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self D.hr)] with z hz
      have hzd : z + D.z₀ ∈ ball D.z₀ D.r := by
        simpa [mem_ball, dist_eq_norm] using hz
      refine ⟨?_, permVec_ne_zero D.σ _ _, ?_⟩
      · simp only [φ, holChartTranslate_val, φ0, OpenPartialHomeomorph.transHomeomorph_target,
          TauCeti.PunctureFilling.chartAt_incl_target, mem_preimage, Homeomorph.subRight_symm_apply,
          hch_eq, D.toChart_target]
        exact hzd
      · dsimp only [φ, φ0]
        rw [holChartTranslate_val, OpenPartialHomeomorph.transHomeomorph_symm_apply,
          Function.comp_apply, Homeomorph.subRight_symm_apply,
          TauCeti.PunctureFilling.chartAt_incl_symm_apply, NodalPlaneCurve.resolve_incl,
          hch_eq, D.toChart_symm_apply hzd, D.pt_val]
        simp [γ, add_comm]
    have hγ_li : LinearIndependent ℂ ![γ 0, deriv γ 0] := by
      have hdiff : ∀ k : Fin 3, DifferentiableAt ℂ (fun w ↦ γ w k) 0 :=
        fun k ↦ (hγ_anal k).differentiableAt
      have hd0 : deriv γ 0 (D.σ 0) = 1 := by
        rw [deriv_pi_apply hdiff]
        have : (fun w ↦ γ w (D.σ 0)) = fun w ↦ D.z₀ + w := by ext w; simp [γ]
        rw [this]
        exact (hasDerivAt_id (0 : ℂ)).const_add D.z₀ |>.deriv
      have hd2 : deriv γ 0 (D.σ 2) = 0 := by
        rw [deriv_pi_apply hdiff]
        have : (fun w ↦ γ w (D.σ 2)) = fun _ ↦ (1 : ℂ) := by ext w; simp [γ]
        rw [this, deriv_const]
      refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
      have h2 := congr_fun hc (D.σ 2)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, γ, permVec_apply_two, hd2, mul_one, mul_zero,
        add_zero] at h2
      have h0 := congr_fun hc (D.σ 0)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h2, zero_mul, zero_add, hd0, mul_one] at h0
      fin_cases i
      · exact h2
      · exact h0
    exact ⟨⟨φ, hsrc_x, hφx, γ, hγ_anal, hγ0_ne, hγ0_eq, hγ_ev, hγ_li⟩⟩
  | center i =>
    let D := nodeData C i.1
    let φ : HolChart C.Normalization :=
      ⟨@chartAt ℂ _ _ _ C.instChartedSpaceNormalization
          (TauCeti.PunctureFilling.center C.branchMap i),
        IsManifold.chart_mem_maximalAtlas _⟩
    let X : ℂ → ℂ := fun z ↦
      D.x₀ + ((D.a : ℂ) * ((D.ρ : ℂ) * z) +
        (D.b : ℂ) * (((D.ρ : ℂ) * z) * D.g i.2 ((D.ρ : ℂ) * z)))
    let Y : ℂ → ℂ := fun z ↦
      D.y₀ + ((D.c : ℂ) * ((D.ρ : ℂ) * z) +
        (D.d' : ℂ) * (((D.ρ : ℂ) * z) * D.g i.2 ((D.ρ : ℂ) * z)))
    let γ : ℂ → Fin 3 → ℂ := fun z ↦ permVec D.σ (X z) (Y z)
    have hsrc : TauCeti.PunctureFilling.center C.branchMap i ∈ φ.1.source := mem_chart_source ℂ _
    have hφ0 : φ.1 (TauCeti.PunctureFilling.center C.branchMap i) = 0 :=
      TauCeti.PunctureFilling.chartAt_center_apply_center C.isOpenEmbedding_branchMap i
    have hg_an : AnalyticAt ℂ (fun z ↦ D.g i.2 ((D.ρ : ℂ) * z)) 0 := by
      have h1 : AnalyticAt ℂ (D.g i.2) ((D.ρ : ℂ) * (0 : ℂ)) := by
        rw [mul_zero]; exact D.hg_anal i.2 0 (mem_ball_self D.hρ)
      exact AnalyticAt.comp (g := D.g i.2) (f := fun z : ℂ ↦ (D.ρ : ℂ) * z) h1
        (analyticAt_const.mul analyticAt_id)
    have hX_an : AnalyticAt ℂ X 0 :=
      analyticAt_const.add ((analyticAt_const.mul (analyticAt_const.mul analyticAt_id)).add
        (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).mul hg_an)))
    have hY_an : AnalyticAt ℂ Y 0 :=
      analyticAt_const.add ((analyticAt_const.mul (analyticAt_const.mul analyticAt_id)).add
        (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).mul hg_an)))
    have hγ_anal : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ γ z k) 0 := fun k ↦ by
      have hk := D.σ.apply_symm_apply k
      generalize D.σ.symm k = m at hk
      subst hk
      fin_cases m
      · simpa [γ] using hX_an
      · simpa [γ] using hY_an
      · simpa [γ] using analyticAt_const
    have hγ0_ne : γ 0 ≠ 0 := permVec_ne_zero D.σ _ _
    have hγ0_eq : Projectivization.mk ℂ (γ 0) hγ0_ne =
        C.resolve (TauCeti.PunctureFilling.center C.branchMap i) := by
      simp [γ, X, Y, D.hq]
    have hγ_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ φ.1.target ∧ ∃ hne : γ z ≠ 0,
        C.resolve (φ.1.symm z) = Projectivization.mk ℂ (γ z) hne := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      refine ⟨by simpa [φ, TauCeti.PunctureFilling.chartAt_center_target] using hz,
        permVec_ne_zero D.σ _ _, ?_⟩
      have hsymm := TauCeti.PunctureFilling.chartAt_center_symm_apply
        C.isOpenEmbedding_branchMap i ⟨z, hz⟩
      change C.resolve ((@chartAt ℂ _ _ _ C.instChartedSpaceNormalization _).symm z) = _
      rw [hsymm]
      by_cases hz0 : z = 0
      · subst hz0
        have h0 : (⟨0, hz⟩ : 𝔻) = 0 := Subtype.ext rfl
        rw [h0, TauCeti.PunctureFilling.disc_zero, NodalPlaneCurve.resolve_center]
        exact (C.resolve_center i ▸ hγ0_eq).symm
      · have hmem : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hz, hz0⟩
        have hinc : TauCeti.PunctureFilling.disc C.branchMap i ⟨z, hz⟩ =
            TauCeti.PunctureFilling.incl C.branchMap (C.branchMap i ⟨z, hmem⟩) :=
          TauCeti.PunctureFilling.disc_inclusion i ⟨z, hmem⟩
        rw [hinc, NodalPlaneCurve.resolve_incl, branchMap_val_eq, NodeBlowupChart.projPt_eq]
    have hγ_li : LinearIndependent ℂ ![γ 0, deriv γ 0] := by
      have hdiff : ∀ k : Fin 3, DifferentiableAt ℂ (fun w ↦ γ w k) 0 :=
        fun k ↦ (hγ_anal k).differentiableAt
      have hprod_d : HasDerivAt (fun w : ℂ ↦ ((D.ρ : ℂ) * w) * D.g i.2 ((D.ρ : ℂ) * w))
          ((D.ρ : ℂ) * D.slope i.2) 0 := by
        have h1 : HasDerivAt (fun w : ℂ ↦ (D.ρ : ℂ) * w) (D.ρ : ℂ) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (D.ρ : ℂ)
        have h2 := hg_an.differentiableAt.hasDerivAt
        have hmul := h1.fun_mul h2
        simpa [D.hg0 i.2] using hmul
      have hdX : deriv X 0 = (D.ρ : ℂ) * ((D.a : ℂ) + (D.b : ℂ) * D.slope i.2) := by
        have h1 : HasDerivAt (fun w : ℂ ↦ (D.a : ℂ) * ((D.ρ : ℂ) * w))
            ((D.a : ℂ) * (D.ρ : ℂ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (D.ρ : ℂ)).const_mul (D.a : ℂ)
        have h2 := hprod_d.const_mul (D.b : ℂ)
        have hX := (h1.fun_add h2).const_add D.x₀
        rw [hX.deriv]; ring
      have hdY : deriv Y 0 = (D.ρ : ℂ) * ((D.c : ℂ) + (D.d' : ℂ) * D.slope i.2) := by
        have h1 : HasDerivAt (fun w : ℂ ↦ (D.c : ℂ) * ((D.ρ : ℂ) * w))
            ((D.c : ℂ) * (D.ρ : ℂ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (D.ρ : ℂ)).const_mul (D.c : ℂ)
        have h2 := hprod_d.const_mul (D.d' : ℂ)
        have hY := (h1.fun_add h2).const_add D.y₀
        rw [hY.deriv]; ring
      have hd0 : deriv γ 0 (D.σ 0) = deriv X 0 := by
        rw [deriv_pi_apply hdiff]; congr 1; ext w; simp [γ]
      have hd1 : deriv γ 0 (D.σ 1) = deriv Y 0 := by
        rw [deriv_pi_apply hdiff]; congr 1; ext w; simp [γ]
      have hd2 : deriv γ 0 (D.σ 2) = 0 := by
        rw [deriv_pi_apply hdiff]
        have : (fun w ↦ γ w (D.σ 2)) = fun _ ↦ (1 : ℂ) := by ext w; simp [γ]
        rw [this, deriv_const]
      have hXY_ne : deriv X 0 ≠ 0 ∨ deriv Y 0 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        rw [hdX, hdY] at hboth
        have hρ_ne : (D.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.hρ.ne'
        have h1 := (mul_eq_zero.mp hboth.1).resolve_left hρ_ne
        have h2 := (mul_eq_zero.mp hboth.2).resolve_left hρ_ne
        have hdet : ((D.a * D.d' - D.b * D.c : ℝ) : ℂ) = 0 := by
          push_cast
          linear_combination (D.d' : ℂ) * h1 - (D.b : ℂ) * h2
        exact D.hdetM (Complex.ofReal_eq_zero.mp hdet)
      refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
      have h2 := congr_fun hc (D.σ 2)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, γ, permVec_apply_two, hd2, mul_one, mul_zero,
        add_zero] at h2
      have hc1 : c 1 = 0 := by
        rcases hXY_ne with hx | hy
        · have h0 := congr_fun hc (D.σ 0)
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h2, zero_mul, zero_add, hd0] at h0
          exact (mul_eq_zero.mp h0).resolve_right hx
        · have h1 := congr_fun hc (D.σ 1)
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h2, zero_mul, zero_add, hd1] at h1
          exact (mul_eq_zero.mp h1).resolve_right hy
      fin_cases m
      · exact h2
      · exact hc1
    exact ⟨⟨φ, hsrc, hφ0, γ, hγ_anal, hγ0_ne, hγ0_eq, hγ_ev, hγ_li⟩⟩

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
