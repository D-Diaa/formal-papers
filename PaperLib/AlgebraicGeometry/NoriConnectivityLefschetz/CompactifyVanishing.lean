/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SmoothAvoidance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Relative Homeomorphisms and Product Compactification Cohomology Vanishing

This module extends the smooth-avoidance vanishing theorems of `SmoothAvoidance` to closed relative
homeomorphisms and product compactifications inside `SphereComp E × closedBall (0 : F) R`.

## Main declarations

* `PaperLib.AlgebraicGeometry.isIso_nbhdCohomologyMap_of_closed_relHomeo`: closed relative
  homeomorphism invariance of neighborhood cohomology `ℋ^n(X; A, B)`.
* `PaperLib.AlgebraicGeometry.prodClosedCompactify`,
  `PaperLib.AlgebraicGeometry.mem_prodClosedCompactify`,
  `PaperLib.AlgebraicGeometry.isClosed_prodClosedCompactify`: closed compactification of
  `Z ⊆ E × F` inside `SphereComp E × closedBall (0 : F) R` obtained by adjoining
  `{∞} × closedBall (0 : F) R`, together with its membership and closedness API.
* `PaperLib.AlgebraicGeometry.isZero_nbhdCohomology_prodClosedCompactify_of_coveredByDiff`,
  `PaperLib.AlgebraicGeometry.isZero_nbhdCohomology_prodClosedCompactify_pair_of_coveredByDiff`,
  and
  `PaperLib.AlgebraicGeometry.isZero_nbhdCohomology_prodClosedCompactify_diff_of_coveredByDiff`:
  vanishing of neighborhood cohomology for bounded closed subsets (and closed pairs or
  differences) covered by differentiable maps of low dimension, via excision of an outer radial
  collar and a smooth radial diffeomorphism onto `SphereComp (E × F)`.
-/

public section

noncomputable section

open CategoryTheory Limits Topology AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section ProductCompactify

/-- Homeomorphism `E ≃ₜ {sphereInfty E}ᶜ` whose forward map is `stereoIncl E`. -/
private def stereoFinHomeo (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E ≃ₜ ({sphereInfty E}ᶜ : Set (SphereComp E)) :=
  (isOpenEmbedding_stereoIncl E).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_stereoIncl E))

private lemma stereoFinHomeo_apply_val {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ((stereoFinHomeo E v : ({sphereInfty E}ᶜ : Set (SphereComp E))) : SphereComp E) =
      stereoIncl E v := rfl

private lemma stereoIncl_stereoFinHomeo_symm {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ({sphereInfty E}ᶜ : Set (SphereComp E))) :
    stereoIncl E ((stereoFinHomeo E).symm p) = p.1 := by
  rw [← stereoFinHomeo_apply_val, Homeomorph.apply_symm_apply]

private lemma stereoFinHomeo_symm_stereoIncl {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (h : stereoIncl E v ≠ sphereInfty E) :
    (stereoFinHomeo E).symm ⟨stereoIncl E v, h⟩ = v := by
  have heq : (⟨stereoIncl E v, h⟩ : ({sphereInfty E}ᶜ : Set (SphereComp E))) = stereoFinHomeo E v :=
    Subtype.ext (stereoFinHomeo_apply_val v).symm
  rw [heq, Homeomorph.symm_apply_apply]

/-- **Closed relative homeomorphism invariance of neighborhood cohomology**: if `q : X ⟶ Y` is a
continuous map from a compact space `X` to a Hausdorff space `Y` with subsets `A ⊆ X`, `A' ⊆ Y`
and closed `B ⊆ X`, `B' ⊆ Y` such that `q ⁻¹' A' = A`, `q ⁻¹' B' = B`, and `q` restricts to a
homeomorphism `Bᶜ ≃ₜ B'ᶜ`, then `nbhdCohomologyMap q` is an isomorphism in every degree. -/
theorem isIso_nbhdCohomologyMap_of_closed_relHomeo {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space Y]
    {A B : Set X} {A' B' : Set Y} (hB : IsClosed B) (hB' : IsClosed B')
    (q : X ⟶ Y) (hA : q ⁻¹' A' = A) (hBpre : q ⁻¹' B' = B)
    (e : ↥(Bᶜ) ≃ₜ ↥(B'ᶜ)) (he : ∀ x : ↥(Bᶜ), (e x).1 = q x.1) (n : ℕ) :
    IsIso (nbhdCohomologyMap q (hA.ge : Set.MapsTo q A A')
      (hBpre.ge : Set.MapsTo q B B') n) := by
  have hmapsA : Set.MapsTo q A A' := hA.ge
  have hmapsB : Set.MapsTo q B B' := hBpre.ge
  have hclosed : IsClosedMap q := q.hom.continuous.isClosedMap
  have hcomap_iso : ∀ Q : OpenNhdPair Y A' B',
      IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (Q.comapPair q hmapsA hmapsB) n) := by
    intro Q
    let P := Q.comap q hmapsA hmapsB
    have hV_sub_P : P.V \ B ⊆ P.U \ B := Set.sdiff_subset_sdiff_left P.V_subset_U
    have hV_sub_Q : Q.V \ B' ⊆ Q.U \ B' := Set.sdiff_subset_sdiff_left Q.V_subset_U
    let inclL : TopPair.ofInclusion hV_sub_P ⟶ TopPair.ofInclusion P.V_subset_U :=
      TopPair.ofInclusionMap hV_sub_P P.V_subset_U
        ⟨fun x ↦ ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩ fun _ hx ↦ hx.1
    let inclR : TopPair.ofInclusion hV_sub_Q ⟶ TopPair.ofInclusion Q.V_subset_U :=
      TopPair.ofInclusionMap hV_sub_Q Q.V_subset_U
        ⟨fun y ↦ ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩ fun _ hy ↦ hy.1
    have hfstL : ∀ x : ↥(P.U \ B), (TopPair.Hom.fst inclL x).1 = x.1 := fun x ↦
      ofInclusionMap_fst_val hV_sub_P P.V_subset_U _ _ x
    have hfstR : ∀ y : ↥(Q.U \ B'), (TopPair.Hom.fst inclR y).1 = y.1 := fun y ↦
      ofInclusionMap_fst_val hV_sub_Q Q.V_subset_U _ _ y
    have hisoL : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        inclL n) := by
      have hf_open : IsOpenEmbedding (TopPair.Hom.fst inclL) := by
        have hcomp : Subtype.val ∘ TopPair.Hom.fst inclL = (Subtype.val : ↥(P.U \ B) → X) :=
          funext hfstL
        have h1 : IsOpenEmbedding (Subtype.val ∘ TopPair.Hom.fst inclL) := by
          rw [hcomp]; exact (P.isOpen_U.sdiff hB).isOpenEmbedding_subtypeVal
        exact (P.isOpen_U.isOpenEmbedding_subtypeVal.of_comp_iff _).1 h1
      refine TopPair.isIso_singularCohomologyMap_of_open_cover inclL hf_open.isEmbedding
        (fun x hx ↦ by
          obtain ⟨⟨y, hyV⟩, hy_eq⟩ := hx
          have hxV : x.1 ∈ P.V := by
            rw [← hfstL x, ← congrArg Subtype.val hy_eq]; exact hyV
          exact ⟨⟨x.1, hxV, x.2.2⟩, Subtype.ext rfl⟩)
        ![Subtype.val ⁻¹' P.V, Set.range (TopPair.Hom.fst inclL)] ?_ ?_ ?_ n
      · intro i; fin_cases i
        · exact P.isOpen_V.preimage continuous_subtype_val
        · exact hf_open.isOpen_range
      · refine Set.eq_univ_of_forall fun ⟨x, hxU⟩ ↦ ?_
        by_cases hxB : x ∈ B
        · exact Set.mem_iUnion.2 ⟨0, P.subset_V hxB⟩
        · exact Set.mem_iUnion.2 ⟨1, ⟨x, hxU, hxB⟩, Subtype.ext (hfstL ⟨x, hxU, hxB⟩)⟩
      · intro i; fin_cases i
        · exact Or.inl fun x hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
        · exact Or.inr Set.Subset.rfl
    have hisoR : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        inclR n) := by
      have hf_open : IsOpenEmbedding (TopPair.Hom.fst inclR) := by
        have hcomp : Subtype.val ∘ TopPair.Hom.fst inclR = (Subtype.val : ↥(Q.U \ B') → Y) :=
          funext hfstR
        have h1 : IsOpenEmbedding (Subtype.val ∘ TopPair.Hom.fst inclR) := by
          rw [hcomp]; exact (Q.isOpen_U.sdiff hB').isOpenEmbedding_subtypeVal
        exact (Q.isOpen_U.isOpenEmbedding_subtypeVal.of_comp_iff _).1 h1
      refine TopPair.isIso_singularCohomologyMap_of_open_cover inclR hf_open.isEmbedding
        (fun y hy ↦ by
          obtain ⟨⟨z, hzV⟩, hz_eq⟩ := hy
          have hyV : y.1 ∈ Q.V := by
            rw [← hfstR y, ← congrArg Subtype.val hz_eq]; exact hzV
          exact ⟨⟨y.1, hyV, y.2.2⟩, Subtype.ext rfl⟩)
        ![Subtype.val ⁻¹' Q.V, Set.range (TopPair.Hom.fst inclR)] ?_ ?_ ?_ n
      · intro i; fin_cases i
        · exact Q.isOpen_V.preimage continuous_subtype_val
        · exact hf_open.isOpen_range
      · refine Set.eq_univ_of_forall fun ⟨y, hyU⟩ ↦ ?_
        by_cases hyB : y ∈ B'
        · exact Set.mem_iUnion.2 ⟨0, Q.subset_V hyB⟩
        · exact Set.mem_iUnion.2 ⟨1, ⟨y, hyU, hyB⟩, Subtype.ext (hfstR ⟨y, hyU, hyB⟩)⟩
      · intro i; fin_cases i
        · exact Or.inl fun y hy ↦ ⟨⟨y.1, hy⟩, Subtype.ext rfl⟩
        · exact Or.inr Set.Subset.rfl
    have hq_mem : ∀ x : ↥(P.U \ B), q x.1 ∈ Q.U \ B' := fun x ↦
      ⟨x.2.1, fun hB'q ↦ x.2.2 (hBpre ▸ hB'q)⟩
    have hqinv_mem : ∀ y : ↥(Q.U \ B'), (e.symm ⟨y.1, y.2.2⟩).1 ∈ P.U \ B := fun y ↦ by
      have hqe : q (e.symm ⟨y.1, y.2.2⟩).1 = y.1 := by
        rw [← he (e.symm ⟨y.1, y.2.2⟩), e.apply_symm_apply]
      exact ⟨show q (e.symm ⟨y.1, y.2.2⟩).1 ∈ Q.U by rw [hqe]; exact y.2.1,
        (e.symm ⟨y.1, y.2.2⟩).2⟩
    let qResHom : TopPair.ofInclusion hV_sub_P ⟶ TopPair.ofInclusion hV_sub_Q :=
      TopPair.ofInclusionMap hV_sub_P hV_sub_Q
        ⟨fun x ↦ ⟨q x.1, hq_mem x⟩, (q.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
        fun x hx ↦ ⟨hx.1, fun hB'q ↦ hx.2 (hBpre ▸ hB'q)⟩
    let qResInv : TopPair.ofInclusion hV_sub_Q ⟶ TopPair.ofInclusion hV_sub_P :=
      TopPair.ofInclusionMap hV_sub_Q hV_sub_P
        ⟨fun y ↦ ⟨(e.symm ⟨y.1, y.2.2⟩).1, hqinv_mem y⟩,
          (continuous_subtype_val.comp (e.symm.continuous.comp
            (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
        fun y hy ↦ by
          have hqe : q (e.symm ⟨y.1, y.2.2⟩).1 = y.1 := by
            rw [← he (e.symm ⟨y.1, y.2.2⟩), e.apply_symm_apply]
          exact ⟨show q (e.symm ⟨y.1, y.2.2⟩).1 ∈ Q.V by rw [hqe]; exact hy.1,
            (e.symm ⟨y.1, y.2.2⟩).2⟩
    have hq_fst : ∀ x : ↥(P.U \ B), (TopPair.Hom.fst qResHom x).1 = q x.1 := fun x ↦
      ofInclusionMap_fst_val hV_sub_P hV_sub_Q _ _ x
    have hqi_fst : ∀ y : ↥(Q.U \ B'), (TopPair.Hom.fst qResInv y).1 = (e.symm ⟨y.1, y.2.2⟩).1 :=
      fun y ↦ ofInclusionMap_fst_val hV_sub_Q hV_sub_P _ _ y
    let qRes : TopPair.ofInclusion hV_sub_P ≅ TopPair.ofInclusion hV_sub_Q :=
      { hom := qResHom
        inv := qResInv
        hom_inv_id := topPair_ofInclusion_hom_ext fun x ↦ by
          have h1 : (TopPair.Hom.fst qResInv (TopPair.Hom.fst qResHom x)).1 =
              (e.symm ⟨(TopPair.Hom.fst qResHom x).1, (TopPair.Hom.fst qResHom x).2.2⟩).1 :=
            hqi_fst (TopPair.Hom.fst qResHom x)
          have h2 : (⟨(TopPair.Hom.fst qResHom x).1, (TopPair.Hom.fst qResHom x).2.2⟩ :
              ↥(B'ᶜ)) = e ⟨x.1, x.2.2⟩ :=
            Subtype.ext ((hq_fst x).trans (he ⟨x.1, x.2.2⟩).symm)
          exact h1.trans (by rw [h2, e.symm_apply_apply]; rfl)
        inv_hom_id := topPair_ofInclusion_hom_ext fun y ↦ by
          have h1 : (TopPair.Hom.fst qResHom (TopPair.Hom.fst qResInv y)).1 =
              q (TopPair.Hom.fst qResInv y).1 := hq_fst (TopPair.Hom.fst qResInv y)
          have h2 : (TopPair.Hom.fst qResInv y).1 = (e.symm ⟨y.1, y.2.2⟩).1 := hqi_fst y
          exact h1.trans ((congrArg q h2).trans ((he (e.symm ⟨y.1, y.2.2⟩)).symm.trans
            (congrArg Subtype.val (e.apply_symm_apply ⟨y.1, y.2.2⟩)))) }
    have hsq : inclL ≫ Q.comapPair q hmapsA hmapsB = qRes.hom ≫ inclR :=
      topPair_ofInclusion_hom_ext fun x ↦ by
        have hL := (OpenNhdPair.comapPair_fst_apply q hmapsA hmapsB Q
          (TopPair.Hom.fst inclL x)).trans (congrArg q (hfstL x))
        have hR := (hfstR (TopPair.Hom.fst qResHom x)).trans (hq_fst x)
        exact hL.trans hR.symm
    have hco : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (Q.comapPair q hmapsA hmapsB) n ≫ TopPair.singularCohomologyMap inclL n =
        TopPair.singularCohomologyMap inclR n ≫ TopPair.singularCohomologyMap qRes.hom n := by
      rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp, hsq]
    have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        qRes.hom n) :=
      ⟨TopPair.singularCohomologyMap qRes.inv n,
        by
          rw [← TopPair.singularCohomologyMap_comp, qRes.inv_hom_id,
            TopPair.singularCohomologyMap_id],
        by
          rw [← TopPair.singularCohomologyMap_comp, qRes.hom_inv_id,
            TopPair.singularCohomologyMap_id]⟩
    have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (Q.comapPair q hmapsA hmapsB) n ≫ TopPair.singularCohomologyMap inclL n) := by
      rw [hco]; infer_instance
    exact IsIso.of_isIso_comp_right _
      (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) inclL n)
  have hcof : ∀ P : OpenNhdPair X A B,
      ∃ Q : OpenNhdPair Y A' B', P ≤ Q.comap q hmapsA hmapsB := by
    intro P
    let U' : Set Y := (q '' P.Uᶜ)ᶜ
    let V' : Set Y := (q '' P.Vᶜ)ᶜ
    have hU' : IsOpen U' := (hclosed _ P.isOpen_U.isClosed_compl).isOpen_compl
    have hV' : IsOpen V' := (hclosed _ P.isOpen_V.isClosed_compl).isOpen_compl
    have hAU' : A' ⊆ U' := by
      rintro y hyA' ⟨x, hxUc, rfl⟩
      exact hxUc (P.subset_U (hA ▸ hyA'))
    have hBV' : B' ⊆ V' := by
      rintro y hyB' ⟨x, hxVc, rfl⟩
      exact hxVc (P.subset_V (hBpre ▸ hyB'))
    have hV'U' : V' ⊆ U' :=
      Set.compl_subset_compl.2 (Set.image_mono (Set.compl_subset_compl.2 P.V_subset_U))
    exact ⟨⟨U', V', hU', hV', hAU', hBV', hV'U'⟩,
      ⟨fun x hxU' ↦ by_contra fun hxUc ↦ hxU' ⟨x, hxUc, rfl⟩,
        fun x hxV' ↦ by_contra fun hxVc ↦ hxV' ⟨x, hxVc, rfl⟩⟩⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x₁ x₂ hx
    have hsub : nbhdCohomologyMap q hmapsA hmapsB n (x₁ - x₂) = 0 := by
      rw [map_sub, hx, sub_self]
    obtain ⟨Q, _, α, hα⟩ := exists_nbhdCohomologyι_eq (x₁ - x₂) (⊥ : OpenNhdPair Y A' B')
    rw [← hα] at hsub
    have h1 := ConcreteCategory.congr_hom (nbhdCohomologyι_map q hmapsA hmapsB n Q) α
    rw [ConcreteCategory.comp_apply, hsub] at h1
    obtain ⟨P, hQP, hP0⟩ := (nbhdCohomologyι_eq_zero_iff _).1 h1.symm
    obtain ⟨Q', hPQ'⟩ := hcof P
    let Q'' := Q ⊔ Q'
    have hQQ'' : Q ≤ Q'' := le_sup_left
    have hQ'Q'' : Q'.comap q hmapsA hmapsB ≤ Q''.comap q hmapsA hmapsB :=
      OpenNhdPair.comap_mono q hmapsA hmapsB le_sup_right
    have hPQ'' : Q.comap q hmapsA hmapsB ≤ Q''.comap q hmapsA hmapsB :=
      hQP.trans (hPQ'.trans hQ'Q'')
    have hcomm : Q''.comapPair q hmapsA hmapsB ≫ OpenNhdPair.inclMap hQQ'' =
        OpenNhdPair.inclMap hPQ'' ≫ Q.comapPair q hmapsA hmapsB :=
      topPair_ofInclusion_hom_ext fun x ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.comapPair_fst_apply,
          OpenNhdPair.inclMap_fst_apply]
    have h0' : TopPair.singularCohomologyMap (Q''.comapPair q hmapsA hmapsB) n
        (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQQ'') n α) = 0 := by
      rw [← TopPair.singularCohomologyMap_comp_apply, hcomm,
        TopPair.singularCohomologyMap_comp_apply]
      have hfac : OpenNhdPair.inclMap hPQ'' =
          OpenNhdPair.inclMap (hPQ'.trans hQ'Q'') ≫ OpenNhdPair.inclMap hQP :=
        (OpenNhdPair.inclMap_comp hQP (hPQ'.trans hQ'Q'')).symm
      rw [hfac, TopPair.singularCohomologyMap_comp_apply]
      exact (congrArg _ hP0).trans (map_zero _)
    have hα0 : TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQQ'') n α = 0 :=
      ((ConcreteCategory.isIso_iff_bijective _).1 (hcomap_iso Q'')).1 (by rw [h0', map_zero])
    have hdiff0 : x₁ - x₂ = 0 := by
      rw [← hα]
      exact (nbhdCohomologyι_eq_zero_iff α).2 ⟨Q'', hQQ'', hα0⟩
    exact sub_eq_zero.1 hdiff0
  · intro y
    obtain ⟨P, _, β, rfl⟩ := exists_nbhdCohomologyι_eq y (⊥ : OpenNhdPair X A B)
    obtain ⟨Q, hPQ⟩ := hcof P
    obtain ⟨α, hα⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 (hcomap_iso Q)).2
      (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPQ) n β)
    refine ⟨nbhdCohomologyι n Q α, ?_⟩
    have h1 := ConcreteCategory.congr_hom (nbhdCohomologyι_map q hmapsA hmapsB n Q) α
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
    rw [h1, hα]
    exact ConcreteCategory.congr_hom (singularCohomologyMap_comp_nbhdCohomologyι n hPQ) β

/-- The radial diffeomorphism `Metric.ball (0 : F) R₁ → F`, `y ↦ (1 - ‖y‖² / R₁²)⁻¹ • y`. -/
private def radialBallToSpace {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R₁ : ℝ) (y : F) : F :=
  (1 - ‖y‖ ^ 2 / R₁ ^ 2)⁻¹ • y

/-- Smooth inverse `F → Metric.ball (0 : F) R₁` of `radialBallToSpace`. -/
private def radialSpaceToBall {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R₁ : ℝ) (w : F) : F :=
  (2 / (1 + Real.sqrt (1 + 4 * ‖w‖ ^ 2 / R₁ ^ 2))) • w

private lemma continuous_radialSpaceToBall {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R₁ : ℝ) : Continuous (radialSpaceToBall (F := F) R₁) := by
  change Continuous fun w : F ↦ (2 / (1 + Real.sqrt (1 + 4 * ‖w‖ ^ 2 / R₁ ^ 2))) • w
  have hrad : Continuous (fun w : F ↦ Real.sqrt (1 + 4 * ‖w‖ ^ 2 / R₁ ^ 2)) :=
    (continuous_const.add ((continuous_const.mul (continuous_norm.pow 2)).div_const _)).sqrt
  exact (continuous_const.div (continuous_const.add hrad) fun w ↦
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)).ne').smul continuous_id

private lemma norm_radialSpaceToBall_lt {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R₁ : ℝ} (hR₁ : 0 < R₁) (w : F) : ‖radialSpaceToBall R₁ w‖ < R₁ := by
  simp only [radialSpaceToBall, norm_smul, Real.norm_eq_abs]
  have hden : 0 < 1 + Real.sqrt (1 + 4 * ‖w‖ ^ 2 / R₁ ^ 2) := by positivity
  rw [abs_of_pos (div_pos two_pos hden), div_mul_eq_mul_div, div_lt_iff₀ hden]
  have hsq : (2 * ‖w‖ / R₁) ^ 2 < 1 + 4 * ‖w‖ ^ 2 / R₁ ^ 2 := by
    rw [div_pow, mul_pow]; norm_num
  have hlt : 2 * ‖w‖ / R₁ < Real.sqrt (1 + 4 * ‖w‖ ^ 2 / R₁ ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖w‖ / R₁)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hmul : 2 * ‖w‖ < R₁ * Real.sqrt (1 + 4 * ‖w‖ ^ 2 / R₁ ^ 2) := by
    rw [div_lt_iff₀ hR₁] at hlt; linarith
  linarith

private lemma radialBallToSpace_radialSpaceToBall {F : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R₁ : ℝ} (hR₁ : 0 < R₁) (w : F) :
    radialBallToSpace R₁ (radialSpaceToBall R₁ w) = w := by
  let a := 1 + Real.sqrt (1 + 4 * ‖w‖ ^ 2 / R₁ ^ 2)
  have ha : 0 < a := by positivity
  have hsq : (a - 1) ^ 2 = 1 + 4 * ‖w‖ ^ 2 / R₁ ^ 2 := by
    dsimp only [a]; rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]
  have h4 : 4 * ‖w‖ ^ 2 / R₁ ^ 2 = a * (a - 2) := by linarith
  have hsb : radialSpaceToBall R₁ w = (2 / a) • w := rfl
  have hnorm : ‖radialSpaceToBall R₁ w‖ ^ 2 / R₁ ^ 2 = (a - 2) / a := by
    rw [hsb, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos ha), mul_pow, div_pow]
    have ha0 : a ≠ 0 := ha.ne'
    have hR0 : R₁ ^ 2 ≠ 0 := (pow_pos hR₁ 2).ne'
    calc
      (2 ^ 2 / a ^ 2 * ‖w‖ ^ 2) / R₁ ^ 2
        = (4 * ‖w‖ ^ 2 / R₁ ^ 2) / a ^ 2 := by field_simp; ring
      _ = (a * (a - 2)) / a ^ 2 := by rw [h4]
      _ = (a - 2) / a := by field_simp
  simp only [radialBallToSpace, hnorm]
  have h1 : 1 - (a - 2) / a = 2 / a := by field_simp [ha.ne']; ring
  rw [h1, hsb, smul_smul]
  have hmul : (2 / a)⁻¹ * (2 / a) = 1 := inv_mul_cancel₀ (div_pos two_pos ha).ne'
  rw [hmul, one_smul]

private lemma radialSpaceToBall_radialBallToSpace {F : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R₁ : ℝ} (hR₁ : 0 < R₁)
    {y : F} (hy : ‖y‖ < R₁) :
    radialSpaceToBall R₁ (radialBallToSpace R₁ y) = y := by
  let u := 1 - ‖y‖ ^ 2 / R₁ ^ 2
  have hu : 0 < u := by
    dsimp only [u]
    rw [sub_pos, div_lt_one (pow_pos hR₁ 2)]
    exact sq_lt_sq.2 (by rwa [abs_of_nonneg (norm_nonneg y), abs_of_pos hR₁])
  have hu1 : u ≤ 1 := sub_le_self 1 (by positivity)
  have h2u : 0 < 2 - u := by linarith
  have hbs : radialBallToSpace R₁ y = u⁻¹ • y := rfl
  have hnorm : ‖radialBallToSpace R₁ y‖ = u⁻¹ * ‖y‖ := by
    rw [hbs, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu)]
  have hrad : 1 + 4 * ‖radialBallToSpace R₁ y‖ ^ 2 / R₁ ^ 2 = ((2 - u) / u) ^ 2 := by
    rw [hnorm, mul_pow, inv_pow]
    have hy2 : ‖y‖ ^ 2 / R₁ ^ 2 = 1 - u := by dsimp only [u]; ring
    have hu0 : u ≠ 0 := hu.ne'
    have hR0 : R₁ ^ 2 ≠ 0 := (pow_pos hR₁ 2).ne'
    calc
      1 + 4 * ((u ^ 2)⁻¹ * ‖y‖ ^ 2) / R₁ ^ 2
        = 1 + 4 * (u ^ 2)⁻¹ * (‖y‖ ^ 2 / R₁ ^ 2) := by ring
      _ = 1 + 4 * (u ^ 2)⁻¹ * (1 - u) := by rw [hy2]
      _ = ((2 - u) / u) ^ 2 := by field_simp; ring
  simp only [radialSpaceToBall, hrad, Real.sqrt_sq (div_pos h2u hu).le]
  have hden : 1 + (2 - u) / u = 2 / u := by field_simp [hu.ne']; ring
  rw [hden, hbs, smul_smul]
  have hmul : 2 / (2 / u) * u⁻¹ = 1 := by field_simp [hu.ne']
  rw [hmul, one_smul]

private lemma differentiableOn_radialBallToSpace {F : Type 0}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {R₁ : ℝ} (hR₁ : 0 < R₁) :
    DifferentiableOn ℝ (radialBallToSpace R₁) (Metric.ball (0 : F) R₁) := by
  have hsq : Differentiable ℝ (fun y : F ↦ ‖y‖ ^ 2) := by
    have : (fun y : F ↦ ‖y‖ ^ 2) = fun y ↦ @inner ℝ F _ y y := by
      ext y; exact (real_inner_self_eq_norm_sq y).symm
    rw [this]
    exact differentiable_id.inner ℝ differentiable_id
  have hq : Differentiable ℝ (fun y : F ↦ ‖y‖ ^ 2 / R₁ ^ 2) := by
    simpa only [div_eq_mul_inv] using hsq.mul_const (R₁ ^ 2)⁻¹
  have hden : DifferentiableOn ℝ (fun y : F ↦ (1 - ‖y‖ ^ 2 / R₁ ^ 2)⁻¹)
      (Metric.ball (0 : F) R₁) :=
    ((differentiableOn_const 1).sub hq.differentiableOn).inv fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy
      have : ‖y‖ ^ 2 / R₁ ^ 2 < 1 := by
        rw [div_lt_one (pow_pos hR₁ 2)]
        exact sq_lt_sq.2 (by rwa [abs_of_nonneg (norm_nonneg y), abs_of_pos hR₁])
      change 1 - ‖y‖ ^ 2 / R₁ ^ 2 ≠ 0
      linarith
  exact hden.smul differentiableOn_id

/-- The closed compactification of `Z ⊆ E × F` inside `SphereComp E × closedBall (0 : F) R`,
obtained by adjoining `{∞} × closedBall (0 : F) R`. -/
def prodClosedCompactify (E : Type 0) (F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (R : ℝ) (Z : Set (E × F)) :
    Set (SphereComp E × ↥(Metric.closedBall (0 : F) R)) :=
  { p | (∃ v : E, p.1 = stereoIncl E v ∧ (v, p.2.1) ∈ Z) ∨ p.1 = sphereInfty E }

/-- Membership in `prodClosedCompactify E F R Z` holds iff either the first coordinate lies in `E`
with the pair in `Z`, or the first coordinate is `sphereInfty E`. -/
lemma mem_prodClosedCompactify {E : Type 0} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {R : ℝ} {Z : Set (E × F)}
    {p : SphereComp E × ↥(Metric.closedBall (0 : F) R)} :
    p ∈ prodClosedCompactify E F R Z ↔
      (∃ v : E, p.1 = stereoIncl E v ∧ (v, p.2.1) ∈ Z) ∨ p.1 = sphereInfty E :=
  Iff.rfl

/-- If `Z ⊆ E × F` is closed, then `prodClosedCompactify E F R Z` is closed in
`SphereComp E × Metric.closedBall (0 : F) R`. -/
lemma isClosed_prodClosedCompactify {E : Type 0} {F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {R : ℝ} {Z : Set (E × F)} (hZ : IsClosed Z) :
    IsClosed (prodClosedCompactify E F R Z) := by
  rw [← isOpen_compl_iff]
  have hEq : (prodClosedCompactify E F R Z)ᶜ =
      Prod.map (stereoIncl E) id ''
        { x : E × ↥(Metric.closedBall (0 : F) R) | (x.1, x.2.1) ∈ Zᶜ } := by
    ext ⟨p, y⟩
    constructor
    · intro hnot
      have hne : p ≠ sphereInfty E := fun hinf ↦ hnot (Or.inr hinf)
      obtain ⟨v, rfl⟩ : p ∈ Set.range (stereoIncl E) := by rw [range_stereoIncl]; exact hne
      exact ⟨(v, y), fun hZmem ↦ hnot (Or.inl ⟨v, rfl, hZmem⟩), rfl⟩
    · rintro ⟨⟨v, y'⟩, hnotZ, hEq⟩ (⟨w, hw, hwZ⟩ | hinf)
      · have hp : stereoIncl E v = p := congrArg Prod.fst hEq
        have hy : y' = y := congrArg Prod.snd hEq
        have hvw : v = w := (isOpenEmbedding_stereoIncl E).injective (hp.trans hw)
        exact hnotZ (hvw ▸ hy ▸ hwZ)
      · exact stereoIncl_ne_infty E v ((congrArg Prod.fst hEq).trans hinf)
  rw [hEq]
  have hopen : IsOpen { x : E × ↥(Metric.closedBall (0 : F) R) | (x.1, x.2.1) ∈ Zᶜ } :=
    hZ.isOpen_compl.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact ((isOpenEmbedding_stereoIncl E).prodMap IsOpenEmbedding.id).isOpenMap _ hopen

/-- **Product compactification vanishing**: if `Z ⊆ E × F` is closed, bounded in `F` by `R₀ < R`,
`CoveredByDiff Z m`, `m < p`, and `p + 2 ≤ dim_ℝ E + dim_ℝ F`, then
`ℋ^p(SphereComp E × closedBall 0 R; prodClosedCompactify E F R Z, {∞} × closedBall 0 R) = 0`. -/
theorem isZero_nbhdCohomology_prodClosedCompactify_of_coveredByDiff
    {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R)
    {Z : Set (E × F)} (hZ : IsClosed Z) (hZb : ∀ x ∈ Z, ‖x.2‖ ≤ R₀)
    {m p : ℕ} (hcov : CoveredByDiff Z m)
    (hmp : m < p) (hp : p + 2 ≤ Module.finrank ℝ E + Module.finrank ℝ F) :
    IsZero (nbhdCohomology (TopCat.of (SphereComp E × ↥(Metric.closedBall (0 : F) R)))
      (prodClosedCompactify E F R Z)
      ({sphereInfty E} ×ˢ (Set.univ : Set ↥(Metric.closedBall (0 : F) R))) p) := by
  let R₁ : ℝ := (R₀ + R) / 2
  have hR₀R₁ : R₀ < R₁ := by dsimp only [R₁]; linarith
  have hR₁pos : 0 < R₁ := lt_trans hR₀ hR₀R₁
  have hR₁R : R₁ < R := by dsimp only [R₁]; linarith
  let B_R := Metric.closedBall (0 : F) R
  have : CompactSpace ↥B_R := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R)
  let X : TopCat.{0} := TopCat.of (SphereComp E × ↥B_R)
  let E' := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let eE : E ≃L[ℝ] E' :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm.toContinuousLinearEquiv
  let EF := WithLp 2 (E' × F)
  let Y : TopCat.{0} := TopCat.of (SphereComp EF)
  let A : Set X := prodClosedCompactify E F R Z
  let B : Set X := {sphereInfty E} ×ˢ Set.univ
  let D : Set X := Set.univ ×ˢ {y : ↥B_R | R₁ ≤ ‖y.1‖}
  have hA_cl : IsClosed A := isClosed_prodClosedCompactify hZ
  have hB_cl : IsClosed B := isClosed_singleton.prod isClosed_univ
  have hD_cl : IsClosed D :=
    isClosed_univ.prod (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val))
  have hAD : A ∩ D ⊆ B := by
    rintro ⟨q, y⟩ ⟨(⟨v, _, hvZ⟩ | hinf), ⟨_, hyR₁⟩⟩
    · dsimp only at hvZ hyR₁
      have hle : ‖y.1‖ ≤ R₀ := hZb (v, y.1) hvZ
      have hge : R₁ ≤ ‖y.1‖ := hyR₁
      exfalso; linarith
    · exact ⟨hinf, trivial⟩
  have hexc : IsIso (nbhdCohomologyRes (X := X) (A := A) (B := B) (A' := A ∪ D) (B' := B ∪ D)
      Set.subset_union_left Set.subset_union_left p) :=
    isIso_nbhdCohomologyMap_excision hA_cl hB_cl hD_cl
      (fun ⟨_, _⟩ ⟨hinf, _⟩ ↦ Or.inr hinf) hAD p
  let toL2 : (E × F) ≃L[ℝ] EF :=
    (eE.prodCongr (ContinuousLinearEquiv.refl ℝ F)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ E' F).symm
  let ψ : E × F → EF := fun x ↦ toL2 (x.1, radialBallToSpace R₁ x.2)
  let Z' : Set EF := ψ '' Z
  have hZ'_cl : IsClosed Z' := by
    have hpre : Z' = (fun w : EF ↦ ((toL2.symm w).1,
        radialSpaceToBall R₁ (toL2.symm w).2)) ⁻¹' Z := by
      ext w
      let v := (toL2.symm w).1
      let u := (toL2.symm w).2
      have hw_eq : w = toL2 (v, u) := (toL2.apply_symm_apply w).symm
      constructor
      · rintro ⟨⟨v₀, y₀⟩, hy₀Z, heq⟩
        have heq' : (v₀, radialBallToSpace R₁ y₀) = (v, u) :=
          toL2.injective (heq.trans hw_eq)
        have hv : v₀ = v := congrArg Prod.fst heq'
        have hu : radialBallToSpace R₁ y₀ = u := congrArg Prod.snd heq'
        have hy₀ : ‖y₀‖ < R₁ := lt_of_le_of_lt (hZb _ hy₀Z) hR₀R₁
        change (v, radialSpaceToBall R₁ u) ∈ Z
        rw [← hv, ← hu, radialSpaceToBall_radialBallToSpace hR₁pos hy₀]
        exact hy₀Z
      · intro hwZ
        refine ⟨(v, radialSpaceToBall R₁ u), hwZ, ?_⟩
        dsimp only [ψ]
        rw [radialBallToSpace_radialSpaceToBall hR₁pos u, hw_eq]
    rw [hpre]
    exact hZ.preimage ((continuous_fst.comp toL2.symm.continuous).prodMk
      ((continuous_radialSpaceToBall R₁).comp (continuous_snd.comp toL2.symm.continuous)))
  have hZ'_cov : CoveredByDiff Z' m :=
    hcov.image_differentiableOn (t := Set.univ ×ˢ Metric.ball (0 : F) R₁)
      (toL2.differentiable.differentiableOn.comp
        (differentiableOn_fst.prodMk
          ((differentiableOn_radialBallToSpace hR₁pos).comp differentiableOn_snd
            fun x hx ↦ hx.2))
        (Set.mapsTo_univ _ _))
      fun x hx ↦ ⟨trivial, Metric.mem_ball.2 (by
        rw [dist_zero_right]; exact lt_of_le_of_lt (hZb x hx) hR₀R₁)⟩
  classical
  let qFun : X → Y := fun x ↦
    if h : x.1 ≠ sphereInfty E ∧ ‖x.2.1‖ < R₁ then
      stereoIncl EF (toL2 ((stereoFinHomeo E).symm ⟨x.1, h.1⟩, radialBallToSpace R₁ x.2.1))
    else sphereInfty EF
  have hq_cont : Continuous qFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀.1 ≠ sphereInfty E ∧ ‖x₀.2.1‖ < R₁
    · let U₀ : Set X := {x : X | x.1 ≠ sphereInfty E ∧ ‖x.2.1‖ < R₁}
      have hU₀open : IsOpen U₀ :=
        (isClosed_singleton.isOpen_compl.preimage continuous_fst).inter
          (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
            continuous_const)
      have hcont_on : ContinuousOn qFun U₀ := by
        refine continuousOn_iff_continuous_domRestrict.2 ?_
        have : U₀.domRestrict qFun = fun x : ↥U₀ ↦
            stereoIncl EF (toL2 ((stereoFinHomeo E).symm ⟨x.1.1, x.2.1⟩,
              radialBallToSpace R₁ x.1.2.1)) := by
          funext x; exact dite_eq_left x.2
        rw [this]
        have hrad : Continuous (fun x : ↥U₀ ↦ radialBallToSpace R₁ x.1.2.1) := by
          dsimp only [radialBallToSpace]
          refine ((continuous_const.sub
            (((continuous_norm.comp (continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val))).pow 2).div_const (R₁ ^ 2))).inv₀
            fun x ↦ by
              have hlt : ‖x.1.2.1‖ ^ 2 / R₁ ^ 2 < 1 := by
                rw [div_lt_one (pow_pos hR₁pos 2)]
                exact sq_lt_sq.2 (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hR₁pos]; exact x.2.2)
              change 1 - ‖x.1.2.1‖ ^ 2 / R₁ ^ 2 ≠ 0
              linarith).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        exact (stereoIncl EF).hom.continuous.comp (toL2.continuous.comp
          (((stereoFinHomeo E).symm.continuous.comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk hrad))
      exact hcont_on.continuousAt (hU₀open.mem_nhds hx₀)
    · have hq₀ : qFun x₀ = sphereInfty EF := dite_eq_right hx₀
      rw [ContinuousAt, hq₀, tendsto_subtype_rng, Metric.tendsto_nhds]
      intro ε hε
      let M : ℝ := max 2 (2 / ε + 1)
      have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hM2 : 2 / M < ε := by
        have h1 : 2 / ε < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        rwa [div_lt_iff₀ hMpos, mul_comm, ← div_lt_iff₀ hε]
      have hMsq : 2 / (1 + M ^ 2) < ε := by
        have h1 : M < 1 + M ^ 2 := by nlinarith [le_max_left (2 : ℝ) (2 / ε + 1)]
        exact lt_trans (div_lt_div_of_pos_left two_pos hMpos h1) hM2
      have hclose : ∀ w : EF, M ≤ ‖w‖ →
          dist (stereoIncl EF w : EF × ℝ) (sphereInfty EF : EF × ℝ) < ε := by
        intro w hw
        rw [sphereInfty_val, Prod.dist_eq, max_lt_iff]
        have hden : 0 < 1 + ‖w‖ ^ 2 := by positivity
        have h1 : dist ((stereoIncl EF w : EF × ℝ).1) 0 < ε := by
          rw [dist_zero_right, stereoIncl_val_fst, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos two_pos hden), div_mul_eq_mul_div]
          have hle : 2 * ‖w‖ / (1 + ‖w‖ ^ 2) ≤ 2 / M := by
            rw [div_le_div_iff₀ hden hMpos]
            nlinarith [norm_nonneg w]
          exact lt_of_le_of_lt hle hM2
        have h2 : dist ((stereoIncl EF w : EF × ℝ).2) 1 < ε := by
          rw [stereoIncl_val_snd, Real.dist_eq]
          have hsub : (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2) - 1 = -(2 / (1 + ‖w‖ ^ 2)) := by
            field_simp [hden.ne']; ring
          rw [hsub, abs_neg, abs_of_pos (div_pos two_pos hden)]
          have hle : 2 / (1 + ‖w‖ ^ 2) ≤ 2 / (1 + M ^ 2) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) (by nlinarith [norm_nonneg w])
          exact lt_of_le_of_lt hle hMsq
        exact ⟨h1, h2⟩
      push Not at hx₀
      by_cases hinf : x₀.1 = sphereInfty E
      · let C_E : ℝ := max 1 ‖(eE.symm : E' →L[ℝ] E)‖
        have hCE_pos : 0 < C_E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        let M_E : ℝ := M * C_E
        let c : ℝ := (M_E ^ 2 - 1) / (M_E ^ 2 + 1)
        have hc_lt : c < 1 := by dsimp only [c]; rw [div_lt_one (by positivity)]; linarith
        have hmem_nhds : {x : X | c < (x.1 : E × ℝ).2} ∈ 𝓝 x₀ :=
          (isOpen_lt continuous_const
            (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).mem_nhds
            (by simpa [hinf, sphereInfty_val] using hc_lt)
        filter_upwards [hmem_nhds] with x hx
        by_cases h : x.1 ≠ sphereInfty E ∧ ‖x.2.1‖ < R₁
        · rw [show qFun x = _ from dite_eq_left h]
          apply hclose
          let v := (stereoFinHomeo E).symm ⟨x.1, h.1⟩
          have hv_snd : (x.1 : E × ℝ).2 = (‖v‖ ^ 2 - 1) / (1 + ‖v‖ ^ 2) := by
            have h1 : x.1 = stereoIncl E v := (stereoIncl_stereoFinHomeo_symm ⟨x.1, h.1⟩).symm
            rw [h1, stereoIncl_val_snd]
          have hx' : (M_E ^ 2 - 1) / (M_E ^ 2 + 1) < (‖v‖ ^ 2 - 1) / (1 + ‖v‖ ^ 2) :=
            hv_snd ▸ hx
          rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hx'
          have hv_ME : M_E ≤ ‖v‖ := le_of_sq_le_sq (by nlinarith) (norm_nonneg v)
          have hveE : ‖v‖ ≤ C_E * ‖eE v‖ := by
            have h1 : ‖v‖ = ‖eE.symm (eE v)‖ := by rw [eE.symm_apply_apply]
            rw [h1]
            exact ((eE.symm : E' →L[ℝ] E).le_opNorm (eE v)).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
          have hMeE : M ≤ ‖eE v‖ := by nlinarith [hCE_pos, hv_ME, hveE]
          have heE_le : ‖eE v‖ ≤ ‖toL2 (v, radialBallToSpace R₁ x.2.1)‖ := by
            refine le_of_sq_le_sq ?_ (norm_nonneg _)
            have hsq := WithLp.prod_norm_sq_eq_of_L2 (toL2 (v, radialBallToSpace R₁ x.2.1))
            change ‖toL2 (v, radialBallToSpace R₁ x.2.1)‖ ^ 2 =
              ‖eE v‖ ^ 2 + ‖radialBallToSpace R₁ x.2.1‖ ^ 2 at hsq
            nlinarith [sq_nonneg ‖radialBallToSpace R₁ x.2.1‖]
          exact le_trans hMeE heE_le
        · rw [show qFun x = _ from dite_eq_right h, dist_self]; exact hε
      · have hx₀R₁ : R₁ ≤ ‖x₀.2.1‖ := hx₀ hinf
        have hmem_nhds : {x : X | R₁ / 2 < ‖x.2.1‖ ∧
            1 - ‖x.2.1‖ ^ 2 / R₁ ^ 2 < R₁ / (2 * M)} ∈ 𝓝 x₀ := by
          refine ((isOpen_lt continuous_const
            (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))).inter
            (isOpen_lt (continuous_const.sub
              (((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).pow 2).div_const
                (R₁ ^ 2))) continuous_const)).mem_nhds ?_
          change R₁ / 2 < ‖x₀.2.1‖ ∧ 1 - ‖x₀.2.1‖ ^ 2 / R₁ ^ 2 < R₁ / (2 * M)
          refine ⟨by linarith, ?_⟩
          have hge1 : 1 ≤ ‖x₀.2.1‖ ^ 2 / R₁ ^ 2 := by
            rw [one_le_div (pow_pos hR₁pos 2)]
            exact sq_le_sq.2 (by
              rw [abs_of_pos hR₁pos, abs_of_nonneg (norm_nonneg _)]; exact hx₀R₁)
          have : 0 < R₁ / (2 * M) := by positivity
          linarith
        filter_upwards [hmem_nhds] with x hx
        by_cases h : x.1 ≠ sphereInfty E ∧ ‖x.2.1‖ < R₁
        · rw [show qFun x = _ from dite_eq_left h]
          apply hclose
          have hw_le : ‖radialBallToSpace R₁ x.2.1‖ ≤
              ‖toL2 ((stereoFinHomeo E).symm ⟨x.1, h.1⟩, radialBallToSpace R₁ x.2.1)‖ := by
            refine le_of_sq_le_sq ?_ (norm_nonneg _)
            have hsq := WithLp.prod_norm_sq_eq_of_L2
              (toL2 ((stereoFinHomeo E).symm ⟨x.1, h.1⟩, radialBallToSpace R₁ x.2.1))
            change ‖toL2 ((stereoFinHomeo E).symm ⟨x.1, h.1⟩, radialBallToSpace R₁ x.2.1)‖ ^ 2 =
              ‖eE ((stereoFinHomeo E).symm ⟨x.1, h.1⟩)‖ ^ 2 +
                ‖radialBallToSpace R₁ x.2.1‖ ^ 2 at hsq
            nlinarith [sq_nonneg ‖eE ((stereoFinHomeo E).symm ⟨x.1, h.1⟩)‖]
          refine le_trans ?_ hw_le
          have hu : 0 < 1 - ‖x.2.1‖ ^ 2 / R₁ ^ 2 := by
            rw [sub_pos, div_lt_one (pow_pos hR₁pos 2)]
            exact sq_lt_sq.2 (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hR₁pos]; exact h.2)
          simp only [radialBallToSpace, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu)]
          rw [inv_mul_eq_div, le_div_iff₀ hu]
          have h1 : M * (1 - ‖x.2.1‖ ^ 2 / R₁ ^ 2) < M * (R₁ / (2 * M)) :=
            mul_lt_mul_of_pos_left hx.2 hMpos
          have h2 : M * (R₁ / (2 * M)) = R₁ / 2 := by field_simp [hMpos.ne']
          linarith [hx.1]
        · rw [show qFun x = _ from dite_eq_right h, dist_self]; exact hε
  let q : X ⟶ Y := TopCat.ofHom ⟨qFun, hq_cont⟩
  have hBpre : q ⁻¹' ({sphereInfty EF} : Set Y) = B ∪ D := by
    ext ⟨r, y⟩
    have hgoal : qFun (r, y) = sphereInfty EF ↔ r = sphereInfty E ∨ R₁ ≤ ‖y.1‖ := by
      by_cases h : r ≠ sphereInfty E ∧ ‖y.1‖ < R₁
      · rw [show qFun (r, y) = _ from dite_eq_left h]
        exact ⟨fun h0 ↦ absurd h0 (stereoIncl_ne_infty EF _),
          fun hbd ↦ hbd.elim (fun hr ↦ absurd hr h.1)
            (fun hge ↦ absurd h.2 (not_lt_of_ge hge))⟩
      · rw [show qFun (r, y) = _ from dite_eq_right h]
        refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
        by_cases hr : r = sphereInfty E
        · exact Or.inl hr
        · exact Or.inr (not_lt.1 fun hlt ↦ h ⟨hr, hlt⟩)
    exact hgoal.trans
      ⟨fun h ↦ h.elim (fun hr ↦ Or.inl ⟨hr, trivial⟩) (fun hy ↦ Or.inr ⟨trivial, hy⟩),
        fun h ↦ h.elim (fun ⟨hr, _⟩ ↦ Or.inl hr) (fun ⟨_, hy⟩ ↦ Or.inr hy)⟩
  have hApre : q ⁻¹' closedCompactify EF Z' = A ∪ D := by
    ext ⟨r, y⟩
    have hgoal : (qFun (r, y) ∈ stereoIncl EF '' Z' ∨ qFun (r, y) = sphereInfty EF) ↔
        ((∃ v : E, r = stereoIncl E v ∧ (v, y.1) ∈ Z) ∨ r = sphereInfty E) ∨ R₁ ≤ ‖y.1‖ := by
      by_cases h : r ≠ sphereInfty E ∧ ‖y.1‖ < R₁
      · rw [show qFun (r, y) = _ from dite_eq_left h]
        constructor
        · rintro (⟨w, ⟨⟨v₀, y₀⟩, hv₀Z, rfl⟩, hw⟩ | hinf)
          · have heq := toL2.injective ((isOpenEmbedding_stereoIncl EF).injective hw.symm)
            have hv : (stereoFinHomeo E).symm ⟨r, h.1⟩ = v₀ := congrArg Prod.fst heq
            have hy : radialBallToSpace R₁ y.1 = radialBallToSpace R₁ y₀ := congrArg Prod.snd heq
            have hy₀ : ‖y₀‖ < R₁ := lt_of_le_of_lt (hZb _ hv₀Z) hR₀R₁
            have hy_eq : y.1 = y₀ := by
              have := congrArg (radialSpaceToBall R₁) hy
              rwa [radialSpaceToBall_radialBallToSpace hR₁pos h.2,
                radialSpaceToBall_radialBallToSpace hR₁pos hy₀] at this
            refine Or.inl (Or.inl ⟨v₀, ?_, hy_eq ▸ hv₀Z⟩)
            rw [← hv, stereoIncl_stereoFinHomeo_symm]
          · exact absurd hinf (stereoIncl_ne_infty EF _)
        · rintro ((⟨v, rfl, hvZ⟩ | hinf) | hge)
          · exact Or.inl ⟨toL2 (v, radialBallToSpace R₁ y.1), ⟨(v, y.1), hvZ, rfl⟩,
              by rw [stereoFinHomeo_symm_stereoIncl]⟩
          · exact absurd hinf h.1
          · exact absurd h.2 (not_lt_of_ge hge)
      · rw [show qFun (r, y) = _ from dite_eq_right h]
        refine ⟨fun _ ↦ ?_, fun _ ↦ Or.inr rfl⟩
        by_cases hr : r = sphereInfty E
        · exact Or.inl (Or.inr hr)
        · exact Or.inr (not_lt.1 fun hlt ↦ h ⟨hr, hlt⟩)
    exact (mem_closedCompactify (E := EF) (Z := Z') (p := qFun (r, y))).trans
      (hgoal.trans
        ⟨fun h ↦ h.elim (fun hA ↦ Or.inl (mem_prodClosedCompactify.2 hA))
          (fun hy ↦ Or.inr ⟨trivial, hy⟩),
        fun h ↦ h.elim (fun hA ↦ Or.inl (mem_prodClosedCompactify.1 hA))
          (fun ⟨_, hy⟩ ↦ Or.inr hy)⟩)
  have hmem_compl : ∀ x : X, x ∈ (B ∪ D)ᶜ ↔ x.1 ≠ sphereInfty E ∧ ‖x.2.1‖ < R₁ := by
    intro ⟨r, y⟩
    have hmemBD : ((r, y) : X) ∈ B ∪ D ↔ r = sphereInfty E ∨ R₁ ≤ ‖y.1‖ :=
      ⟨fun h ↦ h.elim (fun ⟨hr, _⟩ ↦ Or.inl hr) (fun ⟨_, hy⟩ ↦ Or.inr hy),
        fun h ↦ h.elim (fun hr ↦ Or.inl ⟨hr, trivial⟩) (fun hy ↦ Or.inr ⟨trivial, hy⟩)⟩
    rw [Set.mem_compl_iff, hmemBD, not_or, not_le]
  let e : ↥((B ∪ D)ᶜ) ≃ₜ ↥(({sphereInfty EF} : Set Y)ᶜ) :=
    { toFun := fun x ↦ ⟨qFun x.1, by
        have hx := (hmem_compl x.1).1 x.2
        rw [show qFun x.1 = _ from dite_eq_left hx]
        exact stereoIncl_ne_infty EF _⟩
      invFun := fun y ↦
        let w := toL2.symm ((stereoFinHomeo EF).symm y)
        ⟨(stereoIncl E w.1, ⟨radialSpaceToBall R₁ w.2,
            Metric.mem_closedBall.2 (by
              rw [dist_zero_right]
              exact le_of_lt (lt_trans (norm_radialSpaceToBall_lt hR₁pos w.2) hR₁R))⟩),
          (hmem_compl _).2 ⟨stereoIncl_ne_infty E w.1, norm_radialSpaceToBall_lt hR₁pos w.2⟩⟩
      left_inv := fun x ↦ by
        have hx := (hmem_compl x.1).1 x.2
        have hqx : qFun x.1 = stereoIncl EF
            (toL2 ((stereoFinHomeo E).symm ⟨x.1.1, hx.1⟩, radialBallToSpace R₁ x.1.2.1)) :=
          dite_eq_left hx
        have hsy : toL2.symm ((stereoFinHomeo EF).symm ⟨qFun x.1, by
            rw [hqx]; exact stereoIncl_ne_infty EF _⟩) =
            ((stereoFinHomeo E).symm ⟨x.1.1, hx.1⟩, radialBallToSpace R₁ x.1.2.1) := by
          have hsub : (⟨qFun x.1, by rw [hqx]; exact stereoIncl_ne_infty EF _⟩ :
              ↥(({sphereInfty EF} : Set Y)ᶜ)) =
              ⟨stereoIncl EF (toL2 ((stereoFinHomeo E).symm ⟨x.1.1, hx.1⟩,
                radialBallToSpace R₁ x.1.2.1)), stereoIncl_ne_infty EF _⟩ := Subtype.ext hqx
          rw [hsub, stereoFinHomeo_symm_stereoIncl, toL2.symm_apply_apply]
        apply Subtype.ext; apply Prod.ext
        · change stereoIncl E (toL2.symm ((stereoFinHomeo EF).symm _)).1 = x.1.1
          rw [hsy]; exact stereoIncl_stereoFinHomeo_symm ⟨x.1.1, hx.1⟩
        · apply Subtype.ext
          change radialSpaceToBall R₁ (toL2.symm ((stereoFinHomeo EF).symm _)).2 = x.1.2.1
          rw [hsy]; exact radialSpaceToBall_radialBallToSpace hR₁pos hx.2
      right_inv := fun y ↦ by
        apply Subtype.ext
        let w := toL2.symm ((stereoFinHomeo EF).symm y)
        have hok : stereoIncl E w.1 ≠ sphereInfty E ∧ ‖radialSpaceToBall R₁ w.2‖ < R₁ :=
          ⟨stereoIncl_ne_infty E _, norm_radialSpaceToBall_lt hR₁pos _⟩
        change qFun _ = y.1
        rw [show qFun _ = _ from dite_eq_left hok, stereoFinHomeo_symm_stereoIncl,
          radialBallToSpace_radialSpaceToBall hR₁pos]
        have hw_eq : toL2 (w.1, w.2) = (stereoFinHomeo EF).symm y := toL2.apply_symm_apply _
        rw [hw_eq]
        exact stereoIncl_stereoFinHomeo_symm y
      continuous_toFun := (hq_cont.comp continuous_subtype_val).subtype_mk fun x ↦ by
        have hx := (hmem_compl x.1).1 x.2
        change qFun x.1 ≠ sphereInfty EF
        rw [show qFun x.1 = _ from dite_eq_left hx]
        exact stereoIncl_ne_infty EF _
      continuous_invFun :=
        Continuous.subtype_mk
          (((stereoIncl E).hom.continuous.comp
            (continuous_fst.comp (toL2.symm.continuous.comp
              (stereoFinHomeo EF).symm.continuous))).prodMk
            (((continuous_radialSpaceToBall R₁).comp
              (continuous_snd.comp (toL2.symm.continuous.comp
                (stereoFinHomeo EF).symm.continuous))).subtype_mk _))
          _ }
  have hmapsA : Set.MapsTo q (A ∪ D) (closedCompactify EF Z') := fun x hx ↦ hApre.ge hx
  have hmapsB : Set.MapsTo q (B ∪ D) {sphereInfty EF} := fun x hx ↦ hBpre.ge hx
  have hq_iso : IsIso (nbhdCohomologyMap q hmapsA hmapsB p) :=
    isIso_nbhdCohomologyMap_of_closed_relHomeo (hB_cl.union hD_cl) isClosed_singleton q
      hApre hBpre e (fun _ ↦ rfl) p
  have hfin : Module.finrank ℝ EF = Module.finrank ℝ E + Module.finrank ℝ F := by
    rw [← toL2.toLinearEquiv.finrank_eq, Module.finrank_prod]
  have hY_zero : IsZero (nbhdCohomology Y (closedCompactify EF Z') {sphereInfty EF} p) :=
    isZero_nbhdCohomology_closedCompactify_of_coveredByDiff hZ'_cl hZ'_cov hmp (by omega)
  exact (hY_zero.of_iso (@asIso _ _ _ _ _ hq_iso).symm).of_iso (@asIso _ _ _ _ _ hexc).symm

/-- **Relative pair vanishing for product compactifications**: if `Z_B ⊆ Z_A ⊆ E × F` are closed
and bounded in `F` by `R₀ < R`, with `CoveredByDiff Z_A mA`, `CoveredByDiff Z_B mB`, `mA < p`,
`mB + 1 < p`, and `p + 2 ≤ dim_ℝ E + dim_ℝ F`, then
`ℋ^p(SphereComp E × closedBall 0 R; prodClosedCompactify Z_A, prodClosedCompactify Z_B) = 0`. -/
theorem isZero_nbhdCohomology_prodClosedCompactify_pair_of_coveredByDiff
    {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R)
    {Z_A Z_B : Set (E × F)} (hA : IsClosed Z_A) (hB : IsClosed Z_B) (hBA : Z_B ⊆ Z_A)
    (hAb : ∀ x ∈ Z_A, ‖x.2‖ ≤ R₀)
    {mA mB p : ℕ} (hcovA : CoveredByDiff Z_A mA) (hcovB : CoveredByDiff Z_B mB)
    (hmA : mA < p) (hmB : mB + 1 < p) (hp : p + 2 ≤ Module.finrank ℝ E + Module.finrank ℝ F) :
    IsZero (nbhdCohomology (TopCat.of (SphereComp E × ↥(Metric.closedBall (0 : F) R)))
      (prodClosedCompactify E F R Z_A) (prodClosedCompactify E F R Z_B) p) := by
  have hp1 : 1 ≤ p := by omega
  have hBb : ∀ x ∈ Z_B, ‖x.2‖ ≤ R₀ := fun x hx ↦ hAb x (hBA hx)
  have hA0 := isZero_nbhdCohomology_prodClosedCompactify_of_coveredByDiff
    hR₀ hR hA hAb hcovA hmA hp
  have hB0 := isZero_nbhdCohomology_prodClosedCompactify_of_coveredByDiff
    hR₀ hR hB hBb hcovB (p := p - 1) (by omega) (by omega)
  let X := TopCat.of (SphereComp E × ↥(Metric.closedBall (0 : F) R))
  let C : Set X := {sphereInfty E} ×ˢ (Set.univ : Set ↥(Metric.closedBall (0 : F) R))
  have hsubBA : prodClosedCompactify E F R Z_B ⊆ prodClosedCompactify E F R Z_A := by
    rintro p (⟨v, hv, hvB⟩ | hinf)
    · exact Or.inl ⟨v, hv, hBA hvB⟩
    · exact Or.inr hinf
  have hsubCB : C ⊆ prodClosedCompactify E F R Z_B := fun _ ⟨hinf, _⟩ ↦ Or.inr hinf
  exact (nbhdTriple_exact_outer (X := X) hsubBA hsubCB (p - 1) p (by omega)).isZero_of_both_isZero
    hB0 hA0

end ProductCompactify

/-- **Relative difference vanishing for product compactifications**: if `Z_B ⊆ Z_A ⊆ E × F` are
closed and bounded in `F` by `R₀ < R`, and `Z_A \ Z_B ⊆ S` with `CoveredByDiff (closure S) mS`,
`mS + 1 < p`, and `p + 2 ≤ dim_ℝ E + dim_ℝ F`, then
`ℋ^p(SphereComp E × closedBall 0 R; prodClosedCompactify Z_A, prodClosedCompactify Z_B) = 0`. -/
theorem isZero_nbhdCohomology_prodClosedCompactify_diff_of_coveredByDiff
    {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R)
    {Z_A Z_B S : Set (E × F)} (hA : IsClosed Z_A) (hB : IsClosed Z_B) (hBA : Z_B ⊆ Z_A)
    (hAb : ∀ x ∈ Z_A, ‖x.2‖ ≤ R₀) (hdiff : Z_A \ Z_B ⊆ S)
    {mS p : ℕ} (hcovS : CoveredByDiff (closure S) mS)
    (hmS : mS + 1 < p) (hp : p + 2 ≤ Module.finrank ℝ E + Module.finrank ℝ F) :
    IsZero (nbhdCohomology (TopCat.of (SphereComp E × ↥(Metric.closedBall (0 : F) R)))
      (prodClosedCompactify E F R Z_A) (prodClosedCompactify E F R Z_B) p) := by
  let B_R := Metric.closedBall (0 : F) R
  have : CompactSpace ↥B_R := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R)
  let X := TopCat.of (SphereComp E × ↥B_R)
  let E_cl : Set (E × F) := closure (Z_A \ Z_B)
  have hE_cl : IsClosed E_cl := isClosed_closure
  have hE_sub_A : E_cl ⊆ Z_A := closure_minimal Set.sdiff_subset hA
  have hE_sub_S : E_cl ⊆ closure S := closure_mono hdiff
  have hE_cov : CoveredByDiff E_cl mS := hcovS.mono hE_sub_S
  have hEB_cov : CoveredByDiff (E_cl ∩ Z_B) mS := hE_cov.mono Set.inter_subset_left
  have hE_b : ∀ x ∈ E_cl, ‖x.2‖ ≤ R₀ := fun x hx ↦ hAb x (hE_sub_A hx)
  have hzero := isZero_nbhdCohomology_prodClosedCompactify_pair_of_coveredByDiff hR₀ hR
    hE_cl (hE_cl.inter hB) Set.inter_subset_left hE_b hE_cov hEB_cov (by omega) hmS hp
  let A' : Set (SphereComp E × ↥(Metric.closedBall (0 : F) R)) := prodClosedCompactify E F R E_cl
  let B' : Set (SphereComp E × ↥(Metric.closedBall (0 : F) R)) :=
    prodClosedCompactify E F R (E_cl ∩ Z_B)
  let C : Set (SphereComp E × ↥(Metric.closedBall (0 : F) R)) := prodClosedCompactify E F R Z_B
  have hB'A' : B' ⊆ A' := by
    intro q hq
    simp only [A', B', mem_prodClosedCompactify] at hq ⊢
    rcases hq with ⟨v, hv, hmem⟩ | hinf
    · exact Or.inl ⟨v, hv, hmem.1⟩
    · exact Or.inr hinf
  have hA'C : A' ∩ C ⊆ B' := by
    intro q ⟨hqA, hqC⟩
    simp only [A', B', C, mem_prodClosedCompactify] at hqA hqC ⊢
    rcases hqA with ⟨v, hv, hE⟩ | hinf
    · rcases hqC with ⟨w, hw, hZ⟩ | hinf'
      · have hvw : v = w := (isOpenEmbedding_stereoIncl E).injective (hv.symm.trans hw)
        exact Or.inl ⟨v, hv, hE, hvw ▸ hZ⟩
      · exact Or.inr hinf'
    · exact Or.inr hinf
  have hAU : A' ∪ C = prodClosedCompactify E F R Z_A := by
    ext q
    simp only [Set.mem_union, A', C, mem_prodClosedCompactify]
    constructor
    · rintro ((⟨v, hv, hE⟩ | hinf) | (⟨v, hv, hZ⟩ | hinf))
      · exact Or.inl ⟨v, hv, hE_sub_A hE⟩
      · exact Or.inr hinf
      · exact Or.inl ⟨v, hv, hBA hZ⟩
      · exact Or.inr hinf
    · rintro (⟨v, hv, hmem⟩ | hinf)
      · by_cases hZ : (v, q.2.1) ∈ Z_B
        · exact Or.inr (Or.inl ⟨v, hv, hZ⟩)
        · exact Or.inl (Or.inl ⟨v, hv, subset_closure ⟨hmem, hZ⟩⟩)
      · exact Or.inr (Or.inr hinf)
  have hBU : B' ∪ C = C := Set.union_eq_right.2 (by
    intro q hq
    simp only [B', C, mem_prodClosedCompactify] at hq ⊢
    rcases hq with ⟨v, hv, hmem⟩ | hinf
    · exact Or.inl ⟨v, hv, hmem.2⟩
    · exact Or.inr hinf)
  have hexc := isIso_nbhdCohomologyMap_excision (X := X)
    (isClosed_prodClosedCompactify hE_cl) (isClosed_prodClosedCompactify (hE_cl.inter hB))
    (isClosed_prodClosedCompactify hB) hB'A' hA'C p
  have hzero_union : IsZero (nbhdCohomology X (A' ∪ C) (B' ∪ C) p) :=
    hzero.of_iso (@asIso _ _ _ _ _ hexc)
  rw [hAU, hBU] at hzero_union
  exact hzero_union

end PaperLib.AlgebraicGeometry

end

end
