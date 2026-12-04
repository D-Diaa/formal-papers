/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Connected.LocallyPathConnected
public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.Simplicial
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex
import TauCeti.GroupTheory.Amenable.Subgroup

/-!
# Local Topology, Stabilizer Amenability, and Čech Combinatorics for Amenable Covers

This module provides the topological, group-theoretic, and combinatorial prerequisites for Gromov's
vanishing theorem for amenable open covers (`AmenableCoverDescent`):

1. Local topology of manifolds (`LocallyPathConnectedSpace`,
   `TauCeti.SemilocallySimplyConnectedSpace`, and inheritance by path components);
2. Path-component reduction for vanishing of the bounded singular cohomology comparison
   homomorphism;
3. Amenability of universal-cover path-component stabilizers (`stabSubgroup`,
   `hasFoelnerSets_stabSubgroup`);
4. Alternating Čech differential lemmas (`cechDiff_alternating`,
   `cechDiff_eq_zero_of_not_injective`, `double_sum_succAbove_eq_zero`) and universal-cover
   component / deck-transformation infrastructure (`Comp`, `smulComp`, `inclComp`, `deckTop`,
   `deckSSet`, `deckCochain`).

## References

* M. Gromov, *Volume and bounded cohomology*, Inst. Hautes Études Sci. Publ. Math. **56** (1982),
  5–99, §3.1.
* N. V. Ivanov, *Foundations of the theory of bounded cohomology*, J. Soviet Math. **37** (1987),
  1090–1115.
* R. Frigerio, *Bounded cohomology of discrete groups*, Math. Surveys Monogr. **227**, AMS, 2017,
  Theorem 9.1.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Convexity Limits Opposite Set Topology
open scoped Simplicial

namespace PaperLib.BoundedCohomology

/-! ### Part 1: Local Topology of Manifolds and Path-Component Helpers -/

section LocalTopology

private lemma hasFoelnerSets_of_injective {H G : Type*} [Group H] [Group G]
    (φ : H →* G) (hφ : Function.Injective φ) (hG : TauCeti.HasFoelnerSets G) :
    TauCeti.HasFoelnerSets H := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := discreteTopology_bot G
  let _ : TopologicalSpace H := ⊥
  have _ : DiscreteTopology H := discreteTopology_bot H
  have _ : TauCeti.Amenable G := TauCeti.amenable_iff_hasFoelnerSets.mpr hG
  have _ : TauCeti.Amenable H := TauCeti.Amenable.of_injective φ hφ
  exact TauCeti.amenable_iff_hasFoelnerSets.mp inferInstance

private lemma exists_open_simplyConnected_subset {M E : Type} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (x : M) {s : Set M} (hs : s ∈ 𝓝 x) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ s ∧ IsPathConnected V ∧ IsSimplyConnected V := by
  let e := chartAt E x
  have hx_src : x ∈ e.source := mem_chart_source E x
  have hx_tgt : e x ∈ e.target := mem_chart_target E x
  have hmem_tgt : e.target ∩ e.symm ⁻¹' (e.source ∩ interior s) ∈ 𝓝 (e x) := by
    refine Filter.inter_mem (e.open_target.mem_nhds hx_tgt) ?_
    have hcont : ContinuousAt e.symm (e x) := e.continuousAt_symm hx_tgt
    have hx_in : e.symm (e x) ∈ e.source ∩ interior s := by
      rw [e.left_inv hx_src]
      exact ⟨hx_src, mem_interior_iff_mem_nhds.mpr hs⟩
    exact hcont.preimage_mem_nhds ((e.open_source.inter isOpen_interior).mem_nhds hx_in)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem_tgt
  let B : Set E := Metric.ball (e x) r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_ne : B.Nonempty := ⟨e x, Metric.mem_ball_self hr⟩
  have hB_pc : IsPathConnected B := (convex_ball (e x) r).isPathConnected hB_ne
  have hB_sc : IsSimplyConnected B := (convex_ball (e x) r).isSimplyConnected hB_ne
  have hB_tgt : B ⊆ e.target := hball.trans Set.inter_subset_left
  let V : Set M := e.source ∩ e ⁻¹' B
  have hV_eq : V = e.symm '' B := by
    ext y
    constructor
    · rintro ⟨hy_src, hy_B⟩
      exact ⟨e y, hy_B, e.left_inv hy_src⟩
    · rintro ⟨z, hz_B, rfl⟩
      exact ⟨e.map_target (hB_tgt hz_B), by simp [e.right_inv (hB_tgt hz_B), hz_B]⟩
  have hV_open : IsOpen V := e.continuousOn_toFun.isOpen_inter_preimage e.open_source hB_open
  have hxV : x ∈ V := ⟨hx_src, Metric.mem_ball_self hr⟩
  have hVs : V ⊆ s := by
    rw [hV_eq]
    rintro _ ⟨z, hz_B, rfl⟩
    exact interior_subset (hball hz_B).2.2
  have hV_pc : IsPathConnected V := by
    rw [hV_eq]
    exact hB_pc.image' (e.continuousOn_invFun.mono hB_tgt)
  let hBV : B ≃ₜ V := {
    toFun := fun z ↦ ⟨e.symm z.1, ⟨e.map_target (hB_tgt z.2),
      by simp [e.right_inv (hB_tgt z.2)]⟩⟩
    invFun := fun y ↦ ⟨e y.1, y.2.2⟩
    left_inv := fun z ↦ Subtype.ext (e.right_inv (hB_tgt z.2))
    right_inv := fun y ↦ Subtype.ext (e.left_inv y.2.1)
    continuous_toFun := Continuous.subtype_mk
      (e.continuousOn_invFun.comp_continuous continuous_subtype_val fun z ↦ hB_tgt z.2) _
    continuous_invFun := Continuous.subtype_mk
      (e.continuousOn_toFun.comp_continuous continuous_subtype_val fun y ↦ y.2.1) _ }
  have hV_sc : IsSimplyConnected V := by
    have : SimplyConnectedSpace B := hB_sc
    exact hBV.symm.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨V, hV_open, hxV, hVs, hV_pc, hV_sc⟩

lemma locallyPathConnectedSpace_of_chartedSpace (M E : Type) [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] :
    LocallyPathConnectedSpace M where
  path_connected_basis x := by
    refine ⟨fun s ↦ ?_⟩
    constructor
    · intro hs
      obtain ⟨V, hV_open, hxV, hVs, hV_pc, _⟩ := exists_open_simplyConnected_subset (E := E) x hs
      exact ⟨V, ⟨hV_open.mem_nhds hxV, hV_pc⟩, hVs⟩
    · rintro ⟨V, ⟨hV, _⟩, hVs⟩
      exact Filter.mem_of_superset hV hVs

lemma pathConnectedSpace_pathComponent {M : Type} [TopologicalSpace M] (x₀ : M) :
    PathConnectedSpace (pathComponent x₀) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponent (x := x₀))

lemma semilocallySimplyConnectedSpace_pathComponent {M E : Type} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] (x₀ : M) :
    TauCeti.SemilocallySimplyConnectedSpace (pathComponent x₀) := by
  refine TauCeti.SemilocallySimplyConnectedSpace.of_forall_exists_mem_nhds_isSimplyConnected ?_
  intro y
  obtain ⟨V, hV_open, hyV, _, hV_pc, hV_sc⟩ :=
    exists_open_simplyConnected_subset (E := E) y.1 Filter.univ_mem
  have hV_sub : V ⊆ pathComponent x₀ := by
    intro z hz
    have hj : Joined y.1 z := hV_pc.joinedIn y.1 hyV z hz |>.joined
    exact y.2.trans hj
  let W : Set (pathComponent x₀) := Subtype.val ⁻¹' V
  have hW_open : IsOpen W := hV_open.preimage continuous_subtype_val
  let hVW : V ≃ₜ W := {
    toFun := fun z ↦ ⟨⟨z.1, hV_sub z.2⟩, z.2⟩
    invFun := fun z ↦ ⟨z.1.1, z.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := Continuous.subtype_mk
      (Continuous.subtype_mk continuous_subtype_val _) _
    continuous_invFun := Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _ }
  have hW_sc : IsSimplyConnected W := by
    have : SimplyConnectedSpace V := hV_sc
    exact hVW.symm.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨W, hW_open.mem_nhds hyV, hW_sc⟩

private lemma fundamentalGroup_map_subtypeVal_pathComponent_injective {M : Type}
    [TopologicalSpace M] (x₀ : M) (y : pathComponent x₀) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.subtypeVal (pathComponent x₀)) y) := by
  intro a b hab
  obtain ⟨γ₁, hγ₁⟩ := Quotient.exists_rep a.toPath
  obtain ⟨γ₂, hγ₂⟩ := Quotient.exists_rep b.toPath
  have hab_path : FundamentalGroup.toPath
      (FundamentalGroup.map (ContinuousMap.subtypeVal (pathComponent x₀)) y a) =
      FundamentalGroup.toPath
      (FundamentalGroup.map (ContinuousMap.subtypeVal (pathComponent x₀)) y b) :=
    congrArg FundamentalGroup.toPath hab
  have hhom : (γ₁.map continuous_subtype_val).Homotopic (γ₂.map continuous_subtype_val) := by
    rw [← Path.Homotopic.Quotient.eq]
    have h1 : (FundamentalGroup.map (ContinuousMap.subtypeVal (pathComponent x₀)) y a).toPath =
        Path.Homotopic.Quotient.mk (γ₁.map continuous_subtype_val) := by
      have ha : a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁) :=
        CategoryTheory.End.ext hγ₁.symm
      rw [ha]
      rfl
    have h2 : (FundamentalGroup.map (ContinuousMap.subtypeVal (pathComponent x₀)) y b).toPath =
        Path.Homotopic.Quotient.mk (γ₂.map continuous_subtype_val) := by
      have hb : b = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₂) :=
        CategoryTheory.End.ext hγ₂.symm
      rw [hb]
      rfl
    exact h1.symm.trans (hab_path.trans h2)
  obtain ⟨F⟩ := hhom
  have hF_mem : ∀ p : unitInterval × unitInterval, F p ∈ pathComponent x₀ := fun p ↦ by
    have h0 : F (0, 0) = y.1 := (F.map_zero_left 0).trans (congrArg Subtype.val γ₁.source)
    have hjoin0 : Joined (0 : unitInterval × unitInterval) p := by
      refine ⟨⟨⟨fun t ↦ (⟨(t : ℝ) * (p.1 : ℝ), mul_nonneg t.2.1 p.1.2.1,
          (mul_le_of_le_one_right t.2.1 p.1.2.2).trans t.2.2⟩,
        ⟨(t : ℝ) * (p.2 : ℝ), mul_nonneg t.2.1 p.2.2.1,
          (mul_le_of_le_one_right t.2.1 p.2.2.2).trans t.2.2⟩), ?_⟩, ?_, ?_⟩⟩
      · exact Continuous.prodMk
          (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
          (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
      · ext <;> simp
      · ext <;> simp
    have hj : Joined (F (0, 0)) (F p) := hjoin0.map F.continuous
    rw [h0] at hj
    exact y.2.trans hj
  let F' : Path.Homotopy γ₁ γ₂ := {
    toFun := fun p ↦ ⟨F p, hF_mem p⟩
    continuous_toFun := Continuous.subtype_mk F.continuous hF_mem
    map_zero_left := fun t ↦ Subtype.ext (F.map_zero_left t)
    map_one_left := fun t ↦ Subtype.ext (F.map_one_left t)
    prop' := fun t x hx ↦ by
      rcases hx with rfl | rfl
      · exact Subtype.ext (F.prop' t 0 (Or.inl rfl))
      · exact Subtype.ext (F.prop' t 1 (Or.inr rfl)) }
  apply CategoryTheory.End.ext
  change a.toPath = b.toPath
  rw [← hγ₁, ← hγ₂]
  exact Quotient.sound ⟨F'⟩

lemma hasFoelnerSets_preimage_pathComponent {M : Type} [TopologicalSpace M]
    (x₀ : M) {U : Set M}
    (hU_am : ∀ x : U,
      TauCeti.HasFoelnerSets (FundamentalGroup.map (ContinuousMap.subtypeVal U) x).range)
    (y : (Subtype.val ⁻¹' U : Set (pathComponent x₀))) :
    TauCeti.HasFoelnerSets
      (FundamentalGroup.map (ContinuousMap.subtypeVal (Subtype.val ⁻¹' U : Set (pathComponent x₀)))
        y).range := by
  let P := pathComponent x₀
  let W : Set P := Subtype.val ⁻¹' U
  let incP : C(P, M) := ContinuousMap.subtypeVal P
  let incW : C(W, P) := ContinuousMap.subtypeVal W
  let incU : C(U, M) := ContinuousMap.subtypeVal U
  let fWU : C(W, U) := ⟨fun z ↦ ⟨z.1.1, z.2⟩,
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
  let φ : (FundamentalGroup.map incW y).range →* (FundamentalGroup.map incU ⟨y.1.1, y.2⟩).range := {
    toFun := fun g ↦ ⟨FundamentalGroup.map incP y.1 g.1, by
      obtain ⟨γ, hγ⟩ := g.2
      refine ⟨FundamentalGroup.map fWU y γ, ?_⟩
      rw [← hγ]
      have hcomp : incP.comp incW = incU.comp fWU := by ext; rfl
      have h1 := congrArg (fun m ↦ m γ) (FundamentalGroup.map_comp incP incW y)
      have h2 := congrArg (fun m ↦ m γ) (FundamentalGroup.map_comp incU fWU y)
      have h3 : FundamentalGroup.map (incP.comp incW) y γ =
          FundamentalGroup.map (incU.comp fWU) y γ := eq_of_heq (by cases hcomp; rfl)
      exact h2.symm.trans (h3.symm.trans h1)⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _) }
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Subtype.ext (fundamentalGroup_map_subtypeVal_pathComponent_injective x₀ y.1
      (congrArg Subtype.val hab))
  exact hasFoelnerSets_of_injective φ hφ_inj (hU_am ⟨y.1.1, y.2⟩)

end LocalTopology

/-! ### Part 2: Path-Component Reduction for Singular Cohomology Comparison -/

section PathComponentReduction

lemma boundedSingularCohomologyComparison_eq_zero_of_pathComponents {M : Type}
    [TopologicalSpace M] {r : ℕ}
    (hcomp : ∀ x : M,
      PaperLib.TopCat.boundedSingularCohomologyComparison (TopCat.of (pathComponent x)) ℝ ℝ
        (r + 1) = 0) :
    PaperLib.TopCat.boundedSingularCohomologyComparison (TopCat.of M) ℝ ℝ (r + 1) = 0 := by
  let X := TopCat.of M
  ext α
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  obtain ⟨z, rfl⟩ :=
    (PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj X) ℝ ℝ).moduleCat_homologyπ_surjective
      (r + 1) α
  let φ : (PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj X) ℝ ℝ).X (r + 1) :=
    (PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj X) ℝ ℝ).iCycles (r + 1) z
  let ιMap : (c : M) → TopCat.of (pathComponent c) ⟶ X := fun c ↦
    TopCat.ofHom (ContinuousMap.subtypeVal (pathComponent c))
  have hex_prim : ∀ c : M, ∃ ψ :
      (PaperLib.SSet.cochainComplex (TopCat.toSSet.obj (TopCat.of (pathComponent c))) ℝ ℝ).X r,
      (PaperLib.SSet.cochainComplex (TopCat.toSSet.obj (TopCat.of (pathComponent c))) ℝ ℝ).d
          r (r + 1) ψ =
        (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.toSSet.map (ιMap c))).f (r + 1) φ.1 := by
    intro c
    let Pc := TopCat.of (pathComponent c)
    have h0 : PaperLib.TopCat.boundedSingularCohomologyComparison Pc ℝ ℝ (r + 1)
        (PaperLib.TopCat.boundedSingularCohomologyMap (k := ℝ) (V := ℝ) (ιMap c) (r + 1)
          ((PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj X) ℝ ℝ).homologyπ (r + 1) z)) =
        0 := by
      rw [hcomp c]
      simp
    have hnat := ConcreteCategory.congr_hom
      (PaperLib.TopCat.boundedSingularCohomologyMap_comp_comparison
        (k := ℝ) (V := ℝ) (ιMap c) (r + 1))
      ((PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj X) ℝ ℝ).homologyπ (r + 1) z)
    have hzero : HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.toSSet.map (ιMap c))) (r + 1)
        (PaperLib.TopCat.boundedSingularCohomologyComparison X ℝ ℝ (r + 1)
          ((PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj X) ℝ ℝ).homologyπ (r + 1) z)) =
        0 :=
      hnat.symm.trans h0
    let zC := HomologicalComplex.cyclesMap
      (PaperLib.SSet.boundedCochainInclusion (TopCat.toSSet.obj X) ℝ ℝ) (r + 1) z
    let zP := HomologicalComplex.cyclesMap
      (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.toSSet.map (ιMap c))) (r + 1) zC
    have hπ0 :
        (PaperLib.SSet.cochainComplex (TopCat.toSSet.obj Pc) ℝ ℝ).homologyπ (r + 1) zP = 0 := by
      have h1 : HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
            (TopCat.toSSet.map (ιMap c))) (r + 1)
          ((PaperLib.SSet.cochainComplex (TopCat.toSSet.obj X) ℝ ℝ).homologyπ (r + 1) zC) =
          (PaperLib.SSet.cochainComplex (TopCat.toSSet.obj Pc) ℝ ℝ).homologyπ (r + 1) zP :=
        ConcreteCategory.congr_hom
          (HomologicalComplex.homologyπ_naturality
            (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
              (TopCat.toSSet.map (ιMap c))) (r + 1)) zC
      have h2 : (PaperLib.TopCat.boundedSingularCohomologyComparison X ℝ ℝ (r + 1))
          ((PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj X) ℝ ℝ).homologyπ (r + 1) z) =
          (PaperLib.SSet.cochainComplex (TopCat.toSSet.obj X) ℝ ℝ).homologyπ (r + 1) zC := by
        change PaperLib.SSet.boundedCohomologyComparison (TopCat.toSSet.obj X) ℝ ℝ (r + 1) _ = _
        rw [PaperLib.SSet.boundedCohomologyComparison_def]
        exact ConcreteCategory.congr_hom
          (HomologicalComplex.homologyπ_naturality
            (PaperLib.SSet.boundedCochainInclusion (TopCat.toSSet.obj X) ℝ ℝ) (r + 1)) z
      rw [← h1, ← h2]
      exact hzero
    obtain ⟨ψ, hψ⟩ :=
      ((PaperLib.SSet.cochainComplex (TopCat.toSSet.obj Pc) ℝ ℝ).moduleCat_homologyπ_eq_zero_iff
        (CochainComplex.prev_nat_succ r) zP).1 hπ0
    refine ⟨ψ, ?_⟩
    have h1 := congrArg
      ((PaperLib.SSet.cochainComplex (TopCat.toSSet.obj Pc) ℝ ℝ).iCycles (r + 1)) hψ
    have h2 := ConcreteCategory.congr_hom
      ((PaperLib.SSet.cochainComplex (TopCat.toSSet.obj Pc) ℝ ℝ).toCycles_i r (r + 1)) ψ
    have h3 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.toSSet.map (ιMap c))) (r + 1)) zC
    have h4 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        (PaperLib.SSet.boundedCochainInclusion (TopCat.toSSet.obj X) ℝ ℝ) (r + 1)) z
    simp only [ConcreteCategory.comp_apply, PaperLib.SSet.boundedCochainInclusion_f_apply] at h4
    have h5 : (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.toSSet.map (ιMap c))).f (r + 1)
        ((PaperLib.SSet.cochainComplex (TopCat.toSSet.obj X) ℝ ℝ).iCycles (r + 1) zC) =
        (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.toSSet.map (ιMap c))).f (r + 1) φ.1 :=
      congrArg ((SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.toSSet.map (ιMap c))).f (r + 1)) h4
    exact h2.symm.trans (h1.trans (h3.trans h5))
  let ψChoice : (c : M) →
      (PaperLib.SSet.cochainComplex (TopCat.toSSet.obj (TopCat.of (pathComponent c))) ℝ ℝ).X r :=
    fun c ↦ Classical.choose (hex_prim c)
  have hψChoice : ∀ c : M,
      (PaperLib.SSet.cochainComplex (TopCat.toSSet.obj (TopCat.of (pathComponent c))) ℝ ℝ).d
          r (r + 1) (ψChoice c) =
      (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.toSSet.map (ιMap c))).f (r + 1) φ.1 :=
    fun c ↦ Classical.choose_spec (hex_prim c)
  let compRep : M → M := fun y ↦
    Classical.choose (⟨y, rfl⟩ : ∃ c : M, pathComponent c = pathComponent y)
  have hcompRep_eq : ∀ y : M, pathComponent (compRep y) = pathComponent y :=
    fun y ↦ Classical.choose_spec (⟨y, rfl⟩ : ∃ c : M, pathComponent c = pathComponent y)
  have hcompRep_congr : ∀ {y₁ y₂ : M}, Joined y₁ y₂ → compRep y₁ = compRep y₂ := by
    intro y₁ y₂ hj
    have heq : pathComponent y₁ = pathComponent y₂ := Set.ext fun z ↦ ⟨hj.symm.trans, hj.trans⟩
    dsimp only [compRep]
    congr 1
    funext c
    rw [heq]
  let baseVert : ∀ {k : ℕ}, (TopCat.toSSet.obj X) _⦋k⦌ → M := fun σ ↦
    (X.toSSetObjEquiv _ σ) (StdSimplex.single 0)
  let liftSimp : ∀ {k : ℕ} (σ : (TopCat.toSSet.obj X) _⦋k⦌),
      (TopCat.toSSet.obj (TopCat.of (pathComponent (compRep (baseVert σ))))) _⦋k⦌ := fun {k} σ ↦
    let f := X.toSSetObjEquiv (op ⦋k⦌) σ
    have hf_mem : ∀ z : StdSimplex ℝ (Fin (k + 1)), f z ∈ pathComponent (compRep (baseVert σ)) := by
      intro z
      rw [hcompRep_eq]
      exact ⟨(PathConnectedSpace.somePath (StdSimplex.single 0) z).map f.continuous⟩
    ((TopCat.of (pathComponent (compRep (baseVert σ)))).toSSetObjEquiv (op ⦋k⦌)).symm
      ⟨fun z ↦ ⟨f z, hf_mem z⟩, Continuous.subtype_mk f.continuous hf_mem⟩
  have hlift_push : ∀ {k : ℕ} (σ : (TopCat.toSSet.obj X) _⦋k⦌),
      (TopCat.toSSet.map (ιMap (compRep (baseVert σ)))).app (op ⦋k⦌) (liftSimp σ) = σ := by
    intro k σ
    apply (X.toSSetObjEquiv (op ⦋k⦌)).injective
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
    ext z
    simp [liftSimp, ιMap]
  let ψ : (PaperLib.SSet.cochainComplex (TopCat.toSSet.obj X) ℝ ℝ).X r :=
    PaperLib.SSet.mkCochain (TopCat.toSSet.obj X) ℝ fun σ ↦
      PaperLib.SSet.cochainEval
        (TopCat.toSSet.obj (TopCat.of (pathComponent (compRep (baseVert σ)))))
        (liftSimp σ) (ψChoice (compRep (baseVert σ)))
  have hdψ : (PaperLib.SSet.cochainComplex (TopCat.toSSet.obj X) ℝ ℝ).d r (r + 1) ψ = φ.1 := by
    refine PaperLib.SSet.cochain_ext fun τ ↦ ?_
    let c := compRep (baseVert τ)
    let Pc := TopCat.of (pathComponent c)
    rw [PaperLib.SSet.cochainEval_d (TopCat.toSSet.obj X) (n := r)]
    have hface : ∀ t : Fin (r + 2),
        PaperLib.SSet.cochainEval (TopCat.toSSet.obj X) ((TopCat.toSSet.obj X).δ t τ) ψ =
        PaperLib.SSet.cochainEval (TopCat.toSSet.obj Pc) ((TopCat.toSSet.obj Pc).δ t (liftSimp τ))
          (ψChoice c) := by
      intro t
      rw [PaperLib.SSet.cochainEval_mkCochain]
      have hjoin : Joined (baseVert ((TopCat.toSSet.obj X).δ t τ)) (baseVert τ) := by
        have hv : baseVert ((TopCat.toSSet.obj X).δ t τ) =
            (X.toSSetObjEquiv (op ⦋r + 1⦌) τ) (StdSimplex.single (t.succAbove 0)) := by
          dsimp only [baseVert]
          change (X.toSSetObjEquiv (op ⦋r⦌) ((TopCat.toSSet.obj X).map (SimplexCategory.δ t).op τ))
            (StdSimplex.single 0) = _
          rw [TopCat.toSSetObjEquiv_naturality_apply (SimplexCategory.δ t), StdSimplex.map_single]
          rfl
        rw [hv]
        exact ⟨(PathConnectedSpace.somePath (StdSimplex.single (t.succAbove 0))
          (StdSimplex.single 0)).map (X.toSSetObjEquiv (op ⦋r + 1⦌) τ).continuous⟩
      have hce : compRep (baseVert ((TopCat.toSSet.obj X).δ t τ)) = c := hcompRep_congr hjoin
      have hsimp : HEq (liftSimp ((TopCat.toSSet.obj X).δ t τ))
          ((TopCat.toSSet.obj Pc).δ t (liftSimp τ)) := by
        have hpush1 := hlift_push ((TopCat.toSSet.obj X).δ t τ)
        have hpush2 : (TopCat.toSSet.map (ιMap c)).app (op ⦋r⦌)
            ((TopCat.toSSet.obj Pc).δ t (liftSimp τ)) = (TopCat.toSSet.obj X).δ t τ := by
          have hnat := NatTrans.naturality_apply (TopCat.toSSet.map (ιMap c))
            (SimplexCategory.δ t).op (liftSimp τ)
          change (TopCat.toSSet.map (ιMap c)).app (op ⦋r⦌)
            ((TopCat.toSSet.obj Pc).map (SimplexCategory.δ t).op (liftSimp τ)) = _
          rw [hnat, hlift_push τ]
          rfl
        have hcast : ∀ (c' : M) (hc' : c' = c)
            (s₁ : (TopCat.toSSet.obj (TopCat.of (pathComponent c'))) _⦋r⦌)
            (s₂ : (TopCat.toSSet.obj Pc) _⦋r⦌),
            (TopCat.toSSet.map (ιMap c')).app (op ⦋r⦌) s₁ =
            (TopCat.toSSet.map (ιMap c)).app (op ⦋r⦌) s₂ → HEq s₁ s₂ := by
          rintro c' rfl s₁ s₂ heq
          refine heq_of_eq ?_
          apply (Pc.toSSetObjEquiv (op ⦋r⦌)).injective
          ext z
          have hval := congrArg (fun u ↦ (X.toSSetObjEquiv (op ⦋r⦌) u) z) heq
          simpa [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ιMap, ContinuousMap.comp_apply, Pc]
            using hval
        exact hcast _ hce _ _ (hpush1.trans hpush2.symm)
      have hgen : ∀ (c' : M) (hc' : c' = c)
          (s₁ : (TopCat.toSSet.obj (TopCat.of (pathComponent c'))) _⦋r⦌)
          (s₂ : (TopCat.toSSet.obj Pc) _⦋r⦌),
          HEq s₁ s₂ →
          PaperLib.SSet.cochainEval (TopCat.toSSet.obj (TopCat.of (pathComponent c')))
            s₁ (ψChoice c') =
          PaperLib.SSet.cochainEval (TopCat.toSSet.obj Pc) s₂ (ψChoice c) := by
        rintro c' rfl s₁ s₂ hs
        cases eq_of_heq hs
        rfl
      exact hgen _ hce _ _ hsimp
    simp_rw [hface]
    rw [← PaperLib.SSet.cochainEval_d (TopCat.toSSet.obj Pc) (n := r), hψChoice c,
      PaperLib.SSet.cochainEval_cochainComplexMap, hlift_push τ]
  let zC := HomologicalComplex.cyclesMap
    (PaperLib.SSet.boundedCochainInclusion (TopCat.toSSet.obj X) ℝ ℝ) (r + 1) z
  have hzC : zC =
      (PaperLib.SSet.cochainComplex (TopCat.toSSet.obj X) ℝ ℝ).toCycles r (r + 1) ψ := by
    apply (ModuleCat.mono_iff_injective
      ((PaperLib.SSet.cochainComplex (TopCat.toSSet.obj X) ℝ ℝ).iCycles (r + 1))).1 inferInstance
    have h1 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        (PaperLib.SSet.boundedCochainInclusion (TopCat.toSSet.obj X) ℝ ℝ) (r + 1)) z
    simp only [ConcreteCategory.comp_apply, PaperLib.SSet.boundedCochainInclusion_f_apply] at h1
    have h2 := ConcreteCategory.congr_hom
      ((PaperLib.SSet.cochainComplex (TopCat.toSSet.obj X) ℝ ℝ).toCycles_i r (r + 1)) ψ
    exact h1.trans (hdψ.symm.trans h2.symm)
  have hnat : HomologicalComplex.homologyMap
      (PaperLib.SSet.boundedCochainInclusion (TopCat.toSSet.obj X) ℝ ℝ) (r + 1)
      ((PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj X) ℝ ℝ).homologyπ (r + 1) z) =
      (PaperLib.SSet.cochainComplex (TopCat.toSSet.obj X) ℝ ℝ).homologyπ (r + 1) zC :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality
        (PaperLib.SSet.boundedCochainInclusion (TopCat.toSSet.obj X) ℝ ℝ) (r + 1)) z
  change PaperLib.SSet.boundedCohomologyComparison (TopCat.toSSet.obj X) ℝ ℝ (r + 1) _ = 0
  rw [PaperLib.SSet.boundedCohomologyComparison_def, hnat, hzC]
  exact ConcreteCategory.congr_hom
    ((PaperLib.SSet.cochainComplex (TopCat.toSSet.obj X) ℝ ℝ).toCycles_comp_homologyπ r (r + 1)) ψ

end PathComponentReduction

/-! ### Part 3: Universal Cover Stabilizers and Alternating Čech Helpers -/

section StabilizerAndAlternating

/-- The stabilizer subgroup of the path component of `y₀` in `proj ⁻¹' V₀` under the deck action of
`FundamentalGroup P x₀`. -/
@[expose] def stabSubgroup {P : Type} [TopologicalSpace P] (x₀ : P) (V₀ : Set P)
    (y₀ : TauCeti.UniversalCover x₀) (hy₀ : y₀.proj ∈ V₀) :
    Subgroup (FundamentalGroup P x₀) where
  carrier := { g | g • y₀ ∈ pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V₀) y₀ }
  one_mem' := by
    rw [Set.mem_ofPred_eq, one_smul]
    exact mem_pathComponentIn_self hy₀
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq, mul_smul]
    have hgh : JoinedIn (TauCeti.UniversalCover.proj ⁻¹' V₀) (g • y₀) (g • (h • y₀)) := by
      obtain ⟨γ, hγ⟩ := hh
      refine ⟨γ.map (continuous_const_smul g), fun t ↦ ?_⟩
      change (g • γ t).proj ∈ V₀
      rw [TauCeti.UniversalCover.proj_smul]
      exact hγ t
    exact hg.trans hgh
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq]
    obtain ⟨γ, hγ⟩ := hg
    have hinv : JoinedIn (TauCeti.UniversalCover.proj ⁻¹' V₀) (g⁻¹ • y₀) (g⁻¹ • (g • y₀)) := by
      refine ⟨γ.map (continuous_const_smul g⁻¹), fun t ↦ ?_⟩
      change (g⁻¹ • γ t).proj ∈ V₀
      rw [TauCeti.UniversalCover.proj_smul]
      exact hγ t
    rw [inv_smul_smul] at hinv
    exact hinv.symm

lemma hasFoelnerSets_stabSubgroup {P : Type} [TopologicalSpace P]
    [LocallyPathConnectedSpace P] [TauCeti.SemilocallySimplyConnectedSpace P]
    (x₀ : P) {V₀ : Set P}
    (hV₀_am : ∀ x : V₀,
      TauCeti.HasFoelnerSets (FundamentalGroup.map (ContinuousMap.subtypeVal V₀) x).range)
    (y₀ : TauCeti.UniversalCover x₀) (hy₀ : y₀.proj ∈ V₀) :
    TauCeti.HasFoelnerSets (stabSubgroup x₀ V₀ y₀ hy₀) := by
  obtain ⟨α, hα⟩ := TauCeti.UniversalCover.surjective_ofBasedPath x₀ y₀
  let u₀ : P := α.endpoint
  have hu₀_eq : u₀ = y₀.proj := by rw [← hα, TauCeti.UniversalCover.proj_ofBasedPath]
  have hu₀ : u₀ ∈ V₀ := hu₀_eq ▸ hy₀
  let q₀ : Path.Homotopic.Quotient x₀ u₀ := Path.Homotopic.Quotient.mk α.toPath
  let conjHom : FundamentalGroup P x₀ →* FundamentalGroup P u₀ := {
    toFun := fun g ↦ FundamentalGroup.fromPath (q₀.symm.trans (g.toPath.trans q₀))
    map_one' := by
      apply CategoryTheory.End.ext
      change q₀.symm.trans ((Path.Homotopic.Quotient.refl x₀).trans q₀) =
        Path.Homotopic.Quotient.refl u₀
      rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans]
    map_mul' := fun g h ↦ by
      apply CategoryTheory.End.ext
      change q₀.symm.trans ((h.toPath.trans g.toPath).trans q₀) =
        (q₀.symm.trans (h.toPath.trans q₀)).trans (q₀.symm.trans (g.toPath.trans q₀))
      calc q₀.symm.trans ((h.toPath.trans g.toPath).trans q₀)
          = q₀.symm.trans (h.toPath.trans (g.toPath.trans q₀)) := by
            rw [Path.Homotopic.Quotient.trans_assoc]
        _ = q₀.symm.trans (h.toPath.trans ((q₀.trans q₀.symm).trans (g.toPath.trans q₀))) := by
            rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
        _ = (q₀.symm.trans (h.toPath.trans q₀)).trans (q₀.symm.trans (g.toPath.trans q₀)) := by
            simp only [Path.Homotopic.Quotient.trans_assoc] }
  have hconj_inj : Function.Injective conjHom := by
    intro g₁ g₂ heq
    have hp : q₀.symm.trans (g₁.toPath.trans q₀) = q₀.symm.trans (g₂.toPath.trans q₀) :=
      congrArg FundamentalGroup.toPath heq
    have hp1 := congrArg (fun r ↦ (q₀.trans r).trans q₀.symm) hp
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans] at hp1
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at hp1
    exact CategoryTheory.End.ext hp1
  have hmem_range : ∀ g : stabSubgroup x₀ V₀ y₀ hy₀,
      conjHom g.1 ∈ (FundamentalGroup.map (ContinuousMap.subtypeVal V₀) ⟨u₀, hu₀⟩).range := by
    intro ⟨g, hg⟩
    have hginv : g⁻¹ ∈ stabSubgroup x₀ V₀ y₀ hy₀ := (stabSubgroup x₀ V₀ y₀ hy₀).inv_mem hg
    obtain ⟨γLift, hγLift⟩ := hginv
    let γ : Path u₀ u₀ :=
      (γLift.map (TauCeti.UniversalCover.continuous_proj x₀)).cast hu₀_eq
        (by rw [TauCeti.UniversalCover.proj_smul, hu₀_eq])
    have hγ_mem : ∀ t, γ t ∈ V₀ := fun t ↦ hγLift t
    let γV : Path (⟨u₀, hu₀⟩ : V₀) ⟨u₀, hu₀⟩ := {
      toFun := fun t ↦ ⟨γ t, hγ_mem t⟩
      continuous_toFun := Continuous.subtype_mk γ.continuous hγ_mem
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γV), ?_⟩
    have hγ0 : γ 0 = (TauCeti.UniversalCover.ofBasedPath x₀ α).proj := by
      rw [TauCeti.UniversalCover.proj_ofBasedPath]
      exact γ.source
    let γLift' : Path (TauCeti.UniversalCover.ofBasedPath x₀ α)
        (g⁻¹ • TauCeti.UniversalCover.ofBasedPath x₀ α) := γLift.cast hα (by rw [hα])
    have hlift : (γLift' : C(unitInterval, TauCeti.UniversalCover x₀)) =
        (TauCeti.UniversalCover.isCoveringMap x₀).liftPath γ
          (TauCeti.UniversalCover.ofBasedPath x₀ α) hγ0 :=
      ((TauCeti.UniversalCover.isCoveringMap x₀).eq_liftPath_iff'
        (γ := γ) (e := TauCeti.UniversalCover.ofBasedPath x₀ α) (γ_0 := hγ0) (Γ := γLift')).2
        ⟨by ext t; rfl, γLift'.source⟩
    have hend : TauCeti.UniversalCover.ofBasedPath x₀ (α.append γ) =
        g⁻¹ • TauCeti.UniversalCover.ofBasedPath x₀ α := by
      rw [← TauCeti.UniversalCover.liftPath_apply_one_eq_ofBasedPath_append, ← hlift]
      exact γLift'.target
    rw [TauCeti.UniversalCover.ofBasedPath_def, TauCeti.UniversalCover.ofBasedPath_def,
      TauCeti.UniversalCover.inv_smul_mk] at hend
    have hqγ : q₀.trans (Path.Homotopic.Quotient.mk γ) = g.toPath.trans q₀ := by
      have h2 := ((TauCeti.UniversalCover.mk.injEq _ _ _ _).mp hend).2
      have hcast : HEq (Path.Homotopic.Quotient.mk (α.append γ).toPath)
          (q₀.trans (Path.Homotopic.Quotient.mk γ)) := by
        rw [← Path.Homotopic.Quotient.mk_trans]
        exact Path.Homotopic.hpath_hext (fun _ ↦ rfl)
      exact eq_of_heq (hcast.symm.trans h2)
    have hγ_conj : Path.Homotopic.Quotient.mk γ = q₀.symm.trans (g.toPath.trans q₀) := by
      have h := congrArg (fun r ↦ q₀.symm.trans r) hqγ
      simpa only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans] using h
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk (γV.map continuous_subtype_val) =
      q₀.symm.trans (g.toPath.trans q₀)
    rw [← hγ_conj]
    rfl
  let φ : stabSubgroup x₀ V₀ y₀ hy₀ →*
      (FundamentalGroup.map (ContinuousMap.subtypeVal V₀) ⟨u₀, hu₀⟩).range := {
    toFun := fun g ↦ ⟨conjHom g.1, hmem_range g⟩
    map_one' := Subtype.ext (map_one conjHom)
    map_mul' := fun a b ↦ Subtype.ext (map_mul conjHom a.1 b.1) }
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Subtype.ext (hconj_inj (congrArg Subtype.val hab))
  exact hasFoelnerSets_of_injective φ hφ_inj (hV₀_am ⟨u₀, hu₀⟩)

private lemma cechDiff_swap_adj {α : Type*} {k : ℕ} (c : (Fin (k + 1) → α) → ℝ)
    (hc : ∀ (g : Fin (k + 1) → α) (π : Equiv.Perm (Fin (k + 1))),
      c (g ∘ π) = (Equiv.Perm.sign π : ℝ) * c g)
    (f : Fin (k + 2) → α) (i : Fin (k + 1)) :
    ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (f ∘ Equiv.swap i.castSucc i.succ ∘ j.succAbove) =
      -(∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (f ∘ j.succAbove)) := by
  let τ : Equiv.Perm (Fin (k + 2)) := Equiv.swap i.castSucc i.succ
  have hcomp_succ : τ ∘ i.succ.succAbove = i.castSucc.succAbove := by
    funext t
    change τ (i.succ.succAbove t) = i.castSucc.succAbove t
    by_cases ht : t < i
    · have hlt1 : t.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.2 ht
      have hlt2 : t.castSucc < i.succ := lt_trans hlt1 Fin.castSucc_lt_succ
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt2, Fin.succAbove_of_castSucc_lt _ _ hlt1]
      exact Equiv.swap_apply_of_ne_of_ne hlt1.ne hlt2.ne
    · by_cases hteq : t = i
      · subst hteq
        rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ,
          Fin.succAbove_of_le_castSucc _ _ le_rfl]
        exact Equiv.swap_apply_left _ _
      · have hgt : i < t := lt_of_le_of_ne (not_lt.1 ht) (Ne.symm hteq)
        have h1 : i.succ ≤ t.castSucc := Fin.succ_le_castSucc_iff.2 hgt
        have h2 : i.castSucc ≤ t.castSucc := le_trans Fin.castSucc_lt_succ.le h1
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
        exact Equiv.swap_apply_of_ne_of_ne
          (lt_of_lt_of_le Fin.castSucc_lt_succ (le_trans h1 Fin.castSucc_lt_succ.le)).ne'
          (lt_of_le_of_lt h1 Fin.castSucc_lt_succ).ne'
  rw [← Finset.sum_neg_distrib]
  have hbij : ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (f ∘ τ ∘ j.succAbove) =
      ∑ j : Fin (k + 2), (-1 : ℝ) ^ ((τ j : Fin (k + 2)) : ℕ) *
        c (f ∘ τ ∘ (τ j).succAbove) :=
    (Equiv.sum_comp τ (fun j ↦ (-1 : ℝ) ^ (j : ℕ) * c (f ∘ τ ∘ j.succAbove))).symm
  rw [hbij]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj1 : j = i.castSucc
  · subst hj1
    have hτj : τ i.castSucc = i.succ := Equiv.swap_apply_left _ _
    rw [hτj, hcomp_succ, Fin.val_succ, pow_succ, Fin.val_castSucc]
    ring
  · by_cases hj2 : j = i.succ
    · subst hj2
      have hτj : τ i.succ = i.castSucc := Equiv.swap_apply_right _ _
      have hcomp : τ ∘ i.castSucc.succAbove = i.succ.succAbove := by
        funext t
        have := congrArg τ (congrFun hcomp_succ t)
        simpa [τ] using this.symm
      rw [hτj, hcomp, Fin.val_castSucc, Fin.val_succ, pow_succ]
      ring
    · have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne hj1 hj2
      rw [hτj]
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hj1)
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (Ne.symm hj2)
      have hab : a ≠ b := fun h ↦ by
        subst h
        exact (Fin.castSucc_lt_succ (i := i)).ne (ha.symm.trans hb)
      have hcomp : τ ∘ j.succAbove = j.succAbove ∘ Equiv.swap a b := by
        funext t
        change τ (j.succAbove t) = j.succAbove (Equiv.swap a b t)
        by_cases hta : t = a
        · subst hta; rw [ha, Equiv.swap_apply_left, Equiv.swap_apply_left, hb]
        · by_cases htb : t = b
          · subst htb; rw [hb, Equiv.swap_apply_right, Equiv.swap_apply_right, ha]
          · rw [Equiv.swap_apply_of_ne_of_ne hta htb]
            exact Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ hta (Fin.succAbove_right_injective (h.trans ha.symm)))
              (fun h ↦ htb (Fin.succAbove_right_injective (h.trans hb.symm)))
      rw [hcomp, ← Function.comp_assoc, hc, Equiv.Perm.sign_swap hab]
      simp

lemma cechDiff_alternating {α : Type*} {k : ℕ} (c : (Fin (k + 1) → α) → ℝ)
    (hc : ∀ (g : Fin (k + 1) → α) (π : Equiv.Perm (Fin (k + 1))),
      c (g ∘ π) = (Equiv.Perm.sign π : ℝ) * c g)
    (f : Fin (k + 2) → α) (σ : Equiv.Perm (Fin (k + 2))) :
    ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (f ∘ σ ∘ j.succAbove) =
      (Equiv.Perm.sign σ : ℝ) *
        ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (f ∘ j.succAbove) := by
  have hadj : ∀ (g : Fin (k + 2) → α) (i : Fin (k + 1)),
      ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (g ∘ Equiv.swap i.castSucc i.succ ∘ j.succAbove) =
        -(∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (g ∘ j.succAbove)) :=
    fun g i ↦ cechDiff_swap_adj c hc g i
  have hswap : ∀ (d : ℕ) (a b : Fin (k + 2)), a.val + d = b.val → a ≠ b →
      ∀ (g : Fin (k + 2) → α),
        ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (g ∘ Equiv.swap a b ∘ j.succAbove) =
          -(∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (g ∘ j.succAbove)) := by
    intro d
    induction d with
    | zero => intro a b h hab; exact absurd (Fin.ext (by omega)) hab
    | succ d ih =>
      intro a b h hab g
      cases d with
      | zero =>
        let i : Fin (k + 1) := ⟨a.val, by omega⟩
        have ha : i.castSucc = a := Fin.ext rfl
        have hb : i.succ = b := Fin.ext (by simp [i]; omega)
        rw [← ha, ← hb]
        exact hadj g i
      | succ d' =>
        let i : Fin (k + 1) := ⟨a.val, by omega⟩
        let a' : Fin (k + 2) := i.succ
        have ha : i.castSucc = a := Fin.ext rfl
        have ha'b : a' ≠ b := fun h' ↦ by
          have := congrArg Fin.val h'
          simp [a', i] at this
          omega
        have hconj : Equiv.swap a b =
            Equiv.swap i.castSucc i.succ * Equiv.swap a' b * Equiv.swap i.castSucc i.succ := by
          refine Equiv.ext fun x ↦ ?_
          have hne : a' ≠ a := by rw [← ha]; exact (Fin.castSucc_lt_succ (i := i)).ne'
          change Equiv.swap a b x =
            Equiv.swap i.castSucc i.succ (Equiv.swap a' b (Equiv.swap i.castSucc i.succ x))
          rw [ha]
          change Equiv.swap a b x = Equiv.swap a a' (Equiv.swap a' b (Equiv.swap a a' x))
          by_cases hxa : x = a
          · rw [hxa, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hab.symm ha'b.symm]
          · by_cases hxb : x = b
            · rw [hxb, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hab.symm ha'b.symm,
                Equiv.swap_apply_right, Equiv.swap_apply_right]
            · by_cases hxa' : x = a'
              · rw [hxa', Equiv.swap_apply_of_ne_of_ne hne ha'b, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne hne.symm hab, Equiv.swap_apply_left]
              · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
                  Equiv.swap_apply_of_ne_of_ne hxa hxa',
                  Equiv.swap_apply_of_ne_of_ne hxa' hxb,
                  Equiv.swap_apply_of_ne_of_ne hxa hxa']
        have hcomp : ∀ j : Fin (k + 2), g ∘ Equiv.swap a b ∘ j.succAbove =
            ((g ∘ Equiv.swap i.castSucc i.succ) ∘ Equiv.swap a' b) ∘
              Equiv.swap i.castSucc i.succ ∘ j.succAbove := fun j ↦ by
          funext x; change g (Equiv.swap a b (j.succAbove x)) = _; rw [hconj]; rfl
        simp_rw [hcomp]
        rw [hadj ((g ∘ Equiv.swap i.castSucc i.succ) ∘ Equiv.swap a' b) i]
        have hcomp2 : ∀ j : Fin (k + 2),
            ((g ∘ Equiv.swap i.castSucc i.succ) ∘ Equiv.swap a' b) ∘ j.succAbove =
              (g ∘ Equiv.swap i.castSucc i.succ) ∘ Equiv.swap a' b ∘ j.succAbove := fun _ ↦ rfl
        simp_rw [hcomp2]
        rw [ih a' b (by simp [a', i]; omega) ha'b (g ∘ Equiv.swap i.castSucc i.succ)]
        have hcomp3 : ∀ j : Fin (k + 2),
            (g ∘ Equiv.swap i.castSucc i.succ) ∘ j.succAbove =
              g ∘ Equiv.swap i.castSucc i.succ ∘ j.succAbove := fun _ ↦ rfl
        simp_rw [hcomp3]
        rw [hadj g i]
        ring
  have hswap_any : ∀ (a b : Fin (k + 2)), a ≠ b → ∀ (g : Fin (k + 2) → α),
      ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (g ∘ Equiv.swap a b ∘ j.succAbove) =
        -(∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (g ∘ j.succAbove)) := by
    intro a b hab g
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hswap (b.val - a.val) a b (by omega) hab g
    · rw [Equiv.swap_comm]
      exact hswap (a.val - b.val) b a (by omega) hab.symm g
  induction σ using Equiv.Perm.swap_induction_on generalizing f with
  | one => simp
  | swap_mul τ a b hab ih =>
    have hcomp : ∀ j : Fin (k + 2),
        f ∘ (Equiv.swap a b * τ : Equiv.Perm (Fin (k + 2))) ∘ j.succAbove =
          (f ∘ Equiv.swap a b) ∘ τ ∘ j.succAbove := fun _ ↦ rfl
    simp_rw [hcomp]
    rw [ih (f ∘ Equiv.swap a b)]
    have hcomp2 : ∀ j : Fin (k + 2),
        (f ∘ Equiv.swap a b) ∘ j.succAbove = f ∘ Equiv.swap a b ∘ j.succAbove := fun _ ↦ rfl
    simp_rw [hcomp2]
    rw [hswap_any a b hab f, map_mul, Equiv.Perm.sign_swap hab]
    simp [mul_neg, neg_mul]

end StabilizerAndAlternating

/-! ### Part 4: Universal-Cover Components, Deck Action, and Double-Sum Cancellation -/

section UniversalCoverPrelim

lemma cechDiff_eq_zero_of_not_injective {α : Type*} {k : ℕ} (c : (Fin (k + 1) → α) → ℝ)
    (hc : ∀ (g : Fin (k + 1) → α) (π : Equiv.Perm (Fin (k + 1))),
      c (g ∘ π) = (Equiv.Perm.sign π : ℝ) * c g)
    {f : Fin (k + 2) → α} (hf : ¬ Function.Injective f) :
    ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (f ∘ j.succAbove) = 0 := by
  have hex : ∃ a b : Fin (k + 2), a ≠ b ∧ f a = f b := by
    by_contra h
    push Not at h
    exact hf fun a b hab ↦ by_contra fun hne ↦ h a b hne hab
  obtain ⟨a, b, hab, hfab⟩ := hex
  have hfix : f ∘ Equiv.swap a b = f := by
    funext x
    by_cases hxa : x = a
    · simp [hxa, hfab]
    · by_cases hxb : x = b
      · simp [hxb, hfab]
      · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have h1 := cechDiff_alternating c hc f (Equiv.swap a b)
  have hcomp : ∀ j : Fin (k + 2), f ∘ Equiv.swap a b ∘ j.succAbove = f ∘ j.succAbove := fun j ↦ by
    funext t; exact congrFun hfix (j.succAbove t)
  simp_rw [hcomp] at h1
  rw [Equiv.Perm.sign_swap hab] at h1
  norm_num at h1
  linarith

lemma succAbove_succ_comp_succAbove {m : ℕ} {i j : Fin (m + 1)} (hij : i ≤ j) :
    j.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ j.succAbove := by
  funext t
  change j.succ.succAbove (i.succAbove t) = i.castSucc.succAbove (j.succAbove t)
  by_cases hti : t.castSucc < i
  · have htj : t.castSucc < j := lt_of_lt_of_le hti hij
    have h1 : (t.castSucc).castSucc < j.succ :=
      lt_trans (Fin.castSucc_lt_castSucc_iff.2 htj) Fin.castSucc_lt_succ
    have h2 : (t.castSucc).castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.2 hti
    rw [Fin.succAbove_of_castSucc_lt _ _ hti, Fin.succAbove_of_castSucc_lt _ _ h1,
      Fin.succAbove_of_castSucc_lt _ _ htj, Fin.succAbove_of_castSucc_lt _ _ h2]
  · have hi_le : i ≤ t.castSucc := not_lt.1 hti
    by_cases htj : t.castSucc < j
    · have h1 : t.succ.castSucc < j.succ := Fin.succ_lt_succ_iff.2 htj
      have h2 : i.castSucc ≤ t.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.2 hi_le
      rw [Fin.succAbove_of_le_castSucc _ _ hi_le, Fin.succAbove_of_castSucc_lt _ _ h1,
        Fin.succAbove_of_castSucc_lt _ _ htj, Fin.succAbove_of_le_castSucc _ _ h2]
      exact Fin.ext (by simp)
    · have hj_le : j ≤ t.castSucc := not_lt.1 htj
      have h1 : j.succ ≤ t.succ.castSucc := Fin.succ_le_succ_iff.2 hj_le
      have h2 : i.castSucc ≤ t.succ.castSucc :=
        le_trans (Fin.castSucc_le_castSucc_iff.2 (le_trans hij hj_le)) Fin.castSucc_lt_succ.le
      rw [Fin.succAbove_of_le_castSucc _ _ hi_le, Fin.succAbove_of_le_castSucc _ _ h1,
        Fin.succAbove_of_le_castSucc _ _ hj_le, Fin.succAbove_of_le_castSucc _ _ h2]

lemma double_sum_succAbove_eq_zero {m : ℕ} (F : Fin (m + 2) → Fin (m + 1) → ℝ)
    (hF : ∀ i j : Fin (m + 1), i ≤ j → F j.succ i = F i.castSucc j) :
    ∑ j : Fin (m + 2), ∑ i : Fin (m + 1), (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) * F j i = 0 := by
  let S : Finset (Fin (m + 2) × Fin (m + 1)) := Finset.univ
  let P : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let A : Finset (Fin (m + 2) × Fin (m + 1)) := S.filter fun q ↦ q.2.castSucc < q.1
  let B : Finset (Fin (m + 2) × Fin (m + 1)) := S.filter fun q ↦ ¬ q.2.castSucc < q.1
  rw [← Finset.sum_product', Finset.univ_product_univ,
    ← Finset.sum_filter_add_sum_filter_not S (fun q ↦ q.2.castSucc < q.1)]
  have hsumA : ∑ q ∈ A, (-1 : ℝ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) * F q.1 q.2 =
      ∑ p ∈ P, (-1 : ℝ) ^ (((p.2 : ℕ) + 1) + (p.1 : ℕ)) * F p.2.succ p.1 := by
    refine Finset.sum_bij (fun q hq ↦ (q.2, q.1.pred (by
        intro h0
        have hlt : q.2.castSucc < q.1 := (Finset.mem_filter.1 hq).2
        rw [h0] at hlt
        exact Fin.not_lt_zero _ hlt))) ?_ ?_ ?_ ?_
    · intro q hq
      have hlt : q.2.castSucc < q.1 := (Finset.mem_filter.1 hq).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      rw [Fin.le_def, Fin.val_pred]
      have hlt' : (q.2 : ℕ) < (q.1 : ℕ) := Fin.lt_def.1 hlt
      omega
    · intro q₁ _ q₂ _ heq
      exact Prod.ext (Fin.pred_inj.1 (Prod.mk.inj heq).2) (Prod.mk.inj heq).1
    · intro p hp
      have hle : p.1 ≤ p.2 := (Finset.mem_filter.1 hp).2
      refine ⟨(p.2.succ, p.1), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.2 hle) Fin.castSucc_lt_succ⟩, ?_⟩
      ext <;> simp
    · intro q hq
      have hlt : q.2.castSucc < q.1 := (Finset.mem_filter.1 hq).2
      have hne : q.1 ≠ 0 := by intro h0; rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
      have hs : (q.1.pred hne).succ = q.1 := Fin.succ_pred q.1 hne
      have hval : (q.1.pred hne : ℕ) + 1 = (q.1 : ℕ) := by rw [← Fin.val_succ, hs]
      dsimp only
      rw [hs, hval]
  have hsumB : ∑ q ∈ B, (-1 : ℝ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) * F q.1 q.2 =
      ∑ p ∈ P, (-1 : ℝ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * F p.1.castSucc p.2 := by
    refine Finset.sum_bij (fun q hq ↦ (⟨q.1.val, by
        have hle := not_lt.1 (Finset.mem_filter.1 hq).2
        have := Fin.le_def.1 hle
        simp only [Fin.val_castSucc] at this
        omega⟩, q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      have hle := not_lt.1 (Finset.mem_filter.1 hq).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change (q.1 : ℕ) ≤ (q.2 : ℕ)
      have := Fin.le_def.1 hle
      simpa [Fin.val_castSucc] using this
    · intro q₁ _ q₂ _ heq
      exact Prod.ext (Fin.ext (congrArg (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1.val) heq))
        (congrArg (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.2) heq)
    · intro p hp
      have hle : p.1 ≤ p.2 := (Finset.mem_filter.1 hp).2
      refine ⟨(p.1.castSucc, p.2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        not_lt.2 (Fin.castSucc_le_castSucc_iff.2 hle)⟩, ?_⟩
      ext <;> simp
    · intro q hq
      have hcs : (⟨q.1.val, by
          have hle := not_lt.1 (Finset.mem_filter.1 hq).2
          have := Fin.le_def.1 hle
          simp only [Fin.val_castSucc] at this
          omega⟩ : Fin (m + 1)).castSucc = q.1 := Fin.ext rfl
      simp [hcs]
  change (∑ q ∈ A, _) + (∑ q ∈ B, _) = 0
  rw [hsumA, hsumB, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hle : p.1 ≤ p.2 := (Finset.mem_filter.1 hp).2
  rw [hF p.1 p.2 hle]
  have hexp : (p.2 : ℕ) + 1 + (p.1 : ℕ) = ((p.1 : ℕ) + (p.2 : ℕ)) + 1 := by omega
  rw [hexp, pow_succ]
  ring

/-- The finite intersection `⋂ j, W (I j)` of cover pieces indexed by a strictly increasing tuple
`I : Fin (k + 1) ↪o Fin (r + 1)`. -/
@[expose] def openInter {P : Type} {r k : ℕ} (W : Fin (r + 1) → Set P)
    (I : Fin (k + 1) ↪o Fin (r + 1)) : Set P :=
  ⋂ j, W (I j)

/-- The `j`-th face subtuple `Fin (k + 1) ↪o Fin (r + 1)` obtained by omitting index `j` from
`I : Fin (k + 2) ↪o Fin (r + 1)`. -/
@[expose] def faceIdx {r k : ℕ} (j : Fin (k + 2)) (I : Fin (k + 2) ↪o Fin (r + 1)) :
    Fin (k + 1) ↪o Fin (r + 1) :=
  (Fin.succAboveOrderEmb j).trans I

lemma openInter_subset_faceIdx {P : Type} {r k : ℕ} (W : Fin (r + 1) → Set P)
    (j : Fin (k + 2)) (I : Fin (k + 2) ↪o Fin (r + 1)) :
    openInter W I ⊆ openInter W (faceIdx j I) := fun _ hx ↦
  Set.mem_iInter.2 fun t ↦ Set.mem_iInter.1 hx (j.succAbove t)

lemma openInter_subset_zero {P : Type} {r k : ℕ} (W : Fin (r + 1) → Set P)
    (I : Fin (k + 1) ↪o Fin (r + 1)) :
    openInter W I ⊆ W (I 0) := fun _ hx ↦ Set.mem_iInter.1 hx 0

lemma hasFoelnerSets_subset {P : Type} [TopologicalSpace P] {U V : Set P} (hUV : U ⊆ V)
    (hV : ∀ x : V,
      TauCeti.HasFoelnerSets (FundamentalGroup.map (ContinuousMap.subtypeVal V) x).range) :
    ∀ x : U,
      TauCeti.HasFoelnerSets (FundamentalGroup.map (ContinuousMap.subtypeVal U) x).range := by
  intro x
  let incU : C(U, P) := ContinuousMap.subtypeVal U
  let incV : C(V, P) := ContinuousMap.subtypeVal V
  let fUV : C(U, V) := ⟨Set.inclusion hUV, continuous_inclusion hUV⟩
  let φ : (FundamentalGroup.map incU x).range →*
      (FundamentalGroup.map incV ⟨x.1, hUV x.2⟩).range := {
    toFun := fun g ↦ ⟨g.1, by
      obtain ⟨γ, hγ⟩ := g.2
      refine ⟨FundamentalGroup.map fUV x γ, ?_⟩
      rw [← hγ]
      have hcomp : incV.comp fUV = incU := by ext; rfl
      have h1 := congrArg (fun m ↦ m γ) (FundamentalGroup.map_comp incV fUV x)
      have h2 : FundamentalGroup.map (incV.comp fUV) x γ =
          FundamentalGroup.map incU x γ := eq_of_heq (by cases hcomp; rfl)
      exact h1.symm.trans h2⟩
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }
  exact hasFoelnerSets_of_injective φ
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : (FundamentalGroup.map incV ⟨x.1, hUV x.2⟩).range ↦
      z.1) h))
    (hV ⟨x.1, hUV x.2⟩)

/-- The type of path components of the preimage `proj ⁻¹' V₀` in the universal cover
`TauCeti.UniversalCover x₀`. -/
@[expose] def Comp {P : Type} [TopologicalSpace P] (x₀ : P) (V₀ : Set P) : Type :=
  { V : Set (TauCeti.UniversalCover x₀) //
    ∃ y : TauCeti.UniversalCover x₀, y.proj ∈ V₀ ∧
      V = pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V₀) y }

lemma image_smul_pathComponentIn {P : Type} [TopologicalSpace P] (x₀ : P) (V₀ : Set P)
    (g : FundamentalGroup P x₀) (y : TauCeti.UniversalCover x₀) :
    (g • ·) '' pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V₀) y =
      pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V₀) (g • y) := by
  ext z
  constructor
  · rintro ⟨w, ⟨γ, hγ⟩, rfl⟩
    refine ⟨γ.map (continuous_const_smul g), fun t ↦ ?_⟩
    change (g • γ t).proj ∈ V₀
    rw [TauCeti.UniversalCover.proj_smul]
    exact hγ t
  · rintro ⟨γ, hγ⟩
    refine ⟨g⁻¹ • z, ⟨?_, ?_⟩, smul_inv_smul g z⟩
    · exact (γ.map (continuous_const_smul g⁻¹)).cast (inv_smul_smul g y).symm rfl
    · intro t
      change (g⁻¹ • γ t).proj ∈ V₀
      rw [TauCeti.UniversalCover.proj_smul]
      exact hγ t

/-- The left action of the deck transformation group `FundamentalGroup P x₀` on `Comp x₀ V₀`. -/
@[expose] def smulComp {P : Type} [TopologicalSpace P] (x₀ : P) (V₀ : Set P)
    (g : FundamentalGroup P x₀) (V : Comp x₀ V₀) : Comp x₀ V₀ :=
  ⟨(g • ·) '' V.1, by
    obtain ⟨y, hy, hV⟩ := V.2
    refine ⟨g • y, ?_, ?_⟩
    · rw [TauCeti.UniversalCover.proj_smul]; exact hy
    · rw [hV, image_smul_pathComponentIn]⟩

@[simp]
lemma one_smulComp {P : Type} [TopologicalSpace P] (x₀ : P) (V₀ : Set P) (V : Comp x₀ V₀) :
    smulComp x₀ V₀ 1 V = V := by
  apply Subtype.ext
  change ((1 : FundamentalGroup P x₀) • ·) '' V.1 = V.1
  simp [one_smul]

lemma mul_smulComp {P : Type} [TopologicalSpace P] (x₀ : P) (V₀ : Set P)
    (g h : FundamentalGroup P x₀) (V : Comp x₀ V₀) :
    smulComp x₀ V₀ (g * h) V = smulComp x₀ V₀ g (smulComp x₀ V₀ h V) := by
  apply Subtype.ext
  change ((g * h) • ·) '' V.1 = (g • ·) '' ((h • ·) '' V.1)
  rw [← Set.image_comp]
  congr 1
  funext y
  exact mul_smul g h y

lemma smulComp_eq_self_iff {P : Type} [TopologicalSpace P] (x₀ : P) (V₀ : Set P)
    {V : Comp x₀ V₀} {y : TauCeti.UniversalCover x₀} (hy : y.proj ∈ V₀)
    (hV : V.1 = pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V₀) y)
    (g : FundamentalGroup P x₀) :
    smulComp x₀ V₀ g V = V ↔ g ∈ stabSubgroup x₀ V₀ y hy := by
  constructor
  · intro heq
    have hmem : y ∈ V.1 := by rw [hV]; exact mem_pathComponentIn_self hy
    have hgm : g • y ∈ (smulComp x₀ V₀ g V).1 := ⟨y, hmem, rfl⟩
    rw [heq, hV] at hgm
    exact hgm
  · intro hg
    apply Subtype.ext
    change (g • ·) '' V.1 = V.1
    rw [hV, image_smul_pathComponentIn]
    exact Set.ext fun z ↦ ⟨hg.trans, hg.symm.trans⟩

/-- The canonical map `Comp x₀ U → Comp x₀ V` induced by an inclusion `U ⊆ V`. -/
@[expose] def inclComp {P : Type} [TopologicalSpace P] (x₀ : P) {U V : Set P} (hUV : U ⊆ V)
    (C : Comp x₀ U) : Comp x₀ V :=
  let y := Classical.choose C.2
  have hy : y.proj ∈ U := (Classical.choose_spec C.2).1
  ⟨pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V) y, ⟨y, hUV hy, rfl⟩⟩

lemma inclComp_eq_of_mem {P : Type} [TopologicalSpace P] (x₀ : P) {U V : Set P}
    (hUV : U ⊆ V) (C : Comp x₀ U) {y : TauCeti.UniversalCover x₀} (hy : y ∈ C.1) :
    (inclComp x₀ hUV C).1 = pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V) y := by
  let y₀ := Classical.choose C.2
  have hC : C.1 = pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' U) y₀ :=
    (Classical.choose_spec C.2).2
  rw [hC] at hy
  have hjoin : JoinedIn (TauCeti.UniversalCover.proj ⁻¹' V) y₀ y :=
    hy.mono (Set.preimage_mono hUV)
  exact Set.ext fun z ↦ ⟨hjoin.symm.trans, hjoin.trans⟩

lemma smulComp_inclComp {P : Type} [TopologicalSpace P] (x₀ : P) {U V : Set P}
    (hUV : U ⊆ V) (g : FundamentalGroup P x₀) (C : Comp x₀ U) :
    inclComp x₀ hUV (smulComp x₀ U g C) = smulComp x₀ V g (inclComp x₀ hUV C) := by
  obtain ⟨y, hy, hC⟩ := C.2
  have hyC : y ∈ C.1 := by rw [hC]; exact mem_pathComponentIn_self hy
  have hgy : g • y ∈ (smulComp x₀ U g C).1 := ⟨y, hyC, rfl⟩
  apply Subtype.ext
  rw [inclComp_eq_of_mem x₀ hUV (smulComp x₀ U g C) hgy]
  change _ = (g • ·) '' (inclComp x₀ hUV C).1
  rw [inclComp_eq_of_mem x₀ hUV C hyC, image_smul_pathComponentIn]

/-- The deck transformation `g • ·` as an endomorphism in `TopCat`. -/
@[expose] def deckTop {P : Type} [TopologicalSpace P] (x₀ : P) (g : FundamentalGroup P x₀) :
    TopCat.of (TauCeti.UniversalCover x₀) ⟶ TopCat.of (TauCeti.UniversalCover x₀) :=
  TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩

/-- The induced deck transformation endomorphism on the singular simplicial set of the universal
cover. -/
@[expose] def deckSSet {P : Type} [TopologicalSpace P] (x₀ : P) (g : FundamentalGroup P x₀) :
    TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀)) ⟶
      TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀)) :=
  TopCat.toSSet.map (deckTop x₀ g)

/-- The induced pullback endomorphism on the bounded cochain complex of the universal cover. -/
@[expose] def deckCochain {P : Type} [TopologicalSpace P] (x₀ : P) (g : FundamentalGroup P x₀) :
    PaperLib.SSet.boundedCochainComplex
        (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ ⟶
      PaperLib.SSet.boundedCochainComplex
        (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ :=
  PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) (deckSSet x₀ g)

lemma deckSSet_one {P : Type} [TopologicalSpace P] (x₀ : P) :
    deckSSet x₀ 1 = 𝟙 _ := by
  have h : deckTop x₀ 1 = 𝟙 _ :=
    TopCat.hom_ext (ContinuousMap.ext fun y ↦ one_smul (FundamentalGroup P x₀) y)
  rw [deckSSet, h, CategoryTheory.Functor.map_id]

lemma deckSSet_mul {P : Type} [TopologicalSpace P] (x₀ : P)
    (g h : FundamentalGroup P x₀) :
    deckSSet x₀ (g * h) = deckSSet x₀ h ≫ deckSSet x₀ g := by
  have htop : deckTop x₀ (g * h) = deckTop x₀ h ≫ deckTop x₀ g :=
    TopCat.hom_ext (ContinuousMap.ext fun y ↦ mul_smul g h y)
  rw [deckSSet, htop, CategoryTheory.Functor.map_comp]
  rfl

lemma deckSSet_comp_proj {P : Type} [TopologicalSpace P] (x₀ : P)
    (g : FundamentalGroup P x₀) :
    deckSSet x₀ g ≫ TopCat.toSSet.map
      (TopCat.ofHom ⟨TauCeti.UniversalCover.proj, TauCeti.UniversalCover.continuous_proj x₀⟩) =
    TopCat.toSSet.map
      (TopCat.ofHom ⟨TauCeti.UniversalCover.proj, TauCeti.UniversalCover.continuous_proj x₀⟩) := by
  have hcomp : deckTop x₀ g ≫
      TopCat.ofHom ⟨TauCeti.UniversalCover.proj, TauCeti.UniversalCover.continuous_proj x₀⟩ =
      TopCat.ofHom ⟨TauCeti.UniversalCover.proj, TauCeti.UniversalCover.continuous_proj x₀⟩ :=
    TopCat.hom_ext (ContinuousMap.ext fun y ↦ TauCeti.UniversalCover.proj_smul g y)
  rw [deckSSet, ← CategoryTheory.Functor.map_comp, hcomp]

lemma toSSetObjEquiv_deckSSet_apply {P : Type} [TopologicalSpace P] (x₀ : P)
    (g : FundamentalGroup P x₀) {m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) _⦋m⦌)
    (z : StdSimplex ℝ (Fin (m + 1))) :
    ((TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv (op ⦋m⦌)
      ((deckSSet x₀ g).app (op ⦋m⦌) σ)) z =
    g • ((TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv (op ⦋m⦌) σ) z := by
  rw [deckSSet, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
  rfl

lemma deckCochain_f_eval {P : Type} [TopologicalSpace P] (x₀ : P)
    (g : FundamentalGroup P x₀) {m : ℕ}
    (c : (PaperLib.SSet.boundedCochainComplex
      (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).X m)
    (σ : (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) _⦋m⦌) :
    PaperLib.SSet.cochainEval (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) σ
      ((deckCochain x₀ g).f m c).1 =
    PaperLib.SSet.cochainEval (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀)))
      ((deckSSet x₀ g).app (op ⦋m⦌) σ) c.1 := by
  rw [deckCochain, PaperLib.SSet.boundedCochainMap_f_val]
  exact PaperLib.SSet.cochainEval_cochainComplexMap
    (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) (deckSSet x₀ g) σ c.1

lemma deckCochain_one_f {P : Type} [TopologicalSpace P] (x₀ : P) {m : ℕ}
    (c : (PaperLib.SSet.boundedCochainComplex
      (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).X m) :
    (deckCochain x₀ 1).f m c = c := by
  apply Subtype.ext
  refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
  rw [deckCochain_f_eval, deckSSet_one]
  rfl

lemma deckCochain_mul_f {P : Type} [TopologicalSpace P] (x₀ : P)
    (g h : FundamentalGroup P x₀) {m : ℕ}
    (c : (PaperLib.SSet.boundedCochainComplex
      (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).X m) :
    (deckCochain x₀ (g * h)).f m c = (deckCochain x₀ h).f m ((deckCochain x₀ g).f m c) := by
  apply Subtype.ext
  refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
  rw [deckCochain_f_eval, deckCochain_f_eval, deckCochain_f_eval, deckSSet_mul]
  rfl

end UniversalCoverPrelim

end PaperLib.BoundedCohomology
