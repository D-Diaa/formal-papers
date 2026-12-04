module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.Conformal.SimplyConnected

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Topology.ConnectedComponents

/-!
# Planar and Spherical Arc-Tree Complements via Janiszewski Separation

This module establishes complement connectivity and simple connectivity under standard Lean axioms
for inductively constructed trees and pairwise-disjoint forests of injective paths in the complex
plane `ℂ` and on arbitrary topological `2`-spheres `X ≃ₜ S²`:

1. **Planar arc trees and disjoint arc forests (`PaperLib.PlanarSeparation.IsPlanarArcTree`,
   `PaperLib.PlanarSeparation.IsPlanarArcForest`)**:
   - An inductive tree of injective paths in `ℂ` (attaching each new injective path along a single
     shared point) is nonempty, compact, connected, and has connected complement `Tᶜ`.
   - Any finite pairwise-disjoint union of planar arc trees has connected complement `Fᶜ`.
2. **Spherical complements of continua, arc trees, and arc forests
   (`PaperLib.PlanarSeparation.IsSphereArcTree`, `PaperLib.PlanarSeparation.IsSphereArcForest`)**:
   - For any space `X` homeomorphic to `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` and any
     nonempty compact connected subset `K ⊂ X`, every connected component of `X \ K` is simply
     connected (`PaperLib.PlanarSeparation.isSimplyConnected_connectedComponentIn_compl_of_sphere`).
   - Every proper spherical arc tree `T ⊂ X` (`T ≠ Set.univ`) has connected and simply connected
     complement `X \ T`, and every proper spherical arc forest `F ⊂ X` (`F ≠ Set.univ`) has
     connected complement `X \ F`.

## Main definitions

* `PaperLib.PlanarSeparation.IsPlanarArcTree`, `PaperLib.PlanarSeparation.IsPlanarArcForest`
* `PaperLib.PlanarSeparation.IsSphereArcTree`, `PaperLib.PlanarSeparation.IsSphereArcForest`

## Main results

* `PaperLib.PlanarSeparation.IsPlanarArcTree.isConnected_compl`,
  `PaperLib.PlanarSeparation.IsPlanarArcForest.isConnected_compl`
* `PaperLib.PlanarSeparation.isSimplyConnected_connectedComponentIn_compl_of_sphere`
* `PaperLib.PlanarSeparation.IsSphereArcTree.isConnected_compl`,
  `PaperLib.PlanarSeparation.IsSphereArcTree.isSimplyConnected_compl`,
  `PaperLib.PlanarSeparation.IsSphereArcForest.isConnected_compl`

## References

* G. T. Whyburn, *Topological Analysis*, Princeton University Press, 1964,
  doi:10.1515/9781400879335.
* E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Springer, 1977,
  doi:10.1007/978-1-4612-9906-6.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2001.
-/

public section

namespace PaperLib.PlanarSeparation

open Metric Set Topology Bornology TauCeti

/-! ### 1. Planar Arc Trees and Disjoint Arc Forests in `ℂ` -/

/-- Shared Janiszewski complement connectivity helper for compact subsets `A, B ⊆ ℂ` whose
intersection `A ∩ B` is preconnected. -/
private lemma isConnected_compl_union_of_isCompact {A B : Set ℂ}
    (hA_cpt : IsCompact A) (hB_cpt : IsCompact B)
    (hA_compl : IsConnected Aᶜ) (hB_compl : IsConnected Bᶜ)
    (hinter : IsPreconnected (A ∩ B)) :
    IsConnected (A ∪ B)ᶜ := by
  have hne : ((A ∪ B)ᶜ : Set ℂ).Nonempty :=
    nonempty_compl.mpr fun huniv ↦
      NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ (hA_cpt.isBounded.union hB_cpt.isBounded))
  refine ⟨hne, isPreconnected_of_forall_pair fun a ha b hb ↦ ?_⟩
  have haA : a ∈ Aᶜ := fun h ↦ ha (Or.inl h)
  have hbA : b ∈ Aᶜ := fun h ↦ hb (Or.inl h)
  have haB : a ∈ Bᶜ := fun h ↦ ha (Or.inr h)
  have hbB : b ∈ Bᶜ := fun h ↦ hb (Or.inr h)
  have hsepA : b ∈ connectedComponentIn Aᶜ a :=
    hA_compl.isPreconnected.subset_connectedComponentIn haA Subset.rfl hbA
  have hsepB : b ∈ connectedComponentIn Bᶜ a :=
    hB_compl.isPreconnected.subset_connectedComponentIn haB Subset.rfl hbB
  exact ⟨connectedComponentIn (A ∪ B)ᶜ a, connectedComponentIn_subset _ _,
    mem_connectedComponentIn ha,
    janiszewski hA_cpt.isClosed hB_cpt.isClosed hA_cpt.isBounded hB_cpt.isBounded
      hinter hsepA hsepB,
    isPreconnected_connectedComponentIn⟩

/-- Inductive predicate for a **planar arc tree** in `ℂ`: either a singleton `{z}`, or the union
`T ∪ Set.range γ` of an existing planar arc tree `T` with the range of an injective path `γ` meeting
`T` at the single attachment point `{p}`. -/
inductive IsPlanarArcTree : Set ℂ → Prop
  /-- A singleton `{z}` is a trivial planar arc tree. -/
  | singleton (z : ℂ) : IsPlanarArcTree {z}
  /-- Attaching an injective path `γ : Path p q` meeting `T` solely at `{p}` preserves
  `IsPlanarArcTree`. -/
  | attach {T : Set ℂ} {p q : ℂ} (hT : IsPlanarArcTree T) (γ : Path p q)
      (hγ : Function.Injective γ) (hinter : T ∩ Set.range γ = {p}) :
      IsPlanarArcTree (T ∪ Set.range γ)

namespace IsPlanarArcTree

/-- Every planar arc tree is nonempty. -/
theorem nonempty {T : Set ℂ} (hT : IsPlanarArcTree T) : T.Nonempty := by
  induction hT with
  | singleton z => exact singleton_nonempty z
  | attach _ _ _ _ ih => exact ih.mono subset_union_left

/-- Every planar arc tree is compact. -/
theorem isCompact {T : Set ℂ} (hT : IsPlanarArcTree T) : IsCompact T := by
  induction hT with
  | singleton z => exact isCompact_singleton
  | attach _ γ _ _ ih => exact ih.union (isCompact_range γ.continuous)

/-- Every planar arc tree is closed in `ℂ`. -/
theorem isClosed {T : Set ℂ} (hT : IsPlanarArcTree T) : IsClosed T :=
  hT.isCompact.isClosed

/-- Every planar arc tree is bounded in `ℂ`. -/
theorem isBounded {T : Set ℂ} (hT : IsPlanarArcTree T) : IsBounded T :=
  hT.isCompact.isBounded

/-- Every planar arc tree is connected. -/
theorem isConnected {T : Set ℂ} (hT : IsPlanarArcTree T) : IsConnected T := by
  induction hT with
  | singleton z => exact isConnected_singleton
  | attach _ γ _ hinter ih =>
    exact ⟨ih.nonempty.mono subset_union_left,
      ih.isPreconnected.union' ⟨_, hinter ▸ mem_singleton _⟩
        (isConnected_range γ.continuous).isPreconnected⟩

/-- **Complement connectivity of planar arc trees**: for every planar arc tree `T ⊆ ℂ`, the
complement `Tᶜ` is connected. -/
theorem isConnected_compl {T : Set ℂ} (hT : IsPlanarArcTree T) : IsConnected Tᶜ := by
  induction hT with
  | singleton z =>
    refine isConnected_compl_singleton_of_one_lt_rank ?_ z
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  | @attach T₀ p _ hT₀ γ hγ hinter ih =>
    have hpre_inter : IsPreconnected (T₀ ∩ Set.range γ) := by
      rw [hinter]
      exact isPreconnected_singleton
    exact isConnected_compl_union_of_isCompact hT₀.isCompact (isCompact_range γ.continuous)
      ih (γ.isConnected_compl_range_of_injective hγ) hpre_inter

end IsPlanarArcTree

/-- Inductive predicate for a **planar arc forest** in `ℂ`: empty set or disjoint union of a planar
arc forest with a planar arc tree. -/
inductive IsPlanarArcForest : Set ℂ → Prop
  /-- Empty planar arc forest. -/
  | empty : IsPlanarArcForest ∅
  /-- Adding a disjoint planar arc tree `T` to a planar arc forest `F`. -/
  | addTree {F T : Set ℂ} (hF : IsPlanarArcForest F) (hT : IsPlanarArcTree T)
      (hdisj : Disjoint F T) : IsPlanarArcForest (F ∪ T)

namespace IsPlanarArcForest

/-- Every planar arc forest is compact. -/
theorem isCompact {F : Set ℂ} (hF : IsPlanarArcForest F) : IsCompact F := by
  induction hF with
  | empty => exact isCompact_empty
  | addTree _ hT _ ih => exact ih.union hT.isCompact

/-- **Complement connectivity of planar arc forests**: every planar arc forest `F ⊆ ℂ` has
connected complement `Fᶜ`. -/
theorem isConnected_compl {F : Set ℂ} (hF : IsPlanarArcForest F) : IsConnected Fᶜ := by
  induction hF with
  | empty =>
    rw [compl_empty]
    exact isConnected_univ
  | @addTree F₀ T hF₀ hT hdisj ih =>
    have hpre_inter : IsPreconnected (F₀ ∩ T) := by
      rw [hdisj.inter_eq]
      exact isPreconnected_empty
    exact isConnected_compl_union_of_isCompact hF₀.isCompact hT.isCompact
      ih hT.isConnected_compl hpre_inter

end IsPlanarArcForest

/-! ### 2. Punctured-Sphere Stereographic Equivalence and Spherical Continuum Complements -/

/-- Punctured-sphere homeomorphism `(X \ {p₀}) ≃ₜ ℂ` induced by any ambient homeomorphism
`eS : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` via stereographic projection from `eS p₀`. -/
private noncomputable def puncturedSphereHomeomorphComplex {X : Type*} [TopologicalSpace X]
    (eS : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (p₀ : X) :
    ({p₀}ᶜ : Set X) ≃ₜ ℂ := by
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := eS p₀
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by simp [finrank_euclideanSpace]⟩
  let st := stereographic' 2 v₀
  have hsrc : st.source = ({v₀}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    stereographic'_source v₀
  have htgt : st.target = Set.univ := stereographic'_target v₀
  let e1 : ({p₀}ᶜ : Set X) ≃ₜ ({v₀}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    (eS.image ({p₀}ᶜ : Set X)).trans <| Homeomorph.setCongr <| by
      ext y
      simp only [mem_image, mem_compl_iff, mem_singleton_iff, v₀]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ by subst hy; exact fun h ↦ hx (eS.injective h),
        fun hy ↦ ⟨eS.symm y, fun h ↦ hy (by rw [← h, eS.apply_symm_apply]), eS.apply_symm_apply y⟩⟩
  let e2 : ({v₀}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((Homeomorph.setCongr hsrc.symm).trans st.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr htgt).trans (Homeomorph.Set.univ _))
  let e3 : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  exact (e1.trans e2).trans e3

/-- No singleton on a topological `2`-sphere is open. -/
private lemma not_isOpen_singleton_of_sphere {X : Type*} [TopologicalSpace X]
    (eS : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (q₀ : X) :
    ¬ IsOpen ({q₀} : Set X) := by
  have : T2Space X := eS.symm.t2Space
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    have hfin := (Nat.cast_lt (α := Cardinal)).2
      (show 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp [finrank_euclideanSpace])
    rwa [Module.finrank_eq_rank, Nat.cast_one] at hfin
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  have : ConnectedSpace X := eS.symm.surjective.connectedSpace eS.symm.continuous
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := eS q₀
  have hv₀_norm : ‖(v₀ : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp v₀.2
  have hv₁_mem : -(v₀ : EuclideanSpace ℝ (Fin 3)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp [hv₀_norm]
  let q₁ : X := eS.symm ⟨-(v₀ : EuclideanSpace ℝ (Fin 3)), hv₁_mem⟩
  have hq₀₁ : q₀ ≠ q₁ := by
    intro heq
    have hval : (v₀ : EuclideanSpace ℝ (Fin 3)) = -(v₀ : EuclideanSpace ℝ (Fin 3)) :=
      (congrArg (fun x ↦ (eS x : EuclideanSpace ℝ (Fin 3))) heq).trans (by simp [q₁])
    have h2 : (2 : ℝ) • (v₀ : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hval
    have h0 : (v₀ : EuclideanSpace ℝ (Fin 3)) = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [h0, norm_zero] at hv₀_norm
    exact zero_ne_one hv₀_norm
  intro hopen
  have huniv : ({q₀} : Set X) = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩ (singleton_nonempty q₀)
  exact hq₀₁ (mem_singleton_iff.mp (huniv ▸ mem_univ q₁)).symm

/-- Step 1 of `isSimplyConnected_connectedComponentIn_compl_of_sphere`: under stereographic
projection from `p₀ ∈ K`, the connected component `V` of `z₀` in `Lᶜ` satisfies
`filledHull V ⊆ V`. -/
private lemma filledHull_connectedComponentIn_compl_subset_of_sphere {X : Type*}
    [TopologicalSpace X] [T2Space X] {K : Set X} (hK_comp : IsCompact K)
    (hK_conn : IsConnected K) {p₀ : X} (hp₀ : p₀ ∈ K) (e : ({p₀}ᶜ : Set X) ≃ₜ ℂ) (z₀ : ℂ) :
    filledHull (connectedComponentIn {z : ℂ | (e.symm z).1 ∈ K}ᶜ z₀) ⊆
      connectedComponentIn {z : ℂ | (e.symm z).1 ∈ K}ᶜ z₀ := by
  let L : Set ℂ := {z : ℂ | (e.symm z).1 ∈ K}
  let V : Set ℂ := connectedComponentIn Lᶜ z₀
  have hL_closed : IsClosed L :=
    hK_comp.isClosed.preimage (continuous_subtype_val.comp e.symm.continuous)
  have hVo : IsOpen V := hL_closed.isOpen_compl.connectedComponentIn
  intro a ha
  by_contra haV
  -- Step 1: Enclose the compact complementary component of `a` by an open set `W` with
  -- `frontier W ⊆ V`.
  have hcomp_a : IsCompact (connectedComponentIn Vᶜ a) :=
    Metric.isCompact_of_isClosed_isBounded hVo.isClosed_compl.connectedComponentIn
      (mem_filledHull_iff.mp ha)
  obtain ⟨W, hWo, haW_comp, hWc, hWV⟩ :=
    hVo.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier hcomp_a
  have haW : a ∈ W := haW_comp (mem_connectedComponentIn haV)
  have hfrW_V : frontier W ⊆ V := fun w hw ↦ by
    by_contra hwV
    exact disjoint_left.mp hWV hw hwV
  -- Step 2: Pull `W` and `closure W` back to `X` and use connectedness of `K` (`p₀ ∈ K`) to show
  -- `closure W ⊆ Lᶜ`.
  let φ : ℂ → X := fun z ↦ (e.symm z).1
  have hφ_cont : Continuous φ := continuous_subtype_val.comp e.symm.continuous
  have hφ_open : IsOpenMap φ :=
    isOpen_compl_singleton.isOpenMap_subtype_val.comp e.symm.isOpenMap
  let UX : Set X := φ '' W
  let CX : Set X := φ '' closure W
  have hUX_open : IsOpen UX := hφ_open W hWo
  have hCX_closed : IsClosed CX := (hWc.image hφ_cont).isClosed
  have hp₀_not_CX : p₀ ∉ CX := by
    rintro ⟨z, _, heq⟩
    exact (e.symm z).2 (mem_singleton_iff.mpr heq)
  have hCX_sdiff_Kc : CX \ UX ⊆ Kᶜ := by
    rintro _ ⟨⟨z, hz_cl, rfl⟩, hz_not_UX⟩
    have hz_not_W : z ∉ W := fun hW ↦ hz_not_UX ⟨z, hW, rfl⟩
    have hz_fr : z ∈ frontier W := hWo.frontier_eq.symm ▸ ⟨hz_cl, hz_not_W⟩
    exact connectedComponentIn_subset Lᶜ z₀ (hfrW_V hz_fr)
  have hK_cov : K ⊆ CXᶜ ∪ UX := fun q hq ↦ by
    by_cases hqU : q ∈ UX
    · exact Or.inr hqU
    · exact Or.inl fun hqC ↦ hCX_sdiff_Kc ⟨hqC, hqU⟩ hq
  have hK_in_compl : K ⊆ CXᶜ :=
    hK_conn.isPreconnected.subset_left_of_subset_union hCX_closed.isOpen_compl hUX_open
      (disjoint_compl_left.mono_right (image_mono subset_closure)) hK_cov
      ⟨p₀, hp₀, hp₀_not_CX⟩
  have hclW_Lc : closure W ⊆ Lᶜ := fun w hw hwL ↦ hK_in_compl hwL ⟨w, hw, rfl⟩
  -- Step 3: Trap the `Lᶜ`-component `D` of `a` inside `W`, forcing `D = univ` and boundedness.
  let D : Set ℂ := connectedComponentIn Lᶜ a
  have haD : a ∈ D := mem_connectedComponentIn (hclW_Lc (subset_closure haW))
  have hD_disj_V : Disjoint D V := by
    refine disjoint_left.mpr fun w hwD hwV ↦ haV ?_
    exact ((connectedComponentIn_eq hwD).trans (connectedComponentIn_eq hwV).symm) ▸ haD
  have hD_cov : D ⊆ W ∪ (closure W)ᶜ := fun w hwD ↦ by
    by_cases hwW : w ∈ W
    · exact Or.inl hwW
    · refine Or.inr fun hw_cl ↦ ?_
      exact disjoint_left.mp hD_disj_V hwD (hfrW_V (hWo.frontier_eq.symm ▸ ⟨hw_cl, hwW⟩))
  have hD_sub_W : D ⊆ W :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hWo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hD_cov
      ⟨a, haD, haW⟩
  have hfrD_sub_L : frontier D ⊆ L := by
    simpa [D] using frontier_connectedComponentIn_subset_compl hL_closed.isOpen_compl a
  have hfrD_empty : frontier D = ∅ :=
    eq_empty_of_forall_notMem fun w hw ↦
      (frontier_subset_closure.trans ((closure_mono hD_sub_W).trans hclW_Lc)) hw (hfrD_sub_L hw)
  have hD_univ : D = Set.univ :=
    (isClopen_iff_frontier_eq_empty.mpr hfrD_empty).eq_univ ⟨a, haD⟩
  exact NormedSpace.unbounded_univ ℝ ℂ
    (hD_univ ▸ (hWc.isBounded.subset (hD_sub_W.trans subset_closure)))

/-- Step 2 of `isSimplyConnected_connectedComponentIn_compl_of_sphere`: stereographic equivalence
between `connectedComponentIn Kᶜ x` and `connectedComponentIn Lᶜ (e ⟨x, ...⟩)`. -/
private noncomputable def connectedComponentInComplHomeomorph {X : Type*} [TopologicalSpace X]
    {K : Set X} {p₀ x : X} (hp₀ : p₀ ∈ K) (hx : x ∉ K) (e : ({p₀}ᶜ : Set X) ≃ₜ ℂ) :
    connectedComponentIn Kᶜ x ≃ₜ
      connectedComponentIn ({z : ℂ | (e.symm z).1 ∈ K}ᶜ : Set ℂ)
        (e ⟨x, fun h ↦ hx (mem_singleton_iff.mp h ▸ hp₀)⟩) :=
  let L : Set ℂ := {z : ℂ | (e.symm z).1 ∈ K}
  let x' : ({p₀}ᶜ : Set X) := ⟨x, fun h ↦ hx (mem_singleton_iff.mp h ▸ hp₀)⟩
  let z₀ : ℂ := e x'
  let V : Set ℂ := connectedComponentIn Lᶜ z₀
  let φ : ℂ → X := fun z ↦ (e.symm z).1
  have hφ_cont : Continuous φ := continuous_subtype_val.comp e.symm.continuous
  have hz₀L : z₀ ∈ Lᶜ := by
    change (e.symm (e x')).1 ∉ K
    rw [e.symm_apply_apply]
    exact hx
  have hVc : IsConnected V := isConnected_connectedComponentIn_iff.mpr hz₀L
  have hφV_sub : φ '' V ⊆ connectedComponentIn Kᶜ x := by
    have hconn_img : IsPreconnected (φ '' V) := hVc.isPreconnected.image φ hφ_cont.continuousOn
    have hx_mem : x ∈ φ '' V := ⟨z₀, mem_connectedComponentIn hz₀L, by simp [φ, z₀, x']⟩
    have hsub_Kc : φ '' V ⊆ Kᶜ := fun _ ⟨z, hzV, hzx⟩ ↦ hzx ▸ connectedComponentIn_subset Lᶜ z₀ hzV
    exact hconn_img.subset_connectedComponentIn hx_mem hsub_Kc
  let Kc : Set X := Kᶜ
  have hxKc : x ∈ Kc := hx
  let ψ : Kc → ℂ := fun y ↦ e ⟨y.1, fun h ↦ y.2 (mem_singleton_iff.mp h ▸ hp₀)⟩
  have hψ_cont : Continuous ψ := e.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  let C_sub : Set Kc := {y : Kc | y.1 ∈ connectedComponentIn Kc x}
  have hC_pre : IsPreconnected C_sub := by
    have heq : C_sub = connectedComponent (⟨x, hxKc⟩ : Kc) := by
      ext y
      simp [C_sub, connectedComponentIn_eq_image hxKc]
    rw [heq]
    exact isPreconnected_connectedComponent
  have hψC_sub : ψ '' C_sub ⊆ V := by
    have hpre_img : IsPreconnected (ψ '' C_sub) := hC_pre.image ψ hψ_cont.continuousOn
    have hz₀_mem : z₀ ∈ ψ '' C_sub := ⟨⟨x, hxKc⟩, mem_connectedComponentIn hxKc, rfl⟩
    have hsub_Lc : ψ '' C_sub ⊆ Lᶜ := by
      rintro _ ⟨y, _, rfl⟩
      change (e.symm (e _)).1 ∉ K
      rw [e.symm_apply_apply]
      exact y.2
    exact hpre_img.subset_connectedComponentIn hz₀_mem hsub_Lc
  { toFun := fun y ↦
      let yK : Kc := ⟨y.1, connectedComponentIn_subset Kc x y.2⟩
      ⟨ψ yK, hψC_sub ⟨yK, y.2, rfl⟩⟩
    invFun := fun z ↦ ⟨φ z.1, hφV_sub ⟨z.1, z.2, rfl⟩⟩
    left_inv := fun y ↦ by
      ext
      change (e.symm (e _)).1 = y.1
      rw [e.symm_apply_apply]
    right_inv := fun z ↦ by
      ext
      change e ⟨(e.symm z.1).1, _⟩ = z.1
      exact e.apply_symm_apply z.1
    continuous_toFun := Continuous.subtype_mk
      (hψ_cont.comp (Continuous.subtype_mk continuous_subtype_val _)) _
    continuous_invFun := Continuous.subtype_mk (hφ_cont.comp continuous_subtype_val) _ }

/-- **Simple connectivity of complementary components of spherical continua**: if `X` is
homeomorphic to the `2`-sphere and `K ⊂ X` is a nonempty compact connected subset, then for every
`x ∉ K`, the connected component `connectedComponentIn Kᶜ x` is simply connected. -/
theorem isSimplyConnected_connectedComponentIn_compl_of_sphere {X : Type*} [TopologicalSpace X]
    (hS : Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {K : Set X} (hK_comp : IsCompact K) (hK_conn : IsConnected K)
    {x : X} (hx : x ∉ K) :
    IsSimplyConnected (connectedComponentIn Kᶜ x) := by
  obtain ⟨eS⟩ := hS
  have : T2Space X := eS.symm.t2Space
  obtain ⟨p₀, hp₀⟩ := hK_conn.nonempty
  let e : ({p₀}ᶜ : Set X) ≃ₜ ℂ := puncturedSphereHomeomorphComplex eS p₀
  let L : Set ℂ := {z : ℂ | (e.symm z).1 ∈ K}
  let x' : ({p₀}ᶜ : Set X) := ⟨x, fun h ↦ hx (mem_singleton_iff.mp h ▸ hp₀)⟩
  let z₀ : ℂ := e x'
  have hL_closed : IsClosed L :=
    hK_comp.isClosed.preimage (continuous_subtype_val.comp e.symm.continuous)
  have hz₀L : z₀ ∈ Lᶜ := by
    change (e.symm (e x')).1 ∉ K
    rw [e.symm_apply_apply]
    exact hx
  let V : Set ℂ := connectedComponentIn Lᶜ z₀
  have hVo : IsOpen V := hL_closed.isOpen_compl.connectedComponentIn
  have hVc : IsConnected V := isConnected_connectedComponentIn_iff.mpr hz₀L
  have hVf : filledHull V ⊆ V :=
    filledHull_connectedComponentIn_compl_subset_of_sphere hK_comp hK_conn hp₀ e z₀
  have hV_sc : IsSimplyConnected V := isSimplyConnected_of_filledHull_subset hVo hVc hVf
  let eComp : connectedComponentIn Kᶜ x ≃ₜ V :=
    connectedComponentInComplHomeomorph hp₀ hx e
  have : SimplyConnectedSpace V := hV_sc
  exact eComp.toHomotopyEquiv.simplyConnectedSpace

/-! ### 3. Spherical Arc Trees and Disjoint Arc Forests -/

/-- Inductive predicate for a **spherical arc tree** in an ambient topological space `X`: either a
singleton `{x}`, or the union `T ∪ Set.range γ` of an existing spherical arc tree `T` with the range
of an injective path `γ : Path p q` meeting `T` solely at `{p}`. -/
inductive IsSphereArcTree {X : Type*} [TopologicalSpace X] : Set X → Prop
  /-- A singleton `{x}` is a trivial spherical arc tree. -/
  | singleton (x : X) : IsSphereArcTree {x}
  /-- Attaching an injective path `γ : Path p q` meeting `T` at `{p}` preserves
  `IsSphereArcTree`. -/
  | attach {T : Set X} {p q : X} (hT : IsSphereArcTree T) (γ : Path p q)
      (hγ : Function.Injective γ) (hinter : T ∩ Set.range γ = {p}) :
      IsSphereArcTree (T ∪ Set.range γ)

/-- Inductive predicate for a **spherical arc forest** in `X`: empty set or disjoint union of a
spherical arc forest with a spherical arc tree. -/
inductive IsSphereArcForest {X : Type*} [TopologicalSpace X] : Set X → Prop
  /-- Empty spherical arc forest. -/
  | empty : IsSphereArcForest ∅
  /-- Adding a disjoint spherical arc tree `T` to a spherical arc forest `F`. -/
  | addTree {F T : Set X} (hF : IsSphereArcForest F) (hT : IsSphereArcTree T)
      (hdisj : Disjoint F T) : IsSphereArcForest (F ∪ T)

namespace IsSphereArcTree

/-- Every spherical arc tree is nonempty. -/
theorem nonempty {X : Type*} [TopologicalSpace X] {T : Set X} (hT : IsSphereArcTree T) :
    T.Nonempty := by
  induction hT with
  | singleton x => exact singleton_nonempty x
  | attach _ _ _ _ ih => exact ih.mono subset_union_left

/-- Every spherical arc tree is compact. -/
theorem isCompact {X : Type*} [TopologicalSpace X] {T : Set X} (hT : IsSphereArcTree T) :
    IsCompact T := by
  induction hT with
  | singleton x => exact isCompact_singleton
  | attach _ γ _ _ ih => exact ih.union (isCompact_range γ.continuous)

/-- Every spherical arc tree is connected. -/
theorem isConnected {X : Type*} [TopologicalSpace X] {T : Set X} (hT : IsSphereArcTree T) :
    IsConnected T := by
  induction hT with
  | singleton x => exact isConnected_singleton
  | attach _ γ _ hinter ih =>
    exact ⟨ih.nonempty.mono subset_union_left,
      ih.isPreconnected.union' ⟨_, hinter ▸ mem_singleton _⟩
        (isConnected_range γ.continuous).isPreconnected⟩

/-- Every spherical arc tree is in particular a spherical arc forest. -/
theorem isSphereArcForest {X : Type*} [TopologicalSpace X] {T : Set X}
    (hT : IsSphereArcTree T) : IsSphereArcForest T := by
  simpa using IsSphereArcForest.empty.addTree hT disjoint_bot_left

private theorem map_planar {X : Type*} [TopologicalSpace X] {T : Set X}
    (hT : IsSphereArcTree T) {q₀ : X} (hq₀ : q₀ ∉ T)
    (e : ({q₀}ᶜ : Set X) ≃ₜ ℂ) :
    IsPlanarArcTree (e '' (Subtype.val ⁻¹' T)) := by
  induction hT with
  | singleton x =>
    have hxq : x ∈ ({q₀}ᶜ : Set X) := fun h ↦ hq₀ (mem_singleton_iff.mp h).symm
    have heq : e '' (Subtype.val ⁻¹' ({x} : Set X)) = {e ⟨x, hxq⟩} := by
      ext z
      simp only [mem_image, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨y, hy, hz⟩ ↦ hz ▸ congrArg e (Subtype.ext hy),
        fun hz ↦ ⟨⟨x, hxq⟩, rfl, hz.symm⟩⟩
    rw [heq]
    exact IsPlanarArcTree.singleton _
  | @attach T₀ p q hT₀ γ hγ hinter ih =>
    have hq₀_T₀ : q₀ ∉ T₀ := fun h ↦ hq₀ (Or.inl h)
    have hq₀_γ : ∀ t, γ t ∈ ({q₀}ᶜ : Set X) :=
      fun t h ↦ hq₀ (Or.inr ⟨t, mem_singleton_iff.mp h⟩)
    let γ_sub : Path (⟨p, γ.source ▸ hq₀_γ 0⟩ : ({q₀}ᶜ : Set X))
        ⟨q, γ.target ▸ hq₀_γ 1⟩ :=
      { toFun := fun t ↦ ⟨γ t, hq₀_γ t⟩
        continuous_toFun := Continuous.subtype_mk γ.continuous _
        source' := by ext; exact γ.source
        target' := by ext; exact γ.target }
    let γ_ℂ : Path (e ⟨p, γ.source ▸ hq₀_γ 0⟩) (e ⟨q, γ.target ▸ hq₀_γ 1⟩) :=
      γ_sub.map e.continuous
    have hγ_ℂ_inj : Function.Injective γ_ℂ := fun _ _ h ↦
      hγ (congrArg Subtype.val (e.injective h))
    have hrange_eq : e '' (Subtype.val ⁻¹' Set.range γ) = Set.range γ_ℂ := by
      ext z
      simp only [mem_image, mem_preimage, mem_range, γ_ℂ, Path.map_coe, Function.comp_apply, γ_sub]
      constructor
      · rintro ⟨_, ⟨t, ht⟩, rfl⟩
        exact ⟨t, congrArg e (Subtype.ext ht)⟩
      · rintro ⟨t, rfl⟩
        exact ⟨⟨γ t, hq₀_γ t⟩, ⟨t, rfl⟩, rfl⟩
    have hinter_ℂ :
        e '' (Subtype.val ⁻¹' T₀) ∩ Set.range γ_ℂ = {e ⟨p, γ.source ▸ hq₀_γ 0⟩} := by
      rw [← hrange_eq, ← image_inter e.injective, ← preimage_inter, hinter]
      ext z
      simp only [mem_image, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨y, hy, hz⟩ ↦ hz ▸ congrArg e (Subtype.ext hy),
        fun hz ↦ ⟨⟨p, γ.source ▸ hq₀_γ 0⟩, rfl, hz.symm⟩⟩
    rw [preimage_union, image_union, hrange_eq]
    exact (ih hq₀_T₀).attach γ_ℂ hγ_ℂ_inj hinter_ℂ

end IsSphereArcTree

namespace IsSphereArcForest

/-- Every spherical arc forest is compact. -/
theorem isCompact {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsSphereArcForest F) :
    IsCompact F := by
  induction hF with
  | empty => exact isCompact_empty
  | addTree _ hT _ ih => exact ih.union hT.isCompact

private theorem map_planar {X : Type*} [TopologicalSpace X] {F : Set X}
    (hF : IsSphereArcForest F) {q₀ : X} (hq₀ : q₀ ∉ F)
    (e : ({q₀}ᶜ : Set X) ≃ₜ ℂ) :
    IsPlanarArcForest (e '' (Subtype.val ⁻¹' F)) := by
  induction hF with
  | empty =>
    simp only [preimage_empty, image_empty]
    exact IsPlanarArcForest.empty
  | @addTree F₀ T hF₀ hT hdisj ih =>
    rw [preimage_union, image_union]
    refine (ih fun h ↦ hq₀ (Or.inl h)).addTree (hT.map_planar (fun h ↦ hq₀ (Or.inr h)) e) ?_
    rw [Set.disjoint_iff_inter_eq_empty, ← image_inter e.injective, ← preimage_inter,
      hdisj.inter_eq, preimage_empty, image_empty]

/-- **Complement connectivity of proper spherical arc forests**: for every space `X` homeomorphic
to the `2`-sphere and every proper spherical arc forest `F ⊂ X` (`F ≠ Set.univ`), `Fᶜ` is
connected. -/
theorem isConnected_compl {X : Type*} [TopologicalSpace X]
    (hS : Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {F : Set X} (hF : IsSphereArcForest F) (hne_univ : F ≠ Set.univ) :
    IsConnected Fᶜ := by
  obtain ⟨eS⟩ := hS
  have : T2Space X := eS.symm.t2Space
  obtain ⟨q₀, hq₀⟩ := nonempty_compl.mpr hne_univ
  let e : ({q₀}ᶜ : Set X) ≃ₜ ℂ := puncturedSphereHomeomorphComplex eS q₀
  have hFp : IsPlanarArcForest (e '' (Subtype.val ⁻¹' F)) := hF.map_planar hq₀ e
  have hcompl_ℂ : IsConnected (e '' (Subtype.val ⁻¹' F))ᶜ := hFp.isConnected_compl
  let φ : ℂ → X := fun z ↦ (e.symm z).1
  have hφ_cont : Continuous φ := continuous_subtype_val.comp e.symm.continuous
  have himg_eq : φ '' (e '' (Subtype.val ⁻¹' F))ᶜ = Fᶜ \ {q₀} := by
    ext x
    simp only [mem_image, mem_compl_iff, mem_preimage, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨fun hxF ↦ hz ⟨e.symm z, hxF, e.apply_symm_apply z⟩, (e.symm z).2⟩
    · rintro ⟨hxF, hxq₀⟩
      refine ⟨e ⟨x, hxq₀⟩, ?_, ?_⟩
      · rintro ⟨y, hyF, hyz⟩
        have hyx : y.1 = x := congrArg Subtype.val (e.injective hyz)
        exact hxF (hyx ▸ hyF)
      · change (e.symm (e ⟨x, hxq₀⟩)).1 = x
        rw [e.symm_apply_apply]
  have hconn_punct : IsConnected (Fᶜ \ {q₀}) :=
    himg_eq ▸ hcompl_ℂ.image φ hφ_cont.continuousOn
  refine hconn_punct.subset_closure sdiff_subset fun x hxFc ↦ ?_
  by_cases hxq : x = q₀
  · subst hxq
    by_contra hnot_cl
    have hFc_open : IsOpen Fᶜ := hF.isCompact.isClosed.isOpen_compl
    have hcl_open : IsOpen (closure (Fᶜ \ {x}))ᶜ := isClosed_closure.isOpen_compl
    have hsing_eq : Fᶜ ∩ (closure (Fᶜ \ {x}))ᶜ = {x} := by
      ext y
      simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hyFc, hy_not_cl⟩
        by_contra hyx
        exact hy_not_cl (subset_closure ⟨hyFc, hyx⟩)
      · rintro rfl
        exact ⟨hxFc, hnot_cl⟩
    exact not_isOpen_singleton_of_sphere eS x (hsing_eq ▸ hFc_open.inter hcl_open)
  · exact subset_closure ⟨hxFc, hxq⟩

end IsSphereArcForest

namespace IsSphereArcTree

/-- **Complement connectivity of proper spherical arc trees**: if `X` is homeomorphic to `S²` and
`T ⊂ X` is a proper spherical arc tree (`T ≠ Set.univ`), then `Tᶜ` is connected. -/
theorem isConnected_compl {X : Type*} [TopologicalSpace X]
    (hS : Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {T : Set X} (hT : IsSphereArcTree T) (hne_univ : T ≠ Set.univ) :
    IsConnected Tᶜ :=
  hT.isSphereArcForest.isConnected_compl hS hne_univ

/-- **Simple connectivity of proper spherical arc-tree complements**: if `X` is homeomorphic to
`S²` and `T ⊂ X` is a proper spherical arc tree (`T ≠ Set.univ`), then `Tᶜ` is simply connected. -/
theorem isSimplyConnected_compl {X : Type*} [TopologicalSpace X]
    (hS : Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {T : Set X} (hT : IsSphereArcTree T) (hne_univ : T ≠ Set.univ) :
    IsSimplyConnected Tᶜ := by
  obtain ⟨x, hx⟩ := nonempty_compl.mpr hne_univ
  have hconn := hT.isConnected_compl hS hne_univ
  have hcomp_eq : connectedComponentIn Tᶜ x = Tᶜ :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (hconn.isPreconnected.subset_connectedComponentIn hx Subset.rfl)
  rw [← hcomp_eq]
  exact isSimplyConnected_connectedComponentIn_compl_of_sphere hS hT.isCompact hT.isConnected hx

end IsSphereArcTree

-- Non-vacuity witness: attaching the unit segment `[0, 1]` to `{0}` gives a nontrivial planar
-- arc tree with connected complement.
example :
    let γ : Path (0 : ℂ) 1 :=
      { toFun := fun t ↦ (t : ℝ)
        continuous_toFun := Complex.continuous_ofReal.comp continuous_subtype_val
        source' := by simp
        target' := by simp }
    IsPlanarArcTree ({(0 : ℂ)} ∪ Set.range γ) ∧
      IsConnected ({(0 : ℂ)} ∪ Set.range γ)ᶜ := by
  intro γ
  have hγ_inj : Function.Injective γ := fun t₁ t₂ h ↦ by
    have hre : (t₁ : ℝ) = (t₂ : ℝ) := Complex.ofReal_injective h
    exact Subtype.ext hre
  have hinter : ({(0 : ℂ)} ∩ Set.range γ) = {0} := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff, mem_range]
    exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, ⟨0, by simp [γ, hz]⟩⟩⟩
  have htree : IsPlanarArcTree ({(0 : ℂ)} ∪ Set.range γ) :=
    (IsPlanarArcTree.singleton 0).attach γ hγ_inj hinter
  exact ⟨htree, htree.isConnected_compl⟩

end PaperLib.PlanarSeparation
