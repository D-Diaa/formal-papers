module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homotopy.Basic

import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Equiv
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.CoverGeneration
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# Punctured Graph-Box Superlevel Model and Seifert--van Kampen Surjectivity

This module develops three pure-topology ingredients for fundamental-group surjectivity in
handle-crossing and ribbon-concordance arguments:

1. **Seifert--van Kampen surjectivity for open unions**:
   - `KnotTheory.Slice.surjective_fundamentalGroup_map_of_open_union` and
     `KnotTheory.Slice.surjective_fundamentalGroup_map_of_open_union_at`: if the interiors of `A`
     and `B` cover `X` with `A`, `B`, and `A ∩ B` path-connected and `π₁(A ∩ B) → π₁(B)`
     surjective, then `π₁(A) → π₁(X)` is surjective at every basepoint in `A`.
   - `KnotTheory.Slice.surjective_fundamentalGroup_map_union_fin`: finite inductive version for
     attaching pairwise disjoint open sets `U 0, …, U (r - 1)` to a path-connected open set `Y₀`.
   - `KnotTheory.Slice.surjective_fundamentalGroup_map_of_retract_homotopic_id`: if a
     path-connected subspace `W ⊆ Z` admits a map `f : Z → W` with `incl ∘ f ≃ id_Z`, then `Z`
     is path-connected and `π₁(W) → π₁(Z)` is surjective at every basepoint in `W`.

2. **Punctured graph-box superlevel model**:
   - `KnotTheory.Slice.modelBox`, `KnotTheory.Slice.puncturedModelBox`, and
     `KnotTheory.Slice.superlevelModelBox`: the local model
     `B(0, ρ) × ((-δ₀, δ₀)² \ {(0, 0)})` and its superlevel set `{t₀ < ψ(x) + w}`.
   - `KnotTheory.Slice.isPathConnected_superlevelModelBox` and
     `KnotTheory.Slice.isPathConnected_puncturedModelBox`: explicit piecewise-linear
     path-connectedness.
   - `KnotTheory.Slice.surjective_fundamentalGroup_map_superlevelModelBox`: surjectivity of the
     inclusion on `π₁` via a meridional circle homotopy equivalence.
   - `KnotTheory.Slice.surjective_fundamentalGroup_map_of_puncturedModelHomeomorph`: transport
     across a homeomorphism onto the punctured model box.

## Source correspondence

Standard algebraic topology (Seifert--van Kampen generation of `π₁`, basepoint change along
homotopies, and local punctured-box superlevel models for handle-crossing arguments).
-/

public section

noncomputable section

namespace KnotTheory.Slice

open Set
open scoped ContinuousMap

/-! ### Private topological transport helpers -/

private def subtypePreimageHomeomorph {X : Type*} [TopologicalSpace X]
    {S C : Set X} (hSC : S ⊆ C) : (Subtype.val ⁻¹' S : Set C) ≃ₜ S where
  toFun p := ⟨p.1.1, p.2⟩
  invFun p := ⟨⟨p.1, hSC p.2⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem isPathConnected_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}
    (e : S ≃ₜ T) (hT : IsPathConnected T) : IsPathConnected S := by
  rw [isPathConnected_iff_pathConnectedSpace] at hT ⊢
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

private theorem surjective_fundamentalGroup_map_of_homeomorph_square
    {X₁ X₂ Y₁ Y₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (e₁ : X₁ ≃ₜ Y₁) (e₂ : X₂ ≃ₜ Y₂) (f : C(X₁, X₂)) (g : C(Y₁, Y₂))
    (hcomm : (⟨e₂, e₂.continuous⟩ : C(X₂, Y₂)).comp f = g.comp ⟨e₁, e₁.continuous⟩)
    (x : X₁)
    (hg : Function.Surjective (FundamentalGroup.map g (e₁ x))) :
    Function.Surjective (FundamentalGroup.map f x) := by
  have hpoint : e₂ (f x) = g (e₁ x) := ContinuousMap.congr_fun hcomm x
  intro q
  obtain ⟨u, hu⟩ := hg (FundamentalGroup.homeomorphMulEquivOfEq e₂ hpoint q)
  refine ⟨(FundamentalGroup.homeomorphMulEquiv e₁ x).symm u, ?_⟩
  apply (FundamentalGroup.homeomorphMulEquivOfEq e₂ hpoint).injective
  rw [FundamentalGroup.homeomorphMulEquivOfEq_apply,
    ← FundamentalGroup.mapOfEq_rfl f,
    FundamentalGroup.mapOfEq_comp ⟨e₂, e₂.continuous⟩ f rfl hpoint,
    FundamentalGroup.mapOfEq_congr hcomm hpoint rfl,
    ← FundamentalGroup.mapOfEq_comp g ⟨e₁, e₁.continuous⟩ rfl rfl,
    FundamentalGroup.mapOfEq_rfl g,
    ← FundamentalGroup.homeomorphMulEquiv_apply e₁ x,
    MulEquiv.apply_symm_apply]
  exact hu

/-! ### Seifert--van Kampen surjectivity for open unions -/

/-- If the interiors of `A` and `B` cover `X`, `A`, `B`, and `A ∩ B` are path-connected, and the
inclusion `A ∩ B ⊆ B` induces a surjection on `π₁` at `x ∈ A ∩ B`, then the inclusion `A ⊆ X`
induces a surjection on `π₁` at `x`. -/
theorem surjective_fundamentalGroup_map_of_open_union
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hCover : interior A ∪ interior B = Set.univ)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B))
    {x : X} (hxA : x ∈ A) (hxB : x ∈ B)
    (hsurj : Function.Surjective
      (FundamentalGroup.map
        (ContinuousMap.inclusion (Set.inter_subset_right : A ∩ B ⊆ B)) ⟨x, hxA, hxB⟩)) :
    Function.Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩) := by
  rw [← MonoidHom.range_eq_top]
  have hsup := TauCeti.FundamentalGroup.range_map_subtypeVal_sup_eq_top
    hCover hA hB hAB hxA hxB
  have hle :
      (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩).range ≤
      (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩).range := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨u, rfl⟩ := hsurj g
    refine ⟨FundamentalGroup.map
      (ContinuousMap.inclusion (Set.inter_subset_left : A ∩ B ⊆ A)) ⟨x, hxA, hxB⟩ u, ?_⟩
    have h1 := DFunLike.congr_fun
      (FundamentalGroup.map_comp (ContinuousMap.subtypeVal B)
        (ContinuousMap.inclusion (Set.inter_subset_right : A ∩ B ⊆ B)) ⟨x, hxA, hxB⟩) u
    have h2 := DFunLike.congr_fun
      (FundamentalGroup.map_comp (ContinuousMap.subtypeVal A)
        (ContinuousMap.inclusion (Set.inter_subset_left : A ∩ B ⊆ A)) ⟨x, hxA, hxB⟩) u
    exact h2.symm.trans h1
  exact (sup_eq_left.mpr hle).symm.trans hsup

/-- Basepoint-shifted form of `surjective_fundamentalGroup_map_of_open_union`: under the same
hypotheses, the inclusion `A ⊆ X` induces a surjection on `π₁` at any basepoint `x₀ ∈ A`. -/
theorem surjective_fundamentalGroup_map_of_open_union_at
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hCover : interior A ∪ interior B = Set.univ)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B))
    {x : X} (hxA : x ∈ A) (hxB : x ∈ B)
    (hsurj : Function.Surjective
      (FundamentalGroup.map
        (ContinuousMap.inclusion (Set.inter_subset_right : A ∩ B ⊆ B)) ⟨x, hxA, hxB⟩))
    {x₀ : X} (hx₀ : x₀ ∈ A) :
    Function.Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x₀, hx₀⟩) := by
  have hAtX := surjective_fundamentalGroup_map_of_open_union hCover hA hB hAB hxA hxB hsurj
  have hjoined : Joined (⟨x, hxA⟩ : A) ⟨x₀, hx₀⟩ :=
    (isPathConnected_iff_pathConnectedSpace.mp hA).joined ⟨x, hxA⟩ ⟨x₀, hx₀⟩
  exact FundamentalGroup.map_surjective_of_path (ContinuousMap.subtypeVal A) hjoined.somePath hAtX

private theorem surjective_fundamentalGroup_map_union_step
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA_open : IsOpen A) (hB_open : IsOpen B)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B))
    (hsurj : ∀ (x : X) (hx : x ∈ A ∩ B), Function.Surjective
      (FundamentalGroup.map
        (ContinuousMap.inclusion (Set.inter_subset_right : A ∩ B ⊆ B)) ⟨x, hx⟩)) :
    IsPathConnected (A ∪ B) ∧
      ∀ (x₀ : X) (hx₀ : x₀ ∈ A), Function.Surjective
        (FundamentalGroup.map
          (ContinuousMap.inclusion (Set.subset_union_left : A ⊆ A ∪ B)) ⟨x₀, hx₀⟩) := by
  obtain ⟨x, hxA, hxB⟩ := hAB.nonempty
  refine ⟨IsPathConnected.union hA hB ⟨x, hxA, hxB⟩, fun x₀ hx₀ ↦ ?_⟩
  let A' : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  let B' : Set ↥(A ∪ B) := Subtype.val ⁻¹' B
  have hA'_open : IsOpen A' := hA_open.preimage continuous_subtype_val
  have hB'_open : IsOpen B' := hB_open.preimage continuous_subtype_val
  have hCover : interior A' ∪ interior B' = Set.univ := by
    rw [hA'_open.interior_eq, hB'_open.interior_eq]
    ext ⟨y, hy⟩
    simpa [A', B'] using hy
  let eA : A' ≃ₜ A := subtypePreimageHomeomorph Set.subset_union_left
  let eB : B' ≃ₜ B := subtypePreimageHomeomorph Set.subset_union_right
  let eAB : (A' ∩ B' : Set ↥(A ∪ B)) ≃ₜ (A ∩ B : Set X) :=
    subtypePreimageHomeomorph (Set.inter_subset_left.trans Set.subset_union_left)
  have hA' : IsPathConnected A' := isPathConnected_of_homeomorph eA hA
  have hB' : IsPathConnected B' := isPathConnected_of_homeomorph eB hB
  have hAB' : IsPathConnected (A' ∩ B') := isPathConnected_of_homeomorph eAB hAB
  let x' : ↥(A ∪ B) := ⟨x, Or.inl hxA⟩
  have hsurj' : Function.Surjective
      (FundamentalGroup.map
        (ContinuousMap.inclusion (Set.inter_subset_right : A' ∩ B' ⊆ B'))
        ⟨x', hxA, hxB⟩) := by
    refine surjective_fundamentalGroup_map_of_homeomorph_square eAB eB
      (ContinuousMap.inclusion (Set.inter_subset_right : A' ∩ B' ⊆ B'))
      (ContinuousMap.inclusion (Set.inter_subset_right : A ∩ B ⊆ B))
      (by ext p; rfl) ⟨x', hxA, hxB⟩ ?_
    exact hsurj x ⟨hxA, hxB⟩
  have hsub' := surjective_fundamentalGroup_map_of_open_union_at
    hCover hA' hB' hAB' (x := x') hxA hxB hsurj' (x₀ := ⟨x₀, Or.inl hx₀⟩) hx₀
  exact surjective_fundamentalGroup_map_of_homeomorph_square eA.symm (Homeomorph.refl _)
    (ContinuousMap.inclusion (Set.subset_union_left : A ⊆ A ∪ B))
    (ContinuousMap.subtypeVal A')
    (by ext p; rfl) ⟨x₀, hx₀⟩ hsub'

/-- Attaching finitely many pairwise disjoint open sets `U 0, …, U (r - 1)` to a path-connected
open set `Y₀` preserves path-connectedness and induces a surjection on `π₁` at every basepoint
in `Y₀`, provided each overlap `Y₀ ∩ U i` is path-connected and maps surjectively onto
`π₁(U i)`. -/
theorem surjective_fundamentalGroup_map_union_fin
    {X : Type*} [TopologicalSpace X] {r : ℕ} {Y₀ : Set X} {U : Fin r → Set X}
    (hY₀_open : IsOpen Y₀) (hY₀_pc : IsPathConnected Y₀)
    (hU_open : ∀ i, IsOpen (U i)) (hU_pc : ∀ i, IsPathConnected (U i))
    (hdisj : Pairwise (Function.onFun Disjoint U))
    (hinter_pc : ∀ i, IsPathConnected (Y₀ ∩ U i))
    (hsurj : ∀ (i : Fin r) (x : X) (hx : x ∈ Y₀ ∩ U i), Function.Surjective
      (FundamentalGroup.map
        (ContinuousMap.inclusion (Set.inter_subset_right : Y₀ ∩ U i ⊆ U i)) ⟨x, hx⟩)) :
    IsPathConnected (Y₀ ∪ ⋃ i, U i) ∧
      ∀ (x₀ : X) (hx₀ : x₀ ∈ Y₀), Function.Surjective
        (FundamentalGroup.map
          (ContinuousMap.inclusion (Set.subset_union_left : Y₀ ⊆ Y₀ ∪ ⋃ i, U i)) ⟨x₀, hx₀⟩) := by
  induction r with
  | zero =>
    have heq : Y₀ ∪ ⋃ i : Fin 0, U i = Y₀ := by simp
    refine ⟨by rw [heq]; exact hY₀_pc, fun x₀ hx₀ ↦ ?_⟩
    exact surjective_fundamentalGroup_map_of_homeomorph_square
      (Homeomorph.refl _) (Homeomorph.setCongr heq)
      (ContinuousMap.inclusion (Set.subset_union_left : Y₀ ⊆ Y₀ ∪ ⋃ i : Fin 0, U i))
      (ContinuousMap.id Y₀) (by ext p; rfl) ⟨x₀, hx₀⟩
      (by rw [FundamentalGroup.map_id]; exact Function.surjective_id)
  | succ k ih =>
    let U' : Fin k → Set X := fun i ↦ U i.castSucc
    let W : Set X := U (Fin.last k)
    let Yk : Set X := Y₀ ∪ ⋃ i, U' i
    have hdisj' : Pairwise (Function.onFun Disjoint U') := fun i j hij ↦
      hdisj (Fin.castSucc_injective k |>.ne hij)
    obtain ⟨hYk_pc, hYk_surj⟩ := ih (U := U')
      (fun i ↦ hU_open i.castSucc) (fun i ↦ hU_pc i.castSucc)
      hdisj' (fun i ↦ hinter_pc i.castSucc) (fun i ↦ hsurj i.castSucc)
    have hYk_open : IsOpen Yk := hY₀_open.union (isOpen_iUnion fun i ↦ hU_open i.castSucc)
    have hinter_eq : Yk ∩ W = Y₀ ∩ W := by
      ext y
      constructor
      · rintro ⟨hyY₀ | hyU, hyW⟩
        · exact ⟨hyY₀, hyW⟩
        · rcases mem_iUnion.mp hyU with ⟨i, hyi⟩
          exact False.elim ((hdisj (Fin.castSucc_ne_last i)).le_bot ⟨hyi, hyW⟩)
      · rintro ⟨hyY₀, hyW⟩
        exact ⟨Or.inl hyY₀, hyW⟩
    have hunion_eq : Yk ∪ W = Y₀ ∪ ⋃ i : Fin (k + 1), U i := by
      ext y
      simp only [Yk, U', W, mem_union, mem_iUnion]
      constructor
      · rintro ((h | ⟨i, hi⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨i.castSucc, hi⟩
        · exact Or.inr ⟨Fin.last k, h⟩
      · rintro (h | ⟨i, hi⟩)
        · exact Or.inl (Or.inl h)
        · refine Fin.lastCases ?_ (fun j hj ↦ Or.inl (Or.inr ⟨j, hj⟩)) i hi
          intro hj
          exact Or.inr hj
    have hstep := surjective_fundamentalGroup_map_union_step hYk_open (hU_open (Fin.last k))
      hYk_pc (hU_pc (Fin.last k)) (hinter_eq ▸ hinter_pc (Fin.last k)) (fun x hx ↦ by
        have hx₀ : x ∈ Y₀ ∩ W := hinter_eq ▸ hx
        exact surjective_fundamentalGroup_map_of_homeomorph_square
          (Homeomorph.setCongr hinter_eq) (Homeomorph.refl _)
          (ContinuousMap.inclusion (Set.inter_subset_right : Yk ∩ W ⊆ W))
          (ContinuousMap.inclusion (Set.inter_subset_right : Y₀ ∩ W ⊆ W))
          (by ext p; rfl) ⟨x, hx⟩ (hsurj (Fin.last k) x hx₀))
    refine ⟨hunion_eq ▸ hstep.1, fun x₀ hx₀ ↦ ?_⟩
    have hcomp_surj : Function.Surjective
        (FundamentalGroup.map
          (ContinuousMap.inclusion (Set.subset_union_left.trans Set.subset_union_left :
            Y₀ ⊆ Yk ∪ W))
          ⟨x₀, hx₀⟩) := by
      have hinc :
          (ContinuousMap.inclusion (Set.subset_union_left.trans Set.subset_union_left :
            Y₀ ⊆ Yk ∪ W)) =
          (ContinuousMap.inclusion (Set.subset_union_left : Yk ⊆ Yk ∪ W)).comp
            (ContinuousMap.inclusion (Set.subset_union_left : Y₀ ⊆ Yk)) := rfl
      rw [hinc, FundamentalGroup.map_comp]
      exact (hstep.2 x₀ (Or.inl hx₀)).comp (hYk_surj x₀ hx₀)
    exact surjective_fundamentalGroup_map_of_homeomorph_square
      (Homeomorph.refl _) (Homeomorph.setCongr hunion_eq.symm)
      (ContinuousMap.inclusion (Set.subset_union_left : Y₀ ⊆ Y₀ ∪ ⋃ i : Fin (k + 1), U i))
      (ContinuousMap.inclusion (Set.subset_union_left.trans Set.subset_union_left : Y₀ ⊆ Yk ∪ W))
      (by ext p; rfl) ⟨x₀, hx₀⟩ hcomp_surj

/-- If `W ⊆ Z` with `W` path-connected admits a continuous map `f : Z → W` such that
`incl ∘ f` is homotopic to `id_Z`, then `Z` is path-connected and the inclusion `W ⊆ Z` induces
a surjection on `π₁` at every basepoint `x₀ ∈ W`. -/
theorem surjective_fundamentalGroup_map_of_retract_homotopic_id
    {X : Type*} [TopologicalSpace X] {W Z : Set X} (hWZ : W ⊆ Z)
    (hW_pc : IsPathConnected W)
    (f : C(↥Z, ↥W))
    (H : ((ContinuousMap.inclusion hWZ).comp f).Homotopy (ContinuousMap.id ↥Z)) :
    IsPathConnected Z ∧
      ∀ (x₀ : X) (hx₀ : x₀ ∈ W),
        Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hWZ) ⟨x₀, hx₀⟩) := by
  have hW_pcs : PathConnectedSpace ↥W := isPathConnected_iff_pathConnectedSpace.mp hW_pc
  obtain ⟨w₀, hw₀⟩ := hW_pc.nonempty
  refine ⟨⟨w₀, hWZ hw₀, fun z hz ↦ ?_⟩, fun x₀ hx₀ ↦ ?_⟩
  · have h1 : Joined (⟨w₀, hw₀⟩ : ↥W) (f ⟨z, hz⟩) := hW_pcs.joined ⟨w₀, hw₀⟩ (f ⟨z, hz⟩)
    let γ : Path (⟨w₀, hWZ hw₀⟩ : ↥Z) ⟨z, hz⟩ :=
      (h1.somePath.map (ContinuousMap.inclusion hWZ).continuous).trans (H.evalAt ⟨z, hz⟩)
    exact ⟨γ.map continuous_subtype_val, fun t ↦ (γ t).2⟩
  · let z₀ : ↥Z := ⟨x₀, hWZ hx₀⟩
    have hcomp_surj :
        Function.Surjective
          (FundamentalGroup.map ((ContinuousMap.inclusion hWZ).comp f) z₀) := by
      intro q
      let g : FundamentalGroup ↥Z z₀ :=
        FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt z₀) q
      refine ⟨g, ?_⟩
      apply (FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt z₀)).injective
      rw [ContinuousMap.Homotopy.fundamentalGroupMulEquivOfPath_evalAt_map H z₀ g]
      exact DFunLike.congr_fun (FundamentalGroup.map_id z₀) g
    have hsurj_fz₀ :
        Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hWZ) (f z₀)) := by
      rw [FundamentalGroup.map_comp] at hcomp_surj
      exact Function.Surjective.of_comp hcomp_surj
    have hjoined : Joined (f z₀) ⟨x₀, hx₀⟩ := hW_pcs.joined (f z₀) ⟨x₀, hx₀⟩
    exact FundamentalGroup.map_surjective_of_path
      (ContinuousMap.inclusion hWZ) hjoined.somePath hsurj_fz₀

/-! ### Punctured graph-box superlevel model -/

/-- The product box `B(0, ρ) × ((-δ₀, δ₀) × (-δ₀, δ₀))` in `ℝ² × (ℝ × ℝ)`. -/
def modelBox (ρ δ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) :=
  Metric.ball 0 ρ ×ˢ (Set.Ioo (-δ₀) δ₀ ×ˢ Set.Ioo (-δ₀) δ₀)

/-- Definitional unfolding of `modelBox`. -/
theorem modelBox_def (ρ δ₀ : ℝ) :
    modelBox ρ δ₀ = Metric.ball 0 ρ ×ˢ (Set.Ioo (-δ₀) δ₀ ×ˢ Set.Ioo (-δ₀) δ₀) := by
  rfl

/-- Membership characterization for `modelBox`. -/
@[simp]
theorem mem_modelBox_iff {ρ δ₀ : ℝ} {p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)} :
    p ∈ modelBox ρ δ₀ ↔
      p.1 ∈ Metric.ball 0 ρ ∧ p.2.1 ∈ Set.Ioo (-δ₀) δ₀ ∧ p.2.2 ∈ Set.Ioo (-δ₀) δ₀ := by
  simp only [modelBox_def, mem_prod]

/-- The punctured model box `B(0, ρ) × ((-δ₀, δ₀)² \ {(0, 0)})`. -/
def puncturedModelBox (ρ δ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) :=
  {p ∈ modelBox ρ δ₀ | p.2 ≠ (0, 0)}

/-- Definitional unfolding of `puncturedModelBox`. -/
theorem puncturedModelBox_def (ρ δ₀ : ℝ) :
    puncturedModelBox ρ δ₀ = {p ∈ modelBox ρ δ₀ | p.2 ≠ (0, 0)} := by
  rfl

/-- Membership characterization for `puncturedModelBox`. -/
@[simp]
theorem mem_puncturedModelBox_iff {ρ δ₀ : ℝ} {p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)} :
    p ∈ puncturedModelBox ρ δ₀ ↔ p ∈ modelBox ρ δ₀ ∧ p.2 ≠ (0, 0) := by
  rfl

/-- The superlevel set `{p ∈ puncturedModelBox ρ δ₀ | t₀ < ψ p.1 + p.2.2}`. -/
def superlevelModelBox (ρ δ₀ : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (t₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) :=
  {p ∈ puncturedModelBox ρ δ₀ | t₀ < ψ p.1 + p.2.2}

/-- Definitional unfolding of `superlevelModelBox`. -/
theorem superlevelModelBox_def (ρ δ₀ : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (t₀ : ℝ) :
    superlevelModelBox ρ δ₀ ψ t₀ = {p ∈ puncturedModelBox ρ δ₀ | t₀ < ψ p.1 + p.2.2} := by
  rfl

/-- Membership characterization for `superlevelModelBox`. -/
@[simp]
theorem mem_superlevelModelBox_iff {ρ δ₀ : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {t₀ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)} :
    p ∈ superlevelModelBox ρ δ₀ ψ t₀ ↔
      p ∈ puncturedModelBox ρ δ₀ ∧ t₀ < ψ p.1 + p.2.2 := by
  rfl

/-- The superlevel model box is contained in the punctured model box. -/
theorem superlevelModelBox_subset_puncturedModelBox {ρ δ₀ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {t₀ : ℝ} :
    superlevelModelBox ρ δ₀ ψ t₀ ⊆ puncturedModelBox ρ δ₀ :=
  fun _ hp ↦ (mem_superlevelModelBox_iff.mp hp).1

private theorem joinedIn_segment {S : Set (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ))}
    {a b : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)}
    (hmem : ∀ t : unitInterval,
      ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1,
        ((1 - (t : ℝ)) * a.2.1 + (t : ℝ) * b.2.1,
         (1 - (t : ℝ)) * a.2.2 + (t : ℝ) * b.2.2)) ∈ S) :
    JoinedIn S a b := by
  refine ⟨{
    toFun := fun t ↦
      ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1,
        ((1 - (t : ℝ)) * a.2.1 + (t : ℝ) * b.2.1,
         (1 - (t : ℝ)) * a.2.2 + (t : ℝ) * b.2.2))
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simp
  }, hmem⟩

private theorem convex_lt_of_lt {a b c t : ℝ}
    (ha : a < c) (hb : b < c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * a + t * b < c := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · linarith
  · have h1 : (1 - t) * a ≤ (1 - t) * c := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr ht1)
    have h2 : t * b < t * c := mul_lt_mul_of_pos_left hb ht0'
    linarith

private theorem convex_gt_of_gt {a b c t : ℝ}
    (ha : c < a) (hb : c < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    c < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · linarith
  · have h1 : (1 - t) * c ≤ (1 - t) * a := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr ht1)
    have h2 : t * c < t * b := mul_lt_mul_of_pos_left hb ht0'
    linarith

private theorem convex_mem_Ioo {δ₀ a b t : ℝ}
    (ha : a ∈ Set.Ioo (-δ₀) δ₀) (hb : b ∈ Set.Ioo (-δ₀) δ₀)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * a + t * b ∈ Set.Ioo (-δ₀) δ₀ :=
  ⟨convex_gt_of_gt ha.1 hb.1 ht0 ht1, convex_lt_of_lt ha.2 hb.2 ht0 ht1⟩

private theorem norm_smul_ball {ρ t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg x]

/-- The superlevel set `superlevelModelBox ρ δ₀ ψ t₀` is path-connected whenever `ψ` varies
within `δ₀ / 4` of a constant `c` with `t₀ < c + δ₀ / 4`. -/
theorem isPathConnected_superlevelModelBox
    {ρ δ₀ c t₀ : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : 0 < ρ) (hδ₀ : 0 < δ₀) (ht₀ : t₀ < c + δ₀ / 4)
    (hψ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, |ψ x - c| < δ₀ / 4) :
    IsPathConnected (superlevelModelBox ρ δ₀ ψ t₀) := by
  have hhalf : δ₀ / 2 ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith, by linarith⟩
  have hzero : (0 : ℝ) ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith, hδ₀⟩
  have htop : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, t₀ < ψ x + δ₀ / 2 := fun x hx ↦ by
    have habs := abs_lt.mp (hψ x hx)
    linarith
  let q₀ : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) := (0, (0, δ₀ / 2))
  have hq₀ : q₀ ∈ superlevelModelBox ρ δ₀ ψ t₀ := by
    refine mem_superlevelModelBox_iff.mpr ⟨mem_puncturedModelBox_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_modelBox_iff.mpr ⟨Metric.mem_ball_self hρ, hzero, hhalf⟩
    · intro h
      have : δ₀ / 2 = 0 := congrArg Prod.snd h
      linarith
    · exact htop 0 (Metric.mem_ball_self hρ)
  refine ⟨q₀, hq₀, fun p hp ↦ (?_ : JoinedIn (superlevelModelBox ρ δ₀ ψ t₀) p q₀).symm⟩
  rcases p with ⟨x, z, w⟩
  rw [mem_superlevelModelBox_iff, mem_puncturedModelBox_iff, mem_modelBox_iff] at hp
  rcases hp with ⟨⟨⟨hx, hz, hw⟩, hzw⟩, hgt⟩
  dsimp only at hx hz hw hzw hgt
  have hseg1 : JoinedIn (superlevelModelBox ρ δ₀ ψ t₀) (x, (0, δ₀ / 2)) q₀ := by
    refine joinedIn_segment fun t ↦ ?_
    have hx' : (1 - (t : ℝ)) • x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ :=
      norm_smul_ball hx t.2.1 t.2.2
    have h0 : (1 - (t : ℝ)) • x + (t : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) = (1 - (t : ℝ)) • x := by
      simp
    have h1 : (1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * 0 = 0 := by ring
    have h2 : (1 - (t : ℝ)) * (δ₀ / 2) + (t : ℝ) * (δ₀ / 2) = δ₀ / 2 := by ring
    rw [h0, h1, h2]
    refine mem_superlevelModelBox_iff.mpr ⟨mem_puncturedModelBox_iff.mpr
      ⟨mem_modelBox_iff.mpr ⟨hx', hzero, hhalf⟩, ?_⟩, htop _ hx'⟩
    intro h
    have : δ₀ / 2 = 0 := congrArg Prod.snd h
    linarith
  have hseg2 : ∀ z' ∈ Set.Ioo (-δ₀) δ₀,
      JoinedIn (superlevelModelBox ρ δ₀ ψ t₀) (x, (z', δ₀ / 2)) (x, (0, δ₀ / 2)) := by
    intro z' hz'
    refine joinedIn_segment fun t ↦ ?_
    have h0 : (1 - (t : ℝ)) • x + (t : ℝ) • x = x := by
      rw [← add_smul]
      simp
    have h2 : (1 - (t : ℝ)) * (δ₀ / 2) + (t : ℝ) * (δ₀ / 2) = δ₀ / 2 := by ring
    rw [h0, h2]
    refine mem_superlevelModelBox_iff.mpr ⟨mem_puncturedModelBox_iff.mpr
      ⟨mem_modelBox_iff.mpr ⟨hx, convex_mem_Ioo hz' hzero t.2.1 t.2.2, hhalf⟩, ?_⟩, htop x hx⟩
    intro h
    have : δ₀ / 2 = 0 := congrArg Prod.snd h
    linarith
  have hseg3 : ∀ z' ∈ Set.Ioo (-δ₀) δ₀, (z' ≠ 0 ∨ 0 < w) →
      JoinedIn (superlevelModelBox ρ δ₀ ψ t₀) (x, (z', w)) (x, (z', δ₀ / 2)) := by
    intro z' hz' hnz
    refine joinedIn_segment fun t ↦ ?_
    have h0 : (1 - (t : ℝ)) • x + (t : ℝ) • x = x := by
      rw [← add_smul]
      simp
    have h1 : (1 - (t : ℝ)) * z' + (t : ℝ) * z' = z' := by ring
    rw [h0, h1]
    refine mem_superlevelModelBox_iff.mpr ⟨mem_puncturedModelBox_iff.mpr
      ⟨mem_modelBox_iff.mpr ⟨hx, hz', convex_mem_Ioo hw hhalf t.2.1 t.2.2⟩, ?_⟩, ?_⟩
    · intro h
      rcases hnz with hz'0 | hwpos
      · exact hz'0 (congrArg Prod.fst h)
      · have hw0 : (1 - (t : ℝ)) * w + (t : ℝ) * (δ₀ / 2) = 0 := congrArg Prod.snd h
        have hpos : 0 < (1 - (t : ℝ)) * w + (t : ℝ) * (δ₀ / 2) :=
          convex_gt_of_gt hwpos (half_pos hδ₀) t.2.1 t.2.2
        linarith
    · dsimp only
      have ht : t₀ - ψ x < δ₀ / 2 := by linarith [htop x hx]
      have hw_gt : t₀ - ψ x < w := by linarith
      have hconv := convex_gt_of_gt hw_gt ht t.2.1 t.2.2
      linarith
  by_cases hz0 : z = 0
  · subst hz0
    have hw0 : w ≠ 0 := fun h ↦ hzw (Prod.ext rfl h)
    rcases lt_or_gt_of_ne hw0 with hwneg | hwpos
    · have hseg4 : JoinedIn (superlevelModelBox ρ δ₀ ψ t₀) (x, (0, w)) (x, (δ₀ / 2, w)) := by
        refine joinedIn_segment fun t ↦ ?_
        have h0 : (1 - (t : ℝ)) • x + (t : ℝ) • x = x := by
          rw [← add_smul]
          simp
        have h2 : (1 - (t : ℝ)) * w + (t : ℝ) * w = w := by ring
        rw [h0, h2]
        refine mem_superlevelModelBox_iff.mpr ⟨mem_puncturedModelBox_iff.mpr
          ⟨mem_modelBox_iff.mpr ⟨hx, convex_mem_Ioo hzero hhalf t.2.1 t.2.2, hw⟩, ?_⟩, hgt⟩
        intro h
        exact hw0 (congrArg Prod.snd h)
      exact ((hseg4.trans (hseg3 (δ₀ / 2) hhalf (Or.inl (by linarith)))).trans
        (hseg2 (δ₀ / 2) hhalf)).trans hseg1
    · exact ((hseg3 0 hzero (Or.inr hwpos)).trans (hseg2 0 hzero)).trans hseg1
  · exact ((hseg3 z hz (Or.inl hz0)).trans (hseg2 z hz)).trans hseg1

/-- The punctured model box `puncturedModelBox ρ δ₀` is path-connected for `ρ > 0` and `δ₀ > 0`. -/
theorem isPathConnected_puncturedModelBox {ρ δ₀ : ℝ} (hρ : 0 < ρ) (hδ₀ : 0 < δ₀) :
    IsPathConnected (puncturedModelBox ρ δ₀) := by
  have heq : superlevelModelBox ρ δ₀ (fun _ ↦ 0) (-δ₀) = puncturedModelBox ρ δ₀ := by
    ext p
    simp only [mem_superlevelModelBox_iff, mem_puncturedModelBox_iff, mem_modelBox_iff, zero_add]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1.2.2.1⟩⟩
  rw [← heq]
  exact isPathConnected_superlevelModelBox (c := 0) hρ hδ₀ (by linarith)
    (fun _ _ ↦ by simpa using div_pos hδ₀ (by norm_num : (0 : ℝ) < 4))

private theorem complex_ne_zero_of_punctured {ρ δ₀ : ℝ} (p : ↥(puncturedModelBox ρ δ₀)) :
    ((p.1.2.1 : ℂ) + (p.1.2.2 : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hre : p.1.2.1 = 0 := by
    simpa using congrArg Complex.re h
  have him : p.1.2.2 = 0 := by
    simpa using congrArg Complex.im h
  exact (mem_puncturedModelBox_iff.mp p.2).2 (Prod.ext hre him)

/-- The inclusion `superlevelModelBox ρ δ₀ ψ t₀ ⊆ puncturedModelBox ρ δ₀` induces a surjection
on `π₁` at every basepoint whenever `ψ` varies within `δ₀ / 4` of `c` with `t₀ < c + δ₀ / 4` and
some `xstar ∈ B(0, ρ)` satisfies `t₀ < ψ xstar`. -/
theorem surjective_fundamentalGroup_map_superlevelModelBox
    {ρ δ₀ c t₀ : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : 0 < ρ) (hδ₀ : 0 < δ₀) (ht₀ : t₀ < c + δ₀ / 4)
    (hψ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, |ψ x - c| < δ₀ / 4)
    (hxstar : ∃ xstar ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, t₀ < ψ xstar)
    (p₀ : ↥(superlevelModelBox ρ δ₀ ψ t₀)) :
    Function.Surjective
      (FundamentalGroup.map
        (ContinuousMap.inclusion (superlevelModelBox_subset_puncturedModelBox (ρ := ρ)
          (δ₀ := δ₀) (ψ := ψ) (t₀ := t₀)))
        p₀) := by
  obtain ⟨xstar, hxstar_ball, hxstar_gt⟩ := hxstar
  let r : ℝ := min (δ₀ / 2) (ψ xstar - t₀) / 2
  have hr_pos : 0 < r := by
    have : 0 < min (δ₀ / 2) (ψ xstar - t₀) := lt_min (by linarith) (by linarith)
    dsimp only [r]
    linarith
  have hr_lt_δ₀ : r < δ₀ := by
    have : min (δ₀ / 2) (ψ xstar - t₀) ≤ δ₀ / 2 := min_le_left _ _
    dsimp only [r]
    linarith
  have hr_lt_gap : r < ψ xstar - t₀ := by
    have : min (δ₀ / 2) (ψ xstar - t₀) ≤ ψ xstar - t₀ := min_le_right _ _
    dsimp only [r]
    linarith
  let ιS : C(Circle, ↥(superlevelModelBox ρ δ₀ ψ t₀)) :=
    { toFun := fun ζ ↦
        ⟨(xstar, (r * (ζ : ℂ).re, r * (ζ : ℂ).im)), by
          have hre : |(ζ : ℂ).re| ≤ 1 := by
            simpa [Circle.norm_coe] using Complex.abs_re_le_norm (ζ : ℂ)
          have him : |(ζ : ℂ).im| ≤ 1 := by
            simpa [Circle.norm_coe] using Complex.abs_im_le_norm (ζ : ℂ)
          have hre_b := abs_le.mp hre
          have him_b := abs_le.mp him
          refine mem_superlevelModelBox_iff.mpr ⟨mem_puncturedModelBox_iff.mpr
            ⟨mem_modelBox_iff.mpr ⟨hxstar_ball, ⟨by nlinarith, by nlinarith⟩,
              ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩, by nlinarith⟩
          intro h
          have hz0 : (ζ : ℂ).re = 0 := by
            have := congrArg Prod.fst h
            exact (mul_eq_zero.mp this).resolve_left hr_pos.ne'
          have hw0 : (ζ : ℂ).im = 0 := by
            have := congrArg Prod.snd h
            exact (mul_eq_zero.mp this).resolve_left hr_pos.ne'
          exact Circle.coe_ne_zero ζ (Complex.ext hz0 hw0)⟩
      continuous_toFun := by fun_prop }
  let incl : C(↥(superlevelModelBox ρ δ₀ ψ t₀), ↥(puncturedModelBox ρ δ₀)) :=
    ContinuousMap.inclusion superlevelModelBox_subset_puncturedModelBox
  let f : C(Circle, ↥(puncturedModelBox ρ δ₀)) := incl.comp ιS
  let v : ↥(puncturedModelBox ρ δ₀) → ℂ := fun p ↦ (p.1.2.1 : ℂ) + (p.1.2.2 : ℂ) * Complex.I
  have hv_cont : Continuous v := by fun_prop
  have hv_ne : ∀ p, v p ≠ 0 := complex_ne_zero_of_punctured
  have hnv_pos : ∀ p, 0 < ‖v p‖ := fun p ↦ norm_pos_iff.mpr (hv_ne p)
  let g : C(↥(puncturedModelBox ρ δ₀), Circle) :=
    { toFun := fun p ↦
        ⟨v p / (‖v p‖ : ℂ), by
          change v p / (‖v p‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), div_self (hnv_pos p).ne']⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact hv_cont.div (Complex.continuous_ofReal.comp hv_cont.norm)
          (fun p ↦ Complex.ofReal_ne_zero.mpr (hnv_pos p).ne') }
  have hgf : g.comp f = ContinuousMap.id Circle := by
    ext ζ
    change (v (f ζ) / (‖v (f ζ)‖ : ℂ)) = (ζ : ℂ)
    have hvf : v (f ζ) = (r : ℂ) * (ζ : ℂ) := by
      apply Complex.ext <;> simp [v, f, incl, ιS]
    have hnvf : ‖v (f ζ)‖ = r := by
      rw [hvf, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Circle.norm_coe, mul_one]
    rw [hnvf, hvf, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
  let H : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id ↥(puncturedModelBox ρ δ₀)) :=
    { toFun := fun ⟨τ, p⟩ ↦
        let sc : ℝ := (1 - (τ : ℝ)) * (r / ‖v p‖) + (τ : ℝ)
        ⟨((1 - (τ : ℝ)) • xstar + (τ : ℝ) • p.1.1, (sc * p.1.2.1, sc * p.1.2.2)), by
          have hp := mem_puncturedModelBox_iff.mp p.2
          have hbox := mem_modelBox_iff.mp hp.1
          have hball : (1 - (τ : ℝ)) • xstar + (τ : ℝ) • p.1.1 ∈
              Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
            rw [Metric.mem_ball, dist_zero_right] at hxstar_ball ⊢
            have hp1 : ‖p.1.1‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hbox.1
            calc ‖(1 - (τ : ℝ)) • xstar + (τ : ℝ) • p.1.1‖
                ≤ ‖(1 - (τ : ℝ)) • xstar‖ + ‖(τ : ℝ) • p.1.1‖ := norm_add_le _ _
              _ = (1 - (τ : ℝ)) * ‖xstar‖ + (τ : ℝ) * ‖p.1.1‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr τ.2.2),
                  Real.norm_of_nonneg τ.2.1]
              _ < ρ := convex_lt_of_lt hxstar_ball hp1 τ.2.1 τ.2.2
          have hnv : 0 < ‖v p‖ := hnv_pos p
          have hre_le : |p.1.2.1| ≤ ‖v p‖ := by
            have := Complex.abs_re_le_norm (v p)
            simpa [v] using this
          have him_le : |p.1.2.2| ≤ ‖v p‖ := by
            have := Complex.abs_im_le_norm (v p)
            simpa [v] using this
          have hz_scaled : (r / ‖v p‖) * p.1.2.1 ∈ Set.Ioo (-δ₀) δ₀ := by
            have h1 : |(r / ‖v p‖) * p.1.2.1| ≤ r := by
              rw [abs_mul, abs_of_pos (div_pos hr_pos hnv), div_mul_eq_mul_div,
                div_le_iff₀ hnv]
              nlinarith
            have h2 := abs_le.mp h1
            exact ⟨by linarith, by linarith⟩
          have hw_scaled : (r / ‖v p‖) * p.1.2.2 ∈ Set.Ioo (-δ₀) δ₀ := by
            have h1 : |(r / ‖v p‖) * p.1.2.2| ≤ r := by
              rw [abs_mul, abs_of_pos (div_pos hr_pos hnv), div_mul_eq_mul_div,
                div_le_iff₀ hnv]
              nlinarith
            have h2 := abs_le.mp h1
            exact ⟨by linarith, by linarith⟩
          have hz_eq : sc * p.1.2.1 =
              (1 - (τ : ℝ)) * ((r / ‖v p‖) * p.1.2.1) + (τ : ℝ) * p.1.2.1 := by
            dsimp [sc]; ring
          have hw_eq : sc * p.1.2.2 =
              (1 - (τ : ℝ)) * ((r / ‖v p‖) * p.1.2.2) + (τ : ℝ) * p.1.2.2 := by
            dsimp [sc]; ring
          have hsc_pos : 0 < sc := by
            have hdiv : 0 < r / ‖v p‖ := div_pos hr_pos hnv
            have hmin : 0 < min (r / ‖v p‖) 1 := lt_min hdiv zero_lt_one
            have : min (r / ‖v p‖) 1 ≤ sc := by
              dsimp [sc]
              nlinarith [min_le_left (r / ‖v p‖) 1, min_le_right (r / ‖v p‖) 1, τ.2.1, τ.2.2]
            linarith
          refine mem_puncturedModelBox_iff.mpr
            ⟨mem_modelBox_iff.mpr ⟨hball,
              hz_eq ▸ convex_mem_Ioo hz_scaled hbox.2.1 τ.2.1 τ.2.2,
              hw_eq ▸ convex_mem_Ioo hw_scaled hbox.2.2 τ.2.1 τ.2.2⟩, ?_⟩
          intro h
          have hz0 : p.1.2.1 = 0 := (mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hsc_pos.ne'
          have hw0 : p.1.2.2 = 0 := (mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hsc_pos.ne'
          exact hp.2 (Prod.ext hz0 hw0)⟩
      continuous_toFun := by
        have hsc : Continuous fun q : unitInterval × ↥(puncturedModelBox ρ δ₀) ↦
            (1 - (q.1 : ℝ)) * (r / ‖v q.2‖) + (q.1 : ℝ) := by
          refine Continuous.add (Continuous.mul (by fun_prop) ?_) (by fun_prop)
          exact continuous_const.div (hv_cont.norm.comp continuous_snd)
            (fun q ↦ (hnv_pos q.2).ne')
        refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
        · fun_prop
        · exact hsc.mul (by fun_prop)
        · exact hsc.mul (by fun_prop)
      map_zero_left := fun p ↦ by
        apply Subtype.ext
        apply Prod.ext
        · simp [f, incl, ιS]
        · apply Prod.ext
          · change ((1 - (0 : ℝ)) * (r / ‖v p‖) + 0) * p.1.2.1 =
              r * (v p / (‖v p‖ : ℂ)).re
            have hre : (v p / (‖v p‖ : ℂ)).re = p.1.2.1 / ‖v p‖ := by
              rw [Complex.div_ofReal_re]
              simp [v]
            rw [hre]
            ring
          · change ((1 - (0 : ℝ)) * (r / ‖v p‖) + 0) * p.1.2.2 =
              r * (v p / (‖v p‖ : ℂ)).im
            have him : (v p / (‖v p‖ : ℂ)).im = p.1.2.2 / ‖v p‖ := by
              rw [Complex.div_ofReal_im]
              simp [v]
            rw [him]
            ring
      map_one_left := fun p ↦ by
        apply Subtype.ext
        simp }
  let e : Circle ≃ₕ ↥(puncturedModelBox ρ δ₀) :=
    { toFun := f
      invFun := g
      left_inv := by rw [hgf]
      right_inv := ⟨H⟩ }
  have hf_surj : Function.Surjective (FundamentalGroup.map f 1) :=
    (e.fundamentalGroup_map_bijective 1).2
  have hincl_at_1 : Function.Surjective (FundamentalGroup.map incl (ιS 1)) := by
    have hcomp : FundamentalGroup.map f 1 =
        (FundamentalGroup.map incl (ιS 1)).comp (FundamentalGroup.map ιS 1) :=
      FundamentalGroup.map_comp incl ιS 1
    rw [hcomp] at hf_surj
    exact Function.Surjective.of_comp hf_surj
  have hpc := isPathConnected_superlevelModelBox hρ hδ₀ ht₀ hψ
  have hjoined : Joined (ιS 1) p₀ :=
    (isPathConnected_iff_pathConnectedSpace.mp hpc).joined (ιS 1) p₀
  exact FundamentalGroup.map_surjective_of_path incl hjoined.somePath hincl_at_1

/-- Transport path-connectedness and `π₁`-surjectivity across a homeomorphism `e` from a subspace
`U` onto `puncturedModelBox ρ δ₀` carrying `U_above ⊆ U` onto `superlevelModelBox ρ δ₀ ψ t₀`. -/
theorem surjective_fundamentalGroup_map_of_puncturedModelHomeomorph
    {X : Type*} [TopologicalSpace X] {U U_above : Set X} (hsub : U_above ⊆ U)
    {ρ δ₀ c t₀ : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : 0 < ρ) (hδ₀ : 0 < δ₀) (ht₀ : t₀ < c + δ₀ / 4)
    (hψ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, |ψ x - c| < δ₀ / 4)
    (hxstar : ∃ xstar ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, t₀ < ψ xstar)
    (e : ↥U ≃ₜ ↥(puncturedModelBox ρ δ₀))
    (he_above : ∀ p : ↥U, p.1 ∈ U_above ↔ (e p).1 ∈ superlevelModelBox ρ δ₀ ψ t₀) :
    IsPathConnected U ∧ IsPathConnected U_above ∧
      ∀ (x : X) (hx : x ∈ U_above),
        Function.Surjective
          (FundamentalGroup.map (ContinuousMap.inclusion hsub) ⟨x, hx⟩) := by
  have hU_pc : IsPathConnected U :=
    isPathConnected_of_homeomorph e (isPathConnected_puncturedModelBox hρ hδ₀)
  let e_above : ↥U_above ≃ₜ ↥(superlevelModelBox ρ δ₀ ψ t₀) :=
    { toFun := fun p ↦ ⟨(e ⟨p.1, hsub p.2⟩).1, (he_above ⟨p.1, hsub p.2⟩).mp p.2⟩
      invFun := fun q ↦
        ⟨(e.symm ⟨q.1, superlevelModelBox_subset_puncturedModelBox q.2⟩).1,
          (he_above _).mpr (by simp [q.2])⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (e.symm_apply_apply ⟨p.1, hsub p.2⟩)
      right_inv := fun q ↦ by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val
          (e.apply_symm_apply ⟨q.1, superlevelModelBox_subset_puncturedModelBox q.2⟩)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp
          (e.continuous.comp (ContinuousMap.inclusion hsub).continuous)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (e.symm.continuous.comp
          (ContinuousMap.inclusion superlevelModelBox_subset_puncturedModelBox).continuous) }
  have hU_above_pc : IsPathConnected U_above :=
    isPathConnected_of_homeomorph e_above (isPathConnected_superlevelModelBox hρ hδ₀ ht₀ hψ)
  refine ⟨hU_pc, hU_above_pc, fun x hx ↦ ?_⟩
  exact surjective_fundamentalGroup_map_of_homeomorph_square e_above e
    (ContinuousMap.inclusion hsub)
    (ContinuousMap.inclusion superlevelModelBox_subset_puncturedModelBox)
    (ContinuousMap.ext fun _ ↦ rfl) ⟨x, hx⟩
    (surjective_fundamentalGroup_map_superlevelModelBox hρ hδ₀ ht₀ hψ hxstar
      (e_above ⟨x, hx⟩))

end KnotTheory.Slice

end
