/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

/-!
# Finite Milnor Stage Covering and Inductive Two-Open-Set Decomposition

Establishes the topological foundations of finite Milnor stages `MilnorStage G M` and
`ClassifyingStage G M` under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Closed Embedding & Quotient Covering**: `isClosedEmbedding_milnorStageIncl` and
   `isQuotientCoveringMap_classifyingStageProj` for every group `G` and `M : ℕ`.
2. **Path-Connectedness**: `pathConnectedSpace_milnorStage` for every nonempty `G` and `M ≥ 2`.
3. **Inductive Mayer–Vietoris Open Cover of `MilnorStage G (M + 1)`**: constructs the open cover
   `stageU G M ∪ stageV G M = univ` and bundled homotopy equivalences
   `stageUHomotopyEquiv : stageU G M ≃ₕ MilnorStage G M`,
   `stageVHomotopyEquiv : stageV G M ≃ₕ Σ _ : G, PUnit`, and
   `stageUVHomotopyEquiv : stageU G M ∩ stageV G M ≃ₕ Σ _ : G, MilnorStage G M`,
   compatible on the nose with the projection `Sigma.snd` and the fiber-collapse map
   `⟨g, y⟩ ↦ ⟨g, PUnit.unit⟩`.
-/

public noncomputable section

open AbstractSimplicialComplex CategoryTheory Set Topology TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
open scoped BigOperators Topology Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCover

universe u

/-! ### 0. Shared Simplicial Helpers -/

section Helpers

private lemma continuous_finset_sum' {α X : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self _ _)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))).congr fun x ↦ by
        change f a x + ∑ b ∈ s, f b x = ∑ b ∈ insert a s, f b x
        exact (Finset.sum_insert (f := fun b ↦ f b x) ha).symm

/-- Construct a `StandardSimplex σ` cleanly via `mem_standardSimplex_iff` without unfolding
`carrier`. -/
private def mkStandardSimplex {ι : Type*} {σ : Finset ι} (x : ι →₀ ℝ)
    (hnonneg : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ r ↦ r) = 1) (hsupp : x.support ⊆ σ) :
    StandardSimplex σ :=
  ⟨x, by classical rw [Finset.coe_image]; exact mem_standardSimplex_iff.mpr ⟨hnonneg, hsum, hsupp⟩⟩

@[simp] private lemma mkStandardSimplex_val {ι : Type*} {σ : Finset ι} (x : ι →₀ ℝ)
    (hnonneg : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ r ↦ r) = 1) (hsupp : x.support ⊆ σ) :
    (mkStandardSimplex x hnonneg hsum hsupp).1 = x := rfl

private lemma continuous_standardSimplex_coord {ι : Type*} (σ : Finset ι) (v : ι) :
    Continuous fun x : StandardSimplex σ ↦ x.1 v := by
  have hx : Continuous fun x : StandardSimplex σ ↦ (x.1 : ι → ℝ) := continuous_induced_dom
  exact (continuous_apply v).comp hx

/-- Build a point of `MilnorStage G M` via `mem_indexedJoin_realization_iff`. -/
private def mkMilnorStage {G : Type u} {M : ℕ}
    (f : (Σ _ : Fin M, G) →₀ ℝ)
    (hnonneg : ∀ v, 0 ≤ f v) (hsum : f.sum (fun _ r ↦ r) = 1)
    (hinj : ∀ v w, f v ≠ 0 → f w ≠ 0 → v.1 = w.1 → v = w) :
    MilnorStage G M :=
  ⟨⟨f, mem_indexedJoin_realization_iff.mpr ⟨hnonneg, hsum, hinj⟩⟩⟩

private lemma inj_castLEVertex (G : Type u) {M N : ℕ} (h : M ≤ N) :
    Function.Injective (fun v : Σ _ : Fin M, G ↦
      (⟨Fin.castLE h v.1, v.2⟩ : Σ _ : Fin N, G)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ heq
  have hi : i = j := Fin.ext (congrArg (fun p : Σ _ : Fin N, G ↦ p.1.1) heq)
  subst hi; cases heq; rfl

end Helpers

/-! ### 1. Closed Embedding, Quotient Covering, and Path-Connectedness -/

section CoveringAndConnectedness

/-- The canonical inclusion `MilnorStage G M ↪ universalGSpace G` is a closed embedding for any
type `G` (`\label{thm:sct-mcv-covering}`). -/
theorem isClosedEmbedding_milnorStageIncl (G : Type u) (M : ℕ) :
    IsClosedEmbedding (milnorStageIncl G M) := by
  let : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let : DecidableEq ℕ := Classical.decEq ℕ
  let : DecidableEq G := Classical.decEq G
  let P : PreAbstractSimplicialComplex (Σ _ : ℕ, G) :=
    { faces := {σ | σ ∈ indexedJoin (fun _ : ℕ ↦ G) ∧ ∀ v ∈ σ, v.1 < M}
      isRelLowerSet_faces := fun σ hσ ↦
        ⟨((indexedJoin (fun _ : ℕ ↦ G)).isRelLowerSet_faces hσ.1).1,
          fun τ hle hne ↦ ⟨((indexedJoin (fun _ : ℕ ↦ G)).isRelLowerSet_faces hσ.1).2 hle hne,
            fun v hv ↦ hσ.2 v (hle hv)⟩⟩ }
  have hP : P ≤ (indexedJoin (fun _ : ℕ ↦ G)).toPreAbstractSimplicialComplex :=
    fun _ h ↦ h.1
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (milnorStageIncl G M).continuous (milnorStageIncl_injective G M) fun s hs ↦ ?_
  apply isClosed_of_faceInclusion hP
  · rintro x ⟨y, _, rfl⟩
    exact ⟨support_mem _ _, milnorStageIncl_support_lt M y⟩
  · intro σ hσ
    let σ' : Finset (Σ _ : Fin M, G) :=
      σ.attach.image fun v ↦ ⟨⟨v.1.1, hσ.2 v.1 v.2⟩, v.1.2⟩
    have hσ'_face : σ' ∈ indexedJoin (fun _ : Fin M ↦ G) := by
      rw [mem_indexedJoin_iff]
      refine ⟨?_, ?_⟩
      · obtain ⟨w, hw⟩ := ((indexedJoin _).isRelLowerSet_faces hσ.1).1
        exact ⟨⟨⟨w.1, hσ.2 w hw⟩, w.2⟩,
          Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩⟩
      · intro v hv w hw hfst
        simp only [Finset.mem_coe, σ', Finset.mem_image, Finset.mem_attach, true_and] at hv hw
        obtain ⟨a, rfl⟩ := hv; obtain ⟨b, rfl⟩ := hw
        have hab := eq_of_mem_indexedJoin hσ.1 a.2 b.2 (congrArg Fin.val hfst)
        exact Sigma.ext hfst (Sigma.mk.inj hab).2
    let liftMap : StandardSimplex σ → StandardSimplex σ' := fun y ↦
      mkStandardSimplex
        (Finsupp.onFinset σ' (fun v ↦ if v ∈ σ' then y.1 ⟨v.1.1, v.2⟩ else 0)
          (fun v hv ↦ by by_contra hnot; exact hv (by simp [hnot])))
        (fun v ↦ by
          change 0 ≤ if v ∈ σ' then y.1 ⟨v.1.1, v.2⟩ else 0
          split_ifs
          · exact StandardSimplex.nonneg y _
          · exact le_rfl)
        (by
          rw [Finsupp.sum_of_support_subset _ (Finsupp.support_onFinset_subset) _ (fun _ _ ↦ rfl)]
          have hsum1 : ∑ v ∈ σ', (Finsupp.onFinset σ'
              (fun v : Σ _ : Fin M, G ↦ if v ∈ σ' then y.1 ⟨v.1.1, v.2⟩ else 0)
              (fun v hv ↦ by by_contra hnot; exact hv (by simp [hnot]))) v =
              ∑ v ∈ σ', y.1 ⟨v.1.1, v.2⟩ :=
            Finset.sum_congr rfl fun v hv ↦ by
              change (if v ∈ σ' then _ else _) = _; simp [hv]
          rw [hsum1]
          have hsum2 : ∑ v ∈ σ', y.1 ⟨v.1.1, v.2⟩ = ∑ w ∈ σ, y.1 w := by
            rw [Finset.sum_image]
            · exact Finset.sum_attach σ (fun w ↦ y.1 w)
            · rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ h
              apply Subtype.ext
              exact Sigma.ext (congrArg (fun p : Σ _ : Fin M, G ↦ p.1.1) h) (Sigma.mk.inj h).2
          have hy1 : ∑ w ∈ σ, y.1 w = y.1.sum (fun _ r ↦ r) :=
            (Finsupp.sum_of_support_subset y.1 (StandardSimplex.support_subset y) (fun _ r ↦ r)
              (fun _ _ ↦ rfl)).symm
          exact hsum2.trans (hy1.trans (StandardSimplex.sum_eq_one y)))
        Finsupp.support_onFinset_subset
    have hlift_cont : Continuous liftMap := by
      apply continuous_induced_rng.mpr
      apply continuous_pi; intro v
      change Continuous fun y : StandardSimplex σ ↦ if v ∈ σ' then y.1 ⟨v.1.1, v.2⟩ else 0
      by_cases hv : v ∈ σ'
      · simp only [hv, ↓reduceIte]
        exact continuous_standardSimplex_coord σ ⟨v.1.1, v.2⟩
      · simp only [hv, ↓reduceIte]; exact continuous_const
    let g : StandardSimplex σ → MilnorStage G M :=
      fun y ↦ ⟨faceInclusion _ ⟨σ', hσ'_face⟩ (liftMap y)⟩
    have hg_cont : Continuous g :=
      (milnorStageHomeomorph G M).symm.continuous.comp
        ((continuous_faceInclusion _ ⟨σ', hσ'_face⟩).comp hlift_cont)
    have hcomp : ∀ y : StandardSimplex σ,
        milnorStageIncl G M (g y) = faceInclusion _ ⟨σ, hP hσ⟩ y := by
      intro y; apply Subtype.ext; ext w
      rw [milnorStageIncl_val, faceInclusion_val, faceInclusion_val]
      by_cases hw : w ∈ σ
      · have hwM : w.1 < M := hσ.2 w hw
        let v₀ : Σ _ : Fin M, G := ⟨⟨w.1, hwM⟩, w.2⟩
        have hv₀ : v₀ ∈ σ' := Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
        have hinj :
            Function.Injective (fun v : Σ _ : Fin M, G ↦ (⟨v.1.1, v.2⟩ : Σ _ : ℕ, G)) := by
          rintro ⟨i, a⟩ ⟨j, b⟩ h
          have hi : i = j := Fin.ext (congrArg Sigma.fst h)
          subst hi; cases h; rfl
        have hEq : w = ⟨v₀.1.1, v₀.2⟩ := rfl
        conv_lhs => rw [hEq]
        rw [Finsupp.mapDomain_apply_of_injective hinj]
        change (if v₀ ∈ σ' then y.1 ⟨v₀.1.1, v₀.2⟩ else 0) = y.1 w
        simp [hv₀, v₀]
      · have h0 : y.1 w = 0 :=
          Finsupp.notMem_support_iff.mp fun hmem ↦ hw (StandardSimplex.support_subset y hmem)
        rw [h0]
        by_contra hne
        have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)
        obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp hmem
        have hvσ' : v ∈ σ' := StandardSimplex.support_subset (liftMap y) hv
        simp only [σ', Finset.mem_image, Finset.mem_attach, true_and] at hvσ'
        obtain ⟨a, rfl⟩ := hvσ'
        have : a.1 = w := hvw
        exact hw (this ▸ a.2)
    have hpre : faceInclusion _ ⟨σ, hP hσ⟩ ⁻¹' (milnorStageIncl G M '' s) = g ⁻¹' s := by
      ext y; simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨z, hz, hzy⟩
        have : z = g y := milnorStageIncl_injective G M (hzy.trans (hcomp y).symm)
        exact this ▸ hz
      · intro hy; exact ⟨g y, hy, hcomp y⟩
    rw [hpre]
    exact hs.preimage hg_cont

/-- The orbit map `classifyingStageProj G M : MilnorStage G M → ClassifyingStage G M` is a
quotient covering map for `G` (`\label{thm:sct-mcv-covering}`). -/
theorem isQuotientCoveringMap_classifyingStageProj (G : Type u) [Group G] (M : ℕ) :
    IsQuotientCoveringMap (classifyingStageProj G M) G where
  toIsQuotientMap := isQuotientMap_classifyingStageProj G M
  apply_eq_iff_mem_orbit := fun {x y} ↦ by
    constructor
    · intro h
      have h1 : classifyingSpaceProj G (milnorStageIncl G M x) =
          classifyingSpaceProj G (milnorStageIncl G M y) := by
        rw [← classifyingStageIncl_proj, ← classifyingStageIncl_proj, h]
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (classifyingSpaceProj_eq_iff.mp h1)
      rw [← milnorStageIncl_smul] at hg
      exact MulAction.mem_orbit_iff.mpr ⟨g, milnorStageIncl_injective G M hg⟩
    · intro h
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp h
      exact classifyingStageProj_smul M g y
  disjoint x := by
    obtain ⟨U, hU_nhds, hU_disj⟩ :=
      (isQuotientCoveringMap_classifyingSpaceProj G).disjoint (milnorStageIncl G M x)
    refine ⟨milnorStageIncl G M ⁻¹' U,
      (milnorStageIncl G M).continuous.continuousAt.preimage_mem_nhds hU_nhds, fun g hne ↦ ?_⟩
    obtain ⟨y, ⟨z, hzU, rfl⟩, hyU⟩ := hne
    apply hU_disj g
    refine ⟨milnorStageIncl G M (g • z), ⟨milnorStageIncl G M z, hzU, ?_⟩, hyU⟩
    exact (milnorStageIncl_smul M g z).symm

/-- The distinguished vertex `⟨i, g⟩` inside `MilnorStage G M`. -/
private def stageVertex (G : Type u) {M : ℕ} (i : Fin M) (g : G) : MilnorStage G M :=
  ⟨vertex (indexedJoin (fun _ : Fin M ↦ G)) ⟨i, g⟩⟩

private lemma stageVertex_val (G : Type u) {M : ℕ} (i : Fin M) (g : G) :
    (stageVertex G i g).toRealization.1 = Finsupp.single (⟨i, g⟩ : Σ _ : Fin M, G) 1 :=
  vertex_val _ _

/-- Linear segment between two points whose supports lie in a common face of `MilnorStage G M`. -/
private def stageSegment {G : Type u} {M : ℕ} (x y : MilnorStage G M)
    (τ : SetLike.Face (indexedJoin (fun _ : Fin M ↦ G)))
    (hx : x.toRealization.1.support ⊆ τ.1) (hy : y.toRealization.1.support ⊆ τ.1) : Path x y where
  toFun t :=
    let sx : StandardSimplex τ.1 := mkStandardSimplex x.toRealization.1
      (Realization.nonneg _ x.toRealization) (Realization.sum_eq_one _ x.toRealization) hx
    let sy : StandardSimplex τ.1 := mkStandardSimplex y.toRealization.1
      (Realization.nonneg _ y.toRealization) (Realization.sum_eq_one _ y.toRealization) hy
    ⟨faceInclusion _ τ ⟨(1 - (t : ℝ)) • sx.1 + (t : ℝ) • sy.1,
      convex_convexHull ℝ _ sx.2 sy.2 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)⟩⟩
  continuous_toFun := by
    refine (milnorStageHomeomorph G M).symm.continuous.comp
      ((continuous_faceInclusion _ τ).comp (continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_)))
    have hfun : Continuous fun t : unitInterval ↦
        (1 - (t : ℝ)) * x.toRealization.1 v + (t : ℝ) * y.toRealization.1 v := by fun_prop
    exact hfun.congr fun t ↦ by simp
  source' := by
    apply MilnorStage.ext; apply Subtype.ext; ext v
    change (faceInclusion _ τ _).1 v = x.toRealization.1 v
    rw [faceInclusion_val]; simp
  target' := by
    apply MilnorStage.ext; apply Subtype.ext; ext v
    change (faceInclusion _ τ _).1 v = y.toRealization.1 v
    rw [faceInclusion_val]; simp

/-- Every finite Milnor stage `MilnorStage G M` with `M ≥ 2` and `Nonempty G` is path-connected
(`\label{thm:sct-mcv-pathconn}`). -/
theorem pathConnectedSpace_milnorStage (G : Type u) [Nonempty G] {M : ℕ} (hM : 2 ≤ M) :
    PathConnectedSpace (MilnorStage G M) := by
  let : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let : DecidableEq G := Classical.decEq G
  obtain ⟨g₀⟩ := ‹Nonempty G›
  have hjoin_vert (i j : Fin M) (a b : G) (hij : i ≠ j) :
      Joined (stageVertex G i a) (stageVertex G j b) := by
    let τ : Finset (Σ _ : Fin M, G) := {⟨i, a⟩, ⟨j, b⟩}
    have hτ : τ ∈ indexedJoin (fun _ : Fin M ↦ G) := by
      rw [mem_indexedJoin_iff]
      refine ⟨⟨⟨i, a⟩, by simp [τ]⟩, fun v hv w hw hfst ↦ ?_⟩
      simp only [Finset.mem_coe, τ, Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · rfl
      · exact absurd hfst hij
      · exact absurd hfst hij.symm
      · rfl
    refine ⟨stageSegment (stageVertex G i a) (stageVertex G j b) ⟨τ, hτ⟩ ?_ ?_⟩
    · rw [stageVertex_val]
      exact (Finsupp.support_single_subset).trans (by simp [τ])
    · rw [stageVertex_val]
      exact (Finsupp.support_single_subset).trans (by simp [τ])
  have hjoin_to_base (x : MilnorStage G M) :
      Joined x (stageVertex G ⟨0, by omega⟩ g₀) := by
    have hne : x.toRealization.1.support.Nonempty :=
      ((indexedJoin _).isRelLowerSet_faces (support_mem _ x.toRealization)).1
    obtain ⟨⟨i, g⟩, hv⟩ := hne
    have hto_v : Joined x (stageVertex G i g) := by
      refine ⟨stageSegment x (stageVertex G i g) ⟨x.toRealization.1.support,
        support_mem _ x.toRealization⟩ Subset.rfl ?_⟩
      rw [stageVertex_val]
      exact (Finsupp.support_single_subset).trans (Finset.singleton_subset_iff.mpr hv)
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      exact hto_v.trans ((hjoin_vert ⟨0, by omega⟩ ⟨1, by omega⟩ g g₀ (by simp)).trans
        (hjoin_vert ⟨1, by omega⟩ ⟨0, by omega⟩ g₀ g₀ (by simp)))
    · exact hto_v.trans (hjoin_vert i ⟨0, by omega⟩ g g₀ hi)
  refine ⟨⟨stageVertex G ⟨0, by omega⟩ g₀⟩, fun x y ↦
    (hjoin_to_base x).trans (hjoin_to_base y).symm⟩

end CoveringAndConnectedness

/-! ### 2. Two-Open-Set Decomposition of `MilnorStage G (M + 1)` -/

section OpenCover

/-- Total barycentric weight of `x : MilnorStage G (M + 1)` on indices `< M`. -/
def prevWeightFun {G : Type u} {M : ℕ} (x : MilnorStage G (M + 1)) : ℝ :=
  let _ : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let _ : DecidableEq G := Classical.decEq G
  ∑ v ∈ x.toRealization.1.support, if v.1.1 < M then x.toRealization.1 v else 0

theorem continuous_prevWeightFun (G : Type u) (M : ℕ) :
    Continuous (prevWeightFun (G := G) (M := M)) := by
  let : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let : DecidableEq G := Classical.decEq G
  have hcomp : Continuous fun x : (indexedJoin (fun _ : Fin (M + 1) ↦ G)).Realization ↦
      prevWeightFun (⟨x⟩ : MilnorStage G (M + 1)) := by
    rw [continuous_iff_faceInclusion]
    intro τ
    have hEq : (fun y : StandardSimplex τ.1 ↦
        prevWeightFun (⟨faceInclusion _ τ y⟩ : MilnorStage G (M + 1))) =
        fun y ↦ ∑ v ∈ τ.1, if v.1.1 < M then y.1 v else 0 := by
      funext y
      unfold prevWeightFun
      simp only [faceInclusion_val]
      exact Finset.sum_subset (StandardSimplex.support_subset y) fun v _ hv ↦ by
        rw [Finsupp.notMem_support_iff.mp hv, ite_self]
    change Continuous fun y : StandardSimplex τ.1 ↦
      prevWeightFun (⟨faceInclusion _ τ y⟩ : MilnorStage G (M + 1))
    rw [hEq]
    refine continuous_finset_sum' τ.1 _ fun v _ ↦ ?_
    by_cases hv : v.1.1 < M
    · simp only [hv, ↓reduceIte]
      exact continuous_standardSimplex_coord τ.1 v
    · simp only [hv, ↓reduceIte]; exact continuous_const
  exact (hcomp.comp (milnorStageHomeomorph G (M + 1)).continuous).congr fun ⟨_⟩ ↦ rfl

private lemma prevWeightFun_nonneg {G : Type u} {M : ℕ} (x : MilnorStage G (M + 1)) :
    0 ≤ prevWeightFun x := by
  let : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let : DecidableEq G := Classical.decEq G
  refine Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · exact Realization.nonneg _ x.toRealization v
  · exact le_rfl

private lemma one_sub_prevWeightFun_eq {G : Type u} {M : ℕ} (x : MilnorStage G (M + 1)) :
    1 - prevWeightFun x =
      ∑ v ∈ x.toRealization.1.support, if v.1.1 = M then x.toRealization.1 v else 0 := by
  let : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let : DecidableEq G := Classical.decEq G
  have htot := Realization.sum_eq_one _ x.toRealization
  rw [Finsupp.sum] at htot
  rw [← htot, prevWeightFun, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hlt : v.1.1 < M + 1 := v.1.isLt
  by_cases h : v.1.1 < M
  · have hne : ¬ v.1.1 = M := by omega
    simp only [h, hne, ↓reduceIte, sub_self]
  · have heq : v.1.1 = M := by omega
    have hnotlt : ¬ M < M := Nat.lt_irrefl M
    simp only [heq, hnotlt, ↓reduceIte, sub_zero]

private lemma prevWeightFun_step {G : Type u} {M : ℕ} (y : MilnorStage G M) :
    prevWeightFun (milnorStageStep G (Nat.le_succ M) y) = 1 := by
  let : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let : DecidableEq G := Classical.decEq G
  have hlt : ∀ v ∈ (milnorStageStep G (Nat.le_succ M) y).toRealization.1.support, v.1.1 < M := by
    intro v hv
    rw [milnorStageStep_val] at hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
    exact w.1.isLt
  have h1 : prevWeightFun (milnorStageStep G (Nat.le_succ M) y) =
      ∑ v ∈ (milnorStageStep G (Nat.le_succ M) y).toRealization.1.support,
        (milnorStageStep G (Nat.le_succ M) y).toRealization.1 v :=
    Finset.sum_congr rfl fun v hv ↦ by simp only [hlt v hv, ↓reduceIte]
  exact h1.trans (Realization.sum_eq_one _ (milnorStageStep G (Nat.le_succ M) y).toRealization)

private lemma prevWeightFun_lastVertex {G : Type u} {M : ℕ} (g : G) :
    prevWeightFun (stageVertex G (Fin.last M) g) = 0 := by
  let : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let : DecidableEq G := Classical.decEq G
  unfold prevWeightFun
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  rw [stageVertex_val] at hv
  have hveq : v = ⟨Fin.last M, g⟩ := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
  subst hveq; simp [Fin.last]

private lemma existsUnique_lastVertex {G : Type u} {M : ℕ} (x : MilnorStage G (M + 1))
    (hx : prevWeightFun x < 1) :
    ∃! g : G, (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) ∈ x.toRealization.1.support := by
  let : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let : DecidableEq G := Classical.decEq G
  have hpos : 0 < ∑ v ∈ x.toRealization.1.support,
      if v.1.1 = M then x.toRealization.1 v else 0 := by
    rw [← one_sub_prevWeightFun_eq]; linarith
  have hex : ∃ v ∈ x.toRealization.1.support, v.1.1 = M := by
    by_contra h
    push Not at h
    have h0 : ∑ v ∈ x.toRealization.1.support,
        (if v.1.1 = M then x.toRealization.1 v else 0) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by simp only [h v hv, ↓reduceIte]
    linarith
  obtain ⟨⟨i, g⟩, hmem, hi⟩ := hex
  have hi' : i = Fin.last M := Fin.ext hi
  subst hi'
  refine ⟨g, hmem, fun g' hg' ↦ ?_⟩
  have heq := eq_of_mem_indexedJoin (support_mem _ x.toRealization) hg' hmem rfl
  exact eq_of_heq (Sigma.mk.inj heq).2

/-- Open collar around `MilnorStage G M` inside `MilnorStage G (M + 1)`
(`\label{def:sct-mcv-cover}`). -/
def stageU (G : Type u) (M : ℕ) : Set (MilnorStage G (M + 1)) :=
  {x | 0 < prevWeightFun x}

/-- Open neighborhood of the `M`-th join factor `G` inside `MilnorStage G (M + 1)`
(`\label{def:sct-mcv-cover}`). -/
def stageV (G : Type u) (M : ℕ) : Set (MilnorStage G (M + 1)) :=
  {x | prevWeightFun x < 1}

theorem isOpen_stageU (G : Type u) (M : ℕ) : IsOpen (stageU G M) :=
  isOpen_lt continuous_const (continuous_prevWeightFun G M)

theorem isOpen_stageV (G : Type u) (M : ℕ) : IsOpen (stageV G M) :=
  isOpen_lt (continuous_prevWeightFun G M) continuous_const

theorem stageU_union_stageV (G : Type u) (M : ℕ) :
    stageU G M ∪ stageV G M = univ := by
  ext x; simp only [mem_union, stageU, stageV, mem_ofPred_eq, mem_univ, iff_true]
  by_cases h : 0 < prevWeightFun x
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Convex combination `(1 - t) • x + t • y` in `MilnorStage G N` when `supp y ⊆ supp x`. -/
private def stageConvex {G : Type u} {N : ℕ} (t : unitInterval) (x y : MilnorStage G N)
    (hsub : y.toRealization.1.support ⊆ x.toRealization.1.support) : MilnorStage G N :=
  let f : (Σ _ : Fin N, G) →₀ ℝ :=
    (1 - (t : ℝ)) • x.toRealization.1 + (t : ℝ) • y.toRealization.1
  have hnonneg : ∀ u, 0 ≤ f u := fun u ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (Realization.nonneg _ _ u))
      (mul_nonneg t.2.1 (Realization.nonneg _ _ u))
  have hsum : f.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum, Realization.sum_eq_one]
    ring
  have hinj : ∀ u v, f u ≠ 0 → f v ≠ 0 → u.1 = v.1 → u = v := fun u v hu hv hfst ↦ by
    let : DecidableEq (Fin N) := Classical.decEq (Fin N)
    let : DecidableEq G := Classical.decEq G
    have hu' : u ∈ x.toRealization.1.support := by
      rcases Finset.mem_union.mp (Finsupp.support_add (Finsupp.mem_support_iff.mpr hu)) with h1 | h2
      · exact Finsupp.support_smul h1
      · exact hsub (Finsupp.support_smul h2)
    have hv' : v ∈ x.toRealization.1.support := by
      rcases Finset.mem_union.mp (Finsupp.support_add (Finsupp.mem_support_iff.mpr hv)) with h1 | h2
      · exact Finsupp.support_smul h1
      · exact hsub (Finsupp.support_smul h2)
    exact eq_of_mem_indexedJoin (support_mem _ x.toRealization) hu' hv' hfst
  mkMilnorStage f hnonneg hsum hinj

private lemma stageConvex_val {G : Type u} {N : ℕ} (t : unitInterval) (x y : MilnorStage G N)
    (hsub : y.toRealization.1.support ⊆ x.toRealization.1.support) (u : Σ _ : Fin N, G) :
    (stageConvex t x y hsub).toRealization.1 u =
      (1 - (t : ℝ)) * x.toRealization.1 u + (t : ℝ) * y.toRealization.1 u := rfl

private lemma stageConvex_support_subset {G : Type u} {N : ℕ} (t : unitInterval)
    (x y : MilnorStage G N) (hsub : y.toRealization.1.support ⊆ x.toRealization.1.support) :
    (stageConvex t x y hsub).toRealization.1.support ⊆ x.toRealization.1.support := by
  intro u hu
  rw [Finsupp.mem_support_iff, stageConvex_val] at hu
  exact Finsupp.mem_support_iff.mpr fun hx0 ↦ by
    have hy0 : y.toRealization.1 u = 0 :=
      Finsupp.notMem_support_iff.mp fun hy ↦ Finsupp.mem_support_iff.mp (hsub hy) hx0
    exact hu (by rw [hx0, hy0, mul_zero, mul_zero, add_zero])

private lemma prevWeightFun_stageConvex {G : Type u} {M : ℕ} (t : unitInterval)
    (x y : MilnorStage G (M + 1))
    (hsub : y.toRealization.1.support ⊆ x.toRealization.1.support) :
    prevWeightFun (stageConvex t x y hsub) =
      (1 - (t : ℝ)) * prevWeightFun x + (t : ℝ) * prevWeightFun y := by
  let : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let : DecidableEq G := Classical.decEq G
  have h1 : prevWeightFun (stageConvex t x y hsub) =
      ∑ u ∈ x.toRealization.1.support,
        if u.1.1 < M then (stageConvex t x y hsub).toRealization.1 u else 0 :=
    Finset.sum_subset (stageConvex_support_subset t x y hsub) fun u _ hu ↦ by
      rw [Finsupp.notMem_support_iff.mp hu, ite_self]
  have hy : prevWeightFun y = ∑ u ∈ x.toRealization.1.support,
      if u.1.1 < M then y.toRealization.1 u else 0 :=
    Finset.sum_subset hsub fun u _ hu ↦ by rw [Finsupp.notMem_support_iff.mp hu, ite_self]
  rw [h1, hy, prevWeightFun, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u.1.1 < M
  · simp [hu, stageConvex_val]
  · simp [hu]

/-- Projection `rUFun : stageU G M → MilnorStage G M` rescaling the first `M` coordinates. -/
private def rUFun {G : Type u} {M : ℕ} (x : stageU G M) : MilnorStage G M :=
  let _ : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let _ : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let _ : DecidableEq G := Classical.decEq G
  let w : ℝ := prevWeightFun x.1
  let hw : 0 < w := x.2
  let f : (Σ _ : Fin M, G) →₀ ℝ :=
    w⁻¹ • Finsupp.comapDomain (fun v : Σ _ : Fin M, G ↦ ⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩)
      x.1.toRealization.1 (Set.injOn_of_injective (inj_castLEVertex G (Nat.le_succ M)))
  have hf_apply (v : Σ _ : Fin M, G) :
      f v = w⁻¹ * x.1.toRealization.1 ⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩ := by
    simp [f, Finsupp.comapDomain_apply]
  have hf_nonneg (v : Σ _ : Fin M, G) : 0 ≤ f v := by
    rw [hf_apply]
    exact mul_nonneg (inv_nonneg.mpr hw.le) (Realization.nonneg _ x.1.toRealization _)
  have hf_sum : f.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum]
    let filt : Finset (Σ _ : Fin (M + 1), G) :=
      x.1.toRealization.1.support.filter fun u ↦ u.1.1 < M
    have hbij : ∑ v ∈ f.support, f v = ∑ u ∈ filt, w⁻¹ * x.1.toRealization.1 u := by
      refine Finset.sum_nbij
        (fun v ↦ (⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩ : Σ _ : Fin (M + 1), G))
        ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finsupp.mem_support_iff, hf_apply] at hv
        refine Finset.mem_filter.mpr
          ⟨Finsupp.mem_support_iff.mpr fun h0 ↦ hv (by rw [h0, mul_zero]), v.1.isLt⟩
      · intro a _ b _ h; exact inj_castLEVertex G (Nat.le_succ M) h
      · intro u hu
        obtain ⟨huS, huM⟩ := Finset.mem_filter.mp hu
        refine ⟨⟨⟨u.1.1, huM⟩, u.2⟩, ?_, by rfl⟩
        rw [Finset.mem_coe, Finsupp.mem_support_iff, hf_apply]
        exact mul_ne_zero (inv_ne_zero hw.ne') (Finsupp.mem_support_iff.mp huS)
      · intro v _; exact hf_apply v
    rw [hbij, ← Finset.mul_sum]
    have hfilt_sum : ∑ u ∈ filt, x.1.toRealization.1 u = w := by rw [Finset.sum_filter]; rfl
    rw [hfilt_sum, inv_mul_cancel₀ hw.ne']
  have hf_inj : ∀ v w', f v ≠ 0 → f w' ≠ 0 → v.1 = w'.1 → v = w' := fun v w' hv hw' hfst ↦ by
    have hv' : (⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩ : Σ _ : Fin (M + 1), G) ∈
        x.1.toRealization.1.support := by
      rw [hf_apply] at hv
      exact Finsupp.mem_support_iff.mpr fun h0 ↦ hv (by rw [h0, mul_zero])
    have hw'' : (⟨Fin.castLE (Nat.le_succ M) w'.1, w'.2⟩ : Σ _ : Fin (M + 1), G) ∈
        x.1.toRealization.1.support := by
      rw [hf_apply] at hw'
      exact Finsupp.mem_support_iff.mpr fun h0 ↦ hw' (by rw [h0, mul_zero])
    have heq := eq_of_mem_indexedJoin (support_mem _ x.1.toRealization) hv' hw''
      (congrArg (Fin.castLE (Nat.le_succ M)) hfst)
    exact Sigma.ext hfst (Sigma.mk.inj heq).2
  mkMilnorStage f hf_nonneg hf_sum hf_inj

private lemma rUFun_val {G : Type u} {M : ℕ} (x : stageU G M) (v : Σ _ : Fin M, G) :
    (rUFun x).toRealization.1 v =
      (prevWeightFun x.1)⁻¹ * x.1.toRealization.1 ⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩ := by
  let : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let : DecidableEq G := Classical.decEq G
  change ((prevWeightFun x.1)⁻¹ • Finsupp.comapDomain _ x.1.toRealization.1 _) v = _
  simp [Finsupp.comapDomain_apply]

private lemma step_rUFun_val {G : Type u} {M : ℕ} (x : stageU G M) (u : Σ _ : Fin (M + 1), G) :
    (milnorStageStep G (Nat.le_succ M) (rUFun x)).toRealization.1 u =
      if u.1.1 < M then (prevWeightFun x.1)⁻¹ * x.1.toRealization.1 u else 0 := by
  let : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let : DecidableEq G := Classical.decEq G
  rw [milnorStageStep_val]
  by_cases hu : u.1.1 < M
  · simp only [hu, ↓reduceIte]
    have hEq : u = ⟨Fin.castLE (Nat.le_succ M) ⟨u.1.1, hu⟩, u.2⟩ := by
      cases u with | mk i a => exact Sigma.ext (Fin.ext rfl) HEq.rfl
    conv_lhs => rw [hEq]
    rw [Finsupp.mapDomain_apply_of_injective (inj_castLEVertex G (Nat.le_succ M))
      (rUFun x).toRealization.1 ⟨⟨u.1.1, hu⟩, u.2⟩, rUFun_val, ← hEq]
  · simp only [hu, ↓reduceIte]
    by_contra hne
    obtain ⟨v, _, hvu⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
    have : v.1.1 = u.1.1 := congrArg (fun p : Σ _ : Fin (M + 1), G ↦ p.1.1) hvu
    exact hu (this ▸ v.1.isLt)

private lemma support_step_rUFun_subset {G : Type u} {M : ℕ} (x : stageU G M) :
    (milnorStageStep G (Nat.le_succ M) (rUFun x)).toRealization.1.support ⊆
      x.1.toRealization.1.support := by
  intro u hu
  rw [Finsupp.mem_support_iff, step_rUFun_val] at hu
  exact Finsupp.mem_support_iff.mpr fun h0 ↦ hu (by rw [h0, mul_zero, ite_self])

private lemma continuous_rUFun (G : Type u) (M : ℕ) :
    Continuous (rUFun (G := G) (M := M)) := by
  let U0 : Set (indexedJoin (fun _ : Fin (M + 1) ↦ G)).Realization :=
    MilnorStage.mk ⁻¹' stageU G M
  have hU0 : IsOpen U0 :=
    (isOpen_stageU G M).preimage (milnorStageHomeomorph G (M + 1)).symm.continuous
  have hprod : Continuous fun p : Unit × U0 ↦ rUFun ⟨⟨p.2.1⟩, p.2.2⟩ := by
    rw [continuous_prod_subtype_iff_faceInclusion_of_isOpen hU0]
    intro τ
    by_cases hne : (faceInclusion _ τ ⁻¹' U0).Nonempty
    · let τ' : Finset (Σ _ : Fin M, G) :=
        τ.1.preimage (fun v ↦ ⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩)
          (inj_castLEVertex G (Nat.le_succ M)).injOn
      have hτ'_face : τ' ∈ indexedJoin (fun _ : Fin M ↦ G) := by
        rw [mem_indexedJoin_iff]
        refine ⟨?_, ?_⟩
        · obtain ⟨y₀, hy₀⟩ := hne
          have hpos : 0 < prevWeightFun (⟨faceInclusion _ τ y₀⟩ : MilnorStage G (M + 1)) := hy₀
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hzero : prevWeightFun (⟨faceInclusion _ τ y₀⟩ : MilnorStage G (M + 1)) = 0 := by
            refine Finset.sum_eq_zero fun u hu ↦ ?_
            by_cases huM : u.1.1 < M
            · exfalso
              have hmem : (⟨⟨u.1.1, huM⟩, u.2⟩ : Σ _ : Fin M, G) ∈ τ' := by
                rw [Finset.mem_preimage]
                have hu_eq : (⟨Fin.castLE (Nat.le_succ M) ⟨u.1.1, huM⟩, u.2⟩ :
                    Σ _ : Fin (M + 1), G) = u := by
                  cases u with | mk i a => exact Sigma.ext (Fin.ext rfl) HEq.rfl
                rw [hu_eq]
                exact StandardSimplex.support_subset y₀ (by simpa [faceInclusion_val] using hu)
              rw [hemp] at hmem
              exact Finset.notMem_empty _ hmem
            · simp only [huM, ↓reduceIte]
          linarith
        · intro v hv w hw hfst
          have hv' := Finset.mem_preimage.mp (Finset.mem_coe.mp hv)
          have hw' := Finset.mem_preimage.mp (Finset.mem_coe.mp hw)
          have hab := eq_of_mem_indexedJoin τ.2 hv' hw' (congrArg (Fin.castLE (Nat.le_succ M)) hfst)
          exact Sigma.ext hfst (Sigma.mk.inj hab).2
      let q : Unit × (faceInclusion _ τ ⁻¹' U0) → StandardSimplex τ' := fun p ↦
        mkStandardSimplex
          (rUFun ⟨⟨faceInclusion _ τ p.2.1⟩, p.2.2⟩).toRealization.1
          (Realization.nonneg _ _) (Realization.sum_eq_one _ _) fun v hv ↦ by
            rw [Finsupp.mem_support_iff, rUFun_val] at hv
            exact Finset.mem_preimage.mpr <| StandardSimplex.support_subset p.2.1 <|
              Finsupp.mem_support_iff.mpr fun h0 ↦ hv (by rw [faceInclusion_val, h0, mul_zero])
      have hq_cont : Continuous q := by
        apply continuous_induced_rng.mpr; apply continuous_pi; intro v
        have hEq : (fun p : Unit × (faceInclusion _ τ ⁻¹' U0) ↦ (q p).1 v) =
            fun p ↦ (prevWeightFun (⟨faceInclusion _ τ p.2.1⟩ : MilnorStage G (M + 1)))⁻¹ *
              p.2.1.1 ⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩ := by
          funext p
          rw [show (q p).1 v =
              (rUFun ⟨⟨faceInclusion _ τ p.2.1⟩, p.2.2⟩).toRealization.1 v from rfl,
            rUFun_val, faceInclusion_val]
        change Continuous fun p : Unit × (faceInclusion _ τ ⁻¹' U0) ↦ (q p).1 v
        rw [hEq]
        have hwcont : Continuous fun p : Unit × (faceInclusion _ τ ⁻¹' U0) ↦
            prevWeightFun (⟨faceInclusion _ τ p.2.1⟩ : MilnorStage G (M + 1)) :=
          (continuous_prevWeightFun G M).comp
            ((milnorStageHomeomorph G (M + 1)).symm.continuous.comp
              ((continuous_faceInclusion _ τ).comp (continuous_subtype_val.comp continuous_snd)))
        have hcoord : Continuous fun p : Unit × (faceInclusion _ τ ⁻¹' U0) ↦
            p.2.1.1 ⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩ :=
          (continuous_standardSimplex_coord τ.1 _).comp (continuous_subtype_val.comp continuous_snd)
        exact (hwcont.inv₀ fun p ↦ (show 0 < prevWeightFun _ from p.2.2).ne').mul hcoord
      exact ((milnorStageHomeomorph G M).symm.continuous.comp
        ((continuous_faceInclusion _ ⟨τ', hτ'_face⟩).comp hq_cont)).congr fun p ↦
          MilnorStage.ext (Subtype.ext (faceInclusion_val _ _ _))
    · exact continuous_iff_continuousAt.mpr fun p ↦ False.elim (hne ⟨p.2.1, p.2.2⟩)
  let g : U0 → Unit × U0 := fun y ↦ ((), y)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hU0_cont : Continuous ((fun p : Unit × U0 ↦ rUFun ⟨⟨p.2.1⟩, p.2.2⟩) ∘ g) :=
    hprod.comp hg
  let h : stageU G M → U0 := fun x ↦ ⟨x.1.toRealization, x.2⟩
  have hh : Continuous h := Continuous.subtype_mk
    ((milnorStageHomeomorph G (M + 1)).continuous.comp continuous_subtype_val) fun x ↦ x.2
  have hcomp : Continuous (((fun p : Unit × U0 ↦ rUFun ⟨⟨p.2.1⟩, p.2.2⟩) ∘ g) ∘ h) :=
    hU0_cont.comp hh
  exact hcomp.congr fun ⟨⟨_⟩, _⟩ ↦ rfl

/-- Shared continuity helper for affine homotopies `stageConvex t x (F x)` on open subsets. -/
private lemma continuous_stageConvex_open {G : Type u} {N : ℕ}
    {W : Set (MilnorStage G N)} (hW : IsOpen W)
    (F : W → MilnorStage G N)
    (hsub : ∀ x : W, (F x).toRealization.1.support ⊆ x.1.toRealization.1.support)
    (hFcoord : ∀ (τ : SetLike.Face (indexedJoin (fun _ : Fin N ↦ G))) (u : Σ _ : Fin N, G),
      Continuous fun y : (faceInclusion _ τ ⁻¹' (MilnorStage.mk ⁻¹' W)) ↦
        (F ⟨⟨faceInclusion _ τ y.1⟩, y.2⟩).toRealization.1 u) :
    Continuous fun p : unitInterval × W ↦ stageConvex p.1 p.2.1 (F p.2) (hsub p.2) := by
  let : DecidableEq (Fin N) := Classical.decEq (Fin N)
  let : DecidableEq G := Classical.decEq G
  let W0 : Set (indexedJoin (fun _ : Fin N ↦ G)).Realization := MilnorStage.mk ⁻¹' W
  have hW0 : IsOpen W0 := hW.preimage (milnorStageHomeomorph G N).symm.continuous
  have hprod : Continuous fun p : unitInterval × W0 ↦
      stageConvex p.1 ⟨p.2.1⟩ (F ⟨⟨p.2.1⟩, p.2.2⟩) (hsub _) := by
    rw [continuous_prod_subtype_iff_faceInclusion_of_isOpen hW0]
    intro τ
    let q : unitInterval × (faceInclusion _ τ ⁻¹' W0) → StandardSimplex τ.1 := fun p ↦
      mkStandardSimplex
        (stageConvex p.1 ⟨faceInclusion _ τ p.2.1⟩
          (F ⟨⟨faceInclusion _ τ p.2.1⟩, p.2.2⟩) (hsub _)).toRealization.1
        (Realization.nonneg _ _) (Realization.sum_eq_one _ _)
        ((stageConvex_support_subset _ _ _ _).trans fun u hu ↦
          StandardSimplex.support_subset p.2.1 (by simpa [faceInclusion_val] using hu))
    have hq_cont : Continuous q := by
      apply continuous_induced_rng.mpr; apply continuous_pi; intro u
      have hEq : (fun p : unitInterval × (faceInclusion _ τ ⁻¹' W0) ↦ (q p).1 u) =
          fun p ↦ (1 - (p.1 : ℝ)) * p.2.1.1 u + (p.1 : ℝ) *
            (F ⟨⟨faceInclusion _ τ p.2.1⟩, p.2.2⟩).toRealization.1 u :=
        funext fun p ↦
          (stageConvex_val p.1 ⟨faceInclusion _ τ p.2.1⟩
            (F ⟨⟨faceInclusion _ τ p.2.1⟩, p.2.2⟩) (hsub _) u).trans (by rw [faceInclusion_val])
      change Continuous fun p : unitInterval × (faceInclusion _ τ ⁻¹' W0) ↦ (q p).1 u
      rw [hEq]
      have hcoord : Continuous fun p : unitInterval × (faceInclusion _ τ ⁻¹' W0) ↦ p.2.1.1 u :=
        (continuous_standardSimplex_coord τ.1 u).comp (continuous_subtype_val.comp continuous_snd)
      have ht : Continuous fun p : unitInterval × (faceInclusion _ τ ⁻¹' W0) ↦ (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ht).mul hcoord).add
        (ht.mul ((hFcoord τ u).comp continuous_snd))
    exact ((milnorStageHomeomorph G N).symm.continuous.comp
      ((continuous_faceInclusion _ τ).comp hq_cont)).congr fun p ↦ by
        apply MilnorStage.ext; apply Subtype.ext; exact faceInclusion_val _ _ _
  exact (hprod.comp (continuous_fst.prodMk
    ((milnorStageHomeomorph G N).continuous.restrictPreimage.comp continuous_snd))).congr
    fun ⟨_, ⟨⟨_⟩, _⟩⟩ ↦ rfl

/-- Linear homotopy equivalence `stageU G M ≃ₕ MilnorStage G M` (`\label{thm:sct-mcv-hequiv}`). -/
def stageUHomotopyEquiv (G : Type u) (M : ℕ) :
    ContinuousMap.HomotopyEquiv ↥(stageU G M) (MilnorStage G M) := by
  let toF : C(stageU G M, MilnorStage G M) := ⟨rUFun, continuous_rUFun G M⟩
  have hstep_mem (y : MilnorStage G M) : milnorStageStep G (Nat.le_succ M) y ∈ stageU G M := by
    change 0 < prevWeightFun _; rw [prevWeightFun_step]; exact zero_lt_one
  let invF : C(MilnorStage G M, stageU G M) :=
    ⟨fun y ↦ ⟨milnorStageStep G (Nat.le_succ M) y, hstep_mem y⟩,
      Continuous.subtype_mk (milnorStageStep G (Nat.le_succ M)).continuous hstep_mem⟩
  have hRight : toF.comp invF = ContinuousMap.id _ := by
    apply ContinuousMap.ext; intro y; apply MilnorStage.ext; apply Subtype.ext; ext v
    have h1 := rUFun_val ⟨milnorStageStep G (Nat.le_succ M) y, by
      change 0 < prevWeightFun _; rw [prevWeightFun_step]; exact zero_lt_one⟩ v
    change (rUFun ⟨milnorStageStep G (Nat.le_succ M) y, _⟩).toRealization.1 v = y.toRealization.1 v
    rw [h1]
    change (prevWeightFun (milnorStageStep G (Nat.le_succ M) y))⁻¹ *
      (milnorStageStep G (Nat.le_succ M) y).toRealization.1
        ⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩ = y.toRealization.1 v
    rw [prevWeightFun_step, inv_one, one_mul, milnorStageStep_val]
    exact Finsupp.mapDomain_apply_of_injective (inj_castLEVertex G (Nat.le_succ M))
      y.toRealization.1 v
  let F : stageU G M → MilnorStage G (M + 1) :=
    fun x ↦ milnorStageStep G (Nat.le_succ M) (rUFun x)
  have hH_cont := continuous_stageConvex_open (isOpen_stageU G M) F support_step_rUFun_subset
    fun τ u ↦ by
      have hEq : (fun y : (faceInclusion _ τ ⁻¹' (MilnorStage.mk ⁻¹' stageU G M)) ↦
          (F ⟨⟨faceInclusion _ τ y.1⟩, y.2⟩).toRealization.1 u) =
          fun y ↦ if u.1.1 < M then
            (prevWeightFun (⟨faceInclusion _ τ y.1⟩ : MilnorStage G (M + 1)))⁻¹ * y.1.1 u
          else 0 := funext fun y ↦ (step_rUFun_val _ u).trans (by rw [faceInclusion_val])
      rw [hEq]
      by_cases hu : u.1.1 < M
      · simp only [hu, ↓reduceIte]
        have hwcont : Continuous fun y : (faceInclusion _ τ ⁻¹' (MilnorStage.mk ⁻¹' stageU G M)) ↦
            prevWeightFun (⟨faceInclusion _ τ y.1⟩ : MilnorStage G (M + 1)) :=
          (continuous_prevWeightFun G M).comp
            ((milnorStageHomeomorph G (M + 1)).symm.continuous.comp
              ((continuous_faceInclusion _ τ).comp continuous_subtype_val))
        have hcoord : Continuous fun y : (faceInclusion _ τ ⁻¹' (MilnorStage.mk ⁻¹' stageU G M)) ↦
            y.1.1 u :=
          (continuous_standardSimplex_coord τ.1 u).comp continuous_subtype_val
        exact (hwcont.inv₀ fun y ↦ (show 0 < prevWeightFun _ from y.2).ne').mul hcoord
      · simp only [hu, ↓reduceIte]; exact continuous_const
  have hmem (p : unitInterval × stageU G M) :
      stageConvex (unitInterval.symm p.1) p.2.1 (F p.2) (support_step_rUFun_subset p.2) ∈
        stageU G M := by
    change 0 < prevWeightFun _
    rw [prevWeightFun_stageConvex, prevWeightFun_step, mul_one]
    have hw : 0 < prevWeightFun p.2.1 := p.2.2
    by_cases ht : (unitInterval.symm p.1 : ℝ) = 0
    · rw [ht]; linarith
    · have htp : 0 < (unitInterval.symm p.1 : ℝ) :=
        lt_of_le_of_ne (unitInterval.symm p.1).2.1 (Ne.symm ht)
      nlinarith [(unitInterval.symm p.1).2.2]
  exact {
    toFun := toF
    invFun := invF
    left_inv := ⟨{
      toFun := fun p ↦ ⟨stageConvex (unitInterval.symm p.1) p.2.1 (F p.2)
          (support_step_rUFun_subset p.2), hmem p⟩
      continuous_toFun := Continuous.subtype_mk
        (hH_cont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
        hmem
      map_zero_left := fun x ↦ Subtype.ext <| MilnorStage.ext <| Subtype.ext <| by
        ext u; rw [stageConvex_val]; simp [F, invF, toF]
      map_one_left := fun x ↦ Subtype.ext <| MilnorStage.ext <| Subtype.ext <| by
        ext u; rw [stageConvex_val]; simp }⟩
    right_inv := hRight ▸ ContinuousMap.Homotopic.refl _ }

/-- Unique `g : G` with vertex `⟨Fin.last M, g⟩` in the support of `x ∈ stageV G M`. -/
private def lastVertexOfV {G : Type u} {M : ℕ} (x : stageV G M) : G :=
  (existsUnique_lastVertex x.1 x.2).choose

private lemma lastVertexOfV_mem {G : Type u} {M : ℕ} (x : stageV G M) :
    (⟨Fin.last M, lastVertexOfV x⟩ : Σ _ : Fin (M + 1), G) ∈ x.1.toRealization.1.support :=
  (existsUnique_lastVertex x.1 x.2).choose_spec.1

private lemma lastVertexOfV_eq {G : Type u} {M : ℕ} (x : stageV G M) (g : G)
    (hg : (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) ∈ x.1.toRealization.1.support) :
    lastVertexOfV x = g :=
  ((existsUnique_lastVertex x.1 x.2).choose_spec.2 g hg).symm

/-- On any closed simplex `τ`, `lastVertexOfV` is constant on the trace of `stageV G M`. -/
private lemma lastVertexOfV_const_on_face {G : Type u} {M : ℕ}
    (τ : SetLike.Face (indexedJoin (fun _ : Fin (M + 1) ↦ G)))
    {y₁ y₂ : StandardSimplex τ.1}
    (hy₁ : (⟨faceInclusion _ τ y₁⟩ : MilnorStage G (M + 1)) ∈ stageV G M)
    (hy₂ : (⟨faceInclusion _ τ y₂⟩ : MilnorStage G (M + 1)) ∈ stageV G M) :
    lastVertexOfV ⟨⟨faceInclusion _ τ y₁⟩, hy₁⟩ = lastVertexOfV ⟨⟨faceInclusion _ τ y₂⟩, hy₂⟩ := by
  let : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let : DecidableEq G := Classical.decEq G
  have h1 : (⟨Fin.last M, lastVertexOfV ⟨⟨faceInclusion _ τ y₁⟩, hy₁⟩⟩ :
      Σ _ : Fin (M + 1), G) ∈ τ.1 :=
    StandardSimplex.support_subset y₁
      (by simpa [faceInclusion_val] using lastVertexOfV_mem ⟨_, hy₁⟩)
  have h2 : (⟨Fin.last M, lastVertexOfV ⟨⟨faceInclusion _ τ y₂⟩, hy₂⟩⟩ :
      Σ _ : Fin (M + 1), G) ∈ τ.1 :=
    StandardSimplex.support_subset y₂
      (by simpa [faceInclusion_val] using lastVertexOfV_mem ⟨_, hy₂⟩)
  have heq := eq_of_mem_indexedJoin τ.2 h1 h2 rfl
  exact eq_of_heq (Sigma.mk.inj heq).2

/-- Linear homotopy equivalence `stageV G M ≃ₕ Σ _ : G, PUnit.{u + 1}`
(`\label{thm:sct-mcv-hequiv}`). -/
def stageVHomotopyEquiv (G : Type u) (M : ℕ) :
    ContinuousMap.HomotopyEquiv ↥(stageV G M) (Σ _ : G, PUnit.{u + 1}) := by
  let V0 : Set (indexedJoin (fun _ : Fin (M + 1) ↦ G)).Realization :=
    MilnorStage.mk ⁻¹' stageV G M
  have hV0 : IsOpen V0 :=
    (isOpen_stageV G M).preimage (milnorStageHomeomorph G (M + 1)).symm.continuous
  have hToCont : Continuous fun x : stageV G M ↦
      (⟨lastVertexOfV x, PUnit.unit⟩ : Σ _ : G, PUnit.{u + 1}) := by
    have hprod : Continuous fun p : Unit × V0 ↦
        (⟨lastVertexOfV ⟨⟨p.2.1⟩, p.2.2⟩, PUnit.unit⟩ : Σ _ : G, PUnit.{u + 1}) := by
      rw [continuous_prod_subtype_iff_faceInclusion_of_isOpen hV0]
      intro τ
      by_cases hne : (faceInclusion _ τ ⁻¹' V0).Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        refine (continuous_const (y := (⟨lastVertexOfV ⟨⟨faceInclusion _ τ y₀⟩, hy₀⟩,
          PUnit.unit⟩ : Σ _ : G, PUnit.{u + 1}))).congr fun p ↦ ?_
        change (⟨lastVertexOfV ⟨⟨faceInclusion _ τ y₀⟩, hy₀⟩, PUnit.unit⟩ :
          Σ _ : G, PUnit.{u + 1}) = ⟨lastVertexOfV ⟨⟨faceInclusion _ τ p.2.1⟩, p.2.2⟩, PUnit.unit⟩
        rw [lastVertexOfV_const_on_face τ hy₀ p.2.2]
      · exact continuous_iff_continuousAt.mpr fun p ↦ False.elim (hne ⟨p.2.1, p.2.2⟩)
    exact ((hprod.comp ((continuous_const (y := (PUnit.unit : Unit))).prodMk
      continuous_id)).comp
      ((milnorStageHomeomorph G (M + 1)).continuous.restrictPreimage)).congr fun ⟨⟨_⟩, _⟩ ↦ rfl
  let toF : C(stageV G M, Σ _ : G, PUnit.{u + 1}) :=
    ⟨fun x ↦ ⟨lastVertexOfV x, PUnit.unit⟩, hToCont⟩
  let invF : C(Σ _ : G, PUnit.{u + 1}, stageV G M) :=
    ⟨fun p ↦ ⟨stageVertex G (Fin.last M) p.1, by
        change prevWeightFun _ < 1; rw [prevWeightFun_lastVertex]; exact zero_lt_one⟩,
      continuous_sigma fun g ↦ continuous_const (y := (⟨stageVertex G (Fin.last M) g, by
        change prevWeightFun _ < 1; rw [prevWeightFun_lastVertex]; exact zero_lt_one⟩ :
          stageV G M))⟩
  have hRight : toF.comp invF = ContinuousMap.id _ := by
    apply ContinuousMap.ext; rintro ⟨g, ⟨⟩⟩
    have hg : lastVertexOfV ⟨stageVertex G (Fin.last M) g, by
        change prevWeightFun _ < 1; rw [prevWeightFun_lastVertex]; exact zero_lt_one⟩ = g :=
      lastVertexOfV_eq _ g (by rw [Finsupp.mem_support_iff, stageVertex_val]; simp)
    exact Sigma.ext hg HEq.rfl
  let F : stageV G M → MilnorStage G (M + 1) :=
    fun x ↦ stageVertex G (Fin.last M) (lastVertexOfV x)
  have hFsub (x : stageV G M) : (F x).toRealization.1.support ⊆ x.1.toRealization.1.support := by
    intro u hu
    rw [stageVertex_val] at hu
    have hueq : u = ⟨Fin.last M, lastVertexOfV x⟩ :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    exact hueq ▸ lastVertexOfV_mem x
  have hH_cont := continuous_stageConvex_open (isOpen_stageV G M) F hFsub fun τ u ↦ by
    by_cases hne : (faceInclusion _ τ ⁻¹' V0).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      refine (continuous_const (y := Finsupp.single
          (⟨Fin.last M, lastVertexOfV ⟨⟨faceInclusion _ τ y₀⟩, hy₀⟩⟩ :
            Σ _ : Fin (M + 1), G) (1 : ℝ) u)).congr fun y ↦ ?_
      change Finsupp.single (⟨Fin.last M, lastVertexOfV ⟨⟨faceInclusion _ τ y₀⟩, hy₀⟩⟩ :
          Σ _ : Fin (M + 1), G) 1 u = (F ⟨⟨faceInclusion _ τ y.1⟩, y.2⟩).toRealization.1 u
      rw [stageVertex_val, lastVertexOfV_const_on_face τ hy₀ y.2]
    · exact continuous_iff_continuousAt.mpr fun y ↦ False.elim (hne ⟨y.1, y.2⟩)
  have hmem (p : unitInterval × stageV G M) :
      stageConvex (unitInterval.symm p.1) p.2.1 (F p.2) (hFsub p.2) ∈ stageV G M := by
    change prevWeightFun _ < 1
    rw [prevWeightFun_stageConvex, prevWeightFun_lastVertex, mul_zero, add_zero]
    have hlt : prevWeightFun p.2.1 < 1 := p.2.2
    nlinarith [prevWeightFun_nonneg p.2.1, hlt, (unitInterval.symm p.1).2.1,
      (unitInterval.symm p.1).2.2]
  exact {
    toFun := toF
    invFun := invF
    left_inv := ⟨{
      toFun := fun p ↦ ⟨stageConvex (unitInterval.symm p.1) p.2.1 (F p.2) (hFsub p.2), hmem p⟩
      continuous_toFun := Continuous.subtype_mk
        (hH_cont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
        hmem
      map_zero_left := fun x ↦ Subtype.ext <| MilnorStage.ext <| Subtype.ext <| by
        ext u; rw [stageConvex_val]; simp [F, invF, toF]
      map_one_left := fun x ↦ Subtype.ext <| MilnorStage.ext <| Subtype.ext <| by
        ext u; rw [stageConvex_val]; simp }⟩
    right_inv := hRight ▸ ContinuousMap.Homotopic.refl _ }

/-- Midpoint map `(g, y) ↦ (1/2) • step(y) + (1/2) • vertex(M, g)` into `stageU ∩ stageV`. -/
private def midUVFun {G : Type u} {M : ℕ} (g : G) (y : MilnorStage G M) :
    ↥(stageU G M ∩ stageV G M) :=
  let _ : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let _ : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let _ : DecidableEq G := Classical.decEq G
  let f : (Σ _ : Fin (M + 1), G) →₀ ℝ :=
    ((2 : ℝ)⁻¹) • (milnorStageStep G (Nat.le_succ M) y).toRealization.1 +
      ((2 : ℝ)⁻¹) • Finsupp.single (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) 1
  have hnonneg : ∀ u, 0 ≤ f u := fun u ↦ by
    refine add_nonneg (mul_nonneg (by positivity) (Realization.nonneg _ _ u))
      (mul_nonneg (by positivity) ?_)
    by_cases h : (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) = u
    · rw [Finsupp.single_apply]; simp [h]
    · rw [Finsupp.single_apply]; simp [h]
  have hsum : f.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum, Realization.sum_eq_one]
    rw [Finsupp.sum_single_index (by simp)]
    norm_num
  have hinj : ∀ u v, f u ≠ 0 → f v ≠ 0 → u.1 = v.1 → u = v := fun u v hu hv hfst ↦ by
    have hsu := Finset.mem_union.mp (Finsupp.support_add (Finsupp.mem_support_iff.mpr hu))
    have hsv := Finset.mem_union.mp (Finsupp.support_add (Finsupp.mem_support_iff.mpr hv))
    rcases hsu with hu1 | hu2 <;> rcases hsv with hv1 | hv2
    · exact eq_of_mem_indexedJoin (support_mem _ _) (Finsupp.support_smul hu1)
        (Finsupp.support_smul hv1) hfst
    · exfalso
      have hu1' := Finsupp.support_smul hu1
      rw [milnorStageStep_val] at hu1'
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu1')
      have hv2' : v = ⟨Fin.last M, g⟩ :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hv2))
      have : w.1.1 = M := by
        have := congrArg Fin.val hfst; rw [hv2'] at this; simpa [Fin.last] using this
      omega
    · exfalso
      have hv1' := Finsupp.support_smul hv1
      rw [milnorStageStep_val] at hv1'
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv1')
      have hu2' : u = ⟨Fin.last M, g⟩ :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hu2))
      have : M = w.1.1 := by
        have := congrArg Fin.val hfst; rw [hu2'] at this; simpa [Fin.last] using this
      omega
    · have hu2' : u = ⟨Fin.last M, g⟩ :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hu2))
      have hv2' : v = ⟨Fin.last M, g⟩ :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hv2))
      rw [hu2', hv2']
  let pt : MilnorStage G (M + 1) := mkMilnorStage f hnonneg hsum hinj
  have hpw : prevWeightFun pt = (2 : ℝ)⁻¹ := by
    have hsub : f.support ⊆ insert ⟨Fin.last M, g⟩
        (milnorStageStep G (Nat.le_succ M) y).toRealization.1.support := fun u hu ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_add hu) with h1 | h2
      · exact Finset.mem_insert_of_mem (Finsupp.support_smul h1)
      · have h2' : u = ⟨Fin.last M, g⟩ :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul h2))
        exact h2' ▸ Finset.mem_insert_self _ _
    have h1 : prevWeightFun pt = ∑ u ∈ insert ⟨Fin.last M, g⟩
        (milnorStageStep G (Nat.le_succ M) y).toRealization.1.support,
        if u.1.1 < M then f u else 0 :=
      Finset.sum_subset hsub fun u _ hu ↦ by rw [Finsupp.notMem_support_iff.mp hu, ite_self]
    rw [h1]
    have hnotmem : (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) ∉
        (milnorStageStep G (Nat.le_succ M) y).toRealization.1.support := by
      intro hmem; rw [milnorStageStep_val] at hmem
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
      have : w.1.1 = M := congrArg (fun p : Σ _ : Fin (M + 1), G ↦ p.1.1) hw
      omega
    rw [Finset.sum_insert hnotmem]
    rw [show (if (Fin.last M : Fin (M + 1)).1 < M then f ⟨Fin.last M, g⟩ else 0) = 0 by simp,
      zero_add]
    have h2 : ∑ u ∈ (milnorStageStep G (Nat.le_succ M) y).toRealization.1.support,
        (if u.1.1 < M then f u else 0) =
        (2 : ℝ)⁻¹ * prevWeightFun (milnorStageStep G (Nat.le_succ M) y) := by
      rw [prevWeightFun, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u.1.1 < M
      · have hne : (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) ≠ u := fun h ↦ by
          have : M = u.1.1 := congrArg (fun v : Σ _ : Fin (M + 1), G ↦ v.1.1) h
          omega
        simp [hu, f, hne]
      · simp [hu]
    rw [h2, prevWeightFun_step, mul_one]
  ⟨pt,
    by change 0 < prevWeightFun pt; rw [hpw]; norm_num,
    by change prevWeightFun pt < 1; rw [hpw]; norm_num⟩

private lemma midUVFun_val {G : Type u} {M : ℕ} (g : G) (y : MilnorStage G M)
    (u : Σ _ : Fin (M + 1), G) :
    (midUVFun g y).1.toRealization.1 u =
      (2 : ℝ)⁻¹ * (milnorStageStep G (Nat.le_succ M) y).toRealization.1 u +
        (2 : ℝ)⁻¹ * Finsupp.single (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) 1 u := rfl

private lemma prevWeightFun_midUVFun {G : Type u} {M : ℕ} (g : G) (y : MilnorStage G M) :
    prevWeightFun (midUVFun g y).1 = (2 : ℝ)⁻¹ := by
  let : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let : DecidableEq G := Classical.decEq G
  have hsub : (midUVFun g y).1.toRealization.1.support ⊆ insert ⟨Fin.last M, g⟩
      (milnorStageStep G (Nat.le_succ M) y).toRealization.1.support := fun u hu ↦ by
    rw [Finsupp.mem_support_iff, midUVFun_val] at hu
    by_cases h1 : u = ⟨Fin.last M, g⟩
    · exact h1 ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr fun h0 ↦ hu ?_)
      have hne : (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) ≠ u := Ne.symm h1
      simp [h0, hne]
  have h1 : prevWeightFun (midUVFun g y).1 = ∑ u ∈ insert ⟨Fin.last M, g⟩
      (milnorStageStep G (Nat.le_succ M) y).toRealization.1.support,
      if u.1.1 < M then (midUVFun g y).1.toRealization.1 u else 0 :=
    Finset.sum_subset hsub fun u _ hu ↦ by rw [Finsupp.notMem_support_iff.mp hu, ite_self]
  rw [h1]
  have hnotmem : (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) ∉
      (milnorStageStep G (Nat.le_succ M) y).toRealization.1.support := by
    intro hmem; rw [milnorStageStep_val] at hmem
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    have : w.1.1 = M := congrArg (fun p : Σ _ : Fin (M + 1), G ↦ p.1.1) hw
    omega
  rw [Finset.sum_insert hnotmem]
  rw [show (if (Fin.last M : Fin (M + 1)).1 < M then _ else (0 : ℝ)) = 0 by simp, zero_add]
  have h2 : ∑ u ∈ (milnorStageStep G (Nat.le_succ M) y).toRealization.1.support,
      (if u.1.1 < M then (midUVFun g y).1.toRealization.1 u else 0) =
      (2 : ℝ)⁻¹ * prevWeightFun (milnorStageStep G (Nat.le_succ M) y) := by
    rw [prevWeightFun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u.1.1 < M
    · have hne : (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) ≠ u := fun h ↦ by
        have : M = u.1.1 := congrArg (fun v : Σ _ : Fin (M + 1), G ↦ v.1.1) h
        omega
      simp [hu, midUVFun_val, hne]
    · simp [hu]
  rw [h2, prevWeightFun_step, mul_one]

/-- Linear homotopy equivalence `stageU G M ∩ stageV G M ≃ₕ Σ _ : G, MilnorStage G M`
(`\label{thm:sct-mcv-hequiv}`). -/
def stageUVHomotopyEquiv (G : Type u) (M : ℕ) :
    ContinuousMap.HomotopyEquiv ↥(stageU G M ∩ stageV G M) (Σ _ : G, MilnorStage G M) := by
  let _ : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let _ : DecidableEq (Fin (M + 1)) := Classical.decEq (Fin (M + 1))
  let _ : DecidableEq G := Classical.decEq G
  let UV0 : Set (indexedJoin (fun _ : Fin (M + 1) ↦ G)).Realization :=
    MilnorStage.mk ⁻¹' (stageU G M ∩ stageV G M)
  have hUV0 : IsOpen UV0 := ((isOpen_stageU G M).inter (isOpen_stageV G M)).preimage
    (milnorStageHomeomorph G (M + 1)).symm.continuous
  have hToCont : Continuous fun x : ↥(stageU G M ∩ stageV G M) ↦
      (⟨lastVertexOfV ⟨x.1, x.2.2⟩, rUFun ⟨x.1, x.2.1⟩⟩ : Σ _ : G, MilnorStage G M) := by
    have hprod : Continuous fun p : Unit × UV0 ↦
        (⟨lastVertexOfV ⟨⟨p.2.1⟩, p.2.2.2⟩, rUFun ⟨⟨p.2.1⟩, p.2.2.1⟩⟩ :
          Σ _ : G, MilnorStage G M) := by
      rw [continuous_prod_subtype_iff_faceInclusion_of_isOpen hUV0]
      intro τ
      by_cases hne : (faceInclusion _ τ ⁻¹' UV0).Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        let g₀ : G := lastVertexOfV ⟨⟨faceInclusion _ τ y₀⟩, hy₀.2⟩
        have hcomp : Continuous fun p : Unit × (faceInclusion _ τ ⁻¹' UV0) ↦
            (⟨g₀, rUFun ⟨⟨faceInclusion _ τ p.2.1⟩, p.2.2.1⟩⟩ : Σ _ : G, MilnorStage G M) :=
          continuous_sigmaMk.comp <| (continuous_rUFun G M).comp <| Continuous.subtype_mk
            ((milnorStageHomeomorph G (M + 1)).symm.continuous.comp
              ((continuous_faceInclusion _ τ).comp (continuous_subtype_val.comp continuous_snd))) _
        refine hcomp.congr fun p ↦ ?_
        have hg : g₀ = lastVertexOfV ⟨⟨faceInclusion _ τ p.2.1⟩, p.2.2.2⟩ :=
          lastVertexOfV_const_on_face τ hy₀.2 p.2.2.2
        exact Sigma.ext hg HEq.rfl
      · exact continuous_iff_continuousAt.mpr fun p ↦ False.elim (hne ⟨p.2.1, p.2.2⟩)
    exact ((hprod.comp ((continuous_const (y := (PUnit.unit : Unit))).prodMk
      continuous_id)).comp
      ((milnorStageHomeomorph G (M + 1)).continuous.restrictPreimage)).congr fun ⟨⟨_⟩, _⟩ ↦ rfl
  let toF : C(↥(stageU G M ∩ stageV G M), Σ _ : G, MilnorStage G M) :=
    ⟨fun x ↦ ⟨lastVertexOfV ⟨x.1, x.2.2⟩, rUFun ⟨x.1, x.2.1⟩⟩, hToCont⟩
  have hMidCont (g : G) : Continuous fun y : MilnorStage G M ↦ (midUVFun g y).1 := by
    have hcomp : Continuous fun y : (indexedJoin (fun _ : Fin M ↦ G)).Realization ↦
        (midUVFun g ⟨y⟩).1 := by
      rw [continuous_iff_faceInclusion]
      intro τ
      let τ' : Finset (Σ _ : Fin (M + 1), G) :=
        insert ⟨Fin.last M, g⟩ (τ.1.image fun v ↦ ⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩)
      have hτ'_face : τ' ∈ indexedJoin (fun _ : Fin (M + 1) ↦ G) := by
        rw [mem_indexedJoin_iff]
        refine ⟨⟨⟨Fin.last M, g⟩, Finset.mem_insert_self _ _⟩, fun u hu v hv hfst ↦ ?_⟩
        simp only [Finset.mem_coe, τ', Finset.mem_insert, Finset.mem_image] at hu hv
        rcases hu with rfl | ⟨a, ha, rfl⟩ <;> rcases hv with rfl | ⟨b, hb, rfl⟩
        · rfl
        · exfalso; have : M = b.1.1 := congrArg Fin.val hfst; omega
        · exfalso; have : a.1.1 = M := congrArg Fin.val hfst; omega
        · have hfst' : a.1 = b.1 := Fin.ext (by simpa using congrArg Fin.val hfst)
          have hab := eq_of_mem_indexedJoin τ.2 ha hb hfst'
          rw [hab]
      let q : StandardSimplex τ.1 → StandardSimplex τ' := fun y ↦
        mkStandardSimplex
          (midUVFun g ⟨faceInclusion _ τ y⟩).1.toRealization.1
          (Realization.nonneg _ _) (Realization.sum_eq_one _ _) fun u hu ↦ by
            rw [Finsupp.mem_support_iff, midUVFun_val] at hu
            by_cases h1 : u = ⟨Fin.last M, g⟩
            · exact h1 ▸ Finset.mem_insert_self _ _
            · have hne : (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) ≠ u := Ne.symm h1
              have hu1 : u ∈ (milnorStageStep G (Nat.le_succ M)
                  ⟨faceInclusion _ τ y⟩).toRealization.1.support :=
                Finsupp.mem_support_iff.mpr fun h0 ↦ hu (by simp [h0, hne])
              rw [milnorStageStep_val] at hu1
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu1)
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨w, StandardSimplex.support_subset y (by simpa [faceInclusion_val] using hw), rfl⟩)
      have hq_cont : Continuous q := by
        apply continuous_induced_rng.mpr; apply continuous_pi; intro u
        have hEq : (fun y : StandardSimplex τ.1 ↦ (q y).1 u) =
            fun y ↦ (2 : ℝ)⁻¹ * (if hu : u.1.1 < M then y.1 ⟨⟨u.1.1, hu⟩, u.2⟩ else 0) +
              (2 : ℝ)⁻¹ * Finsupp.single (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) 1 u := by
          funext y
          rw [show (q y).1 u = (midUVFun g ⟨faceInclusion _ τ y⟩).1.toRealization.1 u from rfl,
            midUVFun_val]
          congr 2; rw [milnorStageStep_val]
          by_cases hu : u.1.1 < M
          · simp only [hu, ↓reduceDIte]
            have hEq' : u = ⟨Fin.castLE (Nat.le_succ M) ⟨u.1.1, hu⟩, u.2⟩ := by
              cases u with | mk i a => exact Sigma.ext (Fin.ext rfl) HEq.rfl
            conv_lhs => rw [hEq']
            rw [Finsupp.mapDomain_apply_of_injective (inj_castLEVertex G (Nat.le_succ M))
              (faceInclusion _ τ y).1 ⟨⟨u.1.1, hu⟩, u.2⟩, faceInclusion_val]
          · simp only [hu, ↓reduceDIte]
            by_contra hne
            obtain ⟨w, _, hwu⟩ := Finset.mem_image.mp
              (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
            have : w.1.1 = u.1.1 := congrArg (fun p : Σ _ : Fin (M + 1), G ↦ p.1.1) hwu
            omega
        change Continuous fun y : StandardSimplex τ.1 ↦ (q y).1 u
        rw [hEq]
        refine (continuous_const.mul ?_).add continuous_const
        by_cases hu : u.1.1 < M
        · simp only [hu, ↓reduceDIte]
          exact continuous_standardSimplex_coord τ.1 ⟨⟨u.1.1, hu⟩, u.2⟩
        · simp only [hu, ↓reduceDIte]; exact continuous_const
      exact ((milnorStageHomeomorph G (M + 1)).symm.continuous.comp
        ((continuous_faceInclusion _ ⟨τ', hτ'_face⟩).comp hq_cont)).congr fun y ↦ by
          apply MilnorStage.ext; apply Subtype.ext; exact faceInclusion_val _ _ _
    exact (hcomp.comp (milnorStageHomeomorph G M).continuous).congr fun ⟨_⟩ ↦ rfl
  let invF : C(Σ _ : G, MilnorStage G M, ↥(stageU G M ∩ stageV G M)) :=
    ⟨fun p ↦ midUVFun p.1 p.2, continuous_sigma fun g ↦ (hMidCont g).subtype_mk _⟩
  have hRight : toF.comp invF = ContinuousMap.id _ := by
    apply ContinuousMap.ext; rintro ⟨g, y⟩
    have hg : lastVertexOfV ⟨(midUVFun g y).1, (midUVFun g y).2.2⟩ = g := by
      refine lastVertexOfV_eq _ g ?_
      rw [Finsupp.mem_support_iff, midUVFun_val]
      have h0 : (milnorStageStep G (Nat.le_succ M) y).toRealization.1 ⟨Fin.last M, g⟩ = 0 := by
        by_contra hne
        have hmem := Finsupp.mem_support_iff.mpr hne
        rw [milnorStageStep_val] at hmem
        obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
        have : w.1.1 = M := congrArg (fun p : Σ _ : Fin (M + 1), G ↦ p.1.1) hw
        omega
      rw [h0]; simp
    have hy : rUFun ⟨(midUVFun g y).1, (midUVFun g y).2.1⟩ = y := by
      apply MilnorStage.ext; apply Subtype.ext; ext v
      rw [rUFun_val]
      change (prevWeightFun (midUVFun g y).1)⁻¹ *
        (midUVFun g y).1.toRealization.1 ⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩ = y.toRealization.1 v
      rw [prevWeightFun_midUVFun, midUVFun_val]
      have hne : (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) ≠
          ⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩ := fun h ↦ by
        have : M = v.1.1 := congrArg (fun w : Σ _ : Fin (M + 1), G ↦ w.1.1) h
        omega
      rw [Finsupp.single_apply, show (if (⟨Fin.last M, g⟩ : Σ _ : Fin (M + 1), G) =
          ⟨Fin.castLE (Nat.le_succ M) v.1, v.2⟩ then (1 : ℝ) else 0) = 0 by simp [hne],
        mul_zero, add_zero, milnorStageStep_val,
        Finsupp.mapDomain_apply_of_injective (inj_castLEVertex G (Nat.le_succ M))]
      ring
    exact Sigma.ext hg (heq_of_eq hy)
  let F : ↥(stageU G M ∩ stageV G M) → MilnorStage G (M + 1) := fun x ↦ (invF (toF x)).1
  have hFsub (x : ↥(stageU G M ∩ stageV G M)) :
      (F x).toRealization.1.support ⊆ x.1.toRealization.1.support := fun u hu ↦ by
    rw [Finsupp.mem_support_iff] at hu
    change (midUVFun (lastVertexOfV ⟨x.1, x.2.2⟩) (rUFun ⟨x.1, x.2.1⟩)).1.toRealization.1 u ≠ 0
      at hu
    rw [midUVFun_val] at hu
    by_cases h1 : u = ⟨Fin.last M, lastVertexOfV ⟨x.1, x.2.2⟩⟩
    · exact h1 ▸ lastVertexOfV_mem ⟨x.1, x.2.2⟩
    · have hne : (⟨Fin.last M, lastVertexOfV ⟨x.1, x.2.2⟩⟩ : Σ _ : Fin (M + 1), G) ≠ u :=
        Ne.symm h1
      exact support_step_rUFun_subset ⟨x.1, x.2.1⟩ <| Finsupp.mem_support_iff.mpr fun h0 ↦
        hu (by simp [h0, hne])
  have hH_cont := continuous_stageConvex_open
    ((isOpen_stageU G M).inter (isOpen_stageV G M)) F hFsub
    fun τ u ↦ by
      by_cases hne : (faceInclusion _ τ ⁻¹' UV0).Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        let g₀ : G := lastVertexOfV ⟨⟨faceInclusion _ τ y₀⟩, hy₀.2⟩
        have hEq : (fun y : (faceInclusion _ τ ⁻¹' UV0) ↦
            (F ⟨⟨faceInclusion _ τ y.1⟩, y.2⟩).toRealization.1 u) =
            fun y ↦ (2 : ℝ)⁻¹ * (if u.1.1 < M then
                (prevWeightFun (⟨faceInclusion _ τ y.1⟩ : MilnorStage G (M + 1)))⁻¹ * y.1.1 u
              else 0) +
              (2 : ℝ)⁻¹ * Finsupp.single (⟨Fin.last M, g₀⟩ : Σ _ : Fin (M + 1), G) 1 u := by
          funext y
          change (midUVFun (lastVertexOfV ⟨⟨faceInclusion _ τ y.1⟩, y.2.2⟩)
            (rUFun ⟨⟨faceInclusion _ τ y.1⟩, y.2.1⟩)).1.toRealization.1 u = _
          rw [midUVFun_val, step_rUFun_val, faceInclusion_val,
            ← lastVertexOfV_const_on_face τ hy₀.2 y.2.2]
        rw [hEq]
        refine (continuous_const.mul ?_).add continuous_const
        by_cases hu : u.1.1 < M
        · simp only [hu, ↓reduceIte]
          have hwcont : Continuous fun y : (faceInclusion _ τ ⁻¹' UV0) ↦
              prevWeightFun (⟨faceInclusion _ τ y.1⟩ : MilnorStage G (M + 1)) :=
            (continuous_prevWeightFun G M).comp
              ((milnorStageHomeomorph G (M + 1)).symm.continuous.comp
                ((continuous_faceInclusion _ τ).comp continuous_subtype_val))
          have hcoord : Continuous fun y : (faceInclusion _ τ ⁻¹' UV0) ↦ y.1.1 u :=
            (continuous_standardSimplex_coord τ.1 u).comp continuous_subtype_val
          exact (hwcont.inv₀ fun y ↦ (show 0 < prevWeightFun _ from y.2.1).ne').mul hcoord
        · simp only [hu, ↓reduceIte]; exact continuous_const
      · exact continuous_iff_continuousAt.mpr fun y ↦ False.elim (hne ⟨y.1, y.2⟩)
  have hmem (p : unitInterval × ↥(stageU G M ∩ stageV G M)) :
      stageConvex (unitInterval.symm p.1) p.2.1 (F p.2) (hFsub p.2) ∈ stageU G M ∩ stageV G M := by
    have hm : prevWeightFun (F p.2) = (2 : ℝ)⁻¹ := prevWeightFun_midUVFun _ _
    have hgt : 0 < prevWeightFun p.2.1 := p.2.2.1
    have hlt : prevWeightFun p.2.1 < 1 := p.2.2.2
    have ht0 : 0 ≤ (unitInterval.symm p.1 : ℝ) := (unitInterval.symm p.1).2.1
    have ht1 : (unitInterval.symm p.1 : ℝ) ≤ 1 := (unitInterval.symm p.1).2.2
    constructor
    · change 0 < prevWeightFun _
      rw [prevWeightFun_stageConvex, hm]
      by_cases ht : (unitInterval.symm p.1 : ℝ) = 0
      · rw [ht]; linarith
      · have htp : 0 < (unitInterval.symm p.1 : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
        nlinarith
    · change prevWeightFun _ < 1
      rw [prevWeightFun_stageConvex, hm]
      by_cases ht : (unitInterval.symm p.1 : ℝ) = 0
      · rw [ht]; linarith
      · have htp : 0 < (unitInterval.symm p.1 : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
        nlinarith
  exact {
    toFun := toF
    invFun := invF
    left_inv := ⟨{
      toFun := fun p ↦ ⟨stageConvex (unitInterval.symm p.1) p.2.1 (F p.2) (hFsub p.2), hmem p⟩
      continuous_toFun := Continuous.subtype_mk
        (hH_cont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
        hmem
      map_zero_left := fun x ↦ Subtype.ext <| MilnorStage.ext <| Subtype.ext <| by
        ext u; rw [stageConvex_val]; simp [F, invF, toF]
      map_one_left := fun x ↦ Subtype.ext <| MilnorStage.ext <| Subtype.ext <| by
        ext u; rw [stageConvex_val]; simp }⟩
    right_inv := hRight ▸ ContinuousMap.Homotopic.refl _ }

/-- `stageUHomotopyEquiv.toFun` restricted to `stageU ∩ stageV` equals
`Sigma.snd ∘ stageUVHomotopyEquiv.toFun` (`\label{thm:sct-mcv-hequiv}`). -/
theorem stageUHomotopyEquiv_comp_incl (G : Type u) (M : ℕ) :
    (stageUHomotopyEquiv G M).toFun.comp
        (ContinuousMap.inclusion (Set.inter_subset_left (s := stageU G M) (t := stageV G M))) =
      (⟨Sigma.snd, continuous_sigma fun _ ↦ continuous_id⟩ :
        C(Σ _ : G, MilnorStage G M, MilnorStage G M)).comp (stageUVHomotopyEquiv G M).toFun :=
  ContinuousMap.ext fun _ ↦ rfl

/-- `stageVHomotopyEquiv.toFun` restricted to `stageU ∩ stageV` equals fiber collapse composed with
`stageUVHomotopyEquiv.toFun` (`\label{thm:sct-mcv-hequiv}`). -/
theorem stageVHomotopyEquiv_comp_incl (G : Type u) (M : ℕ) :
    (stageVHomotopyEquiv G M).toFun.comp
        (ContinuousMap.inclusion (Set.inter_subset_right (s := stageU G M) (t := stageV G M))) =
      (⟨fun p ↦ ⟨p.1, PUnit.unit⟩, continuous_sigma fun g ↦
          continuous_const (y := (⟨g, PUnit.unit⟩ : Σ _ : G, PUnit.{u + 1}))⟩ :
        C(Σ _ : G, MilnorStage G M, Σ _ : G, PUnit.{u + 1})).comp
        (stageUVHomotopyEquiv G M).toFun :=
  ContinuousMap.ext fun _ ↦ rfl

end OpenCover

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `MilnorStageCover` (`\label{prop:sct-mcv-ground}`). -/
theorem ground_and_sharpness_milnorStageCover :
    IsClosedEmbedding (milnorStageIncl ℤˣ 2) ∧
    IsQuotientCoveringMap (classifyingStageProj ℤˣ 2) ℤˣ ∧
    stageU ℤˣ 1 ∪ stageV ℤˣ 1 = univ :=
  ⟨isClosedEmbedding_milnorStageIncl ℤˣ 2,
    isQuotientCoveringMap_classifyingStageProj ℤˣ 2,
    stageU_union_stageV ℤˣ 1⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCover
