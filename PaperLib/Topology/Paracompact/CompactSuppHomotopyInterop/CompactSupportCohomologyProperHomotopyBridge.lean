module

public import PaperLib.AlgebraicTopology.Homotopy.ClassicalHomotopyCat
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.Topology.Homotopy.Proper

import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Cohomology.Basic
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Relative
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.Topology.Category.TopPair
import TauCeti.Topology.Homotopy.Contractible
import TauCeti.Topology.Sets.Compacts

/-!
# Proper Homotopy Invariance and Compact-Space Naturality for Compact-Support Cohomology

This module bridges proper homotopy theory (`TauCeti.Topology.Homotopy.Proper`), the classical
homotopy category of topological spaces (`TopCat.HomotopyCat`, `TopCat.homotopicRel`), and
singular cohomology with compact supports (`TopCat.compactSupportCohomology`), working under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `IsProperHomotopy` and `ProperHomotopic`: proper homotopies `I × X → Y` and the proper homotopy
  relation on morphisms in `TopCat`, together with equivalence-relation and composition congruence
  lemmas (`properHomotopic_refl`, `properHomotopic_symm`, `properHomotopic_trans`,
  `properHomotopic_comp_left`, `properHomotopic_comp_right`) and the compact-Hausdorff equivalence
  `properHomotopic_iff_homotopicRel`.
* `compactSupportCohomology_properHomotopy_congr`: proper homotopic proper maps `f, g : X ⟶ Y`
  induce equal pullback morphisms on singular cohomology with compact supports in every degree.
* `complCompactsPair_properHomotopy_ι`,
  `compactSupportCohomologyMap_isIso_of_hasProperHomotopyInverse`,
  `compactSupportCohomologyIsoOfProperHomotopyEquiv`, and
  `compactSupportCohomologyDiagram_top_isTerminal`.
* `compactSupportCohomology_compactSpace_iso`: naturality of
  `TopCat.compactSupportCohomologyIsoOfCompactSpace` for continuous maps between compact spaces
  with Hausdorff codomain, together with
  `compactSupportCohomologyMap_eq_of_homotopicRel_of_compactSpace`.
* `unitInterval_compactSupportCohomology_isZero_pos` and `bool_compactSupportCohomologyMap_ne`:
  non-degenerate witnesses on `ULift unitInterval` and `PUnit ⟶ ULift Bool`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped unitInterval Simplicial

universe v u

namespace AlgebraicTopology.VanKampenCompactSuppInterop

/-! ### 1. Proper Homotopy Relation and Equivalence API -/

/-- A homotopy `H : ContinuousMap.Homotopy f.hom g.hom` between morphisms in `TopCat` is a
**proper homotopy** if `H : I × X → Y` is a proper map. -/
def IsProperHomotopy {X Y : TopCat.{v}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) : Prop :=
  IsProperMap H

/-- Definitional equality characterizing `IsProperHomotopy`. -/
theorem isProperHomotopy_def {X Y : TopCat.{v}} {f g : X ⟶ Y} :
    (IsProperHomotopy (X := X) (Y := Y) (f := f) (g := g)) =
      fun H : ContinuousMap.Homotopy f.hom g.hom ↦ IsProperMap H := by
  unfold IsProperHomotopy
  rfl

/-- A homotopy is proper if and only if its underlying map `I × X → Y` is proper. -/
@[simp]
theorem isProperHomotopy_iff {X Y : TopCat.{v}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    IsProperHomotopy H ↔ IsProperMap H :=
  Iff.rfl

private lemma isClosedEmbedding_prodMk_left {X : Type*} [TopologicalSpace X] (t₀ : I) :
    Topology.IsClosedEmbedding (fun x : X ↦ (t₀, x)) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (by fun_prop) (fun _ _ h ↦ (Prod.ext_iff.mp h).2) ?_
  intro s hs
  have heq : (fun x : X ↦ (t₀, x)) '' s = {t₀} ×ˢ s := by
    ext ⟨t, x⟩
    simp [eq_comm, and_comm]
  rw [heq]
  exact isClosed_singleton.prod hs

/-- If `H` is a proper homotopy from `f` to `g`, then `f` is proper. -/
theorem isProperMap_fst_of_isProperHomotopy {X Y : TopCat.{v}} {f g : X ⟶ Y}
    {H : ContinuousMap.Homotopy f.hom g.hom} (hH : IsProperMap H) :
    IsProperMap f := by
  have hcomp : IsProperMap (fun x : X ↦ H (0, x)) :=
    hH.comp (isClosedEmbedding_prodMk_left (0 : I)).isProperMap
  convert hcomp using 1
  funext x
  exact (H.apply_zero x).symm

/-- If `H` is a proper homotopy from `f` to `g`, then `g` is proper. -/
theorem isProperMap_snd_of_isProperHomotopy {X Y : TopCat.{v}} {f g : X ⟶ Y}
    {H : ContinuousMap.Homotopy f.hom g.hom} (hH : IsProperMap H) :
    IsProperMap g := by
  have hcomp : IsProperMap (fun x : X ↦ H (1, x)) :=
    hH.comp (isClosedEmbedding_prodMk_left (1 : I)).isProperMap
  convert hcomp using 1
  funext x
  exact (H.apply_one x).symm

/-- Two morphisms `f g : X ⟶ Y` in `TopCat` are **properly homotopic** if there exists a proper
homotopy between them. -/
def ProperHomotopic {X Y : TopCat.{v}} (f g : X ⟶ Y) : Prop :=
  ∃ H : ContinuousMap.Homotopy f.hom g.hom, IsProperHomotopy H

/-- Definitional equality characterizing `ProperHomotopic`. -/
theorem properHomotopic_def {X Y : TopCat.{v}} :
    (ProperHomotopic (X := X) (Y := Y)) =
      fun f g : X ⟶ Y ↦ ∃ H : ContinuousMap.Homotopy f.hom g.hom, IsProperHomotopy H := by
  unfold ProperHomotopic
  rfl

/-- Two morphisms are properly homotopic if and only if there exists a proper homotopy
connecting them. -/
theorem properHomotopic_iff {X Y : TopCat.{v}} {f g : X ⟶ Y} :
    ProperHomotopic f g ↔ ∃ H : ContinuousMap.Homotopy f.hom g.hom, IsProperMap H :=
  Iff.rfl

/-- The left endpoint of a proper homotopy relation is proper. -/
theorem isProperMap_left_of_properHomotopic {X Y : TopCat.{v}} {f g : X ⟶ Y}
    (h : ProperHomotopic f g) : IsProperMap f := by
  obtain ⟨H, hH⟩ := h
  exact isProperMap_fst_of_isProperHomotopy hH

/-- The right endpoint of a proper homotopy relation is proper. -/
theorem isProperMap_right_of_properHomotopic {X Y : TopCat.{v}} {f g : X ⟶ Y}
    (h : ProperHomotopic f g) : IsProperMap g := by
  obtain ⟨H, hH⟩ := h
  exact isProperMap_snd_of_isProperHomotopy hH

/-- Every proper map is properly homotopic to itself via the constant homotopy. -/
theorem properHomotopic_refl {X Y : TopCat.{v}} {f : X ⟶ Y} (hf : IsProperMap f) :
    ProperHomotopic f f := by
  refine ⟨ContinuousMap.Homotopy.refl f.hom, ?_⟩
  change IsProperMap (fun p : I × X ↦ f p.2)
  exact hf.comp isProperMap_snd_of_compactSpace

/-- Proper homotopy is symmetric. -/
theorem properHomotopic_symm {X Y : TopCat.{v}} {f g : X ⟶ Y}
    (h : ProperHomotopic f g) : ProperHomotopic g f := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H.symm, ?_⟩
  let e : I × X ≃ₜ I × X := unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl X)
  have heq : ⇑H.symm = ⇑H ∘ e := by
    ext ⟨t, x⟩
    rfl
  rw [isProperHomotopy_iff, heq]
  exact hH.comp e.isProperMap

private def halfLeftHomeomorph (X : Type*) [TopologicalSpace X] :
    {p : I × X // (p.1 : ℝ) ≤ 1 / 2} ≃ₜ I × X where
  toFun p :=
    (⟨2 * (p.1.1 : ℝ),
        (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨p.1.1.2.1, by linarith [p.2]⟩⟩,
      p.1.2)
  invFun q :=
    ⟨(⟨(q.1 : ℝ) / 2, by constructor <;> linarith [q.1.2.1, q.1.2.2]⟩, q.2),
      by change (q.1 : ℝ) / 2 ≤ 1 / 2; linarith [q.1.2.2]⟩
  left_inv p := Subtype.ext <| Prod.ext
    (Subtype.ext <| by change (2 * (p.1.1 : ℝ)) / 2 = p.1.1; ring) rfl
  right_inv q := Prod.ext (Subtype.ext <| by change 2 * ((q.1 : ℝ) / 2) = q.1; ring) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def halfRightHomeomorph (X : Type*) [TopologicalSpace X] :
    {p : I × X // 1 / 2 ≤ (p.1 : ℝ)} ≃ₜ I × X where
  toFun p :=
    (⟨2 * (p.1.1 : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨p.2, p.1.1.2.2⟩⟩, p.1.2)
  invFun q :=
    ⟨(⟨((q.1 : ℝ) + 1) / 2, by constructor <;> linarith [q.1.2.1, q.1.2.2]⟩, q.2),
      by change 1 / 2 ≤ ((q.1 : ℝ) + 1) / 2; linarith [q.1.2.1]⟩
  left_inv p := Subtype.ext <| Prod.ext
    (Subtype.ext <| by change (2 * (p.1.1 : ℝ) - 1 + 1) / 2 = p.1.1; ring) rfl
  right_inv q := Prod.ext (Subtype.ext <| by change 2 * (((q.1 : ℝ) + 1) / 2) - 1 = q.1; ring) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma isProperMap_of_union_subsets {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    {F : A → Y} (hF : Continuous F) {S₁ S₂ : Set A} (huniv : S₁ ∪ S₂ = Set.univ)
    (h₁ : IsProperMap (fun x : S₁ ↦ F x)) (h₂ : IsProperMap (fun x : S₂ ↦ F x)) :
    IsProperMap F := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hF, ?_, ?_⟩
  · intro C hC
    have himg : F '' C =
        ((fun x : S₁ ↦ F x) '' ((↑) ⁻¹' C)) ∪ ((fun x : S₂ ↦ F x) '' ((↑) ⁻¹' C)) := by
      ext y
      constructor
      · rintro ⟨x, hxC, rfl⟩
        have hxU : x ∈ S₁ ∪ S₂ := huniv ▸ Set.mem_univ x
        rcases hxU with hx₁ | hx₂
        · exact Or.inl ⟨⟨x, hx₁⟩, hxC, rfl⟩
        · exact Or.inr ⟨⟨x, hx₂⟩, hxC, rfl⟩
      · rintro (⟨⟨x, _⟩, hxC, rfl⟩ | ⟨⟨x, _⟩, hxC, rfl⟩) <;> exact ⟨x, hxC, rfl⟩
    rw [himg]
    exact (h₁.isClosedMap _ (hC.preimage continuous_subtype_val)).union
      (h₂.isClosedMap _ (hC.preimage continuous_subtype_val))
  · intro y
    have hpre : F ⁻¹' {y} =
        ((↑) '' ((fun x : S₁ ↦ F x) ⁻¹' {y})) ∪ ((↑) '' ((fun x : S₂ ↦ F x) ⁻¹' {y})) := by
      ext x
      constructor
      · intro hx
        have hxU : x ∈ S₁ ∪ S₂ := huniv ▸ Set.mem_univ x
        rcases hxU with hx₁ | hx₂
        · exact Or.inl ⟨⟨x, hx₁⟩, hx, rfl⟩
        · exact Or.inr ⟨⟨x, hx₂⟩, hx, rfl⟩
      · rintro (⟨⟨x, _⟩, hx, rfl⟩ | ⟨⟨x, _⟩, hx, rfl⟩) <;> exact hx
    rw [hpre]
    exact ((h₁.isCompact_preimage isCompact_singleton).image continuous_subtype_val).union
      ((h₂.isCompact_preimage isCompact_singleton).image continuous_subtype_val)

/-- Concatenation of two proper homotopies is a proper homotopy. -/
theorem isProperMap_homotopy_trans {X Y : TopCat.{v}} {f g h : X ⟶ Y}
    {H₁ : ContinuousMap.Homotopy f.hom g.hom} {H₂ : ContinuousMap.Homotopy g.hom h.hom}
    (hH₁ : IsProperMap H₁) (hH₂ : IsProperMap H₂) :
    IsProperMap (H₁.trans H₂) := by
  let S₁ : Set (I × X) := {p | (p.1 : ℝ) ≤ 1 / 2}
  let S₂ : Set (I × X) := {p | 1 / 2 ≤ (p.1 : ℝ)}
  have huniv : S₁ ∪ S₂ = Set.univ := by
    ext p
    simp [S₁, S₂, le_total]
  refine isProperMap_of_union_subsets (H₁.trans H₂).continuous huniv ?_ ?_
  · have hfun : (fun p : S₁ ↦ (H₁.trans H₂) p.1) = ⇑H₁ ∘ halfLeftHomeomorph X := by
      ext p
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs with hp
      · rfl
      · exact absurd p.2 hp
    rw [hfun]
    exact hH₁.comp (halfLeftHomeomorph X).isProperMap
  · have hfun : (fun p : S₂ ↦ (H₁.trans H₂) p.1) = ⇑H₂ ∘ halfRightHomeomorph X := by
      ext p
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs with hp
      · have hhalf : (p.1.1 : ℝ) = 1 / 2 := le_antisymm hp p.2
        have h1 : (⟨2 * (p.1.1 : ℝ),
            (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨p.1.1.2.1, hp⟩⟩ : I) = 1 :=
          Subtype.ext (by simp [hhalf])
        have h0 : (halfRightHomeomorph X p).1 = 0 := by
          apply Subtype.ext
          change 2 * (p.1.1 : ℝ) - 1 = 0
          linarith
        rw [h1, H₁.apply_one]
        change g.hom p.1.2 = H₂ ((halfRightHomeomorph X p).1, p.1.2)
        rw [h0, H₂.apply_zero]
      · rfl
    rw [hfun]
    exact hH₂.comp (halfRightHomeomorph X).isProperMap

/-- Proper homotopy is transitive. -/
theorem properHomotopic_trans {X Y : TopCat.{v}} {f g h : X ⟶ Y}
    (h₁ : ProperHomotopic f g) (h₂ : ProperHomotopic g h) :
    ProperHomotopic f h := by
  obtain ⟨H₁, hH₁⟩ := h₁
  obtain ⟨H₂, hH₂⟩ := h₂
  exact ⟨H₁.trans H₂, isProperMap_homotopy_trans hH₁ hH₂⟩

/-- Precomposition with a proper map preserves proper homotopy. -/
theorem properHomotopic_comp_left {X Y Z : TopCat.{v}} (f : X ⟶ Y) (hf : IsProperMap f)
    {g₁ g₂ : Y ⟶ Z} (hg : ProperHomotopic g₁ g₂) :
    ProperHomotopic (f ≫ g₁) (f ≫ g₂) := by
  obtain ⟨H, hH⟩ := hg
  refine ⟨H.compContinuousMap f.hom, ?_⟩
  have heq : ⇑(H.compContinuousMap f.hom) = ⇑H ∘ Prod.map id f := rfl
  rw [isProperHomotopy_iff, heq]
  exact hH.comp (isProperMap_id.prodMap hf)

/-- Postcomposition with a proper map preserves proper homotopy. -/
theorem properHomotopic_comp_right {X Y Z : TopCat.{v}} {f₁ f₂ : X ⟶ Y}
    (hf : ProperHomotopic f₁ f₂) (g : Y ⟶ Z) (hg : IsProperMap g) :
    ProperHomotopic (f₁ ≫ g) (f₂ ≫ g) := by
  obtain ⟨H, hH⟩ := hf
  refine ⟨{
    toContinuousMap := g.hom.comp H.toContinuousMap
    map_zero_left := fun x ↦ by simp [H.apply_zero]
    map_one_left := fun x ↦ by simp [H.apply_one] }, ?_⟩
  exact hg.comp hH

/-- A proper homotopy implies ordinary free homotopy in `TopCat.homotopicRel`. -/
theorem ProperHomotopic.homotopicRel {X Y : TopCat.{v}} {f g : X ⟶ Y}
    (h : ProperHomotopic f g) : TopCat.homotopicRel f g := by
  obtain ⟨H, _⟩ := h
  exact TopCat.homotopicRel_iff.2 ⟨H⟩

/-- Every homotopy out of a compact space into a Hausdorff space is proper. -/
theorem compactSpace_homotopy_isProperMap {X Y : TopCat.{v}} [CompactSpace X] [T2Space Y]
    {f g : X ⟶ Y} (H : ContinuousMap.Homotopy f.hom g.hom) :
    IsProperMap H :=
  H.continuous.isProperMap

/-- On a compact domain with Hausdorff codomain, proper homotopy agrees with ordinary homotopy. -/
theorem properHomotopic_iff_homotopicRel {X Y : TopCat.{v}} [CompactSpace X] [T2Space Y]
    (f g : X ⟶ Y) :
    ProperHomotopic f g ↔ TopCat.homotopicRel f g := by
  constructor
  · exact ProperHomotopic.homotopicRel
  · intro h
    rw [TopCat.homotopicRel_iff] at h
    obtain ⟨H⟩ := h
    exact ⟨H, compactSpace_homotopy_isProperMap H⟩

/-- Every homotopy equivalence between compact Hausdorff spaces is a proper homotopy equivalence. -/
theorem hasProperHomotopyInverse_of_homotopyEquiv {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    e.toFun.HasProperHomotopyInverse := by
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨H'⟩ := e.right_inv
  exact ContinuousMap.HasProperHomotopyInverse.intro e.toFun.continuous.isProperMap
    e.invFun e.invFun.continuous.isProperMap H H' H.continuous.isProperMap
    H'.continuous.isProperMap

/-! ### 2. Proper Homotopy Invariance of Compact-Support Cohomology -/

section ProperHomotopyInvariance

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)

private lemma mapsTo_compl_of_homotopy_comap {X Y : TopCat.{v}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) (hH : IsProperMap H) (K : Compacts Y) :
    ∀ (τ : I) (x : X),
      x ∈ (((Compacts.comap H hH K).map Prod.snd continuous_snd : Compacts X) : Set X)ᶜ →
        H (τ, x) ∈ (K : Set Y)ᶜ := by
  intro τ x hx hmem
  apply hx
  refine ⟨(τ, x), ?_, rfl⟩
  simpa [Compacts.coe_comap] using hmem

/-- Compatibility on relative pairs `(X, X ∖ L) ⟶ (Y, Y ∖ K)` along a homotopy `H` whose
trajectories carry `X ∖ L` into `Y ∖ K`. -/
theorem complCompactsPair_properHomotopy_ι {X Y : TopCat.{v}} {f g : X ⟶ Y}
    (hf : IsProperMap f) (H : ContinuousMap.Homotopy f.hom g.hom)
    (K : Compacts Y) (L : Compacts X)
    (hHL : ∀ (τ : I) (x : X), x ∈ (L : Set X)ᶜ → H (τ, x) ∈ (K : Set Y)ᶜ)
    (n : ℕ) :
    TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) n K ≫
        TopCat.compactSupportCohomologyMap f hf n =
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap g (fun x hx ↦ H.apply_one x ▸ hHL 1 x hx :
          Set.MapsTo g (L : Set X)ᶜ (K : Set Y)ᶜ)) n ≫
        TopCat.compactSupportCohomologyι n L := by
  have hLf : Compacts.comap f hf K ≤ L := by
    intro x hx
    by_contra hxL
    have hfx : H (0, x) ∈ (K : Set Y)ᶜ := hHL 0 x hxL
    rw [H.apply_zero] at hfx
    exact hfx ((Compacts.mem_comap).1 hx)
  have h0 : Set.MapsTo f (L : Set X)ᶜ (K : Set Y)ᶜ :=
    fun x hx ↦ H.apply_zero x ▸ hHL 0 x hx
  have h1 : Set.MapsTo g (L : Set X)ᶜ (K : Set Y)ᶜ :=
    fun x hx ↦ H.apply_one x ▸ hHL 1 x hx
  have hpair :
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap f h0) n =
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap g h1) n :=
    (TopPair.ofSubsetHomotopy H hHL).congr_singularCohomologyMap R k M n
  have hcomp :
      TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hLf) ≫
          TopPair.ofSubsetMap f (TopCat.mapsTo_compl_compacts_comap f hf K) =
        TopPair.ofSubsetMap f h0 :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp f)
  calc
    TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) n K ≫
        TopCat.compactSupportCohomologyMap f hf n
      = TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap f (TopCat.mapsTo_compl_compacts_comap f hf K)) n ≫
          TopCat.compactSupportCohomologyι n (Compacts.comap f hf K) :=
        TopCat.compactSupportCohomologyι_compactSupportCohomologyMap f hf n K
    _ = TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap f (TopCat.mapsTo_compl_compacts_comap f hf K)) n ≫
          (TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hLf)) n ≫
            TopCat.compactSupportCohomologyι n L) := by
        rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι n hLf]
    _ = (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap f (TopCat.mapsTo_compl_compacts_comap f hf K)) n ≫
          TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hLf)) n) ≫
          TopCat.compactSupportCohomologyι n L := by
        rw [Category.assoc]
    _ = TopPair.singularCohomologyMap (TopPair.ofSubsetMap f h0) n ≫
          TopCat.compactSupportCohomologyι n L := by
        rw [← TopPair.singularCohomologyMap_comp, hcomp]
    _ = TopPair.singularCohomologyMap (TopPair.ofSubsetMap g h1) n ≫
          TopCat.compactSupportCohomologyι n L := by
        rw [hpair]

/-- **Proper homotopy invariance of singular cohomology with compact supports**: if
`H : ContinuousMap.Homotopy f.hom g.hom` is a proper homotopy between proper maps `f, g : X ⟶ Y`,
then `f` and `g` induce the same map `Hⁿ_c(Y) ⟶ Hⁿ_c(X)` in every degree. -/
theorem compactSupportCohomology_properHomotopy_congr {X Y : TopCat.{v}} {f g : X ⟶ Y}
    (hf : IsProperMap f) (hg : IsProperMap g)
    (H : ContinuousMap.Homotopy f.hom g.hom) (hH : IsProperMap H) (n : ℕ) :
    TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M) f hf n =
      TopCat.compactSupportCohomologyMap g hg n := by
  refine TopCat.compactSupportCohomology_hom_ext fun K ↦ ?_
  let L : Compacts X := (Compacts.comap H hH K).map Prod.snd continuous_snd
  have hHL := mapsTo_compl_of_homotopy_comap H hH K
  have hLg : Compacts.comap g hg K ≤ L := by
    intro x hx
    by_contra hxL
    have hgx : H (1, x) ∈ (K : Set Y)ᶜ := hHL 1 x hxL
    rw [H.apply_one] at hgx
    exact hgx (Compacts.mem_comap.1 hx)
  have h1 : Set.MapsTo g (L : Set X)ᶜ (K : Set Y)ᶜ :=
    fun x hx ↦ H.apply_one x ▸ hHL 1 x hx
  have hcomp_g :
      TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hLg) ≫
          TopPair.ofSubsetMap g (TopCat.mapsTo_compl_compacts_comap g hg K) =
        TopPair.ofSubsetMap g h1 :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp g)
  rw [complCompactsPair_properHomotopy_ι R k M hf H K L hHL n]
  calc
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap g h1) n ≫
        TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) n L
      = (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap g (TopCat.mapsTo_compl_compacts_comap g hg K)) n ≫
          TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hLg)) n) ≫
          TopCat.compactSupportCohomologyι n L := by
        rw [← hcomp_g, TopPair.singularCohomologyMap_comp]
    _ = TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap g (TopCat.mapsTo_compl_compacts_comap g hg K)) n ≫
          TopCat.compactSupportCohomologyι n (Compacts.comap g hg K) := by
        rw [Category.assoc, TopCat.singularCohomologyMap_comp_compactSupportCohomologyι n hLg]
    _ = TopCat.compactSupportCohomologyι n K ≫
          TopCat.compactSupportCohomologyMap g hg n :=
        (TopCat.compactSupportCohomologyι_compactSupportCohomologyMap g hg n K).symm

/-- Properly homotopic proper maps induce equal maps on cohomology with compact supports. -/
theorem compactSupportCohomologyMap_eq_of_properHomotopic {X Y : TopCat.{v}} {f g : X ⟶ Y}
    (hf : IsProperMap f) (hg : IsProperMap g) (h : ProperHomotopic f g) (n : ℕ) :
    TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M) f hf n =
      TopCat.compactSupportCohomologyMap g hg n := by
  obtain ⟨H, hH⟩ := h
  exact compactSupportCohomology_properHomotopy_congr R k M hf hg H hH n

/-- A proper homotopy equivalence induces an isomorphism on cohomology with compact supports in
every degree. -/
theorem compactSupportCohomologyMap_isIso_of_hasProperHomotopyInverse {X Y : TopCat.{v}}
    (f : X ⟶ Y) (hf : f.hom.HasProperHomotopyInverse) (n : ℕ) :
    IsIso (TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M) f hf.isProperMap n) := by
  obtain ⟨g, hg, H, H', hH, hH'⟩ := hf.exists_inverse
  let g' : Y ⟶ X := TopCat.ofHom g
  have hf' : IsProperMap f := hf.isProperMap
  have hg' : IsProperMap g' := hg
  refine ⟨TopCat.compactSupportCohomologyMap g' hg' n, ?_, ?_⟩
  · rw [← TopCat.compactSupportCohomologyMap_comp]
    have hcomp := compactSupportCohomology_properHomotopy_congr R k M
      (f := g' ≫ f) (g := 𝟙 Y) (hf'.comp hg') isProperMap_id H' hH' n
    rw [TopCat.compactSupportCohomologyMap_id n (by simp)] at hcomp
    exact hcomp
  · rw [← TopCat.compactSupportCohomologyMap_comp]
    have hcomp := compactSupportCohomology_properHomotopy_congr R k M
      (f := f ≫ g') (g := 𝟙 X) (hg'.comp hf') isProperMap_id H hH n
    rw [TopCat.compactSupportCohomologyMap_id n (by simp)] at hcomp
    exact hcomp

/-- A proper homotopy equivalence `f : X ⟶ Y` induces an isomorphism
`Hⁿ_c(Y) ≅ Hⁿ_c(X)` in every degree. -/
def compactSupportCohomologyIsoOfProperHomotopyEquiv {X Y : TopCat.{v}}
    (f : X ⟶ Y) (hf : f.hom.HasProperHomotopyInverse) (n : ℕ) :
    Y.compactSupportCohomology R k M n ≅ X.compactSupportCohomology R k M n :=
  @asIso _ _ _ _
    (TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M) f hf.isProperMap n)
    (compactSupportCohomologyMap_isIso_of_hasProperHomotopyInverse R k M f hf n)

/-- The forward morphism of `compactSupportCohomologyIsoOfProperHomotopyEquiv` is pullback
along `f`. -/
@[simp]
theorem compactSupportCohomologyIsoOfProperHomotopyEquiv_hom {X Y : TopCat.{v}}
    (f : X ⟶ Y) (hf : f.hom.HasProperHomotopyInverse) (n : ℕ) :
    (compactSupportCohomologyIsoOfProperHomotopyEquiv R k M f hf n).hom =
      TopCat.compactSupportCohomologyMap f hf.isProperMap n := by
  unfold compactSupportCohomologyIsoOfProperHomotopyEquiv
  rfl

/-- On a compact space `X`, `⊤ : Compacts X` is terminal in `Compacts X`, so the diagram
`X.compactSupportCohomologyDiagram R k M n` maps every `K` into `⊤` compatibly with
`compactSupportCohomologyι n ⊤`, which is an isomorphism. -/
theorem compactSupportCohomologyDiagram_top_isTerminal (X : TopCat.{v}) [CompactSpace X]
    (n : ℕ) :
    IsIso (TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) (X := X) n ⊤) ∧
      ∀ K : Compacts X,
        (X.compactSupportCohomologyDiagram R k M n).map
            (isTerminalTop.from K) ≫
          TopCat.compactSupportCohomologyι n ⊤ =
            TopCat.compactSupportCohomologyι n K := by
  refine ⟨inferInstance, fun K ↦ ?_⟩
  exact TopCat.singularCohomologyMap_comp_compactSupportCohomologyι n (le_top : K ≤ ⊤)

end ProperHomotopyInvariance

/-! ### 3. Compact-Space Naturality and Bridging to `TopCat.homotopicRel` -/

section CompactSpaceNaturality

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)

/-- Naturality of `TopCat.compactSupportCohomologyIsoOfCompactSpace` along any proper map
between compact spaces. -/
theorem compactSupportCohomologyIsoOfCompactSpace_naturality {X Y : TopCat.{v}}
    [CompactSpace X] [CompactSpace Y] (f : X ⟶ Y) (hf : IsProperMap f) (n : ℕ) :
    TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M) f hf n ≫
        (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := X) n).hom =
      (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := Y) n).hom ≫
        TopCat.singularCohomologyMap f n := by
  rw [← cancel_epi (TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) (X := Y) n ⊤)]
  have hle : Compacts.comap f hf (⊤ : Compacts Y) ≤ (⊤ : Compacts X) := le_top
  have htop : Set.MapsTo f (((⊤ : Compacts X) : Set X)ᶜ) (((⊤ : Compacts Y) : Set Y)ᶜ) := by
    simp
  have hcomp :
      TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hle) ≫
          TopPair.ofSubsetMap f (TopCat.mapsTo_compl_compacts_comap f hf ⊤) =
        TopPair.ofSubsetMap f htop :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp f)
  rw [← Category.assoc, TopCat.compactSupportCohomologyι_compactSupportCohomologyMap,
    Category.assoc, ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_assoc n hle,
    ← Category.assoc (TopPair.singularCohomologyMap _ n), ← TopPair.singularCohomologyMap_comp,
    hcomp, TopCat.compactSupportCohomologyι_compactSupportCohomologyIsoOfCompactSpace_hom,
    ← Category.assoc _ _ (TopCat.singularCohomologyMap f n),
    TopCat.compactSupportCohomologyι_compactSupportCohomologyIsoOfCompactSpace_hom]
  have hnat := (TopPair.singularCohomologyπ_naturality (R := R) (k := k) (M := M)
    (TopPair.ofSubsetMap f htop) n).symm
  rw [TopPair.ofSubsetMap_fst] at hnat
  exact hnat

/-- **Compact-space naturality isomorphism**: for compact spaces `X, Y` with `Y` Hausdorff,
every continuous map `f : X ⟶ Y` is proper and intertwines `compactSupportCohomologyMap` with
`singularCohomologyMap` via `TopCat.compactSupportCohomologyIsoOfCompactSpace`. -/
theorem compactSupportCohomology_compactSpace_iso {X Y : TopCat.{v}}
    [CompactSpace X] [CompactSpace Y] [T2Space Y] (f : X ⟶ Y) (n : ℕ) :
    IsProperMap f ∧
      TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M)
          f f.hom.continuous.isProperMap n ≫
        (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := X) n).hom =
      (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := Y) n).hom ≫
        TopCat.singularCohomologyMap f n :=
  ⟨f.hom.continuous.isProperMap,
    compactSupportCohomologyIsoOfCompactSpace_naturality R k M f f.hom.continuous.isProperMap n⟩

/-- Inverse naturality of `TopCat.compactSupportCohomologyIsoOfCompactSpace` for continuous maps
between compact spaces with Hausdorff codomain. -/
theorem compactSupportCohomologyIsoOfCompactSpace_inv_naturality {X Y : TopCat.{v}}
    [CompactSpace X] [CompactSpace Y] [T2Space Y] (f : X ⟶ Y) (n : ℕ) :
    (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := Y) n).inv ≫
        TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M)
          f f.hom.continuous.isProperMap n =
      TopCat.singularCohomologyMap f n ≫
        (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := X) n).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc,
    ← (compactSupportCohomology_compactSpace_iso R k M f n).2, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Free homotopic continuous maps from a compact space into a Hausdorff space induce equal maps
on cohomology with compact supports. -/
theorem compactSupportCohomologyMap_eq_of_homotopicRel_of_compactSpace {X Y : TopCat.{v}}
    [CompactSpace X] [T2Space Y] {f g : X ⟶ Y} (hfg : TopCat.homotopicRel f g) (n : ℕ) :
    TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M)
        f f.hom.continuous.isProperMap n =
      TopCat.compactSupportCohomologyMap g g.hom.continuous.isProperMap n :=
  compactSupportCohomologyMap_eq_of_properHomotopic R k M
    f.hom.continuous.isProperMap g.hom.continuous.isProperMap
    ((properHomotopic_iff_homotopicRel f g).2 hfg) n

end CompactSpaceNaturality

/-! ### 4. Non-degenerate Witnesses -/

section Witnesses

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)

private lemma contractibleSpace_unitInterval : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩

/-- The compact Hausdorff contractible nontrivial space `ULift unitInterval` has vanishing
compact-support cohomology in all positive degrees. -/
theorem unitInterval_compactSupportCohomology_isZero_pos {n : ℕ} (hn : n ≠ 0) :
    IsZero ((TopCat.of (ULift.{v} I)).compactSupportCohomology R k M n) := by
  have : ContractibleSpace I := contractibleSpace_unitInterval
  exact (TauCeti.isZero_singularCohomology_of_contractibleSpace R k M
    (TopCat.of (ULift.{v} I)) hn).of_iso
      (TopCat.compactSupportCohomologyIsoOfCompactSpace n)

/-- In degree zero, the compact-support cohomology of `ULift unitInterval` is isomorphic to
`Hom(R, M)`. -/
def unitIntervalCompactSupportCohomologyZeroIso :
    (TopCat.of (ULift.{v} I)).compactSupportCohomology R k M 0 ≅ ModuleCat.of k (R ⟶ M) :=
  let : ContractibleSpace I := contractibleSpace_unitInterval
  let e : ContinuousMap.HomotopyEquiv (ULift.{v} I) PUnit.{v + 1} :=
    (ContractibleSpace.hequiv (ULift.{v} I) PUnit.{v + 1}).some
  TopCat.compactSupportCohomologyIsoOfCompactSpace (X := TopCat.of (ULift.{v} I)) 0 ≪≫
    (e.singularCohomologyIso R k M 0).symm ≪≫
    TauCeti.singularCohomologyPointZeroIso R k M (TopCat.of PUnit.{v + 1})

/-- Two distinct constant maps `PUnit ⟶ ULift Bool` induce distinct maps on degree-zero
compact-support cohomology (and hence are not properly homotopic) whenever `Hom(R, M)` is
nontrivial. -/
theorem bool_compactSupportCohomologyMap_ne [Nontrivial (R ⟶ M)] :
    ∃ (f g : TopCat.of PUnit.{v + 1} ⟶ TopCat.of (ULift.{v} Bool))
      (hf : IsProperMap f) (hg : IsProperMap g),
      TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M) f hf 0 ≠
        TopCat.compactSupportCohomologyMap g hg 0 ∧ ¬ ProperHomotopic f g := by
  let P : TopCat.{v} := TopCat.of PUnit.{v + 1}
  let B : TopCat.{v} := TopCat.of (ULift.{v} Bool)
  let cFalse : P ⟶ B := TopCat.ofHom ⟨fun _ ↦ ULift.up false, continuous_const⟩
  let cTrue : P ⟶ B := TopCat.ofHom ⟨fun _ ↦ ULift.up true, continuous_const⟩
  have hf₀ : IsProperMap cFalse := cFalse.hom.continuous.isProperMap
  have hf₁ : IsProperMap cTrue := cTrue.hom.continuous.isProperMap
  have hne :
      TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M) cFalse hf₀ 0 ≠
        TopCat.compactSupportCohomologyMap cTrue hf₁ 0 := by
    obtain ⟨e, he⟩ := exists_ne (0 : R ⟶ M)
    let val : (TopCat.toSSet.obj B) _⦋0⦌ → (R ⟶ M) :=
      fun v ↦ if (B.toSSetObjEquiv (op ⦋0⦌) v default).down then 0 else e
    let α : ((TopCat.toSSet.obj B).chainComplex R).X 0 ⟶ M :=
      Cofan.IsColimit.desc ((TopCat.toSSet.obj B).isColimitChainComplexXCofan R 0) val
    have hα : ∀ v, (TopCat.toSSet.obj B).ιChainComplex v ≫ α = val v :=
      fun v ↦ Cofan.IsColimit.fac _ _ v
    have hd : ((TopCat.toSSet.obj B).chainComplex R).d 1 0 ≫ α = 0 := by
      refine SSet.chainComplex_hom_ext fun τ ↦ ?_
      have hconst : ∀ s t : Convexity.StdSimplex ℝ (Fin 2),
          B.toSSetObjEquiv (op ⦋1⦌) τ s = B.toSSetObjEquiv (op ⦋1⦌) τ t :=
        fun s t ↦ IsPreconnected.constant isPreconnected_univ
          (B.toSSetObjEquiv (op ⦋1⦌) τ).continuous.continuousOn
          (Set.mem_univ s) (Set.mem_univ t)
      have hτ : B.toSSetObjEquiv (op ⦋0⦌) ((TopCat.toSSet.obj B).δ 0 τ) default =
          B.toSSetObjEquiv (op ⦋0⦌) ((TopCat.toSSet.obj B).δ 1 τ) default := by
        rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply]
        exact hconst _ _
      simp only [SSet.ιChainComplex_d_assoc, Nat.reduceAdd, Int.reduceNeg, Fin.sum_univ_two,
        Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, Nat.mod_succ, pow_one,
        neg_smul, Preadditive.add_comp, hα, hτ, TopCat.toSSetObjEquiv_δ_apply,
        Preadditive.neg_comp, comp_zero, val]
      exact add_neg_cancel _
    let z : (B.singularCochainComplex R k M).cycles 0 :=
      (B.singularCochainComplex R k M).moduleCatCyclesMk α 1 (by simp)
        ((TauCeti.ChainComplex.linearYonedaObj_d_apply 0 1 _).trans hd)
    let x : B.singularCohomology R k M 0 := (B.singularCochainComplex R k M).homologyπ 0 z
    let v₀ : (TopCat.toSSet.obj P) _⦋0⦌ :=
      (P.toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit)
    have heval (f : P ⟶ B) :
        (TauCeti.singularCohomologyPointZeroIso R k M P).hom
            (TopCat.singularCohomologyMap f 0 x) =
          val ((TopCat.toSSet.map f).app (op ⦋0⦌) v₀) := by
      have h1 : TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f 0 x =
          (P.singularCochainComplex R k M).homologyπ 0
            (HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap f) 0 z) := by
        rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
          ConcreteCategory.comp_apply]
      have hz : (B.singularCochainComplex R k M).iCycles 0 z = α :=
        HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
      have hmap : (TopCat.singularCochainComplexMap (R := R) (k := k) (M := M) f).f 0
          ((B.singularCochainComplex R k M).iCycles 0 z) =
          (SSet.chainComplexMap (TopCat.toSSet.map f) R).f 0 ≫ α :=
        (TopCat.singularCochainComplexMap_f_apply f 0 _).trans (congrArg _ hz)
      rw [h1, TauCeti.singularCohomologyPointZeroIso_hom_homologyπ_apply R k M P v₀,
        HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hmap,
        SSet.ι_chainComplexMap_f_assoc, hα]
    have hx₀ : (TauCeti.singularCohomologyPointZeroIso R k M P).hom
        (TopCat.singularCohomologyMap cFalse 0 x) = e := by
      rw [heval cFalse]
      simp [val, v₀, cFalse]
    have hx₁ : (TauCeti.singularCohomologyPointZeroIso R k M P).hom
        (TopCat.singularCohomologyMap cTrue 0 x) = 0 := by
      rw [heval cTrue]
      simp [val, v₀, cTrue]
    have hsing : TopCat.singularCohomologyMap (R := R) (k := k) (M := M) cFalse 0 ≠
        TopCat.singularCohomologyMap cTrue 0 := by
      intro h
      have hcongr := congrArg
        (fun φ ↦ (TauCeti.singularCohomologyPointZeroIso R k M P).hom (φ x)) h
      rw [hx₀, hx₁] at hcongr
      exact he hcongr
    intro hc
    apply hsing
    have hnat₀ := (compactSupportCohomology_compactSpace_iso R k M cFalse 0).2
    have hnat₁ := (compactSupportCohomology_compactSpace_iso R k M cTrue 0).2
    rw [hc, hnat₁] at hnat₀
    exact (cancel_epi (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := B) 0).hom).1
      hnat₀.symm
  refine ⟨cFalse, cTrue, hf₀, hf₁, hne, fun hp ↦ ?_⟩
  exact hne (compactSupportCohomologyMap_eq_of_properHomotopic R k M hf₀ hf₁ hp 0)

end Witnesses

section ConcreteWitness

/-- Specialization of `bool_compactSupportCohomologyMap_ne` to `R = M = k` for any nontrivial
commutative ring `k`. -/
theorem bool_compactSupportCohomologyMap_ne_self (k : Type v) [CommRing k] [Nontrivial k] :
    ∃ (f g : TopCat.of PUnit.{v + 1} ⟶ TopCat.of (ULift.{v} Bool))
      (hf : IsProperMap f) (hg : IsProperMap g),
      TopCat.compactSupportCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) f hf 0 ≠
        TopCat.compactSupportCohomologyMap g hg 0 ∧ ¬ ProperHomotopic f g := by
  have : Nontrivial (ModuleCat.of k k ⟶ ModuleCat.of k k) :=
    ⟨⟨𝟙 (ModuleCat.of k k), 0, fun h ↦ by
      have h1 := congrArg (fun φ : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ φ (1 : k)) h
      simp at h1⟩⟩
  exact bool_compactSupportCohomologyMap_ne (ModuleCat.of k k) k (ModuleCat.of k k)

end ConcreteWitness

end AlgebraicTopology.VanKampenCompactSuppInterop
