/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.Basic
import Mathlib.Geometry.Manifold.HasGroupoid
import TauCeti.AlgebraicTopology.Singular.DirectedUnion
import TauCeti.AlgebraicTopology.Singular.Empty
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Mod-Two Top Singular Homology and Vanishing on Proper Open Subsets

This module develops two complementary facts about the top-dimensional singular homology of
compact connected topological manifolds without any orientability assumption:

1. **Mod-two top homology of closed connected manifolds**: over `ZMod 2`, every automorphism of a
   one-dimensional `ZMod 2`-vector space is the identity. Consequently, path transport in the local
   homology system `x ↦ Hₙ(M, M ∖ {x}; ZMod 2)` is trivial on loops at every point, so global
   restriction `Hₙ(M; ZMod 2) ⟶ Hₙ(M, M ∖ {x}; ZMod 2) ≅ ZMod 2` is an isomorphism in
   every dimension `n : ℕ`. In particular, `Hₙ(M; ZMod 2)` is nonzero and contains a unique
   nonzero element, the canonical mod-two fundamental class.
2. **Vanishing on proper open subsets**: if `U` is a proper open subset of a compact connected
   Hausdorff topological `n`-manifold `M`, then every connected component of `U` is a connected
   noncompact `n`-manifold and hence has vanishing `n`-th singular homology for arbitrary module
   coefficients `N`. By compact support of singular homology and Mayer–Vietoris for finite
   disjoint unions of open components, `Hₙ(U; N) = 0` even when `U` has infinitely many connected
   components.
3. **Embedded submanifold corollaries**: specialized statements for compact connected `C^r`
   embedded submanifolds `M ⊆ X` of Hausdorff charted manifolds, using their induced manifold
   structure `Manifold.IsEmbeddedSubmanifold.exists_inducedManifold`.

## Main definitions

* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.`
  `singularHomologyModTwoIsoOfCompactConnected`: `Hₙ(M; ZMod 2) ≅ ZMod 2` for any compact
  connected Hausdorff topological `n`-manifold `M`, without orientability.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.modTwoFundamentalClass`: the canonical
  (unique) nonzero class in `Hₙ(M; ZMod 2)`.

## Main results

* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.`
  `not_isZero_singularHomologyModTwo_of_compactConnected`: `Hₙ(M; ZMod 2) ≠ 0` for any compact
  connected Hausdorff topological `n`-manifold `M`.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.modTwoFundamentalClass_def`,
  `...singularHomologyModTwoIsoOfCompactConnected_hom_modTwoFundamentalClass`,
  `...modTwoFundamentalClass_ne_zero`, and `...eq_modTwoFundamentalClass_of_ne_zero`:
  characterization and uniqueness of the canonical mod-two fundamental class.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.`
  `isZero_singularHomology_of_isOpen_ssubset` and
  `...isZero_singularHomologyModTwo_of_isOpen_ssubset`: `Hₙ(U; N) = 0` (and in particular
  `Hₙ(U; ZMod 2) = 0`) for any proper open subset `U ≠ Set.univ` of a connected Hausdorff
  topological `n`-manifold `M`.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.`
  `not_isZero_singularHomologyModTwo_of_isEmbeddedSubmanifold`,
  `...isZero_singularHomology_of_isOpen_ssubset_isEmbeddedSubmanifold`,
  `...isZero_singularHomologyModTwo_of_isOpen_ssubset_isEmbeddedSubmanifold`, and
  `...isZero_singularHomologyModTwo_of_inter_isOpen_isEmbeddedSubmanifold`: corollaries for
  compact connected `C^r` embedded submanifolds of Hausdorff manifolds.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics, vol. 139, Springer,
  New York, 1993, `doi:10.1007/978-1-4757-6848-0`.
* A. Dold, *Lectures on Algebraic Topology*, Classics in Mathematics, Springer, Berlin, 1995,
  `doi:10.1007/978-3-642-67821-9`.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology
open scoped ContDiff Manifold

universe w

namespace PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology

open TauCeti

section ModTwoTopHomology

/-- Every automorphism of a `ZMod 2`-module isomorphic to `ZMod 2` is the identity. -/
private lemma eq_id_of_isIso_zmodTwo {A : ModuleCat.{0} (ZMod 2)}
    (e : A ≅ ModuleCat.of (ZMod 2) (ZMod 2)) (f : A ⟶ A) [IsIso f] :
    f = 𝟙 A := by
  let g : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2) :=
    e.inv ≫ f ≫ e.hom
  have hg_inj : Function.Injective g := (ModuleCat.mono_iff_injective g).1 inferInstance
  have hg_id : g = 𝟙 (ModuleCat.of (ZMod 2) (ZMod 2)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    fin_cases x
    · exact map_zero g.hom
    · change g 1 = 1
      have hne : g 1 ≠ 0 := fun h0 ↦
        one_ne_zero (hg_inj (h0.trans (map_zero g.hom).symm))
      generalize hy : g 1 = y
      fin_cases y
      · exact (hne hy).elim
      · rfl
  calc
    f = e.hom ≫ g ≫ e.inv := by simp [g]
    _ = e.hom ≫ 𝟙 _ ≫ e.inv := by rw [hg_id]
    _ = 𝟙 A := by simp

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- **Mod-two top singular homology of a compact connected topological manifold.**
For any compact connected Hausdorff space `M` modelled on a real normed space `E` of finite
dimension `n` (without any orientability hypothesis), `Hₙ(M; ZMod 2) ≅ ZMod 2`. -/
def singularHomologyModTwoIsoOfCompactConnected {n : ℕ} (hn : finrank ℝ E = n) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M) ≅
        ModuleCat.of (ZMod 2) (ZMod 2) := by
  let N : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  let x : M := ConnectedSpace.toNonempty.some
  have he_loc : localHomology N ({x} : Set M) n ≅ N := by
    subst hn
    exact singularHomologyComplSingletonFinrankIso N (chartAt E x) (mem_chart_source E x)
  have hiso_π : IsIso ((localHomologySystemCone N M E n).π.app (FundamentalGroupoid.mk x)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨localHomologySystemCone_π_app_injective N hn (.mk x), fun z ↦ ?_⟩
    refine (mem_range_localHomologySystemCone_π_app_iff N hn (.mk x) z).2 fun g ↦ ?_
    have : IsIso (localHomologyTransport N M E n g) :=
      Functor.map_isIso (localHomologySystem N M E n) g
    have htr : localHomologyTransport N M E n g = 𝟙 _ :=
      eq_id_of_isIso_zmodTwo he_loc (localHomologyTransport N M E n g)
    rw [htr]
    exact ConcreteCategory.id_apply z
  have : IsEmpty (TopPair.ofSubset ((univ : Set M)ᶜ : Set (TopCat.of M))).snd := by
    simp only [compl_univ]
    exact inferInstanceAs (IsEmpty (∅ : Set M))
  let e₁ :=
    asIso ((TopPair.ofSubset ((univ : Set M)ᶜ : Set (TopCat.of M))).singularHomologyπ N n)
  let e₂ := asIso ((localHomologySystemCone N M E n).π.app (FundamentalGroupoid.mk x))
  exact e₁ ≪≫ e₂ ≪≫ he_loc

/-- **Nonvanishing of mod-two top singular homology of a compact connected manifold.**
For any compact connected Hausdorff topological `n`-manifold `M`, `Hₙ(M; ZMod 2)` is nonzero. -/
theorem not_isZero_singularHomologyModTwo_of_compactConnected {n : ℕ} (hn : finrank ℝ E = n) :
    ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) := by
  intro hzero
  have hzero' : IsZero (ModuleCat.of (ZMod 2) (ZMod 2)) :=
    hzero.of_iso (singularHomologyModTwoIsoOfCompactConnected (M := M) hn).symm
  have hsub : Subsingleton (ZMod 2) := ModuleCat.isZero_iff_subsingleton.1 hzero'
  exact one_ne_zero (hsub.elim (1 : ZMod 2) 0)

/-- The canonical **mod-two fundamental class** of a compact connected Hausdorff topological
`n`-manifold `M`, i.e., the unique nonzero element of `Hₙ(M; ZMod 2)`. -/
def modTwoFundamentalClass {n : ℕ} (hn : finrank ℝ E = n) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) :=
  (singularHomologyModTwoIsoOfCompactConnected (M := M) hn).inv (1 : ZMod 2)

/-- Unfolding formula for
`PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.modTwoFundamentalClass`. -/
theorem modTwoFundamentalClass_def {n : ℕ} (hn : finrank ℝ E = n) :
    modTwoFundamentalClass (M := M) hn =
      (singularHomologyModTwoIsoOfCompactConnected (M := M) hn).inv (1 : ZMod 2) := by
  rfl

/-- Evaluating the canonical isomorphism `Hₙ(M; ZMod 2) ≅ ZMod 2` at `modTwoFundamentalClass`
yields `1`. -/
@[simp]
theorem singularHomologyModTwoIsoOfCompactConnected_hom_modTwoFundamentalClass {n : ℕ}
    (hn : finrank ℝ E = n) :
    (singularHomologyModTwoIsoOfCompactConnected (M := M) hn).hom
      (modTwoFundamentalClass (M := M) hn) = (1 : ZMod 2) :=
  (singularHomologyModTwoIsoOfCompactConnected (M := M) hn).inv_hom_id_apply (1 : ZMod 2)

/-- The canonical mod-two fundamental class of a compact connected Hausdorff topological
`n`-manifold is nonzero. -/
theorem modTwoFundamentalClass_ne_zero {n : ℕ} (hn : finrank ℝ E = n) :
    modTwoFundamentalClass (M := M) hn ≠ 0 := by
  intro h0
  have h1 : (1 : ZMod 2) = 0 := by
    rw [← singularHomologyModTwoIsoOfCompactConnected_hom_modTwoFundamentalClass (M := M) hn,
      h0, map_zero]
  exact one_ne_zero h1

/-- Every nonzero class in `Hₙ(M; ZMod 2)` of a compact connected Hausdorff topological
`n`-manifold equals the canonical mod-two fundamental class. -/
theorem eq_modTwoFundamentalClass_of_ne_zero {n : ℕ} (hn : finrank ℝ E = n)
    {γ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M))} (hγ : γ ≠ 0) :
    γ = modTwoFundamentalClass (M := M) hn := by
  let e := singularHomologyModTwoIsoOfCompactConnected (M := M) hn
  have heγ : e.hom γ = 1 := by
    generalize hy : e.hom γ = y
    fin_cases y
    · exfalso
      apply hγ
      have h0 : e.hom γ = 0 := hy
      have hinv := congrArg e.inv h0
      simpa only [Iso.hom_inv_id_apply, map_zero] using hinv
    · rfl
  calc
    γ = e.inv (e.hom γ) := (e.hom_inv_id_apply γ).symm
    _ = e.inv 1 := congrArg e.inv heγ

end ModTwoTopHomology

section ProperOpenVanishing

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- Singular homology of an empty topological space vanishes in every degree. -/
private lemma isZero_singularHomology_of_isEmpty (X : TopCat.{w}) [IsEmpty X] (k : ℕ) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj X) := by
  cases k with
  | zero => exact isZero_singularHomologyFunctor_zero_of_isEmpty N X
  | succ k =>
    exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{w} Λ) (k + 1) N X k.succ_ne_zero

/-- Every singular homology class of a topological space with module coefficients is pushed forward
from some compact subspace. -/
private lemma exists_isCompact_singularHomology_mem_range {X : Type w} [TopologicalSpace X]
    (k : ℕ) (γ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of X))) :
    ∃ (K : Set X), IsCompact K ∧
      ∃ γK : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
        (TopCat.of K)),
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).map
          (TopCat.ofHom (ContinuousMap.subtypeVal K))) γK = γ := by
  have : IsDirected {K : Set X // IsCompact K} (· ≤ ·) :=
    ⟨fun K₁ K₂ ↦
      ⟨⟨K₁.1 ∪ K₂.1, K₁.2.union K₂.2⟩, subset_union_left, subset_union_right⟩⟩
  have : Nonempty {K : Set X // IsCompact K} := ⟨⟨∅, isCompact_empty⟩⟩
  let F : {K : Set X // IsCompact K} ⥤ TopCat.{w} :=
    { obj K := TopCat.of K.1
      map {K₁ K₂} f :=
        TopCat.ofHom (ContinuousMap.inclusion (show K₁.1 ⊆ K₂.1 from f.le)) }
  let c : Cocone F :=
    { pt := TopCat.of X
      ι := { app K := TopCat.ofHom (ContinuousMap.subtypeVal K.1) } }
  have hc : ∀ K : {K : Set X // IsCompact K}, IsEmbedding (c.ι.app K) :=
    fun _ ↦ IsEmbedding.subtypeVal
  have hK : ∀ K : Set c.pt, IsCompact K →
      ∃ j : {K : Set X // IsCompact K}, K ⊆ range (c.ι.app j) :=
    fun K hKc ↦ ⟨⟨K, hKc⟩, fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hcol := isColimitMapCoconeSingularHomology N k c hc hK
  obtain ⟨K, γK, hγK⟩ := Concrete.isColimit_exists_rep _ hcol γ
  exact ⟨K.1, K.2, γK, hγK⟩

/-- If a topological space is covered by two disjoint open subsets whose `k`-th singular homology
vanishes, then its `k`-th singular homology also vanishes. -/
private lemma isZero_singularHomology_of_disjoint_open_cover {X : Type w} [TopologicalSpace X]
    {A B : Set X} (hAo : IsOpen A) (hBo : IsOpen B) (hAB : A ∪ B = univ) (hdisj : Disjoint A B)
    (k : ℕ)
    (hA : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of A)))
    (hB : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of B))) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of X)) := by
  let f := SSet.mayerVietorisFromBiprod N
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal B))) k
  have hf_epi : Epi f := by
    cases k with
    | zero => exact TopCat.epi_mayerVietorisFromBiprod_zero N (X := TopCat.of X) hAB
    | succ m =>
      have : IsEmpty ↥(A ∩ B) := ⟨fun y ↦ Set.disjoint_left.1 hdisj y.2.1 y.2.2⟩
      have hzeroInter : IsZero ((TopCat.toSSet.obj (TopCat.of ↥(A ∩ B))).homology N m) :=
        isZero_singularHomology_of_isEmpty N (TopCat.of ↥(A ∩ B)) m
      exact (TopCat.mayerVietoris_exact₃ N (X := TopCat.of X) hAo hBo hAB (m + 1) m).epi_f
        (hzeroInter.eq_of_tgt _ _)
  have hdom : IsZero ((TopCat.toSSet.obj (TopCat.of A)).homology N k ⊞
      (TopCat.toSSet.obj (TopCat.of B)).homology N k) := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    apply biprod.hom_ext'
    · exact hA.eq_of_src _ _
    · exact hB.eq_of_src _ _
  refine (IsZero.iff_id_eq_zero _).2 ?_
  exact (cancel_epi f).1 (hdom.eq_of_src _ _)

/-- Each connected component of a proper open subset of a compact connected Hausdorff topological
`n`-manifold is a connected noncompact `n`-manifold and therefore has vanishing `n`-th singular
homology. -/
private lemma isZero_singularHomology_connectedComponent_of_isOpen_ssubset {M E : Type w}
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (hn : finrank ℝ E = n) {U : Set M} (hU_open : IsOpen U) (hU_ne : U ≠ univ)
    (u : U) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).obj
      (TopCat.of ↥(connectedComponent u))) := by
  let Uo : TopologicalSpace.Opens M := ⟨U, hU_open⟩
  have : LocallyConnectedSpace Uo := ChartedSpace.locallyConnectedSpace E Uo
  let C : Set M := Subtype.val '' connectedComponent u
  have hCo : IsOpen C :=
    hU_open.isOpenMap_subtype_val _ (isOpen_connectedComponent (x := (u : Uo)))
  let Co : TopologicalSpace.Opens M := ⟨C, hCo⟩
  have hCconn : IsConnected C :=
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have : ConnectedSpace Co := isConnected_iff_connectedSpace.1 hCconn
  have hC_not_compact : ¬ CompactSpace Co := by
    intro hcomp
    have hCc : IsCompact C := isCompact_iff_compactSpace.2 hcomp
    have hCclopen : IsClopen C := ⟨hCc.isClosed, hCo⟩
    have hCuniv : C = univ := hCclopen.eq_univ hCconn.nonempty
    have hCU : C ⊆ U := Subtype.coe_image_subset U _
    exact hU_ne (eq_univ_of_univ_subset (hCuniv ▸ hCU))
  have hzeroCo :
      IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).obj
        (TopCat.of Co)) :=
    isZero_singularHomology_of_not_compactSpace N hn hC_not_compact
  let hHomeo : ↥(connectedComponent u) ≃ₜ Co :=
    { toFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
      invFun := fun y ↦
        ⟨⟨y.1, Subtype.coe_image_subset U _ y.2⟩, by
          rcases y.2 with ⟨z, hz, hzeq⟩
          exact (show z = ⟨y.1, Subtype.coe_image_subset U _ ⟨z, hz, hzeq⟩⟩ from
            Subtype.ext hzeq) ▸ hz⟩
      left_inv := fun y ↦ by ext; rfl
      right_inv := fun y ↦ by ext; rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val
            fun y : Co ↦ Subtype.coe_image_subset U _ y.2)
          fun y : Co ↦ by
            rcases y.2 with ⟨z, hz, hzeq⟩
            exact (show z = ⟨y.1, Subtype.coe_image_subset U _ ⟨z, hz, hzeq⟩⟩ from
              Subtype.ext hzeq) ▸ hz }
  exact hzeroCo.of_iso
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of ↥(connectedComponent u)) (Y := TopCat.of Co) hHomeo))

/-- **Vanishing of top singular homology on proper open subsets of a connected manifold.**
Let `M` be a connected Hausdorff space modelled on a real normed space `E` of finite
dimension `n`, and let `U ⊆ M` be a proper open subset (`U ≠ Set.univ`). Then `Hₙ(U; N) = 0`
for any ring `Λ` and any `Λ`-module `N`, without assuming `M` is compact or `U` is connected. -/
theorem isZero_singularHomology_of_isOpen_ssubset {M E : Type w} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n)
    {U : Set M} (hU_open : IsOpen U) (hU_ne : U ≠ univ) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).obj
      (TopCat.of U)) := by
  let Uo : TopologicalSpace.Opens M := ⟨U, hU_open⟩
  have hlocU : LocallyConnectedSpace Uo := ChartedSpace.locallyConnectedSpace E Uo
  -- Step 1: Any finite union of connected components of `U` has vanishing `n`-th homology.
  have hfin_zero (s : Finset U) :
      IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).obj
        (TopCat.of ↥(⋃ u ∈ s, connectedComponent u))) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      have : IsEmpty ↥(⋃ u ∈ (∅ : Finset U), connectedComponent u) := by
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
        exact inferInstanceAs (IsEmpty (∅ : Set U))
      exact isZero_singularHomology_of_isEmpty N _ n
    | insert a s _ ih =>
      set W : Set U := ⋃ u ∈ s, connectedComponent u
      set W' : Set U := ⋃ u ∈ insert a s, connectedComponent u
      have hW'eq : W' = connectedComponent a ∪ W := by
        ext x
        simp only [W', W, mem_iUnion, Finset.mem_insert, exists_prop, mem_union]
        exact ⟨fun ⟨u, hu, hx⟩ ↦
            hu.elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr ⟨u, h, hx⟩),
          fun h ↦ h.elim (fun hx ↦ ⟨a, Or.inl rfl, hx⟩)
            (fun ⟨u, hu, hx⟩ ↦ ⟨u, Or.inr hu, hx⟩)⟩
      by_cases haW : a ∈ W
      · have heq : W' = W := by
          rw [hW'eq, union_eq_right]
          obtain ⟨u, hu, hau⟩ := mem_iUnion₂.1 haW
          have hceq : connectedComponent a = connectedComponent u :=
            (connectedComponent_eq hau).symm
          rw [hceq]
          exact subset_biUnion_of_mem hu
        exact ih.of_iso
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).mapIso
            (TopCat.isoOfHomeo (X := TopCat.of ↥W') (Y := TopCat.of ↥W)
              (Homeomorph.setCongr heq)))
      · have hdisj : Disjoint (connectedComponent a) W := by
          rw [Set.disjoint_left]
          intro y hya hyW
          obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hyW
          have hau : connectedComponent a = connectedComponent u :=
            (connectedComponent_eq hya).trans (connectedComponent_eq hyu).symm
          exact haW (mem_iUnion₂.2 ⟨u, hu, hau ▸ mem_connectedComponent⟩)
        let A' : Set ↥W' := Subtype.val ⁻¹' connectedComponent a
        let B' : Set ↥W' := Subtype.val ⁻¹' W
        have hAo : IsOpen (connectedComponent a) := isOpen_connectedComponent (x := (a : Uo))
        have hWo : IsOpen W := isOpen_biUnion fun u _ ↦ isOpen_connectedComponent (x := (u : Uo))
        have hA'o : IsOpen A' := hAo.preimage continuous_subtype_val
        have hB'o : IsOpen B' := hWo.preimage continuous_subtype_val
        have hA'B' : A' ∪ B' = univ := by
          rw [eq_univ_iff_forall]
          rintro ⟨x, hx⟩
          have hx' : x ∈ connectedComponent a ∪ W := hW'eq ▸ hx
          simpa only [A', B', mem_union, mem_preimage] using hx'
        have hA'B'_disj : Disjoint A' B' := hdisj.preimage Subtype.val
        let eA : ↥A' ≃ₜ ↥(connectedComponent a) :=
          { toFun := fun y ↦ ⟨y.1.1, y.2⟩
            invFun := fun y ↦ ⟨⟨y.1, hW'eq ▸ Or.inl y.2⟩, y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
        let eB : ↥B' ≃ₜ ↥W :=
          { toFun := fun y ↦ ⟨y.1.1, y.2⟩
            invFun := fun y ↦ ⟨⟨y.1, hW'eq ▸ Or.inr y.2⟩, y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
        have hA'zero :=
          (isZero_singularHomology_connectedComponent_of_isOpen_ssubset N hn hU_open hU_ne a).of_iso
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).mapIso
              (TopCat.isoOfHomeo (X := TopCat.of ↥A')
                (Y := TopCat.of ↥(connectedComponent a)) eA))
        have hB'zero := ih.of_iso
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).mapIso
            (TopCat.isoOfHomeo (X := TopCat.of ↥B') (Y := TopCat.of ↥W) eB))
        exact isZero_singularHomology_of_disjoint_open_cover N (X := ↥W')
          hA'o hB'o hA'B' hA'B'_disj n hA'zero hB'zero
  -- Step 2: Conclude for all of `U` by compact support of singular homology.
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun α β ↦ ?_⟩
  have hsub : ∀ γ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).obj
      (TopCat.of U)), γ = 0 := fun γ ↦ by
    obtain ⟨K, hKc, γK, rfl⟩ := exists_isCompact_singularHomology_mem_range N n γ
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun u : U ↦ connectedComponent u)
      (fun u ↦ isOpen_connectedComponent (x := (u : Uo)))
      (fun x _ ↦ mem_iUnion.2 ⟨x, mem_connectedComponent⟩)
    set W : Set U := ⋃ u ∈ s, connectedComponent u
    have hfac : (TopCat.ofHom (ContinuousMap.subtypeVal K) : TopCat.of K ⟶ TopCat.of U) =
        TopCat.ofHom (ContinuousMap.inclusion hs) ≫
          TopCat.ofHom (ContinuousMap.subtypeVal W) := by
      ext x
      rfl
    rw [hfac, Functor.map_comp, ConcreteCategory.comp_apply]
    have hzeroW := hfin_zero s
    have hval0 :
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).map
          (TopCat.ofHom (ContinuousMap.inclusion hs))) γK = 0 :=
      (ModuleCat.isZero_iff_subsingleton.1 hzeroW).elim _ 0
    rw [hval0, map_zero]
  exact (hsub α).trans (hsub β).symm

/-- **Mod-two vanishing on proper open subsets.**
For any connected Hausdorff topological `n`-manifold `M` and any proper open subset
`U ≠ Set.univ`, `Hₙ(U; ZMod 2) = 0`. -/
theorem isZero_singularHomologyModTwo_of_isOpen_ssubset {M E : Type} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n)
    {U : Set M} (hU_open : IsOpen U) (hU_ne : U ≠ univ) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of U)) :=
  isZero_singularHomology_of_isOpen_ssubset (ModuleCat.of (ZMod 2) (ZMod 2)) hn hU_open hU_ne

end ProperOpenVanishing

section EmbeddedSubmanifold

variable {E H : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X]

/-- **Nonvanishing mod-two top homology of a compact connected embedded submanifold.**
If `M ⊆ X` is a compact connected `d`-dimensional `C^r` embedded submanifold of a Hausdorff
charted manifold `X`, then `H_d(M; ZMod 2) ≠ 0`. -/
theorem not_isZero_singularHomologyModTwo_of_isEmbeddedSubmanifold
    {r : ℕ∞ω} {d : ℕ} {M : Set X}
    (hM : Manifold.IsEmbeddedSubmanifold I r d M) (hMc : IsCompact M) (hMconn : IsConnected M) :
    ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) := by
  obtain ⟨C, -, -⟩ := hM.exists_inducedManifold
  let _ : ChartedSpace (Fin d → ℝ) M := C
  have : CompactSpace M := isCompact_iff_compactSpace.1 hMc
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hMconn
  exact not_isZero_singularHomologyModTwo_of_compactConnected (M := M) (E := Fin d → ℝ)
    (Module.finrank_fin_fun ℝ)

/-- **Vanishing of top singular homology on proper open subsets of a connected embedded
submanifold.**
If `M ⊆ X` is a connected `d`-dimensional `C^r` embedded submanifold of a Hausdorff
charted manifold `X` and `U ⊆ M` is a proper open subset of `↥M`, then `H_d(U; N) = 0` for any
ring `Λ` and any `Λ`-module `N`. -/
theorem isZero_singularHomology_of_isOpen_ssubset_isEmbeddedSubmanifold {Λ : Type} [Ring Λ]
    (N : ModuleCat.{0} Λ) {r : ℕ∞ω} {d : ℕ} {M : Set X}
    (hM : Manifold.IsEmbeddedSubmanifold I r d M) (hMconn : IsConnected M)
    {U : Set M} (hU_open : IsOpen U) (hU_ne : U ≠ univ) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Λ) d).obj N).obj
      (TopCat.of U)) := by
  obtain ⟨C, -, -⟩ := hM.exists_inducedManifold
  let _ : ChartedSpace (Fin d → ℝ) M := C
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hMconn
  exact isZero_singularHomology_of_isOpen_ssubset N (M := M) (E := Fin d → ℝ)
    (Module.finrank_fin_fun ℝ) hU_open hU_ne

/-- **Mod-two vanishing on proper open subsets of a connected embedded submanifold.**
If `M ⊆ X` is a connected `d`-dimensional `C^r` embedded submanifold of a Hausdorff
charted manifold `X` and `U ⊆ M` is a proper open subset of `↥M`, then `H_d(U; ZMod 2) = 0`. -/
theorem isZero_singularHomologyModTwo_of_isOpen_ssubset_isEmbeddedSubmanifold
    {r : ℕ∞ω} {d : ℕ} {M : Set X}
    (hM : Manifold.IsEmbeddedSubmanifold I r d M)
    (hMconn : IsConnected M) {U : Set M} (hU_open : IsOpen U) (hU_ne : U ≠ univ) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of U)) :=
  isZero_singularHomology_of_isOpen_ssubset_isEmbeddedSubmanifold
    (ModuleCat.of (ZMod 2) (ZMod 2)) hM hMconn hU_open hU_ne

/-- **Mod-two vanishing on intersections of a connected embedded submanifold with ambient
open sets not containing it.**
If `M ⊆ X` is a connected `d`-dimensional `C^r` embedded submanifold of a Hausdorff
charted manifold `X` and `W ⊆ X` is an open set with `¬ M ⊆ W`, then
`H_d(W ∩ M; ZMod 2) = 0`. -/
theorem isZero_singularHomologyModTwo_of_inter_isOpen_isEmbeddedSubmanifold
    {r : ℕ∞ω} {d : ℕ} {M W : Set X}
    (hM : Manifold.IsEmbeddedSubmanifold I r d M)
    (hMconn : IsConnected M) (hW_open : IsOpen W) (hMW : ¬ M ⊆ W) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of ↥(W ∩ M))) := by
  let U : Set M := Subtype.val ⁻¹' W
  have hU_open : IsOpen U := hW_open.preimage continuous_subtype_val
  have hU_ne : U ≠ univ := by
    intro hU
    apply hMW
    intro x hx
    have : (⟨x, hx⟩ : M) ∈ U := hU ▸ mem_univ _
    exact this
  have hzeroU := isZero_singularHomologyModTwo_of_isOpen_ssubset_isEmbeddedSubmanifold
    hM hMconn hU_open hU_ne
  let e : ↥(W ∩ M) ≃ₜ ↥U :=
    { toFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩
      invFun := fun y ↦ ⟨y.1.1, y.2, y.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact hzeroU.of_iso
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).mapIso (TopCat.isoOfHomeo e))

end EmbeddedSubmanifold

end PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology
