/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Geometry.Manifold.Instances.Projectivization

import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# Mod-Two Fundamental Class and Mod-Two Topological Degree of Closed Manifolds

For a Hausdorff topological `n`-manifold `M` without boundary modelled on a real normed space `E`
with `Module.finrank ℝ E = n`, every linear automorphism of a one-dimensional `ZMod 2`-vector space
fixes its unique nonzero element. Consequently, path transport in the local homology system
`x ↦ Hₙ(M, M ∖ {x}; ZMod 2)` preserves the unique nonzero local generator without any orientability
assumption on `M`. All definitions and theorems in this module are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicTopology.localHomologySingletonModTwoIso`: chart isomorphism
  `Hₙ(M, M ∖ {x}; ULift (ZMod 2)) ≅ ULift (ZMod 2)` at `x : M`.
* `PaperLib.AlgebraicTopology.modTwoLocalGenerator`: the canonical nonzero local homology class in
  `Hₙ(M, M ∖ {x}; ULift (ZMod 2))`.
* `PaperLib.AlgebraicTopology.modTwoFundamentalClass`: the mod-two fundamental class `[M]₂` of a
  compact Hausdorff `n`-manifold `M`.
* `PaperLib.AlgebraicTopology.modTwoFundamentalClassEquiv`: the `ZMod 2`-linear equivalence
  `ZMod 2 ≃ₗ[ZMod 2] Hₙ(M; ULift (ZMod 2))` for compact connected `n`-manifolds `M`.
* `PaperLib.AlgebraicTopology.mapModTwoFundamentalClass`: pushforward `f_* [M]₂` along a
  continuous map `f : C(M, X)`.
* `PaperLib.AlgebraicTopology.modTwoDegree`: the mod-two topological degree `deg₂(f) ∈ ZMod 2`
  for `f : C(M, N)` between compact Hausdorff `n`-manifolds (totalized to `0` when `N` is
  disconnected or empty).

## Main results

* `PaperLib.AlgebraicTopology.eq_modTwoLocalGenerator_iff_ne_zero`,
  `PaperLib.AlgebraicTopology.localHomologyTransport_modTwoLocalGenerator`: uniqueness of the
  nonzero mod-two local generator and invariance under `TauCeti.localHomologyTransport`.
* `PaperLib.AlgebraicTopology.localHomologyRestriction_singularHomologyπ_modTwoFundamentalClass`,
  `PaperLib.AlgebraicTopology.eq_modTwoFundamentalClass`,
  `PaperLib.AlgebraicTopology.modTwoFundamentalClass_ne_zero`,
  `PaperLib.AlgebraicTopology.eq_modTwoFundamentalClass_of_ne_zero`: existence, uniqueness, and
  nonvanishing of the mod-two fundamental class.
* `PaperLib.AlgebraicTopology.map_modTwoFundamentalClass_eq_modTwoDegree_smul`,
  `PaperLib.AlgebraicTopology.modTwoDegree_eq_iff`,
  `PaperLib.AlgebraicTopology.modTwoDegree_id`, `PaperLib.AlgebraicTopology.modTwoDegree_comp`,
  `PaperLib.AlgebraicTopology.modTwoDegree_eq_of_homotopic`,
  `PaperLib.AlgebraicTopology.modTwoDegree_homeomorph`,
  `PaperLib.AlgebraicTopology.bijective_singularHomologyMap_iff_modTwoDegree_eq_one`:
  homological characterization, functoriality, homotopy invariance, and homology-isomorphism
  detection for `modTwoDegree`.
* `PaperLib.AlgebraicTopology.modTwoDegree_eq_zero_of_notMem_range`,
  `PaperLib.AlgebraicTopology.surjective_of_modTwoDegree_ne_zero`,
  `PaperLib.AlgebraicTopology.modTwoDegree_const_of_pos`,
  `PaperLib.AlgebraicTopology.modTwoDegree_of_finrank_eq_zero`: surjectivity for nonzero mod-two
  degree, vanishing on constant maps in positive dimension, and unit degree in dimension zero.
* `PaperLib.AlgebraicTopology.modTwoDegree_id_circle`,
  `PaperLib.AlgebraicTopology.modTwoDegree_const_circle`,
  `PaperLib.AlgebraicTopology.isEmpty_homologicalOrientation_projectivization_two`,
  `PaperLib.AlgebraicTopology.modTwoDegree_id_projectivization_two`,
  `PaperLib.AlgebraicTopology.exists_chartedSpace_realProjectiveSpace_two_modTwoDegree_id_eq_one`:
  orientable and non-orientable closed-manifold witnesses on `Circle`, `ℙ ℝ (Fin 3 → ℝ)`, and
  `TauCeti.RealProjectiveSpace 2`.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VIII, §4,
  `doi:10.1007/978-3-662-00756-3`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3,
  `ISBN 0-521-79540-0`.

## Tags

mod-two degree, fundamental class, local homology, topological manifold, non-orientable manifold
-/

public section

noncomputable section

open CategoryTheory Module Set Topology AlgebraicTopology
open scoped LinearAlgebra.Projectivization

universe w

namespace PaperLib.AlgebraicTopology

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact h c

section LocalGenerator

variable {M E : Type w} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

/-- Chart isomorphism `Hₙ(M, M ∖ {x}; ULift (ZMod 2)) ≅ ULift (ZMod 2)` at `x : M`. -/
@[expose]
def localHomologySingletonModTwoIso (hn : Module.finrank ℝ E = n) (x : M) :
    TauCeti.localHomology (A := ModuleCat.{w} (ZMod 2))
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) ({x} : Set M) n ≅
      ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)) :=
  eqToIso (by rw [hn]) ≪≫ TauCeti.singularHomologyComplSingletonFinrankIso
    (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) (chartAt E x) (mem_chart_source E x)

/-- The canonical **mod-two local generator** in `Hₙ(M, M ∖ {x}; ULift (ZMod 2))`. -/
def modTwoLocalGenerator (hn : Module.finrank ℝ E = n) (x : M) :
    TauCeti.localHomology (A := ModuleCat.{w} (ZMod 2))
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) ({x} : Set M) n :=
  (localHomologySingletonModTwoIso hn x).inv ⟨1⟩

/-- Definitional characterization of `modTwoLocalGenerator` via
`localHomologySingletonModTwoIso`. -/
theorem modTwoLocalGenerator_def (hn : Module.finrank ℝ E = n) (x : M) :
    modTwoLocalGenerator hn x = (localHomologySingletonModTwoIso hn x).inv ⟨1⟩ := by rfl

/-- The mod-two local generator at `x : M` is nonzero. -/
theorem modTwoLocalGenerator_ne_zero (hn : Module.finrank ℝ E = n) (x : M) :
    modTwoLocalGenerator hn x ≠ 0 := fun h0 ↦ by
  have h1 : (⟨1⟩ : ULift.{w} (ZMod 2)) = 0 := by
    simpa only [modTwoLocalGenerator_def, Iso.inv_hom_id_apply, map_zero] using
      congrArg (localHomologySingletonModTwoIso hn x).hom h0
  exact one_ne_zero (congrArg ULift.down h1)

/-- Every class in `Hₙ(M, M ∖ {x}; ULift (ZMod 2))` is either `0` or `modTwoLocalGenerator hn x`. -/
theorem eq_zero_or_eq_modTwoLocalGenerator (hn : Module.finrank ℝ E = n) (x : M)
    (z : TauCeti.localHomology (A := ModuleCat.{w} (ZMod 2))
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) ({x} : Set M) n) :
    z = 0 ∨ z = modTwoLocalGenerator hn x := by
  let e := localHomologySingletonModTwoIso hn x
  rcases zmod_two_eq_zero_or_one (e.hom z).down with hc | hc
  · exact Or.inl ((e.hom_inv_id_apply z).symm.trans
      ((congrArg e.inv (ULift.ext hc : e.hom z = 0)).trans (map_zero _)))
  · exact Or.inr ((e.hom_inv_id_apply z).symm.trans
      (congrArg e.inv (ULift.ext hc : e.hom z = ⟨1⟩)))

/-- A class in `Hₙ(M, M ∖ {x}; ULift (ZMod 2))` equals `modTwoLocalGenerator hn x` iff it is
nonzero. -/
theorem eq_modTwoLocalGenerator_iff_ne_zero (hn : Module.finrank ℝ E = n) (x : M)
    {z : TauCeti.localHomology (A := ModuleCat.{w} (ZMod 2))
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) ({x} : Set M) n} :
    z = modTwoLocalGenerator hn x ↔ z ≠ 0 := by
  refine ⟨fun h ↦ h ▸ modTwoLocalGenerator_ne_zero hn x, fun hz ↦ ?_⟩
  rcases eq_zero_or_eq_modTwoLocalGenerator hn x z with rfl | rfl
  · exact (hz rfl).elim
  · rfl

private theorem exists_eq_smul_modTwoLocalGenerator (hn : Module.finrank ℝ E = n) (x : M)
    (z : TauCeti.localHomology (A := ModuleCat.{w} (ZMod 2))
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) ({x} : Set M) n) :
    ∃ c : ZMod 2, z = c • modTwoLocalGenerator hn x := by
  rcases eq_zero_or_eq_modTwoLocalGenerator hn x z with rfl | rfl
  · exact ⟨0, (zero_smul _ _).symm⟩
  · exact ⟨1, (one_smul _ _).symm⟩

private theorem smul_modTwoLocalGenerator_injective (hn : Module.finrank ℝ E = n) (x : M) :
    Function.Injective fun c : ZMod 2 ↦ c • modTwoLocalGenerator hn x := by
  intro c₁ c₂ (h : c₁ • modTwoLocalGenerator hn x = c₂ • modTwoLocalGenerator hn x)
  have hsub : (c₁ - c₂) • modTwoLocalGenerator hn x = 0 := by rw [sub_smul, h, sub_self]
  rcases zmod_two_eq_zero_or_one (c₁ - c₂) with h0 | h1
  · exact sub_eq_zero.1 h0
  · rw [h1, one_smul] at hsub; exact (modTwoLocalGenerator_ne_zero hn x hsub).elim

/-- **Path-transport invariance of the mod-two local generator.** -/
@[simp]
theorem localHomologyTransport_modTwoLocalGenerator (hn : Module.finrank ℝ E = n)
    {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    TauCeti.localHomologyTransport (A := ModuleCat.{w} (ZMod 2))
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) M E n f
      (modTwoLocalGenerator hn x.as) = modTwoLocalGenerator hn y.as := by
  let R := ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))
  have hiso : IsIso (TauCeti.localHomologyTransport (A := ModuleCat.{w} (ZMod 2)) R M E n f) :=
    Functor.map_isIso (TauCeti.localHomologySystem (A := ModuleCat.{w} (ZMod 2)) R M E n) f
  have hinj : Function.Injective
      (TauCeti.localHomologyTransport (A := ModuleCat.{w} (ZMod 2)) R M E n f) :=
    (ConcreteCategory.bijective_of_isIso _).1
  rw [eq_modTwoLocalGenerator_iff_ne_zero]
  exact fun h0 ↦ modTwoLocalGenerator_ne_zero hn x.as (hinj (h0.trans (map_zero _).symm))

end LocalGenerator

section FundamentalClass

variable (M : Type) {E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

section Helpers

variable {M}

private def toModTwoLocalHomology (x : M) :
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).obj (TopCat.of M)) →ₗ[ZMod 2]
      TauCeti.localHomology (A := ModuleCat.{0} (ZMod 2))
        (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) ({x} : Set M) n :=
  ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
      (C := ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) n ≫
    TauCeti.localHomologyRestriction (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
      (subset_univ {x}) n).hom

omit [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] in
private theorem toModTwoLocalHomology_apply (x : M)
    (γ : (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).obj (TopCat.of M))) :
    toModTwoLocalHomology x γ =
      TauCeti.localHomologyRestriction (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
        (subset_univ {x}) n
        (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
          (C := ModuleCat.{0} (ZMod 2))
          (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) n).hom γ) := rfl

omit [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] in
private theorem isIso_singularHomologyπ_compl_univ (n : ℕ) :
    IsIso ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
      (C := ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) n) := by
  have : IsEmpty (TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).snd := by
    simp only [compl_univ]
    exact inferInstanceAs (IsEmpty (∅ : Set M))
  infer_instance

private theorem existsUnique_modTwoFundamentalClass [CompactSpace M]
    (hn : Module.finrank ℝ E = n) :
    ∃! γ : (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).obj (TopCat.of M)), ∀ x : M,
      TauCeti.localHomologyRestriction (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
        (subset_univ {x}) n
        (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
          (C := ModuleCat.{0} (ZMod 2))
          (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) n).hom γ) = modTwoLocalGenerator hn x := by
  let R₀ := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))
  obtain ⟨β, hβ, huniq⟩ := TauCeti.existsUnique_localHomologyRestriction_eq_of_invariant R₀ hn
    isCompact_univ (fun x : M ↦ modTwoLocalGenerator hn x)
    fun f ↦ localHomologyTransport_modTwoLocalGenerator hn f
  have : IsIso ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
      (C := ModuleCat.{0} (ZMod 2)) R₀ n) := isIso_singularHomologyπ_compl_univ n
  let e := asIso ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
    (C := ModuleCat.{0} (ZMod 2)) R₀ n)
  refine ⟨e.inv β, fun x ↦ ?_, fun δ hδ ↦ ?_⟩
  · have he : e.hom (e.inv β) = β := e.inv_hom_id_apply β
    exact (congrArg _ he).trans (hβ x (mem_univ x))
  · apply ((ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance).1
    exact (huniq (e.hom δ) (fun x _ ↦ hδ x)).trans (e.inv_hom_id_apply β).symm

end Helpers

/-- The **mod-two fundamental class** `[M]₂` of a compact Hausdorff `n`-manifold `M` (requiring
no orientability assumption). -/
def modTwoFundamentalClass [CompactSpace M] (hn : Module.finrank ℝ E = n) :
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).obj (TopCat.of M)) :=
  (existsUnique_modTwoFundamentalClass (M := M) hn).exists.choose

section FundamentalClassProps

variable {M}

/-- Restricting the mod-two fundamental class `[M]₂` to `Hₙ(M, M ∖ {x}; ULift (ZMod 2))` yields
`modTwoLocalGenerator hn x` for every `x : M`. -/
theorem localHomologyRestriction_singularHomologyπ_modTwoFundamentalClass [CompactSpace M]
    (hn : Module.finrank ℝ E = n) (x : M) :
    TauCeti.localHomologyRestriction (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
      (subset_univ {x}) n
      (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
        (C := ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) n).hom
        (modTwoFundamentalClass M hn)) = modTwoLocalGenerator hn x :=
  (existsUnique_modTwoFundamentalClass (M := M) hn).exists.choose_spec x

/-- Uniqueness of the mod-two fundamental class: any class restricting to
`modTwoLocalGenerator hn x` at every point `x : M` equals `modTwoFundamentalClass M hn`. -/
theorem eq_modTwoFundamentalClass [CompactSpace M] (hn : Module.finrank ℝ E = n)
    {γ : (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).obj (TopCat.of M))}
    (hγ : ∀ x : M, TauCeti.localHomologyRestriction
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) (subset_univ {x}) n
      (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
        (C := ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) n).hom γ) =
      modTwoLocalGenerator hn x) :
    γ = modTwoFundamentalClass M hn :=
  (existsUnique_modTwoFundamentalClass (M := M) hn).unique hγ
    (localHomologyRestriction_singularHomologyπ_modTwoFundamentalClass hn)

/-- The mod-two fundamental class of a nonempty compact Hausdorff `n`-manifold is nonzero. -/
theorem modTwoFundamentalClass_ne_zero [CompactSpace M] [Nonempty M]
    (hn : Module.finrank ℝ E = n) : modTwoFundamentalClass M hn ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  intro h0
  have hx := localHomologyRestriction_singularHomologyπ_modTwoFundamentalClass (M := M) hn x
  rw [← toModTwoLocalHomology_apply, h0, map_zero] at hx
  exact modTwoLocalGenerator_ne_zero hn x hx.symm

private theorem bijective_toSpanSingleton_modTwoFundamentalClass [CompactSpace M]
    [ConnectedSpace M] (hn : Module.finrank ℝ E = n) :
    Function.Bijective (LinearMap.toSpanSingleton (ZMod 2) _ (modTwoFundamentalClass M hn)) := by
  let R₀ := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := M)
  have hπ : IsIso ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
      (C := ModuleCat.{0} (ZMod 2)) R₀ n) := isIso_singularHomologyπ_compl_univ n
  have hinj_loc : Function.Injective (toModTwoLocalHomology (M := M) (n := n) x) := fun γ δ h ↦
    ((ConcreteCategory.isIso_iff_bijective _).1 hπ).1
      (TauCeti.localHomologySystemCone_π_app_injective R₀ hn (FundamentalGroupoid.mk x) h)
  have hx (c : ZMod 2) :
      toModTwoLocalHomology x (c • modTwoFundamentalClass M hn) =
        c • modTwoLocalGenerator hn x := by
    rw [map_smul, toModTwoLocalHomology_apply,
      localHomologyRestriction_singularHomologyπ_modTwoFundamentalClass]
  refine ⟨fun c₁ c₂ h ↦ smul_modTwoLocalGenerator_injective hn x ?_, fun γ ↦ ?_⟩
  · change c₁ • modTwoLocalGenerator hn x = c₂ • modTwoLocalGenerator hn x
    rw [← hx c₁, ← hx c₂]; exact congrArg (toModTwoLocalHomology x) h
  · obtain ⟨c, hc⟩ := exists_eq_smul_modTwoLocalGenerator hn x (toModTwoLocalHomology x γ)
    exact ⟨c, hinj_loc ((hx c).trans hc.symm)⟩

end FundamentalClassProps

/-- **Top mod-two homology isomorphism for closed connected manifolds.** -/
def modTwoFundamentalClassEquiv [CompactSpace M] [ConnectedSpace M]
    (hn : Module.finrank ℝ E = n) :
    ZMod 2 ≃ₗ[ZMod 2]
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).obj (TopCat.of M)) :=
  LinearEquiv.ofBijective _ (bijective_toSpanSingleton_modTwoFundamentalClass (M := M) hn)

section EquivProps

variable {M}

/-- Evaluation of `modTwoFundamentalClassEquiv M hn` at `c : ZMod 2`. -/
@[simp]
theorem modTwoFundamentalClassEquiv_apply [CompactSpace M] [ConnectedSpace M]
    (hn : Module.finrank ℝ E = n) (c : ZMod 2) :
    modTwoFundamentalClassEquiv M hn c = c • modTwoFundamentalClass M hn := by rfl

/-- Applying the inverse of `modTwoFundamentalClassEquiv M hn` to `[M]₂` gives `1 : ZMod 2`. -/
@[simp]
theorem modTwoFundamentalClassEquiv_symm_modTwoFundamentalClass [CompactSpace M]
    [ConnectedSpace M] (hn : Module.finrank ℝ E = n) :
    (modTwoFundamentalClassEquiv M hn).symm (modTwoFundamentalClass M hn) = 1 := by
  apply (modTwoFundamentalClassEquiv M hn).injective
  simp

/-- Every nonzero top mod-two homology class on a compact connected `n`-manifold equals `[M]₂`. -/
theorem eq_modTwoFundamentalClass_of_ne_zero [CompactSpace M] [ConnectedSpace M]
    (hn : Module.finrank ℝ E = n)
    {γ : (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).obj (TopCat.of M))}
    (hγ : γ ≠ 0) : γ = modTwoFundamentalClass M hn := by
  obtain ⟨d, rfl⟩ := (modTwoFundamentalClassEquiv M hn).surjective γ
  rcases zmod_two_eq_zero_or_one d with rfl | rfl
  · exact (hγ (by simp)).elim
  · simp

end EquivProps

end FundamentalClass

private theorem subsingleton_of_finrank_eq_zero (Z E₀ : Type) [TopologicalSpace Z] [T2Space Z]
    [ConnectedSpace Z] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [ChartedSpace E₀ Z] (hE₀ : Module.finrank ℝ E₀ = 0) : Subsingleton Z := by
  have : Subsingleton E₀ := Module.finrank_zero_iff.1 hE₀
  refine ⟨fun x y ↦ ?_⟩
  have hsrc : (chartAt E₀ x).source = {x} := subset_antisymm
    (fun z hz ↦ mem_singleton_iff.2
      ((chartAt E₀ x).injOn hz (mem_chart_source E₀ x) (Subsingleton.elim _ _)))
    (singleton_subset_iff.2 (mem_chart_source E₀ x))
  have hclopen : IsClopen ({x} : Set Z) :=
    ⟨isClosed_singleton, hsrc ▸ (chartAt E₀ x).open_source⟩
  have huniv : ({x} : Set Z) = Set.univ := hclopen.eq_univ ⟨x, mem_singleton x⟩
  exact (mem_singleton_iff.1 (huniv.symm ▸ mem_univ y)).symm

section Degree

variable {M N P X Y E F G : Type}
  [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [TopologicalSpace P] [T2Space P] [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G P] {n : ℕ}

/-- Pushforward `f_* [M]₂` of `modTwoFundamentalClass M hn` along `f : C(M, X)`. -/
def mapModTwoFundamentalClass [CompactSpace M] (hn : Module.finrank ℝ E = n) (f : C(M, X)) :
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).obj (TopCat.of X)) :=
  (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
    (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).map (TopCat.ofHom f)).hom
    (modTwoFundamentalClass M hn)

/-- Definitional unfolding of `mapModTwoFundamentalClass`. -/
theorem mapModTwoFundamentalClass_def [CompactSpace M] (hn : Module.finrank ℝ E = n)
    (f : C(M, X)) :
    mapModTwoFundamentalClass hn f =
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).map (TopCat.ofHom f)).hom
        (modTwoFundamentalClass M hn) := by rfl

/-- Pushforward of `[M]₂` along `ContinuousMap.id M` equals `[M]₂`. -/
@[simp]
theorem mapModTwoFundamentalClass_id [CompactSpace M] (hn : Module.finrank ℝ E = n) :
    mapModTwoFundamentalClass hn (ContinuousMap.id M) = modTwoFundamentalClass M hn := by
  rw [mapModTwoFundamentalClass_def, TopCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl

/-- Functoriality of pushforward `mapModTwoFundamentalClass` under composition. -/
theorem mapModTwoFundamentalClass_comp [CompactSpace M] (hn : Module.finrank ℝ E = n)
    (g : C(X, Y)) (f : C(M, X)) :
    mapModTwoFundamentalClass hn (g.comp f) =
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).map (TopCat.ofHom g)).hom
        (mapModTwoFundamentalClass hn f) := by
  rw [mapModTwoFundamentalClass_def, mapModTwoFundamentalClass_def, TopCat.ofHom_comp,
    CategoryTheory.Functor.map_comp]
  rfl

/-- Homotopy invariance of the pushforward `mapModTwoFundamentalClass`. -/
theorem mapModTwoFundamentalClass_eq_of_homotopic [CompactSpace M] (hn : Module.finrank ℝ E = n)
    {f g : C(M, X)} (h : f.Homotopic g) :
    mapModTwoFundamentalClass hn f = mapModTwoFundamentalClass hn g := by
  rw [mapModTwoFundamentalClass_def, mapModTwoFundamentalClass_def]
  congr 2
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (C := ModuleCat.{0} (ZMod 2)) (f := TopCat.ofHom f) (g := TopCat.ofHom g) h.some _ n

/-- The **mod-two topological degree** `deg₂(f) ∈ ZMod 2` of `f : C(M, N)` between compact
Hausdorff `n`-manifolds (totalized to `0` when `N` is disconnected or empty). -/
def modTwoDegree [CompactSpace M] [CompactSpace N] (hE : Module.finrank ℝ E = n)
    (hF : Module.finrank ℝ F = n) (f : C(M, N)) : ZMod 2 :=
  dite (ConnectedSpace N) (h := Classical.dec _)
    (fun _ ↦ (modTwoFundamentalClassEquiv N hF).symm (mapModTwoFundamentalClass hE f))
    (fun _ ↦ 0)

/-- Definitional unfolding of `modTwoDegree`. -/
theorem modTwoDegree_def [CompactSpace M] [CompactSpace N] (hE : Module.finrank ℝ E = n)
    (hF : Module.finrank ℝ F = n) (f : C(M, N)) :
    modTwoDegree hE hF f =
      dite (ConnectedSpace N) (h := Classical.dec _)
        (fun _ ↦ (modTwoFundamentalClassEquiv N hF).symm (mapModTwoFundamentalClass hE f))
        (fun _ ↦ 0) := by rfl

/-- Expression of `modTwoDegree` via `modTwoFundamentalClassEquiv` when `N` is connected. -/
theorem modTwoDegree_eq_symm_apply [CompactSpace M] [CompactSpace N] [ConnectedSpace N]
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n) (f : C(M, N)) :
    modTwoDegree hE hF f =
      (modTwoFundamentalClassEquiv N hF).symm (mapModTwoFundamentalClass hE f) := by
  rw [modTwoDegree_def, dite_eq_left_of_eq_true (eq_true ‹ConnectedSpace N›)]

private theorem modTwoDegree_of_not_connectedSpace [CompactSpace M] [CompactSpace N]
    (hN : ¬ ConnectedSpace N) (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (f : C(M, N)) : modTwoDegree hE hF f = 0 := by
  rw [modTwoDegree_def, dite_eq_right_of_eq_false (eq_false hN)]

/-- The mod-two degree vanishes when the codomain `N` is empty. -/
@[simp]
theorem modTwoDegree_of_isEmpty [CompactSpace M] [CompactSpace N] [IsEmpty N]
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n) (f : C(M, N)) :
    modTwoDegree hE hF f = 0 :=
  modTwoDegree_of_not_connectedSpace (fun h ↦ isEmpty_iff.1 ‹IsEmpty N› h.toNonempty.some)
    hE hF f

/-- **Characterizing formula for the mod-two degree**: `f_* [M]₂ = modTwoDegree hE hF f • [N]₂`. -/
theorem map_modTwoFundamentalClass_eq_modTwoDegree_smul [CompactSpace M] [CompactSpace N]
    [ConnectedSpace N] (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (f : C(M, N)) :
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).map (TopCat.ofHom f)).hom
      (modTwoFundamentalClass M hE) =
      modTwoDegree hE hF f • modTwoFundamentalClass N hF := by
  rw [← mapModTwoFundamentalClass_def, modTwoDegree_eq_symm_apply,
    ← modTwoFundamentalClassEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Characterization `modTwoDegree hE hF f = c ↔ f_* [M]₂ = c • [N]₂` for connected `N`. -/
theorem modTwoDegree_eq_iff [CompactSpace M] [CompactSpace N] [ConnectedSpace N]
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n) (f : C(M, N)) {c : ZMod 2} :
    modTwoDegree hE hF f = c ↔
      mapModTwoFundamentalClass hE f = c • modTwoFundamentalClass N hF := by
  rw [mapModTwoFundamentalClass_def, map_modTwoFundamentalClass_eq_modTwoDegree_smul hE hF f]
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ (modTwoFundamentalClassEquiv N hF).injective ?_⟩
  simpa only [modTwoFundamentalClassEquiv_apply] using h

/-- The identity map on a compact connected `n`-manifold has mod-two degree `1`. -/
@[simp]
theorem modTwoDegree_id [CompactSpace M] [ConnectedSpace M] (hE : Module.finrank ℝ E = n) :
    modTwoDegree hE hE (ContinuousMap.id M) = 1 := by
  rw [modTwoDegree_eq_iff, mapModTwoFundamentalClass_id, one_smul]

/-- **Multiplicativity of the mod-two degree under composition.** -/
theorem modTwoDegree_comp [CompactSpace M] [CompactSpace N] [CompactSpace P]
    [ConnectedSpace N] [ConnectedSpace P]
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n) (hG : Module.finrank ℝ G = n)
    (g : C(N, P)) (f : C(M, N)) :
    modTwoDegree hE hG (g.comp f) = modTwoDegree hF hG g * modTwoDegree hE hF f := by
  rw [modTwoDegree_eq_iff, mapModTwoFundamentalClass_comp, mapModTwoFundamentalClass_def,
    map_modTwoFundamentalClass_eq_modTwoDegree_smul hE hF f, map_smul,
    map_modTwoFundamentalClass_eq_modTwoDegree_smul hF hG g, smul_smul, mul_comm]

/-- **Homotopy invariance of the mod-two degree.** -/
theorem modTwoDegree_eq_of_homotopic [CompactSpace M] [CompactSpace N]
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n) {f g : C(M, N)}
    (h : f.Homotopic g) : modTwoDegree hE hF f = modTwoDegree hE hF g := by
  by_cases hN : ConnectedSpace N
  · rw [modTwoDegree_eq_symm_apply, modTwoDegree_eq_symm_apply,
      mapModTwoFundamentalClass_eq_of_homotopic hE h]
  · rw [modTwoDegree_of_not_connectedSpace hN, modTwoDegree_of_not_connectedSpace hN]

/-- Every homeomorphism between compact connected `n`-manifolds has mod-two degree `1`. -/
@[simp]
theorem modTwoDegree_homeomorph [CompactSpace M] [ConnectedSpace M] [CompactSpace N]
    [ConnectedSpace N] (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (e : M ≃ₜ N) : modTwoDegree hE hF (e : C(M, N)) = 1 := by
  have hcomp : ((e.symm : C(N, M)).comp (e : C(M, N))) = ContinuousMap.id M := by
    ext x; exact e.symm_apply_apply x
  have hmul : modTwoDegree hF hE (e.symm : C(N, M)) * modTwoDegree hE hF (e : C(M, N)) = 1 := by
    rw [← modTwoDegree_comp hE hF hE (e.symm : C(N, M)) (e : C(M, N)), hcomp, modTwoDegree_id]
  have hne : modTwoDegree hE hF (e : C(M, N)) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  rcases zmod_two_eq_zero_or_one (modTwoDegree hE hF (e : C(M, N))) with hd | hd
  · exact (hne hd).elim
  · exact hd

private theorem singularHomologyπ_mapModTwoFundamentalClass [CompactSpace M]
    (hn : Module.finrank ℝ E = n) (f : C(M, X)) :
    ((TopPair.ofSubset ((univ : Set (TopCat.of X))ᶜ)).singularHomologyπ
      (C := ModuleCat.{0} (ZMod 2))
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) n).hom (mapModTwoFundamentalClass hn f) =
      TauCeti.localHomologyMap (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) f (subset_univ _) n
        (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
          (C := ModuleCat.{0} (ZMod 2))
          (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) n).hom (modTwoFundamentalClass M hn)) := by
  let R₀ := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))
  let φ : TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ) ⟶
      TopPair.ofSubset ((univ : Set (TopCat.of X))ᶜ) :=
    TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of X)
      (B := (univ : Set (TopCat.of M))ᶜ) (B' := (univ : Set (TopCat.of X))ᶜ)
      (TopCat.ofHom f) fun _ hx ↦ (hx (mem_univ _)).elim
  have hnat := TopPair.singularHomologyπ_naturality φ R₀ n
  have hfst : TopPair.Hom.fst φ = TopCat.ofHom f := TopPair.ofSubsetMap_fst _ _
  have h := congrArg (fun ψ ↦ ψ.hom (modTwoFundamentalClass M hn)) hnat
  rw [hfst] at h
  rw [TauCeti.localHomologyMap_def, mapModTwoFundamentalClass_def,
    TauCeti.singularHomologyFunctor_obj_map]
  exact h

/-- If `y : N` lies outside the range of `f : C(M, N)`, then `modTwoDegree hE hF f = 0`. -/
theorem modTwoDegree_eq_zero_of_notMem_range [CompactSpace M] [CompactSpace N]
    [ConnectedSpace N] (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (f : C(M, N)) {y : N} (hy : y ∉ Set.range f) : modTwoDegree hE hF f = 0 := by
  let R₀ := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))
  have hsub : f ⁻¹' ({y} : Set N) ⊆ (∅ : Set M) := fun x hx ↦ (hy ⟨x, hx⟩).elim
  have hmap₀ : TauCeti.localHomologyMap R₀ f (subset_univ _) n ≫
      TauCeti.localHomologyRestriction R₀ (subset_univ {y}) n = 0 := by
    rw [TauCeti.localHomologyMap_comp_localHomologyRestriction,
      ← TauCeti.localHomologyRestriction_comp_localHomologyMap R₀ f (empty_subset univ) hsub n,
      (TauCeti.isZero_localHomology_empty R₀ n).eq_zero_of_src
        (TauCeti.localHomologyMap R₀ f _ n), Limits.comp_zero]
  have hloc : toModTwoLocalHomology y (mapModTwoFundamentalClass hE f) = 0 := by
    rw [toModTwoLocalHomology_apply, singularHomologyπ_mapModTwoFundamentalClass,
      ← ConcreteCategory.comp_apply, hmap₀]
    simp
  rw [mapModTwoFundamentalClass_def, map_modTwoFundamentalClass_eq_modTwoDegree_smul hE hF f,
    map_smul, toModTwoLocalHomology_apply,
    localHomologyRestriction_singularHomologyπ_modTwoFundamentalClass] at hloc
  rcases zmod_two_eq_zero_or_one (modTwoDegree hE hF f) with hd | hd
  · exact hd
  · rw [hd, one_smul] at hloc; exact (modTwoLocalGenerator_ne_zero hF y hloc).elim

/-- **Surjectivity of maps of nonzero mod-two degree.** -/
theorem surjective_of_modTwoDegree_ne_zero [CompactSpace M] [CompactSpace N] [ConnectedSpace N]
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n) {f : C(M, N)}
    (h : modTwoDegree hE hF f ≠ 0) : Function.Surjective f := fun y ↦ by
  by_contra hy; exact h (modTwoDegree_eq_zero_of_notMem_range hE hF f hy)

/-- **Constant maps in positive dimension have mod-two degree zero.** -/
@[simp]
theorem modTwoDegree_const_of_pos [CompactSpace M] [CompactSpace N] [ConnectedSpace N]
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n) (hn : 1 ≤ n) (y₀ : N) :
    modTwoDegree hE hF (ContinuousMap.const M y₀) = 0 := by
  have : Nontrivial F := Module.finrank_pos_iff.1 (by omega : 0 < Module.finrank ℝ F)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let φ := chartAt F y₀
  have hy₀ : y₀ ∈ φ.source := mem_chart_source F y₀
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 φ.open_target (φ y₀) (φ.map_source hy₀)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let c : ℝ := r / (2 * ‖v‖)
  have hc_pos : 0 < c := div_pos hr (mul_pos two_pos hv_pos)
  let w : F := φ y₀ + c • v
  have hw_mem : w ∈ φ.target := by
    apply hrt
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hc_pos.le]
    have hnorm : c * ‖v‖ = r / 2 := by
      dsimp [c]
      field_simp
    rw [hnorm]
    exact half_lt_self hr
  have hw_ne : w ≠ φ y₀ := fun heq ↦ by
    have hcv : c • v = 0 := by simpa [w] using sub_eq_zero.2 heq
    exact hv ((smul_eq_zero.1 hcv).resolve_left hc_pos.ne')
  have hnotMem : φ.symm w ∉ Set.range (ContinuousMap.const M y₀) := by
    rintro ⟨x, hx⟩
    exact hw_ne ((φ.right_inv hw_mem).symm.trans (congrArg φ hx.symm))
  exact modTwoDegree_eq_zero_of_notMem_range hE hF (ContinuousMap.const M y₀) hnotMem

/-- **Maps between connected `0`-manifolds have mod-two degree `1`.** -/
theorem modTwoDegree_of_finrank_eq_zero [CompactSpace M] [ConnectedSpace M] [CompactSpace N]
    [ConnectedSpace N] (hE : Module.finrank ℝ E = 0) (hF : Module.finrank ℝ F = 0)
    (f : C(M, N)) : modTwoDegree hE hF f = 1 := by
  have hsubM : Subsingleton M := subsingleton_of_finrank_eq_zero M E hE
  have hsubN : Subsingleton N := subsingleton_of_finrank_eq_zero N F hF
  obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := M)
  let e : M ≃ₜ N :=
    { toFun := f, invFun := fun _ ↦ x₀
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _
      continuous_toFun := f.continuous, continuous_invFun := continuous_const }
  have hf : f = (e : C(M, N)) := by ext x; rfl
  rw [hf, modTwoDegree_homeomorph]

/-- **The mod-two degree detects top-homology isomorphisms.** -/
theorem bijective_singularHomologyMap_iff_modTwoDegree_eq_one [CompactSpace M] [ConnectedSpace M]
    [CompactSpace N] [ConnectedSpace N] (hE : Module.finrank ℝ E = n)
    (hF : Module.finrank ℝ F = n) (f : C(M, N)) :
    Function.Bijective (ContinuousMap.singularHomologyMap (ZMod 2) n f) ↔
      modTwoDegree hE hF f = 1 := by
  let R₀ := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))
  let φ := (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
    R₀).map (TopCat.ofHom f)).hom
  have key : ⇑φ = modTwoFundamentalClassEquiv N hF ∘ (· * modTwoDegree hE hF f) ∘
      (modTwoFundamentalClassEquiv M hE).symm := by
    funext γ
    obtain ⟨c, rfl⟩ := (modTwoFundamentalClassEquiv M hE).surjective γ
    rw [Function.comp_apply, Function.comp_apply, LinearEquiv.symm_apply_apply,
      modTwoFundamentalClassEquiv_apply, modTwoFundamentalClassEquiv_apply, map_smul,
      map_modTwoFundamentalClass_eq_modTwoDegree_smul hE hF f, smul_smul]
  have hbij_lift : Function.Bijective φ ↔ modTwoDegree hE hF f = 1 := by
    rw [key, (modTwoFundamentalClassEquiv N hF).bijective.of_comp_iff',
      Function.Bijective.of_comp_iff _ (modTwoFundamentalClassEquiv M hE).symm.bijective]
    rcases zmod_two_eq_zero_or_one (modTwoDegree hE hF f) with hd | hd
    · rw [hd]
      exact ⟨fun h ↦ h.1 (by simp : (0 : ZMod 2) * 0 = 1 * 0), fun h ↦ (zero_ne_one h).elim⟩
    · rw [hd]
      have hid : (fun x : ZMod 2 ↦ x * 1) = id := funext mul_one
      rw [hid]; exact ⟨fun _ ↦ rfl, fun _ ↦ Function.bijective_id⟩
  let α := (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).mapIso
    (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).toModuleIso
  change Function.Bijective (((singularHomologyFunctor
    (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom f)) ↔ _
  rw [← hbij_lift, ← ConcreteCategory.isIso_iff_bijective, ← ConcreteCategory.isIso_iff_bijective]
  exact (NatIso.isIso_map_iff α (TopCat.ofHom f)).symm

end Degree

section Witnesses

/-- Orientable closed `1`-manifold witness: the identity map on `Circle` has mod-two degree `1`. -/
theorem modTwoDegree_id_circle :
    modTwoDegree (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1)
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1)
      (ContinuousMap.id Circle) = 1 :=
  modTwoDegree_id _

/-- Orientable `1`-manifold witness: every constant map on `Circle` has mod-two degree `0`. -/
theorem modTwoDegree_const_circle (z : Circle) :
    modTwoDegree (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1)
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1)
      (ContinuousMap.const Circle z) = 0 :=
  modTwoDegree_const_of_pos _ _ (le_refl 1) z

private theorem isEmpty_homologicalOrientation_of_isZero_singularHomology_int
    {X E₀ : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [ChartedSpace E₀ X]
    {k : ℕ} (hE₀ : Module.finrank ℝ E₀ = k)
    (hzero : Limits.IsZero (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) :
    IsEmpty (TauCeti.HomologicalOrientation X E₀ k) := by
  refine ⟨fun o ↦ ?_⟩
  let eCoeff := ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (TopCat.of X)
  have hsub : Subsingleton (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :=
    ModuleCat.isZero_iff_subsingleton.1 (hzero.of_iso eCoeff)
  exact one_ne_zero ((o.fundamentalClassEquiv hE₀).injective (hsub.elim _ _))

/-- Non-orientability of the real projective plane `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem isEmpty_homologicalOrientation_projectivization_two :
    IsEmpty (TauCeti.HomologicalOrientation (ℙ ℝ (Fin 3 → ℝ)) (Fin 2 → ℝ) 2) :=
  isEmpty_homologicalOrientation_of_isZero_singularHomology_int
    (Module.finrank_fin_fun ℝ : Module.finrank ℝ (Fin 2 → ℝ) = 2)
    (TauCeti.RealProjectiveSpace.isZero_singularHomology_projectivization_of_even
      (N := 2) (R := ℤ) (fun a b h ↦ by change a * 2 = b * 2 at h; omega) even_two two_ne_zero)

/-- Non-orientable `2`-manifold witness: `ℙ ℝ (Fin 3 → ℝ)` has mod-two identity degree `1`. -/
theorem modTwoDegree_id_projectivization_two :
    modTwoDegree (Module.finrank_fin_fun ℝ : Module.finrank ℝ (Fin 2 → ℝ) = 2)
      (Module.finrank_fin_fun ℝ : Module.finrank ℝ (Fin 2 → ℝ) = 2)
      (ContinuousMap.id (ℙ ℝ (Fin 3 → ℝ))) = 1 :=
  modTwoDegree_id _

/-- Joint concrete witness on `TauCeti.RealProjectiveSpace 2`: its standard affine-chart atlas
makes it a compact connected Hausdorff `2`-manifold with no integral `HomologicalOrientation`
whose identity map nonetheless has mod-two topological degree `1 : ZMod 2`. -/
theorem exists_chartedSpace_realProjectiveSpace_two_modTwoDegree_id_eq_one :
    ∃ cs : ChartedSpace (Fin 2 → ℝ) (TauCeti.RealProjectiveSpace 2),
      let _ := cs
      IsEmpty (TauCeti.HomologicalOrientation (TauCeti.RealProjectiveSpace 2) (Fin 2 → ℝ) 2) ∧
        modTwoDegree (Module.finrank_fin_fun ℝ : Module.finrank ℝ (Fin 2 → ℝ) = 2)
          (Module.finrank_fin_fun ℝ : Module.finrank ℝ (Fin 2 → ℝ) = 2)
          (ContinuousMap.id (TauCeti.RealProjectiveSpace 2)) = 1 := by
  let cs : ChartedSpace (Fin 2 → ℝ) (TauCeti.RealProjectiveSpace 2) :=
    (TauCeti.RealProjectiveSpace.homeomorphProjectivization 2).symm.chartedSpace
  refine ⟨cs, ?_⟩
  let _ : ChartedSpace (Fin 2 → ℝ) (TauCeti.RealProjectiveSpace 2) := cs
  exact ⟨isEmpty_homologicalOrientation_of_isZero_singularHomology_int
    (Module.finrank_fin_fun ℝ : Module.finrank ℝ (Fin 2 → ℝ) = 2)
    (TauCeti.RealProjectiveSpace.isZero_singularHomology_int_of_even
      (N := 2) even_two two_ne_zero), modTwoDegree_id _⟩

end Witnesses

end PaperLib.AlgebraicTopology
