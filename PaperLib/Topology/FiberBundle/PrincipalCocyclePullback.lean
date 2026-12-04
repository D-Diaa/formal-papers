/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FiberBundle.GroupCocycle.Mobius
public import TauCeti.Topology.FiberBundle.Associated.Map
public import TauCeti.Topology.FiberBundle.Associated.Pullback

/-!
# Topological Principal Bundles, Čech Transition Cocycles, Pullback, and Associated Bundles

This module provides a unified, universe-polymorphic foundation for topological principal
`G`-bundles, Čech transition `1`-cocycles and coboundary equivalence, Steenrod gluing
constructions, global-section triviality criteria, functorial pullback along continuous base
maps, and balanced-product associated fiber bundles `P ×_G F`, built on top of `Mathlib`,
`TauCeti`, and `PaperLib` fiber-bundle carriers.

## Main definitions

* `PaperLib.AlgebraicTopology.FiberBundle.TransitionCocycle`: Čech transition `1`-cocycles
  `g : ι → ι → B → G` on a cover `U : ι → Set B`, with identity (`id`), continuous base pullback
  (`pullback`), group-homomorphism pushforward (`map`), cover refinement (`refine`), coboundary
  equivalence (`IsCohomologous`), and Čech cohomology class (`toCechClass`).
* `PaperLib.AlgebraicTopology.FiberBundle.PrincipalGBundle`: bundled interface for topological
  principal `G`-bundles (over `TauCeti.PrincipalBundle`), Steenrod gluing
  (`TransitionCocycle.gluedCore`, `TransitionCocycle.gluedBundle`, `PrincipalGBundle.ofCocycle`),
  coboundary bundle isomorphisms (`TransitionCocycle.coboundaryHomeomorph`,
  `TransitionCocycle.coboundaryEquiv`), and extraction from atlas trivializations
  (`TransitionCocycle.ofTrivializations`, `TransitionCocycle.ofTrivializationsOfBaseSetEq`).
* `PaperLib.AlgebraicTopology.FiberBundle.pullbackIdHomeomorph`,
  `PaperLib.AlgebraicTopology.FiberBundle.pullbackCompHomeomorph`,
  `PaperLib.AlgebraicTopology.FiberBundle.pullbackFiberHomeomorph`,
  `PaperLib.AlgebraicTopology.FiberBundle.principalBundlePullbackIdEquiv`,
  `PaperLib.AlgebraicTopology.FiberBundle.principalBundlePullbackCompEquiv`: canonical
  pullback homeomorphisms and principal-bundle equivalences.
* `PaperLib.AlgebraicTopology.FiberBundle.associatedFiberBundleEquivAt`,
  `PaperLib.AlgebraicTopology.FiberBundle.associatedFiberBundlePullbackStep`,
  `PaperLib.AlgebraicTopology.FiberBundle.associatedFiberBundlePullbackCompHomeomorph`,
  `PaperLib.AlgebraicTopology.FiberBundle.associatedFiberBundlePullbackFiberHomeomorph`:
  comparison and covariance homeomorphisms for associated-bundle pullbacks.
* `PaperLib.AlgebraicTopology.FiberBundle.mobiusTransitionCocycle`,
  `PaperLib.AlgebraicTopology.FiberBundle.mobiusPrincipalGBundle`,
  `PaperLib.AlgebraicTopology.FiberBundle.coboundarySignCocycle`: concrete circle cocycle and
  principal-bundle constructions on `AddCircle (1 : ℝ)` and `ℤˣ`.

## Main results

* `PaperLib.AlgebraicTopology.FiberBundle.TransitionCocycle.apply_self`,
  `PaperLib.AlgebraicTopology.FiberBundle.TransitionCocycle.apply_symm`,
  `PaperLib.AlgebraicTopology.FiberBundle.TransitionCocycle.eq_mul_inv`,
  `PaperLib.AlgebraicTopology.FiberBundle.TransitionCocycle.isCohomologous_refine`,
  `PaperLib.AlgebraicTopology.FiberBundle.TransitionCocycle.mk_eq_one_iff`: cocycle algebra,
  refinement coherence, and coboundary triviality characterization.
* `PaperLib.AlgebraicTopology.FiberBundle.TransitionCocycle.gluedBundle_equiv_iff_isCohomologous`,
  `PaperLib.AlgebraicTopology.FiberBundle.TransitionCocycle.ofTrivializationsGluedEquiv`:
  Steenrod classification of glued bundles up to coboundary and reconstruction from atlas charts.
* `PaperLib.AlgebraicTopology.FiberBundle.principalBundle_trivial_iff_globalSection`,
  `PaperLib.AlgebraicTopology.FiberBundle.PrincipalGBundle.trivial_iff_globalSection`,
  `PaperLib.AlgebraicTopology.FiberBundle.principalBundle_pullback_trivial_of_trivial`,
  `PaperLib.AlgebraicTopology.FiberBundle.principalBundle_pullback_const_trivial`, and
  `TransitionCocycle.gluedBundle_trivial_iff_isCohomologous_id`:
  global-section triviality criteria and pullback triviality theorems.
* `PaperLib.AlgebraicTopology.FiberBundle.associatedFiberBundle_pullback_functorial`,
  `PaperLib.AlgebraicTopology.FiberBundle.associatedFiberBundle_pullback_id_mk`,
  `PaperLib.AlgebraicTopology.FiberBundle.associatedFiberBundle_pullback_map_comm`,
  `PaperLib.AlgebraicTopology.FiberBundle.associatedFiberBundle_pullback_homeomorph_comm`:
  composition and identity functoriality and fiber covariance for associated-bundle pullbacks.
* `PaperLib.AlgebraicTopology.FiberBundle.not_isCohomologous_mobius_id`,
  `PaperLib.AlgebraicTopology.FiberBundle.not_exists_transitionCocycle_constNegOne`,
  `PaperLib.AlgebraicTopology.FiberBundle.coboundarySignCocycle_ne_id_and_isCohomologous`,
  `PaperLib.AlgebraicTopology.FiberBundle.mobiusPrincipalGBundle_not_trivial`,
  `PaperLib.AlgebraicTopology.FiberBundle.mobiusPrincipalGBundle_pullback_const_trivial`:
  non-triviality, negative sharpness, and constant-pullback trivialization witnesses.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton Mathematical Series, vol. 14,
  Princeton University Press, 1951, doi:10.1515/9781400883875.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics, vol. 20, Springer,
  1994, doi:10.1007/978-1-4757-2261-1.

## Tags

principal bundle, transition cocycle, Cech cohomology, Steenrod gluing, pullback,
associated bundle, Mobius bundle
-/

public section

universe u v v' w

open Bundle MulOpposite Set Topology

namespace PaperLib.AlgebraicTopology.FiberBundle

/-! ### Section 1: Čech Transition `1`-Cocycles and Coboundary Equivalence -/

/-- A continuous Čech transition `1`-cocycle with values in a topological group `G` relative to a
family of subsets `U : ι → Set B` of a topological space `B`.

The cocycle identity follows the coordinate-change convention
`g j k b * g i j b = g i k b` on triple overlaps `U i ∩ U j ∩ U k`. -/
structure TransitionCocycle (G : Type*) [Group G] [TopologicalSpace G]
    {ι B : Type*} [TopologicalSpace B] (U : ι → Set B) where
  /-- Transition function `g i j : B → G` on overlaps `U i ∩ U j`. -/
  g : ι → ι → B → G
  /-- Triple-overlap cocycle identity `g j k b * g i j b = g i k b`. -/
  cocycle : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → g j k b * g i j b = g i k b
  /-- Continuity of each transition map on its double overlap `U i ∩ U j`. -/
  continuousOn : ∀ i j, ContinuousOn (g i j) (U i ∩ U j)

namespace TransitionCocycle

/-- The trivial (identity) transition `1`-cocycle sending every overlap to `1 : G`. -/
def id (G : Type*) [Group G] [TopologicalSpace G]
    {ι B : Type*} [TopologicalSpace B] (U : ι → Set B) : TransitionCocycle G U where
  g _ _ _ := 1
  cocycle _ _ _ _ _ := mul_one 1
  continuousOn _ _ := continuousOn_const

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {ι B : Type*} [TopologicalSpace B] {U : ι → Set B}

/-- Extensionality for `TransitionCocycle`: two transition cocycles are equal iff their
underlying transition functions agree everywhere. -/
@[ext]
theorem ext {c c' : TransitionCocycle G U} (h : ∀ i j b, c.g i j b = c'.g i j b) :
    c = c' := by
  cases c
  cases c'
  congr
  funext i j b
  exact h i j b

/-- View a `TransitionCocycle` as a `TauCeti.IsContinuousGroupCocycle` predicate. -/
theorem toIsContinuousGroupCocycle (c : TransitionCocycle G U) :
    TauCeti.IsContinuousGroupCocycle U c.g :=
  TauCeti.isContinuousGroupCocycle_iff.mpr ⟨c.cocycle, c.continuousOn⟩

/-- Package a function satisfying `TauCeti.IsContinuousGroupCocycle` as a `TransitionCocycle`. -/
def ofIsContinuousGroupCocycle {f : ι → ι → B → G}
    (hf : TauCeti.IsContinuousGroupCocycle U f) : TransitionCocycle G U where
  g := f
  cocycle := hf.mul_eq
  continuousOn := hf.continuousOn

/-- Underlying transition function of `ofIsContinuousGroupCocycle`. -/
@[simp]
theorem ofIsContinuousGroupCocycle_g {f : ι → ι → B → G}
    (hf : TauCeti.IsContinuousGroupCocycle U f) (i j : ι) (b : B) :
    (ofIsContinuousGroupCocycle hf).g i j b = f i j b := (rfl)

/-- Diagonal normalization: `c.g i i b = 1` for `b ∈ U i`. -/
@[simp]
theorem apply_self (c : TransitionCocycle G U) (i : ι) {b : B} (hb : b ∈ U i) :
    c.g i i b = 1 :=
  c.toIsContinuousGroupCocycle.self i hb

/-- Antisymmetry on overlaps: `c.g j i b = (c.g i j b)⁻¹` for `b ∈ U i ∩ U j`. -/
theorem apply_symm (c : TransitionCocycle G U) (i j : ι) {b : B} (hb : b ∈ U i ∩ U j) :
    c.g j i b = (c.g i j b)⁻¹ :=
  c.toIsContinuousGroupCocycle.symm i j hb

/-- Factorization of a transition cocycle on triple overlaps:
`c.g i j b = c.g a j b * (c.g a i b)⁻¹`. -/
theorem eq_mul_inv (c : TransitionCocycle G U) {a i j : ι} {b : B}
    (hb : b ∈ U a ∩ U i ∩ U j) :
    c.g i j b = c.g a j b * (c.g a i b)⁻¹ :=
  c.toIsContinuousGroupCocycle.eq_mul_inv hb

/-- Evaluation of the trivial transition cocycle. -/
@[simp]
theorem id_g (i j : ι) (b : B) : (id G U).g i j b = 1 := (rfl)

/-- Pull back a transition `1`-cocycle along a continuous base map `f : C(B', B)`. -/
def pullback {B' : Type*} [TopologicalSpace B']
    (c : TransitionCocycle G U) (f : C(B', B)) :
    TransitionCocycle G (fun i ↦ f ⁻¹' U i) where
  g i j b' := c.g i j (f b')
  cocycle i j k b' hb' := c.cocycle i j k (f b') hb'
  continuousOn i j := (c.continuousOn i j).comp f.continuous.continuousOn (fun _ hb' ↦ hb')

/-- Evaluation of a pulled-back transition cocycle. -/
@[simp]
theorem pullback_g {B' : Type*} [TopologicalSpace B']
    (c : TransitionCocycle G U) (f : C(B', B)) (i j : ι) (b' : B') :
    (c.pullback f).g i j b' = c.g i j (f b') := (rfl)

/-- Pulling back a transition cocycle along the identity map leaves it unchanged. -/
@[simp]
theorem pullback_id (c : TransitionCocycle G U) :
    c.pullback (ContinuousMap.id B) = c := by
  ext _ _ _
  rfl

/-- Functoriality of cocycle pullback under composition of continuous base maps. -/
@[simp]
theorem pullback_comp {B' B'' : Type*} [TopologicalSpace B'] [TopologicalSpace B'']
    (c : TransitionCocycle G U) (f : C(B', B)) (g : C(B'', B')) :
    (c.pullback f).pullback g = c.pullback (f.comp g) := by
  ext _ _ _
  rfl

/-- Pulling back the trivial transition cocycle yields the trivial transition cocycle. -/
@[simp]
theorem id_pullback {B' : Type*} [TopologicalSpace B'] (f : C(B', B)) :
    (id G U).pullback f = id G (fun i ↦ f ⁻¹' U i) := by
  ext _ _ _
  rfl

/-- Push forward a transition `1`-cocycle along a continuous group homomorphism `φ : G →* H`. -/
def map {H : Type*} [Group H] [TopologicalSpace H]
    (c : TransitionCocycle G U) (φ : G →* H) (hφ : Continuous φ) :
    TransitionCocycle H U where
  g i j b := φ (c.g i j b)
  cocycle i j k b hb := by
    rw [← map_mul, c.cocycle i j k b hb]
  continuousOn i j := hφ.comp_continuousOn (c.continuousOn i j)

/-- Evaluation of a pushed-forward transition cocycle. -/
@[simp]
theorem map_g {H : Type*} [Group H] [TopologicalSpace H]
    (c : TransitionCocycle G U) (φ : G →* H) (hφ : Continuous φ) (i j : ι) (b : B) :
    (c.map φ hφ).g i j b = φ (c.g i j b) := (rfl)

/-- Pushing forward along the identity homomorphism leaves a cocycle unchanged. -/
@[simp]
theorem map_id (c : TransitionCocycle G U) :
    c.map (MonoidHom.id G) continuous_id = c := by
  ext _ _ _
  rfl

/-- Functoriality of cocycle pushforward under composition of continuous group homomorphisms. -/
@[simp]
theorem map_comp {H K : Type*} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
    (c : TransitionCocycle G U) (φ : G →* H) (hφ : Continuous φ)
    (ψ : H →* K) (hψ : Continuous ψ) :
    (c.map φ hφ).map ψ hψ = c.map (ψ.comp φ) (hψ.comp hφ) := by
  ext _ _ _
  rfl

/-- Pushing forward the trivial transition cocycle yields the trivial transition cocycle. -/
@[simp]
theorem id_map {H : Type*} [Group H] [TopologicalSpace H]
    (φ : G →* H) (hφ : Continuous φ) :
    (id G U).map φ hφ = id H U := by
  ext _ _ _
  exact map_one φ

/-- Pullback along a continuous base map commutes with pushforward along a continuous group
homomorphism. -/
theorem map_pullback {H B' : Type*} [Group H] [TopologicalSpace H] [TopologicalSpace B']
    (c : TransitionCocycle G U) (φ : G →* H) (hφ : Continuous φ) (f : C(B', B)) :
    (c.pullback f).map φ hφ = (c.map φ hφ).pullback f := by
  ext _ _ _
  rfl

/-- Restrict a transition `1`-cocycle along a cover refinement `τ : κ → ι` with
`∀ k, V k ⊆ U (τ k)`. -/
def refine {κ : Type*} {V : κ → Set B} (c : TransitionCocycle G U)
    (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) : TransitionCocycle G V where
  g k l := c.g (τ k) (τ l)
  cocycle k l m b hb := c.cocycle (τ k) (τ l) (τ m) b ⟨⟨hτ k hb.1.1, hτ l hb.1.2⟩, hτ m hb.2⟩
  continuousOn k l := (c.continuousOn (τ k) (τ l)).mono (inter_subset_inter (hτ k) (hτ l))

/-- Evaluation of a refined transition cocycle. -/
@[simp]
theorem refine_g {κ : Type*} {V : κ → Set B} (c : TransitionCocycle G U)
    (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (k l : κ) (b : B) :
    (c.refine τ hτ).g k l b = c.g (τ k) (τ l) b := (rfl)

/-- Coboundary equivalence of transition `1`-cocycles over the same cover `U`: there exists a
continuous gauge cochain `h : ι → B → G` on `U` such that
`c'.g i j b = (h j b)⁻¹ * c.g i j b * h i b` on every overlap `U i ∩ U j`. -/
def IsCohomologous (c c' : TransitionCocycle G U) : Prop :=
  ∃ h : ι → B → G, (∀ i, ContinuousOn (h i) (U i)) ∧
    ∀ i j b, b ∈ U i ∩ U j → c'.g i j b = (h j b)⁻¹ * c.g i j b * h i b

/-- Definitional unfolding of `TransitionCocycle.IsCohomologous`. -/
theorem isCohomologous_def (c c' : TransitionCocycle G U) :
    c.IsCohomologous c' =
      (∃ h : ι → B → G, (∀ i, ContinuousOn (h i) (U i)) ∧
        ∀ i j b, b ∈ U i ∩ U j → c'.g i j b = (h j b)⁻¹ * c.g i j b * h i b) := (rfl)

/-- Characterization of `TransitionCocycle.IsCohomologous`. -/
theorem isCohomologous_iff (c c' : TransitionCocycle G U) :
    c.IsCohomologous c' ↔
      ∃ h : ι → B → G, (∀ i, ContinuousOn (h i) (U i)) ∧
        ∀ i j b, b ∈ U i ∩ U j → c'.g i j b = (h j b)⁻¹ * c.g i j b * h i b :=
  Iff.rfl

/-- Compatibility of `TransitionCocycle.IsCohomologous` with
`TauCeti.IsContinuousCohomologous`. -/
theorem isCohomologous_iff_isContinuousCohomologous (c c' : TransitionCocycle G U) :
    c.IsCohomologous c' ↔ TauCeti.IsContinuousCohomologous U c.g c'.g :=
  (TauCeti.isContinuousCohomologous_iff (U := U) (c := c.g) (c' := c'.g)).symm

/-- Reflexivity of coboundary equivalence. -/
theorem IsCohomologous.refl (c : TransitionCocycle G U) : c.IsCohomologous c :=
  (isCohomologous_iff_isContinuousCohomologous c c).mpr
    (TauCeti.IsContinuousCohomologous.refl c.g)

/-- Symmetry of coboundary equivalence for a group with continuous inversion. -/
theorem IsCohomologous.symm [ContinuousInv G] {c c' : TransitionCocycle G U}
    (h : c.IsCohomologous c') : c'.IsCohomologous c :=
  (isCohomologous_iff_isContinuousCohomologous c' c).mpr
    ((isCohomologous_iff_isContinuousCohomologous c c').mp h).symm

/-- Transitivity of coboundary equivalence for a group with continuous multiplication. -/
theorem IsCohomologous.trans [ContinuousMul G] {c c' c'' : TransitionCocycle G U}
    (h : c.IsCohomologous c') (h' : c'.IsCohomologous c'') : c.IsCohomologous c'' :=
  (isCohomologous_iff_isContinuousCohomologous c c'').mpr
    (((isCohomologous_iff_isContinuousCohomologous c c').mp h).trans
      ((isCohomologous_iff_isContinuousCohomologous c' c'').mp h'))

/-- Pullback preserves coboundary equivalence. -/
theorem IsCohomologous.pullback {B' : Type*} [TopologicalSpace B']
    {c c' : TransitionCocycle G U} (h : c.IsCohomologous c') (f : C(B', B)) :
    (c.pullback f).IsCohomologous (c'.pullback f) :=
  (isCohomologous_iff_isContinuousCohomologous (c.pullback f) (c'.pullback f)).mpr
    (((isCohomologous_iff_isContinuousCohomologous c c').mp h).pullback f.continuous)

/-- Pushforward along a continuous group homomorphism preserves coboundary equivalence. -/
theorem IsCohomologous.map {H : Type*} [Group H] [TopologicalSpace H]
    {c c' : TransitionCocycle G U} (h : c.IsCohomologous c')
    (φ : G →* H) (hφ : Continuous φ) :
    (c.map φ hφ).IsCohomologous (c'.map φ hφ) :=
  (isCohomologous_iff_isContinuousCohomologous (c.map φ hφ) (c'.map φ hφ)).mpr
    (((isCohomologous_iff_isContinuousCohomologous c c').mp h).map φ hφ)

/-- Refinement preserves coboundary equivalence. -/
theorem IsCohomologous.refine {κ : Type*} {V : κ → Set B}
    {c c' : TransitionCocycle G U} (h : c.IsCohomologous c')
    (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) :
    (c.refine τ hτ).IsCohomologous (c'.refine τ hτ) :=
  (isCohomologous_iff_isContinuousCohomologous (c.refine τ hτ) (c'.refine τ hτ)).mpr
    (((isCohomologous_iff_isContinuousCohomologous c c').mp h).comp τ hτ)

/-- Any two refinements of the same transition cocycle to a finer cover are cohomologous. -/
theorem isCohomologous_refine {κ : Type*} {V : κ → Set B} (c : TransitionCocycle G U)
    (τ τ' : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (hτ' : ∀ k, V k ⊆ U (τ' k)) :
    (c.refine τ hτ).IsCohomologous (c.refine τ' hτ') :=
  (isCohomologous_iff_isContinuousCohomologous (c.refine τ hτ) (c.refine τ' hτ')).mpr
    (c.toIsContinuousGroupCocycle.isContinuousCohomologous_comp τ τ' hτ hτ')

/-- The Čech cohomology class in `TauCeti.TopologicalCechH1 G U` represented by a
`TransitionCocycle`. -/
def toCechClass [IsTopologicalGroup G] (c : TransitionCocycle G U) :
    TauCeti.TopologicalCechH1 G U :=
  TauCeti.TopologicalCechH1.mk c.g c.toIsContinuousGroupCocycle

/-- Two transition cocycles define the same Čech class iff they are cohomologous. -/
@[simp]
theorem toCechClass_eq_iff [IsTopologicalGroup G] (c c' : TransitionCocycle G U) :
    c.toCechClass = c'.toCechClass ↔ c.IsCohomologous c' := by
  rw [toCechClass, toCechClass, TauCeti.TopologicalCechH1.mk_eq_mk_iff,
    isCohomologous_iff_isContinuousCohomologous]

/-- The Čech class of the trivial transition cocycle is `1`. -/
@[simp]
theorem toCechClass_id [IsTopologicalGroup G] :
    (id G U).toCechClass = 1 :=
  TauCeti.TopologicalCechH1.one_def.symm

/-- A transition cocycle represents the trivial Čech class iff it is a coboundary
`c.g i j b = (h j b)⁻¹ * h i b` on overlaps. -/
theorem mk_eq_one_iff [IsTopologicalGroup G] (c : TransitionCocycle G U) :
    c.toCechClass = 1 ↔
      ∃ h : ι → B → G, (∀ i, ContinuousOn (h i) (U i)) ∧
        ∀ i j b, b ∈ U i ∩ U j → c.g i j b = (h j b)⁻¹ * h i b :=
  TauCeti.TopologicalCechH1.mk_eq_one_iff

/-- A transition cocycle represents the trivial Čech class iff it is cohomologous to `id G U`. -/
theorem toCechClass_eq_one_iff [IsTopologicalGroup G] (c : TransitionCocycle G U) :
    c.toCechClass = 1 ↔ c.IsCohomologous (id G U) := by
  rw [← toCechClass_id (G := G) (U := U), toCechClass_eq_iff]

/-- Pullback of transition cocycles agrees with pullback on Čech cohomology. -/
@[simp]
theorem toCechClass_pullback [IsTopologicalGroup G] {B' : Type*} [TopologicalSpace B']
    (c : TransitionCocycle G U) (f : C(B', B)) :
    (c.pullback f).toCechClass = TauCeti.TopologicalCechH1.pullback f c.toCechClass :=
  (TauCeti.TopologicalCechH1.pullback_mk f c.g c.toIsContinuousGroupCocycle).symm

/-- Pushforward of transition cocycles agrees with pushforward on Čech cohomology. -/
@[simp]
theorem toCechClass_map [IsTopologicalGroup G] {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (c : TransitionCocycle G U) (φ : G →* H) (hφ : Continuous φ) :
    (c.map φ hφ).toCechClass = TauCeti.TopologicalCechH1.map φ hφ c.toCechClass :=
  (TauCeti.TopologicalCechH1.map_mk φ hφ c.g c.toIsContinuousGroupCocycle).symm

end Basic

end TransitionCocycle

/-! ### Section 2: Principal `G`-Bundles, Steenrod Gluing, and Bundle Pullback -/

/-- Bundled topological principal `G`-bundle over a base space `B`, packaging the fiber family,
total-space and fiber topologies, local trivializations (`FiberBundle G Fiber`), right `G`-action,
and the `TauCeti.PrincipalBundle G Fiber` structure. -/
structure PrincipalGBundle (G : Type u) [Group G] [TopologicalSpace G]
    (B : Type v) [TopologicalSpace B] : Type (max u v (w + 1)) where
  /-- Fiber family over the base space `B`. -/
  Fiber : B → Type w
  /-- Topology on the total space `Bundle.TotalSpace G Fiber`. -/
  [totalSpaceTopology : TopologicalSpace (Bundle.TotalSpace G Fiber)]
  /-- Topology on each fiber `Fiber b`. -/
  [fiberTopology : ∀ b, TopologicalSpace (Fiber b)]
  /-- Local trivialization atlas making `Fiber` a topological fiber bundle with model fiber `G`. -/
  [fiberBundle : FiberBundle G Fiber]
  /-- Fiberwise right action of `G` (represented as a left `Gᵐᵒᵖ`-action). -/
  [rightAction : ∀ b, MulAction Gᵐᵒᵖ (Fiber b)]
  /-- Equivariance of the trivialization atlas making `Fiber` a principal `G`-bundle. -/
  [principalBundle : TauCeti.PrincipalBundle G Fiber]

attribute [instance] PrincipalGBundle.totalSpaceTopology PrincipalGBundle.fiberTopology
  PrincipalGBundle.fiberBundle PrincipalGBundle.rightAction PrincipalGBundle.principalBundle

namespace PrincipalGBundle

/-- Total space of a bundled topological principal `G`-bundle `P`. -/
abbrev TotalSpace {G : Type u} [Group G] [TopologicalSpace G]
    {B : Type v} [TopologicalSpace B] (P : PrincipalGBundle.{u, v, w} G B) : Type (max v w) :=
  Bundle.TotalSpace G P.Fiber

/-- Every fiber of a principal `G`-bundle is nonempty (witnessed by the image of `1 : G` under a
local trivialization). -/
instance nonemptyFiber {G : Type u} [Group G] [TopologicalSpace G]
    {B : Type v} [TopologicalSpace B] (P : PrincipalGBundle.{u, v, w} G B) (b : B) :
    Nonempty (P.Fiber b) :=
  ⟨(FiberBundle.homeomorphAt G P.Fiber b).symm 1⟩

/-- The canonical trivial principal `G`-bundle `B × G → B` packaged as a `PrincipalGBundle`. -/
def trivial (G : Type u) [Group G] [TopologicalSpace G]
    (B : Type v) [TopologicalSpace B] : PrincipalGBundle.{u, v, u} G B where
  Fiber := Bundle.Trivial B G
  totalSpaceTopology := inferInstance
  fiberTopology := inferInstance
  fiberBundle := inferInstance
  rightAction := inferInstance
  principalBundle := inferInstance

/-- Pull back a bundled principal `G`-bundle along a continuous base map `f : C(B', B)`. -/
noncomputable def pullback {G : Type u} [Group G] [TopologicalSpace G]
    {B : Type v} [TopologicalSpace B] {B' : Type v'} [TopologicalSpace B']
    (P : PrincipalGBundle.{u, v, w} G B) (f : C(B', B)) : PrincipalGBundle.{u, v', w} G B' where
  Fiber := (⇑f) *ᵖ P.Fiber
  totalSpaceTopology := inferInstance
  fiberTopology := inferInstance
  fiberBundle := FiberBundle.pullback f
  rightAction := inferInstance
  principalBundle := TauCeti.PrincipalBundle.pullback f

/-- Evaluation of the fiber of a pulled-back `PrincipalGBundle`. -/
@[simp]
theorem pullback_fiber {G : Type u} [Group G] [TopologicalSpace G]
    {B : Type v} [TopologicalSpace B] {B' : Type v'} [TopologicalSpace B']
    (P : PrincipalGBundle.{u, v, w} G B) (f : C(B', B)) (b' : B') :
    (P.pullback f).Fiber b' = P.Fiber (f b') := (rfl)

end PrincipalGBundle

namespace TransitionCocycle

section Gluing

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {ι B : Type*} [TopologicalSpace B] {U : ι → Set B}

/-- Steenrod gluing construction: build a `FiberBundleCore` with continuous left `G`-fiber `F`
from a transition `1`-cocycle `c : TransitionCocycle G U` over an open cover `U`. -/
abbrev gluedCore (c : TransitionCocycle G U) (F : Type*) [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) :
    FiberBundleCore ι B F :=
  TauCeti.fiberBundleCoreOfGroupCocycle U c.g c.cocycle F hU indexAt hindex c.continuousOn

/-- Definitional unfolding of `TransitionCocycle.gluedCore`. -/
theorem gluedCore_def (c : TransitionCocycle G U) (F : Type*) [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) :
    c.gluedCore F hU indexAt hindex =
      TauCeti.fiberBundleCoreOfGroupCocycle U c.g c.cocycle F hU indexAt hindex c.continuousOn :=
  (rfl)

/-- Coordinate change of the glued fiber bundle core agrees with left action by `c.g i j b`. -/
theorem gluedCore_coordChange (c : TransitionCocycle G U) (F : Type*) [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b))
    (i j : ι) (b : B) (v : F) :
    (c.gluedCore F hU indexAt hindex).coordChange i j b v = c.g i j b • v :=
  TauCeti.fiberBundleCoreOfGroupCocycle_coordChange U c.g c.cocycle F hU indexAt hindex
    c.continuousOn i j b v

/-- Fiber family of the glued principal `G`-bundle constructed from a `TransitionCocycle`. -/
abbrev gluedBundle (c : TransitionCocycle G U) [ContinuousMul G]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) :
    B → Type _ :=
  (c.gluedCore G hU indexAt hindex).Fiber

/-- Total space of the glued principal `G`-bundle constructed from a `TransitionCocycle`. -/
abbrev gluedTotalSpace (c : TransitionCocycle G U) [ContinuousMul G]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) :
    Type _ :=
  Bundle.TotalSpace G (c.gluedBundle hU indexAt hindex)

/-- Package the Steenrod glued principal `G`-bundle of a `TransitionCocycle` as a
`PrincipalGBundle`. -/
def toPrincipalGBundle (c : TransitionCocycle G U) [ContinuousMul G]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) :
    PrincipalGBundle G B where
  Fiber := c.gluedBundle hU indexAt hindex
  totalSpaceTopology := inferInstance
  fiberTopology := inferInstance
  fiberBundle := inferInstance
  rightAction := inferInstance
  principalBundle := inferInstance

/-- Homeomorphism between the glued `F`-bundle total spaces of two cohomologous transition
cocycles, induced by an explicit continuous gauge cochain `h`. -/
def coboundaryHomeomorph [IsTopologicalGroup G] {c c' : TransitionCocycle G U}
    (F : Type*) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b))
    (h : ι → B → G) (hh : ∀ i, ContinuousOn (h i) (U i))
    (hcc' : ∀ i j b, b ∈ U i ∩ U j → c'.g i j b = (h j b)⁻¹ * c.g i j b * h i b) :
    Bundle.TotalSpace F (c.gluedCore F hU indexAt hindex).Fiber ≃ₜ
      Bundle.TotalSpace F (c'.gluedCore F hU indexAt hindex).Fiber :=
  TauCeti.homeomorphOfCohomologous U c.g c.cocycle hU indexAt hindex c.continuousOn
    c'.g c'.cocycle c'.continuousOn h hh hcc'

/-- Pointwise evaluation of `coboundaryHomeomorph`. -/
@[simp]
theorem coboundaryHomeomorph_apply [IsTopologicalGroup G] {c c' : TransitionCocycle G U}
    (F : Type*) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b))
    (h : ι → B → G) (hh : ∀ i, ContinuousOn (h i) (U i))
    (hcc' : ∀ i j b, b ∈ U i ∩ U j → c'.g i j b = (h j b)⁻¹ * c.g i j b * h i b)
    (b : B) (v : F) :
    coboundaryHomeomorph F hU indexAt hindex h hh hcc' ⟨b, v⟩ = ⟨b, (h (indexAt b) b)⁻¹ • v⟩ :=
  TauCeti.homeomorphOfCohomologous_apply U c.g c.cocycle hU indexAt hindex c.continuousOn
    c'.g c'.cocycle c'.continuousOn h hh hcc' b v

/-- Principal `G`-bundle isomorphism between the glued principal bundles of two cohomologous
transition cocycles. -/
noncomputable def coboundaryEquiv [IsTopologicalGroup G] {c c' : TransitionCocycle G U}
    (hcoh : c.IsCohomologous c')
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) :
    TauCeti.PrincipalBundle.Equiv G
      (c.gluedBundle hU indexAt hindex)
      (c'.gluedBundle hU indexAt hindex) :=
  ((isCohomologous_iff_isContinuousCohomologous c c').mp hcoh).principalEquiv hU indexAt hindex
    c.toIsContinuousGroupCocycle c'.toIsContinuousGroupCocycle

/-- Two transition cocycles over the same open cover glue to isomorphic principal `G`-bundles iff
they are cohomologous. -/
theorem gluedBundle_equiv_iff_isCohomologous [IsTopologicalGroup G]
    (c c' : TransitionCocycle G U)
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) :
    Nonempty (TauCeti.PrincipalBundle.Equiv G
      (c.gluedBundle hU indexAt hindex)
      (c'.gluedBundle hU indexAt hindex)) ↔ c.IsCohomologous c' := by
  rw [← toCechClass_eq_iff, toCechClass, toCechClass,
    TauCeti.TopologicalCechH1.mk_eq_mk_iff_nonempty_principalEquiv hU indexAt hindex]

/-- Extract the Čech transition `1`-cocycle `(i, j, b) ↦ (e i).coordChange (e j) b 1` from an
indexed family of atlas trivializations of a principal `G`-bundle `P`. -/
def ofTrivializations {P : B → Type*} [TopologicalSpace (Bundle.TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [TauCeti.PrincipalBundle G P]
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)] :
    TransitionCocycle G (fun i ↦ (e i).baseSet) :=
  ofIsContinuousGroupCocycle (TauCeti.isContinuousGroupCocycle_coordChange e)

/-- Evaluation of the extracted transition cocycle of a trivialization family. -/
@[simp]
theorem ofTrivializations_g {P : B → Type*} [TopologicalSpace (Bundle.TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [TauCeti.PrincipalBundle G P]
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)]
    (i j : ι) (b : B) :
    (ofTrivializations e).g i j b = (e i).coordChange (e j) b 1 := (rfl)

/-- Variant of `ofTrivializations` over a prescribed cover `U : ι → Set B` matching the base sets
of `e`. -/
def ofTrivializationsOfBaseSetEq {P : B → Type*} [TopologicalSpace (Bundle.TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [TauCeti.PrincipalBundle G P]
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)]
    (heU : ∀ i, (e i).baseSet = U i) :
    TransitionCocycle G U :=
  ofIsContinuousGroupCocycle (TauCeti.isContinuousGroupCocycle_coordChange_of_baseSet_eq e heU)

/-- Reconstruction theorem: the principal `G`-bundle glued from the transition cocycle of a
covering family of atlas trivializations of `P` is canonically isomorphic to `P`. -/
noncomputable def ofTrivializationsGluedEquiv [ContinuousMul G]
    {P : B → Type*} [TopologicalSpace (Bundle.TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [TauCeti.PrincipalBundle G P]
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)]
    (indexAt : B → ι) (hindex : ∀ b, b ∈ (e (indexAt b)).baseSet) :
    TauCeti.PrincipalBundle.Equiv G
      ((ofTrivializations e).gluedBundle (fun i ↦ (e i).open_baseSet) indexAt hindex) P :=
  TauCeti.principalEquivOfGroupCocycleCoordChange e indexAt hindex

end Gluing

end TransitionCocycle

/-- Bundled Steenrod gluing constructor for `PrincipalGBundle`. -/
def PrincipalGBundle.ofCocycle {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {ι : Type*} {B : Type v} [TopologicalSpace B] {U : ι → Set B}
    (c : TransitionCocycle G U)
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) :
    PrincipalGBundle G B :=
  c.toPrincipalGBundle hU indexAt hindex

section PullbackBundleEquiv

variable {B B' B'' : Type*} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']

section PullbackId

variable {F : Type*} [TopologicalSpace F]

/-- Canonical homeomorphism `TotalSpace F ((⇑(ContinuousMap.id B)) *ᵖ E) ≃ₜ TotalSpace F E`
for any topological fiber bundle `E`. -/
def pullbackIdHomeomorph (E : B → Type*) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] :
    Bundle.TotalSpace F ((⇑(ContinuousMap.id B)) *ᵖ E) ≃ₜ Bundle.TotalSpace F E where
  toFun z := ⟨z.proj, z.2⟩
  invFun z := ⟨z.proj, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := _root_.Pullback.continuous_lift F E (ContinuousMap.id B)
  continuous_invFun :=
    Bundle.Pullback.continuous_iff.mpr
      ⟨FiberBundle.continuous_proj F E, continuous_id⟩

/-- Pointwise evaluation of `pullbackIdHomeomorph`. -/
theorem pullbackIdHomeomorph_apply (E : B → Type*) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    (z : Bundle.TotalSpace F ((⇑(ContinuousMap.id B)) *ᵖ E)) :
    pullbackIdHomeomorph E z = ⟨z.proj, z.2⟩ := (rfl)

end PullbackId

section PullbackComp

variable {F F₁ F₂ : Type*}

/-- Canonical homeomorphism identifying iterated pullback `(⇑g) *ᵖ ((⇑f) *ᵖ E)` with the pullback
`(⇑(f.comp g)) *ᵖ E` along the composite continuous map `f.comp g`. -/
def pullbackCompHomeomorph (E : B → Type*) [TopologicalSpace (Bundle.TotalSpace F E)]
    (f : C(B', B)) (g : C(B'', B')) :
    Bundle.TotalSpace F ((⇑g) *ᵖ ((⇑f) *ᵖ E)) ≃ₜ
      Bundle.TotalSpace F ((⇑(f.comp g)) *ᵖ E) where
  toFun z := ⟨z.proj, z.2⟩
  invFun z := ⟨z.proj, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Bundle.Pullback.continuous_iff.mpr
      ⟨_root_.Pullback.continuous_proj F ((⇑f) *ᵖ E) g,
        (_root_.Pullback.continuous_lift F E f).comp
          (_root_.Pullback.continuous_lift F ((⇑f) *ᵖ E) g)⟩
  continuous_invFun :=
    Bundle.Pullback.continuous_iff.mpr
      ⟨_root_.Pullback.continuous_proj F E (f.comp g),
        Bundle.Pullback.continuous_iff.mpr
          ⟨g.continuous.comp (_root_.Pullback.continuous_proj F E (f.comp g)),
            _root_.Pullback.continuous_lift F E (f.comp g)⟩⟩

/-- Pointwise evaluation of `pullbackCompHomeomorph`. -/
theorem pullbackCompHomeomorph_apply (E : B → Type*) [TopologicalSpace (Bundle.TotalSpace F E)]
    (f : C(B', B)) (g : C(B'', B'))
    (z : Bundle.TotalSpace F ((⇑g) *ᵖ ((⇑f) *ᵖ E))) :
    pullbackCompHomeomorph E f g z = ⟨z.proj, z.2⟩ := (rfl)

/-- Pull back a fiberwise homeomorphism `e : ∀ b', E₁ b' ≃ E₂ b'` along a continuous base map
`g : C(B'', B')`, yielding `TotalSpace F₁ ((⇑g) *ᵖ E₁) ≃ₜ TotalSpace F₂ ((⇑g) *ᵖ E₂)`. -/
def pullbackFiberHomeomorph {E₁ E₂ : B' → Type*}
    [TopologicalSpace (Bundle.TotalSpace F₁ E₁)]
    [TopologicalSpace (Bundle.TotalSpace F₂ E₂)]
    (g : C(B'', B')) (e : ∀ b', E₁ b' ≃ E₂ b')
    (hc : Continuous fun z : Bundle.TotalSpace F₁ E₁ ↦
      (⟨z.proj, e z.proj z.2⟩ : Bundle.TotalSpace F₂ E₂))
    (hi : Continuous fun w : Bundle.TotalSpace F₂ E₂ ↦
      (⟨w.proj, (e w.proj).symm w.2⟩ : Bundle.TotalSpace F₁ E₁)) :
    Bundle.TotalSpace F₁ ((⇑g) *ᵖ E₁) ≃ₜ Bundle.TotalSpace F₂ ((⇑g) *ᵖ E₂) where
  toFun z := ⟨z.proj, e (g z.proj) z.2⟩
  invFun w := ⟨w.proj, (e (g w.proj)).symm w.2⟩
  left_inv z := by
    cases z with
    | mk b v =>
      exact TotalSpace.ext rfl (heq_of_eq ((e (g b)).symm_apply_apply v))
  right_inv w := by
    cases w with
    | mk b v =>
      exact TotalSpace.ext rfl (heq_of_eq ((e (g b)).apply_symm_apply v))
  continuous_toFun :=
    Bundle.Pullback.continuous_iff.mpr
      ⟨_root_.Pullback.continuous_proj F₁ E₁ g, hc.comp (_root_.Pullback.continuous_lift F₁ E₁ g)⟩
  continuous_invFun :=
    Bundle.Pullback.continuous_iff.mpr
      ⟨_root_.Pullback.continuous_proj F₂ E₂ g, hi.comp (_root_.Pullback.continuous_lift F₂ E₂ g)⟩

/-- Pointwise evaluation of `pullbackFiberHomeomorph`. -/
@[simp]
theorem pullbackFiberHomeomorph_apply {E₁ E₂ : B' → Type*}
    [TopologicalSpace (Bundle.TotalSpace F₁ E₁)]
    [TopologicalSpace (Bundle.TotalSpace F₂ E₂)]
    (g : C(B'', B')) (e : ∀ b', E₁ b' ≃ E₂ b')
    (hc : Continuous fun z : Bundle.TotalSpace F₁ E₁ ↦
      (⟨z.proj, e z.proj z.2⟩ : Bundle.TotalSpace F₂ E₂))
    (hi : Continuous fun w : Bundle.TotalSpace F₂ E₂ ↦
      (⟨w.proj, (e w.proj).symm w.2⟩ : Bundle.TotalSpace F₁ E₁))
    (z : Bundle.TotalSpace F₁ ((⇑g) *ᵖ E₁)) :
    pullbackFiberHomeomorph g e hc hi z = ⟨z.proj, e (g z.proj) z.2⟩ := (rfl)

end PullbackComp

section PrincipalPullback

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Pulling back a principal `G`-bundle along the identity map is canonically isomorphic to the
original bundle. -/
def principalBundlePullbackIdEquiv (P : B → Type*)
    [TopologicalSpace (Bundle.TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] :
    TauCeti.PrincipalBundle.Equiv G ((⇑(ContinuousMap.id B)) *ᵖ P) P where
  equivAt _ := Equiv.refl _
  continuous_toFun := (pullbackIdHomeomorph (F := G) P).continuous
  continuous_invFun := (pullbackIdHomeomorph (F := G) P).symm.continuous
  equivAt_op_smul' _ _ _ := rfl

/-- Iterated pullback of a principal `G`-bundle is canonically isomorphic to pullback along the
composite continuous map `f.comp g`. -/
def principalBundlePullbackCompEquiv (P : B → Type*)
    [TopologicalSpace (Bundle.TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    (f : C(B', B)) (g : C(B'', B')) :
    TauCeti.PrincipalBundle.Equiv G ((⇑g) *ᵖ ((⇑f) *ᵖ P)) ((⇑(f.comp g)) *ᵖ P) where
  equivAt _ := Equiv.refl _
  continuous_toFun := (pullbackCompHomeomorph (F := G) P f g).continuous
  continuous_invFun := (pullbackCompHomeomorph (F := G) P f g).symm.continuous
  equivAt_op_smul' _ _ _ := rfl

end PrincipalPullback

end PullbackBundleEquiv

/-! ### Section 3: Triviality Criterion via Continuous Global Sections -/

/-- Pullback of a continuous global section along a continuous base map `f : C(B', B)` yields a
continuous global section of the pullback bundle `(⇑f) *ᵖ P`. -/
theorem principalBundle_pullback_exists_globalSection
    {G : Type*} {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
    {P : B → Type*} [TopologicalSpace (Bundle.TotalSpace G P)] (f : C(B', B))
    (hσ : ∃ σ : ∀ b, P b, Continuous fun b ↦ (⟨b, σ b⟩ : Bundle.TotalSpace G P)) :
    ∃ σ' : ∀ b', ((⇑f) *ᵖ P) b',
      Continuous fun b' ↦ (⟨b', σ' b'⟩ : Bundle.TotalSpace G ((⇑f) *ᵖ P)) := by
  rcases hσ with ⟨σ, hcont⟩
  refine ⟨fun b' ↦ σ (f b'), Bundle.Pullback.continuous_iff.mpr ⟨continuous_id, ?_⟩⟩
  exact hcont.comp f.continuous

section Triviality

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
variable (P : B → Type*) [TopologicalSpace (Bundle.TotalSpace G P)]
variable [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]

/-- Exact triviality criterion for a topological principal `G`-bundle: `P` is trivial (admitting
a global equivariant trivialization, a principal `G`-bundle isomorphism to `Bundle.Trivial B G`,
and a fiber-bundle homeomorphism to `B × G`) if and only if `P` admits a continuous global
section. -/
theorem principalBundle_trivial_iff_globalSection :
    (Nonempty (TauCeti.PrincipalBundle.GlobalTrivialization G P) ∧
      Nonempty (TauCeti.PrincipalBundle.Equiv G P (Bundle.Trivial B G)) ∧
      IsHomeomorphicTrivialFiberBundle G (π G P)) ↔
    ∃ σ : ∀ b, P b, Continuous fun b ↦ (⟨b, σ b⟩ : Bundle.TotalSpace G P) := by
  have h1 := TauCeti.PrincipalBundle.exists_continuous_section_iff_nonempty_globalTrivialization
    (G := G) (P := P)
  have h2 := TauCeti.PrincipalBundle.exists_continuous_section_iff_nonempty_equiv_trivial
    (G := G) (P := P)
  have h3 := TauCeti.PrincipalBundle.exists_continuous_section_iff_isHomeomorphicTrivialFiberBundle
    (G := G) (P := P)
  constructor
  · rintro ⟨hg, -, -⟩
    exact h1.mpr hg
  · intro hσ
    exact ⟨h1.mp hσ, h2.mp hσ, h3.mp hσ⟩

/-- Pulling back a trivial principal `G`-bundle along any continuous base map produces a trivial
principal `G`-bundle. -/
theorem principalBundle_pullback_trivial_of_trivial [∀ b, Nonempty (P b)] (f : C(B', B))
    (htriv : Nonempty (TauCeti.PrincipalBundle.GlobalTrivialization G P) ∧
      Nonempty (TauCeti.PrincipalBundle.Equiv G P (Bundle.Trivial B G)) ∧
      IsHomeomorphicTrivialFiberBundle G (π G P)) :
    Nonempty (TauCeti.PrincipalBundle.GlobalTrivialization G ((⇑f) *ᵖ P)) ∧
      Nonempty (TauCeti.PrincipalBundle.Equiv G ((⇑f) *ᵖ P) (Bundle.Trivial B' G)) ∧
      IsHomeomorphicTrivialFiberBundle G (π G ((⇑f) *ᵖ P)) :=
  (principalBundle_trivial_iff_globalSection G ((⇑f) *ᵖ P)).mpr <|
    principalBundle_pullback_exists_globalSection f <|
      (principalBundle_trivial_iff_globalSection G P).mp htriv

/-- Pulling back any principal `G`-bundle along a constant map `ContinuousMap.const B' b₀`
produces a trivial principal `G`-bundle, via a constant global section. -/
theorem principalBundle_pullback_const_trivial [∀ b, Nonempty (P b)] (b₀ : B) :
    Nonempty (TauCeti.PrincipalBundle.GlobalTrivialization G
      ((⇑(ContinuousMap.const B' b₀)) *ᵖ P)) ∧
    Nonempty (TauCeti.PrincipalBundle.Equiv G
      ((⇑(ContinuousMap.const B' b₀)) *ᵖ P) (Bundle.Trivial B' G)) ∧
    IsHomeomorphicTrivialFiberBundle G
      (π G ((⇑(ContinuousMap.const B' b₀)) *ᵖ P)) := by
  refine (principalBundle_trivial_iff_globalSection G
    ((⇑(ContinuousMap.const B' b₀)) *ᵖ P)).mpr ?_
  let p₀ : P b₀ := (FiberBundle.homeomorphAt G P b₀).symm 1
  refine ⟨fun _ ↦ p₀, Bundle.Pullback.continuous_iff.mpr ⟨continuous_id, ?_⟩⟩
  exact show Continuous fun _ : B' ↦ (⟨b₀, p₀⟩ : Bundle.TotalSpace G P) from continuous_const

end Triviality

/-- Bundled-interface form of `principalBundle_trivial_iff_globalSection` for
`Q : PrincipalGBundle G B`. -/
theorem PrincipalGBundle.trivial_iff_globalSection
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B : Type v} [TopologicalSpace B] (Q : PrincipalGBundle.{u, v, w} G B) :
    (Nonempty (TauCeti.PrincipalBundle.GlobalTrivialization G Q.Fiber) ∧
      Nonempty (TauCeti.PrincipalBundle.Equiv G Q.Fiber (Bundle.Trivial B G)) ∧
      IsHomeomorphicTrivialFiberBundle G (π G Q.Fiber)) ↔
    ∃ σ : ∀ b, Q.Fiber b, Continuous fun b ↦ (⟨b, σ b⟩ : Q.TotalSpace) :=
  principalBundle_trivial_iff_globalSection G Q.Fiber

/-- A glued principal `G`-bundle constructed from `c : TransitionCocycle G U` admits a continuous
global section (equivalently, is trivial) iff `c` is cohomologous to `TransitionCocycle.id G U`. -/
theorem TransitionCocycle.gluedBundle_trivial_iff_isCohomologous_id
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ι B : Type*} [TopologicalSpace B] {U : ι → Set B} (c : TransitionCocycle G U)
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) :
    (∃ σ : ∀ b, c.gluedBundle hU indexAt hindex b,
      Continuous fun b ↦ (⟨b, σ b⟩ : c.gluedTotalSpace hU indexAt hindex)) ↔
    c.IsCohomologous (TransitionCocycle.id G U) := by
  rw [← TransitionCocycle.toCechClass_eq_one_iff, TransitionCocycle.toCechClass,
    TauCeti.TopologicalCechH1.mk_eq_one_iff_exists_continuous_section hU indexAt hindex]

/-! ### Section 4: Associated Fiber Bundles `P ×_G F` and Functorial Pullback -/

section AssociatedBundle

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {B B' B'' : Type*} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
variable {P : B → Type*} [TopologicalSpace (Bundle.TotalSpace G P)]
variable [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
variable {F F' : Type*} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
variable [TopologicalSpace F'] [MulAction G F'] [ContinuousSMul G F']

/-- Fiberwise equivalence on `TauCeti.AssociatedBundle` induced by a `G`-equivariant fiber
homeomorphism `ψ : F ≃ₜ F'`. -/
noncomputable def associatedFiberBundleEquivAt (ψ : F ≃ₜ F')
    (hψ : ∀ (g : G) v, ψ (g • v) = g • ψ v) (b : B) :
    TauCeti.AssociatedBundle G P F b ≃ TauCeti.AssociatedBundle G P F' b where
  toFun := TauCeti.AssociatedBundle.map ⟨ψ, hψ⟩
  invFun := TauCeti.AssociatedBundle.map
    ⟨ψ.symm, fun g v ↦ by
      change ψ.symm (g • v) = g • ψ.symm v
      apply ψ.injective
      rw [ψ.apply_symm_apply, hψ, ψ.apply_symm_apply]⟩
  left_inv u := by
    rcases TauCeti.AssociatedBundle.exists_mk u with ⟨p, v, rfl⟩
    rw [TauCeti.AssociatedBundle.map_mk, TauCeti.AssociatedBundle.map_mk]
    exact congrArg (TauCeti.AssociatedBundle.mk G p) (ψ.symm_apply_apply v)
  right_inv u := by
    rcases TauCeti.AssociatedBundle.exists_mk u with ⟨p, v, rfl⟩
    rw [TauCeti.AssociatedBundle.map_mk, TauCeti.AssociatedBundle.map_mk]
    exact congrArg (TauCeti.AssociatedBundle.mk G p) (ψ.apply_symm_apply v)

/-- Evaluation of `associatedFiberBundleEquivAt` on a balanced-product class. -/
@[simp]
theorem associatedFiberBundleEquivAt_mk (ψ : F ≃ₜ F')
    (hψ : ∀ (g : G) v, ψ (g • v) = g • ψ v) {b : B} (p : P b) (v : F) :
    associatedFiberBundleEquivAt (G := G) (P := P) ψ hψ b
      (TauCeti.AssociatedBundle.mk G p v) =
    TauCeti.AssociatedBundle.mk G p (ψ v) :=
  TauCeti.AssociatedBundle.map_mk ⟨ψ, hψ⟩ p v

variable [∀ b, Nonempty (P b)]

/-- Pulled-back copy of `TauCeti.AssociatedBundle.pullbackHomeomorph f` along a second continuous
map `g : C(B'', B')`. -/
noncomputable def associatedFiberBundlePullbackStep (f : C(B', B)) (g : C(B'', B')) :
    Bundle.TotalSpace F ((⇑g) *ᵖ (TauCeti.AssociatedBundle G ((⇑f) *ᵖ P) F)) ≃ₜ
      Bundle.TotalSpace F ((⇑g) *ᵖ ((⇑f) *ᵖ (TauCeti.AssociatedBundle G P F))) :=
  pullbackFiberHomeomorph (F₁ := F) (F₂ := F) g
    (TauCeti.AssociatedBundle.pullbackEquiv (G := G) (P := P) (F := F) f)
    ((TauCeti.AssociatedBundle.pullbackHomeomorph
      (G := G) (P := P) (F := F) f).continuous.congr
      fun z ↦ TauCeti.AssociatedBundle.pullbackHomeomorph_apply (G := G) (P := P) (F := F) f z)
    ((TauCeti.AssociatedBundle.pullbackHomeomorph
      (G := G) (P := P) (F := F) f).symm.continuous.congr
      fun z ↦
        TauCeti.AssociatedBundle.pullbackHomeomorph_symm_apply (G := G) (P := P) (F := F) f z)

/-- Canonical homeomorphism between the associated bundles of `((⇑g) *ᵖ ((⇑f) *ᵖ P))` and
`((⇑(f.comp g)) *ᵖ P)` induced by the definitional fiber equality `P (f (g x))`. -/
noncomputable def associatedFiberBundlePullbackCompHomeomorph (f : C(B', B)) (g : C(B'', B')) :
    Bundle.TotalSpace F (TauCeti.AssociatedBundle G ((⇑g) *ᵖ ((⇑f) *ᵖ P)) F) ≃ₜ
      Bundle.TotalSpace F (TauCeti.AssociatedBundle G ((⇑(f.comp g)) *ᵖ P) F) :=
  ((TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := (⇑f) *ᵖ P) (F := F) g).trans
    (associatedFiberBundlePullbackStep (G := G) (P := P) (F := F) f g)).trans
    ((pullbackCompHomeomorph (F := F) (TauCeti.AssociatedBundle G P F) f g).trans
      (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) (f.comp g)).symm)

/-- Pointwise evaluation of `associatedFiberBundlePullbackCompHomeomorph` on a balanced-product
class: it acts as `[p, v] ↦ [p, v]` over every point `x : B''`. -/
theorem associatedFiberBundlePullbackCompHomeomorph_mk (f : C(B', B)) (g : C(B'', B'))
    (x : B'') (p : P (f (g x))) (v : F) :
    associatedFiberBundlePullbackCompHomeomorph (G := G) (P := P) (F := F) f g
      ⟨x, TauCeti.AssociatedBundle.mk G (P := (⇑g) *ᵖ ((⇑f) *ᵖ P)) p v⟩ =
    ⟨x, TauCeti.AssociatedBundle.mk G (P := (⇑(f.comp g)) *ᵖ P) p v⟩ := by
  change (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) (f.comp g)).symm
      (pullbackCompHomeomorph (F := F) (TauCeti.AssociatedBundle G P F) f g
        (associatedFiberBundlePullbackStep (G := G) (P := P) (F := F) f g
          (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := (⇑f) *ᵖ P) (F := F) g
            ⟨x, TauCeti.AssociatedBundle.mk G (P := (⇑g) *ᵖ ((⇑f) *ᵖ P)) p v⟩))) =
    ⟨x, TauCeti.AssociatedBundle.mk G (P := (⇑(f.comp g)) *ᵖ P) p v⟩
  rw [TauCeti.AssociatedBundle.pullbackHomeomorph_mk (G := G) (P := (⇑f) *ᵖ P) (F := F) g x p v]
  change (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) (f.comp g)).symm
      (pullbackCompHomeomorph (F := F) (TauCeti.AssociatedBundle G P F) f g
        ⟨x, TauCeti.AssociatedBundle.pullbackEquiv (G := G) (P := P) (F := F) f (g x)
          (TauCeti.AssociatedBundle.mk G (P := (⇑f) *ᵖ P) p v)⟩) =
    ⟨x, TauCeti.AssociatedBundle.mk G (P := (⇑(f.comp g)) *ᵖ P) p v⟩
  rw [TauCeti.AssociatedBundle.pullbackEquiv_mk, pullbackCompHomeomorph_apply]
  exact TauCeti.AssociatedBundle.pullbackHomeomorph_symm_mk (G := G) (P := P) (F := F)
    (f.comp g) x p v

/-- Functoriality of associated-bundle pullback under composition of continuous base maps
`g : C(B'', B')` and `f : C(B', B)`: pulling back sequentially along `f` then `g` and
re-indexing via `pullbackCompHomeomorph` equals re-indexing the principal bundle via
`associatedFiberBundlePullbackCompHomeomorph` followed by the direct pullback homeomorphism
along `f.comp g`. -/
theorem associatedFiberBundle_pullback_functorial (f : C(B', B)) (g : C(B'', B')) :
    ((TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := (⇑f) *ᵖ P) (F := F) g).trans
      (associatedFiberBundlePullbackStep (G := G) (P := P) (F := F) f g)).trans
      (pullbackCompHomeomorph (F := F) (TauCeti.AssociatedBundle G P F) f g) =
    (associatedFiberBundlePullbackCompHomeomorph (G := G) (P := P) (F := F) f g).trans
      (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) (f.comp g)) := by
  refine Homeomorph.ext fun z ↦ ?_
  change (pullbackCompHomeomorph (F := F) (TauCeti.AssociatedBundle G P F) f g
      (associatedFiberBundlePullbackStep (G := G) (P := P) (F := F) f g
        (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := (⇑f) *ᵖ P) (F := F) g z))) =
    (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) (f.comp g))
      ((TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) (f.comp g)).symm
        (pullbackCompHomeomorph (F := F) (TauCeti.AssociatedBundle G P F) f g
          (associatedFiberBundlePullbackStep (G := G) (P := P) (F := F) f g
            (TauCeti.AssociatedBundle.pullbackHomeomorph
              (G := G) (P := (⇑f) *ᵖ P) (F := F) g z))))
  rw [Homeomorph.apply_symm_apply]

/-- Identity-map functoriality for associated-bundle pullback: on every balanced-product class
`⟨b, [p, v]⟩`, pulling back along `ContinuousMap.id B` followed by `pullbackIdHomeomorph` sends
`⟨b, [p, v]⟩` to `⟨b, [p, v]⟩`. -/
theorem associatedFiberBundle_pullback_id_mk (b : B) (p : P b) (v : F) :
    pullbackIdHomeomorph (F := F) (TauCeti.AssociatedBundle G P F)
      (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F)
        (ContinuousMap.id B)
        ⟨b, TauCeti.AssociatedBundle.mk G (P := (⇑(ContinuousMap.id B)) *ᵖ P) p v⟩) =
    ⟨b, TauCeti.AssociatedBundle.mk G (P := P) (F := F) p v⟩ := by
  rw [TauCeti.AssociatedBundle.pullbackHomeomorph_mk (G := G) (P := P) (F := F)
    (ContinuousMap.id B) b p v, pullbackIdHomeomorph_apply]
  rfl

/-- Covariance of associated-bundle pullback under `G`-equivariant fiber maps `ψ : F →[G] F'`:
inducing a bundle map via `ψ` commutes with the pullback homeomorphism along any continuous base
map `f : C(B', B)`. -/
theorem associatedFiberBundle_pullback_map_comm (f : C(B', B)) (ψ : F →[G] F')
    (x : B') (u : TauCeti.AssociatedBundle G ((⇑f) *ᵖ P) F x) :
    TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F') f
      (TauCeti.AssociatedBundle.totalSpaceMap (P := (⇑f) *ᵖ P) ψ ⟨x, u⟩) =
    ⟨x, TauCeti.AssociatedBundle.map (P := P) (b := f x) ψ
      (TauCeti.AssociatedBundle.pullbackEquiv (G := G) (P := P) (F := F) f x u)⟩ := by
  rcases TauCeti.AssociatedBundle.exists_mk u with ⟨p, v, rfl⟩
  rw [TauCeti.AssociatedBundle.totalSpaceMap_mk,
    TauCeti.AssociatedBundle.pullbackHomeomorph_mk (G := G) (P := P) (F := F') f x p (ψ v),
    TauCeti.AssociatedBundle.pullbackEquiv_mk f x (p : P (f x)) v]
  exact congrArg (Bundle.TotalSpace.mk' F' x)
    (TauCeti.AssociatedBundle.map_mk (P := P) ψ (p : P (f x)) v).symm

/-- Pulled-back copy of `TauCeti.AssociatedBundle.homeomorph ψ hψ` along a continuous base map
`f : C(B', B)`. -/
noncomputable def associatedFiberBundlePullbackFiberHomeomorph (f : C(B', B))
    (ψ : F ≃ₜ F') (hψ : ∀ (g : G) v, ψ (g • v) = g • ψ v) :
    Bundle.TotalSpace F ((⇑f) *ᵖ (TauCeti.AssociatedBundle G P F)) ≃ₜ
      Bundle.TotalSpace F' ((⇑f) *ᵖ (TauCeti.AssociatedBundle G P F')) :=
  pullbackFiberHomeomorph (F₁ := F) (F₂ := F') f
    (associatedFiberBundleEquivAt (G := G) (P := P) ψ hψ)
    ((TauCeti.AssociatedBundle.homeomorph (P := P) ψ hψ).continuous.congr fun ⟨b, u⟩ ↦ by
      rcases TauCeti.AssociatedBundle.exists_mk u with ⟨p, v, rfl⟩
      rw [TauCeti.AssociatedBundle.homeomorph_mk, associatedFiberBundleEquivAt_mk])
    ((TauCeti.AssociatedBundle.homeomorph (P := P) ψ hψ).symm.continuous.congr fun ⟨b, u⟩ ↦ by
      rcases TauCeti.AssociatedBundle.exists_mk u with ⟨p, v, rfl⟩
      rw [TauCeti.AssociatedBundle.homeomorph_symm_mk]
      change (⟨b, TauCeti.AssociatedBundle.mk G p (ψ.symm v)⟩ :
          Bundle.TotalSpace F (TauCeti.AssociatedBundle G P F)) =
        ⟨b, (associatedFiberBundleEquivAt (G := G) (P := P) ψ hψ b).symm
          (TauCeti.AssociatedBundle.mk G p v)⟩
      congr 1
      apply (associatedFiberBundleEquivAt (G := G) (P := P) ψ hψ b).injective
      rw [Equiv.apply_symm_apply, associatedFiberBundleEquivAt_mk, ψ.apply_symm_apply])

/-- Covariance of associated-bundle pullback under `G`-equivariant fiber homeomorphisms
`ψ : F ≃ₜ F'`, expressed as a commuting square of total-space homeomorphisms. -/
theorem associatedFiberBundle_pullback_homeomorph_comm (f : C(B', B))
    (ψ : F ≃ₜ F') (hψ : ∀ (g : G) v, ψ (g • v) = g • ψ v) :
    (TauCeti.AssociatedBundle.homeomorph (P := (⇑f) *ᵖ P) ψ hψ).trans
      (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F') f) =
    (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f).trans
      (associatedFiberBundlePullbackFiberHomeomorph (G := G) (P := P) f ψ hψ) := by
  refine Homeomorph.ext fun ⟨x, u⟩ ↦ ?_
  rcases TauCeti.AssociatedBundle.exists_mk u with ⟨p, v, rfl⟩
  change TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F') f
      (TauCeti.AssociatedBundle.homeomorph (P := (⇑f) *ᵖ P) ψ hψ
        ⟨x, TauCeti.AssociatedBundle.mk G (P := (⇑f) *ᵖ P) p v⟩) =
    associatedFiberBundlePullbackFiberHomeomorph (G := G) (P := P) f ψ hψ
      (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f
        ⟨x, TauCeti.AssociatedBundle.mk G (P := (⇑f) *ᵖ P) p v⟩)
  rw [TauCeti.AssociatedBundle.homeomorph_mk,
    TauCeti.AssociatedBundle.pullbackHomeomorph_mk (G := G) (P := P) (F := F') f x p (ψ v),
    TauCeti.AssociatedBundle.pullbackHomeomorph_mk (G := G) (P := P) (F := F) f x p v]
  exact congrArg (Bundle.TotalSpace.mk' F' x)
    (associatedFiberBundleEquivAt_mk (G := G) (P := P) ψ hψ (p : P (f x)) v).symm

end AssociatedBundle

/-! ### Section 5: Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- The Möbius `ℤˣ`-valued Čech transition `1`-cocycle on the two-arc open cover of the circle
`AddCircle (1 : ℝ)`. -/
noncomputable def mobiusTransitionCocycle : TransitionCocycle ℤˣ TauCeti.twoArcCircleCover :=
  TransitionCocycle.ofIsContinuousGroupCocycle TauCeti.isContinuousGroupCocycle_mobiusCircleCocycle

/-- The bundled Möbius principal `ℤˣ`-bundle over the circle `AddCircle (1 : ℝ)`. -/
noncomputable def mobiusPrincipalGBundle : PrincipalGBundle ℤˣ (AddCircle (1 : ℝ)) :=
  PrincipalGBundle.ofCocycle mobiusTransitionCocycle
    TauCeti.isOpen_twoArcCircleCover TauCeti.twoArcCircleIndexAt
    TauCeti.mem_twoArcCircleCover_indexAt

/-- Non-triviality witness: the Möbius transition cocycle is not cohomologous to the trivial
cocycle on `TauCeti.twoArcCircleCover`. -/
theorem not_isCohomologous_mobius_id :
    ¬ mobiusTransitionCocycle.IsCohomologous
      (TransitionCocycle.id ℤˣ TauCeti.twoArcCircleCover) := by
  intro h
  have h1 : mobiusTransitionCocycle.toCechClass = 1 :=
    (TransitionCocycle.toCechClass_eq_one_iff mobiusTransitionCocycle).mpr h
  have hclass : mobiusTransitionCocycle.toCechClass = TauCeti.mobiusCircleClass := by
    rw [TauCeti.mobiusCircleClass_def]
    rfl
  exact TauCeti.mobiusCircleClass_ne_one (hclass.symm.trans h1)

/-- Negative sharpness witness for `TransitionCocycle`: the constant `-1` family on the two-arc
circle cover cannot be the transition function of any `TransitionCocycle`. -/
theorem not_exists_transitionCocycle_constNegOne :
    ¬ ∃ c : TransitionCocycle ℤˣ TauCeti.twoArcCircleCover,
      c.g = TauCeti.constNegOneCircleFamily := by
  rintro ⟨c, hc⟩
  apply TauCeti.not_isContinuousGroupCocycle_constNegOneCircleFamily
  rw [← hc]
  exact c.toIsContinuousGroupCocycle

/-- A non-trivial gauge coboundary cocycle on the two-arc circle cover obtained by conjugating
the identity cocycle by the locally constant gauge `h 0 = 1`, `h 1 = -1`. -/
noncomputable def coboundarySignCocycle : TransitionCocycle ℤˣ TauCeti.twoArcCircleCover where
  g i j _ := if i = j then 1 else -1
  cocycle i j k _ _ := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  continuousOn _ _ := continuousOn_const

/-- Positive witness for `IsCohomologous`: `coboundarySignCocycle` is distinct from `id`, yet
cohomologous to `TransitionCocycle.id ℤˣ TauCeti.twoArcCircleCover`. -/
theorem coboundarySignCocycle_ne_id_and_isCohomologous :
    coboundarySignCocycle ≠ TransitionCocycle.id ℤˣ TauCeti.twoArcCircleCover ∧
      coboundarySignCocycle.IsCohomologous
        (TransitionCocycle.id ℤˣ TauCeti.twoArcCircleCover) := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h01 := congrArg (fun c : TransitionCocycle ℤˣ TauCeti.twoArcCircleCover ↦
      c.g 0 1 (0 : AddCircle (1 : ℝ))) heq
    simp [coboundarySignCocycle] at h01
  · refine (TransitionCocycle.isCohomologous_iff _ _).mpr
      ⟨fun i _ ↦ if i = 0 then (1 : ℤˣ) else -1, fun i ↦ continuousOn_const,
        fun i j _ _ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [coboundarySignCocycle]

/-- Positive triviality witness: the trivial principal `ℤˣ`-bundle over `AddCircle (1 : ℝ)`
admits a continuous global section and is trivial. -/
theorem trivial_bundle_has_globalSection :
    ∃ σ : ∀ b, (PrincipalGBundle.trivial ℤˣ (AddCircle (1 : ℝ))).Fiber b,
      Continuous fun b ↦
        (⟨b, σ b⟩ : (PrincipalGBundle.trivial ℤˣ (AddCircle (1 : ℝ))).TotalSpace) :=
  ⟨(TauCeti.PrincipalBundle.GlobalTrivialization.trivial (AddCircle (1 : ℝ)) ℤˣ).sectionValue,
    (TauCeti.PrincipalBundle.GlobalTrivialization.trivial
      (AddCircle (1 : ℝ)) ℤˣ).continuous_sectionValue⟩

/-- Negative triviality witness: the Möbius principal `ℤˣ`-bundle over `AddCircle (1 : ℝ)` admits
no continuous global section and is therefore non-trivial. -/
theorem mobiusPrincipalGBundle_not_trivial :
    ¬ (Nonempty (TauCeti.PrincipalBundle.GlobalTrivialization ℤˣ mobiusPrincipalGBundle.Fiber) ∧
      Nonempty (TauCeti.PrincipalBundle.Equiv ℤˣ mobiusPrincipalGBundle.Fiber
        (Bundle.Trivial (AddCircle (1 : ℝ)) ℤˣ)) ∧
      IsHomeomorphicTrivialFiberBundle ℤˣ (π ℤˣ mobiusPrincipalGBundle.Fiber)) := by
  rw [PrincipalGBundle.trivial_iff_globalSection]
  exact TauCeti.not_exists_continuous_section_mobiusCircleBundle

/-- Concrete pullback trivialization witness: pulling back the non-trivial Möbius principal
`ℤˣ`-bundle along a constant map on `AddCircle (1 : ℝ)` yields a trivial principal bundle
admitting a continuous global section. -/
theorem mobiusPrincipalGBundle_pullback_const_trivial :
    ∃ σ : ∀ b, (mobiusPrincipalGBundle.pullback
        (ContinuousMap.const (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)))).Fiber b,
      Continuous fun b ↦ (⟨b, σ b⟩ :
        (mobiusPrincipalGBundle.pullback
          (ContinuousMap.const (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)))).TotalSpace) :=
  (PrincipalGBundle.trivial_iff_globalSection
    (mobiusPrincipalGBundle.pullback
      (ContinuousMap.const (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))))).mp
    (principalBundle_pullback_const_trivial ℤˣ mobiusPrincipalGBundle.Fiber
      (0 : AddCircle (1 : ℝ)))

end Witnesses

end PaperLib.AlgebraicTopology.FiberBundle
