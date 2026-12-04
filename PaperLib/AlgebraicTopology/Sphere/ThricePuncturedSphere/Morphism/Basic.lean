/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PermutationTriple.Morphism
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Regular
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.FiberFunctor

import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Factorization

/-!
# Covering Morphism Equivalence, Rigidity, and Deck-Group Automorphisms

This module establishes the full and faithful equivalence between morphisms of connected covers of
the thrice-punctured sphere and covering morphisms of their monodromy permutation triples, deducing
unique lifting rigidity, finite morphism bounds, sheet-fiber block structure, degree divisibility,
automatic invertibility of equal-degree morphisms and endomorphisms, surjectivity of covering
morphisms, and the deck-group self-isomorphism bridge. All results are proved under standard Lean
axioms.

## Main declarations

* `PaperLib.IsCoveringMap.monodromyTripleHom`,
  `PaperLib.ConnectedFiberNumberedCover.homToTripleHom`: induced permutation-triple morphisms.
* `PaperLib.ConnectedFiberNumberedCover.homEquivTripleHom`: full and faithful equivalence between
  covering morphisms and permutation-triple morphisms.
* `PaperLib.ConnectedFiberNumberedCover.hom_eq_of_homToTripleHom_apply_eq`,
  `PaperLib.ConnectedFiberNumberedCover.hom_eq_of_apply_eq`,
  `PaperLib.IsCoveringMap.monodromyTripleHom_injective`,
  `PaperLib.IsCoveringMap.natCard_hom_le`,
  `PaperLib.ConnectedFiberNumberedCover.natCard_hom_le`,
  `PaperLib.ConnectedFiberNumberedCover.dvd_of_nonempty_hom`: rigidity, morphism bounds, and degree
  divisibility.
* `PaperLib.ConnectedFiberNumberedCover.isoEquivHom`,
  `PaperLib.ConnectedFiberNumberedCover.isoSelfEquivHomSelf`,
  `PaperLib.ConnectedCover.isoSelfEquivHomSelf`,
  `PaperLib.ConnectedFiberNumberedCover.deckMulEquivIsoSelf`,
  `PaperLib.ConnectedFiberNumberedCover.isRegular_proj_iff_natCard_hom_self`: automatic
  invertibility of equal-degree morphisms and endomorphisms and deck-group identification.
* `PaperLib.ConnectedCoveringSpace.surjective_hom_left`: surjectivity of morphisms between connected
  covering spaces over locally path-connected bases.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 1, §1.3, ISBN 0-521-79540-0.
* A. Grothendieck, *Esquisse d'un Programme* (1997), in *Geometric Galois Actions*, Cambridge
  University Press, DOI 10.1017/cbo9780511758874.003.
-/

public section
noncomputable section

open CategoryTheory Equiv Equiv.Perm Function MulAction Topology
open TauCeti TauCeti.ThricePuncturedSphere

namespace PaperLib

/-! ### 1. Unbundled bridge from covering maps to monodromy-triple morphisms -/

namespace IsCoveringMap

section UnbundledBridge

variable {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
  {p : E → ThricePuncturedSphere} {q : F → ThricePuncturedSphere}
  {r : G → ThricePuncturedSphere} {k m n : ℕ}

/-- The covering morphism of monodromy permutation triples induced by a continuous map `f` over the
thrice-punctured sphere (`q ∘ f = p`) with respect to fiber numberings `ν` and `ν'`. -/
@[expose] def monodromyTripleHom (hp : _root_.IsCoveringMap p) (ν : p ⁻¹' {basePt} ≃ Fin m)
    (hq : _root_.IsCoveringMap q) (ν' : q ⁻¹' {basePt} ≃ Fin n) (f : C(E, F)) (hf : q ∘ f = p) :
    PermutationTriple.Hom (hp.monodromyTriple ν) (hq.monodromyTriple ν') :=
  ⟨fun i ↦ ν' (fiberMap f hf basePt (ν.symm i)),
    fun i ↦ by simpa using hp.semiconj_component_monodromyTriple ν hq ν' f hf 0 i,
    fun i ↦ by simpa using hp.semiconj_component_monodromyTriple ν hq ν' f hf 1 i⟩

/-- Defining equation for `PaperLib.IsCoveringMap.monodromyTripleHom`. -/
theorem monodromyTripleHom_def (hp : _root_.IsCoveringMap p) (ν : p ⁻¹' {basePt} ≃ Fin m)
    (hq : _root_.IsCoveringMap q) (ν' : q ⁻¹' {basePt} ≃ Fin n) (f : C(E, F)) (hf : q ∘ f = p) :
    (monodromyTripleHom hp ν hq ν' f hf : Fin m → Fin n) =
      fun i ↦ ν' (fiberMap f hf basePt (ν.symm i)) := rfl

/-- Pointwise evaluation of `PaperLib.IsCoveringMap.monodromyTripleHom` on a sheet index
`i : Fin m`. -/
@[simp, grind =] theorem monodromyTripleHom_apply (hp : _root_.IsCoveringMap p)
    (ν : p ⁻¹' {basePt} ≃ Fin m) (hq : _root_.IsCoveringMap q) (ν' : q ⁻¹' {basePt} ≃ Fin n)
    (f : C(E, F)) (hf : q ∘ f = p) (i : Fin m) :
    monodromyTripleHom hp ν hq ν' f hf i = ν' (fiberMap f hf basePt (ν.symm i)) := rfl

/-- The identity map over the thrice-punctured sphere induces the identity triple morphism. -/
@[simp] theorem monodromyTripleHom_id (hp : _root_.IsCoveringMap p) (ν : p ⁻¹' {basePt} ≃ Fin m) :
    monodromyTripleHom hp ν hp ν (ContinuousMap.id E) (funext fun _ ↦ rfl) =
      PermutationTriple.Hom.id (hp.monodromyTriple ν) := by
  refine PermutationTriple.Hom.ext fun i ↦ ν.symm.injective (Subtype.ext ?_)
  rw [monodromyTripleHom_apply, symm_apply_apply, fiberMap_apply_coe, ContinuousMap.id_apply,
    PermutationTriple.Hom.id_apply]

/-- Composition of maps over the thrice-punctured sphere induces composition of triple morphisms. -/
theorem monodromyTripleHom_comp (hp : _root_.IsCoveringMap p) (ν : p ⁻¹' {basePt} ≃ Fin m)
    (hq : _root_.IsCoveringMap q) (ν' : q ⁻¹' {basePt} ≃ Fin n)
    (hr : _root_.IsCoveringMap r) (ν'' : r ⁻¹' {basePt} ≃ Fin k)
    (f : C(E, F)) (hf : q ∘ f = p) (g : C(F, G)) (hg : r ∘ g = q) :
    monodromyTripleHom hp ν hr ν'' (g.comp f)
        (by rw [ContinuousMap.coe_comp, ← comp_assoc, hg, hf]) =
      (monodromyTripleHom hq ν' hr ν'' g hg).comp (monodromyTripleHom hp ν hq ν' f hf) := by
  refine PermutationTriple.Hom.ext fun i ↦ ν''.symm.injective (Subtype.ext ?_)
  rw [monodromyTripleHom_apply, PermutationTriple.Hom.comp_apply, monodromyTripleHom_apply,
    monodromyTripleHom_apply, symm_apply_apply, symm_apply_apply, fiberMap_apply_coe,
    fiberMap_apply_coe, symm_apply_apply, fiberMap_apply_coe, ContinuousMap.comp_apply]

/-- When the source total space `E` is path-connected, two continuous maps `E → F` over `U` into
any covering map `q : F → U` (connected or disconnected) are determined by their induced
monodromy-triple morphism. -/
theorem monodromyTripleHom_injective [PathConnectedSpace E] (hp : _root_.IsCoveringMap p)
    (ν : p ⁻¹' {basePt} ≃ Fin m) (hq : _root_.IsCoveringMap q) (ν' : q ⁻¹' {basePt} ≃ Fin n) :
    Injective (fun f : {f : C(E, F) // q ∘ f = p} ↦ monodromyTripleHom hp ν hq ν' f.1 f.2) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ h
  have hm := (hp.isConnected_monodromyTriple ν).ne_zero
  let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hi := DFunLike.congr_fun h i₀
  rw [monodromyTripleHom_apply, monodromyTripleHom_apply] at hi
  have he : f (ν.symm i₀).1 = g (ν.symm i₀).1 := by
    have hsub := congrArg Subtype.val (ν'.injective hi)
    rwa [fiberMap_apply_coe, fiberMap_apply_coe] at hsub
  exact Subtype.ext <| ContinuousMap.ext <|
    congrFun (hq.eq_of_comp_eq f.continuous g.continuous (hf.trans hg.symm) (ν.symm i₀).1 he)

/-- Morphisms over `U` from a path-connected finite-sheeted cover `p : E → U` to any `n`-sheeted
cover `q : F → U` form a finite type. -/
theorem finite_hom [PathConnectedSpace E] (hp : _root_.IsCoveringMap p) (ν : p ⁻¹' {basePt} ≃ Fin m)
    (hq : _root_.IsCoveringMap q) (ν' : q ⁻¹' {basePt} ≃ Fin n) :
    Finite {f : C(E, F) // q ∘ f = p} :=
  Finite.of_injective _ (monodromyTripleHom_injective hp ν hq ν')

/-- From a path-connected finite-sheeted cover `p : E → U` to any `n`-sheeted cover `q : F → U`
(connected or disconnected), there are at most `n` covering morphisms over `U`. -/
theorem natCard_hom_le [PathConnectedSpace E] (hp : _root_.IsCoveringMap p)
    (ν : p ⁻¹' {basePt} ≃ Fin m) (hq : _root_.IsCoveringMap q) (ν' : q ⁻¹' {basePt} ≃ Fin n) :
    Nat.card {f : C(E, F) // q ∘ f = p} ≤ n := by
  have := finite_hom hp ν hq ν'
  exact (Nat.card_le_card_of_injective _ (monodromyTripleHom_injective hp ν hq ν')).trans
    (by rw [Nat.card_eq_fintype_card]; exact
      PermutationTriple.card_hom_le_of_isConnected (hp.isConnected_monodromyTriple ν))

end UnbundledBridge

end IsCoveringMap

/-! ### 2. Full and faithful morphism equivalence, rigidity, and endomorphism invertibility -/

namespace ConnectedFiberNumberedCover

section HomToTripleHom

variable {k m n : ℕ}
  (c : TauCeti.ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt m)
  (d : TauCeti.ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n)
  (c' : TauCeti.ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt k)

/-- The covering morphism of monodromy permutation triples induced by `f : c.cover ⟶ d.cover`. -/
@[expose] def homToTripleHom (f : c.cover ⟶ d.cover) :
    PermutationTriple.Hom (c.connectedTriple : PermutationTriple m)
      (d.connectedTriple : PermutationTriple n) :=
  let φ := PaperLib.IsCoveringMap.monodromyTripleHom c.cover.isCoveringMap_proj c.ν
    d.cover.isCoveringMap_proj d.ν f.hom.left.hom
    (CoveringSpace.proj_hom_comp_hom_left_hom ((TauCeti.ConnectedCoveringSpace.forget _).map f))
  ⟨φ,
    fun i ↦ by
      rw [TauCeti.ConnectedFiberNumberedCover.coe_connectedTriple,
        TauCeti.ConnectedFiberNumberedCover.coe_connectedTriple]
      exact φ.map_σ0 i,
    fun i ↦ by
      rw [TauCeti.ConnectedFiberNumberedCover.coe_connectedTriple,
        TauCeti.ConnectedFiberNumberedCover.coe_connectedTriple]
      exact φ.map_σ1 i⟩

/-- Defining equation for `PaperLib.ConnectedFiberNumberedCover.homToTripleHom`. -/
theorem homToTripleHom_def (f : c.cover ⟶ d.cover) :
    (homToTripleHom c d f : Fin m → Fin n) = fun i ↦ d.ν (fiberMap f.hom.left.hom
      (CoveringSpace.proj_hom_comp_hom_left_hom ((TauCeti.ConnectedCoveringSpace.forget _).map f))
      basePt (c.ν.symm i)) := rfl

/-- Pointwise evaluation of `PaperLib.ConnectedFiberNumberedCover.homToTripleHom` on a sheet
index. -/
@[simp, grind =] theorem homToTripleHom_apply (f : c.cover ⟶ d.cover) (i : Fin m) :
    homToTripleHom c d f i = d.ν (fiberMap f.hom.left.hom
      (CoveringSpace.proj_hom_comp_hom_left_hom ((TauCeti.ConnectedCoveringSpace.forget _).map f))
      basePt (c.ν.symm i)) := rfl

/-- Evaluation of `homToTripleHom` expressed via `CoveringSpace.fiberFunctor`. -/
theorem homToTripleHom_apply_fiberFunctor (f : c.cover ⟶ d.cover) (i : Fin m) :
    homToTripleHom c d f i = d.ν ((CoveringSpace.fiberFunctor basePt).map
      ((TauCeti.ConnectedCoveringSpace.forget _).map f) (c.ν.symm i)) := by
  rw [CoveringSpace.fiberFunctor_map]; rfl

/-- Mapping the `i`-th sheet point of `c.cover` under `f` recovers the `(homToTripleHom c d f i)`-th
sheet point of `d.cover`. -/
theorem coe_symm_homToTripleHom_apply (f : c.cover ⟶ d.cover) (i : Fin m) :
    (d.ν.symm (homToTripleHom c d f i) : (d.cover : TopCat)) = f.hom.left (c.ν.symm i).1 := by
  rw [homToTripleHom_apply, symm_apply_apply]; exact fiberMap_apply_coe _ _ basePt (c.ν.symm i)

/-- The identity morphism on `c.cover` induces the identity permutation-triple morphism. -/
@[simp] theorem homToTripleHom_id :
    homToTripleHom c c (𝟙 c.cover) =
      PermutationTriple.Hom.id (c.connectedTriple : PermutationTriple m) := by
  refine PermutationTriple.Hom.ext fun i ↦ c.ν.symm.injective (Subtype.ext ?_)
  rw [coe_symm_homToTripleHom_apply, PermutationTriple.Hom.id_apply]; rfl

/-- Composition of covering morphisms induces composition of permutation-triple morphisms. -/
@[simp] theorem homToTripleHom_comp (f : c.cover ⟶ d.cover) (g : d.cover ⟶ c'.cover) :
    homToTripleHom c c' (f ≫ g) = (homToTripleHom d c' g).comp (homToTripleHom c d f) := by
  refine PermutationTriple.Hom.ext fun i ↦ c'.ν.symm.injective (Subtype.ext ?_)
  rw [coe_symm_homToTripleHom_apply, PermutationTriple.Hom.comp_apply,
    coe_symm_homToTripleHom_apply, coe_symm_homToTripleHom_apply]; rfl

end HomToTripleHom

section Equivalence

variable {m n : ℕ}
  (c : TauCeti.ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt m)
  (d : TauCeti.ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n)

private abbrev connectedFiberActionFunctor :
    TauCeti.ConnectedCoveringSpace (TopCat.of ThricePuncturedSphere) ⥤
      Action (Type 0) (FundamentalGroup (TopCat.of ThricePuncturedSphere) basePt) :=
  TauCeti.ConnectedCoveringSpace.forget (TopCat.of ThricePuncturedSphere) ⋙
    CoveringSpace.fiberActionFunctor (X := TopCat.of ThricePuncturedSphere) basePt

private local instance instFaithfulConnectedFiberActionFunctor :
    connectedFiberActionFunctor.Faithful :=
  have := @CoveringSpace.fiberActionFunctor_faithful (TopCat.of ThricePuncturedSphere) basePt
    (inferInstanceAs (PathConnectedSpace ThricePuncturedSphere))
  inferInstance

private local instance instFullConnectedFiberActionFunctor : connectedFiberActionFunctor.Full :=
  have := @CoveringSpace.fiberActionFunctor_full (TopCat.of ThricePuncturedSphere) basePt
    (inferInstanceAs (PathConnectedSpace ThricePuncturedSphere))
    (inferInstanceAs (LocallyPathConnectedSpace ThricePuncturedSphere))
  inferInstance

private theorem semiconj_monodromyPerm_of_tripleHom
    (φ : PermutationTriple.Hom (c.connectedTriple : PermutationTriple m)
      (d.connectedTriple : PermutationTriple n))
    (γ : FundamentalGroup ThricePuncturedSphere basePt) (i : Fin m) :
    φ ((c.ν.permCongrHom.toMonoidHom.comp
        (c.cover.isCoveringMap_proj.monodromyPerm basePt)) γ i) =
      (d.ν.permCongrHom.toMonoidHom.comp
        (d.cover.isCoveringMap_proj.monodromyPerm basePt)) γ (φ i) := by
  let ρc := c.ν.permCongrHom.toMonoidHom.comp (c.cover.isCoveringMap_proj.monodromyPerm basePt)
  let ρd := d.ν.permCongrHom.toMonoidHom.comp (d.cover.isCoveringMap_proj.monodromyPerm basePt)
  have hmem : γ ∈ Subgroup.closure {periph0, periph1} := by
    rw [closure_periph0_periph1]; exact Subgroup.mem_top γ
  refine Subgroup.closure_induction (p := fun g _ ↦ ∀ j, φ (ρc g j) = ρd g (φ j))
    (fun g hg j ↦ ?_) (fun j ↦ by simp [ρc, ρd])
    (fun _ _ _ _ ih₁ ih₂ j ↦ by
      rw [map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, ih₁, ih₂])
    (fun g _ ih j ↦ (ρd g).injective <| by
      rw [map_inv, map_inv, Perm.inv_def, Perm.inv_def, (ρd g).apply_symm_apply, ← ih,
        (ρc g).apply_symm_apply]) hmem i
  rcases Set.mem_insert_iff.mp hg with rfl | hg
  · rw [show ρc periph0 = (c.connectedTriple : PermutationTriple m).σ0 by
        rw [TauCeti.ConnectedFiberNumberedCover.coe_connectedTriple,
          _root_.IsCoveringMap.monodromyTriple_σ0]
        rfl,
      show ρd periph0 = (d.connectedTriple : PermutationTriple n).σ0 by
        rw [TauCeti.ConnectedFiberNumberedCover.coe_connectedTriple,
          _root_.IsCoveringMap.monodromyTriple_σ0]
        rfl]
    exact φ.map_σ0 j
  · rw [Set.mem_singleton_iff.mp hg,
      show ρc periph1 = (c.connectedTriple : PermutationTriple m).σ1 by
        rw [TauCeti.ConnectedFiberNumberedCover.coe_connectedTriple,
          _root_.IsCoveringMap.monodromyTriple_σ1]
        rfl,
      show ρd periph1 = (d.connectedTriple : PermutationTriple n).σ1 by
        rw [TauCeti.ConnectedFiberNumberedCover.coe_connectedTriple,
          _root_.IsCoveringMap.monodromyTriple_σ1]
        rfl]
    exact φ.map_σ1 j

private def fiberActionHomOfTripleHom
    (φ : PermutationTriple.Hom (c.connectedTriple : PermutationTriple m)
      (d.connectedTriple : PermutationTriple n)) :
    connectedFiberActionFunctor.obj c.cover ⟶ connectedFiberActionFunctor.obj d.cover where
  hom := ↾fun e ↦ d.ν.symm (φ (c.ν e))
  comm γ := ConcreteCategory.hom_ext _ _ fun (e : ⇑c.cover.proj ⁻¹' {basePt}) ↦
    d.ν.injective <| by
      change d.ν (d.ν.symm (φ (c.ν (c.cover.isCoveringMap_proj.monodromy γ.asHom e)))) =
        d.ν (d.cover.isCoveringMap_proj.monodromy γ.asHom (d.ν.symm (φ (c.ν e))))
      rw [d.ν.apply_symm_apply]
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, permCongrHom_coe, permCongr_apply,
        c.ν.symm_apply_apply e, _root_.IsCoveringMap.coe_monodromyPerm] using
        semiconj_monodromyPerm_of_tripleHom c d φ γ (c.ν e)

/-- `homToTripleHom` is injective on morphisms of connected covers. -/
theorem homToTripleHom_injective : Injective (homToTripleHom c d) := fun f₁ f₂ h ↦
  connectedFiberActionFunctor.map_injective <| Action.Hom.ext <| ConcreteCategory.hom_ext _ _
    fun (e : ⇑c.cover.proj ⁻¹' {basePt}) ↦ by
      have hi := DFunLike.congr_fun h (c.ν e)
      rw [homToTripleHom_apply, homToTripleHom_apply, c.ν.symm_apply_apply] at hi
      change ((CoveringSpace.fiberActionFunctor basePt).map
          ((TauCeti.ConnectedCoveringSpace.forget _).map f₁)).hom e =
        ((CoveringSpace.fiberActionFunctor basePt).map
          ((TauCeti.ConnectedCoveringSpace.forget _).map f₂)).hom e
      rw [CoveringSpace.fiberActionFunctor_map_hom, CoveringSpace.fiberActionFunctor_map_hom]
      exact d.ν.injective hi

/-- **Single-sheet rigidity.** Two morphisms coincide if their sheet maps agree at one sheet. -/
theorem hom_eq_of_homToTripleHom_apply_eq {f g : c.cover ⟶ d.cover} {i : Fin m}
    (h : homToTripleHom c d f i = homToTripleHom c d g i) : f = g :=
  homToTripleHom_injective c d
    ((homToTripleHom c d f).eq_of_apply_eq c.connectedTriple.2.isPretransitive h)

/-- **Single-point fiber rigidity.** Two morphisms agreeing at one point over `basePt` coincide. -/
theorem hom_eq_of_apply_eq {f g : c.cover ⟶ d.cover} (e : ⇑c.cover.proj ⁻¹' {basePt})
    (h : f.hom.left e.1 = g.hom.left e.1) : f = g :=
  hom_eq_of_homToTripleHom_apply_eq c d (i := c.ν e) <| d.ν.symm.injective <| Subtype.ext <| by
    rw [coe_symm_homToTripleHom_apply, coe_symm_homToTripleHom_apply, c.ν.symm_apply_apply, h]

private theorem homToTripleHom_preimage
    (φ : PermutationTriple.Hom (c.connectedTriple : PermutationTriple m)
      (d.connectedTriple : PermutationTriple n)) :
    homToTripleHom c d
      (connectedFiberActionFunctor.preimage (fiberActionHomOfTripleHom c d φ)) = φ :=
  PermutationTriple.Hom.ext fun i ↦ by
    have hi := congrArg (fun ψ ↦ ψ.hom (c.ν.symm i))
      (connectedFiberActionFunctor.map_preimage (fiberActionHomOfTripleHom c d φ))
    change ((CoveringSpace.fiberActionFunctor basePt).map
      ((TauCeti.ConnectedCoveringSpace.forget _).map
        (connectedFiberActionFunctor.preimage _))).hom (c.ν.symm i) =
      d.ν.symm (φ (c.ν (c.ν.symm i))) at hi
    rw [CoveringSpace.fiberActionFunctor_map_hom, c.ν.apply_symm_apply] at hi
    exact (congrArg d.ν hi).trans (d.ν.apply_symm_apply (φ i))

/-- **Full and faithful equivalence for numbered covers.** Morphisms `c.cover ⟶ d.cover`
correspond bijectively to covering morphisms between their monodromy permutation triples. -/
def homEquivTripleHom :
    (c.cover ⟶ d.cover) ≃
      PermutationTriple.Hom (c.connectedTriple : PermutationTriple m)
        (d.connectedTriple : PermutationTriple n) :=
  ⟨homToTripleHom c d,
    fun φ ↦ connectedFiberActionFunctor.preimage (fiberActionHomOfTripleHom c d φ),
    fun f ↦ homToTripleHom_injective c d (homToTripleHom_preimage c d (homToTripleHom c d f)),
    homToTripleHom_preimage c d⟩

/-- Forward action of `homEquivTripleHom` coincides with `homToTripleHom`. -/
@[simp] theorem homEquivTripleHom_apply (f : c.cover ⟶ d.cover) :
    homEquivTripleHom c d f = homToTripleHom c d f := (rfl)

/-- Applying `homToTripleHom` to `(homEquivTripleHom c d).symm φ` recovers `φ`. -/
@[simp] theorem homToTripleHom_homEquivTripleHom_symm
    (φ : PermutationTriple.Hom (c.connectedTriple : PermutationTriple m)
      (d.connectedTriple : PermutationTriple n)) :
    homToTripleHom c d ((homEquivTripleHom c d).symm φ) = φ :=
  (homEquivTripleHom c d).apply_symm_apply φ

/-- Action of `(homEquivTripleHom c d).symm φ` on the `i`-th sheet point over `basePt`. -/
@[simp] theorem homEquivTripleHom_symm_apply_coe
    (φ : PermutationTriple.Hom (c.connectedTriple : PermutationTriple m)
      (d.connectedTriple : PermutationTriple n)) (i : Fin m) :
    (((homEquivTripleHom c d).symm φ).hom.left (c.ν.symm i).1 : (d.cover : TopCat)) =
      (d.ν.symm (φ i)).1 := by
  rw [← coe_symm_homToTripleHom_apply c d, homToTripleHom_homEquivTripleHom_symm]

/-- Morphisms between finite connected covers of the thrice-punctured sphere form a finite type. -/
scoped instance instFiniteHomCover : Finite (c.cover ⟶ d.cover) :=
  Finite.of_equiv _ (homEquivTripleHom c d).symm

/-- There are at most `n` covering morphisms from `c.cover` to a degree-`n` cover `d.cover`. -/
theorem natCard_hom_le : Nat.card (c.cover ⟶ d.cover) ≤ n := by
  rw [Nat.card_congr (homEquivTripleHom c d), Nat.card_eq_fintype_card]
  exact PermutationTriple.card_hom_le_of_isConnected c.connectedTriple.2

/-- Every sheet fiber `(homToTripleHom c d f) ⁻¹' {j}` is a block of imprimitivity for `c`. -/
theorem isBlock_preimage_homToTripleHom (f : c.cover ⟶ d.cover) (j : Fin n) :
    IsBlock (c.connectedTriple : PermutationTriple m).monodromyGroup
      (homToTripleHom c d f ⁻¹' {j}) :=
  (homToTripleHom c d f).isBlock_preimage_singleton j

/-- **Uniform sheet-degree formula.** `(homToTripleHom c d f ⁻¹' {j}).ncard * n = m`. -/
theorem ncard_preimage_homToTripleHom_mul_eq (f : c.cover ⟶ d.cover) (j : Fin n) :
    (homToTripleHom c d f ⁻¹' {j}).ncard * n = m :=
  (homToTripleHom c d f).ncard_preimage_singleton_mul_eq d.connectedTriple.2 j

/-- If a covering morphism `c.cover ⟶ d.cover` exists, the degree `n` of `d` divides `m`. -/
theorem dvd_of_nonempty_hom (h : Nonempty (c.cover ⟶ d.cover)) : n ∣ m :=
  PermutationTriple.dvd_of_nonempty_hom c.connectedTriple.2.ne_zero d.connectedTriple.2
    (h.map (homEquivTripleHom c d))

end Equivalence

section EqualDegreeAndDeck

variable {n : ℕ}
  (c d : TauCeti.ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n)

/-- Between connected degree-`n` covers of equal degree, every morphism is an isomorphism. -/
def isoEquivHom : (c.cover ≅ d.cover) ≃ (c.cover ⟶ d.cover) where
  toFun e := e.hom
  invFun f :=
    let φ := homToTripleHom c d f
    let hbij : Bijective φ := Finite.surjective_iff_bijective.mp
      (φ.surjective_of_isConnected c.connectedTriple.2.ne_zero d.connectedTriple.2)
    let eT : PermutationTriple.Iso (c.connectedTriple : PermutationTriple n)
        (d.connectedTriple : PermutationTriple n) :=
      ⟨Equiv.ofBijective φ hbij, φ.map_σ0, φ.map_σ1⟩
    have heT : ∀ x, eT x = φ x := Equiv.ofBijective_apply φ hbij
    { hom := f
      inv := (homEquivTripleHom d c).symm eT.symm.toHom
      hom_inv_id := (homToTripleHom_injective c c) <| by
        rw [homToTripleHom_comp, homToTripleHom_id, homToTripleHom_homEquivTripleHom_symm]
        exact PermutationTriple.Hom.ext fun i ↦ by
          change eT.symm (φ i) = i; rw [← heT i, eT.symm_apply_apply]
      inv_hom_id := (homToTripleHom_injective d d) <| by
        rw [homToTripleHom_comp, homToTripleHom_id, homToTripleHom_homEquivTripleHom_symm]
        exact PermutationTriple.Hom.ext fun j ↦ by
          change φ (eT.symm j) = j; rw [← heT (eT.symm j), eT.apply_symm_apply] }
  left_inv e := by ext; rfl
  right_inv _ := rfl

/-- Forward map of `isoEquivHom` extracts the underlying morphism `e.hom`. -/
@[simp] theorem isoEquivHom_apply (e : c.cover ≅ d.cover) : isoEquivHom c d e = e.hom := (rfl)

/-- Underlying morphism of `(isoEquivHom c d).symm f` is `f`. -/
@[simp] theorem isoEquivHom_symm_apply_hom (f : c.cover ⟶ d.cover) :
    ((isoEquivHom c d).symm f).hom = f := (rfl)

/-- Every endomorphism of `c.cover` is an isomorphism. -/
@[expose] def isoSelfEquivHomSelf : (c.cover ≅ c.cover) ≃ (c.cover ⟶ c.cover) :=
  isoEquivHom c c

/-- Forward map of `isoSelfEquivHomSelf` extracts the underlying endomorphism `e.hom`. -/
@[simp] theorem isoSelfEquivHomSelf_apply (e : c.cover ≅ c.cover) :
    isoSelfEquivHomSelf c e = e.hom := (rfl)

/-- Underlying endomorphism of `(isoSelfEquivHomSelf c).symm f` is `f`. -/
@[simp] theorem isoSelfEquivHomSelf_symm_apply_hom (f : c.cover ⟶ c.cover) :
    ((isoSelfEquivHomSelf c).symm f).hom = f := (rfl)

/-- The deck group of `c.cover.proj` is isomorphic to the self-isomorphism group `Iso t t`. -/
def deckMulEquivIsoSelf :
    deck ⇑c.cover.proj ≃*
      PermutationTriple.Iso (c.connectedTriple : PermutationTriple n)
        (c.connectedTriple : PermutationTriple n) :=
  c.deckMulEquiv.trans
    (PermutationTriple.isoSelfMulEquivAutomorphismGroup
      (c.connectedTriple : PermutationTriple n)).symm

/-- Defining equation for `PaperLib.ConnectedFiberNumberedCover.deckMulEquivIsoSelf`. -/
theorem deckMulEquivIsoSelf_def :
    deckMulEquivIsoSelf c = c.deckMulEquiv.trans
      (PermutationTriple.isoSelfMulEquivAutomorphismGroup
        (c.connectedTriple : PermutationTriple n)).symm := (rfl)

/-- Pointwise evaluation of `deckMulEquivIsoSelf c φ` agrees with `c.deckPerm φ`. -/
@[simp, grind =] theorem deckMulEquivIsoSelf_apply (φ : deck ⇑c.cover.proj) (i : Fin n) :
    deckMulEquivIsoSelf c φ i = c.deckPerm φ i := by
  rw [deckMulEquivIsoSelf_def, MulEquiv.trans_apply,
    PermutationTriple.isoSelfMulEquivAutomorphismGroup_symm_apply,
    TauCeti.ConnectedFiberNumberedCover.coe_deckMulEquiv_apply]

/-- Action of `(deckMulEquivIsoSelf c).symm e` on the `i`-th numbered fiber point over `basePt`. -/
@[simp] theorem deckMulEquivIsoSelf_symm_smul
    (e : PermutationTriple.Iso (c.connectedTriple : PermutationTriple n)
      (c.connectedTriple : PermutationTriple n)) (i : Fin n) :
    (deckMulEquivIsoSelf c).symm e • c.ν.symm i = c.ν.symm (e i) :=
  c.deckMulEquiv_symm_smul (PermutationTriple.isoSelfMulEquivAutomorphismGroup _ e) i

/-- The number of covering endomorphisms of `c.cover` equals the order of its deck group. -/
theorem natCard_hom_self_eq_card_deck :
    Nat.card (c.cover ⟶ c.cover) = Nat.card (deck ⇑c.cover.proj) := by
  rw [Nat.card_congr (homEquivTripleHom c c), Nat.card_eq_fintype_card,
    c.connectedTriple.2.card_hom_self_eq_card_automorphismGroup,
    Nat.card_congr c.deckMulEquiv.toEquiv]

/-- A connected degree-`n` cover `c` is regular iff `Nat.card (c.cover ⟶ c.cover) = n`. -/
theorem isRegular_proj_iff_natCard_hom_self :
    Deck.IsRegular ⇑c.cover.proj ↔ Nat.card (c.cover ⟶ c.cover) = n := by
  rw [c.isRegular_proj_iff, c.isRegular_iff_card_deck, natCard_hom_self_eq_card_deck c]

end EqualDegreeAndDeck

end ConnectedFiberNumberedCover

namespace ConnectedCover

/-- Every endomorphism of a connected degree-`n` cover of the thrice-punctured sphere is an
isomorphism. -/
@[expose] def isoSelfEquivHomSelf {n : ℕ}
    (C : TauCeti.ConnectedCover (X := TopCat.of ThricePuncturedSphere) basePt n) :
    (C.cover ≅ C.cover) ≃ (C.cover ⟶ C.cover) :=
  PaperLib.ConnectedFiberNumberedCover.isoSelfEquivHomSelf
    (⟨C.cover, C.nonempty_equiv_fin.some⟩ :
      TauCeti.ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n)

/-- Forward map of `PaperLib.ConnectedCover.isoSelfEquivHomSelf` extracts the underlying
endomorphism. -/
@[simp] theorem isoSelfEquivHomSelf_apply {n : ℕ}
    (C : TauCeti.ConnectedCover (X := TopCat.of ThricePuncturedSphere) basePt n)
    (e : C.cover ≅ C.cover) :
    isoSelfEquivHomSelf C e = e.hom := (rfl)

/-- Underlying endomorphism of `(PaperLib.ConnectedCover.isoSelfEquivHomSelf C).symm f` is `f`. -/
@[simp] theorem isoSelfEquivHomSelf_symm_apply_hom {n : ℕ}
    (C : TauCeti.ConnectedCover (X := TopCat.of ThricePuncturedSphere) basePt n)
    (f : C.cover ⟶ C.cover) :
    ((isoSelfEquivHomSelf C).symm f).hom = f := (rfl)

end ConnectedCover

/-! ### 3. Surjectivity of morphisms between connected covering spaces -/

namespace ConnectedCoveringSpace

universe u

/-- Every morphism between connected covering spaces over a locally path-connected space is
surjective on total spaces. -/
theorem surjective_hom_left {X : TopCat.{u}} [LocallyPathConnectedSpace X]
    {p q : TauCeti.ConnectedCoveringSpace X} (f : p ⟶ q) : Surjective f.hom.left :=
  (p.isCoveringMap_proj.of_comp_eq q.isCoveringMap_proj f.hom.left.hom.continuous
    (funext (ConcreteCategory.congr_hom (CoveringSpace.FullSubcategory.w f)))).surjective

end ConnectedCoveringSpace

end PaperLib
