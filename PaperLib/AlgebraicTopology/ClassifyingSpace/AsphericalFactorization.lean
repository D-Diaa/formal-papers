/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import PaperLib.AlgebraicTopology.ClassifyingSpace.BalancedProduct
import PaperLib.AlgebraicTopology.ClassifyingSpace.Cohomology
import PaperLib.AlgebraicTopology.ClassifyingSpace.HomotopyQuotient
import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
import PaperLib.AlgebraicTopology.Duality.NoncompactPoincareDuality
import PaperLib.AlgebraicTopology.Duality.PoincareDuality
import PaperLib.AlgebraicTopology.Duality.RealCoefficients
import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.LocallySimplyConnected
import PaperLib.AlgebraicTopology.UniversalCover.GaloisCover
import PaperLib.AlgebraicTopology.UniversalCover.Homotopy
import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
import TauCeti.AlgebraicTopology.Singular.Point
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Geometry.Manifold.LocallyContractible
import TauCeti.Geometry.Manifold.SMulGroupoid
import TauCeti.Topology.Covering.Prod
import TauCeti.Topology.Homotopy.Covering
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic

/-!
# Aspherical Cohomology Factorization, Degree Vanishing, and Low-Dimensional Manifold Vanishing

This module establishes the classifying-space cohomology factorization principle for continuous maps
from quotients of simply connected regular covering spaces into manifolds with vanishing higher
homotopy groups, deduces topological degree vanishing when the classifying space has trivial real
cohomology in the target dimension, and proves real cohomology vanishing above the manifold
dimension for classifying spaces of fundamental groups of closed aspherical manifolds. All results
are proved unconditionally under standard Lean axioms.

## Main results

In `PaperLib.AlgebraicTopology.ClassifyingSpace`:

* `singularCohomologyMap_eq_zero_of_subsingleton_classifyingSpace`: if `p : X → M` is a quotient
  covering map with `X` connected, locally path-connected, and simply connected, `N` is a connected
  topological manifold without boundary with `π_k(N) = 0` for all `k ≥ 2`, and `H^n(BΓ; ℝ) = 0`,
  then `f^* : H^n(N; ℝ) → H^n(M; ℝ)` vanishes for every `f : C(M, N)`.
* `degree_eq_zero_of_subsingleton_classifyingSpace`: under the additional hypothesis that `M` and
  `N` are compact Hausdorff oriented `n`-manifolds, `oM.degree oN hF f = 0`.
* `subsingleton_classifyingSpace_singularCohomology_of_groupCohomology`,
  `subsingleton_classifyingSpace_singularCohomology_real_of_groupCohomology`: vanishing of group
  cohomology `H^n(G, M)` with trivial coefficients implies vanishing of `H^n(BG; M)`.
* `subsingleton_classifyingSpace_singularCohomology_of_gt`,
  `subsingleton_classifyingSpace_singularCohomology_of_contractible_of_gt`: for any compact
  Hausdorff `d`-manifold `Q` covered by a quotient covering map from a nonempty weakly contractible
  (or contractible) space `Y`, `H^m(BG; ℝ) = 0` for every `m > d`.
* `subsingleton_classifyingSpace_singularCohomology_int`,
  `subsingleton_classifyingSpace_singularCohomology_int_prod_int`,
  `subsingleton_classifyingSpace_singularCohomology_upperHalfSpace_quotient`: vanishing of
  `H^m(Bℤ; ℝ)` for `m ≥ 2`, `H^m(B(ℤ × ℤ); ℝ)` for `m ≥ 3`, and `H^m(BΛ₀; ℝ)` for `m ≥ 3`
  whenever `Λ₀ ≤ Isom(ℍ²)` is torsion-free, properly discontinuous, and cocompact.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Ch. 1 §1.B and Ch. 3 §3.3,
  ISBN `0-521-79540-0`, `Zbl 1044.55001`.
* K. S. Brown, *Cohomology of Groups*, Springer (1982), `doi:10.1007/978-1-4684-9327-6`.
* T. tom Dieck, *Algebraic Topology*, European Mathematical Society (2008), `doi:10.4171/048`.
-/

public section

noncomputable section

open CategoryTheory MulAction Set Topology
open scoped ContDiff ContinuousMap Manifold Topology.Homotopy

universe u

namespace PaperLib.AlgebraicTopology.ClassifyingSpace

/-! ### Equivariant Universal-Cover Lift and Cohomology Factorization -/

/-- Lift `f ∘ p : X → N` equivariantly to the based-path universal cover of `N` along a group
homomorphism `Γ →* deck q`. -/
private lemma exists_equivariant_lift_universalCover
    {X M N E Γ : Type}
    [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    [TopologicalSpace M] [Group Γ] [MulAction Γ X] {p : X → M} (hp : IsQuotientCoveringMap p Γ)
    [TopologicalSpace N] [ConnectedSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E N]
    (f : C(M, N)) (x₀ : X) :
    let y₀ : N := f (p x₀)
    have _ : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace E N
    have _ : PathConnectedSpace N := .of_locallyPathConnectedSpace
    have _ : StronglyLocallyContractibleSpace E :=
      (modelWithCornersSelf ℝ E).stronglyLocallyContractibleSpace
    have _ : TauCeti.LocallySimplyConnectedSpace N :=
      ChartedSpace.locallySimplyConnectedSpace E N
    ∃ (φ : Γ →* deck (TauCeti.UniversalCover.proj (x₀ := y₀)))
      (fLift : C(X, TauCeti.UniversalCover y₀)),
      (∀ x : X, TauCeti.UniversalCover.proj (fLift x) = f (p x)) ∧
      (∀ (g : Γ) (x : X), fLift (g • x) = φ g • fLift x) := by
  let y₀ : N := f (p x₀)
  have _ : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace E N
  have _ : PathConnectedSpace N := .of_locallyPathConnectedSpace
  have _ : StronglyLocallyContractibleSpace E :=
    (modelWithCornersSelf ℝ E).stronglyLocallyContractibleSpace
  have _ : TauCeti.LocallySimplyConnectedSpace N :=
    ChartedSpace.locallySimplyConnectedSpace E N
  let Ñ := TauCeti.UniversalCover y₀
  let q : Ñ → N := TauCeti.UniversalCover.proj (x₀ := y₀)
  have hq_cov : IsCoveringMap q := TauCeti.UniversalCover.isCoveringMap y₀
  have hq_gal : _root_.AlgebraicTopology.IsGaloisCover q :=
    _root_.AlgebraicTopology.GaloisCover.isGaloisCover_universalCover_proj y₀
  let Λ := deck q
  have hq_quot : IsQuotientCoveringMap q Λ := hq_gal.isQuotientCoveringMap
  have _ : IsCancelSMul Λ Ñ := hq_quot.isCancelSMul
  let u₀ : Ñ := (TauCeti.UniversalCover.basepointLift y₀ : Ñ)
  have hu₀ : q u₀ = f (p x₀) := TauCeti.UniversalCover.proj_basepointLift y₀
  let fp : C(X, N) := f.comp ⟨p, hp.continuous⟩
  obtain ⟨fLift, ⟨hfLift0, hq_fLift⟩, -⟩ :=
    hq_cov.existsUnique_continuousMap_lifts_of_subsingleton_fundamentalGroup
      (f := fp) (a₀ := x₀) (e₀ := u₀) hu₀
  have hq_fLift_pt : ∀ x : X, q (fLift x) = f (p x) := fun x ↦ congrFun hq_fLift x
  have hφ_ex : ∀ g : Γ, ∃ d : Λ, d • u₀ = fLift (g • x₀) := by
    intro g
    have hq_eq : q (fLift (g • x₀)) = q u₀ := by
      rw [hq_fLift_pt (g • x₀), hp.map_smul g, hu₀]
    exact hq_quot.apply_eq_iff_mem_orbit.1 hq_eq
  choose φ_fun hφ_base using hφ_ex
  have hφ_equiv : ∀ (g : Γ) (x : X), fLift (g • x) = φ_fun g • fLift x := by
    intro g x
    have hcomp :
        q ∘ (fun z : X ↦ fLift (g • z)) = q ∘ (fun z : X ↦ φ_fun g • fLift z) := by
      funext z
      change q (fLift (g • z)) = q (φ_fun g • fLift z)
      rw [hq_fLift_pt (g • z), hp.map_smul g, hq_quot.map_smul (φ_fun g), hq_fLift_pt z]
    have hcont1 : Continuous (fun z : X ↦ fLift (g • z)) :=
      fLift.continuous.comp (hp.continuous_const_smul g)
    have hcont2 : Continuous (fun z : X ↦ φ_fun g • fLift z) :=
      (hq_quot.continuous_const_smul (φ_fun g)).comp fLift.continuous
    have hat0 : fLift (g • x₀) = φ_fun g • fLift x₀ := by
      rw [hfLift0]
      exact (hφ_base g).symm
    exact congrFun (hq_cov.eq_of_comp_eq hcont1 hcont2 hcomp x₀ hat0) x
  let φ : Γ →* Λ :=
    { toFun := φ_fun
      map_one' := by
        apply IsCancelSMul.right_cancel (φ_fun 1) (1 : Λ) u₀
        rw [hφ_base 1, one_smul, one_smul, hfLift0]
      map_mul' := fun g₁ g₂ ↦ by
        apply IsCancelSMul.right_cancel (φ_fun (g₁ * g₂)) (φ_fun g₁ * φ_fun g₂) u₀
        rw [hφ_base (g₁ * g₂), mul_smul, mul_smul, hφ_equiv g₁ (g₂ • x₀), hφ_base g₂] }
  exact ⟨φ, fLift, hq_fLift_pt, hφ_equiv⟩

/-- **Cohomology factorization and vanishing via `BΓ`**: if `p : X → M` is a quotient covering
map from a connected, locally path-connected, simply connected space `X`, `N` is a connected
manifold without boundary modeled on a real normed space `E` with `π_k(N) = 0` for all `k ≥ 2`,
and `H^n(BΓ; ℝ)` is trivial, then every continuous map `f : C(M, N)` induces the zero map
`f^* = 0` on `H^n(-; ℝ)`. Proved under standard Lean axioms. -/
theorem singularCohomologyMap_eq_zero_of_subsingleton_classifyingSpace
    {X M N E Γ : Type}
    [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    [TopologicalSpace M] [Group Γ] [MulAction Γ X] {p : X → M} (hp : IsQuotientCoveringMap p Γ)
    [TopologicalSpace N] [ConnectedSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E N]
    (hN : ∀ k : ℕ, 2 ≤ k → ∀ y : N, Subsingleton (HomotopyGroup (Fin k) N y))
    (f : C(M, N)) (n : ℕ)
    (hBG : Subsingleton ((TopCat.of (TauCeti.classifyingSpace Γ)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) n)) :
    TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
      (TopCat.ofHom f) n = 0 := by
  have _ : Nonempty X := inferInstance
  let x₀ : X := Classical.arbitrary X
  let y₀ : N := f (p x₀)
  have _ : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace E N
  have _ : PathConnectedSpace N := .of_locallyPathConnectedSpace
  have _ : StronglyLocallyContractibleSpace E :=
    (modelWithCornersSelf ℝ E).stronglyLocallyContractibleSpace
  have _ : TauCeti.LocallySimplyConnectedSpace N :=
    ChartedSpace.locallySimplyConnectedSpace E N
  let Ñ := TauCeti.UniversalCover y₀
  let q : Ñ → N := TauCeti.UniversalCover.proj (x₀ := y₀)
  have _ : SimplyConnectedSpace Ñ := TauCeti.UniversalCover.simplyConnectedSpace y₀
  have _ : LocallyPathConnectedSpace Ñ := TauCeti.UniversalCover.locallyPathConnectedSpace y₀
  have _ : PathConnectedSpace Ñ := TauCeti.UniversalCover.pathConnectedSpace y₀
  have hq_gal : _root_.AlgebraicTopology.IsGaloisCover q :=
    _root_.AlgebraicTopology.GaloisCover.isGaloisCover_universalCover_proj y₀
  let Λ := deck q
  have hq_quot : IsQuotientCoveringMap q Λ := hq_gal.isQuotientCoveringMap
  have _ : ContinuousConstSMul Λ Ñ := hq_quot.toContinuousConstSMul
  have _ : Nonempty Ñ := ⟨(TauCeti.UniversalCover.basepointLift y₀ : Ñ)⟩
  obtain ⟨φ, fLift, hq_fLift, hfLift_equiv⟩ :=
    exists_equivariant_lift_universalCover (E := E) hp f x₀
  let πM : C(TauCeti.homotopyQuotient Γ X, M) := TauCeti.homotopyQuotientToOrbit hp
  let πN : C(TauCeti.homotopyQuotient Λ Ñ, N) := TauCeti.homotopyQuotientToOrbit hq_quot
  let fBorel : C(TauCeti.homotopyQuotient Γ X, TauCeti.homotopyQuotient Λ Ñ) :=
    TauCeti.homotopyQuotientMap φ fLift hfLift_equiv
  let pX : C(TauCeti.homotopyQuotient Γ X, TauCeti.classifyingSpace Γ) :=
    TauCeti.homotopyQuotientProj Γ X
  let pÑ : C(TauCeti.homotopyQuotient Λ Ñ, TauCeti.classifyingSpace Λ) :=
    TauCeti.homotopyQuotientProj Λ Ñ
  let Bφ : C(TauCeti.classifyingSpace Γ, TauCeti.classifyingSpace Λ) := φ.classifyingSpaceMap
  have hπM_whe : πM.IsWeakHomotopyEquivalence :=
    TauCeti.isWeakHomotopyEquivalence_homotopyQuotientToOrbit hp
  have hπN_whe : πN.IsWeakHomotopyEquivalence :=
    TauCeti.isWeakHomotopyEquivalence_homotopyQuotientToOrbit hq_quot
  have hÑ_pi : ∀ (k : ℕ) (u : Ñ), Subsingleton (π_ k Ñ u) := by
    intro k u
    rcases k with _ | _ | m
    · exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero u).mp inferInstance
    · exact TauCeti.UniversalCover.subsingleton_piOne u
    · have _ : Subsingleton (π_ (m + 2) N u.proj) := hN (m + 2) (by omega) u.proj
      exact (TauCeti.UniversalCover.homotopyGroupPiMulEquiv u m).toEquiv.subsingleton
  have hpÑ_whe : pÑ.IsWeakHomotopyEquivalence :=
    TauCeti.isWeakHomotopyEquivalence_homotopyQuotientProj_of_subsingleton_homotopyGroup
      Λ Ñ hÑ_pi
  have hsq_orb : f.comp πM = πN.comp fBorel := by
    refine TauCeti.homotopyQuotient_continuousMap_ext fun e x ↦ ?_
    change f (πM (TauCeti.homotopyQuotientMk Γ e x)) =
      πN (fBorel (TauCeti.homotopyQuotientMk Γ e x))
    rw [TauCeti.homotopyQuotientToOrbit_mk, TauCeti.homotopyQuotientMap_mk,
      TauCeti.homotopyQuotientToOrbit_mk]
    exact (hq_fLift x).symm
  have hsq_proj : pÑ.comp fBorel = Bφ.comp pX :=
    TauCeti.homotopyQuotientProj_comp_map φ fLift hfLift_equiv
  let eM := hπM_whe.singularCohomologyFieldEquiv ℝ n
  let eN := hπN_whe.singularCohomologyFieldEquiv ℝ n
  let eÑ := hpÑ_whe.singularCohomologyFieldEquiv ℝ n
  apply ConcreteCategory.hom_ext
  intro α
  change (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
    (TopCat.ofHom f) n).hom α = 0
  apply eM.injective
  rw [map_zero]
  obtain ⟨β, hβ⟩ := eÑ.surjective (eN α)
  have hstep1 :
      eM ((TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.ofHom f) n).hom α) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.ofHom fBorel) n).hom (eN α) := by
    rw [ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyFieldEquiv_apply,
      ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyFieldEquiv_apply]
    have hl :
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.ofHom πM) n).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
            (TopCat.ofHom f) n).hom α) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
            (TopCat.ofHom (f.comp πM)) n).hom α := by
      rw [show TopCat.ofHom (f.comp πM) = TopCat.ofHom πM ≫ TopCat.ofHom f from rfl,
        TopCat.singularCohomologyMap_comp]
      rfl
    have hr :
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.ofHom fBorel) n).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
            (TopCat.ofHom πN) n).hom α) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
            (TopCat.ofHom (πN.comp fBorel)) n).hom α := by
      rw [show TopCat.ofHom (πN.comp fBorel) = TopCat.ofHom fBorel ≫ TopCat.ofHom πN from rfl,
        TopCat.singularCohomologyMap_comp]
      rfl
    rw [hl, hr, hsq_orb]
  have hstep2 :
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.ofHom fBorel) n).hom (eÑ β) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.ofHom pX) n).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
            (TopCat.ofHom Bφ) n).hom β) := by
    rw [ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyFieldEquiv_apply]
    have hl :
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.ofHom fBorel) n).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
            (TopCat.ofHom pÑ) n).hom β) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
            (TopCat.ofHom (pÑ.comp fBorel)) n).hom β := by
      rw [show TopCat.ofHom (pÑ.comp fBorel) = TopCat.ofHom fBorel ≫ TopCat.ofHom pÑ from rfl,
        TopCat.singularCohomologyMap_comp]
      rfl
    have hr :
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.ofHom pX) n).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
            (TopCat.ofHom Bφ) n).hom β) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
            (TopCat.ofHom (Bφ.comp pX)) n).hom β := by
      rw [show TopCat.ofHom (Bφ.comp pX) = TopCat.ofHom pX ≫ TopCat.ofHom Bφ from rfl,
        TopCat.singularCohomologyMap_comp]
      rfl
    rw [hl, hr, hsq_proj]
  rw [hstep1, ← hβ, hstep2]
  have hzero :
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.ofHom Bφ) n).hom β = 0 :=
    hBG.elim _ 0
  rw [hzero, map_zero]

/-- **Degree vanishing for maps into aspherical manifolds**: in the setting of
`singularCohomologyMap_eq_zero_of_subsingleton_classifyingSpace`, if `M` and `N` are compact
Hausdorff oriented `n`-manifolds with homological orientations `oM` and `oN`, and `H^n(BΓ; ℝ)` is
trivial, then `oM.degree oN hF f = 0`. Proved under standard Lean axioms. -/
theorem degree_eq_zero_of_subsingleton_classifyingSpace
    {X M N E F Γ : Type}
    [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F M]
    [Group Γ] [MulAction Γ X] {p : X → M} (hp : IsQuotientCoveringMap p Γ)
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
    (hN : ∀ k : ℕ, 2 ≤ k → ∀ y : N, Subsingleton (HomotopyGroup (Fin k) N y))
    {n : ℕ} (oM : TauCeti.HomologicalOrientation M F n)
    (oN : TauCeti.HomologicalOrientation N E n)
    (hF : Module.finrank ℝ F = n) (hE : Module.finrank ℝ E = n)
    (f : C(M, N))
    (hBG : Subsingleton ((TopCat.of (TauCeti.classifyingSpace Γ)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) n)) :
    oM.degree oN hF f = 0 := by
  have hf_coh :
      TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.ofHom f) n = 0 :=
    singularCohomologyMap_eq_zero_of_subsingleton_classifyingSpace (E := E) hp hN f n hBG
  let y₀ : N := Classical.arbitrary N
  let z₀ :
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 0).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of N)) :=
    (TauCeti.singularHomology₀Section (ModuleCat.of ℝ ℝ) y₀).hom (1 : ℝ)
  have hz₀ : ((TopCat.of N).singularHomology₀ε (ModuleCat.of ℝ ℝ)).hom z₀ = (1 : ℝ) := by
    have h := ConcreteCategory.congr_hom
      (TauCeti.singularHomology₀Section_singularHomology₀ε (ModuleCat.of ℝ ℝ)
        (X := TopCat.of N) y₀) (1 : ℝ)
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h
  have hbij :=
    PaperLib.RealHomology.bijective_singularCapWith_realCoeffFundamentalClass oN hE (add_zero n)
  obtain ⟨α, hα⟩ := hbij.2 z₀
  have hfα :
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.ofHom f) n).hom α = 0 :=
    ConcreteCategory.congr_hom hf_coh α
  have hproj :=
    TopCat.singularHomologyMap_singularCapWith (R := ℝ) (TopCat.ofHom f) n 0 n (add_zero n)
      (PaperLib.RealHomology.realCoeffFundamentalClass oM hF) α
  rw [hfα, map_zero, map_zero,
    PaperLib.RealHomology.map_realCoeffFundamentalClass_eq_degree_smul oM oN hF hE f,
    TopCat.singularCapWith_smul, LinearMap.smul_apply, hα] at hproj
  have hdeg_real : (oM.degree oN hF f : ℝ) = 0 := by
    have hε := congrArg ((TopCat.of N).singularHomology₀ε (ModuleCat.of ℝ ℝ)).hom hproj.symm
    rw [map_smul, hz₀, smul_eq_mul, mul_one, map_zero] at hε
    exact hε
  exact Int.cast_eq_zero.mp hdeg_real

/-! ### Group-Cohomology Bridge and Manifold Vanishing Above the Dimension -/

/-- **Group-cohomology bridge to singular cohomology of `BG`**: if `H^n(G, M)` with trivial
`G`-action is trivial (`Subsingleton`), then `H^n(BG; M)` is trivial. Proved under standard Lean
axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_of_groupCohomology
    (k : Type u) [CommRing k] (G : Type u) [Group G]
    (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ)
    [Subsingleton (groupCohomology (Rep.trivial k G M) n)] :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) n) :=
  (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology
    k G M n).toLinearEquiv.toEquiv.subsingleton

/-- Real-coefficient specialization of
`subsingleton_classifyingSpace_singularCohomology_of_groupCohomology`: triviality of
`H^n(G, ℝ)` implies triviality of `H^n(BG; ℝ)`. Proved under standard Lean axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_real_of_groupCohomology
    (G : Type) [Group G] (n : ℕ)
    [Subsingleton (groupCohomology (Rep.trivial ℝ G ℝ) n)] :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace G)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) n) :=
  subsingleton_classifyingSpace_singularCohomology_of_groupCohomology ℝ G ℝ n

/-- **Higher-degree classifying-space vanishing via compact aspherical manifolds**: if `p : Y → Q`
is a quotient covering map onto a compact Hausdorff topological `d`-manifold without boundary `Q`,
and `Y` is nonempty with trivial homotopy groups `π_k(Y, y) = 0` for all `k ∈ ℕ`, then
`H^m(BG; ℝ)` vanishes for every degree `m > d`. Proved under standard Lean axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_of_gt
    {Y Q F G : Type} [TopologicalSpace Y] [Nonempty Y]
    [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F Q]
    [Group G] [MulAction G Y] {p : Y → Q} (hp : IsQuotientCoveringMap p G)
    (hY : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup (Fin k) Y y))
    {d m : ℕ} (hd : Module.finrank ℝ F = d) (hm : d < m) :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace G)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) m) := by
  have _ : ContinuousConstSMul G Y := hp.toContinuousConstSMul
  have hc0 :
      Limits.IsZero ((TopCat.of Q).compactSupportCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ) m) :=
    Duality.NoncompactPoincareDuality.isZero_compactSupportCohomology_of_gt
      hd (ModuleCat.of ℤ ℝ) hm
  have hs0 :
      Limits.IsZero ((TopCat.of Q).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ) m) :=
    hc0.of_iso (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := TopCat.of Q)
      (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ ℝ) m).symm
  have _ :
      Subsingleton ((TopCat.of Q).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ) m) :=
    ModuleCat.subsingleton_of_isZero hs0
  have _ :
      Subsingleton ((TopCat.of Q).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) m) :=
    (PaperLib.RealHomology.realCoeffCohomologyEquiv (TopCat.of Q) m).symm.toEquiv.subsingleton
  have hOrb : (TauCeti.homotopyQuotientToOrbit hp).IsWeakHomotopyEquivalence :=
    TauCeti.isWeakHomotopyEquivalence_homotopyQuotientToOrbit hp
  have hProj : (TauCeti.homotopyQuotientProj G Y).IsWeakHomotopyEquivalence :=
    TauCeti.isWeakHomotopyEquivalence_homotopyQuotientProj_of_subsingleton_homotopyGroup G Y hY
  have _ :
      Subsingleton ((TopCat.of (TauCeti.homotopyQuotient G Y)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) m) :=
    (hOrb.singularCohomologyFieldEquiv ℝ m).symm.toEquiv.subsingleton
  exact (hProj.singularCohomologyFieldEquiv ℝ m).toEquiv.subsingleton

/-- Contractible-total-space variant of
`subsingleton_classifyingSpace_singularCohomology_of_gt`: when `Y` is contractible and covers a
compact Hausdorff `d`-manifold `Q` via a quotient covering map `p : Y → Q`, `H^m(BG; ℝ) = 0` for
all `m > d`. Proved under standard Lean axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_of_contractible_of_gt
    {Y Q F G : Type} [TopologicalSpace Y] [ContractibleSpace Y]
    [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F Q]
    [Group G] [MulAction G Y] {p : Y → Q} (hp : IsQuotientCoveringMap p G)
    {d m : ℕ} (hd : Module.finrank ℝ F = d) (hm : d < m) :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace G)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) m) :=
  subsingleton_classifyingSpace_singularCohomology_of_gt hp (fun _ _ ↦ inferInstance) hd hm

/-! ### Low-Dimensional Specializations (`Bℤ`, `B(ℤ × ℤ)`, and Hyperbolic Surface Lattices) -/

section LowDimensionalSpecializations

private def circleIntProj : ℝ → Circle :=
  AddCircle.homeomorphCircle one_ne_zero ∘ ((↑) : ℝ → AddCircle (1 : ℝ))

private lemma isQuotientCoveringMap_circleIntProj :
    let _ := TauCeti.intTranslationMulAction
    IsQuotientCoveringMap circleIntProj (Multiplicative ℤ) := by
  let _ := TauCeti.intTranslationMulAction
  exact TauCeti.isQuotientCoveringMap_intTranslation_addCircle.homeomorph_comp
    (AddCircle.homeomorphCircle one_ne_zero)

@[instance_reducible]
private def intProdTranslationMulAction : MulAction (Multiplicative (ℤ × ℤ)) (ℝ × ℝ) where
  smul g p :=
    (((Multiplicative.toAdd g).1 : ℝ) + p.1, ((Multiplicative.toAdd g).2 : ℝ) + p.2)
  one_smul p := by
    ext
    · change ((0 : ℤ) : ℝ) + p.1 = p.1; simp
    · change ((0 : ℤ) : ℝ) + p.2 = p.2; simp
  mul_smul g₁ g₂ p := by
    ext
    · change ((((Multiplicative.toAdd g₁).1 + (Multiplicative.toAdd g₂).1 : ℤ) : ℝ)) + p.1 =
        ((Multiplicative.toAdd g₁).1 : ℝ) + (((Multiplicative.toAdd g₂).1 : ℝ) + p.1)
      push_cast; ring
    · change ((((Multiplicative.toAdd g₁).2 + (Multiplicative.toAdd g₂).2 : ℤ) : ℝ)) + p.2 =
        ((Multiplicative.toAdd g₁).2 : ℝ) + (((Multiplicative.toAdd g₂).2 : ℝ) + p.2)
      push_cast; ring

private lemma intProd_smul_fst (g : Multiplicative (ℤ × ℤ)) (p : ℝ × ℝ) :
    let _ := intProdTranslationMulAction
    let _ := TauCeti.intTranslationMulAction
    (g • p).1 = (Multiplicative.ofAdd (Multiplicative.toAdd g).1 : Multiplicative ℤ) • p.1 := by
  dsimp only
  change ((Multiplicative.toAdd g).1 : ℝ) + p.1 =
    @SMul.smul (Multiplicative ℤ) ℝ TauCeti.intTranslationMulAction.toSMul
      (Multiplicative.ofAdd (Multiplicative.toAdd g).1) p.1
  rw [TauCeti.intTranslationMulAction_smul, toAdd_ofAdd]

private lemma intProd_smul_snd (g : Multiplicative (ℤ × ℤ)) (p : ℝ × ℝ) :
    let _ := intProdTranslationMulAction
    let _ := TauCeti.intTranslationMulAction
    (g • p).2 = (Multiplicative.ofAdd (Multiplicative.toAdd g).2 : Multiplicative ℤ) • p.2 := by
  dsimp only
  change ((Multiplicative.toAdd g).2 : ℝ) + p.2 =
    @SMul.smul (Multiplicative ℤ) ℝ TauCeti.intTranslationMulAction.toSMul
      (Multiplicative.ofAdd (Multiplicative.toAdd g).2) p.2
  rw [TauCeti.intTranslationMulAction_smul, toAdd_ofAdd]

private lemma isQuotientCoveringMap_circleProdIntProj :
    let _ := intProdTranslationMulAction
    IsQuotientCoveringMap (Prod.map circleIntProj circleIntProj) (Multiplicative (ℤ × ℤ)) := by
  let _ := intProdTranslationMulAction
  let _ := TauCeti.intTranslationMulAction
  have hp₁ := isQuotientCoveringMap_circleIntProj
  have hcov : IsCoveringMap (Prod.map circleIntProj circleIntProj) :=
    hp₁.isCoveringMap.prodMap hp₁.isCoveringMap
  have hsurj : Function.Surjective (Prod.map circleIntProj circleIntProj) :=
    hp₁.surjective.prodMap hp₁.surjective
  refine
    { toIsQuotientMap := hcov.isQuotientMap hsurj
      continuous_const_smul := fun g ↦
        (continuous_const.add continuous_id).prodMap (continuous_const.add continuous_id)
      apply_eq_iff_mem_orbit := fun {a b} ↦ ?_
      disjoint := fun e ↦ ?_ }
  · constructor
    · intro h
      obtain ⟨g₁, hg₁⟩ := hp₁.apply_eq_iff_mem_orbit.1 (congrArg Prod.fst h)
      obtain ⟨g₂, hg₂⟩ := hp₁.apply_eq_iff_mem_orbit.1 (congrArg Prod.snd h)
      refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd g₁, Multiplicative.toAdd g₂), ?_⟩
      exact Prod.ext
        (by rw [intProd_smul_fst]; simpa using hg₁)
        (by rw [intProd_smul_snd]; simpa using hg₂)
    · rintro ⟨g, rfl⟩
      have h1 :
          circleIntProj ((Multiplicative.ofAdd (Multiplicative.toAdd g).1 : Multiplicative ℤ) •
            b.1) = circleIntProj b.1 :=
        hp₁.apply_eq_iff_mem_orbit.2
          ⟨Multiplicative.ofAdd (Multiplicative.toAdd g).1, rfl⟩
      have h2 :
          circleIntProj ((Multiplicative.ofAdd (Multiplicative.toAdd g).2 : Multiplicative ℤ) •
            b.2) = circleIntProj b.2 :=
        hp₁.apply_eq_iff_mem_orbit.2
          ⟨Multiplicative.ofAdd (Multiplicative.toAdd g).2, rfl⟩
      exact Prod.ext
        (by change circleIntProj (g • b).1 = circleIntProj b.1; rw [intProd_smul_fst]; exact h1)
        (by change circleIntProj (g • b).2 = circleIntProj b.2; rw [intProd_smul_snd]; exact h2)
  · obtain ⟨U₁, hU₁, hd₁⟩ := hp₁.disjoint e.1
    obtain ⟨U₂, hU₂, hd₂⟩ := hp₁.disjoint e.2
    refine ⟨U₁ ×ˢ U₂, prod_mem_nhds hU₁ hU₂, fun g hg ↦ ?_⟩
    rcases hg with ⟨⟨x₁, x₂⟩, ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, heq⟩, hx₁, hx₂⟩
    have h1 : Multiplicative.ofAdd (Multiplicative.toAdd g).1 = 1 :=
      hd₁ (Multiplicative.ofAdd (Multiplicative.toAdd g).1)
        ⟨x₁, ⟨y₁, hy₁, (intProd_smul_fst g (y₁, y₂)).symm.trans (congrArg Prod.fst heq)⟩, hx₁⟩
    have h2 : Multiplicative.ofAdd (Multiplicative.toAdd g).2 = 1 :=
      hd₂ (Multiplicative.ofAdd (Multiplicative.toAdd g).2)
        ⟨x₂, ⟨y₂, hy₂, (intProd_smul_snd g (y₁, y₂)).symm.trans (congrArg Prod.snd heq)⟩, hx₂⟩
    apply Multiplicative.toAdd.injective
    ext
    · exact congrArg Multiplicative.toAdd h1
    · exact congrArg Multiplicative.toAdd h2

private lemma isCancelSMul_of_properlyDiscontinuousSMul_of_isMulTorsionFree
    {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X]
    [ProperlyDiscontinuousSMul Γ X] (hT : IsMulTorsionFree Γ) : IsCancelSMul Γ X := by
  refine ⟨fun g h x hgh ↦ ?_⟩
  have hstab : g⁻¹ * h ∈ MulAction.stabilizer Γ x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hgh, inv_smul_smul]
  have _ : Finite (MulAction.stabilizer Γ x) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := Γ) x).to_subtype
  obtain ⟨m, hm_pos, hm⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp
      (isOfFinOrder_of_finite (⟨g⁻¹ * h, hstab⟩ : MulAction.stabilizer Γ x))
  have hmΓ : (g⁻¹ * h) ^ m = 1 := by
    have hcoe := congrArg (fun u : MulAction.stabilizer Γ x ↦ (u : Γ)) hm
    simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using hcoe
  have hordΓ : IsOfFinOrder (g⁻¹ * h) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, hmΓ⟩
  exact inv_mul_eq_one.mp (@IsOfFinOrder.eq_one' Γ _ hT _ hordΓ)

/-- **Real cohomology vanishing for `Bℤ`**: for every `m ≥ 2`, `H^m(B(Multiplicative ℤ); ℝ) = 0`.
Proved under standard Lean axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_int
    {m : ℕ} (hm : 2 ≤ m) :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace (Multiplicative ℤ))).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) m) := by
  let _ := TauCeti.intTranslationMulAction
  exact subsingleton_classifyingSpace_singularCohomology_of_contractible_of_gt
    (F := EuclideanSpace ℝ (Fin 1)) isQuotientCoveringMap_circleIntProj
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (by omega)

/-- **Real cohomology vanishing for `B(ℤ × ℤ)`**: for every `m ≥ 3`,
`H^m(B(Multiplicative (ℤ × ℤ)); ℝ) = 0`. Proved under standard Lean axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_int_prod_int
    {m : ℕ} (hm : 3 ≤ m) :
    Subsingleton
      ((TopCat.of (TauCeti.classifyingSpace (Multiplicative (ℤ × ℤ)))).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) m) := by
  let _ := intProdTranslationMulAction
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    simp [Module.finrank_prod]
  exact subsingleton_classifyingSpace_singularCohomology_of_contractible_of_gt
    (F := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    isQuotientCoveringMap_circleProdIntProj hfin (by omega)

/-- **Real cohomology vanishing for cocompact torsion-free hyperbolic surface lattices**: for every
torsion-free subgroup `Λ₀ ≤ Isom(ℍ²)` acting properly discontinuously on `TauCeti.UpperHalfSpace ℝ`
with compact orbit quotient `Λ₀ \ ℍ²`, and every degree `m ≥ 3`, `H^m(BΛ₀; ℝ) = 0`. Proved under
standard Lean axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_upperHalfSpace_quotient
    (Λ₀ : Subgroup (TauCeti.Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (TauCeti.UpperHalfSpace ℝ)))
    [ProperlyDiscontinuousSMul Λ₀ (TauCeti.UpperHalfSpace ℝ)]
    (hTors : IsMulTorsionFree Λ₀)
    [CompactSpace (MulAction.orbitRel.Quotient Λ₀ (TauCeti.UpperHalfSpace ℝ))]
    {m : ℕ} (hm : 3 ≤ m) :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace Λ₀)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) m) := by
  let Y := TauCeti.UpperHalfSpace ℝ
  let Q := MulAction.orbitRel.Quotient Λ₀ Y
  have _ : IsCancelSMul Λ₀ Y :=
    isCancelSMul_of_properlyDiscontinuousSMul_of_isMulTorsionFree hTors
  have _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (WithLp 2 (ℝ × ℝ)) Y
  have _ : T2Space Q := by
    let _ : TopologicalSpace Λ₀ := ⊥
    have _ : DiscreteTopology Λ₀ := ⟨rfl⟩
    have _ : ContinuousSMul Λ₀ Y := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
    have _ : ProperSMul Λ₀ Y := properlyDiscontinuousSMul_iff_properSMul.mp inferInstance
    exact t2Space_quotient_mulAction_of_properSMul
  have hcov : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Λ₀ Y)) Λ₀ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  let _ := TauCeti.hasGroupoid_smulGroupoid_quotient_subgroup
    (G := TauCeti.Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) Y) (X := Y) Λ₀
  let _ : ChartedSpace (WithLp 2 (ℝ × ℝ)) Q := ChartedSpace.comp (WithLp 2 (ℝ × ℝ)) Y Q
  have _ : IsManifold 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) ∞ Q :=
    TauCeti.isManifold_of_hasGroupoid_smulGroupoid 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) ∞
      (TauCeti.Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) Y) (X := Y) Q
  have hfin : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 :=
    (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq.trans (by rw [Module.finrank_prod,
      Module.finrank_self])
  exact subsingleton_classifyingSpace_singularCohomology_of_contractible_of_gt
    (F := WithLp 2 (ℝ × ℝ)) hcov hfin (by omega)

end LowDimensionalSpecializations

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Degree-one sharpness witness for `Bℤ`: `H^1(B(Multiplicative ℤ); ℝ)` is nontrivial, showing
that the bound `m ≥ 2` in `subsingleton_classifyingSpace_singularCohomology_int` is sharp. -/
example :
    Nontrivial ((TopCat.of (TauCeti.classifyingSpace (Multiplicative ℤ))).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 1) := by
  let φ : Additive (Multiplicative ℤ) →+ ℝ :=
    { toFun := fun x ↦ ((Multiplicative.toAdd (Additive.toMul x) : ℤ) : ℝ)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  have _ : Nontrivial (Additive (Multiplicative ℤ) →+ ℝ) := by
    refine ⟨⟨0, φ, fun h ↦ ?_⟩⟩
    have h1 := congrArg (fun f : Additive (Multiplicative ℤ) →+ ℝ ↦
      f (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)))) h
    norm_num [φ] at h1
  exact
    (TauCeti.classifyingSpaceSingularCohomologyOneLinearEquiv ℝ
      (Multiplicative ℤ) ℝ).toEquiv.nontrivial

/-- Non-vacuity witness for `singularCohomologyMap_eq_zero_of_subsingleton_classifyingSpace` via
the universal cover `ℝ → S¹` and `H^2(Bℤ; ℝ) = 0`. -/
example :
    TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
      (TopCat.ofHom (ContinuousMap.id Circle)) 2 = 0 := by
  let _ := TauCeti.intTranslationMulAction
  have hCircle : ∀ k : ℕ, 2 ≤ k → ∀ y : Circle, Subsingleton (HomotopyGroup (Fin k) Circle y) := by
    intro k hk y
    have : Nontrivial (Fin k) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    exact Circle.subsingleton_homotopyGroup (N := Fin k) y
  exact singularCohomologyMap_eq_zero_of_subsingleton_classifyingSpace
    (E := EuclideanSpace ℝ (Fin 1)) isQuotientCoveringMap_circleIntProj hCircle
    (ContinuousMap.id Circle) 2 (subsingleton_classifyingSpace_singularCohomology_int le_rfl)

end Witnesses

end PaperLib.AlgebraicTopology.ClassifyingSpace

end
