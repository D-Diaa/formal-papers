/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreModHomotopy
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereSmashCross

import PaperLib.AlgebraicTopology.Homotopy.Basic
import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Exactness
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt

/-!
# Exposed Suspension-Model Mod-`d` Homotopy Groups, UCC Sequence, and Hurewicz Homomorphism

Provides a transparent, `@[expose]`-clean suspension model `MooreSuspGroup k d X x₀` of the
mod-`d` homotopy group `π_{k+3}(X, x₀; ℤ/d)` (`n = k + 3 ≥ 3`) built directly on
`MooreSusp k d = Σ(MooreCone k d)`, together with:

1. **Group Structure, Functoriality, and Exact Universal Coefficient Sequence**:
   `MooreSuspGroup`, `mooreSuspAddCommGroupOfOdd`, `mooreSuspAddCommGroupOfSucc`,
   `mooreSuspMap`, `mooreSuspEquivModHomotopy`, exposed `mooreSuspPinchSphere`, the natural short
   exact sequence `0 → π_{k+3}(X)/d →+ MooreSuspGroup k d X x₀ →+ (π_{k+2}(X))[d] →+ 0`
   (`suspUccIncl`, `suspUccProj`), reduction maps `coneRedMap` / `suspModHomotopyRed` /
   `suspModHomotopyPowStep`, the five-lemma criterion `bijective_mooreSuspMap_of_pi_bijective`,
   and inverse-limit torsion collapse `bijective_invLimitSuspUccIncl` under
   `AddGroup.FG (Additive (π_{k+2}(X, x₀)))`.
2. **Exposed General-Coefficient Mod-`d` Hurewicz Homomorphism**:
   defines `mooreSuspFundClassCoeff` and the additive homomorphism
   `mooreSuspHurewiczHom : MooreSuspGroup k d X x₀ →+ H_{k+3}(X; M)` (using
   `ConeCofibration.reducedSusp_wedgeMul_homology`), together with degree-2 evaluation
   `mooreCone0Hurewicz`, naturality, coefficient reduction compatibility, and the **exact `+1`
   sign** Hurewicz compatibility law on `suspUccIncl`.

## References

- J. A. Neisendorfer, *Algebraic Methods in Unstable Homotopy Theory*, Cambridge Univ. Press, 2010.
- C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251–295.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §§4.1–4.2.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set Topology Topology.Homotopy TauCeti
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ConeCofibration
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreConeSmash
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreModHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashComm
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereSmashCross
open scoped Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSuspHomotopy

private abbrev singH (M : ModuleCat.{0} ℤ) (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M

private abbrev toCMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    C(A, B) := ⟨e, e.continuous⟩

private abbrev piMk {n : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}
    (p : Ω^ (Fin n) X x₀) : π_ n X x₀ := ⟦p⟧

private abbrev mcPinch (k d : ℕ) :=
  ReducedMappingCone.pinch (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)

private abbrev mcBaseIncl (k d : ℕ) :=
  ReducedMappingCone.mkBase (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)

private lemma mapLeft_congr {V W X : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [TopologicalSpace X] {v₀ : V} {w₀ : W} {x₀ : X} {f g : C(V, W)}
    (hf : f v₀ = w₀) (hg : g v₀ = w₀) (h : f = g) (u : PointedHomotopySet W w₀ X x₀) :
    PointedHomotopySet.mapLeft f hf u = PointedHomotopySet.mapLeft g hg u := by
  subst h
  rfl

/-! ### 1. Exposed Suspension-Model Mod-`d` Homotopy Groups and Exact UCC Sequence -/

section SuspensionModHomotopy

/-- Reduced suspension Moore space `Σ(MooreCone k d) ≃ₜ MooreCone (k + 1) d` representing
degree `k + 3` mod-`d` homotopy (`\label{def:sct-msh-group}`). -/
abbrev MooreSusp (k d : ℕ) : Type :=
  ReducedSuspension (MooreCone k d) (mooreConeBase k d)

/-- Canonical basepoint of `MooreSusp k d` (`\label{def:sct-msh-group}`). -/
abbrev mooreSuspBase (k d : ℕ) : MooreSusp k d :=
  ReducedSuspension.basepoint (mooreConeBase k d)

/-- Exposed suspension model of the mod-`d` homotopy group `π_{k+3}(X, x₀; ℤ/d)`
(`\label{def:sct-msh-group}`). -/
abbrev MooreSuspGroup (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) : Type _ :=
  Additive (PointedHomotopySet (MooreSusp k d) (mooreSuspBase k d) X x₀)

/-- Commutativity of `MooreSuspGroup (k + 1) d X x₀` (`n ≥ 4`) for every modulus `d`
(`\label{def:sct-msh-group}`). -/
theorem mooreSusp_add_comm_of_succ (k d : ℕ) {X : Type*} [TopologicalSpace X] {x₀ : X}
    (a b : MooreSuspGroup (k + 1) d X x₀) : a + b = b + a := by
  apply Additive.toMul.injective
  rw [toMul_add, toMul_add]
  let eH := reducedSuspensionMooreConeHomeo k d
  let heH := reducedSuspensionMooreConeHomeo_basepoint k d
  let Φ := PointedHomotopySet.suspensionMapLeftHom (Z := X) (z₀ := x₀) (toCMap eH) heH
  let Ψ := PointedHomotopySet.suspensionMapLeftHom (Z := X) (z₀ := x₀) (toCMap eH.symm)
    (eH.symm_apply_eq.2 heH.symm)
  have hinv (w : PointedHomotopySet (MooreSusp (k + 1) d) (mooreSuspBase (k + 1) d) X x₀) :
      Ψ (Φ w) = w := by
    simp only [Φ, Ψ, PointedHomotopySet.suspensionMapLeftHom_apply, PointedHomotopySet.mapLeft_comp,
      ReducedSuspension.map_comp]
    have hbp : ((toCMap eH).comp (toCMap eH.symm)) (mooreConeBase (k + 1) d) =
        mooreConeBase (k + 1) d := eH.apply_symm_apply _
    have h2 : ReducedSuspension.map (x₀ := mooreConeBase (k + 1) d) (y₀ := mooreConeBase (k + 1) d)
        ((toCMap eH).comp (toCMap eH.symm)) hbp = ContinuousMap.id (MooreSusp (k + 1) d) :=
      ReducedSuspension.hom_ext fun ⟨t, z⟩ ↦ by
        rw [ReducedSuspension.map_mk]
        exact congrArg (ReducedSuspension.mk _) (Prod.ext rfl (eH.apply_symm_apply z))
    exact (mapLeft_congr _ rfl h2 w).trans (PointedHomotopySet.mapLeft_id w)
  have hΦ_inj : Function.Injective Φ := fun u v huv ↦ by
    have hcomp := congrArg Ψ huv
    rwa [hinv, hinv] at hcomp
  apply hΦ_inj
  rw [map_mul, map_mul]
  exact PointedHomotopySet.mul_comm_doubleReducedSuspension _ _

/-- Commutativity of `MooreSuspGroup k d X x₀` (`n ≥ 3`) for every odd modulus `d`
(`\label{def:sct-msh-group}`). -/
theorem mooreSusp_add_comm_of_odd (k : ℕ) {d : ℕ} (hd : Odd d) {X : Type*} [TopologicalSpace X]
    {x₀ : X} (a b : MooreSuspGroup k d X x₀) : a + b = b + a := by
  cases k with
  | zero =>
    apply Additive.toMul.injective
    rw [toMul_add, toMul_add]
    exact mul_comm_reducedSuspension_mooreCone0 hd _ _
  | succ k' => exact mooreSusp_add_comm_of_succ k' d a b

/-- Abelian group structure on `MooreSuspGroup k d X x₀` for odd `d`, sharing the underlying
`AddGroup` definitionally (`\label{def:sct-msh-group}`). -/
@[instance_reducible]
def mooreSuspAddCommGroupOfOdd (k : ℕ) {d : ℕ} (hd : Odd d) (X : Type*) [TopologicalSpace X]
    (x₀ : X) : AddCommGroup (MooreSuspGroup k d X x₀) :=
  { (inferInstance : AddGroup (MooreSuspGroup k d X x₀)) with
    add_comm := mooreSusp_add_comm_of_odd k hd }

/-- Abelian group structure on `MooreSuspGroup (k + 1) d X x₀` for arbitrary `d`, sharing the
underlying `AddGroup` definitionally (`\label{def:sct-msh-group}`). -/
@[instance_reducible]
def mooreSuspAddCommGroupOfSucc (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    AddCommGroup (MooreSuspGroup (k + 1) d X x₀) :=
  { (inferInstance : AddGroup (MooreSuspGroup (k + 1) d X x₀)) with
    add_comm := mooreSusp_add_comm_of_succ k d }

/-- Covariant functoriality `g_* : MooreSuspGroup k d X x₀ →+ MooreSuspGroup k d Y y₀`
(`\label{def:sct-msh-group}`). -/
@[expose] def mooreSuspMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}
    {y₀ : Y} (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀) :
    MooreSuspGroup k d X x₀ →+ MooreSuspGroup k d Y y₀ :=
  MonoidHom.toAdditive (PointedHomotopySet.suspensionMapRightHom g hg)

@[simp]
theorem mooreSuspMap_apply_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}
    {y₀ : Y} (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀)
    (Φ : BasedMap (MooreSusp k d) X (mooreSuspBase k d) x₀) :
    mooreSuspMap k d g hg (Additive.ofMul (PointedHomotopySet.mk Φ)) =
      Additive.ofMul (PointedHomotopySet.mk
        ⟨g.comp Φ.1, (ContinuousMap.comp_apply g Φ.1 _).trans ((congrArg g Φ.2).trans hg)⟩) := by
  apply Additive.toMul.injective
  simp only [mooreSuspMap, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    PointedHomotopySet.suspensionMapRightHom_apply, PointedHomotopySet.mapRight_mk]
  congr 1
  exact Subtype.ext (ContinuousMap.ext (BasedMap.map_apply g hg Φ))

@[simp]
theorem mooreSuspMap_id {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (a : MooreSuspGroup k d X x₀) :
    mooreSuspMap (y₀ := x₀) k d (ContinuousMap.id X) rfl a = a := by
  apply Additive.toMul.injective
  exact (PointedHomotopySet.suspensionMapRightHom_apply (ContinuousMap.id X) rfl a.toMul).trans
    (PointedHomotopySet.mapRight_id a.toMul)

@[simp]
theorem mooreSuspMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x₀ : X} {y₀ : Y} {z₀ : Z} (k d : ℕ) (h : C(Y, Z)) (hh : h y₀ = z₀)
    (g : C(X, Y)) (hg : g x₀ = y₀) (a : MooreSuspGroup k d X x₀) :
    mooreSuspMap k d h hh (mooreSuspMap k d g hg a) =
      mooreSuspMap k d (h.comp g)
        ((ContinuousMap.comp_apply h g x₀).trans ((congrArg h hg).trans hh)) a := by
  apply Additive.toMul.injective
  simp [mooreSuspMap]

theorem mooreSuspMap_congr_homotopicRel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (k d : ℕ) {g₁ g₂ : C(X, Y)} (hg₁ : g₁ x₀ = y₀) (hg₂ : g₂ x₀ = y₀)
    (h : g₁.HomotopicRel g₂ {x₀}) (a : MooreSuspGroup k d X x₀) :
    mooreSuspMap k d g₁ hg₁ a = mooreSuspMap k d g₂ hg₂ a := by
  apply Additive.toMul.injective
  simp only [mooreSuspMap, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    PointedHomotopySet.suspensionMapRightHom_apply]
  exact congrFun (PointedHomotopySet.mapRight_eq_of_homotopicRel hg₁ hg₂ h) a.toMul

/-- Underlying bijection identifying `MooreSuspGroup k d X x₀` with
`ModHomotopyGroup (k + 3) d X x₀` (`\label{def:sct-msh-group}`). -/
def mooreSuspEquivModHomotopy (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    MooreSuspGroup k d X x₀ ≃ ModHomotopyGroup (k + 3) d X x₀ :=
  (mooreToSuspEquiv k d X x₀).symm

/-- Canonical pinch-to-sphere map `MooreSusp k d → MooreSphere (k + 3)` defined via
`reducedSuspensionMooreConeHomeo k d` and `moorePinchSphereMapGen (k + 1) d`
(`\label{def:sct-msh-pinch}`). -/
@[expose] def mooreSuspPinchSphere (k d : ℕ) : C(MooreSusp k d, MooreSphere (k + 3)) :=
  (moorePinchSphereMapGen (k + 1) d).comp
    ⟨reducedSuspensionMooreConeHomeo k d, (reducedSuspensionMooreConeHomeo k d).continuous⟩

@[simp]
theorem mooreSuspPinchSphere_basepoint (k d : ℕ) :
    mooreSuspPinchSphere k d (mooreSuspBase k d) = sphereNorthPole (k + 3) := by
  simp [mooreSuspPinchSphere]

@[simp]
theorem mooreSuspPinchSphere_mk_mkBase (k d : ℕ) (τ : I) (y : MooreSphere (k + 1)) :
    mooreSuspPinchSphere k d
        (ReducedSuspension.mk (mooreConeBase k d)
          (τ, ReducedMappingCone.mkBase (sphereDegreeMap k d) (sphereDegreeMap_northPole k d) y)) =
      sphereNorthPole (k + 3) := by
  change sphereSuspHomeo (k + 1)
    (mcPinch (k + 1) d (reducedSuspensionMooreConeHomeo k d _)) = _
  rw [reducedSuspensionMooreConeHomeo_mk_mkBase, ReducedMappingCone.pinch_mkBase,
    sphereSuspHomeo_basepoint]

@[simp]
theorem mooreSuspPinchSphere_mk_mkCyl (k d : ℕ) (τ t : I) (z : I^(Fin (k + 1))) :
    mooreSuspPinchSphere k d
        (ReducedSuspension.mk (mooreConeBase k d)
          (τ, ReducedMappingCone.mkCyl (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)
            (t, cubeToSphere (k + 1) z))) =
      cubeToSphere (k + 3) (Fin.snoc (α := fun _ ↦ I) (Fin.snoc (α := fun _ ↦ I) z τ) t) := by
  change sphereSuspHomeo (k + 1)
    (mcPinch (k + 1) d (reducedSuspensionMooreConeHomeo k d _)) = _
  rw [reducedSuspensionMooreConeHomeo_mk_mkCyl, sphereSuspHomeo_mk_cubeToSphere k,
    ReducedMappingCone.pinch_mkCyl, sphereSuspHomeo_mk_cubeToSphere (k + 1)]

/-- `mooreSuspPinchSphere k d` induces an isomorphism on `H_{k+3}(·; M)` whenever
`(d : ℤ) • 𝟙 M = 0` (`\label{thm:sct-msh-pinch-iso}`). -/
theorem isIso_singularHomology_mooreSuspPinchSphere (M : ModuleCat.{0} ℤ) (k d : ℕ)
    (hdM : (d : ℤ) • 𝟙 M = 0) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).obj M).map
      (TopCat.ofHom (mooreSuspPinchSphere k d))) := by
  have _ := isIso_singularHomology_moorePinchSphereMapGen M (k + 1) d hdM
  have _ : IsIso ((singH M (k + 3)).map
      (TopCat.ofHom (toCMap (reducedSuspensionMooreConeHomeo k d)))) :=
    (singH M (k + 3)).map_isIso
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (reducedSuspensionMooreConeHomeo k d)).hom
  rw [mooreSuspPinchSphere, TopCat.ofHom_comp, Functor.map_comp]
  exact IsIso.comp_isIso

private def suspPinchBasedMap {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (p : Ω^ (Fin (k + 3)) X x₀) : BasedMap (MooreSusp k d) X (mooreSuspBase k d) x₀ :=
  ⟨(GenLoop.toSphere p).comp (mooreSuspPinchSphere k d), by
    change GenLoop.toSphere p (mooreSuspPinchSphere k d (mooreSuspBase k d)) = x₀
    rw [mooreSuspPinchSphere_basepoint, GenLoop.toSphere_sphereNorthPole]⟩

private lemma suspPinch_eq_mapLeft {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (p : Ω^ (Fin (k + 3)) X x₀) :
    PointedHomotopySet.mapLeft (mooreSuspPinchSphere k d) (mooreSuspPinchSphere_basepoint k d)
        (HomotopyGroup.sphereEquiv (k + 3) X x₀ (piMk p)) =
      PointedHomotopySet.mk (suspPinchBasedMap k d p) := by
  rw [piMk, HomotopyGroup.sphereEquiv_mk, ← PointedHomotopySet.mk_def,
    PointedHomotopySet.mapLeft_mk]
  congr 1
  apply Subtype.ext
  apply ContinuousMap.ext
  intro u
  simp [suspPinchBasedMap, GenLoop.coe_sphereEquiv_apply]

private lemma sphereEquiv_one (k : ℕ) {X : Type*} [TopologicalSpace X] {x₀ : X} :
    HomotopyGroup.sphereEquiv (k + 1) X x₀ (1 : π_ (k + 1) X x₀) =
      PointedHomotopySet.const (MooreSphere (k + 1)) (sphereNorthPole (k + 1)) X x₀ := by
  rw [HomotopyGroup.one_def, HomotopyGroup.sphereEquiv_mk, ← PointedHomotopySet.mk_def,
    PointedHomotopySet.const_def]
  congr 1
  apply Subtype.ext
  apply ContinuousMap.ext
  intro s
  simp [GenLoop.coe_sphereEquiv_apply, GenLoop.toSphere_const]

private lemma sphereEquiv_pow (k d : ℕ) {X : Type*} [TopologicalSpace X] {x₀ : X}
    (a : π_ (k + 1) X x₀) :
    HomotopyGroup.sphereEquiv (k + 1) X x₀ (a ^ d) =
      PointedHomotopySet.mapLeft (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)
        (HomotopyGroup.sphereEquiv (k + 1) X x₀ a) := by
  rw [← homotopyGroup_mapLeft_sphereDegreeMap k d a]
  exact Equiv.apply_symm_apply (HomotopyGroup.sphereEquiv (k + 1) X x₀) _

private def suspUccInclRaw (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    Additive (π_ (k + 3) X x₀) →+ MooreSuspGroup k d X x₀ where
  toFun a := Additive.ofMul <| PointedHomotopySet.mapLeft (mooreSuspPinchSphere k d)
    (mooreSuspPinchSphere_basepoint k d) (HomotopyGroup.sphereEquiv (k + 3) X x₀ a.toMul)
  map_zero' := by
    apply Additive.toMul.injective
    rw [toMul_ofMul, toMul_zero, toMul_zero, sphereEquiv_one (k + 2),
      PointedHomotopySet.one_reducedSuspension_def, PointedHomotopySet.mapLeft_const]
  map_add' a b := by
    induction a using Additive.rec with | ofMul a =>
    induction b using Additive.rec with | ofMul b =>
    obtain ⟨p, rfl⟩ : ∃ p : Ω^ (Fin (k + 3)) X x₀, piMk p = a := Quotient.exists_rep a
    obtain ⟨q, rfl⟩ : ∃ q : Ω^ (Fin (k + 3)) X x₀, piMk q = b := Quotient.exists_rep b
    apply Additive.toMul.injective
    have hsum : piMk p * piMk q = piMk (GenLoop.transAt (Fin.last (k + 1)).castSucc p q) := by
      rw [piMk, piMk, piMk, ← HomotopyGroup.mul_spec]
      exact @mul_comm (π_ (k + 3) X x₀) _ ⟦p⟧ ⟦q⟧
    rw [toMul_add, toMul_add, toMul_ofMul, toMul_ofMul, toMul_ofMul, toMul_ofMul, toMul_ofMul,
      hsum, suspPinch_eq_mapLeft, suspPinch_eq_mapLeft, suspPinch_eq_mapLeft,
      PointedHomotopySet.mk_mul_mk_reducedSuspension]
    congr 1
    apply Subtype.ext
    refine ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ ?_
    induction c using ReducedMappingCone.ind with
    | base y =>
      change GenLoop.toSphere _ (mooreSuspPinchSphere k d _) =
        (ReducedSuspension.wedgeMul (suspPinchBasedMap k d p) (suspPinchBasedMap k d q)).1 _
      rw [mooreSuspPinchSphere_mk_mkBase, GenLoop.toSphere_sphereNorthPole,
        ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply]
      by_cases hτ : (τ : ℝ) ≤ 1 / 2
      · rw [ReducedSuspension.comul_mk_of_le hτ, WedgeSum.lift_incl]
        change x₀ = GenLoop.toSphere p (mooreSuspPinchSphere k d _)
        rw [mooreSuspPinchSphere_mk_mkBase, GenLoop.toSphere_sphereNorthPole]
      · rw [ReducedSuspension.comul_mk_of_not_le hτ, WedgeSum.lift_incl]
        change x₀ = GenLoop.toSphere q (mooreSuspPinchSphere k d _)
        rw [mooreSuspPinchSphere_mk_mkBase, GenLoop.toSphere_sphereNorthPole]
    | cyl r =>
      rcases r with ⟨t, s⟩
      obtain ⟨z, rfl⟩ := cubeToSphere_surjective (k + 1) s
      change GenLoop.toSphere _ (mooreSuspPinchSphere k d _) =
        (ReducedSuspension.wedgeMul (suspPinchBasedMap k d p) (suspPinchBasedMap k d q)).1 _
      rw [mooreSuspPinchSphere_mk_mkCyl, GenLoop.toSphere_cubeToSphere,
        ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply]
      let w : I^(Fin (k + 3)) := Fin.snoc (α := fun _ ↦ I) (Fin.snoc (α := fun _ ↦ I) z τ) t
      have hw_idx : w (Fin.last (k + 1)).castSucc = τ := by simp [w]
      have hw_upd (u : I) : Function.update w (Fin.last (k + 1)).castSucc u =
          Fin.snoc (α := fun _ ↦ I) (Fin.snoc (α := fun _ ↦ I) z u) t :=
        funext <| Fin.lastCases (by simp [w, (Fin.castSucc_ne_last (Fin.last (k + 1))).symm])
          fun j ↦ Fin.lastCases (by simp [w]) (fun l ↦ by
            have hne : l.castSucc.castSucc ≠ (Fin.last (k + 1)).castSucc := fun h ↦
              Fin.castSucc_ne_last l (Fin.castSucc_injective _ h)
            simp [w, hne]) j
      by_cases hτ : (τ : ℝ) ≤ 1 / 2
      · have hτw : (w (Fin.last (k + 1)).castSucc : ℝ) ≤ 1 / 2 := by simpa [hw_idx] using hτ
        rw [ReducedSuspension.comul_mk_of_le hτ, WedgeSum.lift_incl]
        change GenLoop.transAt (Fin.last (k + 1)).castSucc p q w =
          GenLoop.toSphere p (mooreSuspPinchSphere k d _)
        rw [mooreSuspPinchSphere_mk_mkCyl, GenLoop.toSphere_cubeToSphere,
          GenLoop.transAt_apply_of_le (Fin.last (k + 1)).castSucc p q hτw
            (a := unitInterval.firstHalf τ)
            (by rw [hw_idx, unitInterval.coe_firstHalf_of_le_half hτ]), hw_upd]
        congr 1
        refine congrArg (fun v ↦ Fin.snoc (α := fun _ ↦ I) v t)
          (congrArg (Fin.snoc (α := fun _ ↦ I) z) (Subtype.ext ?_))
        rw [unitInterval.coe_firstHalf_of_le_half hτ, Set.coe_projIcc,
          min_eq_right (by linarith), max_eq_right (by linarith [τ.2.1])]
      · have hτ' : 1 / 2 < (τ : ℝ) := not_le.1 hτ
        have hτw' : 1 / 2 < (w (Fin.last (k + 1)).castSucc : ℝ) := by simpa [hw_idx] using hτ'
        rw [ReducedSuspension.comul_mk_of_not_le hτ, WedgeSum.lift_incl]
        change GenLoop.transAt (Fin.last (k + 1)).castSucc p q w =
          GenLoop.toSphere q (mooreSuspPinchSphere k d _)
        rw [mooreSuspPinchSphere_mk_mkCyl, GenLoop.toSphere_cubeToSphere,
          GenLoop.transAt_apply_of_lt (Fin.last (k + 1)).castSucc p q hτw'
            (a := unitInterval.secondHalf τ)
            (by rw [hw_idx, unitInterval.coe_secondHalf_of_ge_half hτ'.le]), hw_upd]
        congr 1
        refine congrArg (fun v ↦ Fin.snoc (α := fun _ ↦ I) v t)
          (congrArg (Fin.snoc (α := fun _ ↦ I) z) (Subtype.ext ?_))
        rw [unitInterval.coe_secondHalf_of_ge_half hτ'.le, Set.coe_projIcc,
          min_eq_right (by linarith [τ.2.2]), max_eq_right (by linarith)]

private lemma suspensionDegreeMap_eq_pow {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (a : π_ (k + 3) X x₀) :
    sphereSuspMulEquivPi (k + 1) X x₀
        (PointedHomotopySet.mapLeft
          (ReducedSuspension.map (sphereDegreeMap (k + 1) d) (sphereDegreeMap_northPole (k + 1) d))
          (ReducedSuspension.map_basepoint _ _)
          ((sphereSuspMulEquivPi (k + 1) X x₀).symm a)) = a ^ d := by
  let eS := sphereSuspHomeo (k + 1)
  have hcomm_symm : (ReducedSuspension.map (sphereDegreeMap (k + 1) d)
      (sphereDegreeMap_northPole (k + 1) d)).comp (toCMap eS.symm) =
      (toCMap eS.symm).comp (sphereDegreeMap (k + 2) d) :=
    ContinuousMap.ext fun s ↦ eS.injective <| by
      have h1 := sphereDegreeMap_succ_comp_sphereSuspHomeo (k + 1) d (eS.symm s)
      dsimp only [eS] at h1 ⊢
      simp only [ContinuousMap.comp_apply, toCMap, ContinuousMap.coe_mk,
        Homeomorph.apply_symm_apply] at h1 ⊢
      exact h1.symm
  apply (HomotopyGroup.sphereEquiv (k + 3) X x₀).injective
  set u := (sphereSuspMulEquivPi (k + 1) X x₀).symm a
  have ha_eq : HomotopyGroup.sphereEquiv (k + 3) X x₀ a =
      PointedHomotopySet.mapLeft (toCMap eS.symm)
        (eS.symm_apply_eq.2 (sphereSuspHomeo_basepoint (k + 1)).symm) u := by
    rw [← (sphereSuspMulEquivPi (k + 1) X x₀).apply_symm_apply a]
    exact sphereEquiv_sphereSuspMulEquivPi (k + 1) u
  rw [sphereEquiv_sphereSuspMulEquivPi (k + 1), sphereEquiv_pow (k + 2) d, ha_eq,
    PointedHomotopySet.mapLeft_comp, PointedHomotopySet.mapLeft_comp]
  exact mapLeft_congr _ _ hcomm_symm u

private def coneToSuspEquiv (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    PointedHomotopySet (MooreCone (k + 1) d) (mooreConeBase (k + 1) d) X x₀ ≃
      PointedHomotopySet (MooreSusp k d) (mooreSuspBase k d) X x₀ :=
  let e := reducedSuspensionMooreConeHomeo k d
  let he := reducedSuspensionMooreConeHomeo_basepoint k d
  let pe : PointedHomotopyEquiv (MooreSusp k d) (mooreSuspBase k d)
      (MooreCone (k + 1) d) (mooreConeBase (k + 1) d) :=
    { toFun := toCMap e
      invFun := toCMap e.symm
      map_basepoint_toFun := he
      map_basepoint_invFun := e.symm_apply_eq.2 he.symm
      left_inv := (ContinuousMap.ext fun a ↦ e.symm_apply_apply a :
        (toCMap e.symm).comp (toCMap e) = ContinuousMap.id _) ▸ ContinuousMap.HomotopicRel.refl _
      right_inv := (ContinuousMap.ext fun b ↦ e.apply_symm_apply b :
        (toCMap e).comp (toCMap e.symm) = ContinuousMap.id _) ▸ ContinuousMap.HomotopicRel.refl _ }
  pe.pointedHomotopySetCongrLeft X x₀

private lemma suspUccInclRaw_eq_conePinch {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (a : Additive (π_ (k + 3) X x₀)) :
    (suspUccInclRaw k d X x₀ a).toMul = coneToSuspEquiv k d X x₀
      (PointedHomotopySet.mapLeft (mcPinch (k + 1) d) (ReducedMappingCone.pinch_basepoint _ _)
        ((sphereSuspMulEquivPi (k + 1) X x₀).symm a.toMul)) := by
  let eS := sphereSuspHomeo (k + 1)
  have ha : HomotopyGroup.sphereEquiv (k + 3) X x₀ a.toMul =
      PointedHomotopySet.mapLeft (toCMap eS.symm)
        (eS.symm_apply_eq.2 (sphereSuspHomeo_basepoint (k + 1)).symm)
        ((sphereSuspMulEquivPi (k + 1) X x₀).symm a.toMul) := by
    have h0 := sphereEquiv_sphereSuspMulEquivPi (k + 1)
      ((sphereSuspMulEquivPi (k + 1) X x₀).symm a.toMul)
    rw [(sphereSuspMulEquivPi (k + 1) X x₀).apply_symm_apply] at h0
    exact h0
  change PointedHomotopySet.mapLeft (mooreSuspPinchSphere k d) _ _ = _
  rw [ha, coneToSuspEquiv, PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply]
  have hL := PointedHomotopySet.mapLeft_comp (toCMap eS.symm)
    (eS.symm_apply_eq.2 (sphereSuspHomeo_basepoint (k + 1)).symm)
    (mooreSuspPinchSphere k d) (mooreSuspPinchSphere_basepoint k d)
    ((sphereSuspMulEquivPi (k + 1) X x₀).symm a.toMul)
  have hR := PointedHomotopySet.mapLeft_comp (mcPinch (k + 1) d)
    (ReducedMappingCone.pinch_basepoint _ _)
    (toCMap (reducedSuspensionMooreConeHomeo k d))
    (reducedSuspensionMooreConeHomeo_basepoint k d)
    ((sphereSuspMulEquivPi (k + 1) X x₀).symm a.toMul)
  refine hL.trans ((mapLeft_congr _ _ ?_ _).trans hR.symm)
  refine ReducedSuspension.hom_ext fun p ↦ ?_
  change eS.symm (eS (mcPinch (k + 1) d (reducedSuspensionMooreConeHomeo k d
    (ReducedSuspension.mk _ p)))) = mcPinch (k + 1) d (reducedSuspensionMooreConeHomeo k d
    (ReducedSuspension.mk _ p))
  exact eS.symm_apply_apply _

private lemma mem_ker_suspUccInclRaw_iff {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (a : Additive (π_ (k + 3) X x₀)) :
    suspUccInclRaw k d X x₀ a = 0 ↔ a ∈ nsmulSubgroup d (Additive (π_ (k + 3) X x₀)) := by
  rw [← Additive.toMul.apply_eq_iff_eq, toMul_zero, suspUccInclRaw_eq_conePinch,
    PointedHomotopySet.one_reducedSuspension_def]
  have h0 : PointedHomotopySet.const (MooreSusp k d) (mooreSuspBase k d) X x₀ =
      coneToSuspEquiv k d X x₀
        (PointedHomotopySet.const (MooreCone (k + 1) d) (mooreConeBase (k + 1) d) X x₀) := by
    rw [coneToSuspEquiv, PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply,
      PointedHomotopySet.mapLeft_const]
  rw [h0, (coneToSuspEquiv k d X x₀).apply_eq_iff_eq,
    PointedHomotopySet.mapLeft_pinch_eq_const_iff_mem_range_suspensionMap, mem_nsmulSubgroup_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨Additive.ofMul (sphereSuspMulEquivPi (k + 1) X x₀ ψ), Additive.toMul.injective ?_⟩
    rw [toMul_nsmul, toMul_ofMul, ← suspensionDegreeMap_eq_pow k d,
      MulEquiv.symm_apply_apply, hψ, MulEquiv.apply_symm_apply]
  · rintro ⟨b, rfl⟩
    refine ⟨(sphereSuspMulEquivPi (k + 1) X x₀).symm b.toMul,
      (sphereSuspMulEquivPi (k + 1) X x₀).injective ?_⟩
    rw [MulEquiv.apply_symm_apply, toMul_nsmul]
    exact suspensionDegreeMap_eq_pow k d b.toMul

/-- Exposed left-term functoriality `π_{k+3}(X) / d →+ π_{k+3}(Y) / d`
(`\label{def:sct-msh-ucc}`). -/
@[expose] def suspModQuotMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}
    {y₀ : Y} (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀) :
    modQuotGroup d (Additive (π_ (k + 3) X x₀)) →+ modQuotGroup d (Additive (π_ (k + 3) Y y₀)) :=
  QuotientAddGroup.map (nsmulSubgroup d _) (nsmulSubgroup d _)
    (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 3)) g hg))
    (by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, (map_nsmul _ d a).symm⟩)

/-- Exposed right-term functoriality `(π_{k+2}(X))[d] →+ (π_{k+2}(Y))[d]`
(`\label{def:sct-msh-ucc}`). -/
@[expose] def suspTorsionMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}
    {y₀ : Y} (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀) :
    nsmulTorsion d (Additive (π_ (k + 2) X x₀)) →+ nsmulTorsion d (Additive (π_ (k + 2) Y y₀)) :=
  ((MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) g hg)).comp
    (nsmulTorsion d _).subtype).codRestrict (nsmulTorsion d _) fun ⟨a, ha⟩ ↦ by
      rw [mem_nsmulTorsion_iff, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, ← map_nsmul,
        mem_nsmulTorsion_iff.1 ha, map_zero]

/-- Exposed universal coefficient inclusion
`π_{k+3}(X, x₀) / d • π_{k+3}(X, x₀) →+ MooreSuspGroup k d X x₀`
(`\label{def:sct-msh-ucc}`). -/
def suspUccIncl (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    modQuotGroup d (Additive (π_ (k + 3) X x₀)) →+ MooreSuspGroup k d X x₀ :=
  QuotientAddGroup.lift (nsmulSubgroup d (Additive (π_ (k + 3) X x₀))) (suspUccInclRaw k d X x₀)
    fun a ha ↦ (mem_ker_suspUccInclRaw_iff k d a).2 ha

theorem suspUccIncl_apply_mk {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (a : Additive (π_ (k + 3) X x₀)) :
    suspUccIncl k d X x₀ (modQuotMk d _ a) =
      Additive.ofMul (PointedHomotopySet.mapLeft (mooreSuspPinchSphere k d)
        (mooreSuspPinchSphere_basepoint k d)
        (HomotopyGroup.sphereEquiv (k + 3) X x₀ a.toMul)) :=
  QuotientAddGroup.lift_mk' _ _ a

theorem injective_suspUccIncl (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    Function.Injective (suspUccIncl k d X x₀) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨a, rfl⟩ := surjective_modQuotMk d (Additive (π_ (k + 3) X x₀)) q
  rw [AddSubgroup.mem_bot]
  exact (QuotientAddGroup.eq_zero_iff a).2 ((mem_ker_suspUccInclRaw_iff k d a).1 hq)

theorem suspUccIncl_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}
    {y₀ : Y} (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀)
    (q : modQuotGroup d (Additive (π_ (k + 3) X x₀))) :
    mooreSuspMap k d g hg (suspUccIncl k d X x₀ q) =
      suspUccIncl k d Y y₀ (suspModQuotMap k d g hg q) := by
  obtain ⟨a, rfl⟩ := surjective_modQuotMk d _ q
  apply Additive.toMul.injective
  have hR : suspModQuotMap k d g hg (modQuotMk d _ a) =
      modQuotMk d _ (Additive.ofMul (HomotopyGroup.map g hg a.toMul)) := rfl
  rw [hR, suspUccIncl_apply_mk, suspUccIncl_apply_mk]
  simp only [mooreSuspMap, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    PointedHomotopySet.suspensionMapRightHom_apply]
  let u : PointedHomotopySet (MooreSphere (k + 3)) (sphereNorthPole (k + 3)) X x₀ :=
    HomotopyGroup.sphereEquiv (k + 3) X x₀ a.toMul
  refine (PointedHomotopySet.mapLeft_mapRight (mooreSuspPinchSphere k d)
    (mooreSuspPinchSphere_basepoint k d) g hg u).symm.trans ?_
  refine congrArg (PointedHomotopySet.mapLeft (mooreSuspPinchSphere k d)
    (mooreSuspPinchSphere_basepoint k d)) ?_
  induction a using Additive.rec with | ofMul a =>
  obtain ⟨p, rfl⟩ : ∃ p : Ω^ (Fin (k + 3)) X x₀, piMk p = a := Quotient.exists_rep a
  dsimp only [u]
  rw [toMul_ofMul, piMk, HomotopyGroup.map_mk, HomotopyGroup.sphereEquiv_mk,
    HomotopyGroup.sphereEquiv_mk, ← PointedHomotopySet.mk_def, ← PointedHomotopySet.mk_def,
    PointedHomotopySet.mapRight_mk]
  congr 1
  apply Subtype.ext
  apply ContinuousMap.ext
  intro s
  obtain ⟨z, rfl⟩ := cubeToSphere_surjective (k + 3) s
  simp [GenLoop.coe_sphereEquiv_apply, GenLoop.toSphere_cubeToSphere]

private def suspUccProjRaw (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    MooreSuspGroup k d X x₀ →+ Additive (π_ (k + 2) X x₀) :=
  MonoidHom.toAdditive <| (sphereSuspMulEquivPi k X x₀).toMonoidHom.comp
    (PointedHomotopySet.suspensionMapLeftHom (mcBaseIncl k d)
      (ReducedMappingCone.mkBase_basepoint _ _))

private lemma suspUccProjRaw_eq_mkBase {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (x : MooreSuspGroup k d X x₀) :
    HomotopyGroup.sphereEquiv (k + 2) X x₀ (suspUccProjRaw k d X x₀ x).toMul =
      PointedHomotopySet.mapLeft (mcBaseIncl (k + 1) d) (ReducedMappingCone.mkBase_basepoint _ _)
        ((coneToSuspEquiv k d X x₀).symm x.toMul) := by
  let eS := sphereSuspHomeo k
  let Φ := reducedSuspensionMooreConeHomeo k d
  have hsq : (toCMap Φ).comp (ReducedSuspension.map (mcBaseIncl k d)
      (ReducedMappingCone.mkBase_basepoint _ _)) =
      (mcBaseIncl (k + 1) d).comp (toCMap eS) :=
    ReducedSuspension.hom_ext fun ⟨t, y⟩ ↦ by simp [Φ, eS, toCMap, ReducedSuspension.map_mk]
  have hsq_symm : ((toCMap Φ).comp (ReducedSuspension.map (mcBaseIncl k d)
      (ReducedMappingCone.mkBase_basepoint _ _))).comp (toCMap eS.symm) = mcBaseIncl (k + 1) d :=
    ContinuousMap.ext fun s ↦ by
      have h1 := DFunLike.congr_fun hsq (eS.symm s)
      simp only [ContinuousMap.comp_apply, toCMap, ContinuousMap.coe_mk,
        Homeomorph.apply_symm_apply] at h1 ⊢
      exact h1
  set y := (coneToSuspEquiv k d X x₀).symm x.toMul
  have hval : (suspUccProjRaw k d X x₀ x).toMul =
      sphereSuspMulEquivPi k X x₀ (PointedHomotopySet.mapLeft
        (ReducedSuspension.map (mcBaseIncl k d) (ReducedMappingCone.mkBase_basepoint _ _))
        (ReducedSuspension.map_basepoint _ _) (coneToSuspEquiv k d X x₀ y)) := by
    simp only [suspUccProjRaw, MonoidHom.toAdditive_apply_apply, toMul_ofMul, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, PointedHomotopySet.suspensionMapLeftHom_apply,
      Equiv.apply_symm_apply, y]
  rw [hval, sphereEquiv_sphereSuspMulEquivPi k, coneToSuspEquiv,
    PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply]
  have h1 := PointedHomotopySet.mapLeft_comp
    (toCMap Φ) (reducedSuspensionMooreConeHomeo_basepoint k d)
    (ReducedSuspension.map (mcBaseIncl k d) (ReducedMappingCone.mkBase_basepoint _ _))
    (ReducedSuspension.map_basepoint _ _) y
  have h2 := PointedHomotopySet.mapLeft_comp
    ((toCMap Φ).comp (ReducedSuspension.map (mcBaseIncl k d)
      (ReducedMappingCone.mkBase_basepoint _ _)))
    ((ContinuousMap.comp_apply _ _ _).trans
      ((congrArg Φ (ReducedSuspension.map_basepoint _ _)).trans
        (reducedSuspensionMooreConeHomeo_basepoint k d)))
    (toCMap eS.symm) (eS.symm_apply_eq.2 (sphereSuspHomeo_basepoint k).symm) y
  exact (congrArg (PointedHomotopySet.mapLeft (toCMap eS.symm) _) h1).trans
    (h2.trans (mapLeft_congr _ _ hsq_symm y))

private lemma suspUccProjRaw_mem_torsion (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (x : MooreSuspGroup k d X x₀) :
    suspUccProjRaw k d X x₀ x ∈ nsmulTorsion d (Additive (π_ (k + 2) X x₀)) := by
  rw [mem_nsmulTorsion_iff]
  apply Additive.toMul.injective
  apply (HomotopyGroup.sphereEquiv (k + 2) X x₀).injective
  rw [toMul_nsmul, toMul_zero, sphereEquiv_pow (k + 1) d, suspUccProjRaw_eq_mkBase,
    PointedHomotopySet.mapLeft_mkBase_comp_mapLeft, sphereEquiv_one (k + 1)]

/-- Exposed universal coefficient projection
`MooreSuspGroup k d X x₀ →+ (π_{k+2}(X, x₀))[d]` (`\label{def:sct-msh-ucc}`). -/
def suspUccProj (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    MooreSuspGroup k d X x₀ →+ nsmulTorsion d (Additive (π_ (k + 2) X x₀)) :=
  (suspUccProjRaw k d X x₀).codRestrict (nsmulTorsion d (Additive (π_ (k + 2) X x₀)))
    (suspUccProjRaw_mem_torsion k d X x₀)

theorem surjective_suspUccProj (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    Function.Surjective (suspUccProj k d X x₀) := by
  rintro ⟨a, ha⟩
  have hpow : a.toMul ^ d = 1 := by
    simpa [toMul_nsmul] using congrArg Additive.toMul (mem_nsmulTorsion_iff.1 ha)
  have hmap : PointedHomotopySet.mapLeft (sphereDegreeMap (k + 1) d)
      (sphereDegreeMap_northPole (k + 1) d) (HomotopyGroup.sphereEquiv (k + 2) X x₀ a.toMul) =
      PointedHomotopySet.const _ _ X x₀ := by
    rw [← sphereEquiv_pow (k + 1) d, hpow, sphereEquiv_one (k + 1)]
  obtain ⟨c, hc⟩ := (PointedHomotopySet.mapLeft_eq_const_iff_mem_range_mkBase
    (sphereDegreeMap (k + 1) d) (sphereDegreeMap_northPole (k + 1) d) _).1 hmap
  refine ⟨Additive.ofMul (coneToSuspEquiv k d X x₀ c), Subtype.ext (Additive.toMul.injective ?_)⟩
  apply (HomotopyGroup.sphereEquiv (k + 2) X x₀).injective
  change HomotopyGroup.sphereEquiv (k + 2) X x₀ (suspUccProjRaw k d X x₀ _).toMul = _
  rw [suspUccProjRaw_eq_mkBase, toMul_ofMul, Equiv.symm_apply_apply, hc]

theorem ker_suspUccProj_eq_range_suspUccIncl (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    (suspUccProj k d X x₀).ker = (suspUccIncl k d X x₀).range := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  have hker : suspUccProj k d X x₀ x = 0 ↔
      PointedHomotopySet.mapLeft (mcBaseIncl (k + 1) d) (ReducedMappingCone.mkBase_basepoint _ _)
        ((coneToSuspEquiv k d X x₀).symm x.toMul) = PointedHomotopySet.const _ _ X x₀ := by
    rw [Subtype.ext_iff]
    change suspUccProjRaw k d X x₀ x = 0 ↔ _
    rw [← Additive.toMul.apply_eq_iff_eq, toMul_zero,
      ← (HomotopyGroup.sphereEquiv (k + 2) X x₀).apply_eq_iff_eq, suspUccProjRaw_eq_mkBase,
      sphereEquiv_one (k + 1)]
    rfl
  rw [hker, PointedHomotopySet.mapLeft_mkBase_eq_const_iff_mem_range_pinch]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨modQuotMk d _ (Additive.ofMul (sphereSuspMulEquivPi (k + 1) X x₀ φ)), ?_⟩
    apply Additive.toMul.injective
    change (suspUccInclRaw k d X x₀ _).toMul = x.toMul
    rw [suspUccInclRaw_eq_conePinch, toMul_ofMul, MulEquiv.symm_apply_apply, hφ,
      Equiv.apply_symm_apply]
  · rintro ⟨q, rfl⟩
    obtain ⟨a, rfl⟩ := surjective_modQuotMk d _ q
    refine ⟨(sphereSuspMulEquivPi (k + 1) X x₀).symm a.toMul, ?_⟩
    apply (coneToSuspEquiv k d X x₀).injective
    rw [Equiv.apply_symm_apply]
    exact (suspUccInclRaw_eq_conePinch k d a).symm

theorem suspUccProj_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}
    {y₀ : Y} (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀) (x : MooreSuspGroup k d X x₀) :
    suspUccProj k d Y y₀ (mooreSuspMap k d g hg x) =
      suspTorsionMap k d g hg (suspUccProj k d X x₀ x) := by
  apply Subtype.ext
  apply Additive.toMul.injective
  change (suspUccProjRaw k d Y y₀ (mooreSuspMap k d g hg x)).toMul =
    HomotopyGroup.map g hg (suspUccProjRaw k d X x₀ x).toMul
  simp only [suspUccProjRaw, mooreSuspMap, MonoidHom.toAdditive_apply_apply,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, toMul_ofMul,
    PointedHomotopySet.suspensionMapLeftHom_apply, PointedHomotopySet.suspensionMapRightHom_apply,
    PointedHomotopySet.mapLeft_mapRight, sphereSuspMulEquivPi_mapRight]

/-- Exposed modulus-reduction map `MooreCone k d → MooreCone k (d * e)`
(`\label{def:sct-msh-red}`). -/
@[expose] def coneRedMap (k d e : ℕ) : C(MooreCone k d, MooreCone k (d * e)) :=
  ReducedMappingCone.lift (hf := sphereDegreeMap_northPole k d)
    (ReducedMappingCone.mkCyl (sphereDegreeMap k (d * e)) (sphereDegreeMap_northPole k (d * e)))
    ((ReducedMappingCone.mkBase (sphereDegreeMap k (d * e))
        (sphereDegreeMap_northPole k (d * e))).comp (sphereDegreeMap k e))
    (fun _ ↦ by simp)
    (fun x ↦ by
      simp only [ContinuousMap.comp_apply, ReducedMappingCone.mkCyl_one]
      have hcomp := DFunLike.congr_fun (sphereDegreeMap_comp k e d) x
      rw [Nat.mul_comm e d] at hcomp
      exact congrArg (ReducedMappingCone.mkBase (sphereDegreeMap k (d * e))
        (sphereDegreeMap_northPole k (d * e))) hcomp.symm)
    (fun _ ↦ by simp)

@[simp]
theorem coneRedMap_basepoint (k d e : ℕ) :
    coneRedMap k d e (mooreConeBase k d) = mooreConeBase k (d * e) := by
  rw [coneRedMap, ReducedMappingCone.lift_basepoint]
  simp

@[simp]
theorem coneRedMap_mkCyl (k d e : ℕ) (p : I × MooreSphere (k + 1)) :
    coneRedMap k d e (ReducedMappingCone.mkCyl (sphereDegreeMap k d)
        (sphereDegreeMap_northPole k d) p) =
      ReducedMappingCone.mkCyl (sphereDegreeMap k (d * e))
        (sphereDegreeMap_northPole k (d * e)) p :=
  ReducedMappingCone.lift_mkCyl _ _ _ _ _ p

@[simp]
theorem coneRedMap_mkBase (k d e : ℕ) (y : MooreSphere (k + 1)) :
    coneRedMap k d e
        (ReducedMappingCone.mkBase (sphereDegreeMap k d) (sphereDegreeMap_northPole k d) y) =
      ReducedMappingCone.mkBase (sphereDegreeMap k (d * e)) (sphereDegreeMap_northPole k (d * e))
        (sphereDegreeMap k e y) :=
  ReducedMappingCone.lift_mkBase _ _ _ _ _ y

theorem coneRedMap_comp_suspHomeo (k d e : ℕ) :
    (coneRedMap (k + 1) d e).comp
        ⟨reducedSuspensionMooreConeHomeo k d, (reducedSuspensionMooreConeHomeo k d).continuous⟩ =
      (⟨reducedSuspensionMooreConeHomeo k (d * e),
          (reducedSuspensionMooreConeHomeo k (d * e)).continuous⟩ : C(_, _)).comp
        (ReducedSuspension.map (coneRedMap k d e) (coneRedMap_basepoint k d e)) :=
  ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ by
    induction c using ReducedMappingCone.ind with
    | cyl p =>
      rcases p with ⟨t, x⟩
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ReducedSuspension.map_mk,
        coneRedMap_mkCyl, reducedSuspensionMooreConeHomeo_mk_mkCyl]
    | base y =>
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ReducedSuspension.map_mk,
        coneRedMap_mkBase, reducedSuspensionMooreConeHomeo_mk_mkBase,
        sphereDegreeMap_succ_comp_sphereSuspHomeo]

theorem moorePinchSphereMapGen_comp_coneRedMap (k d e : ℕ) :
    (moorePinchSphereMapGen k (d * e)).comp (coneRedMap k d e) = moorePinchSphereMapGen k d := by
  refine ReducedMappingCone.hom_ext (fun p ↦ ?_) (fun y ↦ ?_)
  · change sphereSuspHomeo k (ReducedMappingCone.pinch _ _ (coneRedMap k d e
        (ReducedMappingCone.mkCyl _ _ p))) =
      sphereSuspHomeo k (ReducedMappingCone.pinch _ _ (ReducedMappingCone.mkCyl _ _ p))
    rw [coneRedMap_mkCyl, ReducedMappingCone.pinch_mkCyl, ReducedMappingCone.pinch_mkCyl]
  · change sphereSuspHomeo k (ReducedMappingCone.pinch _ _ (coneRedMap k d e
        (ReducedMappingCone.mkBase _ _ y))) =
      sphereSuspHomeo k (ReducedMappingCone.pinch _ _ (ReducedMappingCone.mkBase _ _ y))
    rw [coneRedMap_mkBase, ReducedMappingCone.pinch_mkBase, ReducedMappingCone.pinch_mkBase]

theorem mooreSuspPinchSphere_comp_suspConeRedMap (k d e : ℕ) :
    (mooreSuspPinchSphere k (d * e)).comp
        (ReducedSuspension.map (coneRedMap k d e) (coneRedMap_basepoint k d e)) =
      mooreSuspPinchSphere k d := by
  refine ContinuousMap.ext fun u ↦ ?_
  have h1 := DFunLike.congr_fun (coneRedMap_comp_suspHomeo k d e) u
  have h2 := DFunLike.congr_fun (moorePinchSphereMapGen_comp_coneRedMap (k + 1) d e)
    (reducedSuspensionMooreConeHomeo k d u)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, mooreSuspPinchSphere] at h1 h2 ⊢
  rw [← h1, h2]

/-- Exposed modulus-reduction homomorphism
`MooreSuspGroup k (d * e) X x₀ →+ MooreSuspGroup k d X x₀` (`\label{def:sct-msh-red}`). -/
@[expose] def suspModHomotopyRed (k d e : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    MooreSuspGroup k (d * e) X x₀ →+ MooreSuspGroup k d X x₀ :=
  MonoidHom.toAdditive (PointedHomotopySet.suspensionMapLeftHom (coneRedMap k d e)
    (coneRedMap_basepoint k d e))

/-- Levelwise `r^{m+1} → r^m` reduction homomorphism on `MooreSuspGroup`
(`\label{def:sct-msh-red}`). -/
@[expose] def suspModHomotopyPowStep (k r m : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    MooreSuspGroup k (r ^ (m + 1)) X x₀ →+ MooreSuspGroup k (r ^ m) X x₀ :=
  suspModHomotopyRed k (r ^ m) r X x₀

theorem suspModHomotopyRed_comp_suspUccIncl (k d e : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (q : modQuotGroup (d * e) (Additive (π_ (k + 3) X x₀))) :
    suspModHomotopyRed k d e X x₀ (suspUccIncl k (d * e) X x₀ q) =
      suspUccIncl k d X x₀ (modQuotMulStep d e _ q) := by
  obtain ⟨a, rfl⟩ := surjective_modQuotMk (d * e) _ q
  apply Additive.toMul.injective
  have hstep : modQuotMulStep d e _ (modQuotMk (d * e) _ a) = modQuotMk d _ a := rfl
  rw [hstep, suspUccIncl_apply_mk, suspUccIncl_apply_mk]
  simp only [suspModHomotopyRed, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    PointedHomotopySet.suspensionMapLeftHom_apply]
  let u : PointedHomotopySet (MooreSphere (k + 3)) (sphereNorthPole (k + 3)) X x₀ :=
    HomotopyGroup.sphereEquiv (k + 3) X x₀ a.toMul
  refine (PointedHomotopySet.mapLeft_comp _ _ _ _ u).trans ?_
  exact mapLeft_congr _ _ (mooreSuspPinchSphere_comp_suspConeRedMap k d e) u

theorem suspUccProj_comp_suspModHomotopyRed (k d e : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (x : MooreSuspGroup k (d * e) X x₀) :
    suspUccProj k d X x₀ (suspModHomotopyRed k d e X x₀ x) =
      nsmulTorsionMulStep d e _ (suspUccProj k (d * e) X x₀ x) := by
  apply Subtype.ext
  apply Additive.toMul.injective
  change (suspUccProjRaw k d X x₀ (suspModHomotopyRed k d e X x₀ x)).toMul =
    (e • suspUccProjRaw k (d * e) X x₀ x).toMul
  apply (HomotopyGroup.sphereEquiv (k + 2) X x₀).injective
  rw [toMul_nsmul, sphereEquiv_pow (k + 1) e, suspUccProjRaw_eq_mkBase, suspUccProjRaw_eq_mkBase]
  have hcone : (coneToSuspEquiv k d X x₀).symm (suspModHomotopyRed k d e X x₀ x).toMul =
      PointedHomotopySet.mapLeft (coneRedMap (k + 1) d e) (coneRedMap_basepoint (k + 1) d e)
        ((coneToSuspEquiv k (d * e) X x₀).symm x.toMul) := by
    apply (coneToSuspEquiv k d X x₀).injective
    rw [Equiv.apply_symm_apply]
    set y := (coneToSuspEquiv k (d * e) X x₀).symm x.toMul
    have hL : (suspModHomotopyRed k d e X x₀ x).toMul =
        PointedHomotopySet.mapLeft
          (ReducedSuspension.map (coneRedMap k d e) (coneRedMap_basepoint k d e))
          (ReducedSuspension.map_basepoint _ _) (coneToSuspEquiv k (d * e) X x₀ y) := by
      simp only [suspModHomotopyRed, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
        PointedHomotopySet.suspensionMapLeftHom_apply, Equiv.apply_symm_apply, y]
    rw [hL, coneToSuspEquiv, coneToSuspEquiv,
      PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply,
      PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply]
    have h1 := PointedHomotopySet.mapLeft_comp
      (toCMap (reducedSuspensionMooreConeHomeo k (d * e)))
      (reducedSuspensionMooreConeHomeo_basepoint k (d * e))
      (ReducedSuspension.map (coneRedMap k d e) (coneRedMap_basepoint k d e))
      (ReducedSuspension.map_basepoint _ _) y
    have h2 := PointedHomotopySet.mapLeft_comp
      (coneRedMap (k + 1) d e) (coneRedMap_basepoint (k + 1) d e)
      (toCMap (reducedSuspensionMooreConeHomeo k d))
      (reducedSuspensionMooreConeHomeo_basepoint k d) y
    exact h1.trans ((mapLeft_congr _ _ (coneRedMap_comp_suspHomeo k d e).symm y).trans h2.symm)
  rw [hcone]
  have h1 := PointedHomotopySet.mapLeft_comp
    (coneRedMap (k + 1) d e) (coneRedMap_basepoint (k + 1) d e)
    (mcBaseIncl (k + 1) d) (ReducedMappingCone.mkBase_basepoint _ _)
    ((coneToSuspEquiv k (d * e) X x₀).symm x.toMul)
  have h2 := PointedHomotopySet.mapLeft_comp
    (mcBaseIncl (k + 1) (d * e)) (ReducedMappingCone.mkBase_basepoint _ _)
    (sphereDegreeMap (k + 1) e) (sphereDegreeMap_northPole (k + 1) e)
    ((coneToSuspEquiv k (d * e) X x₀).symm x.toMul)
  exact h1.trans ((mapLeft_congr _ _
    (ContinuousMap.ext fun y ↦ coneRedMap_mkBase (k + 1) d e y) _).trans h2.symm)

theorem suspModHomotopyRed_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (k d e : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀)
    (x : MooreSuspGroup k (d * e) X x₀) :
    mooreSuspMap k d g hg (suspModHomotopyRed k d e X x₀ x) =
      suspModHomotopyRed k d e Y y₀ (mooreSuspMap k (d * e) g hg x) := by
  apply Additive.toMul.injective
  simp only [mooreSuspMap, suspModHomotopyRed, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    PointedHomotopySet.suspensionMapRightHom_apply, PointedHomotopySet.suspensionMapLeftHom_apply]
  exact (PointedHomotopySet.mapLeft_mapRight
    (ReducedSuspension.map (coneRedMap k d e) (coneRedMap_basepoint k d e)) _ g hg x.toMul).symm

/-- **Five-Lemma Criterion on `MooreSuspGroup`** (`\label{thm:sct-msh-five}`): if `g : X → Y`
induces bijections on `π_{k+3}` and `π_{k+2}`, then `mooreSuspMap k d g hg` is bijective. -/
theorem bijective_mooreSuspMap_of_pi_bijective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y} (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀)
    (h3 : Function.Bijective (HomotopyGroup.mapHom (N := Fin (k + 3)) g hg))
    (h2 : Function.Bijective (HomotopyGroup.mapHom (N := Fin (k + 2)) g hg)) :
    Function.Bijective (mooreSuspMap k d g hg) := by
  have hQbij : Function.Bijective (suspModQuotMap k d g hg) := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      obtain ⟨a₁, rfl⟩ := surjective_modQuotMk d _ q₁
      obtain ⟨a₂, rfl⟩ := surjective_modQuotMk d _ q₂
      rw [← sub_eq_zero, ← map_sub] at hq ⊢
      have hq' : modQuotMk d (Additive (π_ (k + 3) Y y₀))
          (Additive.ofMul (HomotopyGroup.mapHom (N := Fin (k + 3)) g hg (a₁ - a₂).toMul)) = 0 := hq
      obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff _).1 hq'
      obtain ⟨c, hc⟩ := h3.2 b.toMul
      have heq : a₁ - a₂ = d • Additive.ofMul c := Additive.toMul.injective (h3.1 <| by
        have h1 : HomotopyGroup.mapHom (N := Fin (k + 3)) g hg (a₁ - a₂).toMul =
            (d • b).toMul := congrArg Additive.toMul hb.symm
        simpa [toMul_nsmul, map_pow, hc] using h1)
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨Additive.ofMul c, heq.symm⟩
    · intro q
      obtain ⟨a, rfl⟩ := surjective_modQuotMk d _ q
      obtain ⟨c, hc⟩ := h3.2 a.toMul
      refine ⟨modQuotMk d _ (Additive.ofMul c), ?_⟩
      change modQuotMk d _ (Additive.ofMul (HomotopyGroup.mapHom (N := Fin (k + 3)) g hg c)) = _
      exact congrArg (modQuotMk d _) (Additive.toMul.injective (by simpa using hc))
  have hTbij : Function.Bijective (suspTorsionMap k d g hg) := by
    refine ⟨fun a b h ↦ Subtype.ext (Additive.toMul.injective (h2.1
        (congrArg (fun u ↦ u.1.toMul) h))), fun ⟨a, ha⟩ ↦ ?_⟩
    obtain ⟨c, hc⟩ := h2.2 a.toMul
    have hcT : Additive.ofMul c ∈ nsmulTorsion d (Additive (π_ (k + 2) X x₀)) := by
      rw [mem_nsmulTorsion_iff]
      apply Additive.toMul.injective
      apply h2.1
      rw [toMul_nsmul, toMul_ofMul, map_pow, hc, toMul_zero, map_one]
      simpa [toMul_nsmul] using congrArg Additive.toMul (mem_nsmulTorsion_iff.1 ha)
    exact ⟨⟨Additive.ofMul c, hcT⟩, Subtype.ext (Additive.toMul.injective hc)⟩
  refine ⟨?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx
    have hp : suspUccProj k d X x₀ x = 0 := hTbij.1 <| by
      rw [← suspUccProj_natural, hx, map_zero, map_zero]
    have hmem : x ∈ (suspUccIncl k d X x₀).range := by
      rw [← ker_suspUccProj_eq_range_suspUccIncl]
      exact hp
    obtain ⟨q, rfl⟩ := hmem
    rw [suspUccIncl_natural] at hx
    have hq0 : q = 0 := hQbij.1 ((injective_suspUccIncl k d Y y₀
      (hx.trans (map_zero _).symm)).trans (map_zero _).symm)
    rw [hq0, map_zero]
    exact AddSubgroup.zero_mem _
  · intro y
    obtain ⟨t, ht⟩ := hTbij.2 (suspUccProj k d Y y₀ y)
    obtain ⟨x₀', hx₀'⟩ := surjective_suspUccProj k d X x₀ t
    have hdiff : y - mooreSuspMap k d g hg x₀' ∈ (suspUccIncl k d Y y₀).range := by
      rw [← ker_suspUccProj_eq_range_suspUccIncl, AddMonoidHom.mem_ker, map_sub,
        suspUccProj_natural, hx₀', ht, sub_self]
    obtain ⟨qY, hqY⟩ := hdiff
    obtain ⟨qX, hqX⟩ := hQbij.2 qY
    refine ⟨suspUccIncl k d X x₀ qX + x₀', ?_⟩
    rw [map_add, suspUccIncl_natural, hqX, hqY, sub_add_cancel]

/-- Sequential inverse-limit inclusion
`lim_m (π_{k+3}(X) / r^m) →+ lim_m MooreSuspGroup k (r^m) X x₀`
(`\label{def:sct-msh-invlim}`). -/
def invLimitSuspUccIncl (k r : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    SeqInvLimit (G := fun m ↦ modQuotGroup (r ^ m) (Additive (π_ (k + 3) X x₀)))
        (fun m ↦ modQuotPowStep r m (Additive (π_ (k + 3) X x₀))) →+
      SeqInvLimit (G := fun m ↦ MooreSuspGroup k (r ^ m) X x₀)
        (fun m ↦ suspModHomotopyPowStep k r m X x₀) where
  toFun s :=
    { val := fun m ↦ suspUccIncl k (r ^ m) X x₀ (s.val m)
      compat := fun m ↦
        (suspModHomotopyRed_comp_suspUccIncl k (r ^ m) r X x₀ (s.val (m + 1))).trans
          (congrArg (suspUccIncl k (r ^ m) X x₀) (s.compat m)) }
  map_zero' := SeqInvLimit.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := SeqInvLimit.ext (funext fun _ ↦ map_add _ _ _)

private lemma suspModHomotopyPowStep_iter_proj (k r : ℕ) {X : Type*} [TopologicalSpace X] {x₀ : X}
    (s : SeqInvLimit (G := fun m ↦ MooreSuspGroup k (r ^ m) X x₀)
      (fun m ↦ suspModHomotopyPowStep k r m X x₀)) :
    ∀ a m : ℕ, (suspUccProj k (r ^ m) X x₀ (s.val m)).1 =
      r ^ a • (suspUccProj k (r ^ (m + a)) X x₀ (s.val (m + a))).1
  | 0, m => by simp
  | a + 1, m => by
    have hstep : (suspUccProj k (r ^ (m + a)) X x₀ (s.val (m + a))).1 =
        r • (suspUccProj k (r ^ (m + a + 1)) X x₀ (s.val (m + a + 1))).1 :=
      congrArg Subtype.val
        ((congrArg (suspUccProj k (r ^ (m + a)) X x₀) (s.compat (m + a))).symm.trans
          (suspUccProj_comp_suspModHomotopyRed k (r ^ (m + a)) r X x₀ (s.val (m + a + 1))))
    have hpow : r ^ a • (r • (suspUccProj k (r ^ (m + a + 1)) X x₀ (s.val (m + a + 1))).1) =
        r ^ (a + 1) • (suspUccProj k (r ^ (m + (a + 1))) X x₀ (s.val (m + (a + 1)))).1 := by
      rw [← mul_nsmul', ← pow_succ]
      rfl
    exact (suspModHomotopyPowStep_iter_proj k r s a m).trans
      ((congrArg (r ^ a • ·) hstep).trans hpow)

/-- **Inverse-Limit Torsion Collapse on `MooreSuspGroup`** (`\label{thm:sct-msh-invlim}`):
when `Additive (π_{k+2}(X, x₀))` is finitely generated, `invLimitSuspUccIncl k r X x₀` is
bijective. -/
theorem bijective_invLimitSuspUccIncl (k r : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (hfg : AddGroup.FG (Additive (π_ (k + 2) X x₀))) :
    Function.Bijective (invLimitSuspUccIncl k r X x₀) := by
  refine ⟨fun s t hst ↦ SeqInvLimit.ext <| funext fun m ↦
      injective_suspUccIncl k (r ^ m) X x₀ (congrFun (congrArg SeqInvLimit.val hst) m), fun s ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_uniform_pow_torsion_exponent hfg r
  have hproj0 (m : ℕ) : suspUccProj k (r ^ m) X x₀ (s.val m) = 0 := by
    apply Subtype.ext
    rw [suspModHomotopyPowStep_iter_proj k r s a m]
    exact ha _ ⟨m + a,
      mem_nsmulTorsion_iff.1 (suspUccProj k (r ^ (m + a)) X x₀ (s.val (m + a))).2⟩
  have hmem (m : ℕ) : ∃ q, suspUccIncl k (r ^ m) X x₀ q = s.val m := by
    have hr : s.val m ∈ (suspUccIncl k (r ^ m) X x₀).range := by
      rw [← ker_suspUccProj_eq_range_suspUccIncl]
      exact hproj0 m
    exact AddMonoidHom.mem_range.1 hr
  refine ⟨{
    val := fun m ↦ (hmem m).choose
    compat := fun m ↦ injective_suspUccIncl k (r ^ m) X x₀ <|
      (suspModHomotopyRed_comp_suspUccIncl k (r ^ m) r X x₀ (hmem (m + 1)).choose).symm.trans <|
        (congrArg (suspModHomotopyRed k (r ^ m) r X x₀) (hmem (m + 1)).choose_spec).trans
          ((s.compat m).trans (hmem m).choose_spec.symm) },
    SeqInvLimit.ext (funext fun m ↦ (hmem m).choose_spec)⟩

end SuspensionModHomotopy

/-! ### 2. Exposed General-Coefficient Mod-`d` Hurewicz Homomorphism -/

section GeneralCoefficientHurewicz

/-- Fundamental class in `H_{k+3}(MooreSusp k d; M)` characterized by mapping to
`sphereFundClassGenCoeff M q (k + 2)` under `mooreSuspPinchSphere k d`
(`\label{def:sct-msh-hurewicz}`). -/
@[expose] def mooreSuspFundClassCoeff (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M)
    (k d : ℕ) (hdM : (d : ℤ) • 𝟙 M = 0) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).obj M).obj (TopCat.of (MooreSusp k d)) :=
  have _ := isIso_singularHomology_mooreSuspPinchSphere M k d hdM
  (inv (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).obj M).map
      (TopCat.ofHom (mooreSuspPinchSphere k d)))).hom
    (sphereFundClassGenCoeff M q (k + 2))

@[simp]
theorem mooreSuspPinchSphere_mooreSuspFundClassCoeff (M : ModuleCat.{0} ℤ)
    (q : ModuleCat.of ℤ ℤ ⟶ M) (k d : ℕ) (hdM : (d : ℤ) • 𝟙 M = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).obj M).map
        (TopCat.ofHom (mooreSuspPinchSphere k d))).hom
      (mooreSuspFundClassCoeff M q k d hdM) =
      sphereFundClassGenCoeff M q (k + 2) := by
  have _ := isIso_singularHomology_mooreSuspPinchSphere M k d hdM
  change (inv ((singH M (k + 3)).map (TopCat.ofHom (mooreSuspPinchSphere k d))) ≫
    (singH M (k + 3)).map (TopCat.ofHom (mooreSuspPinchSphere k d))).hom _ = _
  rw [IsIso.inv_hom_id]
  rfl

theorem reducedSuspensionMooreConeHomeo_mooreSuspFundClassCoeff (M : ModuleCat.{0} ℤ)
    (q : ModuleCat.of ℤ ℤ ⟶ M) (k d : ℕ) (hdM : (d : ℤ) • 𝟙 M = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).obj M).map
        (TopCat.ofHom ⟨reducedSuspensionMooreConeHomeo k d,
          (reducedSuspensionMooreConeHomeo k d).continuous⟩)).hom
      (mooreSuspFundClassCoeff M q k d hdM) =
      mooreFundClassGenCoeff M q (k + 1) d hdM := by
  have _ := isIso_singularHomology_moorePinchSphereMapGen M (k + 1) d hdM
  let fP := (singH M (k + 3)).map (TopCat.ofHom (moorePinchSphereMapGen (k + 1) d))
  apply (ModuleCat.mono_iff_injective fP).1 inferInstance
  change fP.hom _ = fP.hom _
  rw [moorePinchSphereMapGen_mooreFundClassGenCoeff]
  have hcomp : ((singH M (k + 3)).map
      (TopCat.ofHom (toCMap (reducedSuspensionMooreConeHomeo k d))) ≫ fP).hom
      (mooreSuspFundClassCoeff M q k d hdM) = sphereFundClassGenCoeff M q (k + 2) := by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp]
    exact mooreSuspPinchSphere_mooreSuspFundClassCoeff M q k d hdM
  exact hcomp

theorem suspConeRedMap_mooreSuspFundClassCoeff (M' M : ModuleCat.{0} ℤ)
    (q' : ModuleCat.of ℤ ℤ ⟶ M') (q : ModuleCat.of ℤ ℤ ⟶ M) (ρ : M' ⟶ M) (hρ : q' ≫ ρ = q)
    (k d e : ℕ) (hdeM' : ((d * e : ℕ) : ℤ) • 𝟙 M' = 0) (hdM : (d : ℤ) • 𝟙 M = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).map ρ).app
        (TopCat.of (MooreSusp k (d * e)))).hom
      (mooreSuspFundClassCoeff M' q' k (d * e) hdeM') =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).obj M).map
        (TopCat.ofHom (ReducedSuspension.map (coneRedMap k d e)
          (coneRedMap_basepoint k d e)))).hom
        (mooreSuspFundClassCoeff M q k d hdM) := by
  have _ := isIso_singularHomology_mooreSuspPinchSphere M k (d * e)
    (by rw [Nat.cast_mul, mul_comm, mul_smul, hdM, smul_zero])
  let fP := (singH M (k + 3)).map (TopCat.ofHom (mooreSuspPinchSphere k (d * e)))
  apply (ModuleCat.mono_iff_injective fP).1 inferInstance
  have hLHS : fP.hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).map ρ).app
      (TopCat.of (MooreSusp k (d * e)))).hom (mooreSuspFundClassCoeff M' q' k (d * e) hdeM')) =
      sphereFundClassGenCoeff M q (k + 2) := by
    have hnat := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).map ρ).naturality
      (TopCat.ofHom (mooreSuspPinchSphere k (d * e)))
    have h1 := congrArg (fun ψ ↦ ψ.hom (mooreSuspFundClassCoeff M' q' k (d * e) hdeM')) hnat.symm
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    refine h1.trans ?_
    change (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).map ρ).app _).hom
      (((singH M' (k + 3)).map (TopCat.ofHom (mooreSuspPinchSphere k (d * e)))).hom
        (mooreSuspFundClassCoeff M' q' k (d * e) hdeM')) = _
    rw [mooreSuspPinchSphere_mooreSuspFundClassCoeff]
    have hcomp : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).map q').app
        (TopCat.of (MooreSphere (k + 3))) ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).map ρ).app
          (TopCat.of (MooreSphere (k + 3))) =
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).map q).app
          (TopCat.of (MooreSphere (k + 3))) := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, hρ]
    exact congrArg (fun ψ ↦ ψ.hom ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ)
      (sphereGenLoop (k + 3))).hom 1)) hcomp
  have hRHS : fP.hom (((singH M (k + 3)).map (TopCat.ofHom
      (ReducedSuspension.map (coneRedMap k d e) (coneRedMap_basepoint k d e)))).hom
      (mooreSuspFundClassCoeff M q k d hdM)) = sphereFundClassGenCoeff M q (k + 2) := by
    change ((singH M (k + 3)).map (TopCat.ofHom
        (ReducedSuspension.map (coneRedMap k d e) (coneRedMap_basepoint k d e))) ≫ fP).hom
      (mooreSuspFundClassCoeff M q k d hdM) = _
    rw [← Functor.map_comp, ← TopCat.ofHom_comp, mooreSuspPinchSphere_comp_suspConeRedMap]
    exact mooreSuspPinchSphere_mooreSuspFundClassCoeff M q k d hdM
  exact hLHS.trans hRHS.symm

/-- Degree-2 mod-`d` Hurewicz evaluation on `[MooreCone 0 d, X]_*`
(`\label{def:sct-msh-hurewicz}`). -/
def mooreCone0Hurewicz (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M) (d : ℕ)
    (hdM : (d : ℤ) • 𝟙 M = 0) (X : Type) [TopologicalSpace X] (x₀ : X) :
    PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) X x₀ →
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj M).obj (TopCat.of X) :=
  Quotient.lift (s := pointedHomotopySetoid (mooreConeBase 0 d) x₀)
    (fun f : BasedMap (MooreCone 0 d) X (mooreConeBase 0 d) x₀ ↦
      ((singH M 2).map (TopCat.ofHom f.1)).hom (mooreFundClassGenCoeff M q 0 d hdM))
    fun f₁ f₂ h ↦ by
      obtain ⟨H⟩ := pointedHomotopySetoid_iff.1 h
      have hH := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom f₁.1) (g := TopCat.ofHom f₂.1)
        { toFun := H, continuous_toFun := H.continuous, map_zero_left := H.apply_zero,
          map_one_left := H.apply_one } M 2
      exact congrArg (fun ψ ↦ ψ.hom (mooreFundClassGenCoeff M q 0 d hdM)) hH

@[simp]
theorem mooreCone0Hurewicz_mk (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M) (d : ℕ)
    (hdM : (d : ℤ) • 𝟙 M = 0) {X : Type} [TopologicalSpace X] {x₀ : X}
    (f : BasedMap (MooreCone 0 d) X (mooreConeBase 0 d) x₀) :
    mooreCone0Hurewicz M q d hdM X x₀ (PointedHomotopySet.mk f) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj M).map (TopCat.ofHom f.1)).hom
        (mooreFundClassGenCoeff M q 0 d hdM) := by
  rw [mooreCone0Hurewicz, PointedHomotopySet.mk_def]
  rfl

theorem mooreCone0Hurewicz_natural (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M) (d : ℕ)
    (hdM : (d : ℤ) • 𝟙 M = 0) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (g : C(X, Y)) (hg : g x₀ = y₀)
    (β : PointedHomotopySet (MooreCone 0 d) (mooreConeBase 0 d) X x₀) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj M).map (TopCat.ofHom g)).hom
        (mooreCone0Hurewicz M q d hdM X x₀ β) =
      mooreCone0Hurewicz M q d hdM Y y₀ (PointedHomotopySet.mapRight g hg β) := by
  induction β with | hmk f =>
  rw [PointedHomotopySet.mapRight_mk, mooreCone0Hurewicz_mk, mooreCone0Hurewicz_mk]
  have hf : (BasedMap.map g hg f).1 = g.comp f.1 := ContinuousMap.ext (BasedMap.map_apply g hg f)
  rw [hf, TopCat.ofHom_comp, Functor.map_comp]
  rfl

private def mooreSuspHurewiczFun (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M) (k d : ℕ)
    (hdM : (d : ℤ) • 𝟙 M = 0) (X : Type) [TopologicalSpace X] (x₀ : X) :
    PointedHomotopySet (MooreSusp k d) (mooreSuspBase k d) X x₀ →
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).obj M).obj (TopCat.of X) :=
  Quotient.lift (s := pointedHomotopySetoid (mooreSuspBase k d) x₀)
    (fun f : BasedMap (MooreSusp k d) X (mooreSuspBase k d) x₀ ↦
      ((singH M (k + 3)).map (TopCat.ofHom f.1)).hom (mooreSuspFundClassCoeff M q k d hdM))
    fun f₁ f₂ h ↦ by
      obtain ⟨H⟩ := pointedHomotopySetoid_iff.1 h
      have hH := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom f₁.1) (g := TopCat.ofHom f₂.1)
        { toFun := H, continuous_toFun := H.continuous, map_zero_left := H.apply_zero,
          map_one_left := H.apply_one } M (k + 3)
      exact congrArg (fun ψ ↦ ψ.hom (mooreSuspFundClassCoeff M q k d hdM)) hH

private lemma mooreSuspHurewiczFun_mk (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M) (k d : ℕ)
    (hdM : (d : ℤ) • 𝟙 M = 0) {X : Type} [TopologicalSpace X] {x₀ : X}
    (Φ : BasedMap (MooreSusp k d) X (mooreSuspBase k d) x₀) :
    mooreSuspHurewiczFun M q k d hdM X x₀ (PointedHomotopySet.mk Φ) =
      ((singH M (k + 3)).map (TopCat.ofHom Φ.1)).hom (mooreSuspFundClassCoeff M q k d hdM) := by
  rw [mooreSuspHurewiczFun, PointedHomotopySet.mk_def]
  rfl

/-- **Exposed General-Coefficient Mod-`d` Hurewicz Homomorphism**
(`MooreSuspGroup k d X x₀ →+ H_{k+3}(X; M)`, `\label{thm:sct-msh-hurewicz}`): additivity
follows directly from `ConeCofibration.reducedSusp_wedgeMul_homology`. -/
def mooreSuspHurewiczHom (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M) (k d : ℕ)
    (hdM : (d : ℤ) • 𝟙 M = 0) (X : Type) [TopologicalSpace X] (x₀ : X) :
    MooreSuspGroup k d X x₀ →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).obj M).obj (TopCat.of X) where
  toFun a := mooreSuspHurewiczFun M q k d hdM X x₀ a.toMul
  map_zero' := by
    rw [toMul_zero, PointedHomotopySet.one_reducedSuspension_def, PointedHomotopySet.const_def,
      mooreSuspHurewiczFun_mk]
    have hconst : (singH M (k + 3)).map
        (TopCat.ofHom (ContinuousMap.const (MooreSusp k d) x₀)) = 0 := by
      let e := reducedSingularHomologySuccIso M (k + 2)
      have hnat := e.hom.naturality (TopCat.ofHom (ContinuousMap.const (MooreSusp k d) x₀))
      have hred0 : (reducedSingularHomologyFunctor M (k + 3)).map
          (TopCat.ofHom (ContinuousMap.const (MooreSusp k d) x₀)) = 0 := by
        have hc : TopCat.ofHom (ContinuousMap.const (MooreSusp k d) x₀) =
            TopCat.ofHom (ContinuousMap.const (MooreSusp k d) PUnit.unit) ≫
              TopCat.ofHom (ContinuousMap.const PUnit x₀) := rfl
        have hz : (reducedSingularHomologyFunctor M (k + 3)).map
            (TopCat.ofHom (ContinuousMap.const (MooreSusp k d) PUnit.unit)) = 0 :=
          (isZero_reducedSingularHomologyFunctor_of_contractibleSpace M
            (TopCat.of PUnit) (k + 3)).eq_of_tgt _ 0
        rw [hc, Functor.map_comp, hz, Limits.zero_comp]
      rw [← cancel_epi (e.hom.app (TopCat.of (MooreSusp k d))), Limits.comp_zero, ← hnat, hred0,
        Limits.zero_comp]
    rw [hconst]
    rfl
  map_add' a b := by
    induction a using Additive.rec with | ofMul a =>
    induction b using Additive.rec with | ofMul b =>
    induction a with | hmk Φ₁ =>
    induction b with | hmk Φ₂ =>
    rw [toMul_add, toMul_ofMul, toMul_ofMul, PointedHomotopySet.mk_mul_mk_reducedSuspension,
      mooreSuspHurewiczFun_mk, mooreSuspHurewiczFun_mk, mooreSuspHurewiczFun_mk]
    have hadd := reducedSusp_wedgeMul_homology
      (hasHomotopyExtensionProperty_mooreCone_basepoint k d) M (k + 2) Φ₁ Φ₂
    exact congrArg (fun ψ ↦ ψ.hom (mooreSuspFundClassCoeff M q k d hdM)) hadd

@[simp]
theorem mooreSuspHurewiczHom_apply_mk (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M) (k d : ℕ)
    (hdM : (d : ℤ) • 𝟙 M = 0) {X : Type} [TopologicalSpace X] {x₀ : X}
    (Φ : BasedMap (MooreSusp k d) X (mooreSuspBase k d) x₀) :
    mooreSuspHurewiczHom M q k d hdM X x₀ (Additive.ofMul (PointedHomotopySet.mk Φ)) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).obj M).map (TopCat.ofHom Φ.1)).hom
        (mooreSuspFundClassCoeff M q k d hdM) :=
  mooreSuspHurewiczFun_mk M q k d hdM Φ

theorem mooreSuspHurewiczHom_natural (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M) (k d : ℕ)
    (hdM : (d : ℤ) • 𝟙 M = 0) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (g : C(X, Y)) (hg : g x₀ = y₀) (a : MooreSuspGroup k d X x₀) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).obj M).map (TopCat.ofHom g)).hom
        (mooreSuspHurewiczHom M q k d hdM X x₀ a) =
      mooreSuspHurewiczHom M q k d hdM Y y₀ (mooreSuspMap k d g hg a) := by
  induction a using Additive.rec with | ofMul a =>
  induction a with | hmk Φ =>
  rw [mooreSuspMap_apply_mk, mooreSuspHurewiczHom_apply_mk, mooreSuspHurewiczHom_apply_mk,
    TopCat.ofHom_comp, Functor.map_comp]
  rfl

theorem mooreSuspHurewiczHom_coeffRed (M' M : ModuleCat.{0} ℤ)
    (q' : ModuleCat.of ℤ ℤ ⟶ M') (q : ModuleCat.of ℤ ℤ ⟶ M) (ρ : M' ⟶ M) (hρ : q' ≫ ρ = q)
    (k d e : ℕ) (hdeM' : ((d * e : ℕ) : ℤ) • 𝟙 M' = 0) (hdM : (d : ℤ) • 𝟙 M = 0)
    (X : Type) [TopologicalSpace X] (x₀ : X) (a : MooreSuspGroup k (d * e) X x₀) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).map ρ).app (TopCat.of X)).hom
        (mooreSuspHurewiczHom M' q' k (d * e) hdeM' X x₀ a) =
      mooreSuspHurewiczHom M q k d hdM X x₀ (suspModHomotopyRed k d e X x₀ a) := by
  induction a using Additive.rec with | ofMul a =>
  induction a with | hmk Φ =>
  rw [mooreSuspHurewiczHom_apply_mk]
  have hred : suspModHomotopyRed k d e X x₀ (Additive.ofMul (PointedHomotopySet.mk Φ)) =
      Additive.ofMul (PointedHomotopySet.mk
        ⟨Φ.1.comp (ReducedSuspension.map (coneRedMap k d e) (coneRedMap_basepoint k d e)),
          (ContinuousMap.comp_apply _ _ _).trans
            ((congrArg Φ.1 (ReducedSuspension.map_basepoint _ _)).trans Φ.2)⟩) := by
    apply Additive.toMul.injective
    simp only [suspModHomotopyRed, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
      PointedHomotopySet.suspensionMapLeftHom_apply, PointedHomotopySet.mapLeft_mk]
  rw [hred, mooreSuspHurewiczHom_apply_mk]
  have hnat := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).map ρ).naturality
    (TopCat.ofHom Φ.1)
  have h1 := congrArg (fun ψ ↦ ψ.hom (mooreSuspFundClassCoeff M' q' k (d * e) hdeM')) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  refine h1.trans ?_
  rw [suspConeRedMap_mooreSuspFundClassCoeff M' M q' q ρ hρ k d e hdeM' hdM, TopCat.ofHom_comp,
    Functor.map_comp]
  rfl

/-- **Exact `+1` Sign Hurewicz Compatibility on `suspUccIncl`** (`\label{thm:sct-msh-hurewicz}`):
on the image of `π_{k+3}(X, x₀) / d`, `mooreSuspHurewiczHom` coincides with coefficient reduction
`q_*` of the integral Hurewicz homomorphism with exact `+1` sign. -/
theorem mooreSuspHurewiczHom_suspUccIncl (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M)
    (k d : ℕ) (hdM : (d : ℤ) • 𝟙 M = 0) {X : Type} [TopologicalSpace X] {x₀ : X}
    (p : Ω^ (Fin (k + 3)) X x₀) :
    mooreSuspHurewiczHom M q k d hdM X x₀
        (suspUccIncl k d X x₀ (modQuotMk d _ (Additive.ofMul (⟦p⟧ : π_ (k + 3) X x₀)))) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).map q).app (TopCat.of X)).hom
        ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1) := by
  have hmk : suspUccIncl k d X x₀ (modQuotMk d _ (Additive.ofMul (⟦p⟧ : π_ (k + 3) X x₀))) =
      Additive.ofMul (PointedHomotopySet.mk (suspPinchBasedMap k d p)) :=
    (suspUccIncl_apply_mk k d (Additive.ofMul (piMk p))).trans
      (congrArg Additive.ofMul (suspPinch_eq_mapLeft k d p))
  rw [hmk, mooreSuspHurewiczHom_apply_mk]
  have hf : (suspPinchBasedMap k d p).1 = (GenLoop.toSphere p).comp (mooreSuspPinchSphere k d) :=
    rfl
  rw [hf, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    mooreSuspPinchSphere_mooreSuspFundClassCoeff]
  have hnat := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 3)).map q).naturality
    (TopCat.ofHom (GenLoop.toSphere p))
  have h1 := congrArg (fun ψ ↦ ψ.hom ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ)
      (sphereGenLoop (k + 3))).hom 1)) hnat.symm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  refine h1.trans ?_
  rw [GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp (ModuleCat.of ℤ ℤ) p]
  rfl

end GeneralCoefficientHurewicz

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSuspHomotopy
