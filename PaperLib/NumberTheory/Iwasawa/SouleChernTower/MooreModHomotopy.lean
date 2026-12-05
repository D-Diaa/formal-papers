/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
public import PaperLib.AlgebraicTopology.Homotopy.EMProductSpace
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashComm
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

import Mathlib.RingTheory.Noetherian.Basic
import PaperLib.AlgebraicTopology.Homotopy.Basic
import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Exactness
import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt

/-!
# Mod-`d` Homotopy Groups via Moore Spaces, Universal Coefficients, and Inverse-Limit Collapse

Constructs mod-`d` homotopy groups `π_n(X, x₀; ℤ/d)` (`n = k + 3 ≥ 3`) via Moore spaces
`mooreSpace n d = S^{n-1} ∪_d D^n`, proves their universal coefficient short exact sequence,
constructs mod-`r^m` reduction homomorphisms, and proves inverse-limit torsion collapse under
`AddGroup.FG (Additive (π_{n-1}(X, x₀)))`:

1. `ModHomotopyGroup n d X x₀ := [mooreSpace n d, X]_*`, with `AddGroup` (`n = k + 3 ≥ 3`) from
   the suspension co-H-space `Σ C_*(sphereDegreeMap k d)`, upgraded without diamonds to
   `AddCommGroup` for odd `d` (`n ≥ 3`) and arbitrary `d` (`n ≥ 4`), and functoriality `map`.
2. Natural universal coefficient short exact sequence
   `0 → π_{k+3}(X, x₀) / d • π_{k+3}(X, x₀) →+ ModHomotopyGroup (k + 3) d X x₀ →+`
   `(π_{k+2}(X, x₀))[d] →+ 0` from the Puppe cofiber sequence, with reduction maps `modHomotopyRed`
   and `modHomotopyPowStep`.
3. Inverse-limit torsion collapse: under `AddGroup.FG (Additive (π_{k+2}(X, x₀)))`, every
   `r`-primary torsion element has uniform finite exponent `r^a`, inducing a canonical isomorphism
   `SeqInvLimit (π_{k+3}(X) / r^m) ≃+ SeqInvLimit (ModHomotopyGroup (k + 3) (r ^ m) X x₀)`.
4. Ground witnesses (`ModHomotopyGroup 3 3 S^3 ≃+ ZMod 3`, nontrivial `S^3` mod-`3^m` inverse limit,
   `K(ZMod 3, 2)`) and sharpness counterexample dropping `AddGroup.FG` on `K(ℚ / ℤ, 2)`.

## References

- J. A. Neisendorfer, *Algebraic Methods in Unstable Homotopy Theory*, Cambridge Univ. Press, 2010.
- C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251–295.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §4.1–4.2.
-/

public noncomputable section

open Metric Set Topology Topology.Homotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashComm
open scoped unitInterval Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreModHomotopy

/-! ### 1. Mod-`d` Homotopy Groups, Co-H-Space Group Structure, and Functoriality -/

private def pointedHomotopyEquivOfHomeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ : A} {b₀ : B} (e : A ≃ₜ B) (he : e a₀ = b₀) :
    TauCeti.PointedHomotopyEquiv A a₀ B b₀ where
  toFun := ⟨e, e.continuous⟩
  invFun := ⟨e.symm, e.symm.continuous⟩
  map_basepoint_toFun := he
  map_basepoint_invFun := e.symm_apply_eq.2 he.symm
  left_inv := (ContinuousMap.ext fun a ↦ e.symm_apply_apply a :
    (⟨e.symm, e.symm.continuous⟩ : C(B, A)).comp ⟨e, e.continuous⟩ = ContinuousMap.id A) ▸
      ContinuousMap.HomotopicRel.refl _
  right_inv := (ContinuousMap.ext fun b ↦ e.apply_symm_apply b :
    (⟨e, e.continuous⟩ : C(A, B)).comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id B) ▸
      ContinuousMap.HomotopicRel.refl _

private lemma mapLeft_congr {V W X : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [TopologicalSpace X] {v₀ : V} {w₀ : W} {x₀ : X} {f g : C(V, W)}
    (hf : f v₀ = w₀) (hg : g v₀ = w₀) (h : f = g) (u : TauCeti.PointedHomotopySet W w₀ X x₀) :
    TauCeti.PointedHomotopySet.mapLeft f hf u = TauCeti.PointedHomotopySet.mapLeft g hg u := by
  subst h; rfl

private abbrev MC (k d : ℕ) : Type :=
  TauCeti.ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)

private abbrev mcBase (k d : ℕ) : MC k d :=
  TauCeti.ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)

private abbrev SMC (k d : ℕ) : Type := TauCeti.ReducedSuspension (MC k d) (mcBase k d)

private abbrev smcBase (k d : ℕ) : SMC k d := TauCeti.ReducedSuspension.basepoint (mcBase k d)

private abbrev mcPinch (k d : ℕ) :=
  TauCeti.ReducedMappingCone.pinch (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)

private abbrev mcBaseIncl (k d : ℕ) :=
  TauCeti.ReducedMappingCone.mkBase (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)

private abbrev piMk {n : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}
    (p : Ω^ (Fin n) X x₀) : π_ n X x₀ := ⟦p⟧

/-- The mod-`d` homotopy group `π_n(X, x₀; ℤ/d)` defined as pointed homotopy classes of based maps
`(mooreSpace n d, mooreBasepoint n d) → (X, x₀)` (`\label{def:sct-mmh-mod-group}`). -/
def ModHomotopyGroup (n d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) : Type _ :=
  TauCeti.PointedHomotopySet (mooreSpace n d) (mooreBasepoint n d) X x₀

/-- Underlying pointed-homotopy-set identification for `ModHomotopyGroup n d X x₀`
(`\label{def:sct-mmh-mod-group}`). -/
def modHomotopyGroupEquiv (n d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    ModHomotopyGroup n d X x₀ ≃
      TauCeti.PointedHomotopySet (mooreSpace n d) (mooreBasepoint n d) X x₀ :=
  Equiv.refl _

private def mooreToConeEquiv (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    ModHomotopyGroup (k + 3) d X x₀ ≃
      TauCeti.PointedHomotopySet (MC (k + 1) d) (mcBase (k + 1) d) X x₀ :=
  (modHomotopyGroupEquiv (k + 3) d X x₀).trans
    ((mooreEquivReducedMappingCone (k + 3) d).pointedHomotopySetCongrLeft X x₀).symm

private lemma mooreToConeEquiv_apply (k d : ℕ) {X : Type*} [TopologicalSpace X] {x₀ : X}
    (x : ModHomotopyGroup (k + 3) d X x₀) :
    mooreToConeEquiv k d X x₀ x =
      ((mooreEquivReducedMappingCone (k + 3) d).pointedHomotopySetCongrLeft X x₀).symm
        (modHomotopyGroupEquiv (k + 3) d X x₀ x) := rfl

private def coneToSuspEquiv (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    TauCeti.PointedHomotopySet (MC (k + 1) d) (mcBase (k + 1) d) X x₀ ≃
      TauCeti.PointedHomotopySet (SMC k d) (smcBase k d) X x₀ :=
  (pointedHomotopyEquivOfHomeomorph (reducedSuspensionMooreConeHomeo k d)
    (reducedSuspensionMooreConeHomeo_basepoint k d)).pointedHomotopySetCongrLeft X x₀

/-- Underlying bijection from `ModHomotopyGroup (k + 3) d X x₀` to the additive suspension group
`Additive [Σ C_*(sphereDegreeMap k d), X]_*` (`\label{def:sct-mmh-mod-group}`). -/
def mooreToSuspEquiv (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    ModHomotopyGroup (k + 3) d X x₀ ≃
      Additive (TauCeti.PointedHomotopySet
        (TauCeti.ReducedSuspension
          (TauCeti.ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
          (TauCeti.ReducedMappingCone.basepoint (sphereDegreeMap k d)
            (sphereDegreeMap_northPole k d)))
        (TauCeti.ReducedSuspension.basepoint
          (TauCeti.ReducedMappingCone.basepoint (sphereDegreeMap k d)
            (sphereDegreeMap_northPole k d))) X x₀) :=
  ((mooreToConeEquiv k d X x₀).trans (coneToSuspEquiv k d X x₀)).trans Additive.ofMul

/-- Canonical additive group structure on `ModHomotopyGroup (k + 3) d X x₀` (`n = k + 3 ≥ 3`)
induced by the suspension co-H-space structure on `Σ C_*(sphereDegreeMap k d)`
(`\label{def:sct-mmh-mod-group}`). -/
instance instAddGroup (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    AddGroup (ModHomotopyGroup (k + 3) d X x₀) :=
  let e := mooreToSuspEquiv k d X x₀
  let _ : Zero (ModHomotopyGroup (k + 3) d X x₀) := ⟨e.symm 0⟩
  let _ : Add (ModHomotopyGroup (k + 3) d X x₀) := ⟨fun x y ↦ e.symm (e x + e y)⟩
  let _ : Neg (ModHomotopyGroup (k + 3) d X x₀) := ⟨fun x ↦ e.symm (-e x)⟩
  let _ : Sub (ModHomotopyGroup (k + 3) d X x₀) := ⟨fun x y ↦ e.symm (e x - e y)⟩
  let _ : SMul ℕ (ModHomotopyGroup (k + 3) d X x₀) := ⟨fun n x ↦ e.symm (n • e x)⟩
  let _ : SMul ℤ (ModHomotopyGroup (k + 3) d X x₀) := ⟨fun n x ↦ e.symm (n • e x)⟩
  Function.Injective.addGroup e e.injective
    (e.apply_symm_apply 0) (fun _ _ ↦ e.apply_symm_apply _) (fun _ ↦ e.apply_symm_apply _)
    (fun _ _ ↦ e.apply_symm_apply _) (fun _ _ ↦ e.apply_symm_apply _)
    (fun _ _ ↦ e.apply_symm_apply _)

private def mooreToSuspAddEquiv (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    ModHomotopyGroup (k + 3) d X x₀ ≃+
      Additive (TauCeti.PointedHomotopySet (SMC k d) (smcBase k d) X x₀) where
  toEquiv := mooreToSuspEquiv k d X x₀
  map_add' x y := Equiv.apply_symm_apply (mooreToSuspEquiv k d X x₀)
    (mooreToSuspEquiv k d X x₀ x + mooreToSuspEquiv k d X x₀ y)

private lemma mooreToSuspAddEquiv_apply (k d : ℕ) {X : Type*} [TopologicalSpace X] {x₀ : X}
    (x : ModHomotopyGroup (k + 3) d X x₀) :
    mooreToSuspAddEquiv k d X x₀ x =
      Additive.ofMul (coneToSuspEquiv k d X x₀ (mooreToConeEquiv k d X x₀ x)) := rfl

private lemma mooreToConeEquiv_zero (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    mooreToConeEquiv k d X x₀ 0 =
      TauCeti.PointedHomotopySet.const (MC (k + 1) d) (mcBase (k + 1) d) X x₀ := by
  apply (coneToSuspEquiv k d X x₀).injective
  have h1 : coneToSuspEquiv k d X x₀ (mooreToConeEquiv k d X x₀ 0) = 1 :=
    congrArg Additive.toMul (map_zero (mooreToSuspAddEquiv k d X x₀))
  rw [h1, TauCeti.PointedHomotopySet.one_reducedSuspension_def, coneToSuspEquiv,
    TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply,
    TauCeti.PointedHomotopySet.mapLeft_const]

private lemma mooreToConeEquiv_eq_const_iff (k d : ℕ) {X : Type*} [TopologicalSpace X] {x₀ : X}
    (x : ModHomotopyGroup (k + 3) d X x₀) :
    mooreToConeEquiv k d X x₀ x =
        TauCeti.PointedHomotopySet.const (MC (k + 1) d) (mcBase (k + 1) d) X x₀ ↔ x = 0 := by
  rw [← mooreToConeEquiv_zero k d X x₀, (mooreToConeEquiv k d X x₀).apply_eq_iff_eq]

/-- Commutativity of `ModHomotopyGroup (k + 4) d X x₀` (`n ≥ 4`) for every modulus `d` via
double-suspension Eckmann–Hilton (`\label{thm:sct-mmh-comm}`). -/
theorem add_comm_of_four_le (k d : ℕ) {X : Type*} [TopologicalSpace X] {x₀ : X}
    (a b : ModHomotopyGroup (k + 4) d X x₀) : a + b = b + a := by
  apply (mooreToSuspAddEquiv (k + 1) d X x₀).injective; rw [map_add, map_add]
  apply Additive.toMul.injective; rw [toMul_add, toMul_add]
  let eH := reducedSuspensionMooreConeHomeo k d
  let heH := reducedSuspensionMooreConeHomeo_basepoint k d
  let Φ := TauCeti.PointedHomotopySet.suspensionMapLeftHom (Z := X) (z₀ := x₀)
    ⟨eH, eH.continuous⟩ heH
  let Ψ := TauCeti.PointedHomotopySet.suspensionMapLeftHom (Z := X) (z₀ := x₀)
    ⟨eH.symm, eH.symm.continuous⟩ (eH.symm_apply_eq.2 heH.symm)
  have hinv (w : TauCeti.PointedHomotopySet (SMC (k + 1) d) (smcBase (k + 1) d) X x₀) :
      Ψ (Φ w) = w := by
    simp only [Φ, Ψ, TauCeti.PointedHomotopySet.suspensionMapLeftHom_apply,
      TauCeti.PointedHomotopySet.mapLeft_comp, TauCeti.ReducedSuspension.map_comp]
    have hbp : ((⟨eH, eH.continuous⟩ : C(_, _)).comp ⟨eH.symm, eH.symm.continuous⟩)
        (mcBase (k + 1) d) = mcBase (k + 1) d := eH.apply_symm_apply _
    have h2 : TauCeti.ReducedSuspension.map (x₀ := mcBase (k + 1) d) (y₀ := mcBase (k + 1) d)
        ((⟨eH, eH.continuous⟩ : C(_, _)).comp ⟨eH.symm, eH.symm.continuous⟩) hbp =
        ContinuousMap.id (SMC (k + 1) d) :=
      TauCeti.ReducedSuspension.hom_ext fun ⟨t, z⟩ ↦ by
        rw [TauCeti.ReducedSuspension.map_mk]
        exact congrArg (TauCeti.ReducedSuspension.mk _) (Prod.ext rfl (eH.apply_symm_apply z))
    exact (mapLeft_congr _ rfl h2 w).trans (TauCeti.PointedHomotopySet.mapLeft_id w)
  have hΦ_inj : Function.Injective Φ := fun u v huv ↦ by
    have hcomp := congrArg Ψ huv; rwa [hinv, hinv] at hcomp
  apply hΦ_inj; rw [map_mul, map_mul]
  exact TauCeti.PointedHomotopySet.mul_comm_doubleReducedSuspension _ _

/-- Commutativity of `ModHomotopyGroup (k + 3) d X x₀` (`n ≥ 3`) for every odd modulus `d`
(`\label{thm:sct-mmh-comm}`). -/
theorem add_comm_of_odd (k : ℕ) {d : ℕ} (hd : Odd d) {X : Type*} [TopologicalSpace X] {x₀ : X}
    (a b : ModHomotopyGroup (k + 3) d X x₀) : a + b = b + a := by
  cases k with
  | zero =>
    apply (mooreToSuspAddEquiv 0 d X x₀).injective; rw [map_add, map_add]
    apply Additive.toMul.injective; rw [toMul_add, toMul_add]
    exact mul_comm_reducedSuspension_mooreCone0 hd _ _
  | succ k' => exact add_comm_of_four_le k' d a b

/-- Abelian group structure on `ModHomotopyGroup (k + 3) d X x₀` for odd `d`, sharing `instAddGroup`
definitionally (`\label{thm:sct-mmh-comm}`). -/
instance instAddCommGroupOfOdd (k d : ℕ) [hd : Fact (Odd d)] (X : Type*) [TopologicalSpace X]
    (x₀ : X) : AddCommGroup (ModHomotopyGroup (k + 3) d X x₀) :=
  { instAddGroup k d X x₀ with add_comm := add_comm_of_odd k hd.out }

/-- Abelian group structure on `ModHomotopyGroup (k + 4) d X x₀` (`n ≥ 4`) for arbitrary `d`,
sharing `instAddGroup` definitionally (`\label{thm:sct-mmh-comm}`). -/
@[instance_reducible]
def addCommGroupOfFourLe (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    AddCommGroup (ModHomotopyGroup (k + 4) d X x₀) :=
  { instAddGroup (k + 1) d X x₀ with add_comm := add_comm_of_four_le k d }

private lemma mooreToConeEquiv_mapRight {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀)
    (z : ModHomotopyGroup (k + 3) d X x₀) :
    mooreToConeEquiv k d Y y₀ ((modHomotopyGroupEquiv (k + 3) d Y y₀).symm
      (TauCeti.PointedHomotopySet.mapRight g hg (modHomotopyGroupEquiv (k + 3) d X x₀ z))) =
      TauCeti.PointedHomotopySet.mapRight g hg (mooreToConeEquiv k d X x₀ z) := by
  rw [mooreToConeEquiv_apply, mooreToConeEquiv_apply, Equiv.apply_symm_apply,
    TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_symm_apply,
    TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_symm_apply,
    TauCeti.PointedHomotopySet.mapLeft_mapRight]

private lemma mooreToSusp_mapRight {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀)
    (z : ModHomotopyGroup (k + 3) d X x₀) :
    mooreToSuspAddEquiv k d Y y₀ ((modHomotopyGroupEquiv (k + 3) d Y y₀).symm
      (TauCeti.PointedHomotopySet.mapRight g hg (modHomotopyGroupEquiv (k + 3) d X x₀ z))) =
      Additive.ofMul (TauCeti.PointedHomotopySet.suspensionMapRightHom g hg
        (Additive.toMul (mooreToSuspAddEquiv k d X x₀ z))) := by
  rw [mooreToSuspAddEquiv_apply, mooreToSuspAddEquiv_apply, mooreToConeEquiv_mapRight,
    toMul_ofMul, coneToSuspEquiv, coneToSuspEquiv,
    TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply,
    TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply,
    TauCeti.PointedHomotopySet.mapLeft_mapRight,
    TauCeti.PointedHomotopySet.suspensionMapRightHom_apply]

/-- Covariant functoriality
`g_* : ModHomotopyGroup (k + 3) d X x₀ →+ ModHomotopyGroup (k + 3) d Y y₀` induced by a based
continuous map `g : C(X, Y)` (`\label{def:sct-mmh-mod-group}`). -/
def ModHomotopyGroup.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀) :
    ModHomotopyGroup (k + 3) d X x₀ →+ ModHomotopyGroup (k + 3) d Y y₀ where
  toFun x := (modHomotopyGroupEquiv (k + 3) d Y y₀).symm
    (TauCeti.PointedHomotopySet.mapRight g hg (modHomotopyGroupEquiv (k + 3) d X x₀ x))
  map_zero' := by
    apply (mooreToConeEquiv k d Y y₀).injective
    rw [mooreToConeEquiv_mapRight, mooreToConeEquiv_zero, mooreToConeEquiv_zero,
      TauCeti.PointedHomotopySet.mapRight_const]
  map_add' a b := by
    apply (mooreToSuspAddEquiv k d Y y₀).injective
    rw [(mooreToSuspAddEquiv k d Y y₀).map_add, mooreToSusp_mapRight, mooreToSusp_mapRight,
      mooreToSusp_mapRight, (mooreToSuspAddEquiv k d X x₀).map_add, toMul_add, map_mul, ofMul_mul]

@[simp]
theorem ModHomotopyGroup.map_id {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (a : ModHomotopyGroup (k + 3) d X x₀) :
    ModHomotopyGroup.map (y₀ := x₀) k d (ContinuousMap.id X) rfl a = a :=
  TauCeti.PointedHomotopySet.mapRight_id a

@[simp]
theorem ModHomotopyGroup.map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x₀ : X} {y₀ : Y} {z₀ : Z} (k d : ℕ) (h : C(Y, Z)) (hh : h y₀ = z₀)
    (g : C(X, Y)) (hg : g x₀ = y₀) (a : ModHomotopyGroup (k + 3) d X x₀) :
    ModHomotopyGroup.map k d h hh (ModHomotopyGroup.map k d g hg a) =
      ModHomotopyGroup.map k d (h.comp g)
        ((ContinuousMap.comp_apply h g x₀).trans ((congrArg h hg).trans hh)) a :=
  TauCeti.PointedHomotopySet.mapRight_comp h hh g hg a

/-! ### 2. Universal Coefficient Short Exact Sequence and Naturality -/

/-- The `d`-torsion subgroup `A[d] = {a ∈ A | d • a = 0}` of an abelian group `A`
(`\label{def:sct-mmh-ucc}`). -/
@[expose] def nsmulTorsion (d : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {a : A | d • a = 0}
  zero_mem' := smul_zero d
  add_mem' ha hb := by change d • (_ + _) = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' ha := by change d • (-_) = 0; rw [smul_neg, ha, neg_zero]

@[simp]
theorem mem_nsmulTorsion_iff {d : ℕ} {A : Type*} [AddCommGroup A] {a : A} :
    a ∈ nsmulTorsion d A ↔ d • a = 0 := Iff.rfl

private lemma sphereEquiv_one (k : ℕ) {X : Type*} [TopologicalSpace X] {x₀ : X} :
    HomotopyGroup.sphereEquiv (k + 1) X x₀ (1 : π_ (k + 1) X x₀) =
      TauCeti.PointedHomotopySet.const (sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
        (TauCeti.sphereNorthPole (k + 1)) X x₀ := by
  rw [HomotopyGroup.one_def, HomotopyGroup.sphereEquiv_mk,
    ← TauCeti.PointedHomotopySet.mk_def, TauCeti.PointedHomotopySet.const_def]
  congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro s
  simp [GenLoop.coe_sphereEquiv_apply, GenLoop.toSphere_const]

private lemma sphereEquiv_pow (k d : ℕ) {X : Type*} [TopologicalSpace X] {x₀ : X}
    (a : π_ (k + 1) X x₀) :
    HomotopyGroup.sphereEquiv (k + 1) X x₀ (a ^ d) =
      TauCeti.PointedHomotopySet.mapLeft (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)
        (HomotopyGroup.sphereEquiv (k + 1) X x₀ a) := by
  rw [← homotopyGroup_mapLeft_sphereDegreeMap k d a]
  exact Equiv.apply_symm_apply (HomotopyGroup.sphereEquiv (k + 1) X x₀) _

private def pinchLoopToSuspMap {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (p : Ω^ (Fin (k + 3)) X x₀) : TauCeti.BasedMap (SMC k d) X (smcBase k d) x₀ :=
  ⟨(GenLoop.toSphere p).comp
    (((⟨sphereSuspHomeo (k + 1), (sphereSuspHomeo (k + 1)).continuous⟩ : C(_, _)).comp
      (mcPinch (k + 1) d)).comp
      ⟨reducedSuspensionMooreConeHomeo k d, (reducedSuspensionMooreConeHomeo k d).continuous⟩), by
    change GenLoop.toSphere p (sphereSuspHomeo (k + 1)
      (mcPinch (k + 1) d (reducedSuspensionMooreConeHomeo k d (smcBase k d)))) = x₀
    rw [reducedSuspensionMooreConeHomeo_basepoint, TauCeti.ReducedMappingCone.pinch_basepoint,
      sphereSuspHomeo_basepoint, GenLoop.toSphere_sphereNorthPole]⟩

private lemma pinchLoopToSuspMap_mk_mkBase {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (p : Ω^ (Fin (k + 3)) X x₀) (τ : I) (y : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :
    (pinchLoopToSuspMap k d p).1 (TauCeti.ReducedSuspension.mk (mcBase k d)
      (τ, mcBaseIncl k d y)) = x₀ := by
  change GenLoop.toSphere p (sphereSuspHomeo (k + 1)
    (mcPinch (k + 1) d (reducedSuspensionMooreConeHomeo k d _))) = x₀
  rw [reducedSuspensionMooreConeHomeo_mk_mkBase, TauCeti.ReducedMappingCone.pinch_mkBase,
    sphereSuspHomeo_basepoint, GenLoop.toSphere_sphereNorthPole]

private lemma pinchLoopToSuspMap_mk_mkCyl {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (p : Ω^ (Fin (k + 3)) X x₀) (τ t : I) (z : I^(Fin (k + 1))) :
    (pinchLoopToSuspMap k d p).1 (TauCeti.ReducedSuspension.mk (mcBase k d)
      (τ, TauCeti.ReducedMappingCone.mkCyl (sphereDegreeMap k d)
        (sphereDegreeMap_northPole k d) (t, TauCeti.cubeToSphere (k + 1) z))) =
      p (Fin.snoc (α := fun _ ↦ I) (Fin.snoc (α := fun _ ↦ I) z τ) t) := by
  change GenLoop.toSphere p (sphereSuspHomeo (k + 1)
    (mcPinch (k + 1) d (reducedSuspensionMooreConeHomeo k d _))) = _
  rw [reducedSuspensionMooreConeHomeo_mk_mkCyl, sphereSuspHomeo_mk_cubeToSphere k,
    TauCeti.ReducedMappingCone.pinch_mkCyl, sphereSuspHomeo_mk_cubeToSphere (k + 1),
    GenLoop.toSphere_cubeToSphere]

private lemma pinchRaw_apply_mk {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (p : Ω^ (Fin (k + 3)) X x₀) :
    coneToSuspEquiv k d X x₀
      (TauCeti.PointedHomotopySet.mapLeft (mcPinch (k + 1) d)
        (TauCeti.ReducedMappingCone.pinch_basepoint _ _)
        ((sphereSuspMulEquivPi (k + 1) X x₀).symm (piMk p))) =
      TauCeti.PointedHomotopySet.mk (pinchLoopToSuspMap k d p) := by
  let α : TauCeti.BasedMap (TauCeti.ReducedSuspension
      (sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1) (TauCeti.sphereNorthPole (k + 2))) X
      (TauCeti.ReducedSuspension.basepoint (TauCeti.sphereNorthPole (k + 2))) x₀ :=
    ⟨(GenLoop.toSphere p).comp ⟨sphereSuspHomeo (k + 1), (sphereSuspHomeo (k + 1)).continuous⟩, by
      change GenLoop.toSphere p (sphereSuspHomeo (k + 1) _) = x₀
      rw [sphereSuspHomeo_basepoint, GenLoop.toSphere_sphereNorthPole]⟩
  have hα : (sphereSuspMulEquivPi (k + 1) X x₀).symm (piMk p) =
      TauCeti.PointedHomotopySet.mk α := by
    apply (sphereSuspMulEquivPi (k + 1) X x₀).injective; rw [MulEquiv.apply_symm_apply]
    apply (HomotopyGroup.sphereEquiv (k + 3) X x₀).injective
    rw [piMk, HomotopyGroup.sphereEquiv_mk, ← TauCeti.PointedHomotopySet.mk_def,
      sphereEquiv_sphereSuspMulEquivPi, TauCeti.PointedHomotopySet.mapLeft_mk]
    congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro s
    simp [α, GenLoop.coe_sphereEquiv_apply]
  rw [hα, coneToSuspEquiv, TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply,
    TauCeti.PointedHomotopySet.mapLeft_mk, TauCeti.PointedHomotopySet.mapLeft_mk]
  rfl

private def uccInclRaw (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    Additive (π_ (k + 3) X x₀) →+ ModHomotopyGroup (k + 3) d X x₀ where
  toFun a := (mooreToConeEquiv k d X x₀).symm <|
    TauCeti.PointedHomotopySet.mapLeft (mcPinch (k + 1) d)
      (TauCeti.ReducedMappingCone.pinch_basepoint _ _)
      ((sphereSuspMulEquivPi (k + 1) X x₀).symm a.toMul)
  map_zero' := by
    apply (mooreToConeEquiv k d X x₀).injective
    rw [Equiv.apply_symm_apply, mooreToConeEquiv_zero, toMul_zero, map_one,
      TauCeti.PointedHomotopySet.one_reducedSuspension_def,
      TauCeti.PointedHomotopySet.mapLeft_const]
  map_add' a b := by
    induction a using Additive.rec with | ofMul a =>
    induction b using Additive.rec with | ofMul b =>
    obtain ⟨p, rfl⟩ : ∃ p : Ω^ (Fin (k + 3)) X x₀, piMk p = a := Quotient.exists_rep a
    obtain ⟨q, rfl⟩ : ∃ q : Ω^ (Fin (k + 3)) X x₀, piMk q = b := Quotient.exists_rep b
    apply (mooreToSuspAddEquiv k d X x₀).injective
    rw [(mooreToSuspAddEquiv k d X x₀).map_add]
    apply Additive.toMul.injective
    have hval (r : Ω^ (Fin (k + 3)) X x₀) :
        Additive.toMul (mooreToSuspAddEquiv k d X x₀ ((mooreToConeEquiv k d X x₀).symm <|
          TauCeti.PointedHomotopySet.mapLeft (mcPinch (k + 1) d)
            (TauCeti.ReducedMappingCone.pinch_basepoint _ _)
            ((sphereSuspMulEquivPi (k + 1) X x₀).symm (piMk r)))) =
          TauCeti.PointedHomotopySet.mk (pinchLoopToSuspMap k d r) := by
      rw [mooreToSuspAddEquiv_apply, toMul_ofMul, Equiv.apply_symm_apply]
      exact pinchRaw_apply_mk k d r
    have hsum : piMk p * piMk q = piMk (GenLoop.transAt (Fin.last (k + 1)).castSucc p q) := by
      rw [piMk, piMk, piMk, ← HomotopyGroup.mul_spec]
      exact @mul_comm (π_ (k + 3) X x₀) _ ⟦p⟧ ⟦q⟧
    rw [toMul_add, toMul_add, toMul_ofMul, toMul_ofMul, hsum, hval, hval, hval,
      TauCeti.PointedHomotopySet.mk_mul_mk_reducedSuspension]
    congr 1; apply Subtype.ext
    refine TauCeti.ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ ?_
    induction c using TauCeti.ReducedMappingCone.ind with
    | base y =>
      rw [pinchLoopToSuspMap_mk_mkBase, TauCeti.ReducedSuspension.wedgeMul_def,
        ContinuousMap.comp_apply]
      by_cases hτ : (τ : ℝ) ≤ 1 / 2
      · rw [TauCeti.ReducedSuspension.comul_mk_of_le hτ, TauCeti.WedgeSum.lift_incl,
          pinchLoopToSuspMap_mk_mkBase]
      · rw [TauCeti.ReducedSuspension.comul_mk_of_not_le hτ, TauCeti.WedgeSum.lift_incl,
          pinchLoopToSuspMap_mk_mkBase]
    | cyl r =>
      rcases r with ⟨t, s⟩
      obtain ⟨z, rfl⟩ := TauCeti.cubeToSphere_surjective (k + 1) s
      rw [pinchLoopToSuspMap_mk_mkCyl, TauCeti.ReducedSuspension.wedgeMul_def,
        ContinuousMap.comp_apply]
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
        rw [TauCeti.ReducedSuspension.comul_mk_of_le hτ, TauCeti.WedgeSum.lift_incl,
          pinchLoopToSuspMap_mk_mkCyl,
          GenLoop.transAt_apply_of_le (Fin.last (k + 1)).castSucc p q hτw
            (a := unitInterval.firstHalf τ)
            (by rw [hw_idx, unitInterval.coe_firstHalf_of_le_half hτ]), hw_upd]
        congr 1; refine congrArg (fun v ↦ Fin.snoc (α := fun _ ↦ I) v t)
          (congrArg (Fin.snoc (α := fun _ ↦ I) z) (Subtype.ext ?_))
        rw [unitInterval.coe_firstHalf_of_le_half hτ, Set.coe_projIcc,
          min_eq_right (by linarith), max_eq_right (by linarith [τ.2.1])]
      · have hτ' : 1 / 2 < (τ : ℝ) := not_le.1 hτ
        have hτw' : 1 / 2 < (w (Fin.last (k + 1)).castSucc : ℝ) := by simpa [hw_idx] using hτ'
        rw [TauCeti.ReducedSuspension.comul_mk_of_not_le hτ, TauCeti.WedgeSum.lift_incl,
          pinchLoopToSuspMap_mk_mkCyl,
          GenLoop.transAt_apply_of_lt (Fin.last (k + 1)).castSucc p q hτw'
            (a := unitInterval.secondHalf τ)
            (by rw [hw_idx, unitInterval.coe_secondHalf_of_ge_half hτ'.le]), hw_upd]
        congr 1; refine congrArg (fun v ↦ Fin.snoc (α := fun _ ↦ I) v t)
          (congrArg (Fin.snoc (α := fun _ ↦ I) z) (Subtype.ext ?_))
        rw [unitInterval.coe_secondHalf_of_ge_half hτ'.le, Set.coe_projIcc,
          min_eq_right (by linarith [τ.2.2]), max_eq_right (by linarith)]

private lemma suspensionDegreeMap_eq_pow {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (a : π_ (k + 3) X x₀) :
    sphereSuspMulEquivPi (k + 1) X x₀
        (TauCeti.PointedHomotopySet.mapLeft
          (TauCeti.ReducedSuspension.map (sphereDegreeMap (k + 1) d)
            (sphereDegreeMap_northPole (k + 1) d))
          (TauCeti.ReducedSuspension.map_basepoint _ _)
          ((sphereSuspMulEquivPi (k + 1) X x₀).symm a)) = a ^ d := by
  let eS := sphereSuspHomeo (k + 1)
  have hcomm_symm : (TauCeti.ReducedSuspension.map (sphereDegreeMap (k + 1) d)
      (sphereDegreeMap_northPole (k + 1) d)).comp ⟨eS.symm, eS.symm.continuous⟩ =
      (⟨eS.symm, eS.symm.continuous⟩ : C(_, _)).comp (sphereDegreeMap (k + 2) d) :=
    ContinuousMap.ext fun s ↦ eS.injective <| by
      have h1 := sphereDegreeMap_succ_comp_sphereSuspHomeo (k + 1) d (eS.symm s)
      dsimp only [eS] at h1 ⊢
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        Homeomorph.apply_symm_apply] at h1 ⊢
      exact h1.symm
  apply (HomotopyGroup.sphereEquiv (k + 3) X x₀).injective
  set u := (sphereSuspMulEquivPi (k + 1) X x₀).symm a
  have ha_eq : HomotopyGroup.sphereEquiv (k + 3) X x₀ a =
      TauCeti.PointedHomotopySet.mapLeft ⟨eS.symm, eS.symm.continuous⟩
        (eS.symm_apply_eq.2 (sphereSuspHomeo_basepoint (k + 1)).symm) u := by
    rw [← (sphereSuspMulEquivPi (k + 1) X x₀).apply_symm_apply a]
    exact sphereEquiv_sphereSuspMulEquivPi (k + 1) u
  rw [sphereEquiv_sphereSuspMulEquivPi (k + 1), sphereEquiv_pow (k + 2) d, ha_eq,
    TauCeti.PointedHomotopySet.mapLeft_comp, TauCeti.PointedHomotopySet.mapLeft_comp]
  exact mapLeft_congr _ _ hcomm_symm u

private lemma mem_ker_uccInclRaw_iff {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (a : Additive (π_ (k + 3) X x₀)) :
    uccInclRaw k d X x₀ a = 0 ↔ a ∈ nsmulSubgroup d (Additive (π_ (k + 3) X x₀)) := by
  rw [← mooreToConeEquiv_eq_const_iff k d]
  dsimp only [uccInclRaw, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Equiv.apply_symm_apply,
    TauCeti.PointedHomotopySet.mapLeft_pinch_eq_const_iff_mem_range_suspensionMap,
    mem_nsmulSubgroup_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨Additive.ofMul (sphereSuspMulEquivPi (k + 1) X x₀ ψ), Additive.toMul.injective ?_⟩
    rw [toMul_nsmul, toMul_ofMul, ← suspensionDegreeMap_eq_pow k d,
      MulEquiv.symm_apply_apply, hψ, MulEquiv.apply_symm_apply]
  · rintro ⟨b, rfl⟩
    refine ⟨(sphereSuspMulEquivPi (k + 1) X x₀).symm b.toMul,
      (sphereSuspMulEquivPi (k + 1) X x₀).injective ?_⟩
    rw [MulEquiv.apply_symm_apply, toMul_nsmul]; exact suspensionDegreeMap_eq_pow k d b.toMul

/-- Universal coefficient inclusion
`π_{k+3}(X, x₀) / d • π_{k+3}(X, x₀) →+ ModHomotopyGroup (k + 3) d X x₀` induced by
`ReducedMappingCone.pinch` (`\label{def:sct-mmh-ucc}`). -/
def uccIncl (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    modQuotGroup d (Additive (π_ (k + 3) X x₀)) →+ ModHomotopyGroup (k + 3) d X x₀ :=
  QuotientAddGroup.lift (nsmulSubgroup d (Additive (π_ (k + 3) X x₀))) (uccInclRaw k d X x₀)
    fun a ha ↦ (mem_ker_uccInclRaw_iff k d a).2 ha

private lemma uccIncl_mk (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (a : Additive (π_ (k + 3) X x₀)) :
    mooreToConeEquiv k d X x₀ (uccIncl k d X x₀ (modQuotMk d _ a)) =
      TauCeti.PointedHomotopySet.mapLeft (mcPinch (k + 1) d)
        (TauCeti.ReducedMappingCone.pinch_basepoint _ _)
        ((sphereSuspMulEquivPi (k + 1) X x₀).symm a.toMul) :=
  Equiv.apply_symm_apply _ _

/-- **Injectivity of the universal coefficient inclusion** (`\label{thm:sct-mmh-ucc}`). -/
theorem injective_uccIncl (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    Function.Injective (uccIncl k d X x₀) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro q hq
  obtain ⟨a, rfl⟩ := surjective_modQuotMk d (Additive (π_ (k + 3) X x₀)) q
  rw [AddSubgroup.mem_bot]
  exact (QuotientAddGroup.eq_zero_iff a).2 ((mem_ker_uccInclRaw_iff k d a).1 hq)

private def uccProjRaw (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    ModHomotopyGroup (k + 3) d X x₀ →+ Additive (π_ (k + 2) X x₀) :=
  let hSusp : TauCeti.PointedHomotopySet (SMC k d) (smcBase k d) X x₀ →* π_ (k + 2) X x₀ :=
    (sphereSuspMulEquivPi k X x₀).toMonoidHom.comp
      (TauCeti.PointedHomotopySet.suspensionMapLeftHom (mcBaseIncl k d)
        (TauCeti.ReducedMappingCone.mkBase_basepoint _ _))
  (MonoidHom.toAdditive hSusp).comp (mooreToSuspAddEquiv k d X x₀).toAddMonoidHom

private lemma uccProjRaw_eq_mkBase {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (x : ModHomotopyGroup (k + 3) d X x₀) :
    HomotopyGroup.sphereEquiv (k + 2) X x₀ (uccProjRaw k d X x₀ x).toMul =
      TauCeti.PointedHomotopySet.mapLeft (mcBaseIncl (k + 1) d)
        (TauCeti.ReducedMappingCone.mkBase_basepoint _ _) (mooreToConeEquiv k d X x₀ x) := by
  let eS := sphereSuspHomeo k
  let Φ := reducedSuspensionMooreConeHomeo k d
  have hsq : (⟨Φ, Φ.continuous⟩ : C(_, _)).comp
      (TauCeti.ReducedSuspension.map (mcBaseIncl k d)
        (TauCeti.ReducedMappingCone.mkBase_basepoint _ _)) =
      (mcBaseIncl (k + 1) d).comp ⟨eS, eS.continuous⟩ :=
    TauCeti.ReducedSuspension.hom_ext fun ⟨t, y⟩ ↦ by simp [Φ, eS, TauCeti.ReducedSuspension.map_mk]
  have hsq_symm : (⟨Φ, Φ.continuous⟩ : C(_, _)).comp
      ((TauCeti.ReducedSuspension.map (mcBaseIncl k d)
        (TauCeti.ReducedMappingCone.mkBase_basepoint _ _)).comp ⟨eS.symm, eS.symm.continuous⟩) =
      mcBaseIncl (k + 1) d := ContinuousMap.ext fun s ↦ by
    have h1 := DFunLike.congr_fun hsq (eS.symm s)
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] at h1 ⊢
    exact h1
  have hval : (uccProjRaw k d X x₀ x).toMul =
      sphereSuspMulEquivPi k X x₀ (TauCeti.PointedHomotopySet.mapLeft
        (TauCeti.ReducedSuspension.map (mcBaseIncl k d)
          (TauCeti.ReducedMappingCone.mkBase_basepoint _ _))
        (TauCeti.ReducedSuspension.map_basepoint _ _)
        (coneToSuspEquiv k d X x₀ (mooreToConeEquiv k d X x₀ x))) := by
    dsimp only [uccProjRaw, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      MonoidHom.coe_toAdditive, Function.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [toMul_ofMul, mooreToSuspAddEquiv_apply, toMul_ofMul,
      TauCeti.PointedHomotopySet.suspensionMapLeftHom_apply]
  rw [hval, sphereEquiv_sphereSuspMulEquivPi k, coneToSuspEquiv,
    TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply,
    TauCeti.PointedHomotopySet.mapLeft_comp, TauCeti.PointedHomotopySet.mapLeft_comp]
  exact mapLeft_congr _ _ hsq_symm (mooreToConeEquiv k d X x₀ x)

private lemma uccProjRaw_mem_torsion (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (x : ModHomotopyGroup (k + 3) d X x₀) :
    uccProjRaw k d X x₀ x ∈ nsmulTorsion d (Additive (π_ (k + 2) X x₀)) := by
  rw [mem_nsmulTorsion_iff]; apply Additive.toMul.injective
  apply (HomotopyGroup.sphereEquiv (k + 2) X x₀).injective
  rw [toMul_nsmul, toMul_zero, sphereEquiv_pow (k + 1) d, uccProjRaw_eq_mkBase,
    TauCeti.PointedHomotopySet.mapLeft_mkBase_comp_mapLeft, sphereEquiv_one (k + 1)]

/-- Universal coefficient projection
`ModHomotopyGroup (k + 3) d X x₀ →+ (π_{k+2}(X, x₀))[d]` induced by `ReducedMappingCone.mkBase`
(`\label{def:sct-mmh-ucc}`). -/
def uccProj (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    ModHomotopyGroup (k + 3) d X x₀ →+ nsmulTorsion d (Additive (π_ (k + 2) X x₀)) :=
  (uccProjRaw k d X x₀).codRestrict (nsmulTorsion d (Additive (π_ (k + 2) X x₀)))
    (uccProjRaw_mem_torsion k d X x₀)

/-- **Surjectivity of the universal coefficient projection** onto `(π_{k+2}(X, x₀))[d]`
(`\label{thm:sct-mmh-ucc}`). -/
theorem surjective_uccProj (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    Function.Surjective (uccProj k d X x₀) := by
  rintro ⟨a, ha⟩
  have hpow : a.toMul ^ d = 1 := by
    simpa [toMul_nsmul] using congrArg Additive.toMul (mem_nsmulTorsion_iff.1 ha)
  have hmap : TauCeti.PointedHomotopySet.mapLeft (sphereDegreeMap (k + 1) d)
      (sphereDegreeMap_northPole (k + 1) d) (HomotopyGroup.sphereEquiv (k + 2) X x₀ a.toMul) =
      TauCeti.PointedHomotopySet.const _ _ X x₀ := by
    rw [← sphereEquiv_pow (k + 1) d, hpow, sphereEquiv_one (k + 1)]
  obtain ⟨c, hc⟩ := (TauCeti.PointedHomotopySet.mapLeft_eq_const_iff_mem_range_mkBase
    (sphereDegreeMap (k + 1) d) (sphereDegreeMap_northPole (k + 1) d) _).1 hmap
  refine ⟨(mooreToConeEquiv k d X x₀).symm c, Subtype.ext (Additive.toMul.injective ?_)⟩
  apply (HomotopyGroup.sphereEquiv (k + 2) X x₀).injective
  change HomotopyGroup.sphereEquiv (k + 2) X x₀ (uccProjRaw k d X x₀ _).toMul = _
  rw [uccProjRaw_eq_mkBase, Equiv.apply_symm_apply, hc]

/-- **Exactness in the middle of the universal coefficient sequence**:
`ker (uccProj) = range (uccIncl)` (`\label{thm:sct-mmh-ucc}`). -/
theorem ker_uccProj_eq_range_uccIncl (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    (uccProj k d X x₀).ker = (uccIncl k d X x₀).range := by
  ext x; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  have hker : uccProj k d X x₀ x = 0 ↔
      TauCeti.PointedHomotopySet.mapLeft (mcBaseIncl (k + 1) d)
        (TauCeti.ReducedMappingCone.mkBase_basepoint _ _) (mooreToConeEquiv k d X x₀ x) =
        TauCeti.PointedHomotopySet.const _ _ X x₀ := by
    rw [Subtype.ext_iff]; change uccProjRaw k d X x₀ x = 0 ↔ _
    rw [← Additive.toMul.apply_eq_iff_eq, toMul_zero,
      ← (HomotopyGroup.sphereEquiv (k + 2) X x₀).apply_eq_iff_eq,
      uccProjRaw_eq_mkBase, sphereEquiv_one (k + 1)]
    rfl
  rw [hker, TauCeti.PointedHomotopySet.mapLeft_mkBase_eq_const_iff_mem_range_pinch]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨modQuotMk d _ (Additive.ofMul (sphereSuspMulEquivPi (k + 1) X x₀ φ)), ?_⟩
    apply (mooreToConeEquiv k d X x₀).injective
    rw [uccIncl_mk, toMul_ofMul, MulEquiv.symm_apply_apply, hφ]
  · rintro ⟨q, rfl⟩
    obtain ⟨a, rfl⟩ := surjective_modQuotMk d _ q
    exact ⟨(sphereSuspMulEquivPi (k + 1) X x₀).symm a.toMul, (uccIncl_mk k d X x₀ a).symm⟩

/-- Left term functoriality `π_{k+3}(X) / d →+ π_{k+3}(Y) / d` (`\label{def:sct-mmh-ucc}`). -/
def homotopyModQuotMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀) :
    modQuotGroup d (Additive (π_ (k + 3) X x₀)) →+ modQuotGroup d (Additive (π_ (k + 3) Y y₀)) :=
  QuotientAddGroup.map (nsmulSubgroup d _) (nsmulSubgroup d _)
    (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 3)) g hg))
    (by rintro _ ⟨a, rfl⟩; exact ⟨_, (map_nsmul _ d a).symm⟩)

/-- Right term functoriality `(π_{k+2}(X))[d] →+ (π_{k+2}(Y))[d]` (`\label{def:sct-mmh-ucc}`). -/
def homotopyTorsionMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀) :
    nsmulTorsion d (Additive (π_ (k + 2) X x₀)) →+ nsmulTorsion d (Additive (π_ (k + 2) Y y₀)) :=
  ((MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) g hg)).comp
    (nsmulTorsion d _).subtype).codRestrict (nsmulTorsion d _) fun ⟨a, ha⟩ ↦ by
      rw [mem_nsmulTorsion_iff, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, ← map_nsmul,
        mem_nsmulTorsion_iff.1 ha, map_zero]

/-- Naturality of `uccIncl` (`\label{thm:sct-mmh-ucc}`). -/
theorem uccIncl_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀)
    (q : modQuotGroup d (Additive (π_ (k + 3) X x₀))) :
    ModHomotopyGroup.map k d g hg (uccIncl k d X x₀ q) =
      uccIncl k d Y y₀ (homotopyModQuotMap k d g hg q) := by
  obtain ⟨a, rfl⟩ := surjective_modQuotMk d _ q; apply (mooreToConeEquiv k d Y y₀).injective
  have hL : mooreToConeEquiv k d Y y₀
      (ModHomotopyGroup.map k d g hg (uccIncl k d X x₀ (modQuotMk d _ a))) =
      TauCeti.PointedHomotopySet.mapRight g hg
        (mooreToConeEquiv k d X x₀ (uccIncl k d X x₀ (modQuotMk d _ a))) :=
    mooreToConeEquiv_mapRight k d g hg _
  have hR : homotopyModQuotMap k d g hg (modQuotMk d _ a) =
      modQuotMk d _ (Additive.ofMul (HomotopyGroup.map g hg a.toMul)) := rfl
  rw [hL, hR, uccIncl_mk, uccIncl_mk, toMul_ofMul, ← TauCeti.PointedHomotopySet.mapLeft_mapRight]
  congr 1; apply (sphereSuspMulEquivPi (k + 1) Y y₀).injective
  rw [sphereSuspMulEquivPi_mapRight, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- Naturality of `uccProj` (`\label{thm:sct-mmh-ucc}`). -/
theorem uccProj_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (k d : ℕ) (g : C(X, Y)) (hg : g x₀ = y₀) (x : ModHomotopyGroup (k + 3) d X x₀) :
    uccProj k d Y y₀ (ModHomotopyGroup.map k d g hg x) =
      homotopyTorsionMap k d g hg (uccProj k d X x₀ x) := by
  apply Subtype.ext; apply Additive.toMul.injective
  change (uccProjRaw k d Y y₀ (ModHomotopyGroup.map k d g hg x)).toMul =
    HomotopyGroup.map g hg (uccProjRaw k d X x₀ x).toMul
  have hnat : Additive.toMul (mooreToSuspAddEquiv k d Y y₀ (ModHomotopyGroup.map k d g hg x)) =
      TauCeti.PointedHomotopySet.mapRight g hg
        (Additive.toMul (mooreToSuspAddEquiv k d X x₀ x)) := by
    have h1 := congrArg Additive.toMul (mooreToSusp_mapRight k d g hg x)
    exact h1.trans (by rw [toMul_ofMul, TauCeti.PointedHomotopySet.suspensionMapRightHom_apply])
  dsimp only [uccProjRaw, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    MonoidHom.coe_toAdditive, Function.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [toMul_ofMul, toMul_ofMul, hnat, TauCeti.PointedHomotopySet.suspensionMapLeftHom_apply,
    TauCeti.PointedHomotopySet.suspensionMapLeftHom_apply,
    TauCeti.PointedHomotopySet.mapLeft_mapRight, sphereSuspMulEquivPi_mapRight]

/-! ### 3. Reduction Homomorphisms and Mod-`r^m` Tower Compatibility -/

private def coneRedMap (k d e : ℕ) : C(MC k d, MC k (d * e)) :=
  TauCeti.ReducedMappingCone.lift (hf := sphereDegreeMap_northPole k d)
    (TauCeti.ReducedMappingCone.mkCyl (sphereDegreeMap k (d * e))
      (sphereDegreeMap_northPole k (d * e)))
    ((mcBaseIncl k (d * e)).comp (sphereDegreeMap k e)) (fun _ ↦ by simp)
    (fun x ↦ by
      simp only [ContinuousMap.comp_apply, TauCeti.ReducedMappingCone.mkCyl_one]
      have hcomp := DFunLike.congr_fun (sphereDegreeMap_comp k e d) x
      rw [Nat.mul_comm e d] at hcomp; exact congrArg (mcBaseIncl k (d * e)) hcomp.symm)
    (fun _ ↦ by simp)

private lemma coneRedMap_basepoint (k d e : ℕ) :
    coneRedMap k d e (mcBase k d) = mcBase k (d * e) := by
  rw [coneRedMap, TauCeti.ReducedMappingCone.lift_basepoint]; simp

private lemma coneRedMap_mkCyl (k d e : ℕ) (p : I × sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :
    coneRedMap k d e (TauCeti.ReducedMappingCone.mkCyl (sphereDegreeMap k d)
        (sphereDegreeMap_northPole k d) p) =
      TauCeti.ReducedMappingCone.mkCyl (sphereDegreeMap k (d * e))
        (sphereDegreeMap_northPole k (d * e)) p :=
  TauCeti.ReducedMappingCone.lift_mkCyl _ _ _ _ _ p

private lemma coneRedMap_mkBase (k d e : ℕ) (y : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :
    coneRedMap k d e (mcBaseIncl k d y) = mcBaseIncl k (d * e) (sphereDegreeMap k e y) :=
  TauCeti.ReducedMappingCone.lift_mkBase _ _ _ _ _ y

private lemma coneRedMap_comp_suspHomeo (k d e : ℕ) :
    (coneRedMap (k + 1) d e).comp
        ⟨reducedSuspensionMooreConeHomeo k d, (reducedSuspensionMooreConeHomeo k d).continuous⟩ =
      (⟨reducedSuspensionMooreConeHomeo k (d * e),
          (reducedSuspensionMooreConeHomeo k (d * e)).continuous⟩ : C(_, _)).comp
        (TauCeti.ReducedSuspension.map (coneRedMap k d e) (coneRedMap_basepoint k d e)) :=
  TauCeti.ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ by
    induction c using TauCeti.ReducedMappingCone.ind with
    | cyl p =>
      rcases p with ⟨t, x⟩
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, TauCeti.ReducedSuspension.map_mk,
        coneRedMap_mkCyl, reducedSuspensionMooreConeHomeo_mk_mkCyl]
    | base y =>
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, TauCeti.ReducedSuspension.map_mk,
        coneRedMap_mkBase, reducedSuspensionMooreConeHomeo_mk_mkBase,
        sphereDegreeMap_succ_comp_sphereSuspHomeo]

/-- Canonical quotient transition `modQuotGroup (d * e) A →+ modQuotGroup d A`
(`\label{def:sct-mmh-red}`). -/
@[expose] def modQuotMulStep (d e : ℕ) (A : Type*) [AddCommGroup A] :
    modQuotGroup (d * e) A →+ modQuotGroup d A :=
  QuotientAddGroup.map (nsmulSubgroup (d * e) A) (nsmulSubgroup d A) (AddMonoidHom.id A)
    (by rintro _ ⟨a, rfl⟩; exact ⟨e • a, by change d • (e • a) = (d * e) • a; rw [← mul_nsmul']⟩)

/-- Levelwise `r^{m+1} → r^m` quotient transition (`\label{def:sct-mmh-red}`). -/
@[expose] def modQuotPowStep (r m : ℕ) (A : Type*) [AddCommGroup A] :
    modQuotGroup (r ^ (m + 1)) A →+ modQuotGroup (r ^ m) A := modQuotMulStep (r ^ m) r A

/-- Torsion transition homomorphism `A[d * e] →+ A[d]`, `a ↦ e • a` (`\label{def:sct-mmh-red}`). -/
@[expose] def nsmulTorsionMulStep (d e : ℕ) (A : Type*) [AddCommGroup A] :
    nsmulTorsion (d * e) A →+ nsmulTorsion d A where
  toFun a := ⟨e • a.1, by rw [mem_nsmulTorsion_iff, ← mul_nsmul']; exact mem_nsmulTorsion_iff.1 a.2⟩
  map_zero' := Subtype.ext (smul_zero e)
  map_add' a b := Subtype.ext (smul_add e a.1 b.1)

/-- Reduction homomorphism
`ModHomotopyGroup (k + 3) (d * e) X x₀ →+ ModHomotopyGroup (k + 3) d X x₀`
(`\label{def:sct-mmh-red}`). -/
def modHomotopyRed (k d e : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    ModHomotopyGroup (k + 3) (d * e) X x₀ →+ ModHomotopyGroup (k + 3) d X x₀ :=
  ((mooreToSuspAddEquiv k d X x₀).symm.toAddMonoidHom.comp
    (MonoidHom.toAdditive (TauCeti.PointedHomotopySet.suspensionMapLeftHom
      (coneRedMap k d e) (coneRedMap_basepoint k d e)))).comp
    (mooreToSuspAddEquiv k (d * e) X x₀).toAddMonoidHom

private lemma mooreToConeEquiv_modHomotopyRed (k d e : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (x : ModHomotopyGroup (k + 3) (d * e) X x₀) :
    mooreToConeEquiv k d X x₀ (modHomotopyRed k d e X x₀ x) =
      TauCeti.PointedHomotopySet.mapLeft (coneRedMap (k + 1) d e) (coneRedMap_basepoint (k + 1) d e)
        (mooreToConeEquiv k (d * e) X x₀ x) := by
  apply (coneToSuspEquiv k d X x₀).injective
  have hL : coneToSuspEquiv k d X x₀ (mooreToConeEquiv k d X x₀ (modHomotopyRed k d e X x₀ x)) =
      TauCeti.PointedHomotopySet.mapLeft
        (TauCeti.ReducedSuspension.map (coneRedMap k d e) (coneRedMap_basepoint k d e))
        (TauCeti.ReducedSuspension.map_basepoint _ _)
        (coneToSuspEquiv k (d * e) X x₀ (mooreToConeEquiv k (d * e) X x₀ x)) := by
    have h1 := congrArg Additive.toMul ((mooreToSuspAddEquiv k d X x₀).apply_symm_apply
      (MonoidHom.toAdditive (TauCeti.PointedHomotopySet.suspensionMapLeftHom
        (coneRedMap k d e) (coneRedMap_basepoint k d e)) (mooreToSuspAddEquiv k (d * e) X x₀ x)))
    change Additive.toMul (mooreToSuspAddEquiv k d X x₀ (modHomotopyRed k d e X x₀ x)) = _ at h1
    rw [mooreToSuspAddEquiv_apply, toMul_ofMul] at h1; refine h1.trans ?_
    dsimp only [MonoidHom.coe_toAdditive, Function.comp_apply]
    rw [toMul_ofMul, mooreToSuspAddEquiv_apply, toMul_ofMul,
      TauCeti.PointedHomotopySet.suspensionMapLeftHom_apply]
  rw [hL, coneToSuspEquiv, coneToSuspEquiv,
    TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply,
    TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply,
    TauCeti.PointedHomotopySet.mapLeft_comp, TauCeti.PointedHomotopySet.mapLeft_comp]
  exact mapLeft_congr _ _ (coneRedMap_comp_suspHomeo k d e).symm (mooreToConeEquiv k (d * e) X x₀ x)

/-- Left square compatibility for `modHomotopyRed` (`\label{thm:sct-mmh-red}`). -/
theorem modHomotopyRed_comp_uccIncl (k d e : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (q : modQuotGroup (d * e) (Additive (π_ (k + 3) X x₀))) :
    modHomotopyRed k d e X x₀ (uccIncl k (d * e) X x₀ q) =
      uccIncl k d X x₀ (modQuotMulStep d e _ q) := by
  obtain ⟨a, rfl⟩ := surjective_modQuotMk (d * e) _ q; apply (mooreToConeEquiv k d X x₀).injective
  rw [mooreToConeEquiv_modHomotopyRed, uccIncl_mk,
    show modQuotMulStep d e _ (modQuotMk (d * e) _ a) = modQuotMk d _ a from rfl,
    uccIncl_mk, TauCeti.PointedHomotopySet.mapLeft_comp]
  have hpinch : (mcPinch (k + 1) (d * e)).comp (coneRedMap (k + 1) d e) = mcPinch (k + 1) d :=
    TauCeti.ReducedMappingCone.hom_ext
      (fun p ↦ by simp [coneRedMap_mkCyl]) (fun y ↦ by simp [coneRedMap_mkBase])
  exact mapLeft_congr _ _ hpinch ((sphereSuspMulEquivPi (k + 1) X x₀).symm a.toMul)

/-- Right square compatibility for `modHomotopyRed` (`\label{thm:sct-mmh-red}`). -/
theorem uccProj_comp_modHomotopyRed (k d e : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (x : ModHomotopyGroup (k + 3) (d * e) X x₀) :
    uccProj k d X x₀ (modHomotopyRed k d e X x₀ x) =
      nsmulTorsionMulStep d e _ (uccProj k (d * e) X x₀ x) := by
  apply Subtype.ext; apply Additive.toMul.injective
  change (uccProjRaw k d X x₀ (modHomotopyRed k d e X x₀ x)).toMul =
    (e • uccProjRaw k (d * e) X x₀ x).toMul
  apply (HomotopyGroup.sphereEquiv (k + 2) X x₀).injective
  rw [toMul_nsmul, sphereEquiv_pow (k + 1) e, uccProjRaw_eq_mkBase, uccProjRaw_eq_mkBase,
    mooreToConeEquiv_modHomotopyRed, TauCeti.PointedHomotopySet.mapLeft_comp,
    TauCeti.PointedHomotopySet.mapLeft_comp]
  have hbase : (coneRedMap (k + 1) d e).comp (mcBaseIncl (k + 1) d) =
      (mcBaseIncl (k + 1) (d * e)).comp (sphereDegreeMap (k + 1) e) :=
    ContinuousMap.ext fun y ↦ coneRedMap_mkBase (k + 1) d e y
  exact mapLeft_congr _ _ hbase (mooreToConeEquiv k (d * e) X x₀ x)

/-- Levelwise `r^{m+1} → r^m` reduction homomorphism (`\label{def:sct-mmh-red}`). -/
def modHomotopyPowStep (k r m : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    ModHomotopyGroup (k + 3) (r ^ (m + 1)) X x₀ →+ ModHomotopyGroup (k + 3) (r ^ m) X x₀ :=
  modHomotopyRed k (r ^ m) r X x₀

theorem modHomotopyPowStep_comp_uccIncl (k r m : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (q : modQuotGroup (r ^ (m + 1)) (Additive (π_ (k + 3) X x₀))) :
    modHomotopyPowStep k r m X x₀ (uccIncl k (r ^ (m + 1)) X x₀ q) =
      uccIncl k (r ^ m) X x₀ (modQuotPowStep r m _ q) :=
  modHomotopyRed_comp_uccIncl k (r ^ m) r X x₀ q

theorem uccProj_comp_modHomotopyPowStep (k r m : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (x : ModHomotopyGroup (k + 3) (r ^ (m + 1)) X x₀) :
    uccProj k (r ^ m) X x₀ (modHomotopyPowStep k r m X x₀ x) =
      nsmulTorsionMulStep (r ^ m) r _ (uccProj k (r ^ (m + 1)) X x₀ x) :=
  uccProj_comp_modHomotopyRed k (r ^ m) r X x₀ x

/-! ### 4. Sequential Inverse Limits and Inverse-Limit Torsion Collapse Theorem -/

/-- Sequential inverse limit `lim_m G_m` of `t m : G (m + 1) →+ G m`
(`\label{def:sct-mmh-invlim}`). -/
@[ext]
structure SeqInvLimit {G : ℕ → Type*} [∀ m, AddGroup (G m)]
    (t : ∀ m, G (m + 1) →+ G m) : Type _ where
  /-- Component at level `m`. -/
  val : ∀ m, G m
  /-- Compatibility with `t m`. -/
  compat : ∀ m, t m (val (m + 1)) = val m

instance instAddGroupSeqInvLimit {G : ℕ → Type*} [∀ m, AddGroup (G m)]
    (t : ∀ m, G (m + 1) →+ G m) : AddGroup (SeqInvLimit t) :=
  let _ : Zero (SeqInvLimit t) := ⟨⟨fun _ ↦ 0, fun m ↦ map_zero (t m)⟩⟩
  let _ : Add (SeqInvLimit t) :=
    ⟨fun x y ↦ ⟨fun m ↦ x.val m + y.val m, fun m ↦ by rw [map_add, x.compat, y.compat]⟩⟩
  let _ : Neg (SeqInvLimit t) :=
    ⟨fun x ↦ ⟨fun m ↦ -x.val m, fun m ↦ by rw [map_neg, x.compat]⟩⟩
  let _ : Sub (SeqInvLimit t) :=
    ⟨fun x y ↦ ⟨fun m ↦ x.val m - y.val m, fun m ↦ by rw [map_sub, x.compat, y.compat]⟩⟩
  let _ : SMul ℕ (SeqInvLimit t) :=
    ⟨fun n x ↦ ⟨fun m ↦ n • x.val m, fun m ↦ by rw [map_nsmul, x.compat]⟩⟩
  let _ : SMul ℤ (SeqInvLimit t) :=
    ⟨fun n x ↦ ⟨fun m ↦ n • x.val m, fun m ↦ by rw [map_zsmul, x.compat]⟩⟩
  Function.Injective.addGroup SeqInvLimit.val (fun _ _ h ↦ SeqInvLimit.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instAddCommGroupSeqInvLimit {G : ℕ → Type*} [∀ m, AddCommGroup (G m)]
    (t : ∀ m, G (m + 1) →+ G m) : AddCommGroup (SeqInvLimit t) :=
  { instAddGroupSeqInvLimit t with
    add_comm := fun _ _ ↦ SeqInvLimit.ext (funext fun _ ↦ add_comm _ _) }

/-- **Uniform `r`-primary torsion exponent**: in any finitely generated abelian group `A`, there is
an exponent `a : ℕ` annihilating every `r`-power torsion element
(`\label{thm:sct-mmh-collapse}`). -/
theorem exists_uniform_pow_torsion_exponent {A : Type*} [AddCommGroup A] (hfg : AddGroup.FG A)
    (r : ℕ) : ∃ a : ℕ, ∀ x : A, (∃ m : ℕ, r ^ m • x = 0) → r ^ a • x = 0 := by
  classical
  let P : AddSubgroup A :=
    { carrier := {x : A | ∃ m : ℕ, r ^ m • x = 0}
      zero_mem' := ⟨0, smul_zero _⟩
      add_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩; refine ⟨m + n, ?_⟩
        rw [smul_add, pow_add, mul_comm (r ^ m), mul_nsmul', hm, smul_zero, zero_add,
          mul_comm (r ^ n), mul_nsmul', hn, smul_zero]
      neg_mem' := by rintro x ⟨m, hm⟩; exact ⟨m, by rw [smul_neg, hm, neg_zero]⟩ }
  have _ : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.2 hfg
  have _ : IsNoetherian ℤ A := isNoetherian_of_isNoetherianRing_of_finite ℤ A
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian P.toIntSubmodule
  let a : ℕ := S.sup fun g ↦ if hg : g ∈ P then hg.choose else 0
  refine ⟨a, fun x hx ↦ ?_⟩
  have hle : P.toIntSubmodule ≤ (nsmulTorsion (r ^ a) A).toIntSubmodule := by
    rw [← hS, Submodule.span_le]; intro g hgS
    have hgP : g ∈ P := by
      have h1 : g ∈ P.toIntSubmodule := hS ▸ Submodule.subset_span hgS; exact h1
    have hle_a : hgP.choose ≤ a := by
      simpa [dite_eq_left hgP] using
        Finset.le_sup (f := fun y ↦ if hy : y ∈ P then hy.choose else 0) hgS
    change r ^ a • g = 0
    rw [← Nat.sub_add_cancel hle_a, pow_add, mul_nsmul', hgP.choose_spec, smul_zero]
  exact hle hx

/-- Canonical inverse-limit inclusion
`lim_m (π_{k+3}(X, x₀) / r^m) →+ lim_m ModHomotopyGroup (k + 3) (r^m) X x₀`
(`\label{def:sct-mmh-invlim}`). -/
def invLimitUccIncl (k r : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    SeqInvLimit (G := fun m ↦ modQuotGroup (r ^ m) (Additive (π_ (k + 3) X x₀)))
        (fun m ↦ modQuotPowStep r m (Additive (π_ (k + 3) X x₀))) →+
      SeqInvLimit (G := fun m ↦ ModHomotopyGroup (k + 3) (r ^ m) X x₀)
        (fun m ↦ modHomotopyPowStep k r m X x₀) where
  toFun x := ⟨fun m ↦ uccIncl k (r ^ m) X x₀ (x.val m),
    fun m ↦ by rw [modHomotopyPowStep_comp_uccIncl, x.compat]⟩
  map_zero' := SeqInvLimit.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := SeqInvLimit.ext (funext fun _ ↦ map_add _ _ _)

/-- **Inverse-Limit Torsion Collapse Theorem (bijectivity)**: whenever `π_{k+2}(X, x₀)` is finitely
generated (`AddGroup.FG`), the inverse-limit inclusion `invLimitUccIncl` is bijective
(`\label{thm:sct-mmh-collapse}`). -/
theorem bijective_invLimitUccIncl (k r : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (hfg : AddGroup.FG (Additive (π_ (k + 2) X x₀))) :
    Function.Bijective (invLimitUccIncl k r X x₀) := by
  constructor
  · intro x y hxy
    exact SeqInvLimit.ext (funext fun m ↦
      injective_uccIncl k (r ^ m) X x₀ (congrFun (congrArg SeqInvLimit.val hxy) m))
  · intro y
    obtain ⟨a, ha⟩ := exists_uniform_pow_torsion_exponent hfg r
    have hiter : ∀ (t m : ℕ), (uccProj k (r ^ m) X x₀ (y.val m)).1 =
        r ^ t • (uccProj k (r ^ (m + t)) X x₀ (y.val (m + t))).1 := by
      intro t; induction t with
      | zero => intro m; simp
      | succ t ih =>
        intro m
        rw [ih m, show m + (t + 1) = (m + t) + 1 by omega, ← y.compat (m + t),
          uccProj_comp_modHomotopyPowStep]
        change r ^ t • (r • (uccProj k (r ^ (m + t + 1)) X x₀ (y.val (m + t + 1))).1) = _
        rw [← mul_nsmul', ← pow_succ]
    have hproj_zero : ∀ m, uccProj k (r ^ m) X x₀ (y.val m) = 0 := fun m ↦ by
      apply Subtype.ext; rw [hiter a m]
      exact ha _ ⟨m + a, mem_nsmulTorsion_iff.1 (uccProj k (r ^ (m + a)) X x₀ (y.val (m + a))).2⟩
    have hex : ∀ m, ∃ q, uccIncl k (r ^ m) X x₀ q = y.val m := fun m ↦ by
      change y.val m ∈ (uccIncl k (r ^ m) X x₀).range
      rw [← ker_uccProj_eq_range_uccIncl, AddMonoidHom.mem_ker]; exact hproj_zero m
    choose q hq using hex
    refine ⟨⟨q, fun m ↦ ?_⟩, SeqInvLimit.ext (funext hq)⟩
    apply injective_uccIncl k (r ^ m) X x₀
    rw [← modHomotopyPowStep_comp_uccIncl, hq (m + 1), y.compat m, hq m]

/-- **Inverse-Limit Torsion Collapse Isomorphism**: canonical additive equivalence
`lim_m (π_{k+3}(X, x₀) / r^m) ≃+ lim_m ModHomotopyGroup (k + 3) (r^m) X x₀` under `AddGroup.FG`
on `π_{k+2}(X, x₀)` (`\label{thm:sct-mmh-collapse}`). -/
def invLimitModHomotopyEquiv (k r : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X)
    (hfg : AddGroup.FG (Additive (π_ (k + 2) X x₀))) :
    SeqInvLimit (G := fun m ↦ modQuotGroup (r ^ m) (Additive (π_ (k + 3) X x₀)))
        (fun m ↦ modQuotPowStep r m (Additive (π_ (k + 3) X x₀))) ≃+
      SeqInvLimit (G := fun m ↦ ModHomotopyGroup (k + 3) (r ^ m) X x₀)
        (fun m ↦ modHomotopyPowStep k r m X x₀) :=
  AddEquiv.ofBijective (invLimitUccIncl k r X x₀) (bijective_invLimitUccIncl k r X x₀ hfg)

/-! ### 5. Concrete Non-Vacuous Ground Witnesses and Sharpness Counterexample -/

private def modQuotIntEquivZMod (d : ℕ) : modQuotGroup d ℤ ≃+ ZMod d :=
  let f : modQuotGroup d ℤ →+ ZMod d :=
    QuotientAddGroup.lift (nsmulSubgroup d ℤ) (Int.castAddHom (ZMod d)) fun _ ⟨_, ha⟩ ↦ by
      rw [← ha]; simp [Int.coe_castAddHom]
  AddEquiv.ofBijective f ⟨fun q₁ q₂ hq ↦ by
    obtain ⟨z₁, rfl⟩ := surjective_modQuotMk d ℤ q₁; obtain ⟨z₂, rfl⟩ := surjective_modQuotMk d ℤ q₂
    have hker : z₁ - z₂ ∈ (Int.castAddHom (ZMod d)).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]; exact hq
    rw [ZMod.ker_intCastAddHom, AddSubgroup.mem_zmultiples_iff] at hker
    obtain ⟨k, hk⟩ := hker; rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨k, by rw [← hk]; simp [mul_comm]⟩,
  fun y ↦ let ⟨z, hz⟩ := ZMod.intCast_surjective y; ⟨modQuotMk d ℤ z, hz⟩⟩

private def modQuotCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (d : ℕ) (e : A ≃+ B) :
    modQuotGroup d A ≃+ modQuotGroup d B where
  toFun := QuotientAddGroup.map (nsmulSubgroup d A) (nsmulSubgroup d B) e.toAddMonoidHom
    (by rintro _ ⟨a, rfl⟩; exact ⟨e a, (map_nsmul e d a).symm⟩)
  invFun := QuotientAddGroup.map (nsmulSubgroup d B) (nsmulSubgroup d A) e.symm.toAddMonoidHom
    (by rintro _ ⟨b, rfl⟩; exact ⟨e.symm b, (map_nsmul e.symm d b).symm⟩)
  left_inv q := by
    obtain ⟨a, rfl⟩ := surjective_modQuotMk d A q
    exact congrArg (modQuotMk d A) (e.symm_apply_apply a)
  right_inv q := by
    obtain ⟨b, rfl⟩ := surjective_modQuotMk d B q
    exact congrArg (modQuotMk d B) (e.apply_symm_apply b)
  map_add' _ _ := map_add _ _ _

/-- **Ground witness 1**: `ModHomotopyGroup 3 3 S^3 (sphereNorthPole 3) ≃+ ZMod 3`, hence
nontrivial (`\label{thm:sct-mmh-witnesses}`). -/
def modHomotopyGroupSphere3Mod3Equiv :
    ModHomotopyGroup 3 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (TauCeti.sphereNorthPole 3) ≃+
      ZMod 3 := by
  let S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1; let p3 := TauCeti.sphereNorthPole 3
  have hpi2 : Subsingleton (π_ 2 S3 p3) :=
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := 3) (by simp) (by simp) p3
  have hbij : Function.Bijective (uccIncl 0 3 S3 p3) :=
    ⟨injective_uccIncl 0 3 S3 p3, fun y ↦ by
      change y ∈ (uccIncl 0 3 S3 p3).range
      rw [← ker_uccProj_eq_range_uccIncl, AddMonoidHom.mem_ker]
      exact Subtype.ext (Additive.toMul.injective (Subsingleton.elim _ _))⟩
  exact (AddEquiv.ofBijective (uccIncl 0 3 S3 p3) hbij).symm.trans
    ((modQuotCongr 3 (TauCeti.homotopyGroupSphereAddEquiv
      (EuclideanSpace.basisFun (Fin 4) ℝ) p3)).trans (modQuotIntEquivZMod 3))

theorem nontrivial_modHomotopyGroup_sphere3_mod3 :
    Nontrivial (ModHomotopyGroup 3 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (TauCeti.sphereNorthPole 3)) :=
  modHomotopyGroupSphere3Mod3Equiv.symm.injective.nontrivial

/-- **Ground witness 2**: the inverse-limit collapse isomorphism on `S^3` at `n = 3, r = 3` is
nontrivial (`\label{thm:sct-mmh-witnesses}`). -/
theorem nontrivial_invLimit_sphere3_mod3 :
    let S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    let p3 := TauCeti.sphereNorthPole 3
    Nontrivial (SeqInvLimit (G := fun m ↦ ModHomotopyGroup 3 (3 ^ m) S3 p3)
      (fun m ↦ modHomotopyPowStep 0 3 m S3 p3)) := by
  let S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1; let p3 := TauCeti.sphereNorthPole 3
  have hpi2 : Subsingleton (π_ 2 S3 p3) :=
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := 3) (by simp) (by simp) p3
  have hfg : AddGroup.FG (Additive (π_ 2 S3 p3)) :=
    ⟨{0}, by ext a; rw [Subsingleton.elim a 0]; exact ⟨fun _ ↦ trivial,
      fun _ ↦ AddSubsemigroup.subset_closure (Finset.mem_coe.2 (Finset.mem_singleton_self 0))⟩⟩
  have eLim := invLimitModHomotopyEquiv 0 3 S3 p3 hfg
  let ePi3 : Additive (π_ 3 S3 p3) ≃+ ℤ :=
    TauCeti.homotopyGroupSphereAddEquiv (EuclideanSpace.basisFun (Fin 4) ℝ) p3
  let x : SeqInvLimit (G := fun m ↦ modQuotGroup (3 ^ m) (Additive (π_ 3 S3 p3)))
      (fun m ↦ modQuotPowStep 3 m (Additive (π_ 3 S3 p3))) :=
    ⟨fun m ↦ modQuotMk (3 ^ m) _ (ePi3.symm 1), fun _ ↦ rfl⟩
  have hx_ne : x ≠ 0 := fun hx ↦ one_ne_zero (α := ZMod 3) <| by
    have h1 : modQuotMk 3 _ (ePi3.symm 1) = 0 := congrFun (congrArg SeqInvLimit.val hx) 1
    have h3 := congrArg (fun q ↦ modQuotIntEquivZMod 3 (modQuotCongr 3 ePi3 q)) h1
    rw [map_zero, map_zero] at h3
    change modQuotIntEquivZMod 3 (modQuotMk 3 ℤ (ePi3 (ePi3.symm 1))) = 0 at h3
    rw [ePi3.apply_symm_apply] at h3; exact h3
  exact ⟨⟨eLim x, eLim 0, fun h ↦ hx_ne (eLim.injective h)⟩⟩

/-- **Ground witness 3**: on `K(ZMod 3, 2)`, `ModHomotopyGroup 3 3` is nontrivial via its
surjective projection onto `(π_2)[3] ≃+ ZMod 3` (`\label{thm:sct-mmh-witnesses}`). -/
theorem nontrivial_modHomotopyGroup_em_zmod3 :
    let X := TauCeti.emFactor (fun _ : ℕ ↦ ZMod 3) 0
    let x₀ := TauCeti.emFactorBasepoint (fun _ : ℕ ↦ ZMod 3) 0
    Nontrivial (ModHomotopyGroup 3 3 X x₀) := by
  let X := TauCeti.emFactor (fun _ : ℕ ↦ ZMod 3) 0
  let x₀ := TauCeti.emFactorBasepoint (fun _ : ℕ ↦ ZMod 3) 0
  have hEM := TauCeti.isEilenbergMacLaneSpace_emFactor (fun _ : ℕ ↦ ZMod 3) 0
  let e2 : π_ 2 X x₀ ≃* Multiplicative (ZMod 3) := hEM.nonempty_homotopyGroupMulEquiv.some
  let a : Additive (π_ 2 X x₀) := Additive.ofMul (e2.symm (Multiplicative.ofAdd (1 : ZMod 3)))
  have ha_mem : a ∈ nsmulTorsion 3 (Additive (π_ 2 X x₀)) := by
    rw [mem_nsmulTorsion_iff]; apply Additive.toMul.injective; apply e2.injective
    rw [toMul_nsmul, toMul_zero, map_pow, map_one, toMul_ofMul, MulEquiv.apply_symm_apply]
    exact congrArg Multiplicative.ofAdd (by decide : (3 : ℕ) • (1 : ZMod 3) = 0)
  obtain ⟨y, hy⟩ := surjective_uccProj 0 3 X x₀ ⟨a, ha_mem⟩
  refine ⟨⟨y, 0, fun h0 ↦ ?_⟩⟩; rw [h0, map_zero] at hy
  have h1 := congrArg (fun u : nsmulTorsion 3 _ ↦
    Multiplicative.toAdd (e2 (Additive.toMul u.1))) hy
  simp [a] at h1

/-- **Sharpness counterexample (dropping `AddGroup.FG`)**: on `X = K(ℚ / ℤ, 2)`, `π_3(X) = 0` so
`lim_m (π_3(X) / 3^m)` is a subsingleton, whereas `lim_m ModHomotopyGroup 3 (3^m) X` is nontrivial,
so inverse-limit collapse fails without finite generation (`\label{thm:sct-mmh-sharpness}`). -/
theorem sharpness_invLimit_nonFG_em_ratModInt :
    let QModZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
    let X := TauCeti.emFactor (fun _ : ℕ ↦ QModZ) 0
    let x₀ := TauCeti.emFactorBasepoint (fun _ : ℕ ↦ QModZ) 0
    Subsingleton (SeqInvLimit (G := fun m ↦ modQuotGroup (3 ^ m) (Additive (π_ 3 X x₀)))
        (fun m ↦ modQuotPowStep 3 m (Additive (π_ 3 X x₀)))) ∧
      Nontrivial (SeqInvLimit (G := fun m ↦ ModHomotopyGroup 3 (3 ^ m) X x₀)
        (fun m ↦ modHomotopyPowStep 0 3 m X x₀)) := by
  let QModZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
  let X := TauCeti.emFactor (fun _ : ℕ ↦ QModZ) 0
  let x₀ := TauCeti.emFactorBasepoint (fun _ : ℕ ↦ QModZ) 0
  have hEM := TauCeti.isEilenbergMacLaneSpace_emFactor (fun _ : ℕ ↦ QModZ) 0
  have hpi3 : Subsingleton (π_ 3 X x₀) := hEM.subsingleton_homotopyGroup (by omega)
  have hsubQ (m : ℕ) : Subsingleton (modQuotGroup (3 ^ m) (Additive (π_ 3 X x₀))) :=
    ⟨fun u v ↦ by
      obtain ⟨a, rfl⟩ := surjective_modQuotMk (3 ^ m) _ u
      obtain ⟨b, rfl⟩ := surjective_modQuotMk (3 ^ m) _ v
      exact congrArg (modQuotMk (3 ^ m) _) (Additive.toMul.injective (Subsingleton.elim _ _))⟩
  refine ⟨⟨fun _ _ ↦ SeqInvLimit.ext (funext fun m ↦ @Subsingleton.elim _ (hsubQ m) _ _)⟩, ?_⟩
  let e2 : π_ 2 X x₀ ≃* Multiplicative QModZ := hEM.nonempty_homotopyGroupMulEquiv.some
  let aAdd : ℕ → QModZ := fun m ↦ QuotientAddGroup.mk ((1 : ℚ) / (3 : ℚ) ^ m)
  have ha_step (m : ℕ) : 3 • aAdd (m + 1) = aAdd m := congrArg QuotientAddGroup.mk <| by
    dsimp only; rw [nsmul_eq_mul, Nat.cast_ofNat, pow_succ]; field_simp
  have ha_tors (m : ℕ) : 3 ^ m • aAdd m = 0 := by
    change QuotientAddGroup.mk ((3 ^ m : ℕ) • ((1 : ℚ) / (3 : ℚ) ^ m)) = 0
    rw [QuotientAddGroup.eq_zero_iff, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (by positivity)]
    exact ⟨1, one_zsmul 1⟩
  have ha1_ne : aAdd 1 ≠ 0 := fun h0 ↦ by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
    obtain ⟨k, hk⟩ := h0; rw [zsmul_eq_mul, mul_one, pow_one] at hk
    have h3z : k * 3 = 1 := by exact_mod_cast (by linarith : (k : ℚ) * 3 = 1)
    omega
  let tSeq : ∀ m, nsmulTorsion (3 ^ m) (Additive (π_ 2 X x₀)) := fun m ↦
    ⟨Additive.ofMul (e2.symm (Multiplicative.ofAdd (aAdd m))), by
      rw [mem_nsmulTorsion_iff]; apply Additive.toMul.injective; apply e2.injective
      rw [toMul_nsmul, toMul_zero, map_pow, map_one, toMul_ofMul, MulEquiv.apply_symm_apply]
      exact congrArg Multiplicative.ofAdd (ha_tors m)⟩
  have hproj_bij (m : ℕ) : Function.Bijective (uccProj 0 (3 ^ m) X x₀) :=
    ⟨by
      rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro y hy
      rw [ker_uccProj_eq_range_uccIncl, AddMonoidHom.mem_range] at hy
      obtain ⟨q, rfl⟩ := hy; rw [AddSubgroup.mem_bot, @Subsingleton.elim _ (hsubQ m) q 0, map_zero],
    surjective_uccProj 0 (3 ^ m) X x₀⟩
  let eProj (m : ℕ) := AddEquiv.ofBijective (uccProj 0 (3 ^ m) X x₀) (hproj_bij m)
  let y : SeqInvLimit (G := fun m ↦ ModHomotopyGroup 3 (3 ^ m) X x₀)
      (fun m ↦ modHomotopyPowStep 0 3 m X x₀) :=
    ⟨fun m ↦ (eProj m).symm (tSeq m), fun m ↦ (eProj m).injective <| by
      change uccProj 0 (3 ^ m) X x₀ (modHomotopyPowStep 0 3 m X x₀ ((eProj (m + 1)).symm _)) =
        uccProj 0 (3 ^ m) X x₀ ((eProj m).symm (tSeq m))
      rw [uccProj_comp_modHomotopyPowStep,
        show uccProj 0 (3 ^ (m + 1)) X x₀ ((eProj (m + 1)).symm (tSeq (m + 1))) = tSeq (m + 1) from
          (eProj (m + 1)).apply_symm_apply (tSeq (m + 1)),
        show uccProj 0 (3 ^ m) X x₀ ((eProj m).symm (tSeq m)) = tSeq m from
          (eProj m).apply_symm_apply (tSeq m)]
      apply Subtype.ext; apply Additive.toMul.injective; apply e2.injective
      change e2 (Additive.toMul (3 • (tSeq (m + 1)).1)) = e2 (Additive.toMul (tSeq m).1)
      rw [toMul_nsmul, map_pow]; dsimp only [tSeq]
      rw [toMul_ofMul, toMul_ofMul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      exact congrArg Multiplicative.ofAdd (ha_step m)⟩
  refine ⟨⟨y, 0, fun h0 ↦ ?_⟩⟩
  have h1 : uccProj 0 (3 ^ 1) X x₀ ((eProj 1).symm (tSeq 1)) = uccProj 0 (3 ^ 1) X x₀ 0 :=
    congrArg (uccProj 0 (3 ^ 1) X x₀) (congrFun (congrArg SeqInvLimit.val h0) 1)
  rw [show uccProj 0 (3 ^ 1) X x₀ ((eProj 1).symm (tSeq 1)) = tSeq 1 from
    (eProj 1).apply_symm_apply (tSeq 1), map_zero] at h1
  exact ha1_ne (by simpa [tSeq] using congrArg (fun u : nsmulTorsion (3 ^ 1) _ ↦
    Multiplicative.toAdd (e2 (Additive.toMul u.1))) h1)

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreModHomotopy
