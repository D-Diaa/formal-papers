/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.AlgebraicTopology.SingularSet
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.EmPowerWeight
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerrePowerWeight
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero

import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Data.ZMod.Basic
import PaperLib.AlgebraicTopology.EilenbergMacLane.Uniqueness
import PaperLib.AlgebraicTopology.SimplicialSet.RealizationCW
import PaperLib.AlgebraicTopology.SimplicialSet.SingularHomologyBridge
import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationEquiv
import TauCeti.AlgebraicTopology.ClassifyingSpace.Comparison
import TauCeti.AlgebraicTopology.EilenbergMacLane.Uniqueness
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.AlgebraicTopology.Homotopy.SingularSet
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.Topology.CWComplex.Abstract.AttachCells
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# Singular Homology Power-Map Eigenweight Theorem on Eilenberg–Mac Lane Spaces

Bridges the integral simplicial-bar power-weight theorem
`aeval_weightAnnPoly_emBar_int_pow_eq_zero` (on `emBarSSet G m`) to the integral singular homology
of **every** topological Eilenberg–Mac Lane space `IsEilenbergMacLaneSpace G n F y₀`:

1. **Geometric realization of `emBarSSet G m`**: shows that `emBarSpace G m := |emBarSSet G m|` is
   a path-connected Eilenberg–Mac Lane space of type `K(G, m)` on which the realized simplicial
   power map `emBarPowerMap G m k` induces `a ↦ a ^ k` on `π_m`, and transfers the integral
   annihilation `(∏_{w=2}^q ((ψ_k)_* - k^w))^(q + 1) = 0` to `singularHomologyIntMap q` via
   `SSet.homologyToTopSingularHomologyIso`.
2. **Equivariant weak-equivalence bridge**: for any topological `K(G, n)` space `(F, y₀)` and any
   based self-map `φ : F ⟶ F` inducing `a ↦ a ^ k` on `π_n(F, y₀)`, connects `(emBarSpace G n,
   emBarPowerMap G n k)` to `(F, φ)` by a homotopy-commuting span of weak homotopy equivalences
   out of the cellular classifying space (`n = 1`) or the presentation-killing model (`n ≥ 2`),
   using relative-CW homotopy extension and diagonal compression.
3. **Unconditional topological power-weight theorems**: proves
   `hasWeightRangeExp_singularHomologyIntMap_eilenbergMacLane` for every commutative group `G`
   (without finite generation or Hausdorff hypotheses on `F`) and every `k : ℤ`, `n ≥ 1`, `q > n`,
   together with operator-equation forms and non-vacuous singular-homology ground checks.

## Main definitions

* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.emBarSpace`:
  geometric realization `|emBarSSet G m|`.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.emBarBasepoint`:
  basepoint of `emBarSpace G m`.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.emBarPowerMap`:
  topological power self-map on `emBarSpace G m`.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.emBarSpacePiMulEquiv`:
  canonical isomorphism `π_m(emBarSpace G m, emBarBasepoint G m) ≃* G`.

## Main results

* `isEilenbergMacLaneSpace_emBarSpace`
* `homotopyGroupMap_emBarPowerMap`
* `hasWeightRangeExp_singularHomologyIntMap_emBarPowerMap`
* `hasWeightRangeExp_singularHomologyIntMap_eilenbergMacLane`
* `aeval_weightAnnPoly_singularHomologyIntMap_eilenbergMacLane_pow_eq_zero`
* `aeval_higherWeightPoly_singularHomologyIntMap_eilenbergMacLane_pow_eq_zero`
* `emBarSpace_zmod_five_one_three_ground`
* `emBarSpace_int_one_one_sharp`

## References

* S. Eilenberg and S. Mac Lane, *On the groups `H(Π, n)`, I*, Ann. of Math. **58** (1953), 55–106.
* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Birkhäuser, 2009, Chapters I, III.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 1.B and 4.2.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. **58** (1953),
  258–294.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Opposite Polynomial TauCeti Topology
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarBisimplicialModel
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerWeightAlgebra
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerrePowerWeight
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight
open scoped Simplicial Topology.Homotopy unitInterval

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

/-! ### 1. Geometric realization `emBarSpace G m` as a topological `K(G, m)` -/

/-- Geometric realization `|emBarSSet G m|` of the iterated simplicial bar model of `K(G, m)`. -/
abbrev emBarSpace (G : Type u) [CommGroup G] (m : ℕ) : TopCat.{u} :=
  SSet.toTop.obj (emBarSSet G m)

/-- Canonical basepoint of `emBarSpace G m` coming from the unique `0`-simplex `0`. -/
abbrev emBarBasepoint (G : Type u) [CommGroup G] (m : ℕ) : emBarSpace G m :=
  SSet.toTopPoint (0 : (emBar G m) _⦋0⦌)

/-- Continuous power self-map on `emBarSpace G m` induced by multiplication by `k : ℤ`. -/
abbrev emBarPowerMap (G : Type u) [CommGroup G] (m : ℕ) (k : ℤ) :
    emBarSpace G m ⟶ emBarSpace G m :=
  SSet.toTop.map (simplicialPowerMap (emBar G m) k)

/-- `emBarPowerMap` fixes `emBarBasepoint` strictly. -/
theorem emBarPowerMap_basepoint (G : Type u) [CommGroup G] (m : ℕ) (k : ℤ) :
    emBarPowerMap G m k (emBarBasepoint G m) = emBarBasepoint G m := by
  change SSet.toTop.map (simplicialPowerMap (emBar G m) k)
      (SSet.toTopPoint (0 : (emBar G m) _⦋0⦌)) = SSet.toTopPoint (0 : (emBar G m) _⦋0⦌)
  rw [SSet.toTop_map_toTopPoint]
  exact congrArg SSet.toTopPoint (map_zero ((k • 𝟙 (emBar G m)).app (op ⦋0⦌)).hom)

/-- For `m ≥ 1`, `emBarSpace G m` is path-connected. -/
theorem pathConnectedSpace_emBarSpace (G : Type u) [CommGroup G] (m : ℕ) [NeZero m] :
    PathConnectedSpace (emBarSpace G m) := by
  have h0 : Subsingleton ((emBarSSet G m) _⦋0⦌) := instSubsingletonEmBarZero G m
  have hπ₀ : Subsingleton (SSet.π₀ (emBarSSet G m)) := ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    rw [Subsingleton.elim x y]⟩
  have hZ : Subsingleton (ZerothHomotopy (emBarSpace G m)) :=
    (SSet.π₀EquivZerothHomotopy (emBarSSet G m)).symm.injective.subsingleton
  exact pathConnectedSpace_iff_zerothHomotopy.2
    ⟨⟨ZerothHomotopy.mk (emBarBasepoint G m)⟩, hZ⟩

private theorem sSetTopAdj_unit_app_zero_em (X : SSet.{u}) (x : X _⦋0⦌) :
    (sSetTopAdj.unit.app X).app (op ⦋0⦌) x =
      TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x) := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have h0 : TopCat.toSSetObj₀Equiv
      ((sSetTopAdj.unit.app (Δ[0] : SSet.{u})).app (op ⦋0⦌) v₀) =
      SSet.toTopPoint v₀ :=
    Subsingleton.elim _ _
  let f : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm x
  have hfx : f.app (op ⦋0⦌) v₀ = x := by
    have : f.app (op ⦋0⦌) v₀ = SSet.yonedaEquiv f := rfl
    rw [this, Equiv.apply_symm_apply]
  have hnat : (sSetTopAdj.unit.app X).app (op ⦋0⦌) (f.app (op ⦋0⦌) v₀) =
      (TopCat.toSSet.map (SSet.toTop.map f)).app (op ⦋0⦌)
        ((sSetTopAdj.unit.app (Δ[0] : SSet.{u})).app (op ⦋0⦌) v₀) :=
    congrFun (congrArg (fun η ↦ η.app (op ⦋0⦌)) (sSetTopAdj.unit.naturality f)) v₀
  rw [← hfx, hnat, TauCeti.TopCat.toSSetObj₀Equiv_toSSet_map_app, h0,
    SSet.toTop_map_toTopPoint]

private theorem bijective_π_map_of_eq_em {X Y : SSet.{u}} {n : ℕ} (f : X ⟶ Y)
    {x : X _⦋0⦌} {y₁ y₂ : Y _⦋0⦌} (h₁ : f.app (op ⦋0⦌) x = y₁) (hy : y₁ = y₂)
    (hf : Function.Bijective (SSet.KanComplex.π.map (n := n + 1) f h₁)) :
    Function.Bijective (SSet.KanComplex.π.map (n := n + 1) f (h₁.trans hy)) := by
  subst hy
  exact hf

private def sSetTopAdjUnitPiMulEquivEm (K : SSet.{u}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (n : ℕ) :
    SSet.KanComplex.π (n + 1) K x ≃*
      SSet.KanComplex.π (n + 1) (TopCat.toSSet.obj |K|)
        (TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x)) :=
  let ηK : K ⟶ TopCat.toSSet.obj |K| := sSetTopAdj.unit.app K
  have _ : SSet.IsWeakHomotopyEquivalence ηK := SSet.isWeakHomotopyEquivalence_sSetTopAdj_unit K
  have hbij := (SSet.bijective_π_of_isWeakHomotopyEquivalence ηK).2 n x
  have heq : ηK.app (op ⦋0⦌) x = TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x) :=
    sSetTopAdj_unit_app_zero_em K x
  MulEquiv.ofBijective (SSet.KanComplex.π.mapHom ηK heq) (by
    have hbij' := bijective_π_map_of_eq_em ηK rfl heq hbij
    rw [show (⇑(SSet.KanComplex.π.mapHom ηK heq)) = SSet.KanComplex.π.map ηK heq from
      funext fun a ↦ SSet.KanComplex.π.mapHom_apply ηK heq a]
    exact hbij')

private def emBarSpacePiMulEquivSucc (G : Type u) [CommGroup G] (n : ℕ) :
    π_ (n + 1) (emBarSpace G (n + 1)) (emBarBasepoint G (n + 1)) ≃* G := by
  let x₀ : (emBarSSet G (n + 1)) _⦋0⦌ := (0 : (emBar G (n + 1)) _⦋0⦌)
  let eSSet := emBarPiMulEquiv G n
  let eUnit := sSetTopAdjUnitPiMulEquivEm (emBarSSet G (n + 1)) x₀ n
  have hcomm_sing : ∀ a b : SSet.KanComplex.π (n + 1)
      (TopCat.toSSet.obj (emBarSpace G (n + 1)))
      (TopCat.toSSetObj₀Equiv.symm (emBarBasepoint G (n + 1))), a * b = b * a := fun a b ↦ by
    let ψ := eUnit.symm.trans eSSet
    apply ψ.injective
    rw [map_mul, map_mul, mul_comm]
  let eTop : SSet.KanComplex.π (n + 1) (TopCat.toSSet.obj (emBarSpace G (n + 1)))
      (TopCat.toSSetObj₀Equiv.symm (emBarBasepoint G (n + 1))) ≃*
      π_ (n + 1) (emBarSpace G (n + 1)) (emBarBasepoint G (n + 1)) :=
    { toEquiv := TopCat.toSSetPiEquivHomotopyGroup (emBarSpace G (n + 1))
        (emBarBasepoint G (n + 1)) n
      map_mul' a b := by
        rw [hcomm_sing a b]
        exact TopCat.toSSetPiEquivHomotopyGroup_mul_reverse b a }
  exact (eTop.symm.trans eUnit.symm).trans eSSet

/-- Canonical group isomorphism `π_m(emBarSpace G m, emBarBasepoint G m) ≃* G` for `m ≥ 1`. -/
def emBarSpacePiMulEquiv (G : Type u) [CommGroup G] (m : ℕ) [NeZero m] :
    π_ m (emBarSpace G m) (emBarBasepoint G m) ≃* G :=
  Nat.casesOn m
    (motive := fun k ↦ ∀ [NeZero k], π_ k (emBarSpace G k) (emBarBasepoint G k) ≃* G)
    (fun {_} ↦ False.elim (NeZero.ne (0 : ℕ) rfl))
    (fun n {_} ↦ emBarSpacePiMulEquivSucc G n)

/-- For every commutative group `G` and `m ≥ 1`, `emBarSpace G m` is an Eilenberg–Mac Lane space
of type `K(G, m)`. -/
theorem isEilenbergMacLaneSpace_emBarSpace (G : Type u) [CommGroup G] (m : ℕ) [NeZero m] :
    IsEilenbergMacLaneSpace G m (emBarSpace G m) (emBarBasepoint G m) := by
  refine isEilenbergMacLaneSpace_iff.2 ⟨pathConnectedSpace_emBarSpace G m, fun r hr0 hrm ↦ ?_,
    ⟨emBarSpacePiMulEquiv G m⟩⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  let x₀ : (emBarSSet G m) _⦋0⦌ := (0 : (emBar G m) _⦋0⦌)
  have hsub_sset : Subsingleton (SSet.KanComplex.π (j + 1) (emBarSSet G m) x₀) :=
    subsingleton_pi_emBarSSet_of_ne G m hrm
  have hsub_sing : Subsingleton (SSet.KanComplex.π (j + 1) (TopCat.toSSet.obj (emBarSpace G m))
      (TopCat.toSSetObj₀Equiv.symm (emBarBasepoint G m))) :=
    (sSetTopAdjUnitPiMulEquivEm (emBarSSet G m) x₀ j).symm.toEquiv.subsingleton_congr.2 hsub_sset
  exact (TopCat.toSSetPiEquivHomotopyGroup (emBarSpace G m) (emBarBasepoint G m)
    j).symm.subsingleton_congr.2 hsub_sing

private theorem toSSetPiEquivHomotopyGroup_map_of_eq_em {X Y : TopCat.{u}} {x : X} {y : Y}
    (f : X ⟶ Y) (hxy : f x = y) (n : ℕ)
    (a : SSet.KanComplex.π (n + 1) (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm x)) :
    TopCat.toSSetPiEquivHomotopyGroup Y y n
        (SSet.KanComplex.π.map (TopCat.toSSet.map f)
          (by rw [TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm, hxy]) a) =
      HomotopyGroup.map f.hom hxy (TopCat.toSSetPiEquivHomotopyGroup X x n a) := by
  subst hxy
  exact TopCat.toSSetPiEquivHomotopyGroup_map f a

/-- On `π_m(emBarSpace G m, emBarBasepoint G m)`, `emBarPowerMap G m k` induces `a ↦ a ^ k`. -/
@[simp] theorem homotopyGroupMap_emBarPowerMap (G : Type u) [CommGroup G] (m : ℕ) [NeZero m]
    (k : ℤ) (γ : π_ m (emBarSpace G m) (emBarBasepoint G m)) :
    HomotopyGroup.map (emBarPowerMap G m k).hom (emBarPowerMap_basepoint G m k) γ = γ ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  apply (emBarSpacePiMulEquiv G (n + 1)).injective
  rw [map_zpow]
  let x₀ : (emBarSSet G (n + 1)) _⦋0⦌ := (0 : (emBar G (n + 1)) _⦋0⦌)
  let fSSet := simplicialPowerMap (emBar G (n + 1)) k
  let fTop := emBarPowerMap G (n + 1) k
  let η : emBarSSet G (n + 1) ⟶ TopCat.toSSet.obj (emBarSpace G (n + 1)) :=
    sSetTopAdj.unit.app (emBarSSet G (n + 1))
  have hη : η.app (op ⦋0⦌) x₀ = TopCat.toSSetObj₀Equiv.symm (emBarBasepoint G (n + 1)) :=
    sSetTopAdj_unit_app_zero_em _ _
  have hf0 : fSSet.app (op ⦋0⦌) x₀ = x₀ := map_zero ((k • 𝟙 (emBar G (n + 1))).app (op ⦋0⦌)).hom
  have hfSing : (TopCat.toSSet.map fTop).app (op ⦋0⦌)
      (TopCat.toSSetObj₀Equiv.symm (emBarBasepoint G (n + 1))) =
      TopCat.toSSetObj₀Equiv.symm (emBarBasepoint G (n + 1)) := by
    rw [TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm, emBarPowerMap_basepoint]
  let eTop := TopCat.toSSetPiEquivHomotopyGroup (emBarSpace G (n + 1))
    (emBarBasepoint G (n + 1)) n
  let eUnit := sSetTopAdjUnitPiMulEquivEm (emBarSSet G (n + 1)) x₀ n
  obtain ⟨b, rfl⟩ := eTop.surjective γ
  obtain ⟨a, rfl⟩ := eUnit.surjective b
  have h_top : eTop.symm
      (HomotopyGroup.map fTop.hom (emBarPowerMap_basepoint G (n + 1) k) (eTop (eUnit a))) =
      SSet.KanComplex.π.map (TopCat.toSSet.map fTop) hfSing (eUnit a) := by
    apply eTop.injective
    rw [Equiv.apply_symm_apply]
    exact (toSSetPiEquivHomotopyGroup_map_of_eq_em fTop
      (emBarPowerMap_basepoint G (n + 1) k) n (eUnit a)).symm
  have h_unit : eUnit.symm (SSet.KanComplex.π.map (TopCat.toSSet.map fTop) hfSing (eUnit a)) =
      SSet.KanComplex.π.map fSSet hf0 a := by
    apply eUnit.injective
    rw [MulEquiv.apply_symm_apply]
    have heU : ∀ c, eUnit c = SSet.KanComplex.π.map η hη c :=
      fun c ↦ SSet.KanComplex.π.mapHom_apply η hη c
    rw [heU, heU, SSet.KanComplex.π.map_map, SSet.KanComplex.π.map_map]
    congr 1
    exact (sSetTopAdj.unit.naturality fSSet).symm
  have hL : emBarSpacePiMulEquiv G (n + 1)
      (HomotopyGroup.map fTop.hom (emBarPowerMap_basepoint G (n + 1) k) (eTop (eUnit a))) =
      emBarPiMulEquiv G n (SSet.KanComplex.π.map fSSet hf0 a) := by
    change emBarPiMulEquiv G n (eUnit.symm (eTop.symm
      (HomotopyGroup.map fTop.hom (emBarPowerMap_basepoint G (n + 1) k) (eTop (eUnit a))))) = _
    rw [h_top, h_unit]
  have hR : emBarSpacePiMulEquiv G (n + 1) (eTop (eUnit a)) = emBarPiMulEquiv G n a := by
    change emBarPiMulEquiv G n (eUnit.symm (eTop.symm (eTop (eUnit a)))) = _
    rw [Equiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  rw [hL, hR]
  exact emBarPiMulEquiv_powerMap G n k a

/-- **Integral Singular Homology Power-Weight Theorem on `emBarSpace G m`**:
for every commutative group `G`, integer `k : ℤ`, `m ≥ 1`, and `q > m`,
`singularHomologyIntMap q (emBarPowerMap G m k)` has quantitative weight range `[2, q]` with
exponent `q + 1`. -/
theorem hasWeightRangeExp_singularHomologyIntMap_emBarPowerMap (G : Type) [CommGroup G]
    (k : ℤ) {m q : ℕ} (hm : 1 ≤ m) (hmg : m < q) :
    SerrePowerWeight.HasWeightRangeExp (singularHomologyIntMap q (emBarPowerMap G m k))
      k 2 q (q + 1) := by
  let e := SSet.homologyToTopSingularHomologyIso (emBarSSet G m) (ModuleCat.of ℤ ℤ) q
  have hnat := SSet.homologyMap_comp_homologyToTopSingularHomologyIso_hom
    (simplicialPowerMap (emBar G m) k) (ModuleCat.of ℤ ℤ) q
  have hcomm : e.hom.hom.comp (emBarPowerHomologyMap ℤ G m k q).hom =
      (singularHomologyIntMap q (emBarPowerMap G m k)).comp e.hom.hom := by
    have h := (ModuleCat.hom_comp _ _).symm.trans
      ((congrArg ModuleCat.Hom.hom hnat).trans (ModuleCat.hom_comp _ _))
    exact h
  have hbar : SerrePowerWeight.HasWeightRangeExp (emBarPowerHomologyMap ℤ G m k q).hom
      k 2 q (q + 1) := fun x ↦ by
    have h0 := aeval_weightAnnPoly_emBar_int_pow_eq_zero G k hm hmg
    have hpoly : weightAnnPoly ℤ k q = weightPoly k 2 q := rfl
    rw [hpoly] at h0
    exact LinearMap.congr_fun h0 x
  exact hbar.of_surjective e.hom.hom ((ModuleCat.epi_iff_surjective e.hom).1 inferInstance) hcomm

/-! ### 2. Relative-CW homotopy uniqueness and equivariant `K(G, n)` comparison -/

private theorem homotopic_of_relativeCWComplex_homotopic {A B Z : TopCat.{0}} [T2Space B]
    [PathConnectedSpace Z] {z₀ : Z} {f : A ⟶ B} (c : TopCat.RelativeCWComplex.{0} f)
    {d : ℕ} (hc : ∀ r ≤ d, IsEmpty (c.attachCells r (not_isMax r)).ι)
    (hZ : ∀ k, d + 1 ≤ k → Subsingleton (π_ k Z z₀))
    {F₁ F₂ : B ⟶ Z} (hH : (f ≫ F₁).hom.Homotopic (f ≫ F₂).hom) :
    F₁.hom.Homotopic F₂.hom := by
  let _ : Topology.RelCWComplex (Set.univ : Set B) (Set.range f) := c.toRelCWComplex
  have hHEP : HasHomotopyExtensionProperty (Set.range f) := by
    have h := (hasHomotopyExtensionProperty_base (C := (Set.univ : Set B))
      (D := Set.range f)).image (Homeomorph.Set.univ B)
    rwa [Homeomorph.Set.univ_apply, Set.image_preimage_eq_range_inter,
      Subtype.range_coe, Set.univ_inter] at h
  obtain ⟨H⟩ := hH
  let he : A ≃ₜ Set.range f := c.isClosedEmbedding.toHomeomorph
  let Hrange : C(I × Set.range f, Z) :=
    H.toContinuousMap.comp ⟨fun p ↦ (p.1, he.symm p.2), by fun_prop⟩
  obtain ⟨G, hG0, hGA⟩ := hHEP.exists_extension F₁.hom Hrange fun a ↦ by
    obtain ⟨_, x, rfl⟩ := a
    change H (0, he.symm (he x)) = F₁ (f x)
    rw [he.symm_apply_apply]
    exact H.apply_zero x
  let F₁' : C(B, Z) := ⟨fun b ↦ G (1, b), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h1 : F₁.hom.Homotopic F₁' :=
    ⟨{ toContinuousMap := G, map_zero_left := hG0, map_one_left := fun _ ↦ rfl }⟩
  have hZall : ∀ (y : Z) (k : ℕ), d ≤ k → Subsingleton (π_ (k + 1) Z y) := fun y k hk ↦ by
    have := hZ (k + 1) (by omega)
    exact (homotopyGroupEquivOfPath (PathConnectedSpace.somePath z₀ y)).subsingleton_congr.mp
      inferInstance
  let e : C(↥(Set.univ : Set B), B) := ⟨Subtype.val, continuous_subtype_val⟩
  let e' : C(B, ↥(Set.univ : Set B)) := ⟨fun b ↦ ⟨b, Set.mem_univ b⟩, by fun_prop⟩
  have h2rel := TauCeti.homotopicRel_base_of_forall_isEmpty_cell
    (C := (Set.univ : Set B)) (D := Set.range f) (d := d)
    (fun r hr ↦ (c.toRelCWComplexCellEquiv r).isEmpty_congr.2 (hc r hr)) hZall
    (f := F₁'.comp e) (g := F₂.hom.comp e) fun b hb ↦ by
      obtain ⟨x, hx⟩ := hb
      change G (1, b.1) = F₂ b.1
      rw [← hx]
      have hga := hGA 1 ⟨f x, Set.mem_range_self x⟩
      change G (1, f x) = H (1, he.symm (he x)) at hga
      rw [hga, he.symm_apply_apply]
      exact H.apply_one x
  have h2 : F₁'.Homotopic F₂.hom := by
    have hp := h2rel.homotopic.comp (ContinuousMap.Homotopic.refl e')
    exact hp
  exact h1.trans h2

private theorem homotopicRel_wedgeBase_of_map_eq {ι : Type} {m : ℕ} {Z : TopCat.{0}} {z₀ : Z}
    (j₁ j₂ : sphereWedge ι (m + 2) ⟶ Z)
    (hj₁ : j₁ (sphereWedgeBase ι (m + 2)) = z₀) (hj₂ : j₂ (sphereWedgeBase ι (m + 2)) = z₀)
    (hpi : ∀ i : ι,
      HomotopyGroup.map j₁.hom hj₁ (⟦sphereWedgeLoop ι (m + 2) i⟧ : π_ (m + 2) _ _) =
        HomotopyGroup.map j₂.hom hj₂ (⟦sphereWedgeLoop ι (m + 2) i⟧ : π_ (m + 2) _ _)) :
    j₁.hom.HomotopicRel j₂.hom {sphereWedgeBase ι (m + 2)} := by
  have hcell (i : ι) :
      Nonempty (((cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ j₁).hom).HomotopyRel
        (cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ j₂).hom
        (Set.range (TopCat.diskBoundaryInclusion.{0} (m + 2)))) := by
    have hi := hpi i
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk] at hi
    obtain ⟨H⟩ := Quotient.exact hi
    let e := diskHomeomorphCube.{0} (m + 2)
    have hval : ∀ (j : sphereWedge ι (m + 2) ⟶ Z) (hj : j (sphereWedgeBase ι (m + 2)) = z₀)
        (d : TopCat.disk.{0} (m + 2)),
        (GenLoop.map j.hom hj (sphereWedgeLoop ι (m + 2) i)) (e d) =
          (cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ j) d := fun j hj d ↦ by
      rw [GenLoop.map_apply, sphereWedgeLoop_apply, e.symm_apply_apply]
      rfl
    exact ⟨{ toFun := fun p ↦ H (p.1, e p.2)
             continuous_toFun := H.continuous.comp (continuous_fst.prodMk (by fun_prop))
             map_zero_left := fun d ↦ (H.apply_zero (e d)).trans (hval j₁ hj₁ d)
             map_one_left := fun d ↦ (H.apply_one (e d)).trans (hval j₂ hj₂ d)
             prop' := fun t d hd ↦
               (H.eq_fst t ((diskHomeomorphCube_mem_boundary_iff d).2 hd)).trans (hval j₁ hj₁ d) }⟩
  let H : ∀ i : ι,
      ((cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ j₁).hom).HomotopyRel
        (cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ j₂).hom
        (Set.range (TopCat.diskBoundaryInclusion.{0} (m + 2))) := fun i ↦ (hcell i).some
  let constPath : TopCat.of PUnit.{1} ⟶ TopCat.of C(I, Z) :=
    TopCat.ofHom (ContinuousMap.const _ (ContinuousMap.const I z₀))
  let F : ι → (TopCat.disk.{0} (m + 2) ⟶ TopCat.of C(I, Z)) :=
    fun i ↦ TopCat.ofHom ((H i).toContinuousMap.comp ContinuousMap.prodSwap).curry
  have hcompat (i : ι) :
      sphereWedgeAttachingMap ι (m + 2) i ≫ constPath =
        TopCat.diskBoundaryInclusion.{0} (m + 2) ≫ F i := by
    ext s t
    change z₀ = H i (t, TopCat.diskBoundaryInclusion.{0} (m + 2) s)
    have h0 := (H i).prop' t _ ⟨s, rfl⟩
    have hinit : (cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ j₁)
        (TopCat.diskBoundaryInclusion.{0} (m + 2) s) = z₀ := by
      rw [← ConcreteCategory.comp_apply, ← Category.assoc, ← cellAttachment_boundary]
      simpa [sphereWedgeBase_def] using hj₁
    exact (h0.trans hinit).symm
  let liftMap := cellAttachmentLift (sphereWedgeAttachingMap ι (m + 2)) constPath F hcompat
  let G : C(I × sphereWedge ι (m + 2), Z) :=
    (ContinuousMap.uncurry liftMap.hom).comp ContinuousMap.prodSwap
  have hslice (t : I) (g : sphereWedge ι (m + 2) ⟶ Z) (hg : g (sphereWedgeBase ι (m + 2)) = z₀)
      (hgd : ∀ i d,
        H i (t, d) = (cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ g) d) :
      TopCat.ofHom ⟨fun w ↦ G (t, w), G.continuous.comp (continuous_const.prodMk continuous_id)⟩ =
        g := by
    refine (cellAttachmentAttachCells (sphereWedgeAttachingMap ι (m + 2))).hom_ext ?_ fun i ↦ ?_
    · ext ⟨⟩
      conv_rhs => rw [ConcreteCategory.comp_apply, ← sphereWedgeBase_def]
      exact (DFunLike.congr_fun (ConcreteCategory.congr_hom
        (cellAttachmentIncl_lift (sphereWedgeAttachingMap ι (m + 2)) constPath F hcompat)
        PUnit.unit) t).trans hg.symm
    · rw [congrArg (· ≫ _) (cellAttachmentAttachCells_cell (sphereWedgeAttachingMap ι (m + 2)) i),
        congrArg (· ≫ _) (cellAttachmentAttachCells_cell (sphereWedgeAttachingMap ι (m + 2)) i)]
      ext d
      exact (DFunLike.congr_fun (ConcreteCategory.congr_hom
        (cellAttachmentCell_lift (sphereWedgeAttachingMap ι (m + 2)) constPath F hcompat i) d)
        t).trans (hgd i d)
  exact ⟨{
    toContinuousMap := G
    map_zero_left := ConcreteCategory.congr_hom (hslice 0 j₁ hj₁ fun i d ↦ (H i).apply_zero d)
    map_one_left := ConcreteCategory.congr_hom (hslice 1 j₂ hj₂ fun i d ↦ (H i).apply_one d)
    prop' := fun t w hw ↦ by
      obtain rfl := Set.mem_singleton_iff.1 hw
      conv_lhs => rw [sphereWedgeBase_def]
      have h := ConcreteCategory.congr_hom
        (cellAttachmentIncl_lift (sphereWedgeAttachingMap ι (m + 2)) constPath F hcompat)
        PUnit.unit
      exact (DFunLike.congr_fun h t).trans hj₁.symm }⟩

private theorem hasWeightRangeExp_transfer_span {C X F : TopCat.{0}}
    (u : C ⟶ X) (v : C ⟶ F) (hu : u.hom.IsWeakHomotopyEquivalence)
    (hv : v.hom.IsWeakHomotopyEquivalence)
    (p : C ⟶ C) (ψ : X ⟶ X) (φ : F ⟶ F)
    (hu_hom : (p ≫ u).hom.Homotopic (u ≫ ψ).hom)
    (hv_hom : (p ≫ v).hom.Homotopic (v ≫ φ).hom)
    {k : ℤ} {a b e q : ℕ}
    (hX : SerrePowerWeight.HasWeightRangeExp (singularHomologyIntMap q ψ) k a b e) :
    SerrePowerWeight.HasWeightRangeExp (singularHomologyIntMap q φ) k a b e := by
  have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map u) :=
    hu.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) q
  have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map v) :=
    hv.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) q
  have hu_comm : (singularHomologyIntMap q u).comp (singularHomologyIntMap q p) =
      (singularHomologyIntMap q ψ).comp (singularHomologyIntMap q u) := by
    rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp]
    exact singularHomologyIntMap_congr_homotopic q hu_hom
  have hv_comm : (singularHomologyIntMap q v).comp (singularHomologyIntMap q p) =
      (singularHomologyIntMap q φ).comp (singularHomologyIntMap q v) := by
    rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp]
    exact singularHomologyIntMap_congr_homotopic q hv_hom
  have hC : SerrePowerWeight.HasWeightRangeExp (singularHomologyIntMap q p) k a b e :=
    hX.of_injective (singularHomologyIntMap q u)
      ((ModuleCat.mono_iff_injective
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map u)).1
        inferInstance) hu_comm
  exact hC.of_surjective (singularHomologyIntMap q v)
    ((ModuleCat.epi_iff_surjective
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map v)).1
      inferInstance) hv_comm

private theorem fundamentalGroup_mapOfEq_eq_zpow {Y : TopCat.{0}} {y₀ : Y} (f : Y ⟶ Y)
    (hf : f y₀ = y₀) (k : ℤ)
    (hact : ∀ a : π_ 1 Y y₀, HomotopyGroup.map f.hom hf a = a ^ k)
    (c : FundamentalGroup Y y₀) :
    FundamentalGroup.mapOfEq f.hom hf c = c ^ k := by
  obtain ⟨a, rfl⟩ := HomotopyGroup.pi1MulEquivFundamentalGroup.surjective c
  rw [← map_zpow, ← hact a]
  exact (HomotopyGroup.pi1EquivFundamentalGroup_map f.hom hf a).symm

private theorem hasWeightRangeExp_eilenbergMacLane_one {G : Type} [CommGroup G]
    {F : TopCat.{0}} {y₀ : F} (hF : IsEilenbergMacLaneSpace G 1 F y₀)
    (φ : F ⟶ F) (hφ : φ y₀ = y₀) (k : ℤ)
    (hact : ∀ a : π_ 1 F y₀, HomotopyGroup.map φ.hom hφ a = a ^ k)
    {q : ℕ} (hq : 1 < q) :
    SerrePowerWeight.HasWeightRangeExp (singularHomologyIntMap q φ) k 2 q (q + 1) := by
  let X := emBarSpace G 1
  let x₀ := emBarBasepoint G 1
  let ψ := emBarPowerMap G 1 k
  have hX : IsEilenbergMacLaneSpace G 1 X x₀ := isEilenbergMacLaneSpace_emBarSpace G 1
  have hX₁ : IsEilenbergMacLaneSpaceOne G X x₀ := isEilenbergMacLaneSpace_one_iff.1 hX
  have hF₁ : IsEilenbergMacLaneSpaceOne G F y₀ := isEilenbergMacLaneSpace_one_iff.1 hF
  obtain ⟨R, -, -, hC⟩ := exists_isEilenbergMacLaneSpaceOne_cellularClassifyingSpace G
  let C : TopCat.{0} := cellularClassifyingSpace R
  let c₀ : C := cellularClassifyingSpaceBasepoint R
  obtain ⟨eC⟩ := hC.nonempty_fundamentalGroupMulEquiv
  obtain ⟨eX⟩ := hX₁.nonempty_fundamentalGroupMulEquiv
  obtain ⟨eF⟩ := hF₁.nonempty_fundamentalGroupMulEquiv
  let powHom : FundamentalGroup C c₀ →* FundamentalGroup C c₀ :=
    { toFun := fun a ↦ a ^ k
      map_one' := one_zpow k
      map_mul' := fun a b ↦ eC.injective (by rw [map_mul, map_zpow, map_zpow, map_zpow,
        map_mul, mul_zpow]) }
  obtain ⟨p, hp, hpπ⟩ := exists_mapOfEq_cellularClassifyingSpace R
    (fun j hj ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
      exact hC.isAspherical.subsingleton_homotopyGroup r) powHom
  obtain ⟨u, hu, huπ⟩ := exists_mapOfEq_cellularClassifyingSpace R
    (fun j hj ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
      exact hX₁.isAspherical.subsingleton_homotopyGroup r) (eC.trans eX.symm).toMonoidHom
  obtain ⟨v, hv, hvπ⟩ := exists_mapOfEq_cellularClassifyingSpace R
    (fun j hj ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
      exact hF₁.isAspherical.subsingleton_homotopyGroup r) (eC.trans eF.symm).toMonoidHom
  have hu_whe : u.IsWeakHomotopyEquivalence :=
    (hC.isAspherical.isWeakHomotopyEquivalence_iff hX₁.isAspherical hu).2
      (huπ ▸ (eC.trans eX.symm).bijective)
  have hv_whe : v.IsWeakHomotopyEquivalence :=
    (hC.isAspherical.isWeakHomotopyEquivalence_iff hF₁.isAspherical hv).2
      (hvπ ▸ (eC.trans eF.symm).bijective)
  have hu_hom : (TopCat.ofHom p ≫ TopCat.ofHom u).hom.Homotopic
      (TopCat.ofHom u ≫ ψ).hom :=
    (homotopicRel_of_mapOfEq_eq_cellularClassifyingSpace R
      (fun z j ↦ (hX₁.isAspherical.of_basepoint z).subsingleton_homotopyGroup j)
      (show (u.comp p) c₀ = x₀ by
        change u (p (cellularClassifyingSpaceBasepoint R)) = x₀
        rw [hp, hu])
      (show (ψ.hom.comp u) c₀ = x₀ by
        change ψ (u (cellularClassifyingSpaceBasepoint R)) = x₀
        rw [hu]
        exact emBarPowerMap_basepoint G 1 k)
      (MonoidHom.ext fun a ↦ by
        rw [← FundamentalGroup.mapOfEq_comp u p hp hu,
          ← FundamentalGroup.mapOfEq_comp ψ.hom u hu (emBarPowerMap_basepoint G 1 k), hpπ]
        change FundamentalGroup.mapOfEq u hu (a ^ k) =
          FundamentalGroup.mapOfEq ψ.hom (emBarPowerMap_basepoint G 1 k)
            (FundamentalGroup.mapOfEq u hu a)
        rw [map_zpow, fundamentalGroup_mapOfEq_eq_zpow ψ (emBarPowerMap_basepoint G 1 k) k
          (homotopyGroupMap_emBarPowerMap G 1 k)])).homotopic
  have hv_hom : (TopCat.ofHom p ≫ TopCat.ofHom v).hom.Homotopic
      (TopCat.ofHom v ≫ φ).hom :=
    (homotopicRel_of_mapOfEq_eq_cellularClassifyingSpace R
      (fun z j ↦ (hF₁.isAspherical.of_basepoint z).subsingleton_homotopyGroup j)
      (show (v.comp p) c₀ = y₀ by
        change v (p (cellularClassifyingSpaceBasepoint R)) = y₀
        rw [hp, hv])
      (show (φ.hom.comp v) c₀ = y₀ by
        change φ (v (cellularClassifyingSpaceBasepoint R)) = y₀
        rw [hv, hφ])
      (MonoidHom.ext fun a ↦ by
        rw [← FundamentalGroup.mapOfEq_comp v p hp hv,
          ← FundamentalGroup.mapOfEq_comp φ.hom v hv hφ, hpπ]
        change FundamentalGroup.mapOfEq v hv (a ^ k) =
          FundamentalGroup.mapOfEq φ.hom hφ (FundamentalGroup.mapOfEq v hv a)
        rw [map_zpow, fundamentalGroup_mapOfEq_eq_zpow φ hφ k hact])).homotopic
  exact hasWeightRangeExp_transfer_span (TopCat.ofHom u) (TopCat.ofHom v) hu_whe hv_whe
    (TopCat.ofHom p) ψ φ hu_hom hv_hom
    (hasWeightRangeExp_singularHomologyIntMap_emBarPowerMap G k le_rfl hq)

private theorem hasWeightRangeExp_eilenbergMacLane_succ_succ {m : ℕ} {G : Type} [CommGroup G]
    {F : TopCat.{0}} {y₀ : F} (hF : IsEilenbergMacLaneSpace G (m + 2) F y₀)
    (φ : F ⟶ F) (hφ : φ y₀ = y₀) (k : ℤ)
    (hact : ∀ a : π_ (m + 2) F y₀, HomotopyGroup.map φ.hom hφ a = a ^ k)
    {q : ℕ} (hq : m + 2 < q) :
    SerrePowerWeight.HasWeightRangeExp (singularHomologyIntMap q φ) k 2 q (q + 1) := by
  let A := Additive G
  let X := emBarSpace G (m + 2)
  let x₀ := emBarBasepoint G (m + 2)
  let ψX := emBarPowerMap G (m + 2) k
  have hX : IsEilenbergMacLaneSpace G (m + 2) X x₀ := isEilenbergMacLaneSpace_emBarSpace G (m + 2)
  have _ : PathConnectedSpace X := hX.pathConnectedSpace
  have _ : PathConnectedSpace F := hF.pathConnectedSpace
  obtain ⟨ψ, hψ⟩ := TauCeti.EilenbergMacLane.exists_surjective_singularHomology_wedge A m
  let W := sphereWedge A (m + 2)
  let w₀ := sphereWedgeBase A (m + 2)
  let P := TauCeti.EilenbergMacLane.presentation A m ψ
  let jW : W ⟶ P := cellAttachmentIncl (TauCeti.EilenbergMacLane.relationAttach A m ψ)
  let p₀ : P := TauCeti.EilenbergMacLane.presentationBase A m ψ
  let K := killHomotopyGroups (m + 3) P p₀
  let jP : P ⟶ K := killHomotopyGroupsIncl (m + 3) P p₀
  let k₀ : K := jP p₀
  have hK : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) K k₀ :=
    TauCeti.EilenbergMacLane.isEilenbergMacLaneSpace_killHomotopyGroups_presentation A m ψ hψ
  let eAG : G ≃* Multiplicative A :=
    { toEquiv := Additive.ofMul.trans Multiplicative.ofAdd, map_mul' := fun _ _ ↦ rfl }
  obtain ⟨eX⟩ := hX.nonempty_homotopyGroupMulEquiv
  obtain ⟨eF⟩ := hF.nonempty_homotopyGroupMulEquiv
  obtain ⟨u, hu, -, hu_whe⟩ :=
    hX.exists_isWeakHomotopyEquivalence_killHomotopyGroups (eX.trans eAG) hψ
  obtain ⟨v, hv, -, hv_whe⟩ :=
    hF.exists_isWeakHomotopyEquivalence_killHomotopyGroups (eF.trans eAG) hψ
  -- Construct `p_k : K ⟶ K` fixing `k₀` and inducing `a ↦ a ^ k` on `π_{m+2}(K, k₀)`.
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj (ModuleCat.of ℤ ℤ)
  have hker := TauCeti.EilenbergMacLane.ker_singularHomologyMap_presentation A m ψ
  have hsurjW := TauCeti.surjective_singularHomologyMap_cellAttachmentIncl
    (TauCeti.EilenbergMacLane.relationAttach A m ψ) ℤ
  have hwell : ∀ w₁ w₂ : H.obj W, ψ w₁ = ψ w₂ →
      (H.map (jW ≫ jP)).hom w₁ = (H.map (jW ≫ jP)).hom w₂ := fun w₁ w₂ h ↦ by
    have hsub : w₁ - w₂ ∈ LinearMap.ker (H.map jW).hom := by
      rw [hker, LinearMap.mem_ker, map_sub, h, sub_self]
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    have h0 : (H.map jW).hom w₁ = (H.map jW).hom w₂ :=
      sub_eq_zero.1 (by
        rw [← map_sub]
        exact hsub)
    rw [h0]
  let θ_id : A →ₗ[ℤ] H.obj K :=
    { toFun := fun a ↦ (H.map (jW ≫ jP)).hom (hψ a).choose
      map_add' := fun a b ↦ by
        rw [← map_add]
        exact hwell _ _ (by rw [(hψ (a + b)).choose_spec, map_add,
          (hψ a).choose_spec, (hψ b).choose_spec])
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, ← LinearMap.map_smul]
        exact hwell _ _ (by
          rw [(hψ (c • a)).choose_spec, LinearMap.map_smul, (hψ a).choose_spec]) }
  have hθ_id : ∀ w : H.obj W, θ_id (ψ w) = (H.map (jW ≫ jP)).hom w := fun w ↦
    hwell _ _ (hψ (ψ w)).choose_spec
  let θ_k : A →ₗ[ℤ] H.obj K :=
    { toFun := fun a ↦ k • θ_id a
      map_add' := fun a b ↦ by rw [map_add, zsmul_add]
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, LinearMap.map_smul]
        have hc1 : ∀ x : H.obj K,
            @HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ (H.obj K).isModule.toSMul) c x = c • x :=
          fun x ↦ by simpa only [Int.cast_id] using Int.cast_smul_eq_zsmul ℤ c x
        rw [hc1, hc1, ← mul_zsmul, ← mul_zsmul, mul_comm] }
  have hK_conn : ∀ r < m + 2, Subsingleton (π_ r K k₀) :=
    fun r hr ↦ hK.subsingleton_homotopyGroup hr.ne
  obtain ⟨fP, hfP0, hfPH⟩ :=
    TauCeti.EilenbergMacLane.exists_singularHomologyMap_cellAttachmentIncl_comp_eq
      (ψ := ψ) hK_conn θ_k
  obtain ⟨pk, hpk_comp⟩ := fP.exists_killHomotopyGroupsIncl_comp_eq (n := m + 3)
    fun r hr ↦ by
      rw [hfP0]
      exact hK.subsingleton_homotopyGroup (by omega)
  have hpk0 : pk k₀ = k₀ := (ConcreteCategory.congr_hom hpk_comp p₀).trans hfP0
  have hpk_act : ∀ a : π_ (m + 2) K k₀, HomotopyGroup.map pk.hom hpk0 a = a ^ k := by
    have hP_H : ∀ y : H.obj P, (H.map (jP ≫ pk)).hom y = k • (H.map jP).hom y := fun y ↦ by
      obtain ⟨w, rfl⟩ := hsurjW y
      calc (H.map (jP ≫ pk)).hom ((H.map jW).hom w)
          = (H.map (jW ≫ jP ≫ pk)).hom w := by
              simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
        _ = (H.map (jW ≫ fP)).hom w := by rw [hpk_comp]
        _ = θ_k (ψ w) := LinearMap.congr_fun hfPH w
        _ = k • (H.map (jW ≫ jP)).hom w := by
              change k • θ_id (ψ w) = _
              rw [hθ_id w]
        _ = k • (H.map jP).hom ((H.map jW).hom w) := by
              rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    let hP_hur := HomotopyGroup.hurewiczAddEquiv
      (TauCeti.EilenbergMacLane.subsingleton_homotopyGroup_presentation A m ψ)
    let hK_hur := HomotopyGroup.hurewiczAddEquiv hK_conn
    intro a
    obtain ⟨b, rfl⟩ := TauCeti.surjective_homotopyGroupMap_killHomotopyGroupsIncl (m + 3) P p₀
      (N := Fin (m + 2)) a
    apply Additive.ofMul.injective
    apply hK_hur.injective
    have h1 : hK_hur (Additive.ofMul (HomotopyGroup.map pk.hom hpk0
        (HomotopyGroup.map jP.hom rfl b))) =
        (H.map (jP ≫ pk)).hom (hP_hur (Additive.ofMul b)) := by
      rw [HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom,
        HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom,
        HomotopyGroup.map_comp_apply, HomotopyGroup.hurewiczIntHom_map]
      rfl
    have h2 : hK_hur (Additive.ofMul (HomotopyGroup.map jP.hom rfl b)) =
        (H.map jP).hom (hP_hur (Additive.ofMul b)) := by
      rw [HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom,
        HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom,
        HomotopyGroup.hurewiczIntHom_map]
      rfl
    rw [h1, hP_H, ← h2, ← map_zsmul, ofMul_zpow]
  -- Uniqueness up to homotopy for maps `K ⟶ Z` into any `K(G, m + 2)` agreeing on `π_{m+2}`.
  have huniq : ∀ {Z : TopCat.{0}} [PathConnectedSpace Z] {z₀ : Z}
      (_ : ∀ r, m + 3 ≤ r → Subsingleton (π_ r Z z₀))
      (F₁ F₂ : K ⟶ Z) (hF₁ : F₁ k₀ = z₀) (hF₂ : F₂ k₀ = z₀),
      (∀ a : π_ (m + 2) K k₀, HomotopyGroup.map F₁.hom hF₁ a = HomotopyGroup.map F₂.hom hF₂ a) →
      F₁.hom.Homotopic F₂.hom := by
    intro Z _ z₀ hZ F₁ F₂ hF₁ hF₂ hFeq
    have hW_hom : (jW ≫ (jP ≫ F₁)).hom.Homotopic (jW ≫ (jP ≫ F₂)).hom :=
      (homotopicRel_wedgeBase_of_map_eq (jW ≫ jP ≫ F₁) (jW ≫ jP ≫ F₂) hF₁ hF₂ fun i ↦ by
        let γ : π_ (m + 2) W w₀ := ⟦sphereWedgeLoop A (m + 2) i⟧
        have hm1 : HomotopyGroup.map (jW ≫ jP ≫ F₁).hom hF₁ γ =
            HomotopyGroup.map F₁.hom hF₁ (HomotopyGroup.map (jW ≫ jP).hom rfl γ) :=
          (HomotopyGroup.map_comp_apply F₁.hom hF₁ (jW ≫ jP).hom rfl γ).symm
        have hm2 : HomotopyGroup.map (jW ≫ jP ≫ F₂).hom hF₂ γ =
            HomotopyGroup.map F₂.hom hF₂ (HomotopyGroup.map (jW ≫ jP).hom rfl γ) :=
          (HomotopyGroup.map_comp_apply F₂.hom hF₂ (jW ≫ jP).hom rfl γ).symm
        exact hm1.trans ((hFeq _).trans hm2.symm)).homotopic
    let cP :=
      (cellAttachmentAttachCells
        (TauCeti.EilenbergMacLane.relationAttach A m ψ)).toRelativeCWComplex
    have hP_hom : (jP ≫ F₁).hom.Homotopic (jP ≫ F₂).hom :=
      homotopic_of_relativeCWComplex_homotopic cP (d := m + 2)
        (fun r hr ↦
          HomotopicalAlgebra.AttachCells.isEmpty_toRelativeCWComplex_attachCells_ι
            _ (by omega) _) hZ hW_hom
    exact homotopic_of_relativeCWComplex_homotopic
      (killHomotopyGroupsRelativeCWComplex (m + 3) P p₀) (d := m + 2)
      (fun r hr ↦ isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι (m + 3) P p₀ (by omega))
      hZ hP_hom
  have hu' : u k₀ = x₀ := hu
  have hv' : v k₀ = y₀ := hv
  have hpku : (pk ≫ u) k₀ = x₀ := by
    change u (pk k₀) = x₀
    rw [hpk0, hu']
  have huψ : (u ≫ ψX) k₀ = x₀ := by
    change ψX (u k₀) = x₀
    rw [hu']
    exact emBarPowerMap_basepoint G (m + 2) k
  have hpkv : (pk ≫ v) k₀ = y₀ := by
    change v (pk k₀) = y₀
    rw [hpk0, hv']
  have hvφ : (v ≫ φ) k₀ = y₀ := by
    change φ (v k₀) = y₀
    rw [hv', hφ]
  have hu_hom : (pk ≫ u).hom.Homotopic (u ≫ ψX).hom :=
    huniq (fun r hr ↦ hX.subsingleton_homotopyGroup (by omega)) (pk ≫ u) (u ≫ ψX)
      hpku huψ fun a ↦ by
        rw [show HomotopyGroup.map (pk ≫ u).hom hpku a =
            HomotopyGroup.map u.hom hu' (HomotopyGroup.map pk.hom hpk0 a) from
          (HomotopyGroup.map_comp_apply u.hom hu' pk.hom hpk0 a).symm,
          show HomotopyGroup.map (u ≫ ψX).hom huψ a =
            HomotopyGroup.map ψX.hom (emBarPowerMap_basepoint G (m + 2) k)
              (HomotopyGroup.map u.hom hu' a) from
          (HomotopyGroup.map_comp_apply ψX.hom (emBarPowerMap_basepoint G (m + 2) k)
            u.hom hu' a).symm,
          hpk_act a, homotopyGroupMap_emBarPowerMap G (m + 2) k,
          ← HomotopyGroup.mapHom_apply, map_zpow, HomotopyGroup.mapHom_apply]
  have hv_hom : (pk ≫ v).hom.Homotopic (v ≫ φ).hom :=
    huniq (fun r hr ↦ hF.subsingleton_homotopyGroup (by omega)) (pk ≫ v) (v ≫ φ)
      hpkv hvφ fun a ↦ by
        rw [show HomotopyGroup.map (pk ≫ v).hom hpkv a =
            HomotopyGroup.map v.hom hv' (HomotopyGroup.map pk.hom hpk0 a) from
          (HomotopyGroup.map_comp_apply v.hom hv' pk.hom hpk0 a).symm,
          show HomotopyGroup.map (v ≫ φ).hom hvφ a =
            HomotopyGroup.map φ.hom hφ (HomotopyGroup.map v.hom hv' a) from
          (HomotopyGroup.map_comp_apply φ.hom hφ v.hom hv' a).symm,
          hpk_act a, hact, ← HomotopyGroup.mapHom_apply, map_zpow, HomotopyGroup.mapHom_apply]
  exact hasWeightRangeExp_transfer_span u v hu_whe hv_whe pk ψX φ hu_hom hv_hom
    (hasWeightRangeExp_singularHomologyIntMap_emBarPowerMap G k (by omega) hq)

/-! ### 3. Unconditional Topological Eilenberg–Mac Lane Power-Weight Theorems -/

/-- **Unconditional Topological Eilenberg–Mac Lane Power-Weight Theorem**:
for every `n ≥ 1`, every commutative group `G` (without finite-generation assumptions), every
topological Eilenberg–Mac Lane space `IsEilenbergMacLaneSpace G n F y₀` (without Hausdorff or CW
assumptions), every integer `k : ℤ`, every based self-map `φ : F ⟶ F` inducing `a ↦ a ^ k` on
`π_n(F, y₀)`, and every degree `q > n`, the induced endomorphism `singularHomologyIntMap q φ` on
`H_q(F; ℤ)` satisfies `(∏_{w=2}^q (φ_* - k^w))^(q + 1) = 0`. -/
theorem hasWeightRangeExp_singularHomologyIntMap_eilenbergMacLane
    {n : ℕ} [NeZero n] {G : Type u} [CommGroup G] {F : TopCat.{0}} {y₀ : F}
    (hF : IsEilenbergMacLaneSpace G n F y₀)
    (φ : F ⟶ F) (hφ : φ y₀ = y₀) (k : ℤ)
    (hact : ∀ a : π_ n F y₀, HomotopyGroup.map φ.hom hφ a = a ^ k)
    {q : ℕ} (hq : n < q) :
    SerrePowerWeight.HasWeightRangeExp (singularHomologyIntMap q φ) k 2 q (q + 1) := by
  obtain ⟨e⟩ := hF.nonempty_homotopyGroupMulEquiv
  let inst : CommGroup (π_ n F y₀) :=
    { (inferInstance : Group (π_ n F y₀)) with
      mul_comm := fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm]) }
  have hF0 : IsEilenbergMacLaneSpace (π_ n F y₀) n F y₀ :=
    isEilenbergMacLaneSpace_iff.2
      ⟨hF.pathConnectedSpace, fun r _ hrm ↦ hF.subsingleton_homotopyGroup hrm, ⟨MulEquiv.refl _⟩⟩
  rcases n with _ | n'
  · exact (NeZero.ne 0 rfl).elim
  · rcases n' with _ | m
    · exact @hasWeightRangeExp_eilenbergMacLane_one (π_ 1 F y₀) inst _ _ hF0 φ hφ k hact q hq
    · exact @hasWeightRangeExp_eilenbergMacLane_succ_succ m (π_ (m + 2) F y₀) inst _ _ hF0 φ hφ
        k hact q hq

/-- Operator-equation form of `hasWeightRangeExp_singularHomologyIntMap_eilenbergMacLane` using
`weightAnnPoly ℤ k q`. -/
theorem aeval_weightAnnPoly_singularHomologyIntMap_eilenbergMacLane_pow_eq_zero
    {n : ℕ} [NeZero n] {G : Type u} [CommGroup G] {F : TopCat.{0}} {y₀ : F}
    (hF : IsEilenbergMacLaneSpace G n F y₀)
    (φ : F ⟶ F) (hφ : φ y₀ = y₀) (k : ℤ)
    (hact : ∀ a : π_ n F y₀, HomotopyGroup.map φ.hom hφ a = a ^ k)
    {q : ℕ} (hq : n < q) :
    (Polynomial.aeval (singularHomologyIntMap q φ) (weightAnnPoly ℤ k q)) ^ (q + 1) = 0 :=
  LinearMap.ext fun x ↦
    hasWeightRangeExp_singularHomologyIntMap_eilenbergMacLane hF φ hφ k hact hq x

/-- Operator-equation form of `hasWeightRangeExp_singularHomologyIntMap_eilenbergMacLane` using
`higherWeightPoly k (q - 1)`. -/
theorem aeval_higherWeightPoly_singularHomologyIntMap_eilenbergMacLane_pow_eq_zero
    {n : ℕ} [NeZero n] {G : Type u} [CommGroup G] {F : TopCat.{0}} {y₀ : F}
    (hF : IsEilenbergMacLaneSpace G n F y₀)
    (φ : F ⟶ F) (hφ : φ y₀ = y₀) (k : ℤ)
    (hact : ∀ a : π_ n F y₀, HomotopyGroup.map φ.hom hφ a = a ^ k)
    {q : ℕ} (hq : n < q) :
    (Polynomial.aeval (singularHomologyIntMap q φ) (higherWeightPoly k (q - 1))) ^ (q + 1) = 0 := by
  have hpoly : higherWeightPoly k (q - 1) = weightPoly k 2 q := by
    rw [← weightPoly_two_succ]
    congr 1
    have := NeZero.pos n
    omega
  rw [hpoly]
  exact LinearMap.ext fun x ↦
    hasWeightRangeExp_singularHomologyIntMap_eilenbergMacLane hF φ hφ k hact hq x

/-! ### 4. Concrete Topological Ground Checks and Sharpness -/

/-- **Topological ground check (`K(ℤ/5, 1)` at `q = 3`)**: the integral singular homology
`H₃(emBarSpace (Multiplicative (ZMod 5)) 1; ℤ)` is nontrivial, `(ψ_k)_* = k² • id`,
`(ψ_2)_* - 2 • id ≠ 0`, and `weightPoly 2 2 3` annihilates `(ψ_2)_*`. -/
theorem emBarSpace_zmod_five_one_three_ground :
    Nontrivial (singularHomologyInt 3 (emBarSpace (Multiplicative (ZMod 5)) 1)) ∧
    (∀ k : ℤ, singularHomologyIntMap 3 (emBarPowerMap (Multiplicative (ZMod 5)) 1 k) =
      (k ^ 2 : ℤ) • LinearMap.id) ∧
    singularHomologyIntMap 3 (emBarPowerMap (Multiplicative (ZMod 5)) 1 2) -
      (2 : ℤ) • LinearMap.id ≠ 0 ∧
    SerrePowerWeight.HasWeightRangeExp
      (singularHomologyIntMap 3 (emBarPowerMap (Multiplicative (ZMod 5)) 1 2)) 2 2 3 4 := by
  obtain ⟨hnt, hact, hne, _⟩ := emBar_zmod_five_one_three_ground
  let e := SSet.homologyToTopSingularHomologyIso (emBarSSet (Multiplicative (ZMod 5)) 1)
    (ModuleCat.of ℤ ℤ) 3
  have hact' : ∀ k : ℤ,
      singularHomologyIntMap 3 (emBarPowerMap (Multiplicative (ZMod 5)) 1 k) =
        (k ^ 2 : ℤ) • LinearMap.id := fun k ↦ by
    have hnat := SSet.homologyMap_comp_homologyToTopSingularHomologyIso_hom
      (simplicialPowerMap (emBar (Multiplicative (ZMod 5)) 1) k) (ModuleCat.of ℤ ℤ) 3
    have hk : emBarPowerHomologyMap ℤ (Multiplicative (ZMod 5)) 1 k 3 = (k ^ 2 : ℤ) • 𝟙 _ := hact k
    change emBarPowerHomologyMap ℤ (Multiplicative (ZMod 5)) 1 k 3 ≫ e.hom =
      e.hom ≫ _ at hnat
    rw [hk, Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id e.hom,
      ← Preadditive.comp_zsmul] at hnat
    have heq := (cancel_epi e.hom).1 hnat.symm
    exact congrArg ModuleCat.Hom.hom heq
  refine ⟨?_, hact', ?_,
    hasWeightRangeExp_singularHomologyIntMap_emBarPowerMap (Multiplicative (ZMod 5)) 2
      le_rfl (by omega)⟩
  · obtain ⟨x, y, hxy⟩ := hnt
    exact ⟨⟨e.hom.hom x, e.hom.hom y, fun h ↦
      hxy ((ModuleCat.mono_iff_injective e.hom).1 inferInstance h)⟩⟩
  · intro hsub
    apply hne
    have hnat : emBarPowerHomologyMap ℤ (Multiplicative (ZMod 5)) 1 2 3 ≫ e.hom =
        e.hom ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).map
          (emBarPowerMap (Multiplicative (ZMod 5)) 1 2) :=
      SSet.homologyMap_comp_homologyToTopSingularHomologyIso_hom
        (simplicialPowerMap (emBar (Multiplicative (ZMod 5)) 1) 2) (ModuleCat.of ℤ ℤ) 3
    have hsub' : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).map
        (emBarPowerMap (Multiplicative (ZMod 5)) 1 2) - (2 : ℤ) • 𝟙 _) = 0 :=
      ModuleCat.hom_ext hsub
    have hc : (emBarPowerHomologyMap ℤ (Multiplicative (ZMod 5)) 1 2 3 - (2 : ℤ) • 𝟙 _) ≫
        e.hom = 0 := by
      rw [Preadditive.sub_comp, Preadditive.zsmul_comp, Category.id_comp, hnat]
      nth_rw 2 [← Category.comp_id e.hom]
      rw [← Preadditive.comp_zsmul, ← Preadditive.comp_sub, hsub', Limits.comp_zero]
    exact (cancel_mono e.hom).1 (hc.trans (Limits.zero_comp).symm)

/-- **Topological sharpness (`q = n = 1` on `K(ℤ, 1)`)**: `H₁(emBarSpace (Multiplicative ℤ) 1; ℤ)`
is nontrivial and `(ψ_k)_* = k • id` has pure weight `1`, so `q > n` cannot be relaxed. -/
theorem emBarSpace_int_one_one_sharp :
    Nontrivial (singularHomologyInt 1 (emBarSpace (Multiplicative ℤ) 1)) ∧
    ∀ k : ℤ, singularHomologyIntMap 1 (emBarPowerMap (Multiplicative ℤ) 1 k) =
      k • LinearMap.id := by
  obtain ⟨hnt, hact, _⟩ := emBar_int_one_ground
  let e := SSet.homologyToTopSingularHomologyIso (emBarSSet (Multiplicative ℤ) 1)
    (ModuleCat.of ℤ ℤ) 1
  refine ⟨?_, fun k ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := hnt
    exact ⟨⟨e.hom.hom x, e.hom.hom y, fun h ↦
      hxy ((ModuleCat.mono_iff_injective e.hom).1 inferInstance h)⟩⟩
  · have hnat := SSet.homologyMap_comp_homologyToTopSingularHomologyIso_hom
      (simplicialPowerMap (emBar (Multiplicative ℤ) 1) k) (ModuleCat.of ℤ ℤ) 1
    change emBarPowerHomologyMap ℤ (Multiplicative ℤ) 1 k 1 ≫ e.hom = e.hom ≫ _ at hnat
    rw [hact k, Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id e.hom,
      ← Preadditive.comp_zsmul] at hnat
    exact congrArg ModuleCat.Hom.hom ((cancel_epi e.hom).1 hnat.symm)

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
