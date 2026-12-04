/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Torsion
public import TauCeti.AlgebraicTopology.EilenbergMacLane.UniquelyDivisible
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.SerreClass.Torsion
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ZModCoefficientSequence
public import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
public import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.MappingPath.PathFibration

import Mathlib.Data.Nat.Prime.Basic
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.EilenbergMacLane.LoopSpace
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute

/-!
# Serre's Torsion Whitehead Tower, Mod-`ℓ` Vanishing, and Primary Decomposition

Develops the Whitehead-tower propagation machinery for torsion and uniquely `ℓ`-divisible
homotopy/homology groups together with the torsion primary decomposition needed to assemble exact
cardinalities of torsion homotopy groups prime by prime:

1. **Torsion & Uniquely `m`-Divisible Whitehead Towers**:
   * `isAddTorsion_singularHomology_eilenbergMacLane`: for every torsion abelian group `A` and
     every `K(A, n)` (`n ≥ 1`), every positive-degree integral singular homology group
     `H_{k+1}(K(A, n); ℤ)` is torsion.
   * `isAddTorsion_singularHomology_of_simplyConnected_torsion_homotopy` and
     `isAddTorsion_homotopyGroup_of_simplyConnected_torsion_homology`: both directions of Serre's
     torsion Whitehead tower for simply connected spaces.
   * `subsingleton_singularHomology_of_simplyConnected_bijective_zsmul`: for any commutative
     semisimple ring `k` with `(m : k) = 0`, if `× m` is bijective on all `π_{n+2}(X, x)` of a
     simply connected space `X`, then `H_{j+1}(X; k) = 0` for all `j`.
2. **General-Prime Mod-`ℓ` Vanishing**:
   * Generalizes `TauCeti.AlgebraicTopology.Homotopy.ModTwoVanishing` from `2` to every prime `ℓ`:
     if `Y` is simply connected and `H_{i+1}(Y; 𝔽_ℓ) = 0` for all `i`, then multiplication by `ℓ`
     is bijective on `Additive (π_{n+2}(Y, y))` for every `n`
     (`bijective_zsmul_homotopyGroup_of_subsingleton_singularHomology_zmod`).
3. **Torsion Primary Decomposition**:
   * `primarySubgroup`, `addPrimarySubgroup`, `primarySubgroupToAddEquiv`.
   * `finite_and_natCard_of_isAddTorsion_primePrimary` and
     `subsingleton_of_isAddTorsion_primePrimary`: any torsion abelian group whose `ℓ`-primary
     subgroups are finite of order `ℓ^{v_ℓ(N)}` for every prime `ℓ` is finite of cardinality `N`.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. (2) **58**
  (1953), 258–294, Chapters I–III.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 3.A, 4.1–4.3.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Set Topology TauCeti
open scoped DirectSum Topology Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SerreTorsionTower

/-! ### Section 1: Torsion Coproducts, Eilenberg–Mac Lane Spaces, and Whitehead Towers -/

section TorsionWhitehead

private def torsionIntMod : ObjectProperty (ModuleCat.{0} ℤ) :=
  fun M ↦ IsAddTorsion M

private lemma torsionIntMod_iff (M : ModuleCat.{0} ℤ) :
    torsionIntMod M ↔ IsAddTorsion M := Iff.rfl

private instance instIsSerreClassTorsionIntMod : torsionIntMod.IsSerreClass where
  exists_zero := ⟨ModuleCat.of ℤ PUnit, ModuleCat.isZero_iff_subsingleton.2 inferInstance,
    isAddTorsion_of_finite⟩
  prop_of_mono {M N} f hf hN := by
    rw [ModuleCat.mono_iff_injective] at hf
    exact fun x ↦ (hf.isOfFinAddOrder_iff (f := f.hom.toAddMonoidHom)).1 (hN (f x))
  prop_of_epi {M N} f hf hM := by
    rw [ModuleCat.epi_iff_surjective] at hf
    exact IsAddTorsion.of_surjective (f := f.hom.toAddMonoidHom) hf hM
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    refine IsAddTorsion.extension_closed (f := S.g.hom.toAddMonoidHom) rfl h₃ fun x ↦ ?_
    obtain ⟨x₁, hx₁⟩ :=
      (ShortComplex.moduleCat_exact_iff S).1 hS.exact x (AddMonoidHom.mem_ker.1 x.2)
    exact AddSubmonoid.isOfFinAddOrder_coe.1
      (hx₁ ▸ S.f.hom.toAddMonoidHom.isOfFinAddOrder (h₁ x₁))

private lemma isAddTorsion_directSum {J : Type} {M : J → Type} [∀ j, AddCommGroup (M j)]
    (hM : ∀ j, IsAddTorsion (M j)) : IsAddTorsion (⨁ j : J, M j) := by
  classical
  intro x
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ?_
  let d : ℕ := ∏ j ∈ x.support, addOrderOf (x j)
  have hd : 0 < d := Finset.prod_pos fun j _ ↦ (hM j (x j)).addOrderOf_pos
  refine ⟨d, hd, ?_⟩
  ext j
  rw [DFinsupp.smul_apply, DFinsupp.zero_apply]
  by_cases hj : j ∈ x.support
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i ↦ addOrderOf (x i)) hj
    dsimp only [d]
    rw [hc, mul_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero]
  · rw [DFinsupp.notMem_support_iff.1 hj, nsmul_zero]

private instance instIsClosedUnderColimitsOfShapeDiscreteTorsionIntMod (J : Type) :
    torsionIntMod.IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    classical
    rintro X ⟨h⟩
    let M : J → ModuleCat.{0} ℤ := fun j ↦ h.diag.obj ⟨j⟩
    have hM : ∀ j, IsAddTorsion (M j) := fun j ↦ h.prop_diag_obj ⟨j⟩
    have e1 : X ≅ colimit h.diag := h.isColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    have e2 : colimit h.diag ≅ ∐ M :=
      HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)
    let e3 := ModuleCat.coprodIsoDirectSum M
    exact torsionIntMod.prop_of_iso (e1 ≪≫ e2 ≪≫ e3).symm (isAddTorsion_directSum hM)

private lemma isAddTorsion_singularHomology_eilenbergMacLane_succ (j : ℕ) :
    ∀ {A : Type} [AddCommGroup A], IsAddTorsion A →
      ∀ {Y : Type} [TopologicalSpace Y] {y : Y},
        IsEilenbergMacLaneSpace (Multiplicative A) (j + 1) Y y →
        ∀ k : ℕ, IsAddTorsion
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of Y)) := by
  induction j with
  | zero =>
    intro A _ hA Y _ y hY k
    have hY1 : IsEilenbergMacLaneSpaceOne (Multiplicative A) Y y :=
      isEilenbergMacLaneSpace_one_iff.1 hY
    obtain ⟨e⟩ := hY1.nonempty_singularHomologyIsoGroupHomology ℤ (k + 1)
    have _ : Group.IsLocallyFinite (Multiplicative A) :=
      Group.isLocallyFinite_multiplicative_iff.2 hA
    have hT : IsAddTorsion (groupHomology (Rep.trivial ℤ (Multiplicative A) ℤ) (k + 1)) :=
      groupHomology.isAddTorsion_groupHomology_succ (Rep.trivial ℤ (Multiplicative A) ℤ) k
    have hIso : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y) ≅
        groupHomology (Rep.trivial ℤ (Multiplicative A) ℤ) (k + 1) := e
    exact torsionIntMod.prop_of_iso hIso.symm hT
  | succ j ih =>
    intro A _ hA Y _ y hY k
    have _ := hY.pathConnectedSpace
    let p : TopCat.of (MappingPathFiber (ContinuousMap.id Y) y) ⟶ TopCat.of Y :=
      TopCat.ofHom (MappingPathFiber.proj _ y)
    have hp : TauCeti.TopCat.serreFibrations p :=
      (MappingPathFiber.isHurewiczFibration_proj.{0} _ _).mem_serreFibrations
    have hfib (b : Y) : ∃ z, IsEilenbergMacLaneSpace (Multiplicative A) (j + 1) (p.fiber b) z :=
      hY.exists_fiber_mappingPathFiberProj (ContinuousMap.id Y) y b
    exact TauCeti.TopCat.prop_singularHomology_of_contractibleSpace
      torsionIntMod torsionIntMod le_rfl hp (k := k + 1) (Nat.succ_ne_zero k)
      (fun b ↦ (hfib b).choose_spec.pathConnectedSpace) fun b q hq0 _ ↦ by
        obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
        exact ih hA (hfib b).choose_spec q'

/-- **Torsion homology of Eilenberg–Mac Lane spaces**: for every torsion abelian group `A`, every
`n ≥ 1`, and every `K(A, n)` space `Y`, the positive-degree integral singular homology
`H_{k+1}(Y; ℤ)` is a torsion abelian group. -/
theorem isAddTorsion_singularHomology_eilenbergMacLane {A : Type} [AddCommGroup A]
    (hA : IsAddTorsion A) {n : ℕ} [NeZero n] {Y : Type} [TopologicalSpace Y] {y : Y}
    (hY : IsEilenbergMacLaneSpace (Multiplicative A) n Y y) (k : ℕ) :
    IsAddTorsion
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of Y)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact isAddTorsion_singularHomology_eilenbergMacLane_succ j hA hY k

private def cwApproxHomotopyEquiv {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z)
    (i : ℕ) [NeZero i] :
    π_ i (cwApproximation (TopCat.of Z) z) (cwApproximationBasepoint (TopCat.of Z) z) ≃*
      π_ i Z z :=
  MulEquiv.ofBijective
    (HomotopyGroup.mapHom (cwApproximationMap (TopCat.of Z) z).hom
      (cwApproximationMap_cwApproximationBasepoint (TopCat.of Z) z))
    ((HomotopyGroup.bijective_map_congr rfl rfl _).1
      ((isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of Z) z).bijective i _))

private lemma subsingleton_homotopyGroup_of_pathConnected {Z : Type} [TopologicalSpace Z]
    [PathConnectedSpace Z] (z : Z) {n : ℕ}
    (hZ : ∀ i, i ≠ 0 → i < n → Subsingleton (π_ i Z z)) :
    ∀ i < n, Subsingleton (π_ i Z z) := fun i hi ↦ by
  rcases eq_or_ne i 0 with rfl | hi0
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z).1 inferInstance
  · exact hZ i hi0 hi

private lemma cwApprox_subsingleton_homotopyGroup {Z : Type} [TopologicalSpace Z]
    [PathConnectedSpace Z] (z : Z)
    {n : ℕ} (hZ : ∀ i, i ≠ 0 → i < n → Subsingleton (π_ i Z z)) :
    ∀ i, i ≠ 0 → i < n →
      Subsingleton
        (π_ i (cwApproximation (TopCat.of Z) z) (cwApproximationBasepoint (TopCat.of Z) z)) :=
  fun i hi0 hi ↦ by
    have : NeZero i := ⟨hi0⟩
    have := hZ i hi0 hi
    exact (cwApproxHomotopyEquiv z i).toEquiv.subsingleton

private def cwApproxSingularHomologyIso (k : Type) [CommRing k] {Z : Type} [TopologicalSpace Z]
    [PathConnectedSpace Z] (z : Z) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (cwApproximation (TopCat.of Z) z) ≅
      ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj (TopCat.of Z) := by
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).map (cwApproximationMap (TopCat.of Z) z)) :=
    (isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of Z) z).isIso_singularHomologyMap
      (ModuleCat.of k k) n
  exact asIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
    (ModuleCat.of k k)).map (cwApproximationMap (TopCat.of Z) z))

private theorem torsionIntMod_singularHomology_of_connected_torsion_homotopy (d : ℕ) :
    ∀ (m : ℕ) {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z),
      (∀ i, i ≠ 0 → i < m + 2 → Subsingleton (π_ i Z z)) →
      (∀ r : ℕ, IsAddTorsion (Additive (π_ (r + 2) Z z))) →
      ∀ k : ℕ, k + 1 < m + 2 + d →
        torsionIntMod
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of Z)) := by
  induction d with
  | zero =>
    intro m Z _ _ z hZ _ k hk
    have hZ0 := subsingleton_homotopyGroup_of_pathConnected z hZ
    exact torsionIntMod.prop_of_isZero
      (isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup (X := TopCat.of Z)
        hZ0 ℤ (Nat.succ_ne_zero k) (by omega))
  | succ d ih =>
    intro m Z _ _ z hZ hTor k hk
    set X : TopCat.{0} := cwApproximation (TopCat.of Z) z
    set x₀ : X := cwApproximationBasepoint (TopCat.of Z) z
    have hX := cwApprox_subsingleton_homotopyGroup z hZ
    have hTorX : ∀ r : ℕ, IsAddTorsion (Additive (π_ (r + 2) X x₀)) := fun r ↦
      IsAddTorsion.of_surjective
        (f := (cwApproxHomotopyEquiv z (r + 2)).symm.toAdditive.toAddMonoidHom)
        (cwApproxHomotopyEquiv z (r + 2)).symm.toAdditive.surjective (hTor r)
    let C : TopCat.{0} := nConnectedCover (m + 2) X x₀
    let c₀ : C := nConnectedCoverBasepoint (m + 2) X x₀
    have hC : ∀ i, i ≠ 0 → i < (m + 1) + 2 → Subsingleton (π_ i C c₀) := fun i _ hi ↦
      subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (m + 2) X x₀ c₀ (by omega)
    have hTorC : ∀ r : ℕ, IsAddTorsion (Additive (π_ (r + 2) C c₀)) := fun r ↦ by
      by_cases hr : r + 2 ≤ m + 2
      · have _ := hC (r + 2) (by omega) (by omega)
        have _ : Subsingleton (Additive (π_ (r + 2) C c₀)) := Additive.ofMul.subsingleton
        exact isAddTorsion_of_finite
      · let ec : Additive (π_ (r + 2) C c₀) ≃+ Additive (π_ (r + 2) X x₀) :=
          (nConnectedCoverHomotopyGroupMulEquiv (m + 2) X x₀ (r + 2) (by omega)).toAdditive
        exact IsAddTorsion.of_surjective (f := ec.symm.toAddMonoidHom) ec.symm.surjective
          (hTorX r)
    have hHC : torsionIntMod (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
        (ModuleCat.of ℤ ℤ)).obj C) :=
      ih (m + 1) c₀ hC hTorC k (by omega)
    have hIsoMod := TauCeti.TopCat.isoModSerre_singularHomologyMap_of_prop_fiber
      torsionIntMod torsionIntMod le_rfl (serreFibrations_nConnectedCoverProj (m + 2) X x₀)
      (k + 1)
      (fun b ↦ (isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x₀ m hX b).choose_spec
        |>.pathConnectedSpace)
      fun b q hq0 _ ↦ by
        obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
        obtain ⟨y, hy⟩ := isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x₀ m hX b
        exact isAddTorsion_singularHomology_eilenbergMacLane (hTorX m)
          (hy.of_mulEquiv (MulEquiv.multiplicativeAdditive _).symm) q'
    have hHX : torsionIntMod (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
        (ModuleCat.of ℤ ℤ)).obj X) :=
      torsionIntMod.prop_X₂_of_exact (ShortComplex.exact_cokernel _) hHC hIsoMod.2
    exact torsionIntMod.prop_of_iso (cwApproxSingularHomologyIso ℤ z (k + 1)) hHX

/-- **Serre's torsion homology theorem (homotopy to homology)**: if `X` is simply connected and
every higher homotopy group `π_{n+2}(X, x)` is torsion, then every positive-degree integral
singular homology group `H_{k+1}(X; ℤ)` is torsion. -/
theorem isAddTorsion_singularHomology_of_simplyConnected_torsion_homotopy
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X)
    (hTor : ∀ n : ℕ, IsAddTorsion (Additive (π_ (n + 2) X x))) (k : ℕ) :
    IsAddTorsion (((singularChains ℤ).obj (TopCat.of X)).homology (k + 1)) := by
  have h1 : ∀ i, i ≠ 0 → i < 2 → Subsingleton (π_ i X x) := fun i hi0 hi ↦ by
    obtain rfl : i = 1 := by omega
    exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
  exact torsionIntMod_singularHomology_of_connected_torsion_homotopy k 0 x h1 hTor k (by omega)

private theorem isAddTorsion_homotopyGroup_of_connected_torsion_homology (d : ℕ) :
    ∀ (m : ℕ) {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z),
      (∀ i, i ≠ 0 → i < m + 2 → Subsingleton (π_ i Z z)) →
      (∀ k : ℕ, torsionIntMod
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of Z))) →
      ∀ N : ℕ, N = m + d → IsAddTorsion (Additive (π_ (N + 2) Z z)) := by
  induction d with
  | zero =>
    intro m Z _ _ z hZ hZH N hN
    rw [hN, add_zero]
    have hZ0 := subsingleton_homotopyGroup_of_pathConnected z hZ
    let e := HomotopyGroup.hurewiczAddEquiv hZ0
    exact IsAddTorsion.of_surjective (f := e.symm.toAddMonoidHom) e.symm.surjective (hZH (m + 1))
  | succ d ih =>
    intro m Z _ _ z hZ hZH N hN
    rw [hN]
    set X : TopCat.{0} := cwApproximation (TopCat.of Z) z
    set x₀ : X := cwApproximationBasepoint (TopCat.of Z) z
    have hX := cwApprox_subsingleton_homotopyGroup z hZ
    have hXH : ∀ k : ℕ, torsionIntMod
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj X) :=
      fun k ↦ torsionIntMod.prop_of_iso (cwApproxSingularHomologyIso ℤ z (k + 1)).symm (hZH k)
    have hX0 := subsingleton_homotopyGroup_of_pathConnected x₀ hX
    have hπ : IsAddTorsion (Additive (π_ (m + 2) X x₀)) := by
      let eH := HomotopyGroup.hurewiczAddEquiv hX0
      exact IsAddTorsion.of_surjective (f := eH.symm.toAddMonoidHom) eH.symm.surjective
        (hXH (m + 1))
    let C : TopCat.{0} := nConnectedCover (m + 2) X x₀
    let c₀ : C := nConnectedCoverBasepoint (m + 2) X x₀
    have hC : ∀ i, i ≠ 0 → i < (m + 1) + 2 → Subsingleton (π_ i C c₀) := fun i _ hi ↦
      subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (m + 2) X x₀ c₀ (by omega)
    have hCH : ∀ k : ℕ, torsionIntMod
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj C) :=
      fun k ↦ by
        have hIsoMod := TauCeti.TopCat.isoModSerre_singularHomologyMap_of_prop_fiber
          torsionIntMod torsionIntMod le_rfl (serreFibrations_nConnectedCoverProj (m + 2) X x₀)
          (k + 1)
          (fun b ↦ (isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x₀ m hX b).choose_spec
            |>.pathConnectedSpace)
          fun b q hq0 _ ↦ by
            obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
            obtain ⟨y, hy⟩ := isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x₀ m hX b
            exact isAddTorsion_singularHomology_eilenbergMacLane hπ
              (hy.of_mulEquiv (MulEquiv.multiplicativeAdditive _).symm) q'
        exact torsionIntMod.prop_X₂_of_exact (ShortComplex.exact_kernel _) hIsoMod.1 (hXH k)
    have hC_tor := ih (m + 1) c₀ hC hCH (m + (d + 1)) (by omega)
    let eTot : Additive (π_ (m + (d + 1) + 2) C c₀) ≃+ Additive (π_ (m + (d + 1) + 2) Z z) :=
      ((nConnectedCoverHomotopyGroupMulEquiv (m + 2) X x₀ (m + (d + 1) + 2) (by omega)).trans
        (cwApproxHomotopyEquiv z (m + (d + 1) + 2))).toAdditive
    exact IsAddTorsion.of_surjective (f := eTot.toAddMonoidHom) eTot.surjective hC_tor

/-- **Serre's torsion homotopy theorem (homology to homotopy)**: if `X` is simply connected and
every positive-degree integral singular homology group `H_{k+1}(X; ℤ)` is torsion, then every
higher homotopy group `π_{n+2}(X, x)` is torsion. -/
theorem isAddTorsion_homotopyGroup_of_simplyConnected_torsion_homology
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X)
    (hH : ∀ k : ℕ, IsAddTorsion (((singularChains ℤ).obj (TopCat.of X)).homology (k + 1)))
    (n : ℕ) : IsAddTorsion (Additive (π_ (n + 2) X x)) := by
  have h1 : ∀ i, i ≠ 0 → i < 2 → Subsingleton (π_ i X x) := fun i hi0 hi ↦ by
    obtain rfl : i = 1 := by omega
    exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
  exact isAddTorsion_homotopyGroup_of_connected_torsion_homology n 0 x h1 hH n (Nat.zero_add n).symm

private theorem subsingleton_singularHomology_of_connected_bijective_zsmul
    (k : Type) [CommRing k] [IsSemisimpleRing k] {m : ℤ} (hmk : (m : k) = 0) (d : ℕ) :
    ∀ (r : ℕ) {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z),
      (∀ i, i ≠ 0 → i < r + 2 → Subsingleton (π_ i Z z)) →
      (∀ n : ℕ, Function.Bijective fun a : Additive (π_ (n + 2) Z z) ↦ m • a) →
      ∀ j : ℕ, j + 1 < r + 2 + d →
        Subsingleton (((singularChains k).obj (TopCat.of Z)).homology (j + 1)) := by
  induction d with
  | zero =>
    intro r Z _ _ z hZ _ j hj
    have hZ0 := subsingleton_homotopyGroup_of_pathConnected z hZ
    exact ModuleCat.isZero_iff_subsingleton.1 <|
      isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup (X := TopCat.of Z)
        hZ0 k (Nat.succ_ne_zero j) (by omega)
  | succ d ih =>
    intro r Z _ _ z hZ hBij j hj
    let X : TopCat.{0} := cwApproximation (TopCat.of Z) z
    let x₀ : X := cwApproximationBasepoint (TopCat.of Z) z
    have hf := isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of Z) z
    let e (i : ℕ) [NeZero i] := cwApproxHomotopyEquiv z i
    have hX := cwApprox_subsingleton_homotopyGroup z hZ
    have hBijX : ∀ n : ℕ, Function.Bijective fun a : Additive (π_ (n + 2) X x₀) ↦ m • a := by
      intro n
      let ea := (e (n + 2)).toAdditive
      have hcomm : (fun a : Additive (π_ (n + 2) X x₀) ↦ m • a) =
          ea.symm ∘ (fun b : Additive (π_ (n + 2) Z z) ↦ m • b) ∘ ea := by
        ext a; simp
      rw [hcomm]
      exact ea.symm.bijective.comp ((hBij n).comp ea.bijective)
    let C : TopCat.{0} := nConnectedCover (r + 2) X x₀
    let c₀ : C := nConnectedCoverBasepoint (r + 2) X x₀
    have hC : ∀ i, i ≠ 0 → i < (r + 1) + 2 → Subsingleton (π_ i C c₀) := fun i _ hi ↦
      subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (r + 2) X x₀ c₀ (by omega)
    have hBijC : ∀ n : ℕ, Function.Bijective fun a : Additive (π_ (n + 2) C c₀) ↦ m • a := by
      intro n
      by_cases hn : n + 2 ≤ r + 2
      · have _ := hC (n + 2) (by omega) (by omega)
        have _ : Subsingleton (Additive (π_ (n + 2) C c₀)) := Additive.ofMul.subsingleton
        exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ⟨b, Subsingleton.elim _ _⟩⟩
      · let ec :=
          (nConnectedCoverHomotopyGroupMulEquiv (r + 2) X x₀ (n + 2) (by omega)).toAdditive
        have hcomm : (fun a : Additive (π_ (n + 2) C c₀) ↦ m • a) =
            ec.symm ∘ (fun b : Additive (π_ (n + 2) X x₀) ↦ m • b) ∘ ec := by
          ext a; simp
        rw [hcomm]
        exact ec.symm.bijective.comp ((hBijX n).comp ec.bijective)
    have hSubC : Subsingleton (((singularChains k).obj C).homology (j + 1)) :=
      ih (r + 1) c₀ hC hBijC j (by omega)
    have _ := isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber k hmk (hBijX r)
      (serreFibrations_nConnectedCoverProj (r + 2) X x₀)
      (fun b ↦ (isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x₀ r hX b).imp fun _ h ↦
        h.of_mulEquiv (MulEquiv.multiplicativeAdditive _).symm) (j + 1)
    have hSubX : Subsingleton (((singularChains k).obj X).homology (j + 1)) :=
      (subsingleton_singularChains_homology_iff_of_isIso k
        (nConnectedCoverProj (r + 2) X x₀) (j + 1)).1 hSubC
    have _ := hf.isIso_singularHomologyMap (ModuleCat.of k k) (j + 1)
    exact (subsingleton_singularChains_homology_iff_of_isIso k
      (cwApproximationMap (TopCat.of Z) z) (j + 1)).1 hSubX

/-- **Mod-`m` acyclicity from uniquely `m`-divisible homotopy groups**: if `X` is simply connected,
`k` is a commutative semisimple ring in which `(m : k) = 0`, and multiplication by `m` is bijective
on every `π_{n+2}(X, x)`, then `H_{j+1}(X; k) = 0` for every `j`. -/
theorem subsingleton_singularHomology_of_simplyConnected_bijective_zsmul
    (k : Type) [CommRing k] [IsSemisimpleRing k] {m : ℤ} (hmk : (m : k) = 0)
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X)
    (hBij : ∀ n : ℕ, Function.Bijective fun a : Additive (π_ (n + 2) X x) ↦ m • a) (j : ℕ) :
    Subsingleton (((singularChains k).obj (TopCat.of X)).homology (j + 1)) := by
  have h1 : ∀ i, i ≠ 0 → i < 2 → Subsingleton (π_ i X x) := fun i hi0 hi ↦ by
    obtain rfl : i = 1 := by omega
    exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
  exact subsingleton_singularHomology_of_connected_bijective_zsmul k hmk j 0 x h1 hBij j (by omega)

end TorsionWhitehead

/-! ### Section 2: General-Prime Mod-`ℓ` Vanishing Theorem -/

section ModPrimeVanishing

universe u

/-- Comparison isomorphism identifying integral singular homology with `ℤ/m` coefficients and
singular homology over `ZMod m` with scalars restricted to `ℤ`. -/
def singularHomologyModIso (m : ℕ) (X : TopCat.{u}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X ≅
      (ModuleCat.restrictScalars (algebraMap ℤ (ZMod m))).obj
        (((singularHomologyFunctor (ModuleCat.{u} (ZMod m)) n).obj
          (ModuleCat.of (ZMod m) (ULift.{u} (ZMod m)))).obj X) :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod m)
        (ULift.{u} (ZMod m))).symm).app X ≪≫
    ((Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{u} (algebraMap ℤ (ZMod m)))
        (ModuleCat.of (ZMod m) (ULift.{u} (ZMod m))) n).app X).symm

/-- Singular homology with `ℤ/m` coefficients (as a `ℤ`-module) vanishes iff singular homology
with `ZMod m` coefficients (as a `ZMod m`-module) vanishes. -/
theorem isZero_singularHomology_zmod_iff (m : ℕ) (X : TopCat.{u}) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X) ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{u} (ZMod m)) n).obj
        (ModuleCat.of (ZMod m) (ULift.{u} (ZMod m)))).obj X) := by
  rw [Iso.isZero_iff (singularHomologyModIso m X n), ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  rfl

/-- Unlifted universe-0 version of `isZero_singularHomology_zmod_iff`. -/
theorem isZero_singularHomology_zmod_iff' (m : ℕ) (X : TopCat.{0}) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ZMod m))).obj X) ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod m)) n).obj
        (ModuleCat.of (ZMod m) (ZMod m))).obj X) := by
  rw [Iso.isZero_iff (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
      (ULift.moduleEquiv : ULift.{0} (ZMod m) ≃ₗ[ℤ] ZMod m).toModuleIso.symm).app X),
    isZero_singularHomology_zmod_iff]
  exact Iso.isZero_iff (((singularHomologyFunctor (ModuleCat.{0} (ZMod m)) n).mapIso
    (ULift.moduleEquiv : ULift.{0} (ZMod m) ≃ₗ[ZMod m] ZMod m).toModuleIso).app X)

/-- Reduction modulo `m` on integral singular homology `H_n(X; ℤ) ⟶ H_n(X; ℤ/m)`. -/
abbrev singularHomologyReductionMod (m : ℕ) (X : TopCat.{u}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ⟶
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).map
    (TauCeti.zmodCoefficientSequence.{u} m).g).app X

/-- Vanishing of mod-`m` singular homology in degrees `n` and `n + 1` makes multiplication by `m`
bijective on `H_n(X; ℤ)`. -/
theorem bijective_zsmul_singularHomology_of_isZero_zmod (m : ℕ) [NeZero m] (X : TopCat.{u})
    (n : ℕ)
    (hn : IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X))
    (hn' : IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X)) :
    Function.Bijective fun x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ↦ (m : ℤ) • x := by
  have hS := TauCeti.zmodCoefficientSequence_shortExact.{u} m
  have hf := X.singularHomologyFunctor_map_zmodCoefficientSequence_f_app m n
  have hker : LinearMap.ker (singularHomologyReductionMod m X n).hom =
      LinearMap.range (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) (m : ℤ)) := by
    rw [← hf]
    exact ((X.singularHomology_exact_coefficient₂ hS n).moduleCat_range_eq_ker).symm
  have hsurjRed : Function.Surjective (singularHomologyReductionMod m X (n + 1)) := fun y ↦
    ⟨0, (ModuleCat.isZero_iff_subsingleton.1 hn').elim _ _⟩
  have hinj : Function.Injective (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ)
      n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) (m : ℤ)) := by
    rw [← hf, ← ModuleCat.mono_iff_injective,
      (X.singularHomology_exact_coefficient₁ hS (n + 1) n).mono_g_iff,
      ← (X.singularHomology_exact_coefficient₃ hS (n + 1) n).epi_f_iff,
      ModuleCat.epi_iff_surjective]
    exact hsurjRed
  have hsurj : Function.Surjective (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ)
      n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) (m : ℤ)) :=
    LinearMap.range_eq_top.1 (hker.symm.trans (LinearMap.ker_eq_top.2
      (LinearMap.ext fun _ ↦ (ModuleCat.isZero_iff_subsingleton.1 hn).elim _ _)))
  have hlsmul (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) :
      LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) (m : ℤ) x = (m : ℤ) • x := by
    rw [LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul ℤ, natCast_zsmul]
  exact ⟨fun a b hab ↦ hinj (by rw [hlsmul, hlsmul]; exact hab),
    fun b ↦ by obtain ⟨a, ha⟩ := hsurj b; exact ⟨a, by dsimp only; rw [← hlsmul]; exact ha⟩⟩

/-- Hurewicz first-homotopy-group step for general `m ≠ 0`: vanishing of `ZMod m`-homology in
degrees `n + 2` and `n + 3` of an `(n + 1)`-connected space makes multiplication by `m` bijective
on `π_{n+2}`. -/
theorem bijective_zsmul_homotopyGroup_of_subsingleton_zmod (m : ℕ) [NeZero m]
    {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hn : Subsingleton (((singularChains (ZMod m)).obj (TopCat.of X)).homology (n + 2)))
    (hn' : Subsingleton (((singularChains (ZMod m)).obj (TopCat.of X)).homology (n + 3))) :
    Function.Bijective fun a : Additive (HomotopyGroup (Fin (n + 2)) X x) ↦ (m : ℤ) • a := by
  have liftZero (k : ℕ)
      (hk : Subsingleton (((singularChains (ZMod m)).obj (TopCat.of X)).homology k)) :
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} (ZMod m)))).obj (TopCat.of X)) := by
    rw [← singularHomologyFunctor_obj_obj] at hk
    have hkZ := (isZero_singularHomology_zmod_iff' m (TopCat.of X) k).2
      (ModuleCat.isZero_iff_subsingleton.2 hk)
    exact hkZ.of_iso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso
      (ULift.moduleEquiv : ULift.{0} (ZMod m) ≃ₗ[ℤ] ZMod m).toModuleIso).app (TopCat.of X))
  have h := bijective_zsmul_singularHomology_of_isZero_zmod m (TopCat.of X) (n + 2)
    (liftZero _ hn) (liftZero _ hn')
  let e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) ≃+
      Additive (HomotopyGroup (Fin (n + 2)) X x) :=
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).mapIso
      (ULift.moduleEquiv : ULift ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app
        (TopCat.of X)).toLinearEquiv.toAddEquiv).trans
      (HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv hX).symm
  have hcomm : (fun a : Additive (HomotopyGroup (Fin (n + 2)) X x) ↦ (m : ℤ) • a) =
      e ∘ (fun y ↦ (m : ℤ) • y) ∘ e.symm := by
    ext a; simp
  rw [hcomm]
  exact e.bijective.comp (h.comp e.symm.bijective)

private theorem subsingleton_singularHomology_zmod_nConnectedCover
    (ℓ : ℕ) [Fact ℓ.Prime] (X : TopCat.{0}) [T2Space X] [PathConnectedSpace X] (x : X) (m : ℕ)
    (hX : ∀ k, k ≠ 0 → k < m + 2 → Subsingleton (π_ k X x))
    (hXℓ : ∀ i, Subsingleton (((singularChains (ZMod ℓ)).obj X).homology (i + 1))) (i : ℕ) :
    Subsingleton (((singularChains (ZMod ℓ)).obj (nConnectedCover (m + 2) X x)).homology
      (i + 1)) := by
  have hX0 : ∀ k < m + 2, Subsingleton (π_ k X x) := fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
    · exact hX k hk0 hk
  have hπ := bijective_zsmul_homotopyGroup_of_subsingleton_zmod ℓ hX0 (hXℓ (m + 1)) (hXℓ (m + 2))
  have hℓ0 : ((ℓ : ℤ) : ZMod ℓ) = 0 := by simp
  have _ := isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber (ZMod ℓ) hℓ0 hπ
    (serreFibrations_nConnectedCoverProj (m + 2) X x)
    (fun b ↦ (isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x m hX b).imp fun _ h ↦
      h.of_mulEquiv (MulEquiv.multiplicativeAdditive _).symm) (i + 1)
  exact (subsingleton_singularChains_homology_iff_of_isIso (ZMod ℓ)
    (nConnectedCoverProj (m + 2) X x) (i + 1)).2 (hXℓ i)

private theorem bijective_zsmul_homotopyGroup_of_add (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) :
    ∀ (n : ℕ) {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z),
      (∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k Z z)) →
      (∀ i, Subsingleton (((singularChains (ZMod ℓ)).obj (TopCat.of Z)).homology (i + 1))) →
      ∀ N, N = n + d →
        Function.Bijective fun a : Additive (π_ (N + 2) Z z) ↦ (ℓ : ℤ) • a := by
  induction d with
  | zero =>
    intro n Z _ _ z hZ hZℓ N hN
    rw [hN, add_zero]
    have hZ0 : ∀ k < n + 2, Subsingleton (π_ k Z z) := fun k hk ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z).1 inferInstance
      · exact hZ k hk0 hk
    exact bijective_zsmul_homotopyGroup_of_subsingleton_zmod ℓ hZ0 (hZℓ (n + 1)) (hZℓ (n + 2))
  | succ d ih =>
    intro n Z _ _ z hZ hZℓ N hN
    rw [hN]
    let X := cwApproximation (TopCat.of Z) z
    let f := (cwApproximationMap (TopCat.of Z) z).hom
    let x₀ := cwApproximationBasepoint (TopCat.of Z) z
    have hf : f.IsWeakHomotopyEquivalence :=
      isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of Z) z
    let e (k : ℕ) [NeZero k] : π_ k X x₀ ≃* π_ k Z z :=
      MulEquiv.ofBijective
        (HomotopyGroup.mapHom f (cwApproximationMap_cwApproximationBasepoint (TopCat.of Z) z))
        ((HomotopyGroup.bijective_map_congr rfl rfl _).1 (hf.bijective k x₀))
    have hX : ∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k X x₀) := fun k hk0 hk ↦ by
      have : NeZero k := ⟨hk0⟩
      have := hZ k hk0 hk
      exact (e k).toEquiv.subsingleton
    let C := nConnectedCover (n + 2) X x₀
    let c₀ := nConnectedCoverBasepoint (n + 2) X x₀
    have hC : ∀ k, k ≠ 0 → k < n + 1 + 2 → Subsingleton (π_ k C c₀) := fun k _ hk ↦
      subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (n + 2) X x₀ c₀ (by omega)
    have hXℓ (i : ℕ) : Subsingleton (((singularChains (ZMod ℓ)).obj X).homology (i + 1)) := by
      have _ := hf.isIso_singularHomologyMap (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (i + 1)
      exact (subsingleton_singularChains_homology_iff_of_isIso (ZMod ℓ)
        (cwApproximationMap (TopCat.of Z) z) (i + 1)).2 (hZℓ i)
    have hCℓ := subsingleton_singularHomology_zmod_nConnectedCover ℓ X x₀ n hX hXℓ
    have hBijC := ih (n + 1) c₀ hC hCℓ (n + (d + 1)) (by omega)
    let eTot : Additive (π_ (n + (d + 1) + 2) C c₀) ≃+ Additive (π_ (n + (d + 1) + 2) Z z) :=
      ((nConnectedCoverHomotopyGroupMulEquiv (n + 2) X x₀ (n + (d + 1) + 2) (by omega)).trans
        (e (n + (d + 1) + 2))).toAdditive
    have hcomm : (fun a : Additive (π_ (n + (d + 1) + 2) Z z) ↦ (ℓ : ℤ) • a) =
        eTot ∘ (fun b : Additive (π_ (n + (d + 1) + 2) C c₀) ↦ (ℓ : ℤ) • b) ∘ eTot.symm := by
      ext a; simp
    rw [hcomm]
    exact eTot.bijective.comp (hBijC.comp eTot.symm.bijective)

/-- **General-prime mod-`ℓ` vanishing theorem (Serre)**: if `Y` is simply connected and has
vanishing positive-degree `𝔽_ℓ`-homology (`H_{i+1}(Y; 𝔽_ℓ) = 0` for all `i`), then multiplication
by `ℓ` is bijective on every homotopy group `π_{n+2}(Y, y)`. -/
theorem bijective_zsmul_homotopyGroup_of_subsingleton_singularHomology_zmod
    (ℓ : ℕ) [Fact ℓ.Prime] {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (hY : ∀ i, Subsingleton (((singularChains (ZMod ℓ)).obj (TopCat.of Y)).homology (i + 1)))
    (y : Y) (n : ℕ) :
    Function.Bijective fun a : Additive (π_ (n + 2) Y y) ↦ (ℓ : ℤ) • a := by
  have h₁ : ∀ k, k ≠ 0 → k < 2 → Subsingleton (π_ k Y y) := fun k hk0 hk ↦ by
    obtain rfl : k = 1 := by omega
    exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
  exact bijective_zsmul_homotopyGroup_of_add ℓ n 0 y h₁ hY n (Nat.zero_add n).symm

end ModPrimeVanishing

/-! ### Section 3: Torsion Primary Decomposition and Cardinality Assembly -/

section PrimaryDecomposition

/-- The `ℓ`-primary torsion subgroup `{g ∈ G | ∃ e, g ^ (ℓ ^ e) = 1}` of a commutative group `G`. -/
def primarySubgroup (G : Type*) [CommGroup G] (ℓ : ℕ) : Subgroup G where
  carrier := {g : G | ∃ e : ℕ, g ^ (ℓ ^ e) = 1}
  mul_mem' := by
    rintro a b ⟨e₁, ha⟩ ⟨e₂, hb⟩
    refine ⟨e₁ + e₂, ?_⟩
    rw [mul_pow, pow_add, pow_mul, ha, one_pow, one_mul, mul_comm (ℓ ^ e₁), pow_mul, hb, one_pow]
  one_mem' := ⟨0, one_pow _⟩
  inv_mem' := by
    rintro a ⟨e, ha⟩
    exact ⟨e, by rw [inv_pow, ha, inv_one]⟩

theorem mem_primarySubgroup_iff {G : Type*} [CommGroup G] {ℓ : ℕ} {g : G} :
    g ∈ primarySubgroup G ℓ ↔ ∃ e : ℕ, g ^ (ℓ ^ e) = 1 := Iff.rfl

/-- The `ℓ`-primary torsion subgroup `{a ∈ A | ∃ e, (ℓ ^ e) • a = 0}` of an additive abelian
group `A`. -/
def addPrimarySubgroup (A : Type*) [AddCommGroup A] (ℓ : ℕ) : AddSubgroup A where
  carrier := {a : A | ∃ e : ℕ, (ℓ ^ e) • a = 0}
  add_mem' := by
    rintro a b ⟨e₁, ha⟩ ⟨e₂, hb⟩
    refine ⟨e₁ + e₂, ?_⟩
    rw [smul_add, pow_add, mul_nsmul, ha, nsmul_zero, zero_add,
      mul_comm (ℓ ^ e₁), mul_nsmul, hb, nsmul_zero]
  zero_mem' := ⟨0, nsmul_zero _⟩
  neg_mem' := by
    rintro a ⟨e, ha⟩
    exact ⟨e, by rw [smul_neg, ha, neg_zero]⟩

theorem mem_addPrimarySubgroup_iff {A : Type*} [AddCommGroup A] {ℓ : ℕ} {a : A} :
    a ∈ addPrimarySubgroup A ℓ ↔ ∃ e : ℕ, (ℓ ^ e) • a = 0 := Iff.rfl

/-- Equivalence between `Additive (primarySubgroup G ℓ)` and `addPrimarySubgroup (Additive G) ℓ`. -/
def primarySubgroupToAddEquiv (G : Type*) [CommGroup G] (ℓ : ℕ) :
    Additive (primarySubgroup G ℓ) ≃+ addPrimarySubgroup (Additive G) ℓ where
  toFun g := ⟨Additive.ofMul g.toMul.1, g.toMul.2⟩
  invFun a := Additive.ofMul ⟨a.1.toMul, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem primarySubgroupToAddEquiv_apply {G : Type*} [CommGroup G] (ℓ : ℕ)
    (g : Additive (primarySubgroup G ℓ)) :
    (primarySubgroupToAddEquiv G ℓ g : Additive G) = Additive.ofMul g.toMul.1 := by
  unfold primarySubgroupToAddEquiv; rfl

private lemma exists_decompose_of_coprime_kill {A : Type*} [AddCommGroup A] {m n : ℕ}
    (hcop : Nat.Coprime m n) {x : A} (hkill : (m * n) • x = 0) :
    ∃ (a b : A), m • a = 0 ∧ n • b = 0 ∧ a + b = x := by
  have hbez : (Nat.gcdA m n : ℤ) * (m : ℤ) + (Nat.gcdB m n : ℤ) * (n : ℤ) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at hg
    push_cast at hg
    linarith
  let a : A := ((Nat.gcdB m n : ℤ) * (n : ℤ)) • x
  let b : A := ((Nat.gcdA m n : ℤ) * (m : ℤ)) • x
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [← natCast_zsmul]
    dsimp only [a]
    rw [← mul_zsmul, show (m : ℤ) * ((Nat.gcdB m n : ℤ) * (n : ℤ)) =
        (Nat.gcdB m n : ℤ) * ((m * n : ℕ) : ℤ) by push_cast; ring,
      mul_zsmul, natCast_zsmul, hkill, smul_zero]
  · rw [← natCast_zsmul]
    dsimp only [b]
    rw [← mul_zsmul, show (n : ℤ) * ((Nat.gcdA m n : ℤ) * (m : ℤ)) =
        (Nat.gcdA m n : ℤ) * ((m * n : ℕ) : ℤ) by push_cast; ring,
      mul_zsmul, natCast_zsmul, hkill, smul_zero]
  · dsimp only [a, b]
    rw [← add_zsmul, add_comm, hbez, one_zsmul]

/-- **Torsion Primary Decomposition**: if `A` is a torsion abelian group, `N ≥ 1`, and for every
prime `ℓ`, `addPrimarySubgroup A ℓ` is finite of cardinality `ℓ ^ (N.factorization ℓ)`, then `A` is
finite of exact cardinality `N`. -/
theorem finite_and_natCard_of_isAddTorsion_primePrimary {A : Type*} [AddCommGroup A]
    (hTor : IsAddTorsion A) {N : ℕ} (hN : 1 ≤ N)
    (hP : ∀ ℓ : ℕ, ℓ.Prime →
      Finite (addPrimarySubgroup A ℓ) ∧
        Nat.card (addPrimarySubgroup A ℓ) = ℓ ^ (N.factorization ℓ)) :
    Finite A ∧ Nat.card A = N := by
  classical
  have hSub_not_mem : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ N.primeFactors →
      Subsingleton (addPrimarySubgroup A ℓ) := fun ℓ hℓ hnot ↦ by
    have h0 : N.factorization ℓ = 0 := Finsupp.notMem_support_iff.1 (by
      rwa [Nat.support_factorization])
    have ⟨_, hcard⟩ := hP ℓ hℓ
    rw [h0, pow_zero] at hcard
    exact (Nat.card_eq_one_iff_unique.1 hcard).1
  let P := N.primeFactors
  let φ : (∀ ℓ : P, addPrimarySubgroup A ℓ.1) →+ A :=
    { toFun := fun f ↦ ∑ ℓ : P, (f ℓ : A)
      map_zero' := by simp
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib] }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun f hf ↦ ?_
    ext ℓ
    obtain ⟨e, he⟩ := (f ℓ).2
    have hkill_other : ∃ u : ℕ, Nat.Coprime (ℓ.1 ^ e) u ∧
        u • (∑ ℓ' ∈ Finset.univ.erase ℓ, (f ℓ' : A)) = 0 := by
      have hℓp : ℓ.1.Prime := Nat.prime_of_mem_primeFactors ℓ.2
      let u : ℕ := ∏ ℓ' ∈ Finset.univ.erase ℓ, ℓ'.1 ^ ((f ℓ').2.choose)
      have hcop : Nat.Coprime (ℓ.1 ^ e) u := by
        refine (Nat.Coprime.prod_right fun ℓ' hℓ' ↦ ?_).pow_left e
        have hne : ℓ'.1 ≠ ℓ.1 := fun h ↦ (Finset.mem_erase.1 hℓ').1 (Subtype.ext h)
        exact ((hℓp.coprime_iff_not_dvd).2 fun hdvd ↦ hne
          ((Nat.prime_dvd_prime_iff_eq hℓp (Nat.prime_of_mem_primeFactors ℓ'.2)).1 hdvd).symm)
          |>.pow_right _
      refine ⟨u, hcop, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun ℓ' hℓ' ↦ ?_
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x : P ↦ x.1 ^ ((f x).2.choose)) hℓ'
      dsimp only [u]
      rw [hc, mul_nsmul, (f ℓ').2.choose_spec, nsmul_zero]
    obtain ⟨u, hcop, hu⟩ := hkill_other
    have hsum : (f ℓ : A) + ∑ ℓ' ∈ Finset.univ.erase ℓ, (f ℓ' : A) = 0 := by
      simpa [φ] using (Finset.add_sum_erase Finset.univ (fun x : P ↦ (f x : A))
        (Finset.mem_univ ℓ)).trans hf
    have hux : u • (f ℓ : A) = 0 := by
      have := congrArg (u • ·) hsum
      rw [smul_add, hu, add_zero, smul_zero] at this
      exact this
    have hbez : (Nat.gcdA (ℓ.1 ^ e) u : ℤ) * ((ℓ.1 ^ e : ℕ) : ℤ) +
        (Nat.gcdB (ℓ.1 ^ e) u : ℤ) * (u : ℤ) = 1 := by
      have hg := Nat.gcd_eq_gcd_ab (ℓ.1 ^ e) u
      rw [hcop.gcd_eq_one] at hg
      push_cast at hg ⊢
      linarith
    change (f ℓ : A) = 0
    calc (f ℓ : A) = (1 : ℤ) • (f ℓ : A) := (one_zsmul _).symm
      _ = ((Nat.gcdA (ℓ.1 ^ e) u : ℤ) * ((ℓ.1 ^ e : ℕ) : ℤ) +
            (Nat.gcdB (ℓ.1 ^ e) u : ℤ) * (u : ℤ)) • (f ℓ : A) := by rw [hbez]
      _ = (Nat.gcdA (ℓ.1 ^ e) u : ℤ) • ((ℓ.1 ^ e) • (f ℓ : A)) +
            (Nat.gcdB (ℓ.1 ^ e) u : ℤ) • (u • (f ℓ : A)) := by
        rw [add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
      _ = 0 := by rw [he, hux, smul_zero, smul_zero, add_zero]
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨d, hdpos, hdx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hTor x)
    suffices ∀ m : ℕ, 1 ≤ m → ∀ y : A, m • y = 0 → y ∈ Set.range φ from this d hdpos x hdx
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm y hy
      by_cases hm1 : m = 1
      · subst hm1
        rw [one_nsmul] at hy
        exact ⟨0, by rw [map_zero, hy]⟩
      · obtain ⟨ℓ, hℓp, hℓd⟩ := Nat.exists_prime_and_dvd hm1
        let r : ℕ := m.factorization ℓ
        let u : ℕ := m / (ℓ ^ r)
        have hm0 : m ≠ 0 := by omega
        have hpow_dvd : ℓ ^ r ∣ m := Nat.ordProj_dvd m ℓ
        have hm_eq : ℓ ^ r * u = m := Nat.mul_div_cancel' hpow_dvd
        have hcop : Nat.Coprime (ℓ ^ r) u :=
          ((hℓp.coprime_iff_not_dvd).2 (Nat.not_dvd_ordCompl hℓp hm0)).pow_left r
        have hpow_gt : 1 < ℓ ^ r := by
          have hr_pos : 0 < r := Nat.Prime.factorization_pos_of_dvd hℓp hm0 hℓd
          exact one_lt_pow₀ hℓp.one_lt (Nat.ne_of_gt hr_pos)
        have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun hu0 ↦ hm0 (by rw [← hm_eq, hu0, mul_zero])
        have hu_lt : u < m := by
          have := lt_mul_of_one_lt_left hu_pos hpow_gt
          omega
        obtain ⟨a, b, ha, hb, hab⟩ := exists_decompose_of_coprime_kill hcop (hm_eq.symm ▸ hy)
        obtain ⟨fb, hfb⟩ := ih u hu_lt hu_pos b hb
        by_cases hmem : ℓ ∈ P
        · let fa : ∀ q : P, addPrimarySubgroup A q.1 := fun q ↦
            if hq : q = ⟨ℓ, hmem⟩ then hq ▸ ⟨a, ⟨r, ha⟩⟩ else 0
          have hfa : φ fa = a := by
            change ∑ q : P, (fa q : A) = a
            rw [Finset.sum_eq_single ⟨ℓ, hmem⟩]
            · simp [fa]
            · intro q _ hq; simp [fa, hq]
            · intro h; exact absurd (Finset.mem_univ _) h
          exact ⟨fa + fb, by rw [map_add, hfa, hfb, hab]⟩
        · have ha0 : a = 0 := by
            have hsub := hSub_not_mem ℓ hℓp hmem
            exact congrArg Subtype.val (hsub.elim ⟨a, ⟨r, ha⟩⟩ 0)
          exact ⟨fb, by rw [hfb, ← hab, ha0, zero_add]⟩
  let e : (∀ ℓ : P, addPrimarySubgroup A ℓ.1) ≃+ A := AddEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have _ : ∀ ℓ : P, Finite (addPrimarySubgroup A ℓ.1) := fun ℓ ↦
    (hP ℓ.1 (Nat.prime_of_mem_primeFactors ℓ.2)).1
  have _ : Finite A := Finite.of_equiv _ e.toEquiv
  refine ⟨inferInstance, ?_⟩
  rw [← Nat.card_congr e.toEquiv, Nat.card_pi]
  have hprod : ∏ ℓ : P, Nat.card (addPrimarySubgroup A ℓ.1) =
      ∏ ℓ ∈ P, ℓ ^ (N.factorization ℓ) := by
    rw [← Finset.prod_attach P]
    refine Finset.prod_congr rfl fun ℓ _ ↦ (hP ℓ.1 (Nat.prime_of_mem_primeFactors ℓ.2)).2
  rw [hprod]
  have hfac : (N.factorization.prod fun p k ↦ p ^ k) = N :=
    Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
  simpa [Finsupp.prod, P, Nat.support_factorization] using hfac

/-- Corollary for `N = 1`: a torsion abelian group whose `ℓ`-primary subgroup is trivial for every
prime `ℓ` is a `Subsingleton`. -/
theorem subsingleton_of_isAddTorsion_primePrimary {A : Type*} [AddCommGroup A]
    (hTor : IsAddTorsion A)
    (hP : ∀ ℓ : ℕ, ℓ.Prime → Subsingleton (addPrimarySubgroup A ℓ)) :
    Subsingleton A := by
  have ⟨_, hcard⟩ := finite_and_natCard_of_isAddTorsion_primePrimary hTor (N := 1) le_rfl
    fun ℓ hℓ ↦ by
      have _ := hP ℓ hℓ
      exact ⟨Finite.of_subsingleton, by simp [Nat.card_unique]⟩
  exact (Nat.card_eq_one_iff_unique.1 hcard).1

end PrimaryDecomposition

/-! ### Section 4: Ground Witnesses and Sharpness Counterexamples -/

section GroundAndSharpness

private lemma zmod12_two_kill (i : Fin 4) : (2 ^ 2) • ((3 * i.1 : ℕ) : ZMod 12) = 0 := by
  fin_cases i <;> decide

private lemma zmod12_three_kill (i : Fin 3) : (3 ^ 1) • ((4 * i.1 : ℕ) : ZMod 12) = 0 := by
  fin_cases i <;> decide

/-- **Ground Witness (`ZMod 12`)**: primary decomposition on `A = ZMod 12` recovers `|ZMod 12| = 12`
from its `2`-primary (`4`) and `3`-primary (`3`) subgroups. -/
theorem finite_and_natCard_zmod_twelve :
    Finite (ZMod 12) ∧ Nat.card (ZMod 12) = 12 := by
  classical
  refine finite_and_natCard_of_isAddTorsion_primePrimary isAddTorsion_of_finite (N := 12)
    (by decide) fun ℓ hℓ ↦ ⟨inferInstance, ?_⟩
  by_cases h2 : ℓ = 2
  · subst h2
    have hfac : (12 : ℕ).factorization 2 = 2 := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero]
    rw [hfac, Nat.card_eq_fintype_card]
    let e : addPrimarySubgroup (ZMod 12) 2 ≃ Fin 4 :=
      { toFun := fun x ↦ ⟨x.1.val / 3, by have := x.1.val_lt; omega⟩
        invFun := fun i ↦ ⟨(3 * i.1 : ℕ), ⟨2, zmod12_two_kill i⟩⟩
        left_inv := fun x ↦ Subtype.ext <| by
          obtain ⟨e, he⟩ := x.2
          have h3 : 3 ∣ x.1.val := by
            have hdvd : 12 ∣ 2 ^ e * x.1.val := by
              have h0 : ((2 ^ e * x.1.val : ℕ) : ZMod 12) = 0 := by simpa [nsmul_eq_mul] using he
              exact (ZMod.natCast_eq_zero_iff _ _).1 h0
            have h3d : 3 ∣ 2 ^ e * x.1.val := dvd_trans (by decide : 3 ∣ 12) hdvd
            exact ((Nat.prime_three.coprime_iff_not_dvd.2 (by decide)).pow_right e
              |>.dvd_of_dvd_mul_left h3d)
          apply ZMod.val_injective 12
          rw [ZMod.val_natCast, Nat.mul_div_cancel' h3, Nat.mod_eq_of_lt x.1.val_lt]
        right_inv := fun i ↦ Fin.ext <| by
          have hi := i.2
          dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by omega)] }
    rw [Fintype.card_congr e, Fintype.card_fin]
    norm_num
  · by_cases h3 : ℓ = 3
    · subst h3
      have hfac : (12 : ℕ).factorization 3 = 1 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
          Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two,
          Nat.Prime.factorization_self Nat.prime_three]
        simp
      rw [hfac, pow_one, Nat.card_eq_fintype_card]
      let e : addPrimarySubgroup (ZMod 12) 3 ≃ Fin 3 :=
        { toFun := fun x ↦ ⟨x.1.val / 4, by have := x.1.val_lt; omega⟩
          invFun := fun i ↦ ⟨(4 * i.1 : ℕ), ⟨1, zmod12_three_kill i⟩⟩
          left_inv := fun x ↦ Subtype.ext <| by
            obtain ⟨e, he⟩ := x.2
            have h4 : 4 ∣ x.1.val := by
              have hdvd : 12 ∣ 3 ^ e * x.1.val := by
                have h0 : ((3 ^ e * x.1.val : ℕ) : ZMod 12) = 0 := by
                  simpa [nsmul_eq_mul] using he
                exact (ZMod.natCast_eq_zero_iff _ _).1 h0
              have h4d : 4 ∣ 3 ^ e * x.1.val := dvd_trans (by decide : 4 ∣ 12) hdvd
              have hcop : Nat.Coprime 4 (3 ^ e) := (by decide : Nat.Coprime 4 3).pow_right e
              exact hcop.dvd_of_dvd_mul_left h4d
            apply ZMod.val_injective 12
            rw [ZMod.val_natCast, Nat.mul_div_cancel' h4, Nat.mod_eq_of_lt x.1.val_lt]
          right_inv := fun i ↦ Fin.ext <| by
            have hi := i.2
            dsimp only
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by omega)] }
      rw [Fintype.card_congr e, Fintype.card_fin]
    · have hnd : ¬ ℓ ∣ 12 := fun hdvd ↦ by
        have hle : ℓ ≤ 12 := Nat.le_of_dvd (by decide) hdvd
        have hge := hℓ.two_le
        interval_cases ℓ
        all_goals first | exact h2 rfl | exact h3 rfl | exact absurd hdvd (by decide) |
          exact absurd hℓ (by decide)
      have hfac : (12 : ℕ).factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
      rw [hfac, pow_zero]
      have : Subsingleton (addPrimarySubgroup (ZMod 12) ℓ) := ⟨fun a b ↦ Subtype.ext <| by
        have hkill0 : ∀ x : addPrimarySubgroup (ZMod 12) ℓ, x.1 = 0 := fun x ↦ by
          obtain ⟨e, he⟩ := x.2
          have hdvd : 12 ∣ ℓ ^ e * x.1.val := by
            have h0 : ((ℓ ^ e * x.1.val : ℕ) : ZMod 12) = 0 := by simpa [nsmul_eq_mul] using he
            exact (ZMod.natCast_eq_zero_iff _ _).1 h0
          have hcop : Nat.Coprime 12 (ℓ ^ e) :=
            ((hℓ.coprime_iff_not_dvd.2 hnd).symm).pow_right e
          have h12 : 12 ∣ x.1.val := hcop.dvd_of_dvd_mul_left hdvd
          apply ZMod.val_injective 12
          rw [ZMod.val_zero]
          exact Nat.eq_zero_of_dvd_of_lt h12 x.1.val_lt
        rw [hkill0 a, hkill0 b]⟩
      exact (Nat.card_eq_one_iff_unique (α := addPrimarySubgroup (ZMod 12) ℓ)).2
        ⟨inferInstance, ⟨0⟩⟩

/-- **Sharpness Counterexample (`ℤ` is not torsion)**: every prime-primary subgroup
`addPrimarySubgroup ℤ ℓ` is trivial, yet `ℤ` is neither finite nor subsingleton, demonstrating
that the torsion hypothesis in `finite_and_natCard_of_isAddTorsion_primePrimary` and
`subsingleton_of_isAddTorsion_primePrimary` is sharp. -/
theorem not_subsingleton_int_despite_trivial_primePrimary :
    (∀ ℓ : ℕ, ℓ.Prime → Subsingleton (addPrimarySubgroup ℤ ℓ)) ∧
      ¬ Subsingleton ℤ ∧ ¬ IsAddTorsion ℤ := by
  refine ⟨fun ℓ hℓ ↦ ⟨fun a b ↦ Subtype.ext ?_⟩, fun h ↦ zero_ne_one (h.elim 0 1), fun ht ↦ ?_⟩
  · have h0 : ∀ x : addPrimarySubgroup ℤ ℓ, x.1 = 0 := fun x ↦ by
      obtain ⟨e, he⟩ := x.2
      have hne : ((ℓ ^ e : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero e hℓ.ne_zero)
      exact (mul_eq_zero.1 (by simpa [nsmul_eq_mul] using he)).resolve_left hne
    rw [h0 a, h0 b]
  · obtain ⟨d, hdpos, hd⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (ht 1)
    have h1 : (d : ℤ) = 0 := by simpa [nsmul_eq_mul] using hd
    omega

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SerreTorsionTower
