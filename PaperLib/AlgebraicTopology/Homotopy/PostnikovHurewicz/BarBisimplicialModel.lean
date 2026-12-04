/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarSimplicialFunctor
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarEilenbergZilber
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Basic

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Ring.ULift
import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.MooreComplex

/-!
# Iterated Simplicial Bar Model for Eilenberg–Mac Lane Spaces

This module constructs the bisimplicial bar delooping `barBisimplicial S` of a simplicial
`ℤ`-module `S` and defines the canonical iterated bar Eilenberg–Mac Lane simplicial abelian group
`emBar G m` (`K(G, m)`) for every commutative group `G` and degree `m ≥ 1`:
* `emBar G 1 = barObj (Additive G)`,
* `emBar G (m + 1) = diag (barBisimplicial (emBar G m))`.

## Main definitions

* `barBisimplicial`: bisimplicial `ℤ`-module
  `(p, t) ↦ (barObj.obj (S _⦋t⦌)) _⦋p⦌`.
* `homologyDiagBarBisimplicialIso`: canonical degree
  shift isomorphism `H_{n+1}(C_•(diag (barBisimplicial S))) ≅ H_n(C_•(S))`.
* `barBisimplicialChains`: free `R`-module
  bisimplicial object `R[barBisimplicial S]`, with power map `barBisimplicialChainsPowerMap`.
* `emBar`, `emBarSSet`: iterated bar Kan complex
  model of `K(G, m)` for every `CommGroup G` and `m ≥ 1`.
* `emBarPiMulEquiv`: canonical group isomorphism
  `π_{n+1}(emBarSSet G (n + 1), 0) ≃* G`.
* `emBarPowerHomologyMap`: the self-map `(ψ_k)_*` on
  `H_q(emBarSSet G m, R)` induced by multiplication by `k : ℤ`.
* `emBarOneHomologyIsoGroupHomology`,
  `emBarSuccHomologyIsoTotal`: canonical degree-`1` comparison with group homology and inductive
  comparison with `H_q(Tot(doubleComplex (barBisimplicialChains R (emBar G m))))`.

## Main results

* `isZero_homology_emBar`,
  `subsingleton_piZero_emBarSSet`, `subsingleton_pi_emBarSSet_of_ne`, `emBarPiMulEquiv_powerMap`:
  certifies that `emBarSSet G m` is a `0`-reduced Kan complex of type `K(G, m)` on which
  `simplicialPowerMap (emBar G m) k` induces `g ↦ g ^ k` on `π_m`.
* `emBarOneHomologyIsoGroupHomology_naturality`,
  `emBarSuccHomologyIsoTotal_naturality`: compatibility of the degree-`1` and inductive
  comparisons with power maps.

## References

* S. Eilenberg and S. Mac Lane, *On the groups `H(Π, n)`, I*, Ann. of Math. **58** (1953), 55–106.
* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Birkhäuser, 2009, Chapters III–IV.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology HomologicalComplex
open scoped Simplicial

universe u

open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarSimplicialFunctor
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarEilenbergZilber
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarBisimplicialModel

/-! ### 1. Bisimplicial bar delooping `barBisimplicial` -/

/-- The bisimplicial `ℤ`-module `barBisimplicial S` with `(p, t)`-simplices
`(barObj.obj (S _⦋t⦌)) _⦋p⦌ = (Fin p → S _⦋t⦌)`. -/
@[expose] def barBisimplicial (S : SimplicialObject (ModuleCat.{u} ℤ)) :
    SimplicialObject (SimplicialObject (ModuleCat.{u} ℤ)) where
  obj p :=
    { obj t := (barObj.obj (S.obj t)).obj p
      map f := (barObj.map (S.map f)).app p
      map_id t := by
        rw [S.map_id, barObj.map_id]
        rfl
      map_comp f g := by
        rw [S.map_comp, barObj.map_comp]
        rfl }
  map {p p'} α :=
    { app t := (barObj.obj (S.obj t)).map α
      naturality t t' f := ((barObj.map (S.map f)).naturality α).symm }
  map_id p := by
    ext t : 1
    exact (barObj.obj (S.obj t)).map_id p
  map_comp α β := by
    ext t : 1
    exact (barObj.obj (S.obj t)).map_comp α β

/-- The contractible bisimplicial `ℤ`-module `E(S)` with `(p, t)`-simplices
`Fin (p + 1) → S _⦋t⦌`. -/
private def barTotalBisimplicial (S : SimplicialObject (ModuleCat.{u} ℤ)) :
    SimplicialObject (SimplicialObject (ModuleCat.{u} ℤ)) where
  obj p :=
    { obj t := (barTotalObj.obj (S.obj t)).obj p
      map f := (barTotalObj.map (S.map f)).app p
      map_id t := by
        rw [S.map_id, barTotalObj.map_id]
        rfl
      map_comp f g := by
        rw [S.map_comp, barTotalObj.map_comp]
        rfl }
  map {p p'} α :=
    { app t := (barTotalObj.obj (S.obj t)).map α
      naturality t t' f := ((barTotalObj.map (S.map f)).naturality α).symm }
  map_id p := by
    ext t : 1
    exact (barTotalObj.obj (S.obj t)).map_id p
  map_comp α β := by
    ext t : 1
    exact (barTotalObj.obj (S.obj t)).map_comp α β

/-- Equivalence of abelian categories `ModuleCat.{u} ℤ ⥤ ModuleCat.{u} (ULift.{u} ℤ)` used to
apply the universe-matched bisimplicial Eilenberg–Zilber theorem over `ULift.{u} ℤ`. -/
private abbrev toULiftInt : ModuleCat.{u} ℤ ⥤ ModuleCat.{u} (ULift.{u} ℤ) :=
  ModuleCat.restrictScalars.{u} (ULift.ringEquiv (R := ℤ)).toRingHom

private theorem isZero_of_toULiftInt_isZero {M : ModuleCat.{u} ℤ}
    (h : IsZero (toULiftInt.obj M)) : IsZero M := by
  have : toULiftInt.{u}.IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (ULift.ringEquiv (R := ℤ))
  have hid : toULiftInt.map (𝟙 M) = toULiftInt.map (0 : M ⟶ M) := h.eq_of_src _ _
  exact (Limits.IsZero.iff_id_eq_zero M).2 (toULiftInt.map_injective hid)

/-- The alternating face map complex of `diag (barTotalBisimplicial S)` is acyclic in every
degree `n`. -/
private theorem isZero_homology_diag_barTotalBisimplicial (S : SimplicialObject (ModuleCat.{u} ℤ))
    (n : ℕ) :
    IsZero (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
      ((SimplicialObject.diag _).obj (barTotalBisimplicial S))).homology n) := by
  have : toULiftInt.{u}.IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (ULift.ringEquiv (R := ℤ))
  have : toULiftInt.{u}.Additive :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv_additive (ULift.ringEquiv (R := ℤ))
  apply isZero_of_toULiftInt_isZero
  let X' : SimplicialObject (SimplicialObject (ModuleCat.{u} (ULift.{u} ℤ))) :=
    ((SimplicialObject.whiskering _ _).obj
      ((SimplicialObject.whiskering _ _).obj toULiftInt.{u})).obj (barTotalBisimplicial S)
  let eDiag : (toULiftInt.{u}.mapHomologicalComplex _).obj
        ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
          ((SimplicialObject.diag _).obj (barTotalBisimplicial S))) ≅
      (alternatingFaceMapComplex (ModuleCat.{u} (ULift.{u} ℤ))).obj
        ((SimplicialObject.diag _).obj X') :=
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j hij ↦ by
      obtain rfl : j + 1 = i := by simpa using hij
      simp only [Iso.refl_hom, Functor.mapHomologicalComplex_obj_d,
        alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
        Functor.map_sum, Functor.map_zsmul]
      rfl
  refine IsZero.of_iso ?_
    (((((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
      ((SimplicialObject.diag _).obj (barTotalBisimplicial S))).sc n).mapHomologyIso
        toULiftInt.{u}).symm ≪≫ HomologicalComplex.homologyMapIso eDiag n)
  let K := (SimplicialObject.doubleComplex (ModuleCat.{u} (ULift.{u} ℤ))).obj X'
  have := isIso_homologyMap_barDiagAlexanderWhitney X' n
  refine IsZero.of_iso ?_ (asIso (HomologicalComplex.homologyMap
    (SimplicialObject.diagAlexanderWhitney X') n))
  let X := CochainComplex.spectralObject
    (CochainComplex.filtrationFunctor K.rowFiltration K.monotone_rowFiltration)
  refine IsZero.of_iso ?_ (K.rowFiltrationAbutmentIso n).symm
  have hrowIso : ∀ s : ℕ,
      (((HomologicalComplex.eval (ModuleCat.{u} (ULift.{u} ℤ))
          (ComplexShape.down ℕ) s).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K) ≅
        (toULiftInt.{u}.mapHomologicalComplex _).obj
          ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (barTotalObj.obj (S _⦋s⦌))) :=
    fun s ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j hij ↦ by
      obtain rfl : j + 1 = i := by simpa using hij
      dsimp only [Iso.refl_hom, Functor.mapHomologicalComplex_obj_d, HomologicalComplex.eval_map,
        K]
      erw [Category.id_comp, Category.comp_id]
      rw [SimplicialObject.doubleComplex_obj_d_f]
      simp only [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
        Functor.map_sum, Functor.map_zsmul]
      rfl
  have hpage2 : ∀ (p : ℤ) (q : ℤ), IsZero ((K.rowFiltrationSpectralSequence.page 2).X (p, q)) := by
    intro p q
    by_cases hq : q < 0
    · exact K.isZero_rowFiltrationSpectralSequence_page_two_X_of_neg p q hq
    · obtain ⟨s, rfl⟩ : ∃ s : ℕ, q = s := ⟨q.toNat, by omega⟩
      by_cases hp : 0 < p + 2 * (s : ℤ)
      · exact K.isZero_rowFiltrationSpectralSequence_page_two_X_of_pos p s hp
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, p + 2 * (s : ℤ) + k = 0 := ⟨(-(p + 2 * s)).toNat, by omega⟩
        have hzero : IsZero (toULiftInt.{u}.obj (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
            (barTotalObj.obj (S _⦋s⦌))).homology k)) :=
          toULiftInt.{u}.map_isZero (isZero_homology_barTotalObj (S _⦋s⦌) k)
        exact hzero.of_iso
          (K.rowFiltrationSpectralSequenceFirstPageXIso p s k hk ≪≫
            HomologicalComplex.homologyMapIso (hrowIso s) k ≪≫
            (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
              (barTotalObj.obj (S _⦋s⦌))).sc k).mapHomologyIso toULiftInt.{u})
  have hpage : ∀ (r : ℕ) (pq : ℤ × ℤ),
      IsZero ((K.rowFiltrationSpectralSequence.page (r + 2 : ℤ)).X pq) := by
    intro r
    induction r with
    | zero =>
      intro pq
      simpa using hpage2 pq.1 pq.2
    | succ r ih =>
      intro pq
      have hiso := K.rowFiltrationSpectralSequence.iso (r + 2) (r + 3) pq (by omega) (by omega)
      exact (ShortComplex.isZero_homology_of_isZero_X₂ _ (ih pq)).of_iso hiso.symm
  have hEInfty : ∀ s : ℕ, IsZero (X.EInfty s (-n)) := fun s ↦ by
    let r : ℕ := max s n + 3
    have hiso := K.rowFiltrationSpectralSequencePageXIsoEInfty (r + 2) (by omega)
      (-(n : ℤ) - s, s) (by omega) (by omega)
    have heq : (-(n : ℤ) - s, (s : ℤ)).1 + (-(n : ℤ) - s, (s : ℤ)).2 = -(n : ℤ) := by
      dsimp
      omega
    exact (hpage r (-(n : ℤ) - s, s)).of_iso
      ((hiso ≪≫ eqToIso (congrArg (X.EInfty s) heq)).symm)
  have hfil : ∀ s : ℕ, IsZero (X.abutmentFiltration s (-n)) := by
    intro s
    induction s with
    | zero => exact K.isZero_rowFiltration_abutmentFiltration (-n)
    | succ s ih =>
      have hcok : IsZero (cokernel (X.abutmentFiltrationMap s (-n))) :=
        (hEInfty s).of_iso (X.EInftyIsoCokernel s (-n)).symm
      have hsc : (ShortComplex.mk (X.abutmentFiltrationMap s (-n)) (cokernel.π _)
          (cokernel.condition _)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
          (mono_of_mono_fac (X.abutmentFiltrationMap_ι s (-n))) inferInstance
      exact hsc.exact.isZero_X₂ (ih.eq_of_src _ _) (hcok.eq_of_tgt _ _)
  have : IsIso (X.abutmentFiltrationι (n + 1) (-n)) :=
    K.isIso_rowFiltration_abutmentFiltrationι (n + 1) (-n) (by omega)
  exact (hfil (n + 1)).of_iso (asIso (X.abutmentFiltrationι (n + 1) (-n))).symm

/-- For every simplicial `ℤ`-module `S` and every `n : ℕ`, the alternating face map homology
`H_{n+1}(C_•(diag (barBisimplicial S)))` is canonically isomorphic to `H_n(C_•(S))`. -/
def homologyDiagBarBisimplicialIso (S : SimplicialObject (ModuleCat.{u} ℤ)) (n : ℕ) :
    ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
      ((SimplicialObject.diag _).obj (barBisimplicial S))).homology (n + 1) ≅
      ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj S).homology n := by
  let ι : S ⟶ (SimplicialObject.diag _).obj (barTotalBisimplicial S) :=
    { app m := (barTotalIncl.app (S.obj m)).app m
      naturality m m' f := by
        have h1 : S.map f ≫ (barTotalIncl.app (S.obj m')).app m' =
            (barTotalIncl.app (S.obj m)).app m' ≫ (barTotalObj.map (S.map f)).app m' :=
          congrArg (fun η ↦ η.app m') (barTotalIncl.naturality (S.map f))
        have h2 : (barTotalIncl.app (S.obj m)).app m ≫ (barTotalObj.obj (S.obj m)).map f =
            (barTotalIncl.app (S.obj m)).app m' := by
          have hn := ((barTotalIncl.app (S.obj m)).naturality f).symm
          change (barTotalIncl.app (S.obj m)).app m ≫ (barTotalObj.obj (S.obj m)).map f =
            𝟙 (S.obj m) ≫ (barTotalIncl.app (S.obj m)).app m' at hn
          rwa [Category.id_comp] at hn
        change S.map f ≫ (barTotalIncl.app (S.obj m')).app m' =
          (barTotalIncl.app (S.obj m)).app m ≫
            ((barTotalObj.obj (S.obj m)).map f ≫ (barTotalObj.map (S.map f)).app m')
        rw [h1, ← h2, Category.assoc] }
  let π : (SimplicialObject.diag _).obj (barTotalBisimplicial S) ⟶
      (SimplicialObject.diag _).obj (barBisimplicial S) :=
    { app m := (barTotalProj.app (S.obj m)).app m
      naturality m m' f := by
        have h1 : (barTotalObj.obj (S.obj m)).map f ≫ (barTotalProj.app (S.obj m)).app m' =
            (barTotalProj.app (S.obj m)).app m ≫ (barObj.obj (S.obj m)).map f :=
          (barTotalProj.app (S.obj m)).naturality f
        have h2 : (barTotalObj.map (S.map f)).app m' ≫ (barTotalProj.app (S.obj m')).app m' =
            (barTotalProj.app (S.obj m)).app m' ≫ (barObj.map (S.map f)).app m' :=
          congrArg (fun η ↦ η.app m') (barTotalProj.naturality (S.map f))
        change ((barTotalObj.obj (S.obj m)).map f ≫ (barTotalObj.map (S.map f)).app m') ≫
            (barTotalProj.app (S.obj m')).app m' =
          (barTotalProj.app (S.obj m)).app m ≫
            ((barObj.obj (S.obj m)).map f ≫ (barObj.map (S.map f)).app m')
        rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc] }
  let sc : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
    ShortComplex.mk
      ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).map ι)
      ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).map π)
      (by
        ext m : 1
        exact (fun {T : ShortComplex (ModuleCat.{u} ℤ)} (_ : T.ShortExact) ↦ T.zero)
          (barTotalShortExactDegree (S _⦋m⦌) m))
  have hse : sc.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun m ↦ by
      exact barTotalShortExactDegree (S _⦋m⦌) m
  have hex3 := hse.homology_exact₃ (n + 1) n rfl
  have hex1 := hse.homology_exact₁ (n + 1) n rfl
  have : Mono (hse.δ (n + 1) n rfl) :=
    hex3.mono_g ((isZero_homology_diag_barTotalBisimplicial S (n + 1)).eq_of_src _ _)
  have : Epi (hse.δ (n + 1) n rfl) :=
    hex1.epi_f ((isZero_homology_diag_barTotalBisimplicial S n).eq_of_tgt _ _)
  have : IsIso (hse.δ (n + 1) n rfl) := isIso_of_mono_of_epi _
  exact asIso (hse.δ (n + 1) n rfl)

/-- The free `R`-module bisimplicial object `R[barBisimplicial S]` obtained by applying
`sigmaConst.obj (ModuleCat.of R R)` degreewise in both directions. -/
@[expose] def barBisimplicialChains (R : Type u) [CommRing R]
    (S : SimplicialObject (ModuleCat.{u} ℤ)) :
    SimplicialObject (SimplicialObject (ModuleCat.{u} R)) :=
  ((SimplicialObject.whiskering _ _).obj
    ((SimplicialObject.whiskering _ _).obj
      (forget (ModuleCat.{u} ℤ) ⋙ Limits.sigmaConst.obj (ModuleCat.of R R)))).obj
    (barBisimplicial S)

/-- Endomorphism of `barBisimplicialChains R S` induced by multiplication by `k : ℤ` on `S`. -/
@[expose] def barBisimplicialChainsPowerMap (R : Type u) [CommRing R]
    (S : SimplicialObject (ModuleCat.{u} ℤ)) (k : ℤ) :
    barBisimplicialChains R S ⟶ barBisimplicialChains R S where
  app p :=
    { app t := (Limits.sigmaConst.obj (ModuleCat.of R R)).map
        ((simplicialPowerMap (barObj.obj (S.obj t)) k).app p)
      naturality t t' f := by
        dsimp only [barBisimplicialChains, SimplicialObject.whiskering, Functor.whiskeringRight,
          Functor.comp_obj, Functor.comp_map, barBisimplicial]
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        have hcomm : (barObj.map (S.map f)).app p ≫ (k • 𝟙 ((barObj.obj (S.obj t')).obj p)) =
            (k • 𝟙 ((barObj.obj (S.obj t)).obj p)) ≫ (barObj.map (S.map f)).app p := by
          rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]
        exact congrArg (CategoryTheory.forget (ModuleCat.{u} ℤ)).map hcomm }
  naturality p p' α := by
    ext t : 1
    change (Limits.sigmaConst.obj (ModuleCat.of R R)).map
        ((CategoryTheory.forget (ModuleCat.{u} ℤ)).map ((barObj.obj (S.obj t)).map α)) ≫
      (Limits.sigmaConst.obj (ModuleCat.of R R)).map
        ((simplicialPowerMap (barObj.obj (S.obj t)) k).app p') =
      (Limits.sigmaConst.obj (ModuleCat.of R R)).map
        ((simplicialPowerMap (barObj.obj (S.obj t)) k).app p) ≫
      (Limits.sigmaConst.obj (ModuleCat.of R R)).map
        ((CategoryTheory.forget (ModuleCat.{u} ℤ)).map ((barObj.obj (S.obj t)).map α))
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact (simplicialPowerMap (barObj.obj (S.obj t)) k).naturality α

@[simp]
theorem barBisimplicialChainsPowerMap_one (R : Type u) [CommRing R]
    (S : SimplicialObject (ModuleCat.{u} ℤ)) :
    barBisimplicialChainsPowerMap R S 1 = 𝟙 _ := by
  ext p t : 2
  change (Limits.sigmaConst.obj (ModuleCat.of R R)).map
    ((simplicialPowerMap (barObj.obj (S.obj t)) 1).app p) = 𝟙 _
  rw [simplicialPowerMap_one]
  exact CategoryTheory.Functor.map_id _ _

theorem barBisimplicialChainsPowerMap_mul (R : Type u) [CommRing R]
    (S : SimplicialObject (ModuleCat.{u} ℤ)) (k l : ℤ) :
    barBisimplicialChainsPowerMap R S (k * l) =
      barBisimplicialChainsPowerMap R S l ≫ barBisimplicialChainsPowerMap R S k := by
  ext p t : 2
  change (Limits.sigmaConst.obj (ModuleCat.of R R)).map
      ((simplicialPowerMap (barObj.obj (S.obj t)) (k * l)).app p) =
    (Limits.sigmaConst.obj (ModuleCat.of R R)).map
        ((simplicialPowerMap (barObj.obj (S.obj t)) l).app p) ≫
      (Limits.sigmaConst.obj (ModuleCat.of R R)).map
        ((simplicialPowerMap (barObj.obj (S.obj t)) k).app p)
  rw [simplicialPowerMap_mul, NatTrans.comp_app, Functor.map_comp]

/-! ### 2. Iterated bar Eilenberg–Mac Lane model `emBar G m` (`K(G, m)`) -/

/-- The canonical iterated simplicial bar Eilenberg–Mac Lane model `K(G, m)` as a simplicial
`ℤ`-module: `emBar G 1 = barObj (Additive G)` and
`emBar G (m + 1) = diag (barBisimplicial (emBar G m))` for `m ≥ 1`. -/
@[expose] def emBar (G : Type u) [CommGroup G] : ℕ → SimplicialObject (ModuleCat.{u} ℤ)
  | 0 => constSimpObj.obj (ModuleCat.of ℤ (Additive G))
  | 1 => barObj.obj (ModuleCat.of ℤ (Additive G))
  | m + 2 => (SimplicialObject.diag _).obj (barBisimplicial (emBar G (m + 1)))

/-- The underlying simplicial set of `emBar G m`. -/
abbrev emBarSSet (G : Type u) [CommGroup G] (m : ℕ) : SSet.{u} :=
  emBar G m ⋙ forget (ModuleCat.{u} ℤ)

instance instKanComplexEmBarSSet (G : Type u) [CommGroup G] (m : ℕ) :
    SSet.KanComplex (emBarSSet G m) :=
  SimplicialObject.kanComplex_comp_forget_moduleCat (emBar G m)

instance instSubsingletonEmBarZero (G : Type u) [CommGroup G] :
    ∀ (m : ℕ) [NeZero m], Subsingleton ((emBar G m) _⦋0⦌)
  | 0, h => absurd rfl h.out
  | 1, _ => by
    unfold emBar
    exact instSubsingletonBarObjZero (ModuleCat.of ℤ (Additive G))
  | m + 2, _ => by
    unfold emBar barBisimplicial
    exact instSubsingletonBarObjZero ((emBar G (m + 1)) _⦋0⦌)

/-- The alternating face map homology of `emBar G m` vanishes in every degree `j ≠ m`. -/
theorem isZero_homology_emBar (G : Type u) [CommGroup G] :
    ∀ (m : ℕ) [NeZero m] {j : ℕ}, j ≠ m →
      IsZero (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (emBar G m)).homology j)
  | 0, h, _, _ => absurd rfl h.out
  | 1, _, _, hj => isZero_homology_barObj (ModuleCat.of ℤ (Additive G)) hj
  | m + 2, _, 0, _ => by
    have : Subsingleton (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
        (emBar G (m + 2))).sc 0).X₂ := instSubsingletonEmBarZero G (m + 2)
    exact ShortComplex.isZero_homology_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton _)
  | m + 2, _, j + 1, hj => by
    have hj' : j ≠ m + 1 := by omega
    exact (isZero_homology_emBar G (m + 1) hj').of_iso
      (homologyDiagBarBisimplicialIso (emBar G (m + 1)) j)

/-- The degree-`m` alternating face map homology of `emBar G m` is canonically isomorphic to
`Additive G`. -/
def homologyEmBarSelfIso (G : Type u) [CommGroup G] :
    ∀ (m : ℕ) [NeZero m],
      ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (emBar G m)).homology m ≅
        ModuleCat.of ℤ (Additive G)
  | 0, h => absurd rfl h.out
  | 1, _ => homologyOneBarObjIso (ModuleCat.of ℤ (Additive G))
  | m + 2, _ =>
    homologyDiagBarBisimplicialIso (emBar G (m + 1)) (m + 1) ≪≫
      homologyEmBarSelfIso G (m + 1)

/-- `emBarSSet G m` is path-connected (`π₀` is a subsingleton) for every `m ≥ 1`. -/
theorem subsingleton_piZero_emBarSSet (G : Type u) [CommGroup G] (m : ℕ) [NeZero m] :
    Subsingleton (SSet.KanComplex.π 0 (emBarSSet G m) (0 : (emBar G m) _⦋0⦌)) := by
  have hz : IsZero (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (emBar G m)).homology 0) :=
    isZero_homology_emBar G m (NeZero.ne' m)
  have : Subsingleton (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
      (emBar G m)).homology 0) :=
    ⟨fun a b ↦ by
      have hid : 𝟙 (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
          (emBar G m)).homology 0) = 0 := hz.eq_of_src _ _
      have ha : a = 0 := (ModuleCat.id_apply _ a).symm.trans (congrArg (fun f ↦ f a) hid)
      have hb : b = 0 := (ModuleCat.id_apply _ b).symm.trans (congrArg (fun f ↦ f b) hid)
      exact ha.trans hb.symm⟩
  exact (SimplicialObject.piZeroEquivAlternatingFaceMapComplexHomology (emBar G m)).subsingleton

/-- Every positive homotopy group `π_{j+1}(emBarSSet G m, 0)` with `j + 1 ≠ m` vanishes. -/
theorem subsingleton_pi_emBarSSet_of_ne (G : Type u) [CommGroup G] (m : ℕ) [NeZero m]
    {j : ℕ} (hj : j + 1 ≠ m) :
    Subsingleton (SSet.KanComplex.π (j + 1) (emBarSSet G m) (0 : (emBar G m) _⦋0⦌)) := by
  have hz := isZero_homology_emBar G m hj
  have : Subsingleton (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
      (emBar G m)).homology (j + 1)) :=
    ⟨fun a b ↦ by
      have hid : 𝟙 (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
          (emBar G m)).homology (j + 1)) = 0 := hz.eq_of_src _ _
      have ha : a = 0 := (ModuleCat.id_apply _ a).symm.trans (congrArg (fun f ↦ f a) hid)
      have hb : b = 0 := (ModuleCat.id_apply _ b).symm.trans (congrArg (fun f ↦ f b) hid)
      exact ha.trans hb.symm⟩
  have : Subsingleton (Additive (SSet.KanComplex.π (j + 1) (emBarSSet G m)
      (0 : (emBar G m) _⦋0⦌))) :=
    (SimplicialObject.piAddEquivAlternatingFaceMapComplexHomology
      (emBar G m) j).toEquiv.subsingleton
  exact Additive.ofMul.injective.subsingleton

/-- Canonical group isomorphism `π_{n+1}(emBarSSet G (n + 1), 0) ≃* G` certifying that
`emBarSSet G (n + 1)` is a simplicial Eilenberg–Mac Lane Kan complex of type `K(G, n + 1)`. -/
def emBarPiMulEquiv (G : Type u) [CommGroup G] (n : ℕ) :
    SSet.KanComplex.π (n + 1) (emBarSSet G (n + 1)) (0 : (emBar G (n + 1)) _⦋0⦌) ≃* G :=
  let eAdd : Additive (SSet.KanComplex.π (n + 1) (emBarSSet G (n + 1))
        (0 : (emBar G (n + 1)) _⦋0⦌)) ≃+ Additive G :=
    (SimplicialObject.piAddEquivAlternatingFaceMapComplexHomology (emBar G (n + 1)) n).trans
      (homologyEmBarSelfIso G (n + 1)).toLinearEquiv.toAddEquiv
  { toFun a := Additive.toMul (eAdd (Additive.ofMul a))
    invFun g := Additive.toMul (eAdd.symm (Additive.ofMul g))
    left_inv a := by simp
    right_inv g := by simp
    map_mul' a b := by
      change Additive.toMul (eAdd (Additive.ofMul a + Additive.ofMul b)) = _
      rw [map_add, toMul_add] }

/-- Multiplication by `k : ℤ` on `emBar G (n + 1)` induces the `k`-th power map `g ↦ g ^ k` on
`π_{n+1}(emBarSSet G (n + 1), 0) ≃* G`. -/
theorem emBarPiMulEquiv_powerMap (G : Type u) [CommGroup G] (n : ℕ) (k : ℤ)
    (a : SSet.KanComplex.π (n + 1) (emBarSSet G (n + 1)) (0 : (emBar G (n + 1)) _⦋0⦌)) :
    emBarPiMulEquiv G n
        (SSet.KanComplex.π.map (simplicialPowerMap (emBar G (n + 1)) k)
          (map_zero ((k • 𝟙 (emBar G (n + 1))).app _).hom) a) =
      (emBarPiMulEquiv G n a) ^ k := by
  have hnat := SimplicialObject.piAddEquivAlternatingFaceMapComplexHomology_map
    (G := emBar G (n + 1)) (n := n) (k • 𝟙 (emBar G (n + 1))) a
  have hlin : HomologicalComplex.homologyMap
        ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).map (k • 𝟙 (emBar G (n + 1)))) (n + 1) =
      k • 𝟙 (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
        (emBar G (n + 1))).homology (n + 1)) := by
    change (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) (n + 1)).map
        ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).map (k • 𝟙 (emBar G (n + 1)))) = _
    rw [Functor.map_zsmul, CategoryTheory.Functor.map_id, Functor.map_zsmul,
      CategoryTheory.Functor.map_id]
    rfl
  let x₁ : Additive G := (homologyEmBarSelfIso G (n + 1)).hom
      (SimplicialObject.piAddEquivAlternatingFaceMapComplexHomology (emBar G (n + 1)) n
        (.ofMul (SSet.KanComplex.π.map (simplicialPowerMap (emBar G (n + 1)) k)
          (map_zero ((k • 𝟙 (emBar G (n + 1))).app _).hom) a)))
  let x₀ : Additive G := (homologyEmBarSelfIso G (n + 1)).hom
      (SimplicialObject.piAddEquivAlternatingFaceMapComplexHomology (emBar G (n + 1)) n
        (.ofMul a))
  have hadd : x₁ = k • x₀ := by
    change (homologyEmBarSelfIso G (n + 1)).hom
      (SimplicialObject.piAddEquivAlternatingFaceMapComplexHomology (emBar G (n + 1)) n
        (.ofMul (SSet.KanComplex.π.map
          (Functor.whiskerRight (k • 𝟙 (emBar G (n + 1))) (forget (ModuleCat.{u} ℤ)))
          (map_zero ((k • 𝟙 (emBar G (n + 1))).app _).hom) a))) = _
    rw [hnat, hlin]
    change (homologyEmBarSelfIso G (n + 1)).hom.hom (k • _) = _
    exact map_zsmul (homologyEmBarSelfIso G (n + 1)).hom.hom k _
  change Additive.toMul x₁ = (Additive.toMul x₀) ^ k
  rw [hadd, toMul_zsmul]

/-! ### 3. Power-map action and homology comparisons for `emBarSSet G m` -/

/-- The endomorphism `(ψ_k)_*` on `H_q(emBarSSet G m, R)` induced by multiplication by `k : ℤ`. -/
@[expose] def emBarPowerHomologyMap (R : Type u) [CommRing R] (G : Type u) [CommGroup G]
    (m : ℕ) (k : ℤ) (q : ℕ) :
    ((emBarSSet G m).chainComplex (ModuleCat.of R R)).homology q ⟶
      ((emBarSSet G m).chainComplex (ModuleCat.of R R)).homology q :=
  HomologicalComplex.homologyMap
    (SSet.chainComplexMap (simplicialPowerMap (emBar G m) k) (ModuleCat.of R R)) q

/-- **Degree-`1` comparison**: `H_q(emBarSSet G 1, R) ≅ H_q(G, R)`. -/
def emBarOneHomologyIsoGroupHomology (R : Type u) [CommRing R] (G : Type u) [CommGroup G]
    (q : ℕ) :
    ((emBarSSet G 1).chainComplex (ModuleCat.of R R)).homology q ≅
      groupHomology (Rep.trivial R G R) q :=
  HomologicalComplex.homologyMapIso
    (barChainsIsoInhomogeneousChains R (ModuleCat.of ℤ (Additive G))) q

/-- `emBarOneHomologyIsoGroupHomology` intertwines `emBarPowerHomologyMap R G 1 k q` with
`groupHomologyZpowMap R G k q`. -/
theorem emBarOneHomologyIsoGroupHomology_naturality (R : Type u) [CommRing R]
    (G : Type u) [CommGroup G] (k : ℤ) (q : ℕ) :
    emBarPowerHomologyMap R G 1 k q ≫ (emBarOneHomologyIsoGroupHomology R G q).hom =
      (emBarOneHomologyIsoGroupHomology R G q).hom ≫ groupHomologyZpowMap R G k q :=
  barChainsIsoInhomogeneousChains_homology_zpow R (ModuleCat.of ℤ (Additive G)) k q

private def emBarSuccSimpIso (R : Type u) [CommRing R] (G : Type u) [CommGroup G] (n : ℕ) :
    ((SimplicialObject.whiskering _ _).obj (Limits.sigmaConst.obj (ModuleCat.of R R))).obj
        (emBarSSet G (n + 2)) ≅
      (SimplicialObject.diag _).obj (barBisimplicialChains R (emBar G (n + 1))) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {p q} f ↦ by
    change (Limits.sigmaConst.obj (ModuleCat.of R R)).map
        ((CategoryTheory.forget (ModuleCat.{u} ℤ)).map
          ((barObj.obj ((emBar G (n + 1)).obj p)).map f ≫
            (barObj.map ((emBar G (n + 1)).map f)).app q)) ≫ 𝟙 _ =
      𝟙 _ ≫
        (Limits.sigmaConst.obj (ModuleCat.of R R)).map
          ((CategoryTheory.forget (ModuleCat.{u} ℤ)).map
            ((barObj.obj ((emBar G (n + 1)).obj p)).map f)) ≫
        (Limits.sigmaConst.obj (ModuleCat.of R R)).map
          ((CategoryTheory.forget (ModuleCat.{u} ℤ)).map
            ((barObj.map ((emBar G (n + 1)).map f)).app q))
    rw [Category.comp_id, Category.id_comp, Functor.map_comp, Functor.map_comp]

private def emBarSuccChainsIso (R : Type u) [CommRing R] (G : Type u) [CommGroup G] (n : ℕ) :
    (emBarSSet G (n + 2)).chainComplex (ModuleCat.of R R) ≅
      (alternatingFaceMapComplex (ModuleCat.{u} R)).obj
        ((SimplicialObject.diag _).obj (barBisimplicialChains R (emBar G (n + 1)))) :=
  (alternatingFaceMapComplex (ModuleCat.{u} R)).mapIso (emBarSuccSimpIso R G n)

private theorem emBarSuccChainsIso_naturality (R : Type u) [CommRing R] (G : Type u) [CommGroup G]
    (n : ℕ) (k : ℤ) :
    SSet.chainComplexMap (simplicialPowerMap (emBar G (n + 2)) k) (ModuleCat.of R R) ≫
        (emBarSuccChainsIso R G n).hom =
      (emBarSuccChainsIso R G n).hom ≫
        (alternatingFaceMapComplex (ModuleCat.{u} R)).map
          ((SimplicialObject.diag _).map (barBisimplicialChainsPowerMap R (emBar G (n + 1)) k)) :=
  by
  change (alternatingFaceMapComplex (ModuleCat.{u} R)).map _ ≫
      (alternatingFaceMapComplex (ModuleCat.{u} R)).map (emBarSuccSimpIso R G n).hom =
    (alternatingFaceMapComplex (ModuleCat.{u} R)).map (emBarSuccSimpIso R G n).hom ≫
      (alternatingFaceMapComplex (ModuleCat.{u} R)).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

/-- **Inductive delooping comparison**: for every `m ≥ 1`,
`H_q(emBarSSet G (m + 1), R) ≅ H_q(Tot(doubleComplex (barBisimplicialChains R (emBar G m))))`. -/
def emBarSuccHomologyIsoTotal (R : Type u) [CommRing R] (G : Type u) [CommGroup G]
    (m : ℕ) [NeZero m] (q : ℕ) :
    ((emBarSSet G (m + 1)).chainComplex (ModuleCat.of R R)).homology q ≅
      (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj
        (barBisimplicialChains R (emBar G m))).total (ComplexShape.down ℕ)).homology q :=
  match m, ‹NeZero m› with
  | 0, h => absurd rfl h.out
  | n + 1, _ =>
    have : IsIso (HomologicalComplex.homologyMap
        (SimplicialObject.diagAlexanderWhitney
          (barBisimplicialChains R (emBar G (n + 1)))) q) :=
      isIso_homologyMap_barDiagAlexanderWhitney (barBisimplicialChains R (emBar G (n + 1))) q
    HomologicalComplex.homologyMapIso (emBarSuccChainsIso R G n) q ≪≫
      asIso (HomologicalComplex.homologyMap
        (SimplicialObject.diagAlexanderWhitney (barBisimplicialChains R (emBar G (n + 1)))) q)

/-- `emBarSuccHomologyIsoTotal` intertwines `emBarPowerHomologyMap R G (m + 1) k q` with
`barBisimplicialChainsPowerMap R (emBar G m) k`. -/
theorem emBarSuccHomologyIsoTotal_naturality (R : Type u) [CommRing R] (G : Type u) [CommGroup G]
    (m : ℕ) [NeZero m] (k : ℤ) (q : ℕ) :
    emBarPowerHomologyMap R G (m + 1) k q ≫ (emBarSuccHomologyIsoTotal R G m q).hom =
      (emBarSuccHomologyIsoTotal R G m q).hom ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map
            ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).map
              (barBisimplicialChainsPowerMap R (emBar G m) k)) (ComplexShape.down ℕ)) q := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    simp only [emBarPowerHomologyMap, emBarSuccHomologyIsoTotal, Iso.trans_hom,
      HomologicalComplex.homologyMapIso_hom, asIso_hom, Category.assoc]
    rw [← HomologicalComplex.homologyMap_comp_assoc, emBarSuccChainsIso_naturality,
      HomologicalComplex.homologyMap_comp_assoc, ← HomologicalComplex.homologyMap_comp,
      SimplicialObject.diagAlexanderWhitney_naturality, HomologicalComplex.homologyMap_comp]

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarBisimplicialModel
