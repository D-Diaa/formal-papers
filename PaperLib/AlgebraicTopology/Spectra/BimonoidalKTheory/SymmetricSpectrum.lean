/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import PaperLib.AlgebraicTopology.Spectra.Sequential.Comparison
public import PaperLib.AlgebraicTopology.Spectra.StableHomotopyGroup
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.AlgebraicTopology.Spectra.Colimits

/-!
# Universe-Polymorphic Symmetric Spectra, Geometric Realization, and $\pi_0^{\mathrm{st}}$

This module develops universe-polymorphic symmetric spectra `PaperLib.SymmetricSpectrumUniv.{w}`,
their levelwise pointed geometric realization functor `PaperLib.SymmetricSpectrumUniv.realizeTop`
into `PaperLib.TopSequentialSpectrum.{w}`, level fibrancy and positive-$\Omega$ spectrum
predicates, and the zeroth stable homotopy group functor
`PaperLib.SymmetricSpectrumUniv.stablePiZero`.

## Main definitions

* `PaperLib.SSet.S1Univ`, `PaperLib.PointedSSet.circleUniv`,
  `PaperLib.SymmetricSequence.sphereUniv`, `PaperLib.SymmetricSpectrumUniv`: universe-polymorphic
  simplicial circle, pointed simplicial circle, sphere symmetric sequence, and symmetric spectra
  `Mod SymmetricSequence.{w} PaperLib.SymmetricSequence.sphereUniv.{w}`.
* `PaperLib.PointedSSet.circleUnivZeroIso`, `PaperLib.SymmetricSpectrumUniv.zeroEquivalence`:
  universe-`0` comparisons with `TauCeti.PointedSSet.circle` and `TauCeti.SymmetricSpectrum`.
* `PaperLib.PointedSSet.toBasedTop`, `PaperLib.PointedSSet.toBasedTopMap`,
  `PaperLib.PointedSSet.toBasedTopFunctor`: pointed Milnor geometric realization functor
  `TauCeti.PointedSSet.{w} ⥤ TauCeti.BasedTopologicalSpace.{w}`.
* `PaperLib.SymmetricSpectrumUniv.IsLevelFibrant`,
  `PaperLib.SymmetricSpectrumUniv.IsPositiveOmega`: levelwise Kan-complex fibrancy and
  positive-$\Omega$ spectrum predicates.
* `PaperLib.SymmetricSpectrumUniv.realizeAdjointStructureMap`,
  `PaperLib.SymmetricSpectrumUniv.realizeTop`: levelwise geometric realization functor
  `PaperLib.SymmetricSpectrumUniv.{w} ⥤ PaperLib.TopSequentialSpectrum.{w}` via the triangulated
  prism cylinder `SSet.toTopCylinder`.
* `PaperLib.SymmetricSpectrumUniv.stablePiZero`,
  `PaperLib.SymmetricSpectrumUniv.stablePiZeroMap`,
  `PaperLib.SymmetricSpectrumUniv.stablePiZeroFunctor`: zeroth stable homotopy group functor
  $\pi_0^{\mathrm{st}} : \mathrm{Sp}^\Sigma_w \to \mathbf{Ab}$.

## Main results

* `PaperLib.SSet.toTopCylinder_naturality`: naturality of the triangulated prism cylinder
  `SSet.toTopCylinder` with respect to morphisms of simplicial sets.
* `PaperLib.SSet.S1Univ_zero_eq`: definitional coincidence `S1Univ.{0} = SSet.S1` at universe `0`.
* `PaperLib.SymmetricSpectrumUniv.stablePiZero_id`,
  `PaperLib.SymmetricSpectrumUniv.stablePiZero_comp`: functoriality of `stablePiZeroMap`.
* `PaperLib.SymmetricSpectrumUniv.instSubsingletonStablePiZeroInitial`: vanishing of
  $\pi_0^{\mathrm{st}}$ on the initial symmetric spectrum $\bot$.

## References

* M. Hovey, B. Shipley, J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000), 149–208.
* P. G. Goerss, J. F. Jardine, *Simplicial Homotopy Theory*, Birkhäuser, Basel, 2009.
* J. Milnor, *The Geometric Realization of a Semi-Simplicial Complex*, Ann. of Math. 65 (1957),
  357–362.
* A. D. Elmendorf, M. A. Mandell, *Rings, modules, and algebras in infinite loop space theory*,
  Adv. Math. 205 (2006), 163–228.
-/

public section

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Simplicial unitInterval
open _root_.TauCeti
open scoped DayFunctor Topology.Homotopy ContinuousMap

namespace PaperLib

/-! ### 1. Naturality of the triangulated cylinder `SSet.toTopCylinder` -/

namespace SSet

/-- Naturality of the triangulated prism cylinder `SSet.toTopCylinder` with respect to morphisms
of simplicial sets `f : X ⟶ Y`. -/
theorem toTopCylinder_naturality {X Y : _root_.SSet.{w}} (f : X ⟶ Y) (z : |X|) (t : I) :
    _root_.SSet.toTop.map (f ▷ Δ[1]) (_root_.SSet.toTopCylinder X (z, t)) =
      _root_.SSet.toTopCylinder Y (_root_.SSet.toTop.map f z, t) := by
  let g₁ : |X| ⟶ |Y ⊗ Δ[1]| :=
    TopCat.ofHom ((_root_.SSet.toTop.map (f ▷ Δ[1])).hom.comp
      ((_root_.SSet.toTopCylinder X).comp ⟨fun x => (x, t), by fun_prop⟩))
  let g₂ : |X| ⟶ |Y ⊗ Δ[1]| :=
    TopCat.ofHom ((_root_.SSet.toTopCylinder Y).comp
      ⟨fun x => (_root_.SSet.toTop.map f x, t), by fun_prop⟩)
  have hfg : g₁ = g₂ := _root_.SSet.toTop_hom_ext fun n x u => by
    change _root_.SSet.toTop.map (f ▷ Δ[1])
        (_root_.SSet.toTopCylinder X (_root_.SSet.toTopObjMk x u, t)) =
      _root_.SSet.toTopCylinder Y (_root_.SSet.toTop.map f (_root_.SSet.toTopObjMk x u), t)
    rw [_root_.SSet.toTopCylinder_toTopObjMk, _root_.SSet.toTop_map_toTopObjMk,
      _root_.SSet.toTopCylinder_toTopObjMk, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← MonoidalCategory.comp_whiskerRight, _root_.SSet.yonedaEquiv_symm_comp]
  exact ConcreteCategory.congr_hom hfg z

/-! ### 2. Universe-polymorphic simplicial circle, sphere monoid, and symmetric spectra -/

/-- Universe-polymorphic simplicial circle `Δ[1]/∂Δ[1]` in `SSet.{w}`. -/
noncomputable def S1Univ : _root_.SSet.{w} :=
  Limits.colimit <|
    Limits.parallelPair (_root_.SSet.stdSimplex.δ 0 : (Δ[0] : _root_.SSet.{w}) ⟶ Δ[1])
      (_root_.SSet.stdSimplex.δ 1)

/-- At universe `0`, `S1Univ.{0}` coincides definitionally with `SSet.S1`. -/
theorem S1Univ_zero_eq : S1Univ.{0} = _root_.SSet.S1 :=
  (rfl)

namespace S1Univ

/-- Quotient projection `Δ[1] ⟶ S1Univ.{w}`. -/
noncomputable def quotient : (Δ[1] : _root_.SSet.{w}) ⟶ S1Univ.{w} :=
  coequalizer.π (_root_.SSet.stdSimplex.δ 0 : (Δ[0] : _root_.SSet.{w}) ⟶ Δ[1])
    (_root_.SSet.stdSimplex.δ 1)

/-- Descend a morphism `f : Δ[1] ⟶ X` identifying the two endpoints to `S1Univ.{w} ⟶ X`. -/
noncomputable def desc {X : _root_.SSet.{w}} (f : (Δ[1] : _root_.SSet.{w}) ⟶ X)
    (h : _root_.SSet.stdSimplex.δ 0 ≫ f = _root_.SSet.stdSimplex.δ 1 ≫ f) : S1Univ.{w} ⟶ X :=
  coequalizer.desc f h

@[reassoc (attr := simp)]
theorem quotient_desc {X : _root_.SSet.{w}} (f : (Δ[1] : _root_.SSet.{w}) ⟶ X)
    (h : _root_.SSet.stdSimplex.δ 0 ≫ f = _root_.SSet.stdSimplex.δ 1 ≫ f) :
    quotient.{w} ≫ desc f h = f :=
  coequalizer.π_desc f h

/-- Distinguished basepoint `Δ[0] ⟶ S1Univ.{w}`. -/
noncomputable def basepoint : (Δ[0] : _root_.SSet.{w}) ⟶ S1Univ.{w} :=
  _root_.SSet.stdSimplex.δ 0 ≫ quotient.{w}

@[reassoc (attr := simp)]
theorem δ_quotient (i : Fin 2) :
    _root_.SSet.stdSimplex.δ i ≫ quotient.{w} = basepoint.{w} := by
  fin_cases i
  · rfl
  · exact (coequalizer.condition
      (_root_.SSet.stdSimplex.δ 0 : (Δ[0] : _root_.SSet.{w}) ⟶ Δ[1])
      (_root_.SSet.stdSimplex.δ 1)).symm

@[ext]
theorem hom_ext {X : _root_.SSet.{w}} {f g : S1Univ.{w} ⟶ X}
    (h : quotient.{w} ≫ f = quotient.{w} ≫ g) : f = g :=
  coequalizer.hom_ext h

end S1Univ

end SSet

namespace PointedSSet

/-- Universe-polymorphic pointed simplicial interval `(Δ[1], δ 0)` in `PointedSSet.{w}`. -/
noncomputable abbrev intervalUniv : _root_.TauCeti.PointedSSet.{w} :=
  Under.mk (_root_.SSet.stdSimplex.δ 0 : (Δ[0] : _root_.SSet.{w}) ⟶ Δ[1])

/-- Universe-polymorphic pointed simplicial circle `S¹_w` in `PointedSSet.{w}`. -/
noncomputable abbrev circleUniv : _root_.TauCeti.PointedSSet.{w} :=
  Under.mk SSet.S1Univ.basepoint.{w}

/-- Pointed quotient map `intervalUniv.{w} ⟶ circleUniv.{w}`. -/
@[expose]
noncomputable def circleQuotientUniv : intervalUniv.{w} ⟶ circleUniv.{w} :=
  Under.homMk SSet.S1Univ.quotient.{w} (SSet.S1Univ.δ_quotient 0)

@[simp]
theorem circleQuotientUniv_right :
    circleQuotientUniv.{w}.right = SSet.S1Univ.quotient.{w} :=
  rfl

/-- Based descent out of `circleUniv.{w}`. -/
noncomputable def circleDescUniv {X : _root_.TauCeti.PointedSSet.{w}}
    (f : intervalUniv.{w} ⟶ X)
    (h : _root_.SSet.stdSimplex.δ 1 ≫ f.right = X.hom) : circleUniv.{w} ⟶ X :=
  Under.homMk (SSet.S1Univ.desc f.right ((Under.w f).trans h.symm)) (by
    rw [show circleUniv.{w}.hom = SSet.S1Univ.basepoint.{w} from Under.mk_hom _,
      SSet.S1Univ.basepoint, Category.assoc, SSet.S1Univ.quotient_desc]
    exact Under.w f)

@[simp]
theorem circleQuotientUniv_circleDescUniv {X : _root_.TauCeti.PointedSSet.{w}}
    (f : intervalUniv.{w} ⟶ X)
    (h : _root_.SSet.stdSimplex.δ 1 ≫ f.right = X.hom) :
    circleQuotientUniv.{w} ≫ circleDescUniv f h = f := by
  apply Under.UnderMorphism.ext
  simp [circleDescUniv]

@[ext]
theorem circleUnivHom_ext {X : _root_.TauCeti.PointedSSet.{w}} {f g : circleUniv.{w} ⟶ X}
    (h : circleQuotientUniv.{w} ≫ f = circleQuotientUniv.{w} ≫ g) : f = g := by
  apply Under.UnderMorphism.ext
  apply SSet.S1Univ.hom_ext
  simpa only [Under.comp_right, circleQuotientUniv_right] using congrArg Under.Hom.right h

/-- Canonical isomorphism `circleUniv.{0} ≅ TauCeti.PointedSSet.circle` in `PointedSSet.{0}`. -/
noncomputable def circleUnivZeroIso : circleUniv.{0} ≅ _root_.TauCeti.PointedSSet.circle where
  hom := circleDescUniv _root_.TauCeti.PointedSSet.circleQuotient
    (by simp [_root_.TauCeti.PointedSSet.circleQuotient_right])
  inv := _root_.TauCeti.PointedSSet.circleDesc circleQuotientUniv.{0} (by simp)
  hom_inv_id := by
    apply circleUnivHom_ext
    rw [← Category.assoc, circleQuotientUniv_circleDescUniv,
      _root_.TauCeti.PointedSSet.circleQuotient_circleDesc, Category.comp_id]
  inv_hom_id := by
    apply _root_.TauCeti.PointedSSet.circleHom_ext
    rw [← Category.assoc, _root_.TauCeti.PointedSSet.circleQuotient_circleDesc,
      circleQuotientUniv_circleDescUniv, Category.comp_id]

/-! ### 3. Pointed geometric realization of pointed simplicial sets -/

/-- Pointed geometric realization `(|K|, |*|)` of a pointed simplicial set `K`. -/
@[expose]
noncomputable def toBasedTop (K : _root_.TauCeti.PointedSSet.{w}) :
    _root_.TauCeti.BasedTopologicalSpace.{w} where
  carrier := |K.right|
  basepoint := _root_.SSet.toTop.map K.hom default

/-- Pointed continuous map `(|K|, |*|) ⟶ (|L|, |*|)` induced by a morphism `g : K ⟶ L` of
pointed simplicial sets. -/
@[expose]
noncomputable def toBasedTopMap {K L : _root_.TauCeti.PointedSSet.{w}} (g : K ⟶ L) :
    toBasedTop K ⟶ toBasedTop L where
  toContinuousMap := (_root_.SSet.toTop.map g.right).hom
  map_basepoint := by
    change _root_.SSet.toTop.map g.right (_root_.SSet.toTop.map K.hom default) =
      _root_.SSet.toTop.map L.hom default
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Under.w g]

@[simp]
theorem toBasedTopMap_toContinuousMap {K L : _root_.TauCeti.PointedSSet.{w}} (g : K ⟶ L) :
    (toBasedTopMap g).toContinuousMap = (_root_.SSet.toTop.map g.right).hom :=
  rfl

theorem toBasedTopMap_apply {K L : _root_.TauCeti.PointedSSet.{w}} (g : K ⟶ L) (z : |K.right|) :
    (toBasedTopMap g).toContinuousMap z = _root_.SSet.toTop.map g.right z :=
  rfl

@[simp]
theorem toBasedTopMap_id (K : _root_.TauCeti.PointedSSet.{w}) :
    toBasedTopMap (𝟙 K) = 𝟙 (toBasedTop K) :=
  _root_.TauCeti.BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun _ => by
    simp [toBasedTopMap_toContinuousMap]
    rfl

@[simp]
theorem toBasedTopMap_comp {K L M : _root_.TauCeti.PointedSSet.{w}} (f : K ⟶ L) (g : L ⟶ M) :
    toBasedTopMap (f ≫ g) = toBasedTopMap f ≫ toBasedTopMap g :=
  _root_.TauCeti.BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun _ => by
    simp [toBasedTopMap_toContinuousMap]
    rfl

/-- Pointed geometric realization functor `PointedSSet.{w} ⥤ BasedTopologicalSpace.{w}`. -/
@[expose]
noncomputable def toBasedTopFunctor :
    _root_.TauCeti.PointedSSet.{w} ⥤ _root_.TauCeti.BasedTopologicalSpace.{w} where
  obj := toBasedTop
  map := toBasedTopMap

@[simp]
theorem toBasedTopFunctor_obj (K : _root_.TauCeti.PointedSSet.{w}) :
    toBasedTopFunctor.obj K = toBasedTop K :=
  rfl

@[simp]
theorem toBasedTopFunctor_map {K L : _root_.TauCeti.PointedSSet.{w}} (g : K ⟶ L) :
    toBasedTopFunctor.map g = toBasedTopMap g :=
  rfl

end PointedSSet

/-- Universe-polymorphic sphere symmetric sequence `𝕊_w = smashPow circleUniv.{w}` in
`TauCeti.SymmetricSequence.{w}`. -/
noncomputable abbrev SymmetricSequence.sphereUniv : _root_.TauCeti.SymmetricSequence.{w} :=
  _root_.TauCeti.SymmetricSequence.smashPow PointedSSet.circleUniv.{w}

/-- Universe-polymorphic symmetric spectra `Mod SymmetricSequence.{w} sphereUniv.{w}`. -/
abbrev SymmetricSpectrumUniv :=
  Mod _root_.TauCeti.SymmetricSequence.{w} SymmetricSequence.sphereUniv.{w}

namespace SymmetricSpectrumUniv

/-- Canonical equivalence `SymmetricSpectrumUniv.{0} ≌ TauCeti.SymmetricSpectrum` at
universe `0`. -/
noncomputable def zeroEquivalence : SymmetricSpectrumUniv.{0} ≌ SymmetricSpectrum :=
  (Mod.comapEquivalence
    (_root_.TauCeti.SymmetricSequence.smashPowMapIso PointedSSet.circleUnivZeroIso)).symm

/-- Level-`n` pointed simplicial set `E_n` of `E : SymmetricSpectrumUniv.{w}`. -/
noncomputable abbrev levelObj (E : SymmetricSpectrumUniv.{w}) (n : ℕ) :
    _root_.TauCeti.PointedSSet.{w} :=
  E.X.functor.obj (FiniteBijection.mk n)

/-- Level-`n` evaluation functor `SymmetricSpectrumUniv.{w} ⥤ PointedSSet.{w}`. -/
@[expose]
noncomputable def evaluation (n : ℕ) :
    SymmetricSpectrumUniv.{w} ⥤ _root_.TauCeti.PointedSSet.{w} :=
  Mod.forget SymmetricSequence.sphereUniv.{w} ⋙
    (DayFunctor.equiv FiniteBijection _root_.TauCeti.PointedSSet.{w}).functor ⋙
    (CategoryTheory.evaluation FiniteBijection _root_.TauCeti.PointedSSet.{w}).obj
      (FiniteBijection.mk n)

@[simp]
theorem evaluation_obj (n : ℕ) (E : SymmetricSpectrumUniv.{w}) :
    (evaluation n).obj E = E.levelObj n :=
  rfl

/-- Level fibrancy predicate: every level `E_n` is a Kan complex. -/
@[expose]
def IsLevelFibrant (E : SymmetricSpectrumUniv.{w}) : Prop :=
  ∀ n : ℕ, _root_.SSet.KanComplex (E.levelObj n).right

/-! ### 4. Geometric realization `realizeTop` into `TopSequentialSpectrum.{w}` -/

/-- Unpointed cylinder structure morphism
`E_n × Δ[1] ⟶ E_n ∧ Δ[1] ⟶ Δ[1] ∧ E_n ⟶ S¹_w ∧ E_n ⟶ E_{n+1}` in `SSet.{w}`. -/
noncomputable def cylinderStructureSSetMap (E : SymmetricSpectrumUniv.{w}) (n : ℕ) :
    (E.levelObj n).right ⊗ (Δ[1] : _root_.SSet.{w}) ⟶ (E.levelObj (n + 1)).right :=
  _root_.TauCeti.PointedSSet.smashProj (E.levelObj n) PointedSSet.intervalUniv.{w} ≫
    ((β_ (E.levelObj n) PointedSSet.intervalUniv.{w}).hom ≫
      (PointedSSet.circleQuotientUniv.{w} ▷ E.levelObj n) ≫
      E.toSequentialPrespectrum.structureMap n).right

private theorem cylinderStructureSSetMap_app_apply (E : SymmetricSpectrumUniv.{w}) (n : ℕ)
    {m : SimplexCategoryᵒᵖ} (z : ((E.levelObj n).right ⊗ (Δ[1] : _root_.SSet.{w})).obj m) :
    (cylinderStructureSSetMap E n).app m z =
      (E.toSequentialPrespectrum.structureMap n).right.app m
        (_root_.TauCeti.PointedSSet.smashMk (SSet.S1Univ.quotient.{w}.app m z.2) z.1) := by
  have hs : (_root_.TauCeti.PointedSSet.smashProj (E.levelObj n)
      PointedSSet.intervalUniv.{w}).app m z = _root_.TauCeti.PointedSSet.smashMk z.1 z.2 :=
    _root_.TauCeti.PointedSSet.smashProj_app_apply
      (X := E.levelObj n) (Y := PointedSSet.intervalUniv.{w}) z
  dsimp only [cylinderStructureSSetMap]
  simp only [Under.comp_right, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [hs, _root_.TauCeti.PointedSSet.braiding_hom_app_smashMk,
    _root_.TauCeti.PointedSSet.whiskerRight_app_smashMk, PointedSSet.circleQuotientUniv_right]

private theorem const_zero_eq_from_comp_δ_one (X : _root_.SSet.{w}) :
    _root_.SSet.const (_root_.SSet.stdSimplex.obj₀Equiv.{w}.symm (0 : Fin 2)) =
      _root_.SSet.stdSimplex.isTerminalObj₀.from X ≫ _root_.SSet.stdSimplex.δ (1 : Fin 2) := by
  rw [_root_.SSet.stdSimplex.δ_one_eq_const]
  ext m x
  rfl

private theorem const_one_eq_from_comp_δ_zero (X : _root_.SSet.{w}) :
    _root_.SSet.const (_root_.SSet.stdSimplex.obj₀Equiv.{w}.symm (1 : Fin 2)) =
      _root_.SSet.stdSimplex.isTerminalObj₀.from X ≫ _root_.SSet.stdSimplex.δ (0 : Fin 2) := by
  rw [_root_.SSet.stdSimplex.δ_zero_eq_const]
  ext m x
  rfl

private theorem ι₀_comp_cylinderStructureSSetMap (E : SymmetricSpectrumUniv.{w}) (n : ℕ) :
    _root_.SSet.ι₀ ≫ cylinderStructureSSetMap E n =
      _root_.SSet.stdSimplex.isTerminalObj₀.from (E.levelObj n).right ≫
        (E.levelObj (n + 1)).hom := by
  ext m x
  have h2 : (_root_.SSet.ι₀.app m x).2 =
      (_root_.SSet.stdSimplex.isTerminalObj₀.from (E.levelObj n).right ≫
        _root_.SSet.stdSimplex.δ (1 : Fin 2)).app m x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((_root_.SSet.ι₀_snd (E.levelObj n).right).trans
        (const_zero_eq_from_comp_δ_one (E.levelObj n).right)) m) x
  have hq : SSet.S1Univ.quotient.{w}.app m (_root_.SSet.ι₀.app m x).2 =
      PointedSSet.circleUniv.{w}.point m := by
    rw [h2]
    change ((_root_.SSet.stdSimplex.isTerminalObj₀.from (E.levelObj n).right ≫
      _root_.SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.S1Univ.quotient.{w}).app m) x = _
    rw [SSet.S1Univ.δ_quotient]
    exact _root_.TauCeti.PointedSSet.hom_app PointedSSet.circleUniv.{w} m _
  simp only [NatTrans.comp_app, TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply,
    cylinderStructureSSetMap_app_apply, hq, _root_.TauCeti.PointedSSet.smashMk_point_left,
    _root_.TauCeti.PointedSSet.app_point, _root_.TauCeti.PointedSSet.hom_app]

private theorem ι₁_comp_cylinderStructureSSetMap (E : SymmetricSpectrumUniv.{w}) (n : ℕ) :
    _root_.SSet.ι₁ ≫ cylinderStructureSSetMap E n =
      _root_.SSet.stdSimplex.isTerminalObj₀.from (E.levelObj n).right ≫
        (E.levelObj (n + 1)).hom := by
  ext m x
  have h2 : (_root_.SSet.ι₁.app m x).2 =
      (_root_.SSet.stdSimplex.isTerminalObj₀.from (E.levelObj n).right ≫
        _root_.SSet.stdSimplex.δ (0 : Fin 2)).app m x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((_root_.SSet.ι₁_snd (E.levelObj n).right).trans
        (const_one_eq_from_comp_δ_zero (E.levelObj n).right)) m) x
  have hq : SSet.S1Univ.quotient.{w}.app m (_root_.SSet.ι₁.app m x).2 =
      PointedSSet.circleUniv.{w}.point m := by
    rw [h2]
    change ((_root_.SSet.stdSimplex.isTerminalObj₀.from (E.levelObj n).right ≫
      _root_.SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.S1Univ.quotient.{w}).app m) x = _
    rw [SSet.S1Univ.δ_quotient]
    exact _root_.TauCeti.PointedSSet.hom_app PointedSSet.circleUniv.{w} m _
  simp only [NatTrans.comp_app, TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply,
    cylinderStructureSSetMap_app_apply, hq, _root_.TauCeti.PointedSSet.smashMk_point_left,
    _root_.TauCeti.PointedSSet.app_point, _root_.TauCeti.PointedSSet.hom_app]

private theorem basepoint_whiskerRight_comp_cylinderStructureSSetMap
    (E : SymmetricSpectrumUniv.{w}) (n : ℕ) :
    ((E.levelObj n).hom ▷ (Δ[1] : _root_.SSet.{w})) ≫ cylinderStructureSSetMap E n =
      _root_.SSet.stdSimplex.isTerminalObj₀.from ((Δ[0] : _root_.SSet.{w}) ⊗ Δ[1]) ≫
        (E.levelObj (n + 1)).hom := by
  ext m z
  have h1 : (((E.levelObj n).hom ▷ (Δ[1] : _root_.SSet.{w})).app m z).1 =
      (E.levelObj n).point m :=
    _root_.TauCeti.PointedSSet.hom_app (E.levelObj n) m z.1
  simp only [NatTrans.comp_app, TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply,
    cylinderStructureSSetMap_app_apply, h1, _root_.TauCeti.PointedSSet.smashMk_point_right,
    _root_.TauCeti.PointedSSet.app_point, _root_.TauCeti.PointedSSet.hom_app]

private theorem cylinderStructureSSetMap_naturality {E F : SymmetricSpectrumUniv.{w}}
    (f : E ⟶ F) (n : ℕ) :
    cylinderStructureSSetMap E n ≫ (f.hom.natTrans.app (FiniteBijection.mk (n + 1))).right =
      ((f.hom.natTrans.app (FiniteBijection.mk n)).right ▷ (Δ[1] : _root_.SSet.{w})) ≫
        cylinderStructureSSetMap F n := by
  ext m z
  have hF : (cylinderStructureSSetMap F n).app m
      (((f.hom.natTrans.app (FiniteBijection.mk n)).right ▷ (Δ[1] : _root_.SSet.{w})).app m z) =
    (F.toSequentialPrespectrum.structureMap n).right.app m
      (_root_.TauCeti.PointedSSet.smashMk (SSet.S1Univ.quotient.{w}.app m z.2)
        ((f.hom.natTrans.app (FiniteBijection.mk n)).right.app m z.1)) := by
    rw [cylinderStructureSSetMap_app_apply]
    rfl
  have hcomm := ((SequentialPrespectrum.forgetMod PointedSSet.circleUniv.{w}).map f).comm n
  have happ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Under.Hom.right hcomm) m)
    (_root_.TauCeti.PointedSSet.smashMk (SSet.S1Univ.quotient.{w}.app m z.2) z.1)
  simp only [Under.comp_right, NatTrans.comp_app, ConcreteCategory.comp_apply,
    _root_.TauCeti.PointedSSet.whiskerLeft_app_smashMk] at happ
  simp only [NatTrans.comp_app, TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply,
    cylinderStructureSSetMap_app_apply, hF, Under.comp_right]
  exact happ

/-- Realized pointed adjoint structure map `|E_n| ⟶ Ω|E_{n+1}|` in `BasedTopologicalSpace.{w}`. -/
noncomputable def realizeAdjointStructureMap (E : SymmetricSpectrumUniv.{w}) (n : ℕ) :
    PointedSSet.toBasedTop (E.levelObj n) ⟶
      PaperLib.BasedTopologicalSpace.loopFunctor.obj
        (PointedSSet.toBasedTop (E.levelObj (n + 1))) :=
  let uncurried : C(|(E.levelObj n).right| × I, |(E.levelObj (n + 1)).right|) :=
    (_root_.SSet.toTop.map (cylinderStructureSSetMap E n)).hom.comp
      (_root_.SSet.toTopCylinder (E.levelObj n).right)
  have hzero (z : |(E.levelObj n).right|) :
      uncurried (z, 0) = (PointedSSet.toBasedTop (E.levelObj (n + 1))).basepoint := by
    change _root_.SSet.toTop.map (cylinderStructureSSetMap E n)
        (_root_.SSet.toTopCylinder (E.levelObj n).right (z, 0)) =
      _root_.SSet.toTop.map (E.levelObj (n + 1)).hom default
    rw [_root_.SSet.toTopCylinder_zero, ← ConcreteCategory.comp_apply,
      ← CategoryTheory.Functor.map_comp, ι₀_comp_cylinderStructureSSetMap,
      CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    exact congrArg (_root_.SSet.toTop.map (E.levelObj (n + 1)).hom) (Subsingleton.elim _ default)
  have hone (z : |(E.levelObj n).right|) :
      uncurried (z, 1) = (PointedSSet.toBasedTop (E.levelObj (n + 1))).basepoint := by
    change _root_.SSet.toTop.map (cylinderStructureSSetMap E n)
        (_root_.SSet.toTopCylinder (E.levelObj n).right (z, 1)) =
      _root_.SSet.toTop.map (E.levelObj (n + 1)).hom default
    rw [_root_.SSet.toTopCylinder_one, ← ConcreteCategory.comp_apply,
      ← CategoryTheory.Functor.map_comp, ι₁_comp_cylinderStructureSSetMap,
      CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    exact congrArg (_root_.SSet.toTop.map (E.levelObj (n + 1)).hom) (Subsingleton.elim _ default)
  { toContinuousMap :=
      { toFun := fun z =>
          { toContinuousMap := uncurried.curry z
            source' := hzero z
            target' := hone z }
        continuous_toFun := Path.continuous_uncurry_iff.mp uncurried.continuous }
    map_basepoint := Path.ext <| funext fun t => by
      change _root_.SSet.toTop.map (cylinderStructureSSetMap E n)
          (_root_.SSet.toTopCylinder (E.levelObj n).right
            (_root_.SSet.toTop.map (E.levelObj n).hom default, t)) =
        _root_.SSet.toTop.map (E.levelObj (n + 1)).hom default
      rw [← SSet.toTopCylinder_naturality, ← ConcreteCategory.comp_apply,
        ← CategoryTheory.Functor.map_comp, basepoint_whiskerRight_comp_cylinderStructureSSetMap,
        CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
      exact congrArg (_root_.SSet.toTop.map (E.levelObj (n + 1)).hom)
        (Subsingleton.elim _ default) }

/-- Geometric realization functor `SymmetricSpectrumUniv.{w} ⥤ TopSequentialSpectrum.{w}`. -/
@[expose]
noncomputable def realizeTop : SymmetricSpectrumUniv.{w} ⥤ TopSequentialSpectrum.{w} where
  obj E :=
    { level := fun n => PointedSSet.toBasedTop (E.levelObj n)
      adjointStructureMap := realizeAdjointStructureMap E }
  map {E F} f :=
    { app := fun n => PointedSSet.toBasedTopMap (f.hom.natTrans.app (FiniteBijection.mk n))
      comm := fun n => by
        let g₀ := PointedSSet.toBasedTopMap (f.hom.natTrans.app (FiniteBijection.mk n))
        let g₁ := PointedSSet.toBasedTopMap (f.hom.natTrans.app (FiniteBijection.mk (n + 1)))
        have hlhs : (realizeAdjointStructureMap E n ≫
            PaperLib.BasedTopologicalSpace.loopFunctor.map g₁).toContinuousMap =
          (g₁.toContinuousMap.loopMap g₁.map_basepoint).comp
            (realizeAdjointStructureMap E n).toContinuousMap := by
          rw [_root_.TauCeti.BasedTopologicalSpace.comp_eq_hom_comp,
            _root_.TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp,
            PaperLib.BasedTopologicalSpace.loopFunctor_map_toContinuousMap]
          rfl
        have hrhs : (g₀ ≫ realizeAdjointStructureMap F n).toContinuousMap =
            (realizeAdjointStructureMap F n).toContinuousMap.comp g₀.toContinuousMap := by
          rw [_root_.TauCeti.BasedTopologicalSpace.comp_eq_hom_comp,
            _root_.TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp]
        apply _root_.TauCeti.BasedTopologicalSpace.Hom.ext
        rw [hlhs, hrhs]
        refine ContinuousMap.ext fun z => Path.ext <| funext fun t => ?_
        let γ : Path (PointedSSet.toBasedTop (E.levelObj (n + 1))).basepoint
            (PointedSSet.toBasedTop (E.levelObj (n + 1))).basepoint :=
          (realizeAdjointStructureMap E n).toContinuousMap z
        refine (g₁.toContinuousMap.loopMap_apply g₁.map_basepoint γ t).trans ?_
        change _root_.SSet.toTop.map (f.hom.natTrans.app (FiniteBijection.mk (n + 1))).right
            (_root_.SSet.toTop.map (cylinderStructureSSetMap E n)
              (_root_.SSet.toTopCylinder (E.levelObj n).right (z, t))) =
          _root_.SSet.toTop.map (cylinderStructureSSetMap F n)
            (_root_.SSet.toTopCylinder (F.levelObj n).right
              (_root_.SSet.toTop.map (f.hom.natTrans.app (FiniteBijection.mk n)).right z, t))
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
          cylinderStructureSSetMap_naturality f n, CategoryTheory.Functor.map_comp,
          ConcreteCategory.comp_apply]
        exact congrArg (_root_.SSet.toTop.map (cylinderStructureSSetMap F n))
          (SSet.toTopCylinder_naturality
            (f.hom.natTrans.app (FiniteBijection.mk n)).right z t) }
  map_id E := TopSequentialSpectrum.hom_ext fun n =>
    PointedSSet.toBasedTopMap_id (E.levelObj n)
  map_comp f g := TopSequentialSpectrum.hom_ext fun n =>
    PointedSSet.toBasedTopMap_comp
      (f.hom.natTrans.app (FiniteBijection.mk n)) (g.hom.natTrans.app (FiniteBijection.mk n))

@[simp]
theorem realizeTop_obj_level (E : SymmetricSpectrumUniv.{w}) (n : ℕ) :
    (realizeTop.obj E).level n = PointedSSet.toBasedTop (E.levelObj n) :=
  rfl

theorem realizeTop_obj_level_carrier (E : SymmetricSpectrumUniv.{w}) (n : ℕ) :
    ((realizeTop.obj E).level n).carrier = |(E.levelObj n).right| :=
  rfl

@[simp]
theorem realizeTop_obj_adjointStructureMap (E : SymmetricSpectrumUniv.{w}) (n : ℕ) :
    (realizeTop.obj E).adjointStructureMap n = realizeAdjointStructureMap E n :=
  rfl

@[simp]
theorem realizeTop_map_app {E F : SymmetricSpectrumUniv.{w}} (f : E ⟶ F) (n : ℕ) :
    (realizeTop.map f).app n =
      PointedSSet.toBasedTopMap (f.hom.natTrans.app (FiniteBijection.mk n)) :=
  rfl

/-- A symmetric spectrum `E : SymmetricSpectrumUniv.{w}` is a positive $\Omega$-spectrum if it is
level fibrant and its topological realization `realizeTop.obj E` is a positive $\Omega$-spectrum. -/
@[expose]
def IsPositiveOmega (E : SymmetricSpectrumUniv.{w}) : Prop :=
  IsLevelFibrant E ∧ (realizeTop.obj E).IsPositiveOmegaSpectrum

/-! ### 5. Zeroth stable homotopy group $\pi_0^{\mathrm{st}}$ and initial vanishing -/

/-- Zeroth stable homotopy group $\pi_0^{\mathrm{st}}(E) := \pi_0^{\mathrm{st}}(|E|)$ of a
symmetric spectrum `E : SymmetricSpectrumUniv.{w}`. -/
@[expose]
def stablePiZero (E : SymmetricSpectrumUniv.{w}) : Type w :=
  (realizeTop.obj E).stableHomotopyGroup 0

/-- Canonical colimit abelian group structure on `stablePiZero E`. -/
noncomputable instance instAddCommGroupStablePiZero (E : SymmetricSpectrumUniv.{w}) :
    AddCommGroup (stablePiZero E) :=
  inferInstanceAs (AddCommGroup ((realizeTop.obj E).stableHomotopyGroup 0))

/-- Induced abelian group homomorphism $\pi_0^{\mathrm{st}}(f)$ of a morphism `f : E ⟶ F` in
`SymmetricSpectrumUniv.{w}`. -/
@[expose]
noncomputable def stablePiZeroMap {E F : SymmetricSpectrumUniv.{w}} (f : E ⟶ F) :
    stablePiZero E →+ stablePiZero F :=
  TopSequentialSpectrum.stableHomotopyGroupMap (realizeTop.map f) 0

@[simp]
theorem stablePiZero_id (E : SymmetricSpectrumUniv.{w}) :
    stablePiZeroMap (𝟙 E) = AddMonoidHom.id (stablePiZero E) := by
  rw [stablePiZeroMap, CategoryTheory.Functor.map_id,
    TopSequentialSpectrum.stableHomotopyGroupMap_id]
  rfl

@[simp]
theorem stablePiZero_comp {E F G : SymmetricSpectrumUniv.{w}} (f : E ⟶ F) (g : F ⟶ G) :
    stablePiZeroMap (f ≫ g) = (stablePiZeroMap g).comp (stablePiZeroMap f) := by
  rw [stablePiZeroMap, CategoryTheory.Functor.map_comp,
    TopSequentialSpectrum.stableHomotopyGroupMap_comp]
  rfl

/-- Functor $\pi_0^{\mathrm{st}} : \mathrm{Sp}^\Sigma_w \to \mathbf{Ab}$. -/
@[expose]
noncomputable def stablePiZeroFunctor : SymmetricSpectrumUniv.{w} ⥤ AddCommGrpCat.{w} :=
  realizeTop.{w} ⋙ TopSequentialSpectrum.stableHomotopyGroupFunctor 0

instance evaluation_preservesColimitsOfShape (J : Type*) [SmallCategory J]
    [HasColimitsOfShape J _root_.TauCeti.PointedSSet.{w}] (n : ℕ) :
    PreservesColimitsOfShape J (evaluation.{w} n) :=
  inferInstanceAs (PreservesColimitsOfShape J
    (Mod.forget SymmetricSequence.sphereUniv.{w} ⋙
      (DayFunctor.equiv FiniteBijection _root_.TauCeti.PointedSSet.{w}).functor ⋙
      (CategoryTheory.evaluation FiniteBijection _root_.TauCeti.PointedSSet.{w}).obj
        (FiniteBijection.mk n)))

private theorem subsingleton_realize_initial_level (n : ℕ) :
    Subsingleton |((⊥_ SymmetricSpectrumUniv.{w}).levelObj n).right| := by
  have hInit : IsInitial ((evaluation.{w} n).obj (⊥_ SymmetricSpectrumUniv.{w})) :=
    initialIsInitial.isInitialObj (evaluation.{w} n) _
  let e : (⊥_ SymmetricSpectrumUniv.{w}).levelObj n ≅
      Under.mk (𝟙 (Δ[0] : _root_.SSet.{w})) :=
    hInit.uniqueUpToIso Under.mkIdInitial
  let eTop : |((⊥_ SymmetricSpectrumUniv.{w}).levelObj n).right| ≅
      |(Δ[0] : _root_.SSet.{w})| :=
    _root_.SSet.toTop.mapIso ((Under.forget (Δ[0] : _root_.SSet.{w})).mapIso e)
  exact (TopCat.homeoOfIso eTop).toEquiv.subsingleton

/-- Vanishing of $\pi_0^{\mathrm{st}}$ on the initial symmetric spectrum $\bot$. -/
instance instSubsingletonStablePiZeroInitial :
    Subsingleton (stablePiZero (⊥_ SymmetricSpectrumUniv.{w})) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ z : stablePiZero (⊥_ SymmetricSpectrumUniv.{w}), z = 0 := fun z => by
    obtain ⟨r, x, rfl⟩ := PaperLib.AddCommGroup.StepDirectLimit.exists_of z
    have : Subsingleton
        ((realizeTop.obj (⊥_ SymmetricSpectrumUniv.{w})).level
          (TopSequentialSpectrum.stemSpaceStart 0 + r)).carrier := by
      rw [realizeTop_obj_level_carrier]
      exact subsingleton_realize_initial_level (TopSequentialSpectrum.stemSpaceStart 0 + r)
    rw [Subsingleton.elim x 0, map_zero]
    rfl
  exact (hzero a).trans (hzero b).symm

end SymmetricSpectrumUniv

end PaperLib
