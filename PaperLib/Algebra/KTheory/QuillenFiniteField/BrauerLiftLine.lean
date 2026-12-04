/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Algebra.KTheory.QuillenFiniteField.BrauerLiftBase

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlChernBundle
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlChernChar
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCover
import TauCeti.AlgebraicTopology.ClassifyingSpace.FiniteCyclic
import TauCeti.AlgebraicTopology.Cohomology.Bockstein
import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import TauCeti.Topology.VectorBundle.Orientation.ThomClass

/-!
# Faithful Cyclic Line-Bundle Chern Class Nonvanishing

Establishes mod-`ℓ` and integral order nonvanishing of the first Chern class `cyclicLineChern χ`
of every faithful circle character `χ : C ↪ Circle` of a finite group `C`, avoiding any import of
`TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence`:

1. Natural integral comparison (`spaceModToIntIso`, `pairModToIntIso`) linking `ZMod ℓ`-coefficient
   Thom/Euler classes to integral-chain `ZMod ℓ`-valued cohomology, combined with coefficient
   exactness (`TopCat.singularCohomology_exact_coefficient₂`) to transfer nonvanishing from
   `GlChernBundle.modLTopChern` to `singularCohomologyIntToRing` of `complexLineEuler`.
2. Exact nonvanishing transfer from `GlChernChar.repTopChern_primitiveCyclicChar_ne_zero` to
   `cyclicLineChernMod` (`cyclicLineChernMod_ne_zero`) via a complex-linear fiberwise isomorphism
   over `ClassifyingStage (CyclicGrp n) 4`.
3. Integral order nonvanishing `nsmul_cyclicLineChern_ne_zero`: `|C| ∤ k → k • c₁(χ) ≠ 0` in
   `H²(BC; ℤ)` via `TauCeti.classifyingSpaceSingularCohomologyIntLinearEquivEven`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, doi:10.2307/1970825.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory CategoryTheory.Abelian Limits Matrix Module
  MonoidalCategory Set Topology TauCeti VectorBundleOrientation
open TauCeti.finiteGrassmannian TauCeti.finiteOrthonormalFrame
open PaperLib.Algebra.KTheory.QuillenFiniteField
open PaperLib.Algebra.KTheory.QuillenFiniteField.BrauerLiftBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCover
open scoped BigOperators InnerProductSpace Matrix

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.BrauerLiftLine

private abbrev mZ : ModuleCat.{0} ℤ := intUnitMod
private abbrev mUZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
private abbrev intZMod (ℓ : ℕ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod ℓ)

private def castIntToZMod (ℓ : ℕ) : mZ ⟶ intZMod ℓ :=
  ModuleCat.ofHom (Int.castAddHom (ZMod ℓ)).toIntLinearMap

private def uzIso : mZ ≅ mUZ :=
  (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso

private def castUZToZMod (ℓ : ℕ) : mUZ ⟶ intZMod ℓ :=
  uzIso.inv ≫ castIntToZMod ℓ

private theorem int_smul_eq {A : Type*} [AddCommGroup A] (m₁ m₂ : Module ℤ A) (r : ℤ) (a : A) :
    @HSMul.hSMul ℤ A A (@instHSMul _ _ m₁.toSMul) r a =
      @HSMul.hSMul ℤ A A (@instHSMul _ _ m₂.toSMul) r a := by
  cases Subsingleton.elim m₁ m₂; rfl

/-! ### Section 1: Coefficient Exactness for Integral-to-Mod-`ℓ` Reduction -/

section BocksteinDivisibility

attribute [local instance high] ModuleCat.instLinear

private theorem exists_nsmul_of_intToRing_eq_zero (X : TopCat.{0}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (x : X.singularCohomology mZ ℤ mZ n)
    (hx : singularCohomologyIntToRing X (ZMod ℓ) n x = 0) :
    ∃ y : X.singularCohomology mZ ℤ mZ n, ℓ • y = x := by
  have hred0 : HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ (castIntToZMod ℓ)) n x = 0 := by
    have h := singularCohomologyRingVsIntEquiv_intToRing X (ZMod ℓ) n x
    rw [hx, map_zero] at h
    exact h.symm
  let mulL : mZ ⟶ mZ := (ℓ : ℕ) • 𝟙 mZ
  have hzero : mulL ≫ castIntToZMod ℓ = 0 := by
    apply ModuleCat.hom_ext; ext
    change (((ℓ : ℕ) • (1 : ℤ) : ℤ) : ZMod ℓ) = 0
    simp
  let S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk mulL (castIntToZMod ℓ) hzero
  have hS : S.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S ?_ ?_ ?_
    · intro a
      constructor
      · intro ha
        change ((a : ℤ) : ZMod ℓ) = 0 at ha
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) ℓ).mp ha
        exact ⟨q, by change (ℓ : ℤ) * q = (a : ℤ); linarith⟩
      · rintro ⟨q, rfl⟩
        change (((ℓ : ℕ) • (q : ℤ) : ℤ) : ZMod ℓ) = 0
        rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    · intro a b hab
      have hℓ0 : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
      change (ℓ : ℤ) * (a : ℤ) = (ℓ : ℤ) * (b : ℤ) at hab
      exact mul_left_cancel₀ (a := (ℓ : ℤ)) (b := (a : ℤ)) (c := (b : ℤ)) hℓ0 hab
    · intro z
      refine ⟨(ZMod.val z : ℤ), ?_⟩
      change ((ZMod.val z : ℤ) : ZMod ℓ) = z
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hex := (ShortComplex.moduleCat_exact_iff _).mp
    (X.singularCohomology_exact_coefficient₂ mZ ℤ hS n) x hred0
  obtain ⟨y, hy⟩ := hex
  refine ⟨y, ?_⟩
  have hco : ((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ mulL =
      (ℓ : ℕ) • 𝟙 (X.singularCochainComplex mZ ℤ mZ) := by
    refine HomologicalComplex.hom_ext _ _ fun d ↦ ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ ?_
    have h1 := _root_.ChainComplex.linearYonedaObjMap_f_hom_apply ℤ
      ((TopCat.toSSet.obj X).chainComplex mZ) mulL d φ
    exact h1.trans (by simp only [mulL]; rfl)
  have hmul : HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ mulL) n =
      (ℓ : ℕ) • 𝟙 (X.singularCohomology mZ ℤ mZ n) := by
    rw [hco]
    change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).map
      ((ℓ : ℕ) • 𝟙 (X.singularCochainComplex mZ ℤ mZ)) = _
    have hfun : (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).map
        ((ℓ : ℕ) • 𝟙 (X.singularCochainComplex mZ ℤ mZ)) =
        (ℓ : ℕ) • (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).map
          (𝟙 (X.singularCochainComplex mZ ℤ mZ)) :=
      Functor.map_nsmul (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n)
    rw [hfun, CategoryTheory.Functor.map_id]
    rfl
  have hy' : (HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ mulL) n) y = x := hy
  rw [hmul] at hy'
  exact hy'

end BocksteinDivisibility

/-! ### Section 2: Integral-to-Mod-`ℓ` Thom Comparison -/

section ThomIntegralComparison

private abbrev resModZ (ℓ : ℕ) : ModuleCat.{0} (ZMod ℓ) ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom (ZMod ℓ))

private def restrictScalarsObjIso (ℓ : ℕ) (M : ModuleCat.{0} (ZMod ℓ)) :
    (resModZ ℓ).obj M ≅ ModuleCat.of ℤ M where
  hom := ModuleCat.ofHom (X := (resModZ ℓ).obj M) (Y := ModuleCat.of ℤ M)
    ⟨⟨fun x ↦ x, fun _ _ ↦ rfl⟩, fun r x ↦
      int_smul_eq ((resModZ ℓ).obj M).isModule (ModuleCat.of ℤ M).isModule r x⟩
  inv := ModuleCat.ofHom (X := ModuleCat.of ℤ M) (Y := (resModZ ℓ).obj M)
    ⟨⟨fun x ↦ x, fun _ _ ↦ rfl⟩, fun r x ↦
      int_smul_eq (ModuleCat.of ℤ M).isModule ((resModZ ℓ).obj M).isModule r x⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

private def cochainResIso (ℓ : ℕ) (K : ChainComplex (ModuleCat.{0} (ZMod ℓ)) ℕ) :
    ((resModZ ℓ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (K.linearYonedaObj (ZMod ℓ) (modLObj ℓ)) ≅
      K.linearYonedaObj ℤ (modLObj ℓ) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ restrictScalarsObjIso ℓ ((K.linearYonedaObj (ZMod ℓ) (modLObj ℓ)).X n))
    fun _ _ _ ↦ rfl

private theorem cochainResIso_nat (ℓ : ℕ)
    {K₁ K₂ : ChainComplex (ModuleCat.{0} (ZMod ℓ)) ℕ} (f : K₁ ⟶ K₂) :
    ((resModZ ℓ).mapHomologicalComplex _).map
        ((TauCeti.ChainComplex.linearYonedaFunctor (ZMod ℓ) (modLObj ℓ)).map f.op) ≫
      (cochainResIso ℓ K₁).hom =
    (cochainResIso ℓ K₂).hom ≫
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ (modLObj ℓ)).map f.op := by
  ext n φ; rfl

private def cohomResIso (ℓ : ℕ) (K : ChainComplex (ModuleCat.{0} (ZMod ℓ)) ℕ) (n : ℕ) :
    (resModZ ℓ).obj ((K.linearYonedaObj (ZMod ℓ) (modLObj ℓ)).homology n) ≅
      (K.linearYonedaObj ℤ (modLObj ℓ)).homology n :=
  (((K.linearYonedaObj (ZMod ℓ) (modLObj ℓ)).sc n).mapHomologyIso (resModZ ℓ)).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
      (cochainResIso ℓ K)

private theorem comp_square_paste {C : Type*} [Category C] {W X Y Z U V : C}
    {f : W ⟶ X} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {h₁ : W ⟶ U} {m : U ⟶ Y} {h₂ : U ⟶ V} {k : V ⟶ Z}
    (e₁ : f ≫ g₁ = h₁ ≫ m) (e₂ : m ≫ g₂ = h₂ ≫ k) :
    f ≫ (g₁ ≫ g₂) = (h₁ ≫ h₂) ≫ k := by
  rw [← Category.assoc, e₁, Category.assoc, e₂, ← Category.assoc]

private theorem homologyMap_square {C : Type*} [Category C] [Abelian C]
    {K₁ K₂ L₁ L₂ : HomologicalComplex C (ComplexShape.up ℕ)}
    {f : K₁ ⟶ K₂} {g : K₂ ⟶ L₂} {h : K₁ ⟶ L₁} {k : L₁ ⟶ L₂} (e : f ≫ g = h ≫ k) (n : ℕ) :
    HomologicalComplex.homologyMap f n ≫ HomologicalComplex.homologyMap g n =
      HomologicalComplex.homologyMap h n ≫ HomologicalComplex.homologyMap k n := by
  rw [← HomologicalComplex.homologyMap_comp, e, HomologicalComplex.homologyMap_comp]

private theorem cohomResIso_nat (ℓ : ℕ)
    {K₁ K₂ : ChainComplex (ModuleCat.{0} (ZMod ℓ)) ℕ} (f : K₁ ⟶ K₂) (n : ℕ) :
    (resModZ ℓ).map (HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor (ZMod ℓ) (modLObj ℓ)).map f.op) n) ≫
      (cohomResIso ℓ K₁ n).hom =
    (cohomResIso ℓ K₂ n).hom ≫
      HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor ℤ (modLObj ℓ)).map f.op) n := by
  let C₁ := K₁.linearYonedaObj (ZMod ℓ) (modLObj ℓ)
  let C₂ := K₂.linearYonedaObj (ZMod ℓ) (modLObj ℓ)
  let g : C₂ ⟶ C₁ := (TauCeti.ChainComplex.linearYonedaFunctor (ZMod ℓ) (modLObj ℓ)).map f.op
  have h1 : (resModZ ℓ).map (HomologicalComplex.homologyMap g n) ≫
      ((C₁.sc n).mapHomologyIso (resModZ ℓ)).inv =
    ((C₂.sc n).mapHomologyIso (resModZ ℓ)).inv ≫
      HomologicalComplex.homologyMap (((resModZ ℓ).mapHomologicalComplex _).map g) n :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} (ZMod ℓ)) (ComplexShape.up ℕ) n).map
        g) (resModZ ℓ)
  exact comp_square_paste h1 (homologyMap_square (cochainResIso_nat ℓ f) n)

private def pairCochainIntIso (P : TopPair.{0}) (ℓ : ℕ) :
    P.singularCochainComplex (modLObj ℓ) ℤ (modLObj ℓ) ≅
      P.singularCochainComplex mZ ℤ (intZMod ℓ) := by
  let S₁ := P.singularCochainComplexShortComplex (modLObj ℓ) ℤ (modLObj ℓ)
  let S₂ := P.singularCochainComplexShortComplex mZ ℤ (intZMod ℓ)
  have h₁ : S₁.ShortExact :=
    P.shortExact_singularCochainComplexShortComplex (modLObj ℓ) ℤ (modLObj ℓ)
  have h₂ : S₂.ShortExact := P.shortExact_singularCochainComplexShortComplex mZ ℤ (intZMod ℓ)
  have instM₁ : Mono S₁.f := h₁.mono_f
  have instM₂ : Mono S₂.f := h₂.mono_f
  let e₂ : S₁.X₂ ≅ S₂.X₂ :=
    TauCeti.singularCochainComplexIntegralIso (ZMod ℓ) (modLObj ℓ) P.fst
  let e₃ : S₁.X₃ ≅ S₂.X₃ :=
    TauCeti.singularCochainComplexIntegralIso (ZMod ℓ) (modLObj ℓ) P.snd
  have hsq : S₁.g ≫ e₃.hom = e₂.hom ≫ S₂.g :=
    TauCeti.singularCochainComplexIntegralIso_hom_naturality (ZMod ℓ) (modLObj ℓ) P.snd P.map
  have hsq' : S₂.g ≫ e₃.inv = e₂.inv ≫ S₁.g :=
    (Iso.comp_inv_eq e₃).mpr <| by
      rw [Category.assoc, hsq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hz₁ : (S₁.f ≫ e₂.hom) ≫ S₂.g = 0 := by
    rw [Category.assoc, ← hsq, ← Category.assoc, S₁.zero, zero_comp]
  have hz₂ : (S₂.f ≫ e₂.inv) ≫ S₁.g = 0 := by
    rw [Category.assoc, ← hsq', ← Category.assoc, S₂.zero, zero_comp]
  let φ : S₁.X₁ ⟶ S₂.X₁ := h₂.exact.lift (S₁.f ≫ e₂.hom) hz₁
  let ψ : S₂.X₁ ⟶ S₁.X₁ := h₁.exact.lift (S₂.f ≫ e₂.inv) hz₂
  have hφ : φ ≫ S₂.f = S₁.f ≫ e₂.hom := h₂.exact.lift_f (S₁.f ≫ e₂.hom) hz₁
  have hψ : ψ ≫ S₁.f = S₂.f ≫ e₂.inv := h₁.exact.lift_f (S₂.f ≫ e₂.inv) hz₂
  refine
    { hom := φ
      inv := ψ
      hom_inv_id := (cancel_mono S₁.f).mp <| by
        rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp]
      inv_hom_id := (cancel_mono S₂.f).mp <| by
        rw [Category.assoc, hφ, ← Category.assoc, hψ, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp] }

private theorem pairCochainIntIso_f (P : TopPair.{0}) (ℓ : ℕ) :
    (pairCochainIntIso P ℓ).hom ≫ (P.singularCochainComplexShortComplex mZ ℤ (intZMod ℓ)).f =
      (P.singularCochainComplexShortComplex (modLObj ℓ) ℤ (modLObj ℓ)).f ≫
        (TauCeti.singularCochainComplexIntegralIso (ZMod ℓ) (modLObj ℓ) P.fst).hom := by
  have instM : Mono (P.singularCochainComplexShortComplex mZ ℤ (intZMod ℓ)).f :=
    (P.shortExact_singularCochainComplexShortComplex mZ ℤ (intZMod ℓ)).mono_f
  exact ShortComplex.Exact.lift_f
    (P.shortExact_singularCochainComplexShortComplex mZ ℤ (intZMod ℓ)).exact _ _

private theorem pairCochainIntIso_nat {P Q : TopPair.{0}} (f : P ⟶ Q) (ℓ : ℕ) :
    TopPair.singularCochainComplexMap (R := modLObj ℓ) (k := ℤ) (M := modLObj ℓ) f ≫
      (pairCochainIntIso P ℓ).hom =
    (pairCochainIntIso Q ℓ).hom ≫
      TopPair.singularCochainComplexMap (R := mZ) (k := ℤ) (M := intZMod ℓ) f := by
  let SP1 := P.singularCochainComplexShortComplex (modLObj ℓ) ℤ (modLObj ℓ)
  let SQ1 := Q.singularCochainComplexShortComplex (modLObj ℓ) ℤ (modLObj ℓ)
  let SP2 := P.singularCochainComplexShortComplex mZ ℤ (intZMod ℓ)
  let SQ2 := Q.singularCochainComplexShortComplex mZ ℤ (intZMod ℓ)
  have instM : Mono SP2.f :=
    (P.shortExact_singularCochainComplexShortComplex mZ ℤ (intZMod ℓ)).mono_f
  apply (cancel_mono SP2.f).mp
  have hf1 : SQ1.f ≫ TopCat.singularCochainComplexMap (TopPair.Hom.fst f) =
      TopPair.singularCochainComplexMap (R := modLObj ℓ) (k := ℤ) (M := modLObj ℓ) f ≫ SP1.f := by
    have h := (TopPair.singularCochainComplexShortComplexMap (R := modLObj ℓ) (k := ℤ)
      (M := modLObj ℓ) f).comm₁₂
    simpa only [TopPair.singularCochainComplexShortComplexMap_τ₁,
      TopPair.singularCochainComplexShortComplexMap_τ₂] using h.symm
  have hf2 : SQ2.f ≫ TopCat.singularCochainComplexMap (TopPair.Hom.fst f) =
      TopPair.singularCochainComplexMap (R := mZ) (k := ℤ) (M := intZMod ℓ) f ≫ SP2.f := by
    have h := (TopPair.singularCochainComplexShortComplexMap (R := mZ) (k := ℤ)
      (M := intZMod ℓ) f).comm₁₂
    simpa only [TopPair.singularCochainComplexShortComplexMap_τ₁,
      TopPair.singularCochainComplexShortComplexMap_τ₂] using h.symm
  let eP : SP1.X₂ ≅ SP2.X₂ := TauCeti.singularCochainComplexIntegralIso (ZMod ℓ) (modLObj ℓ) P.fst
  let eQ : SQ1.X₂ ≅ SQ2.X₂ := TauCeti.singularCochainComplexIntegralIso (ZMod ℓ) (modLObj ℓ) Q.fst
  have hP : (pairCochainIntIso P ℓ).hom ≫ SP2.f = SP1.f ≫ eP.hom := pairCochainIntIso_f P ℓ
  have hQ : (pairCochainIntIso Q ℓ).hom ≫ SQ2.f = SQ1.f ≫ eQ.hom := pairCochainIntIso_f Q ℓ
  have hnat : TopCat.singularCochainComplexMap (TopPair.Hom.fst f) ≫ eP.hom =
      eQ.hom ≫ TopCat.singularCochainComplexMap (TopPair.Hom.fst f) :=
    TauCeti.singularCochainComplexIntegralIso_hom_naturality (ZMod ℓ) (modLObj ℓ) P.fst
      (TopPair.Hom.fst f)
  calc (TopPair.singularCochainComplexMap f ≫ (pairCochainIntIso P ℓ).hom) ≫ SP2.f
      = TopPair.singularCochainComplexMap f ≫ ((pairCochainIntIso P ℓ).hom ≫ SP2.f) :=
        Category.assoc _ _ _
    _ = TopPair.singularCochainComplexMap f ≫ (SP1.f ≫ eP.hom) := by rw [hP]
    _ = (TopPair.singularCochainComplexMap f ≫ SP1.f) ≫ eP.hom := (Category.assoc _ _ _).symm
    _ = (SQ1.f ≫ TopCat.singularCochainComplexMap (TopPair.Hom.fst f)) ≫ eP.hom := by rw [← hf1]
    _ = SQ1.f ≫ (TopCat.singularCochainComplexMap (TopPair.Hom.fst f) ≫ eP.hom) :=
        Category.assoc _ _ _
    _ = SQ1.f ≫ (eQ.hom ≫ TopCat.singularCochainComplexMap (TopPair.Hom.fst f)) := by rw [hnat]
    _ = (SQ1.f ≫ eQ.hom) ≫ TopCat.singularCochainComplexMap (TopPair.Hom.fst f) :=
        (Category.assoc _ _ _).symm
    _ = ((pairCochainIntIso Q ℓ).hom ≫ SQ2.f) ≫
          TopCat.singularCochainComplexMap (TopPair.Hom.fst f) := by rw [← hQ]
    _ = (pairCochainIntIso Q ℓ).hom ≫
          (SQ2.f ≫ TopCat.singularCochainComplexMap (TopPair.Hom.fst f)) := Category.assoc _ _ _
    _ = (pairCochainIntIso Q ℓ).hom ≫ (TopPair.singularCochainComplexMap f ≫ SP2.f) := by rw [hf2]
    _ = ((pairCochainIntIso Q ℓ).hom ≫ TopPair.singularCochainComplexMap f) ≫ SP2.f :=
        (Category.assoc _ _ _).symm

private def spaceModToIntIso (X : TopCat.{0}) (ℓ n : ℕ) :
    (resModZ ℓ).obj (X.singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) n) ≅
      X.singularCohomology mZ ℤ (intZMod ℓ) n :=
  cohomResIso ℓ ((TopCat.toSSet.obj X).chainComplex (modLObj ℓ)) n ≪≫
    TauCeti.singularCohomologyIntegralIso (ZMod ℓ) (modLObj ℓ) X n

private def pairModToIntIso (P : TopPair.{0}) (ℓ n : ℕ) :
    (resModZ ℓ).obj (P.singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) n) ≅
      P.singularCohomology mZ ℤ (intZMod ℓ) n :=
  cohomResIso ℓ ((TopPair.toSSetPair.obj P).chainComplex (modLObj ℓ)) n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
      (pairCochainIntIso P ℓ)

private theorem pairModToIntIso_nat {P Q : TopPair.{0}} (f : P ⟶ Q) (ℓ n : ℕ) :
    (resModZ ℓ).map (TopPair.singularCohomologyMap f n) ≫ (pairModToIntIso P ℓ n).hom =
      (pairModToIntIso Q ℓ n).hom ≫ TopPair.singularCohomologyMap f n := by
  have h1 : (resModZ ℓ).map (TopPair.singularCohomologyMap f n) ≫
      (cohomResIso ℓ ((TopPair.toSSetPair.obj P).chainComplex (modLObj ℓ)) n).hom =
    (cohomResIso ℓ ((TopPair.toSSetPair.obj Q).chainComplex (modLObj ℓ)) n).hom ≫
      TopPair.singularCohomologyMap (R := modLObj ℓ) (k := ℤ) (M := modLObj ℓ) f n := by
    rw [TopPair.singularCohomologyMap_eq, TopPair.singularCohomologyMap_eq]
    exact cohomResIso_nat ℓ (SSetPair.chainComplexMap (TopPair.toSSetPair.map f) (modLObj ℓ)) n
  exact comp_square_paste h1 (homologyMap_square (pairCochainIntIso_nat f ℓ) n)

private theorem spaceModToIntIso_nat {X Y : TopCat.{0}} (f : X ⟶ Y) (ℓ n : ℕ) :
    (resModZ ℓ).map (TopCat.singularCohomologyMap f n) ≫ (spaceModToIntIso X ℓ n).hom =
      (spaceModToIntIso Y ℓ n).hom ≫ TopCat.singularCohomologyMap f n :=
  comp_square_paste
    (cohomResIso_nat ℓ (SSet.chainComplexMap (TopCat.toSSet.map f) (modLObj ℓ)) n)
    (TauCeti.singularCohomologyIntegralIso_hom_naturality (ZMod ℓ) (modLObj ℓ) X f n)

private theorem pairModToIntIso_comp_pi (P : TopPair.{0}) (ℓ n : ℕ) :
    (resModZ ℓ).map (P.singularCohomologyπ (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) n) ≫
        (spaceModToIntIso P.fst ℓ n).hom =
      (pairModToIntIso P ℓ n).hom ≫ P.singularCohomologyπ mZ ℤ (intZMod ℓ) n := by
  have h2 : P.singularCohomologyπ (modLObj ℓ) ℤ (modLObj ℓ) n ≫
      (TauCeti.singularCohomologyIntegralIso (ZMod ℓ) (modLObj ℓ) P.fst n).hom =
    HomologicalComplex.homologyMap (pairCochainIntIso P ℓ).hom n ≫
      P.singularCohomologyπ mZ ℤ (intZMod ℓ) n := by
    rw [TauCeti.singularCohomologyIntegralIso_hom]
    exact homologyMap_square (pairCochainIntIso_f P ℓ).symm n
  exact comp_square_paste (cohomResIso_nat ℓ (P.singularChainComplexπ (modLObj ℓ)) n) h2

private def preIntToModCochain (ℓ : ℕ) {K₁ K₂ : ChainComplex (ModuleCat.{0} ℤ) ℕ} (e : K₂ ≅ K₁) :
    K₁.linearYonedaObj ℤ mUZ ⟶ K₂.linearYonedaObj ℤ (intZMod ℓ) :=
  (TauCeti.ChainComplex.linearYonedaFunctor ℤ mUZ).map e.hom.op ≫
    K₂.linearYonedaObjMap ℤ (castUZToZMod ℓ)

private theorem preIntToModCochain_nat (ℓ : ℕ) {A₁ A₂ B₁ B₂ : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (eA : A₂ ≅ A₁) (eB : B₂ ≅ B₁) (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
    (hsq : f₂ ≫ eB.hom = eA.hom ≫ f₁) :
    (TauCeti.ChainComplex.linearYonedaFunctor ℤ mUZ).map f₁.op ≫ preIntToModCochain ℓ eA =
      preIntToModCochain ℓ eB ≫
        (TauCeti.ChainComplex.linearYonedaFunctor ℤ (intZMod ℓ)).map f₂.op := by
  ext d (φ : B₁.X d ⟶ mUZ)
  have hd : f₂.f d ≫ eB.hom.f d = eA.hom.f d ≫ f₁.f d := by
    simpa only [HomologicalComplex.comp_f] using congrArg (fun ψ : A₂ ⟶ B₁ ↦ ψ.f d) hsq
  change (A₂.linearYonedaObjMap ℤ (castUZToZMod ℓ)).f d (eA.hom.f d ≫ f₁.f d ≫ φ) =
    f₂.f d ≫ (B₂.linearYonedaObjMap ℤ (castUZToZMod ℓ)).f d (eB.hom.f d ≫ φ)
  rw [_root_.ChainComplex.linearYonedaObjMap_f_hom_apply,
    _root_.ChainComplex.linearYonedaObjMap_f_hom_apply]
  simp only [← Category.assoc, hd]
  rfl

private def redPairUZ (P : TopPair.{0}) (ℓ n : ℕ) :
    P.singularCohomology mUZ ℤ mUZ n ⟶ P.singularCohomology mZ ℤ (intZMod ℓ) n :=
  HomologicalComplex.homologyMap (preIntToModCochain ℓ
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso uzIso).app
      (TopPair.toSSetPair.obj P))) n

private def redSpaceUZ (X : TopCat.{0}) (ℓ n : ℕ) :
    X.singularCohomology mUZ ℤ mUZ n ⟶ X.singularCohomology mZ ℤ (intZMod ℓ) n :=
  HomologicalComplex.homologyMap (preIntToModCochain ℓ
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso uzIso).app
      (TopCat.toSSet.obj X))) n

private theorem redPairUZ_nat {P Q : TopPair.{0}} (f : P ⟶ Q) (ℓ n : ℕ) :
    TopPair.singularCohomologyMap (R := mUZ) (k := ℤ) (M := mUZ) f n ≫ redPairUZ P ℓ n =
      redPairUZ Q ℓ n ≫ TopPair.singularCohomologyMap f n :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans <|
    (congrArg (HomologicalComplex.homologyMap · n) <| preIntToModCochain_nat ℓ _ _ _ _
      (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map uzIso.hom).naturality
        (TopPair.toSSetPair.map f))).trans <|
      HomologicalComplex.homologyMap_comp _ _ n

private theorem redSpaceUZ_nat {X Y : TopCat.{0}} (f : X ⟶ Y) (ℓ n : ℕ) :
    TopCat.singularCohomologyMap (R := mUZ) (k := ℤ) (M := mUZ) f n ≫ redSpaceUZ X ℓ n =
      redSpaceUZ Y ℓ n ≫ TopCat.singularCohomologyMap f n :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans <|
    (congrArg (HomologicalComplex.homologyMap · n) <| preIntToModCochain_nat ℓ _ _ _ _
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map uzIso.hom).naturality
        (TopCat.toSSet.map f))).trans <|
      HomologicalComplex.homologyMap_comp _ _ n

private theorem redPairUZ_comp_pi (P : TopPair.{0}) (ℓ n : ℕ) :
    P.singularCohomologyπ mUZ ℤ mUZ n ≫ redSpaceUZ P.fst ℓ n =
      redPairUZ P ℓ n ≫ P.singularCohomologyπ mZ ℤ (intZMod ℓ) n := by
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans <|
    (congrArg (HomologicalComplex.homologyMap · n) <| preIntToModCochain_nat ℓ _ _ _ _ ?_).trans <|
      HomologicalComplex.homologyMap_comp _ _ n
  have h := (P.singularChainComplexπ_coefficient_naturality uzIso.hom).symm
  rw [TauCeti.singularChainComplexFunctor_map_app] at h; exact h

private theorem redPairUZ_localCohomologyClass_ne_zero (ℓ : ℕ) [Fact ℓ.Prime]
    (ω' : Orientation ℝ (Fin 1 → ℂ) (Fin 2)) (hdim : finrank ℝ (Fin 1 → ℂ) = 2) :
    let PF := TopPair.ofSubset (X := TopCat.of (Fin 1 → ℂ)) ({0}ᶜ : Set (Fin 1 → ℂ))
    redPairUZ PF ℓ 2 (ω'.localCohomologyClass hdim) ≠ 0 := by
  intro PF hred2
  let C_UZ := (TopPair.toSSetPair.obj PF).chainComplex mUZ
  let C_Z := (TopPair.toSSetPair.obj PF).chainComplex mZ
  let eC : C_Z ≅ C_UZ :=
    ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso uzIso).app
      (TopPair.toSSetPair.obj PF)
  have hkr : PF.singularKronecker (R := mZ) (M := intZMod ℓ) ℤ 2
      (redPairUZ PF ℓ 2 (ω'.localCohomologyClass hdim)) =
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map eC.hom ≫
        PF.singularKronecker (R := mUZ) (M := mUZ) ℤ 2 (ω'.localCohomologyClass hdim) ≫
          castUZToZMod ℓ := by
    let co := C_UZ.linearYonedaObj ℤ mUZ
    obtain ⟨φ, hφ⟩ := co.moduleCat_homologyπ_surjective 2 (ω'.localCohomologyClass hdim)
    rw [← hφ]
    apply (cancel_epi (C_Z.homologyπ 2)).mp
    rw [← Category.assoc]
    have hnatπ : C_Z.homologyπ 2 ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
          eC.hom = HomologicalComplex.cyclesMap eC.hom 2 ≫ C_UZ.homologyπ 2 :=
      HomologicalComplex.homologyπ_naturality eC.hom 2
    rw [hnatπ, Category.assoc]
    have hkr_uz : C_UZ.homologyπ 2 ≫
        PF.singularKronecker (R := mUZ) (M := mUZ) ℤ 2 (co.homologyπ 2 φ) =
        C_UZ.iCycles 2 ≫ co.iCycles 2 φ := TopPair.singularKronecker_homologyπ PF ℤ 2 φ
    rw [← Category.assoc _ _ (castUZToZMod ℓ), hkr_uz]
    have hred_π : redPairUZ PF ℓ 2 (co.homologyπ 2 φ) =
        (PF.singularCochainComplex mZ ℤ (intZMod ℓ)).homologyπ 2
          (HomologicalComplex.cyclesMap (preIntToModCochain ℓ eC) 2 φ) :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
        (preIntToModCochain ℓ eC) 2) φ
    rw [hred_π, TopPair.singularKronecker_homologyπ]
    have hiC : HomologicalComplex.cyclesMap eC.hom 2 ≫ C_UZ.iCycles 2 =
        C_Z.iCycles 2 ≫ eC.hom.f 2 := HomologicalComplex.cyclesMap_i eC.hom 2
    have hiCo : (PF.singularCochainComplex mZ ℤ (intZMod ℓ)).iCycles 2
        (HomologicalComplex.cyclesMap (preIntToModCochain ℓ eC) 2 φ) =
        eC.hom.f 2 ≫ co.iCycles 2 φ ≫ castUZToZMod ℓ := by
      have h := ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (preIntToModCochain ℓ eC) 2) φ
      simp only [ConcreteCategory.comp_apply] at h
      rw [h]
      change (C_Z.linearYonedaObjMap ℤ (castUZToZMod ℓ)).f 2
        (eC.hom.f 2 ≫ co.iCycles 2 φ) = _
      rw [_root_.ChainComplex.linearYonedaObjMap_f_hom_apply]
      exact Category.assoc _ _ _
    rw [hiCo]
    simp only [← Category.assoc]
    rw [← hiC]
    exact congrArg (HomologicalComplex.cyclesMap eC.hom 2 ≫ ·)
      (Category.assoc (C_UZ.iCycles 2) _ (castUZToZMod ℓ)).symm
  have hkr0 : (PF.singularKronecker (R := mZ) (M := intZMod ℓ) ℤ 2
      (redPairUZ PF ℓ 2 (ω'.localCohomologyClass hdim))) = 0 := by rw [hred2, map_zero]
  rw [hkr0] at hkr
  have hval := congrArg (fun f : PF.singularHomology mZ 2 ⟶ intZMod ℓ ↦
    f.hom (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
      eC.inv) (ω'.localOrientation hdim).val)) hkr
  have hinv : ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
      eC.hom) (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
        eC.inv) (ω'.localOrientation hdim).val) = (ω'.localOrientation hdim).val := by
    have hcomp := ConcreteCategory.congr_hom
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ)
        2).map_comp eC.inv eC.hom).symm (ω'.localOrientation hdim).val
    rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id] at hcomp
    simpa only [ConcreteCategory.comp_apply, ModuleCat.id_apply] using hcomp
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, ConcreteCategory.comp_apply, hinv] at hval
  rw [ω'.kronecker_localCohomologyClass hdim] at hval
  have hcast1 : (castUZToZMod ℓ).hom (1 : ULift.{0} ℤ) = (1 : ZMod ℓ) := by
    change ((1 : ℤ) : ZMod ℓ) = (1 : ZMod ℓ)
    exact Int.cast_one
  rw [hcast1] at hval
  exact zero_ne_one hval

private theorem nsmul_intZMod_cohom_eq_zero (X : TopCat.{0}) (ℓ n : ℕ)
    (z : X.singularCohomology mZ ℤ (intZMod ℓ) n) : ℓ • z = 0 := by
  let co := X.singularCochainComplex mZ ℤ (intZMod ℓ)
  obtain ⟨φ, rfl⟩ := co.moduleCat_homologyπ_surjective n z
  rw [← map_nsmul]
  have hφ0 : ℓ • φ = 0 := by
    apply (ModuleCat.mono_iff_injective (co.iCycles n)).mp inferInstance
    rw [map_nsmul, map_zero]
    apply ModuleCat.hom_ext; ext x
    change ℓ • ((co.iCycles n φ).hom x : ZMod ℓ) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [hφ0, map_zero]

private theorem finrank_real_fin1C : finrank ℝ (Fin 1 → ℂ) = 2 := by
  rw [finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]

private theorem card_fin_two_finrank_fin1C :
    Fintype.card (Fin (2 * finrank ℂ (Fin 1 → ℂ))) = finrank ℝ (Fin 1 → ℂ) := by
  rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]

private abbrev eqFin1C : Fin (2 * finrank ℂ (Fin 1 → ℂ)) ≃ Fin 2 :=
  finCongr (by rw [Module.finrank_fin_fun])

private theorem exists_modL_unit_thomClass_red
    {B : Type} [TopologicalSpace B] (ℓ : ℕ) [Fact ℓ.Prime]
    (E : B → Type) [TopologicalSpace (TotalSpace (Fin 1 → ℂ) E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle (Fin 1 → ℂ) E] [VectorBundle ℂ (Fin 1 → ℂ) E] :
    let _ : VectorBundle ℝ (Fin 1 → ℂ) E := VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) E
    ∃ c : ZMod ℓ, c ≠ 0 ∧
      (pairModToIntIso (thomPair (Fin 1 → ℂ) E) ℓ (finrank ℝ (Fin 1 → ℂ))).inv
        (redPairUZ (thomPair (Fin 1 → ℂ) E) ℓ _
          (finrank_real_fin1C.symm ▸ (VectorBundleOrientation.reindex eqFin1C
            (VectorBundleOrientation.complex (Fin 1 → ℂ) E)).thomClass finrank_real_fin1C)) =
        c • (VectorBundleOrientation.complex (Fin 1 → ℂ) E).thomClassOfModel
          card_fin_two_finrank_fin1C (complexOrientation (Fin 1 → ℂ))
          (modLModelClassOne ℓ) := by
  let _ : VectorBundle ℝ (Fin 1 → ℂ) E := VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) E
  have hdim := finrank_real_fin1C
  have hι := card_fin_two_finrank_fin1C
  let P := thomPair (Fin 1 → ℂ) E
  let PF := TopPair.ofSubset (X := TopCat.of (Fin 1 → ℂ)) ({0}ᶜ : Set (Fin 1 → ℂ))
  let o := VectorBundleOrientation.complex (Fin 1 → ℂ) E
  let o' := VectorBundleOrientation.reindex eqFin1C o
  let ω := complexOrientation (Fin 1 → ℂ)
  let ω' : Orientation ℝ (Fin 1 → ℂ) (Fin 2) := Orientation.reindex ℝ (Fin 1 → ℂ) eqFin1C ω
  let gUZ : PF.singularCohomology mUZ ℤ mUZ (finrank ℝ (Fin 1 → ℂ)) :=
    hdim.symm ▸ ω'.localCohomologyClass hdim
  let gMod : PF.singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (finrank ℝ (Fin 1 → ℂ)) :=
    (pairModToIntIso PF ℓ (finrank ℝ (Fin 1 → ℂ))).inv (redPairUZ PF ℓ _ gUZ)
  obtain ⟨c, hc⟩ : ∃ c : ZMod ℓ, c • modLModelClassOne ℓ = gMod := by
    let e := TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (k := ZMod ℓ)
      (N := modLObj ℓ) (OpenPartialHomeomorph.refl (Fin 1 → ℂ)) (mem_univ (0 : Fin 1 → ℂ))
    have hne : e (modLModelClassOne ℓ) ≠ 0 := fun h0 ↦
      modLModelClassOne_ne_zero ℓ (e.injective (h0.trans (map_zero e).symm))
    refine ⟨e gMod * (e (modLModelClassOne ℓ))⁻¹, e.injective ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hred0 : redPairUZ PF ℓ (finrank ℝ (Fin 1 → ℂ)) gUZ = 0 := by
      have hg0 : gMod = 0 := by rw [← hc, hc0, zero_smul]
      have h := (congrArg (pairModToIntIso PF ℓ (finrank ℝ (Fin 1 → ℂ))).hom hg0).trans
        (map_zero _)
      simpa only [gMod, Iso.inv_hom_id_apply] using h
    have hred2 : redPairUZ PF ℓ 2 (ω'.localCohomologyClass hdim) = 0 := by
      have hcast : ∀ (d : ℕ) (hd : d = 2),
          redPairUZ PF ℓ d (hd.symm ▸ ω'.localCohomologyClass hdim) = 0 →
            redPairUZ PF ℓ 2 (ω'.localCohomologyClass hdim) = 0 := by
        rintro _ rfl h; exact h
      exact hcast (finrank ℝ (Fin 1 → ℂ)) hdim hred0
    exact redPairUZ_localCohomologyClass_ne_zero ℓ ω' hdim hred2
  let uUZ : P.singularCohomology mUZ ℤ mUZ (finrank ℝ (Fin 1 → ℂ)) := hdim.symm ▸ o'.thomClass hdim
  let uMod : P.singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (finrank ℝ (Fin 1 → ℂ)) :=
    (pairModToIntIso P ℓ (finrank ℝ (Fin 1 → ℂ))).inv (redPairUZ P ℓ _ uUZ)
  refine ⟨c, hc_ne, ?_⟩
  have hcm : c • o.thomClassOfModel hι ω (modLModelClassOne ℓ) =
      o.thomClassOfModel hι ω gMod := by
    refine VectorBundleOrientation.eq_thomClassOfModel_of_forall_exists o hι ω gMod fun b ↦ ?_
    let e := trivializationAt (Fin 1 → ℂ) E b
    have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
    have instLin : e.IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ e
    refine ⟨e, inferInstance, hb, gMod, Or.inl ⟨VectorBundleOrientation.mapOrientation_complex
      (Fin 1 → ℂ) E e hb, rfl⟩, ?_⟩
    rw [map_smul, singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
      o e hb (VectorBundleOrientation.mapOrientation_complex (Fin 1 → ℂ) E e hb), ← map_smul, hc]
  rw [hcm]
  refine VectorBundleOrientation.eq_thomClassOfModel_of_forall_exists o hι ω gMod fun b ↦ ?_
  let e := trivializationAt (Fin 1 → ℂ) E b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  have instLin : e.IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ e
  refine ⟨e, inferInstance, hb, gMod, Or.inl ⟨VectorBundleOrientation.mapOrientation_complex
    (Fin 1 → ℂ) E e hb, rfl⟩, ?_⟩
  have hfib : TopPair.singularCohomologyMap (R := mUZ) (k := ℤ) (M := mUZ)
      (fiberThomPairMap (Fin 1 → ℂ) E b) (finrank ℝ (Fin 1 → ℂ)) uUZ =
      TopPair.singularCohomologyMap (R := mUZ) (k := ℤ) (M := mUZ)
        (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom
        (finrank ℝ (Fin 1 → ℂ)) gUZ := by
    have htc := o'.singularCohomologyMap_fiberThomPairMap_thomClass hdim e hb
    have hmo : e.mapOrientation (Fin 2) hb (o' b) = ω' := by
      rw [VectorBundleOrientation.reindex_apply, Trivialization.mapOrientation_reindex,
        VectorBundleOrientation.mapOrientation_complex (Fin 1 → ℂ) E e hb]
    rw [hmo] at htc
    have hcast : ∀ (d : ℕ) (hd : d = 2),
        TopPair.singularCohomologyMap (R := mUZ) (k := ℤ) (M := mUZ)
          (fiberThomPairMap (Fin 1 → ℂ) E b) d (hd.symm ▸ o'.thomClass hdim) =
        TopPair.singularCohomologyMap (R := mUZ) (k := ℤ) (M := mUZ)
          (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom d
          (hd.symm ▸ ω'.localCohomologyClass hdim) := by
      rintro _ rfl; exact htc
    exact hcast (finrank ℝ (Fin 1 → ℂ)) hdim
  apply (ModuleCat.mono_iff_injective (pairModToIntIso _ ℓ (finrank ℝ (Fin 1 → ℂ))).hom).mp
    inferInstance
  have hn1 := ConcreteCategory.congr_hom
    (pairModToIntIso_nat (fiberThomPairMap (Fin 1 → ℂ) E b) ℓ (finrank ℝ (Fin 1 → ℂ))) uMod
  have hn2 := ConcreteCategory.congr_hom
    (pairModToIntIso_nat (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom ℓ
      (finrank ℝ (Fin 1 → ℂ))) gMod
  have hu_id : (pairModToIntIso P ℓ (finrank ℝ (Fin 1 → ℂ))).hom uMod =
      redPairUZ P ℓ (finrank ℝ (Fin 1 → ℂ)) uUZ :=
    ConcreteCategory.congr_hom (pairModToIntIso P ℓ (finrank ℝ (Fin 1 → ℂ))).inv_hom_id _
  have hg_id : (pairModToIntIso PF ℓ (finrank ℝ (Fin 1 → ℂ))).hom gMod =
      redPairUZ PF ℓ (finrank ℝ (Fin 1 → ℂ)) gUZ :=
    ConcreteCategory.congr_hom (pairModToIntIso PF ℓ (finrank ℝ (Fin 1 → ℂ))).inv_hom_id _
  have hn1' : (pairModToIntIso _ ℓ (finrank ℝ (Fin 1 → ℂ))).hom
      (TopPair.singularCohomologyMap (fiberThomPairMap (Fin 1 → ℂ) E b) _ uMod) =
      TopPair.singularCohomologyMap (fiberThomPairMap (Fin 1 → ℂ) E b) _
        (redPairUZ P ℓ (finrank ℝ (Fin 1 → ℂ)) uUZ) := by
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply,
      hu_id] at hn1
    exact hn1
  have hn2' : (pairModToIntIso _ ℓ (finrank ℝ (Fin 1 → ℂ))).hom
      (TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _
        gMod) =
      TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _
        (redPairUZ PF ℓ (finrank ℝ (Fin 1 → ℂ)) gUZ) := by
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply,
      hg_id] at hn2
    exact hn2
  have hr1 := ConcreteCategory.congr_hom
    (redPairUZ_nat (fiberThomPairMap (Fin 1 → ℂ) E b) ℓ (finrank ℝ (Fin 1 → ℂ))) uUZ
  have hr2 := ConcreteCategory.congr_hom
    (redPairUZ_nat (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom ℓ
      (finrank ℝ (Fin 1 → ℂ))) gUZ
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hr1 hr2
  exact hn1'.trans
    (hr1.symm.trans ((congrArg (redPairUZ _ ℓ _) hfib).trans (hr2.trans hn2'.symm)))

private theorem redSpaceUZ_eulerClass_eq
    {B : Type} [TopologicalSpace B] (ℓ : ℕ) [Fact ℓ.Prime]
    (E : B → Type) [TopologicalSpace (TotalSpace (Fin 1 → ℂ) E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle (Fin 1 → ℂ) E] [VectorBundle ℂ (Fin 1 → ℂ) E]
    (c : ZMod ℓ)
    (huEq : let _ : VectorBundle ℝ (Fin 1 → ℂ) E := VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) E
      (pairModToIntIso (thomPair (Fin 1 → ℂ) E) ℓ (finrank ℝ (Fin 1 → ℂ))).inv
        (redPairUZ (thomPair (Fin 1 → ℂ) E) ℓ _
          (finrank_real_fin1C.symm ▸ (VectorBundleOrientation.reindex eqFin1C
            (VectorBundleOrientation.complex (Fin 1 → ℂ) E)).thomClass finrank_real_fin1C)) =
        c • (VectorBundleOrientation.complex (Fin 1 → ℂ) E).thomClassOfModel
          card_fin_two_finrank_fin1C (complexOrientation (Fin 1 → ℂ))
          (modLModelClassOne ℓ)) :
    let _ : VectorBundle ℝ (Fin 1 → ℂ) E := VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) E
    redSpaceUZ (TopCat.of B) ℓ (finrank ℝ (Fin 1 → ℂ))
      (TauCeti.eulerClass mUZ ℤ mUZ (Fin 1 → ℂ) E (finrank ℝ (Fin 1 → ℂ))
        (finrank_real_fin1C.symm ▸ (VectorBundleOrientation.reindex eqFin1C
          (VectorBundleOrientation.complex (Fin 1 → ℂ) E)).thomClass finrank_real_fin1C)) =
      (spaceModToIntIso (TopCat.of B) ℓ (finrank ℝ (Fin 1 → ℂ))).hom
        (c • TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (Fin 1 → ℂ) E
          (finrank ℝ (Fin 1 → ℂ))
          ((VectorBundleOrientation.complex (Fin 1 → ℂ) E).thomClassOfModel
            card_fin_two_finrank_fin1C (complexOrientation (Fin 1 → ℂ))
            (modLModelClassOne ℓ))) := by
  let _ : VectorBundle ℝ (Fin 1 → ℂ) E := VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) E
  let P := thomPair (Fin 1 → ℂ) E
  let o := VectorBundleOrientation.complex (Fin 1 → ℂ) E
  let o' := VectorBundleOrientation.reindex eqFin1C o
  let ω := complexOrientation (Fin 1 → ℂ)
  let uUZ : P.singularCohomology mUZ ℤ mUZ (finrank ℝ (Fin 1 → ℂ)) :=
    finrank_real_fin1C.symm ▸ o'.thomClass finrank_real_fin1C
  let uMod : P.singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (finrank ℝ (Fin 1 → ℂ)) :=
    (pairModToIntIso P ℓ (finrank ℝ (Fin 1 → ℂ))).inv (redPairUZ P ℓ _ uUZ)
  have hstep1 := ConcreteCategory.congr_hom
    (redSpaceUZ_nat (zeroSectionHom (Fin 1 → ℂ) E) ℓ (finrank ℝ (Fin 1 → ℂ)))
    (P.singularCohomologyπ mUZ ℤ mUZ (finrank ℝ (Fin 1 → ℂ)) uUZ)
  have hstep2 := ConcreteCategory.congr_hom
    (redPairUZ_comp_pi P ℓ (finrank ℝ (Fin 1 → ℂ))) uUZ
  have hstep3 := ConcreteCategory.congr_hom
    (pairModToIntIso_comp_pi P ℓ (finrank ℝ (Fin 1 → ℂ))) uMod
  let x4 : (resModZ ℓ).obj (P.fst.singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ)
      (finrank ℝ (Fin 1 → ℂ))) :=
    P.singularCohomologyπ (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (finrank ℝ (Fin 1 → ℂ)) uMod
  have hstep4 := ConcreteCategory.congr_hom
    (spaceModToIntIso_nat (zeroSectionHom (Fin 1 → ℂ) E) ℓ (finrank ℝ (Fin 1 → ℂ))) x4
  have hu_id : (pairModToIntIso P ℓ (finrank ℝ (Fin 1 → ℂ))).hom uMod =
      redPairUZ P ℓ (finrank ℝ (Fin 1 → ℂ)) uUZ :=
    ConcreteCategory.congr_hom (pairModToIntIso P ℓ (finrank ℝ (Fin 1 → ℂ))).inv_hom_id _
  have h3 : (spaceModToIntIso P.fst ℓ (finrank ℝ (Fin 1 → ℂ))).hom x4 =
      P.singularCohomologyπ mZ ℤ (intZMod ℓ) _ (redPairUZ P ℓ _ uUZ) := by
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply,
      hu_id] at hstep3
    exact hstep3
  have h4 : (spaceModToIntIso (TopCat.of B) ℓ (finrank ℝ (Fin 1 → ℂ))).hom
      (TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (Fin 1 → ℂ) E _ uMod) =
      TopCat.singularCohomologyMap (zeroSectionHom (Fin 1 → ℂ) E) _
        ((spaceModToIntIso P.fst ℓ _).hom x4) := by
    rw [TauCeti.eulerClass_def, ModuleCat.comp_apply]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.restrictScalars.map_apply] at hstep4
    exact hstep4
  have hEqMod : TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (Fin 1 → ℂ) E
      (finrank ℝ (Fin 1 → ℂ)) uMod =
      c • TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (Fin 1 → ℂ) E
        (finrank ℝ (Fin 1 → ℂ))
        (o.thomClassOfModel card_fin_two_finrank_fin1C ω (modLModelClassOne ℓ)) := by
    rw [show uMod = c • o.thomClassOfModel card_fin_two_finrank_fin1C ω (modLModelClassOne ℓ)
      from huEq, map_smul]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hstep1 hstep2
  dsimp only
  rw [TauCeti.eulerClass_def, ModuleCat.comp_apply, hstep1, hstep2, ← h3, ← h4]
  exact congrArg (fun z : (TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ)
      (finrank ℝ (Fin 1 → ℂ)) ↦
    (spaceModToIntIso (TopCat.of B) ℓ (finrank ℝ (Fin 1 → ℂ))).hom z) hEqMod

private theorem singularCohomologyIntToRing_complexLineEuler_ne_zero_of_modL
    {B : Type} [TopologicalSpace B] (ℓ : ℕ) [Fact ℓ.Prime]
    (E : B → Type) [TopologicalSpace (TotalSpace (Fin 1 → ℂ) E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle (Fin 1 → ℂ) E] [VectorBundle ℂ (Fin 1 → ℂ) E]
    (hMod : let _ : VectorBundle ℝ (Fin 1 → ℂ) E := VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) E
      TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (Fin 1 → ℂ) E (finrank ℝ (Fin 1 → ℂ))
        ((VectorBundleOrientation.complex (Fin 1 → ℂ) E).thomClassOfModel
          card_fin_two_finrank_fin1C (complexOrientation (Fin 1 → ℂ))
          (modLModelClassOne ℓ)) ≠ 0) :
    singularCohomologyIntToRing (TopCat.of B) (ZMod ℓ) 2
      (complexLineEuler (Fin 1 → ℂ) E (finrank_fin_fun ℂ)) ≠ 0 := by
  let _ : VectorBundle ℝ (Fin 1 → ℂ) E := VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) E
  let P := thomPair (Fin 1 → ℂ) E
  let o := VectorBundleOrientation.complex (Fin 1 → ℂ) E
  let o' := VectorBundleOrientation.reindex eqFin1C o
  let ω := complexOrientation (Fin 1 → ℂ)
  let uUZ : P.singularCohomology mUZ ℤ mUZ (finrank ℝ (Fin 1 → ℂ)) :=
    finrank_real_fin1C.symm ▸ o'.thomClass finrank_real_fin1C
  obtain ⟨c, hc_ne, huEq⟩ := exists_modL_unit_thomClass_red ℓ E
  have heul := redSpaceUZ_eulerClass_eq ℓ E c huEq
  intro h0
  obtain ⟨y, hy⟩ := exists_nsmul_of_intToRing_eq_zero (TopCat.of B) ℓ 2 _ h0
  have hceDiv : ℓ • ((uliftIntCohomIso (TopCat.of B) 2).inv y) =
      TauCeti.complexEulerClass (Fin 1 → ℂ) E (finrank_fin_fun ℂ) := by
    apply (ModuleCat.mono_iff_injective (uliftIntCohomIso (TopCat.of B) 2).hom).mp inferInstance
    rw [map_nsmul, Iso.inv_hom_id_apply, hy, complexLineEuler_eq_ulift]
  have hredB0 : redSpaceUZ (TopCat.of B) ℓ 2
      (TauCeti.eulerClass mUZ ℤ mUZ (Fin 1 → ℂ) E 2 (o'.thomClass finrank_real_fin1C)) = 0 := by
    have hceEq : TauCeti.complexEulerClass (Fin 1 → ℂ) E (finrank_fin_fun ℂ) =
        TauCeti.eulerClass mUZ ℤ mUZ (Fin 1 → ℂ) E 2 (o'.thomClass finrank_real_fin1C) := by
      rw [TauCeti.complexEulerClass_def, VectorBundleOrientation.eulerClass_def]
    rw [← hceEq, ← hceDiv, map_nsmul]
    exact nsmul_intZMod_cohom_eq_zero (TopCat.of B) ℓ 2 _
  have hredB0' : redSpaceUZ (TopCat.of B) ℓ (finrank ℝ (Fin 1 → ℂ))
      (TauCeti.eulerClass mUZ ℤ mUZ (Fin 1 → ℂ) E (finrank ℝ (Fin 1 → ℂ)) uUZ) = 0 := by
    have hcast : ∀ (d : ℕ) (hd : d = 2),
        redSpaceUZ (TopCat.of B) ℓ 2
          (TauCeti.eulerClass mUZ ℤ mUZ (Fin 1 → ℂ) E 2 (o'.thomClass finrank_real_fin1C)) = 0 →
        redSpaceUZ (TopCat.of B) ℓ d
          (TauCeti.eulerClass mUZ ℤ mUZ (Fin 1 → ℂ) E d
            (hd.symm ▸ o'.thomClass finrank_real_fin1C)) = 0 := by
      rintro _ rfl h; exact h
    exact hcast (finrank ℝ (Fin 1 → ℂ)) finrank_real_fin1C hredB0
  rw [heul] at hredB0'
  have hsmul0 : c • TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (Fin 1 → ℂ) E
      (finrank ℝ (Fin 1 → ℂ))
      (o.thomClassOfModel card_fin_two_finrank_fin1C ω (modLModelClassOne ℓ)) = 0 :=
    ((ModuleCat.mono_iff_injective (spaceModToIntIso (TopCat.of B) ℓ _).hom).mp inferInstance)
      (hredB0'.trans (map_zero _).symm)
  exact hMod ((smul_eq_zero.mp hsmul0).resolve_left hc_ne)

end ThomIntegralComparison

/-! ### Section 3: Cyclic Line-Bundle Chern Class Nonvanishing -/

section CyclicLineNonvanishing

attribute [local instance high] ModuleCat.instLinear

private def circlePrimChar (n : ℕ) [NeZero n] : CyclicGrp n →* Circle where
  toFun x := ⟨((primitiveCyclicChar n x : ℂˣ) : ℂ), by
    change ((primitiveCyclicChar n x : ℂˣ) : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, primitiveCyclicChar_val]
    have harg : (2 : ℂ) * Real.pi * Complex.I *
        ((ZMod.val (Multiplicative.toAdd x) : ℂ) / (n : ℂ)) =
        (((2 * Real.pi * ((ZMod.val (Multiplicative.toAdd x) : ℝ) / (n : ℝ)) : ℝ) : ℂ)) *
          Complex.I := by
      push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext <| by
    change ((primitiveCyclicChar n (x * y) : ℂˣ) : ℂ) =
      ((primitiveCyclicChar n x : ℂˣ) : ℂ) * ((primitiveCyclicChar n y : ℂˣ) : ℂ)
    rw [map_mul, Units.val_mul]

private def stageLineVec {C : Type} [Group C] (χ : C →* Circle) {M : ℕ} (hM : 1 ≤ M)
    (x : MilnorStage C M) : EuclideanSpace ℂ (Fin (M * 1)) :=
  WithLp.toLp 2 ((unitaryStageFrame (circleOneDim χ) hM x).1 0)

private theorem norm_stageLineVec {C : Type} [Group C] (χ : C →* Circle) {M : ℕ} (hM : 1 ≤ M)
    (x : MilnorStage C M) : ‖stageLineVec χ hM x‖ = 1 :=
  (unitaryStageFrame (circleOneDim χ) hM x).2.1 0

private theorem stageLineVec_smul {C : Type} [Group C] (χ : C →* Circle) {M : ℕ} (hM : 1 ≤ M)
    (c : C) (x : MilnorStage C M) :
    stageLineVec χ hM (c • x) = (χ c : ℂ) • stageLineVec χ hM x := by
  apply WithLp.ofLp_injective 2; funext p
  have hsm := congrFun (congrFun (congrArg Subtype.val
    (unitaryStageFrame_smul (circleOneDim χ) hM c x)) 0) p
  simp only [stageLineVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul]
  have hc : ∀ (M' : Matrix (Fin 1) (Fin (M * 1)) ℂ),
      ((Matrix.diagonal fun _ : Fin 1 ↦ (χ c : ℂ)) * M') 0 p = (χ c : ℂ) * M' 0 p :=
    fun M' ↦ by simp [Matrix.diagonal_mul]
  exact hsm.trans (hc (unitaryStageFrame (circleOneDim χ) hM x).1)

private theorem stageLineVec_mem {C : Type} [Group C] (χ : C →* Circle) {M : ℕ} (hM : 1 ≤ M)
    (x : MilnorStage C M) :
    stageLineVec χ hM x ∈
      (unitaryStageGrassmann (circleOneDim χ) hM (classifyingStageProj C M x)).toEuclidean := by
  rw [unitaryStageGrassmann_proj, finiteGrassmannian.mem_toEuclidean]
  simp only [stageLineVec, WithLp.ofLp_toLp, coe_frameSpan, coe_toFullRankFrame]
  exact Submodule.subset_span ⟨0, rfl⟩

private theorem cyclicLineChernMod_circlePrimChar_ne_zero (n ℓ : ℕ) [NeZero n] [Fact ℓ.Prime]
    (hdvd : ℓ ∣ n) :
    cyclicLineChernMod (circlePrimChar n) (ZMod ℓ) ≠ 0 := by
  let G := CyclicGrp n
  let invG : G ≃* G := MulEquiv.inv G
  let χ₀ : G →* ℂˣ := (primitiveCyclicChar n).comp invG.toMonoidHom
  let hp := isQuotientCoveringMap_classifyingSpaceProj G
  let L := hp.associatedFiniteRankBundle (Bundle.characterRep χ₀)
  have hrep_ne : repTopChern ℓ G (Bundle.characterRep χ₀) ≠ 0 := by
    have hcomp := repTopChern_comp ℓ invG.toMonoidHom (Bundle.characterRep (primitiveCyclicChar n))
    intro h0
    have h1 : groupCohomology.cohomologyRingMap (k := ZMod ℓ) invG.toMonoidHom
        (repTopChern ℓ G (Bundle.characterRep (primitiveCyclicChar n))) = 0 := hcomp.symm.trans h0
    have h2 := congrArg (groupCohomology.cohomologyRingMap (k := ZMod ℓ) invG.symm.toMonoidHom) h1
    rw [map_zero, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
      show invG.toMonoidHom.comp invG.symm.toMonoidHom = MonoidHom.id G from
        MonoidHom.ext fun x ↦ invG.apply_symm_apply x,
      groupCohomology.cohomologyRingMap_id, AlgHom.id_apply] at h2
    exact repTopChern_primitiveCyclicChar_ne_zero ℓ n hdvd h2
  have hmod_ne : let _ : VectorBundle ℝ (Fin 1 → ℂ) L.core.Fiber :=
      VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) L.core.Fiber
    TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (Fin 1 → ℂ) L.core.Fiber
      (finrank ℝ (Fin 1 → ℂ))
      ((VectorBundleOrientation.complex (Fin 1 → ℂ) L.core.Fiber).thomClassOfModel
        (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex])
        (complexOrientation (Fin 1 → ℂ)) (modLModelClassOne ℓ)) ≠ 0 :=
    fun h0 ↦ hrep_ne <| (repTopChern_eq_zero_iff ℓ G (Bundle.characterRep χ₀)).mpr <|
      (modLTopChern_rank_one_eq_zero_iff ℓ L.core L.indexAt_eq).mpr h0
  have heul_ne : singularCohomologyIntToRing (TopCat.of (classifyingSpace G)) (ZMod ℓ) 2
      (complexLineEuler (Fin 1 → ℂ) L.core.Fiber (finrank_fin_fun ℂ)) ≠ 0 :=
    singularCohomologyIntToRing_complexLineEuler_ne_zero_of_modL ℓ L.core.Fiber hmod_ne
  have h4 : 1 ≤ 4 := by omega
  let hp4 := isQuotientCoveringMap_classifyingStageProj G 4
  let L4 := hp4.associatedFiniteRankBundle (Bundle.characterRep χ₀)
  let c4 : VectorBundleCore ℂ (ClassifyingStage G 4) (Fin 1 → ℂ) (ClassifyingStage G 4) := L4.core
  let fM := unitaryStageGrassmann (circleOneDim (circlePrimChar n)) h4
  let Etaut := (⇑fM) *ᵖ (Tautological ℂ 1 (4 * 1))
  have hPull : complexLineEuler (Fin 1 → ℂ) c4.Fiber (finrank_fin_fun ℂ) =
      TopCat.singularCohomologyMap (TopCat.ofHom (classifyingStageIncl G 4)) 2
        (complexLineEuler (Fin 1 → ℂ) L.core.Fiber (finrank_fin_fun ℂ)) := by
    have hiso := hp4.associatedFiniteRankBundlePullbackIso hp
      ⟨milnorStageIncl G 4, (isClosedEmbedding_milnorStageIncl G 4).continuous⟩
      (classifyingStageIncl G 4) (MonoidHom.id G)
      (fun y ↦ (classifyingStageIncl_proj 4 y).symm)
      (fun g y ↦ milnorStageIncl_smul 4 g y) (Bundle.characterRep χ₀)
    let φ : ∀ b : ClassifyingStage G 4,
        c4.Fiber b ≃L[ℂ] L.core.Fiber (classifyingStageIncl G 4 b) := fun b ↦
      ContinuousLinearEquiv.equivOfInverse (hiso.inv.fiberMap b) (hiso.hom.fiberMap b)
        (fun v ↦ by
          have h := congrArg (fun f : L4 ⟶ L4 ↦ f.fiberMap b v) hiso.inv_hom_id
          rw [FiniteRankBundleCore.fiberMap_comp, FiniteRankBundleCore.fiberMap_id] at h; exact h)
        (fun v ↦ by
          have h := congrArg
            (fun f : L.pullback (classifyingStageIncl G 4) ⟶ L.pullback (classifyingStageIncl G 4)
              ↦ f.fiberMap b v) hiso.hom_inv_id
          rw [FiniteRankBundleCore.fiberMap_comp, FiniteRankBundleCore.fiberMap_id] at h; exact h)
    have hcont : Continuous fun v : c4.TotalSpace ↦
        TotalSpace.mk' (Fin 1 → ℂ) (E := L.core.Fiber) (classifyingStageIncl G 4 v.proj)
          (φ v.proj v.2) :=
      ((L.continuous_pullbackLift (classifyingStageIncl G 4)).comp
        hiso.inv.continuous_totalSpaceMap).congr fun v ↦ by
        dsimp only [Function.comp_apply]
        rw [VectorBundleCore.CoordinateHom.totalSpaceMap_def]
        exact TotalSpace.ext (FiniteRankBundleCore.pullbackLift_proj _ _ _)
          (heq_of_eq (FiniteRankBundleCore.pullbackLift_snd _ _ _))
    exact complexLineEuler_eq_singularCohomologyMap_of_fiberwise (finrank_fin_fun ℂ)
      (finrank_fin_fun ℂ) hcont
  let pGr : finiteGrassmannian ℂ 1 (4 * 1) →
      EuclideanSpace ℂ (Fin (4 * 1)) →L[ℂ] EuclideanSpace ℂ (Fin (4 * 1)) :=
    fun V ↦ V.toEuclidean.starProjection
  have hEmb : Topology.IsEmbedding fun v : TotalSpace (Fin 1 → ℂ) Etaut ↦
      (v.proj, (fM v.proj, v.2.1)) := by
    have h1 := inducing_pullbackTotalSpaceEmbedding (B := finiteGrassmannian ℂ 1 (4 * 1))
      (F := Fin 1 → ℂ) (E := Tautological ℂ 1 (4 * 1)) (⇑fM)
    have h2 := isEmbedding_totalSpace_range (𝕜 := ℂ) (Fin 1 → ℂ) pGr
    refine ⟨(Topology.IsInducing.prodMap Topology.IsInducing.id h2.isInducing).comp h1,
      fun u v h ↦ ?_⟩
    cases u; cases v; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, h2⟩; congr 1; exact Subtype.ext h2
  let eLift (b : ClassifyingStage G 4) : MilnorStage G 4 := Function.surjInv hp4.surjective b
  have heLift (b : ClassifyingStage G 4) : classifyingStageProj G 4 (eLift b) = b :=
    Function.surjInv_eq hp4.surjective b
  have hMemLift (b : ClassifyingStage G 4) :
      stageLineVec (circlePrimChar n) h4 (eLift b) ∈ (fM b).toEuclidean := by
    have h := stageLineVec_mem (circlePrimChar n) h4 (eLift b)
    rwa [heLift b] at h
  let ψ (b : ClassifyingStage G 4) : c4.Fiber b ≃L[ℂ] Etaut b :=
    let vec : Etaut b := ⟨stageLineVec (circlePrimChar n) h4 (eLift b),
      (Submodule.range_starProjection (fM b).toEuclidean).symm ▸ hMemLift b⟩
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).smulRight vec)
      (ContinuousLinearMap.pi fun _ ↦
        (innerSL ℂ (stageLineVec (circlePrimChar n) h4 (eLift b))).comp
          (Submodule.subtypeL _))
      (fun v ↦ funext fun i ↦ by
        fin_cases i
        change inner ℂ (stageLineVec (circlePrimChar n) h4 (eLift b))
          (v 0 • stageLineVec (circlePrimChar n) h4 (eLift b)) = v 0
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_stageLineVec]; simp)
      (fun w ↦ Subtype.ext <| by
        have hne : stageLineVec (circlePrimChar n) h4 (eLift b) ≠ 0 := fun h0 ↦ by
          have := norm_stageLineVec (circlePrimChar n) h4 (eLift b)
          rw [h0, norm_zero] at this; norm_num at this
        have hspan : (fM b).toEuclidean = ℂ ∙ stageLineVec (circlePrimChar n) h4 (eLift b) := by
          refine (Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hMemLift b))) ?_).symm
          rw [finrank_span_singleton hne, finiteGrassmannian.finrank_toEuclidean]
        have hwMem : w.1 ∈ (fM b).toEuclidean := by
          simpa only [Submodule.range_starProjection] using w.2
        have hwSpan : w.1 ∈ ℂ ∙ stageLineVec (circlePrimChar n) h4 (eLift b) := hspan ▸ hwMem
        obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hwSpan
        change inner ℂ (stageLineVec (circlePrimChar n) h4 (eLift b)) w.1 •
          stageLineVec (circlePrimChar n) h4 (eLift b) = w.1
        rw [← hα, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_stageLineVec]; simp)
  have hψCont : Continuous fun v : c4.TotalSpace ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := Etaut) v.proj (ψ v.proj v.2) := by
    rw [hEmb.continuous_iff]
    refine c4.continuous_proj.prodMk ((fM.continuous.comp c4.continuous_proj).prodMk ?_)
    refine continuous_iff_continuousAt.mpr fun v₀ ↦ ?_
    let b₀ := v₀.proj
    let s₀ := hp4.isLocalHomeomorph.localInverseAt (eLift b₀)
    have hcont_loc : ContinuousAt (fun v : c4.TotalSpace ↦
        (c4.localTrivAt b₀ v).2 0 •
          stageLineVec (circlePrimChar n) h4 (s₀ v.proj)) v₀ := by
      have htr := (c4.localTrivAt b₀).continuousOn.continuousAt
        ((c4.localTrivAt b₀).open_source.mem_nhds (c4.mem_source_at b₀ v₀.2))
      have hcoord : ContinuousAt (fun v : c4.TotalSpace ↦ (c4.localTrivAt b₀ v).2 0) v₀ :=
        (continuous_apply (0 : Fin 1)).continuousAt.comp (continuous_snd.continuousAt.comp htr)
      have hs0 : ContinuousAt (fun v : c4.TotalSpace ↦ s₀ v.proj) v₀ :=
        (s₀.continuousOn.continuousAt (s₀.open_source.mem_nhds (L4.mem_baseSet_self b₀))).comp
          c4.continuous_proj.continuousAt
      have hvec : Continuous (stageLineVec (circlePrimChar n) h4) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
          (continuous_apply j).comp ((continuous_apply (0 : Fin 1)).comp
            (continuous_subtype_val.comp
              (unitaryStageFrame (circleOneDim (circlePrimChar n)) h4).continuous)))
      exact hcoord.smul (hvec.continuousAt.comp hs0)
    refine hcont_loc.congr ?_
    filter_upwards [(c4.localTrivAt b₀).open_source.mem_nhds (c4.mem_source_at b₀ v₀.2)]
      with v hv
    have hb : v.proj ∈ c4.baseSet b₀ := hv
    have hb_self : v.proj ∈ c4.baseSet v.proj := L4.mem_baseSet_self v.proj
    have hdeck : hp4.deckChange (eLift v.proj) (eLift b₀) v.proj • eLift v.proj = s₀ v.proj := by
      have h := (hp4.deckChange_eq_iff ⟨hb_self, hb⟩).mp rfl
      have hself := hp4.isLocalHomeomorph.localInverseAt_apply_self (x := eLift v.proj)
      rw [heLift v.proj] at hself
      rwa [hself] at h
    have htrv : (c4.localTrivAt b₀ v).2 0 =
        ((χ₀ (hp4.deckChange (eLift v.proj) (eLift b₀) v.proj) : ℂˣ) : ℂ) * v.2 0 := by
      change (c4.coordChange v.proj b₀ v.proj v.2) 0 = _
      simp only [c4, L4, IsQuotientCoveringMap.coordChange_associatedFiniteRankBundle,
        Bundle.val_characterRep]
      rfl
    have hsm : stageLineVec (circlePrimChar n) h4 (s₀ v.proj) =
        ((circlePrimChar n (hp4.deckChange (eLift v.proj) (eLift b₀) v.proj) : Circle) : ℂ) •
          stageLineVec (circlePrimChar n) h4 (eLift v.proj) := by
      rw [← hdeck, stageLineVec_smul]
    change (c4.localTrivAt b₀ v).2 0 • stageLineVec (circlePrimChar n) h4 (s₀ v.proj) =
      v.2 0 • stageLineVec (circlePrimChar n) h4 (eLift v.proj)
    rw [htrv, hsm, smul_smul]
    congr 1
    let gd := hp4.deckChange (eLift v.proj) (eLift b₀) v.proj
    have hinv : ((χ₀ gd : ℂˣ) : ℂ) * ((circlePrimChar n gd : Circle) : ℂ) = 1 := by
      change ((primitiveCyclicChar n gd⁻¹ : ℂˣ) : ℂ) * ((primitiveCyclicChar n gd : ℂˣ) : ℂ) = 1
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    calc (((χ₀ gd : ℂˣ) : ℂ) * v.2 0) * ((circlePrimChar n gd : Circle) : ℂ)
        = (((χ₀ gd : ℂˣ) : ℂ) * ((circlePrimChar n gd : Circle) : ℂ)) * v.2 0 := by ring
      _ = v.2 0 := by rw [hinv, one_mul]
  have hL4Eq : complexLineEuler (Fin 1 → ℂ) c4.Fiber (finrank_fin_fun ℂ) =
      firstChernLine fM := by
    rw [firstChernLine_eq_complexLineEuler]
    have h := complexLineEuler_eq_singularCohomologyMap_of_fiberwise (finrank_fin_fun ℂ)
      (finrank_fin_fun ℂ) (g := ContinuousMap.id (ClassifyingStage G 4)) hψCont
    simpa [TopCat.singularCohomologyMap_id] using h
  have hstEq : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageIncl G 4)) 2 (cyclicLineChern (circlePrimChar n)) =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingStageIncl G 4)) 2
        (complexLineEuler (Fin 1 → ℂ) L.core.Fiber (finrank_fin_fun ℂ)) := by
    rw [classifyingStageIncl_cyclicLineChern (circlePrimChar n) h4, ← hL4Eq, hPull]
  have instIso : IsIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageIncl G 4)) 2) :=
    isIso_singularCohomologyMap_classifyingStageIncl G ℤ ℤ (M := 4) (q := 2) (by omega)
  have hEq : cyclicLineChern (circlePrimChar n) =
      complexLineEuler (Fin 1 → ℂ) L.core.Fiber (finrank_fin_fun ℂ) :=
    ((ModuleCat.mono_iff_injective (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageIncl G 4)) 2)).mp inferInstance) hstEq
  rw [cyclicLineChernMod_eq, hEq]
  exact heul_ne

private theorem exists_mulEquiv_circlePrimChar {C : Type} [Group C] [Finite C]
    [NeZero (Nat.card C)] (χ : C →* Circle) (hχ : Function.Injective χ) :
    ∃ e : CyclicGrp (Nat.card C) ≃* C, χ.comp e.toMonoidHom = circlePrimChar (Nat.card C) := by
  let n := Nat.card C
  have instFin : Fintype C := Fintype.ofFinite C
  let coeC : Circle →* ℂ :=
    { toFun := fun z ↦ (z : ℂ)
      map_one' := Circle.coe_one
      map_mul' := Circle.coe_mul }
  have instCycC : IsCyclic C :=
    isCyclic_of_injective_ringHom (coeC.comp χ) (Subtype.val_injective.comp hχ)
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := C)
  have hord0 : orderOf g₀ = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀]
  have hprim : IsPrimitiveRoot (χ g₀ : ℂ) n := by
    have hpow : (χ g₀ : ℂ) ^ n = 1 := by
      have hgpow : g₀ ^ n = 1 := by rw [← hord0, pow_orderOf_eq_one]
      have hmap := congrArg (fun c : Circle ↦ (c : ℂ)) (map_pow χ g₀ n)
      simpa only [hgpow, map_one, Circle.coe_one, Circle.coe_pow] using hmap.symm
    refine IsPrimitiveRoot.iff_def (χ g₀ : ℂ) n |>.mpr ⟨hpow, fun l hl ↦ ?_⟩
    have hg0l : g₀ ^ l = 1 := hχ (Subtype.ext (by simpa [Circle.coe_pow] using hl))
    rw [← hord0]
    exact orderOf_dvd_of_pow_eq_one hg0l
  have hprimZ : IsPrimitiveRoot ((primitiveCyclicChar n (cyclicGrpGen n) : ℂˣ) : ℂ) n := by
    have h1 : ((primitiveCyclicChar n (cyclicGrpGen n) : ℂˣ) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / n) := by
      rw [primitiveCyclicChar_val]
      rcases eq_or_ne n 1 with hn1 | hne1
      · have h0 : ZMod.val (Multiplicative.toAdd (cyclicGrpGen n)) = 0 := by
          have hlt : ZMod.val (Multiplicative.toAdd (cyclicGrpGen n)) < n := ZMod.val_lt _
          omega
        rw [h0, hn1]; simp
      · have instGt : Fact (1 < n) := ⟨lt_of_le_of_ne Nat.card_pos hne1.symm⟩
        have hto : Multiplicative.toAdd (cyclicGrpGen n) = (1 : ZMod n) := rfl
        rw [hto, ZMod.val_one]; congr 1; ring
    rw [h1]
    exact Complex.isPrimitiveRoot_exp n Nat.card_pos.ne'
  obtain ⟨m, _, hm_eq⟩ := hprim.eq_pow_of_pow_eq_one hprimZ.pow_eq_one
  let g : C := g₀ ^ m
  have hχg : (χ g : ℂ) = ((primitiveCyclicChar n (cyclicGrpGen n) : ℂˣ) : ℂ) := by
    simpa [g, Circle.coe_pow] using hm_eq
  have hordg : orderOf g = n := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by rw [← hord0, ← pow_mul, mul_comm, pow_mul,
      pow_orderOf_eq_one, one_pow]) fun p hp hdvd hgp ↦ ?_
    have h1 : ((primitiveCyclicChar n (cyclicGrpGen n) : ℂˣ) : ℂ) ^ (n / p) = 1 := by
      rw [← hχg, ← Circle.coe_pow, ← map_pow, hgp, map_one, Circle.coe_one]
    have hdvd' : n ∣ n / p := hprimZ.dvd_of_pow_eq_one _ h1
    exact absurd (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdvd) hp.pos) hdvd')
      (not_le.mpr (Nat.div_lt_self Nat.card_pos hp.one_lt))
  let φ : CyclicGrp n →* C :=
    { toFun := fun x ↦ g ^ (ZMod.val (Multiplicative.toAdd x))
      map_one' := by simp [toAdd_one]
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, ZMod.val_add]
        let k := ZMod.val (Multiplicative.toAdd a) + ZMod.val (Multiplicative.toAdd b)
        have hmod : g ^ (k % n) = g ^ k := by rw [← hordg]; exact pow_mod_orderOf g k
        exact hmod.trans (pow_add g _ _) }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    apply Multiplicative.toAdd.injective
    have ha : ZMod.val (Multiplicative.toAdd a) < n := ZMod.val_lt _
    have hb : ZMod.val (Multiplicative.toAdd b) < n := ZMod.val_lt _
    have hEq := pow_inj_mod (x := g) (n := ZMod.val (Multiplicative.toAdd a))
      (m := ZMod.val (Multiplicative.toAdd b))
    rw [hordg, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hEq
    exact ZMod.val_injective n (hEq.mp hab)
  have hcard : Fintype.card (CyclicGrp n) = Fintype.card C := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩
  refine ⟨MulEquiv.ofBijective φ hφ_bij, MonoidHom.ext fun x ↦ Subtype.ext ?_⟩
  change (χ (g ^ ZMod.val (Multiplicative.toAdd x)) : ℂ) =
    ((primitiveCyclicChar n x : ℂˣ) : ℂ)
  have hx : x = (cyclicGrpGen n) ^ (ZMod.val (Multiplicative.toAdd x)) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    change Multiplicative.toAdd x = (ZMod.val (Multiplicative.toAdd x)) • (1 : ZMod n)
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  conv_rhs => rw [hx, map_pow, Units.val_pow_eq_pow_val]
  rw [map_pow, Circle.coe_pow, hχg]

/-- **Mod-`ℓ` Nonvanishing of `cyclicLineChernMod`**: for every finite group `C`, faithful
circle character `χ : C ↪ Circle`, and prime `ℓ ∣ |C|`, `c₁(χ)_{ZMod ℓ} ≠ 0` in
`H²(BC; ZMod ℓ)`. -/
theorem cyclicLineChernMod_ne_zero {C : Type} [Group C] [Finite C]
    (χ : C →* Circle) (hχ : Function.Injective χ) {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : ℓ ∣ Nat.card C) :
    cyclicLineChernMod χ (ZMod ℓ) ≠ 0 := by
  have instNZ : NeZero (Nat.card C) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨e, he⟩ := exists_mulEquiv_circlePrimChar χ hχ
  intro h0
  have h1 : TopCat.singularCohomologyMap (R := modLObj ℓ) (k := ZMod ℓ) (M := modLObj ℓ)
      (TopCat.ofHom e.toMonoidHom.classifyingSpaceMap) 2 (cyclicLineChernMod χ (ZMod ℓ)) = 0 := by
    rw [h0, map_zero]
  rw [cyclicLineChernMod_eq, ← singularCohomologyIntToRing_naturality, cyclicLineChern_comp,
    he, ← cyclicLineChernMod_eq] at h1
  exact cyclicLineChernMod_circlePrimChar_ne_zero (Nat.card C) ℓ hℓ h1

/-- **Integral Order Nonvanishing of `cyclicLineChern`**: for every finite commutative group `C`,
faithful circle character `χ : C ↪ Circle`, and `k : ℕ` with `|C| ∤ k`, `k • c₁(χ) ≠ 0` in
`H²(BC; ℤ)`. -/
theorem nsmul_cyclicLineChern_ne_zero {C : Type} [CommGroup C] [Finite C]
    (χ : C →* Circle) (hχ : Function.Injective χ) {k : ℕ} (hk : ¬ Nat.card C ∣ k) :
    k • cyclicLineChern χ ≠ 0 := by
  have instNZ : NeZero (Nat.card C) := ⟨Nat.card_pos.ne'⟩
  let _ : Fintype C := Fintype.ofFinite C
  obtain ⟨e, _⟩ := exists_mulEquiv_circlePrimChar χ hχ
  have instCyc : IsCyclic C := isCyclic_of_surjective e.toMonoidHom e.surjective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  let eqv : (TopCat.of (classifyingSpace C)).singularCohomology mZ ℤ mZ 2 ≃ₗ[ℤ]
      ZMod (Nat.card C) :=
    TauCeti.classifyingSpaceSingularCohomologyIntLinearEquivEven g hg 2 ⟨1, rfl⟩
  let a : ZMod (Nat.card C) := eqv (cyclicLineChern χ)
  have hcop : Nat.Coprime a.val (Nat.card C) := by
    by_contra hnc
    obtain ⟨ℓ, hℓp, hℓd⟩ := Nat.exists_prime_and_dvd hnc
    have instPr : Fact ℓ.Prime := ⟨hℓp⟩
    have hℓa : ℓ ∣ a.val := dvd_trans hℓd (Nat.gcd_dvd_left _ _)
    have hℓn : ℓ ∣ Nat.card C := dvd_trans hℓd (Nat.gcd_dvd_right _ _)
    obtain ⟨q, hq⟩ := hℓa
    have haEq : a = ℓ • (q : ZMod (Nat.card C)) := by
      rw [← ZMod.natCast_zmod_val a, hq, Nat.cast_mul, nsmul_eq_mul]
    have hcEq : cyclicLineChern χ = ℓ • eqv.symm (q : ZMod (Nat.card C)) := by
      apply eqv.injective
      rw [map_nsmul, eqv.apply_symm_apply]
      exact haEq
    have hmod0 : cyclicLineChernMod χ (ZMod ℓ) = 0 := by
      rw [cyclicLineChernMod_eq, hcEq, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod ℓ),
        ZMod.natCast_self, zero_smul]
    exact cyclicLineChernMod_ne_zero χ hχ hℓn hmod0
  intro h0
  have ha0 : (k : ZMod (Nat.card C)) * a = 0 := by
    have := congrArg eqv h0
    simpa only [map_nsmul, map_zero, nsmul_eq_mul] using this
  have hunit : IsUnit a := (ZMod.isUnit_iff_coprime a.val (Nat.card C)).mpr hcop |> fun h ↦ by
    rwa [ZMod.natCast_zmod_val] at h
  have hk0 : (k : ZMod (Nat.card C)) = 0 := hunit.mul_left_eq_zero.mp ha0
  exact hk ((ZMod.natCast_eq_zero_iff k (Nat.card C)).mp hk0)

end CyclicLineNonvanishing

end PaperLib.Algebra.KTheory.QuillenFiniteField.BrauerLiftLine
