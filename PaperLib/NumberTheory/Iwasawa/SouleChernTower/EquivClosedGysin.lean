/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivClosedSupport
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivOpenExtend
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivTatePullback

/-!
# General Equivariant Closed-Immersion Gysin Pushforward and Projection Formula

Following A. Grothendieck (SGA 4, Exposés IV and VIII, LNM **269**–**270**, Springer, 1972),
W. Fulton (*Intersection Theory*, 2nd ed., Springer, 1998, Ch. 3), and J. S. Milne (*Étale
Cohomology*, Princeton Math. Ser. **33**, Princeton Univ. Press, 1980, Ch. II–III, VI), this
module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for any $H$-equivariant closed immersion $i : Z \hookrightarrow Y$:
1. The adjunction counit $i^* i_* N \xrightarrow{\sim} N$ and general closed projection formula
   $M \otimes i_* N \xrightarrow{\sim} i_*(i^* M \otimes N)$ on `EquivModSheaf`.
2. Equivariant local-cohomology support lifting `exists_equivClosedSupportLift` from vanishing on
   $Y \setminus i(Z)$ to $\theta \in \mathrm{Ext}^{2d}_H(i_* \mathbf{1}_Z, \mu_{n,Y}^{\otimes d})$.
3. Graded additive Gysin pushforward `equivClosedGysin` satisfying $i_*(1) = \mathrm{of}_d(\xi_1)$,
   $i_*(i^*(z) \cdot x) = z \cdot i_*(x)$, $i_*(x \cdot i^*(z)) = i_*(x) \cdot z$, and
   $i_*(i^*(z)) = \mathrm{of}_d(\xi_1) \cdot z$.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Abelian
  Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
  EquivLerayHirsch EquivProjAction EquivTateRing
  PaperLib.NumberTheory.Iwasawa.SouleChernTower
  EquivClosedSupport EquivEtaleSite EquivEtaleTopos EquivOpenExtend EquivTatePullback EtaleYonedaCup
open scoped TensorProduct ZeroObject

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivClosedGysin

universe u
private abbrev Ab := AddCommGrpCat.{u}
private abbrev ETop := @equivEtaleTopology
private abbrev EBC := @equivBaseChangeFunctor
private abbrev ModSh := @EquivModSheaf
private abbrev MMod (n : ℕ) := ModuleCat.{u} (ZModULift.{u} n)
private abbrev cA := @congrArg

section AbstractExtGysin
private lemma exists_ext_lift_of_mapExact_zero {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D] {L : C ⥤ D} {R : D ⥤ C} (adj : R ⊣ L)
    [R.Additive] [L.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] {X₂ X₃ Y : C} {g : X₂ ⟶ X₃}
    {hg : adj.counit.app X₂ ≫ g = 0} (hS : (ShortComplex.mk (adj.counit.app X₂) g hg).ShortExact)
    {q : ℕ} (ξ : Ext X₂ Y q) (hpb0 : ξ.mapExactFunctor L = 0) :
    ∃ θ : Ext X₃ Y q, (Ext.mk₀ g).comp θ (zero_add q) = ξ := by
  have hSf0 : (Ext.mk₀ (ShortComplex.mk (adj.counit.app X₂) g hg).f).comp ξ (zero_add q) = 0 := by
    change (Ext.mk₀ (adj.counit.app X₂)).comp ξ (zero_add q) = 0
    have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp ξ adj.counit
    rw [Ext.comp_mapExactFunctor, hpb0, Ext.mapExactFunctor_zero, Ext.zero_comp,
      Ext.id_mapExactFunctor] at hnat; exact hnat.symm
  exact Ext.contravariant_sequence_exact₂ hS Y ξ hSf0
/-- Degree-`k` Yoneda `Ext` Gysin pushforward between symmetric monoidal abelian categories. -/
@[expose] def monoidalExtGysinDeg {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{u} C] [HasExt.{u} D] [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C]
    [MonoidalPreadditive C] (pfi : D ⥤ C) [pfi.Additive] [PreservesFiniteLimits pfi]
    [PreservesFiniteColimits pfi] {TYk TYd TYkd : C} [PreservesFiniteLimits (tensorLeft TYk)]
    [PreservesFiniteColimits (tensorLeft TYk)] {TZk : D} (uZ : 𝟙_ C ⟶ pfi.obj (𝟙_ D))
    (e : pfi.obj (𝟙_ D) ⊗ TYk ≅ pfi.obj TZk) (mY : TYk ⊗ TYd ⟶ TYkd) {k d : ℕ}
    (θ : Ext (pfi.obj (𝟙_ D)) TYd (2 * d)) :
    Ext (𝟙_ D) TZk (2 * k) →+ Ext (𝟙_ C) TYkd (2 * (k + d)) where
  toFun x := (((Ext.mk₀ uZ).comp (x.mapExactFunctor pfi) (zero_add (2 * k))).comp
      (Ext.mk₀ (e.inv ≫ (β_ (pfi.obj (𝟙_ D)) TYk).hom)) (add_zero (2 * k))).comp
    ((θ.mapExactFunctor (tensorLeft TYk)).comp (Ext.mk₀ mY) (add_zero (2 * d))) (by omega)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero, Ext.zero_comp, Ext.zero_comp]
  map_add' _ _ := by rw [Ext.mapExactFunctor_add, Ext.comp_add, Ext.add_comp, Ext.add_comp]
private lemma monoidalExtGysinDeg_zero_one {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D] [MonoidalCategory C] [MonoidalCategory D]
    [SymmetricCategory C] [MonoidalPreadditive C] (pfi : D ⥤ C) [pfi.Additive]
    [PreservesFiniteLimits pfi] [PreservesFiniteColimits pfi]
    [PreservesFiniteLimits (tensorLeft (𝟙_ C))] [PreservesFiniteColimits (tensorLeft (𝟙_ C))]
    {TYd TY0d : C} (uZ : 𝟙_ C ⟶ pfi.obj (𝟙_ D)) (e0 : pfi.obj (𝟙_ D) ⊗ 𝟙_ C ≅ pfi.obj (𝟙_ D))
    (mY0 : 𝟙_ C ⊗ TYd ⟶ TY0d) (eq0 : TY0d ⟶ TYd) {d : ℕ} (ξ₁ : Ext (𝟙_ C) TYd (2 * d))
    (θ : Ext (pfi.obj (𝟙_ D)) TYd (2 * d)) (hθ : (Ext.mk₀ uZ).comp θ (zero_add (2 * d)) = ξ₁)
    (he0 : uZ ≫ e0.inv ≫ (β_ (pfi.obj (𝟙_ D)) (𝟙_ C)).hom = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ uZ))
    (hm0 : mY0 ≫ eq0 = (λ_ TYd).hom) :
    (monoidalExtGysinDeg pfi uZ e0 mY0 (k := 0) θ (Ext.mk₀ (𝟙 (𝟙_ D)))).comp
      (Ext.mk₀ eq0) (by omega) = ξ₁ := by
  change ((((Ext.mk₀ uZ).comp ((Ext.mk₀ (𝟙 (𝟙_ D))).mapExactFunctor pfi) (zero_add 0)).comp
      (Ext.mk₀ (e0.inv ≫ (β_ (pfi.obj (𝟙_ D)) (𝟙_ C)).hom)) (add_zero 0)).comp
      ((θ.mapExactFunctor (tensorLeft (𝟙_ C))).comp (Ext.mk₀ mY0) (add_zero (2 * d)))
        (by omega)).comp (Ext.mk₀ eq0) (by omega) = ξ₁
  rw [Ext.mapExactFunctor_mk₀, pfi.map_id, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀, he0,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc (Ext.mk₀ (ρ_ (𝟙_ C)).inv) (Ext.mk₀ (𝟙_ C ◁ uZ)) _
      (zero_add 0) (zero_add (2 * d)) (by omega),
    ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (𝟙_ C ◁ uZ))
      (θ.mapExactFunctor (tensorLeft (𝟙_ C))) _ (zero_add (2 * d)),
    show (Ext.mk₀ (𝟙_ C ◁ uZ)).comp (θ.mapExactFunctor (tensorLeft (𝟙_ C))) (zero_add (2 * d)) =
      ((Ext.mk₀ uZ).comp θ (zero_add (2 * d))).mapExactFunctor (tensorLeft (𝟙_ C)) by
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]; rfl,
    hθ, Ext.comp_assoc (Ext.mk₀ (ρ_ (𝟙_ C)).inv) _ (Ext.mk₀ eq0) (by omega)
      (add_zero (2 * d)) (zero_add (2 * d)),
    Ext.comp_assoc_of_third_deg_zero (ξ₁.mapExactFunctor (tensorLeft (𝟙_ C)))
      (Ext.mk₀ mY0) (Ext.mk₀ eq0) (add_zero (2 * d)), Ext.mk₀_comp_mk₀, hm0]
  have hnat : (ξ₁.mapExactFunctor (tensorLeft (𝟙_ C))).comp (Ext.mk₀ (λ_ TYd).hom)
      (add_zero (2 * d)) = (Ext.mk₀ (λ_ (𝟙_ C)).hom).comp ξ₁ (zero_add (2 * d)) := by
    have h0 := Ext.mapExactFunctor_comp_mk₀_natTransApp ξ₁ (MonoidalCategory.leftUnitorNatIso C).hom
    rw [Ext.id_mapExactFunctor] at h0; exact h0
  rw [hnat, ← Ext.comp_assoc (Ext.mk₀ (ρ_ (𝟙_ C)).inv) (Ext.mk₀ (λ_ (𝟙_ C)).hom) ξ₁
      (zero_add 0) (zero_add (2 * d)) (zero_add (2 * d)), Ext.mk₀_comp_mk₀,
    MonoidalCategory.unitors_equal, Iso.inv_hom_id, Ext.mk₀_id_comp]
private lemma monoidalExtGysinDeg_pullback_mul {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D] [MonoidalCategory C] [MonoidalCategory D]
    [SymmetricCategory C] [MonoidalPreadditive C] [MonoidalPreadditive D]
    (pbi : C ⥤ D) (pfi : D ⥤ C) (adj : pbi ⊣ pfi) [pbi.Additive] [pbi.OplaxMonoidal] [IsIso (η pbi)]
    [PreservesFiniteLimits pbi] [PreservesFiniteColimits pbi] [pfi.Additive]
    [PreservesFiniteLimits pfi] [PreservesFiniteColimits pfi]
    {TYb TYa TYba TYd TYad TYbad : C} {TZb TZa TZba : D}
    [hLb : PreservesFiniteLimits (tensorLeft TYb)] [hCb : PreservesFiniteColimits (tensorLeft TYb)]
    [hLa : PreservesFiniteLimits (tensorLeft TYa)] [hCa : PreservesFiniteColimits (tensorLeft TYa)]
    [hLba : PreservesFiniteLimits (tensorLeft TYba)]
    [hCba : PreservesFiniteColimits (tensorLeft TYba)]
    [hLZb : PreservesFiniteLimits (tensorLeft TZb)]
    [hCZb : PreservesFiniteColimits (tensorLeft TZb)]
    (uZ : 𝟙_ C ⟶ pfi.obj (𝟙_ D)) (τb : pbi.obj TYb ⟶ TZb)
    (ea : pfi.obj (𝟙_ D) ⊗ TYa ≅ pfi.obj TZa) (eba : pfi.obj (𝟙_ D) ⊗ TYba ≅ pfi.obj TZba)
    (mYba : TYb ⊗ TYa ⟶ TYba) (mYad : TYa ⊗ TYd ⟶ TYad) (mYbad : TYba ⊗ TYd ⟶ TYbad)
    (mYb_ad : TYb ⊗ TYad ⟶ TYbad) (mZba : TZb ⊗ TZa ⟶ TZba)
    (Φ : pfi ⋙ tensorLeft TYb ≅ tensorLeft TZb ⋙ pfi)
    (huZ : uZ ≫ pfi.map (inv (η pbi)) = adj.unit.app (𝟙_ C))
    (hΦ1 : (ρ_ TYb).inv ≫ (TYb ◁ uZ) ≫ Φ.hom.app (𝟙_ D) =
      adj.unit.app TYb ≫ pfi.map τb ≫ pfi.map (ρ_ TZb).inv)
    (hΦa : Φ.hom.app TZa ≫ pfi.map mZba ≫ eba.inv ≫ (β_ (pfi.obj (𝟙_ D)) TYba).hom =
      (TYb ◁ (ea.inv ≫ (β_ (pfi.obj (𝟙_ D)) TYa).hom)) ≫ (α_ TYb TYa (pfi.obj (𝟙_ D))).inv ≫
        (mYba ▷ pfi.obj (𝟙_ D)))
    (hass : (mYba ▷ TYd) ≫ mYbad = (α_ TYb TYa TYd).hom ≫ (TYb ◁ mYad) ≫ mYb_ad)
    {b a d : ℕ} (θ : Ext (pfi.obj (𝟙_ D)) TYd (2 * d))
    (z : Ext (𝟙_ C) TYb (2 * b)) (x : Ext (𝟙_ D) TZa (2 * a)) :
    monoidalExtGysinDeg pfi uZ eba mYbad (k := b + a) θ
      (((((Ext.mk₀ (inv (η pbi))).comp (z.mapExactFunctor pbi) (zero_add (2 * b))).comp
          (Ext.mk₀ τb) (add_zero (2 * b))).comp
        ((Ext.mk₀ (ρ_ TZb).inv).comp (x.mapExactFunctor (tensorLeft TZb)) (zero_add (2 * a)))
          (by omega)).comp (Ext.mk₀ mZba) (add_zero (2 * (b + a)))) =
    (z.comp ((Ext.mk₀ (ρ_ TYb).inv).comp
        ((monoidalExtGysinDeg pfi uZ ea mYad (k := a) θ x).mapExactFunctor (tensorLeft TYb))
          (zero_add (2 * (a + d)))) (by omega)).comp
      (Ext.mk₀ mYb_ad) (add_zero (2 * (b + a + d))) := by
  let ΛZ := pfi.obj (𝟙_ D)
  have hzb : (Ext.mk₀ uZ).comp ((((Ext.mk₀ (inv (η pbi))).comp (z.mapExactFunctor pbi)
        (zero_add (2 * b))).comp (Ext.mk₀ τb) (add_zero (2 * b))).mapExactFunctor pfi)
      (zero_add (2 * b)) = z.comp (Ext.mk₀ (adj.unit.app TYb ≫ pfi.map τb)) (add_zero (2 * b)) := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ uZ) _
        (Ext.mk₀ (pfi.map τb)) (zero_add (2 * b)),
      ← Ext.comp_assoc (Ext.mk₀ uZ) (Ext.mk₀ (pfi.map (inv (η pbi)))) _ (zero_add 0)
        (zero_add (2 * b)) (zero_add (2 * b)), Ext.mk₀_comp_mk₀, huZ,
      ← Ext.comp_mapExactFunctor z pbi pfi, ← Ext.mapExactFunctor_comp_mk₀_natTransApp z adj.unit,
      Ext.id_mapExactFunctor, Ext.comp_assoc_of_third_deg_zero z (Ext.mk₀ (adj.unit.app TYb))
        (Ext.mk₀ (pfi.map τb)) (add_zero (2 * b)), Ext.mk₀_comp_mk₀]
  have hnatx : ((x.mapExactFunctor pfi).mapExactFunctor (tensorLeft TYb)).comp
      (Ext.mk₀ (Φ.hom.app TZa)) (add_zero (2 * a)) = (Ext.mk₀ (Φ.hom.app (𝟙_ D))).comp
        ((x.mapExactFunctor (tensorLeft TZb)).mapExactFunctor pfi) (zero_add (2 * a)) := by
    simpa only [Ext.comp_mapExactFunctor] using Ext.mapExactFunctor_comp_mk₀_natTransApp x Φ.hom
  have hLHS1 : (Ext.mk₀ uZ).comp ((((((Ext.mk₀ (inv (η pbi))).comp (z.mapExactFunctor pbi)
        (zero_add (2 * b))).comp (Ext.mk₀ τb) (add_zero (2 * b))).comp
        ((Ext.mk₀ (ρ_ TZb).inv).comp (x.mapExactFunctor (tensorLeft TZb)) (zero_add (2 * a)))
          (by omega)).comp (Ext.mk₀ mZba) (add_zero (2 * (b + a)))).mapExactFunctor pfi)
      (zero_add (2 * (b + a))) =
      (z.comp (Ext.mk₀ (ρ_ TYb).inv) (add_zero (2 * b))).comp
        (((Ext.mk₀ (TYb ◁ uZ)).comp ((x.mapExactFunctor pfi).mapExactFunctor (tensorLeft TYb))
          (zero_add (2 * a))).comp (Ext.mk₀ (Φ.hom.app TZa ≫ pfi.map mZba)) (add_zero (2 * a)))
        (by omega) := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ uZ) _ (Ext.mk₀ (pfi.map mZba))
        (zero_add (2 * (b + a))),
      ← Ext.comp_assoc (Ext.mk₀ uZ) _ _ (zero_add (2 * b)) (by omega) (by omega),
      hzb, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_second_deg_zero z (Ext.mk₀ (adj.unit.app TYb ≫ pfi.map τb)) _ (by omega),
      ← Ext.comp_assoc (Ext.mk₀ (adj.unit.app TYb ≫ pfi.map τb)) (Ext.mk₀ (pfi.map (ρ_ TZb).inv)) _
        (zero_add 0) (zero_add (2 * a)) (zero_add (2 * a)),
      Ext.mk₀_comp_mk₀, assoc, ← hΦ1, ← Ext.mk₀_comp_mk₀ (ρ_ TYb).inv,
      ← Ext.mk₀_comp_mk₀ (TYb ◁ uZ) (Φ.hom.app (𝟙_ D)),
      Ext.comp_assoc (Ext.mk₀ (ρ_ TYb).inv) _ _ (zero_add 0) (zero_add (2 * a)) (zero_add (2 * a)),
      Ext.comp_assoc (Ext.mk₀ (TYb ◁ uZ)) (Ext.mk₀ (Φ.hom.app (𝟙_ D))) _ (zero_add 0)
        (zero_add (2 * a)) (zero_add (2 * a)),
      ← hnatx, ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (TYb ◁ uZ)) _
        (Ext.mk₀ (Φ.hom.app TZa)) (zero_add (2 * a)),
      ← Ext.comp_assoc_of_second_deg_zero z (Ext.mk₀ (ρ_ TYb).inv) _ (by omega),
      Ext.comp_assoc (z.comp (Ext.mk₀ (ρ_ TYb).inv) (add_zero (2 * b))) _ (Ext.mk₀ (pfi.map mZba))
        (by omega : 2 * b + 2 * a = 2 * (b + a)) (add_zero (2 * a))
        (by omega : 2 * b + 2 * a = 2 * (b + a)),
      Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (Φ.hom.app TZa)) (Ext.mk₀ (pfi.map mZba))
        (add_zero (2 * a)), Ext.mk₀_comp_mk₀]
  have hθ_nat : (Ext.mk₀ ((α_ TYb TYa ΛZ).inv ≫ (mYba ▷ ΛZ))).comp
      ((θ.mapExactFunctor (tensorLeft TYba)).comp (Ext.mk₀ mYbad) (add_zero (2 * d)))
      (zero_add (2 * d)) =
      (((θ.mapExactFunctor (tensorLeft TYa)).comp (Ext.mk₀ mYad) (add_zero (2 * d))).mapExactFunctor
        (tensorLeft TYb)).comp (Ext.mk₀ mYb_ad) (add_zero (2 * d)) := by
    let αNat : tensorLeft TYa ⋙ tensorLeft TYb ≅ tensorLeft (TYb ⊗ TYa) :=
      NatIso.ofComponents (fun X ↦ (α_ TYb TYa X).symm) (associator_inv_naturality_right TYb TYa)
    let μNat : tensorLeft (TYb ⊗ TYa) ⟶ tensorLeft TYba :=
      { app X := mYba ▷ X, naturality _ _ _ := whisker_exchange _ _ }
    have hnat1 := Ext.mapExactFunctor_comp_mk₀_natTransApp θ (αNat.hom ≫ μNat)
    rw [Ext.comp_mapExactFunctor] at hnat1
    dsimp only [NatTrans.comp_app, αNat, μNat, NatIso.ofComponents_hom_app, Iso.symm_hom] at hnat1
    rw [← Ext.comp_assoc_of_third_deg_zero _ (θ.mapExactFunctor (tensorLeft TYba))
        (Ext.mk₀ mYbad) (zero_add (2 * d)), ← hnat1,
      Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ ((α_ TYb TYa TYd).inv ≫ (mYba ▷ TYd)))
        (Ext.mk₀ mYbad) (add_zero (2 * d)), Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ ((tensorLeft TYb).map mYad)) (Ext.mk₀ mYb_ad)
        (add_zero (2 * d)), Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 2; apply (cancel_epi (α_ TYb TYa TYd).hom).mp; rw [assoc, Iso.hom_inv_id_assoc, hass]; rfl
  change ((((Ext.mk₀ uZ).comp _ (zero_add (2 * (b + a)))).comp
      (Ext.mk₀ (eba.inv ≫ (β_ ΛZ TYba).hom)) (add_zero (2 * (b + a)))).comp
      ((θ.mapExactFunctor (tensorLeft TYba)).comp (Ext.mk₀ mYbad) (add_zero (2 * d))) (by omega)) =
    (z.comp ((Ext.mk₀ (ρ_ TYb).inv).comp (((((Ext.mk₀ uZ).comp (x.mapExactFunctor pfi)
        (zero_add (2 * a))).comp (Ext.mk₀ (ea.inv ≫ (β_ ΛZ TYa).hom)) (add_zero (2 * a))).comp
        ((θ.mapExactFunctor (tensorLeft TYa)).comp (Ext.mk₀ mYad) (add_zero (2 * d)))
          (by omega)).mapExactFunctor (tensorLeft TYb)) (zero_add (2 * (a + d)))) (by omega)).comp
      (Ext.mk₀ mYb_ad) (add_zero (2 * (b + a + d)))
  rw [hLHS1, Ext.comp_assoc (z.comp (Ext.mk₀ (ρ_ TYb).inv) (add_zero (2 * b))) _
      (Ext.mk₀ (eba.inv ≫ (β_ ΛZ TYba).hom)) (by omega) (add_zero (2 * a)) (by omega),
    Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (Φ.hom.app TZa ≫ pfi.map mZba))
      (Ext.mk₀ (eba.inv ≫ (β_ ΛZ TYba).hom)) (add_zero (2 * a)), Ext.mk₀_comp_mk₀, assoc, hΦa,
    Ext.comp_assoc (z.comp (Ext.mk₀ (ρ_ TYb).inv) (add_zero (2 * b))) _ _
      (by omega : 2 * b + 2 * a = 2 * (b + a)) (by omega : 2 * a + 2 * d = 2 * (a + d)) (by omega),
    ← Ext.mk₀_comp_mk₀ (TYb ◁ (ea.inv ≫ (β_ ΛZ TYa).hom)) _,
    ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (TYb ◁ (ea.inv ≫ (β_ ΛZ TYa).hom)))
      (Ext.mk₀ ((α_ TYb TYa ΛZ).inv ≫ (mYba ▷ ΛZ))) (add_zero (2 * a)),
    Ext.comp_assoc _ (Ext.mk₀ ((α_ TYb TYa ΛZ).inv ≫ (mYba ▷ ΛZ))) _
      (add_zero (2 * a)) (zero_add (2 * d)) (by omega : 2 * a + 2 * d = 2 * (a + d)),
    hθ_nat, ← Ext.comp_assoc_of_third_deg_zero _ _ (Ext.mk₀ mYb_ad) (by omega),
    ← Ext.comp_assoc_of_third_deg_zero (z.comp (Ext.mk₀ (ρ_ TYb).inv) (add_zero (2 * b))) _
      (Ext.mk₀ mYb_ad) (by omega),
    ← Ext.comp_assoc_of_second_deg_zero z (Ext.mk₀ (ρ_ TYb).inv) _ (by omega),
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]; rfl

end AbstractExtGysin
section GeneralClosedGysin
variable {H : Type u} [Group H] {Z Y : Scheme.{u}} {ρZ : H →* Aut Z} {ρY : H →* Aut Y}
private lemma eqToHom_tt_succ {X : Scheme.{u}} {ρ : H →* Aut X} (n : ℕ) {p q : ℕ}
    (h : p = q) (h' : p + 1 = q + 1) :
    eqToHom (cA (tateTwistEquivSheaf H X ρ n) h') =
      (eqToHom (cA (tateTwistEquivSheaf H X ρ n) h) ▷ muModEquivSheaf H X ρ n) := by
  subst h; simp
private lemma ttMul_zero_left {X : Scheme.{u}} {ρ : H →* Aut X} (n : ℕ) :
    ∀ b : ℕ, (tateTwistEquivMulIso H X ρ n 0 b).hom ≫
        eqToHom (cA (tateTwistEquivSheaf H X ρ n) (zero_add b)) =
      (λ_ (tateTwistEquivSheaf H X ρ n b)).hom
  | 0 => by simp [tateTwistEquivMulIso, MonoidalCategory.unitors_equal]
  | b + 1 => by
      have ih := ttMul_zero_left (X := X) (ρ := ρ) n b
      change ((α_ _ _ _).inv ≫ ((tateTwistEquivMulIso H X ρ n 0 b).hom ▷ _)) ≫
          eqToHom (cA (tateTwistEquivSheaf H X ρ n) (zero_add (b + 1))) = _
      rw [eqToHom_tt_succ n (zero_add b) (zero_add (b + 1)), assoc, ← comp_whiskerRight, ih]; simp
private lemma ttMul_assoc {X : Scheme.{u}} {ρ : H →* Aut X} (n a b : ℕ) :
    ∀ c : ℕ, ((tateTwistEquivMulIso H X ρ n a b).hom ▷ tateTwistEquivSheaf H X ρ n c) ≫
        (tateTwistEquivMulIso H X ρ n (a + b) c).hom ≫
        eqToHom (cA (tateTwistEquivSheaf H X ρ n) (Nat.add_assoc a b c)) =
      (α_ _ _ _).hom ≫ (tateTwistEquivSheaf H X ρ n a ◁ (tateTwistEquivMulIso H X ρ n b c).hom) ≫
        (tateTwistEquivMulIso H X ρ n a (b + c)).hom
  | 0 => by
      change ((tateTwistEquivMulIso H X ρ n a b).hom ▷ 𝟙_ _) ≫ (ρ_ _).hom ≫ 𝟙 _ =
        (α_ _ _ _).hom ≫ (_ ◁ (ρ_ _).hom) ≫ (tateTwistEquivMulIso H X ρ n a b).hom
      rw [comp_id, rightUnitor_naturality, rightUnitor_tensor_hom, assoc]
  | c + 1 => by
      have ih := ttMul_assoc (X := X) (ρ := ρ) n a b c
      let T := tateTwistEquivSheaf H X ρ n; let m := tateTwistEquivMulIso H X ρ n
      let μ1 := muModEquivSheaf H X ρ n
      change ((m a b).hom ▷ (T c ⊗ μ1)) ≫ ((α_ _ _ _).inv ≫ ((m (a + b) c).hom ▷ μ1)) ≫
          eqToHom (cA T (Nat.add_assoc a b (c + 1))) = (α_ _ _ _).hom ≫
          (T a ◁ ((α_ _ _ _).inv ≫ ((m b c).hom ▷ μ1))) ≫ (α_ _ _ _).inv ≫ ((m a (b + c)).hom ▷ μ1)
      rw [eqToHom_tt_succ n (Nat.add_assoc a b c) (Nat.add_assoc a b (c + 1)), assoc,
        ← comp_whiskerRight, associator_inv_naturality_left_assoc, ← comp_whiskerRight, ih,
        comp_whiskerRight, comp_whiskerRight, whiskerLeft_comp_assoc,
        associator_inv_naturality_middle_assoc, ← assoc (α_ _ _ _).inv,
        show (α_ (T a ⊗ T b) (T c) μ1).inv ≫ ((α_ (T a) (T b) (T c)).hom ▷ μ1) =
          (α_ (T a) (T b) (T c ⊗ μ1)).hom ≫ (T a ◁ (α_ (T b) (T c) μ1).inv) ≫
          (α_ (T a) (T b ⊗ T c) μ1).inv by
        apply (cancel_mono (α_ _ _ _).hom).mp; rw [assoc, assoc, assoc, Iso.inv_hom_id, comp_id]
        apply (cancel_epi (α_ _ _ _).hom).mp; simp]; simp only [assoc]; rfl
private lemma reflectsIsomorphisms_equivModToAb (X : Scheme.{u}) (ρ : H →* Aut X) (n : ℕ) :
    (equivModToAbFunctor H X ρ n).ReflectsIsomorphisms where
  reflects {F G} α _ := isIso_of_forall_equivStalk H X ρ (ZModULift.{u} n) α fun x ↦ by
    let Φ := equivGeomPoint H X ρ x; let U := forget₂ (MMod.{u} n) Ab.{u}
    let e := Φ.presheafFiberCompIso U
    have hF : IsIso (e.inv.app F.obj) := ⟨⟨e.hom.app F.obj, e.inv_hom_id_app _, e.hom_inv_id_app _⟩⟩
    have hG : IsIso (e.inv.app G.obj) := ⟨⟨e.hom.app G.obj, e.inv_hom_id_app _, e.hom_inv_id_app _⟩⟩
    have hΦ : IsIso (Φ.sheafFiber.map ((equivModToAbFunctor H X ρ n).map α)) :=
      Functor.map_isIso Φ.sheafFiber _
    have hL : IsIso (U.map ((equivStalk H X ρ (ZModULift.{u} n) x).map α) ≫ e.inv.app G.obj) :=
      (e.inv.naturality α.hom).symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hF hΦ
    have : IsIso (U.map ((equivStalk H X ρ (ZModULift.{u} n) x).map α)) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _ _ (e.inv.app G.obj) hG hL
    exact isIso_of_reflects_iso _ U
variable (i : Z ⟶ Y) [IsClosedImmersion i] (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom)
omit [IsClosedImmersion i] in
private abbrev pbMod (n : ℕ) := (EBC i hi).sheafPullback (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)
omit [IsClosedImmersion i] in
private abbrev pfMod (n : ℕ) :=
  (EBC i hi).sheafPushforwardContinuous (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)
omit [IsClosedImmersion i] in
private abbrev adjMod (n : ℕ) :=
  (EBC i hi).sheafAdjunctionContinuous (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)

/-- For any equivariant closed immersion `i : Z ⟶ Y`, the counit `i^* i_* N ⟶ N` is an iso. -/
theorem isIso_equivClosedPushforward_counit (n : ℕ) (N : EquivModSheaf H Z ρZ (ZModULift.{u} n)) :
    IsIso (((equivBaseChangeFunctor i hi).sheafAdjunctionContinuous
      (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H Y ρY)
      (equivEtaleTopology H Z ρZ)).counit.app N) := by
  let pbi := pbMod i hi n; let pfi := pfMod i hi n; let adji := adjMod i hi n
  have hunit : IsIso (adji.unit.app (pfi.obj N)) :=
    isIso_of_forall_equivStalk H Y ρY (ZModULift.{u} n) _ fun y ↦ by
      by_cases hy : y ∈ Set.range i
      · exact isIso_equivStalk_closedPushforward_unit_of_mem i hi n (pfi.obj N) y hy
      · exact ⟨0, (isZero_equivStalk_closedPushforward_of_notMem i hi n N y hy).eq_of_src _ _,
          (isZero_equivStalk_closedPushforward_of_notMem i hi n (pbi.obj (pfi.obj N)) y
            hy).eq_of_src _ _⟩
  have hpf : IsIso (pfi.map (adji.counit.app N)) := by
    have : IsIso (adji.unit.app (pfi.obj N) ≫ pfi.map (adji.counit.app N)) := by
      rw [adji.right_triangle_components N]; exact IsIso.id _
    exact IsIso.of_isIso_comp_left (adji.unit.app (pfi.obj N)) _
  let GZ := equivModToAbFunctor H Z ρZ n ⋙ equivSheafForget H Z ρZ Ab.{u}
  let GY := equivModToAbFunctor H Y ρY n ⋙ equivSheafForget H Y ρY Ab.{u}
  let ePF := equivModPushforwardCompForgetAbIso i hi n
  have hpfAb : IsIso ((i.smallEtalePushforward Ab.{u}).map (GZ.map (adji.counit.app N))) := by
    have : IsIso (GY.map (pfi.map (adji.counit.app N))) := Functor.map_isIso GY _
    have hnat : GY.map (pfi.map (adji.counit.app N)) ≫ ePF.hom.app N =
        ePF.hom.app (pbi.obj (pfi.obj N)) ≫
          (i.smallEtalePushforward Ab.{u}).map (GZ.map (adji.counit.app N)) :=
      ePF.hom.naturality (adji.counit.app N)
    have : IsIso (ePF.hom.app (pbi.obj (pfi.obj N)) ≫
        (i.smallEtalePushforward Ab.{u}).map (GZ.map (adji.counit.app N))) :=
      hnat ▸ IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left (ePF.hom.app (pbi.obj (pfi.obj N))) _
  have hpbpfAb : IsIso ((i.smallEtalePullback Ab.{u}).map
      ((i.smallEtalePushforward Ab.{u}).map (GZ.map (adji.counit.app N)))) := Functor.map_isIso _ _
  have hGZ : IsIso (GZ.map (adji.counit.app N)) := by
    have hnat : (i.smallEtalePullback Ab.{u}).map
        ((i.smallEtalePushforward Ab.{u}).map (GZ.map (adji.counit.app N))) ≫
        (i.smallEtaleAdjunction Ab.{u}).counit.app (GZ.obj N) =
        (i.smallEtaleAdjunction Ab.{u}).counit.app (GZ.obj (pbi.obj (pfi.obj N))) ≫
          GZ.map (adji.counit.app N) :=
      (i.smallEtaleAdjunction Ab.{u}).counit.naturality (GZ.map (adji.counit.app N))
    have : IsIso ((i.smallEtaleAdjunction Ab.{u}).counit.app (GZ.obj (pbi.obj (pfi.obj N))) ≫
        GZ.map (adji.counit.app N)) := hnat ▸ IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left
      ((i.smallEtaleAdjunction Ab.{u}).counit.app (GZ.obj (pbi.obj (pfi.obj N)))) _
  have := reflectsIsomorphisms_equivModToAb Z ρZ n
  have : IsIso ((equivModToAbFunctor H Z ρZ n).map (adji.counit.app N)) :=
    @isIso_of_reflects_iso _ _ _ _ _ _ _ (equivSheafForget H Z ρZ Ab.{u}) hGZ inferInstance
  exact isIso_of_reflects_iso (adji.counit.app N) (equivModToAbFunctor H Z ρZ n)
omit [IsClosedImmersion i] in
/-- General closed projection morphism `M ⊗ i_* N ⟶ i_* (i^* M ⊗ N)` on `EquivModSheaf`. -/
@[expose] def equivClosedProjFormLeftHom (n : ℕ) (M : EquivModSheaf H Y ρY (ZModULift.{u} n))
    (N : EquivModSheaf H Z ρZ (ZModULift.{u} n)) :
    M ⊗ ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj N ⟶
    ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj
      (((equivBaseChangeFunctor i hi).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj M ⊗ N) :=
  (((equivBaseChangeFunctor i hi).sheafAdjunctionContinuous (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).unit.app M ▷
    ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj N) ≫
    μ ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ))
      (((equivBaseChangeFunctor i hi).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj M) N
/-- For any equivariant closed immersion `i : Z ⟶ Y`, `equivClosedProjFormLeftHom` is an iso. -/
theorem isIso_equivClosedProjFormLeftHom (n : ℕ) (M : EquivModSheaf H Y ρY (ZModULift.{u} n))
    (N : EquivModSheaf H Z ρZ (ZModULift.{u} n)) :
    IsIso (equivClosedProjFormLeftHom i hi n M N) := by
  let pbi := pbMod i hi n; let pfi := pfMod i hi n; let adji := adjMod i hi n
  have hu : IsIso (adji.unit.app (M ⊗ pfi.obj N)) :=
    isIso_of_forall_equivStalk H Y ρY (ZModULift.{u} n) _ fun y ↦ by
      let S := equivStalk H Y ρY (ZModULift.{u} n) y
      by_cases hy : y ∈ Set.range i
      · exact isIso_equivStalk_closedPushforward_unit_of_mem i hi n (M ⊗ pfi.obj N) y hy
      · exact ⟨0, (((tensorLeft (S.obj M)).map_isZero
            (isZero_equivStalk_closedPushforward_of_notMem i hi n N y hy)).of_iso
            (μIso S M (pfi.obj N)).symm).eq_of_src _ _,
          (isZero_equivStalk_closedPushforward_of_notMem i hi n (pbi.obj (M ⊗ pfi.obj N)) y
            hy).eq_of_src _ _⟩
  have := isIso_δ_equivBaseChange_sheafPullback_mod i hi (ZModULift.{u} n) M (pfi.obj N)
  have := isIso_equivClosedPushforward_counit i hi n N
  have heq : (adji.unit.app (M ⊗ pfi.obj N) ≫ pfi.map (δ pbi M (pfi.obj N))) ≫
      pfi.map (pbi.obj M ◁ adji.counit.app N) = equivClosedProjFormLeftHom i hi n M N := by
    have hdu : adji.unit.app (M ⊗ pfi.obj N) ≫ pfi.map (δ pbi M (pfi.obj N)) =
        (adji.unit.app M ⊗ₘ adji.unit.app (pfi.obj N)) ≫ μ pfi (pbi.obj M) (pbi.obj (pfi.obj N)) :=
      by simpa only [Functor.comp_obj] using
        Adjunction.unit_app_tensor_comp_map_δ (adj := adji) M (pfi.obj N)
    have hμr : μ pfi (pbi.obj M) (pbi.obj (pfi.obj N)) ≫ pfi.map (pbi.obj M ◁ adji.counit.app N) =
        (pfi.obj (pbi.obj M) ◁ pfi.map (adji.counit.app N)) ≫ μ pfi (pbi.obj M) N := by
      simpa only [Functor.comp_obj, Functor.id_obj] using
        (μ_natural_right pfi (pbi.obj M) (adji.counit.app N)).symm
    have hid : adji.unit.app M ≫ 𝟙 (pfi.obj (pbi.obj M)) = adji.unit.app M := comp_id _
    rw [hdu, assoc, hμr, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hid,
      adji.right_triangle_components N]
    exact cA (· ≫ μ pfi (pbi.obj M) N) (tensorHom_id (adji.unit.app M) (pfi.obj N))
  rw [← heq]; infer_instance
/-- **General Equivariant Closed Projection Formula**: `M ⊗ i_* N ≅ i_* (i^* M ⊗ N)`. -/
@[expose] def equivClosedProjFormLeftIso (n : ℕ) (M : EquivModSheaf H Y ρY (ZModULift.{u} n))
    (N : EquivModSheaf H Z ρZ (ZModULift.{u} n)) :
    M ⊗ ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj N ≅
    ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj
      (((equivBaseChangeFunctor i hi).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj M ⊗ N) :=
  have := isIso_equivClosedProjFormLeftHom i hi n M N
  asIso (equivClosedProjFormLeftHom i hi n M N)
/-- Underlying morphism of `equivClosedProjFormLeftIso` is `equivClosedProjFormLeftHom`. -/
@[simp] theorem equivClosedProjFormLeftIso_hom (n : ℕ) (M : EquivModSheaf H Y ρY (ZModULift.{u} n))
    (N : EquivModSheaf H Z ρZ (ZModULift.{u} n)) :
    (equivClosedProjFormLeftIso i hi n M N).hom = equivClosedProjFormLeftHom i hi n M N := rfl
/-- **Equivariant Local-Cohomology Support Lift**: a class vanishing on `Y \setminus i(Z)`
lifts to `Ext^{2d}_H(i_* 𝟙_Z, μ_n^{⊗ d})`. -/
theorem exists_equivClosedSupportLift (n d : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (ξ₁ : EquivTateCohom H Y ρY n (2 * d) d)
    (hvan : equivTatePullbackHom (equivOpenComplIncl i) (equivOpenComplIncl_equivariant i hi)
      n (2 * d) d ξ₁ = 0) :
    ∃ θ : Ext (equivClosedUnitSheaf i hi n) (tateTwistEquivSheaf H Y ρY n d) (2 * d),
      (Ext.mk₀ (equivClosedUnitHom i hi n)).comp θ (zero_add (2 * d)) = ξ₁ := by
  let j := equivOpenComplIncl i; let hj := equivOpenComplIncl_equivariant i hi
  have hnj : IsUnit (n : Γ(equivOpenComplScheme i, ⊤)) := by
    simpa only [map_natCast] using hnY.map j.appTop.hom
  exact exists_ext_lift_of_mapExact_zero (equivExtendByZeroAdj j hj (ZModULift.{u} n))
    (shortExact_equivOpenClosedUnitShortComplex i hi n) ξ₁
    (mapExactFunctor_eq_zero_of_equivTatePullbackHom_eq_zero j hj n (2 * d) d hnY hnj ξ₁ hvan)
/-- Canonical Tate-twist closed projection isomorphism `Λ_Z ⊗ μ_{n,Y}^{⊗ k} ≅ i_* μ_{n,Z}^{⊗ k}`. -/
@[expose] def equivClosedTateProjIso (n : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (hnZ : IsUnit (n : Γ(Z, ⊤))) (k : ℕ) :
    equivClosedUnitSheaf i hi n ⊗ tateTwistEquivSheaf H Y ρY n k ≅
      ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj
        (tateTwistEquivSheaf H Z ρZ n k) :=
  have := isIso_tateTwistPullbackHom i hi n hnY hnZ k
  equivClosedProjFormIso i hi n (tateTwistEquivSheaf H Y ρY n k) ≪≫
    ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).mapIso
      (asIso (tateTwistPullbackHom i hi n k))
/-- Degree-`k` equivariant closed-immersion Gysin pushforward shifting degree by `+d`. -/
@[expose] def equivClosedGysinDeg (n d : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (hnZ : IsUnit (n : Γ(Z, ⊤)))
    (θ : Ext (equivClosedUnitSheaf i hi n) (tateTwistEquivSheaf H Y ρY n d) (2 * d)) (k : ℕ) :
    EquivTateCohom H Z ρZ n (2 * k) k →+ EquivTateCohom H Y ρY n (2 * (k + d)) (k + d) :=
  have hfe := exact_tensorLeft_of_isEquivStalkwiseFlat (ZModULift.{u} n)
    (isEquivStalkwiseFlat_tateTwistEquivSheaf H Y ρY n hnY k)
  have := hfe.1; have := hfe.2
  monoidalExtGysinDeg ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous
      (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ))
    (equivClosedUnitHom i hi n) (equivClosedTateProjIso i hi n hnY hnZ k)
    (tateTwistEquivMulIso H Y ρY n k d).hom θ
/-- Graded additive equivariant closed-immersion Gysin pushforward shifting degree by `+d`. -/
@[expose] def equivClosedGysin (n d : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (hnZ : IsUnit (n : Γ(Z, ⊤)))
    (θ : Ext (equivClosedUnitSheaf i hi n) (tateTwistEquivSheaf H Y ρY n d) (2 * d)) :
    EquivEvenTateRing H Z ρZ n hnZ →+ EquivEvenTateRing H Y ρY n hnY :=
  DirectSum.toAddMonoid fun k ↦
    (equivEvenTateOf H Y ρY n hnY (k + d)).comp (equivClosedGysinDeg i hi n d hnY hnZ θ k)
/-- Homogeneous degree-`k` action of `equivClosedGysin`: shifts degree `k` to `k + d`. -/
@[simp] theorem equivClosedGysin_of (n d : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (hnZ : IsUnit (n : Γ(Z, ⊤)))
    (θ : Ext (equivClosedUnitSheaf i hi n) (tateTwistEquivSheaf H Y ρY n d) (2 * d))
    (k : ℕ) (x : EquivEvenTateComp H Z ρZ n hnZ k) :
    equivClosedGysin i hi n d hnY hnZ θ (equivEvenTateOf H Z ρZ n hnZ k x) =
      equivEvenTateOf H Y ρY n hnY (k + d) (equivClosedGysinDeg i hi n d hnY hnZ θ k x) :=
  DirectSum.toAddMonoid_of _ k x
omit [IsClosedImmersion i] in
private lemma muModPullbackHom_eq_equiv (n : ℕ) :
    muModPullbackHom i hi n = muModEquivPullbackHom i hi n := by
  let adji := adjMod i hi n; refine (adji.homEquiv _ _).injective ?_
  change adji.homEquiv _ _ ((adji.homEquiv _ _).symm (muModPushforward i hi n)) =
    adji.homEquiv _ _ ((adji.homEquiv _ _).symm (muModEquivPushforward i hi n))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ ↦ rfl
omit [IsClosedImmersion i] in
private lemma tateTwistTransition_eq_pullbackHom (n : ℕ) :
    ∀ k : ℕ, tateTwistTransition (pbMod i hi n) (muModPullbackHom i hi n) k =
      tateTwistPullbackHom i hi n k
  | 0 => rfl
  | k + 1 => by
      rw [tateTwistTransition, tateTwistPullbackHom,
        tateTwistTransition_eq_pullbackHom n k, muModPullbackHom_eq_equiv i hi n]
omit [IsClosedImmersion i] in
private lemma tateTwistPullbackHom_mul (n a : ℕ) :
    ∀ b : ℕ, (pbMod i hi n).map (tateTwistEquivMulIso H Y ρY n a b).hom ≫
        tateTwistPullbackHom i hi n (a + b) = δ (pbMod i hi n)
        (tateTwistEquivSheaf H Y ρY n a) (tateTwistEquivSheaf H Y ρY n b) ≫
      (tateTwistPullbackHom i hi n a ⊗ₘ tateTwistPullbackHom i hi n b) ≫
      (tateTwistEquivMulIso H Z ρZ n a b).hom
  | 0 => by
      let pbi := pbMod i hi n
      change pbi.map (ρ_ _).hom ≫ tateTwistPullbackHom i hi n a =
        δ pbi _ (𝟙_ _) ≫ (tateTwistPullbackHom i hi n a ⊗ₘ η pbi) ≫ (ρ_ _).hom
      have hru : δ pbi (tateTwistEquivSheaf H Y ρY n a) (𝟙_ _) ≫
          (pbi.obj (tateTwistEquivSheaf H Y ρY n a) ◁ η pbi) ≫ (ρ_ _).hom = pbi.map (ρ_ _).hom := by
        apply (cancel_epi (pbi.map (ρ_ _).inv)).mp
        rw [← pbi.map_comp, Iso.inv_hom_id, pbi.map_id,
          ← Functor.OplaxMonoidal.right_unitality_assoc pbi, Iso.inv_hom_id]
      rw [tensorHom_def', assoc, rightUnitor_naturality, ← assoc (pbi.obj _ ◁ _),
        ← assoc (δ pbi _ _), hru]
  | b + 1 => by
      let pbi := pbMod i hi n; let T := tateTwistEquivSheaf H Y ρY n
      let mY := tateTwistEquivMulIso H Y ρY n; let mZ := tateTwistEquivMulIso H Z ρZ n
      let τ := tateTwistPullbackHom i hi n
      let μY := muModEquivSheaf H Y ρY n; let μτ := muModEquivPullbackHom i hi n
      have ih := tateTwistPullbackHom_mul n a b
      change pbi.map ((α_ _ _ _).inv ≫ ((mY a b).hom ▷ _)) ≫ δ pbi _ _ ≫ (τ (a + b) ⊗ₘ μτ) =
        δ pbi _ _ ≫ (τ a ⊗ₘ (δ pbi _ _ ≫ (τ b ⊗ₘ μτ))) ≫ (α_ _ _ _).inv ≫ ((mZ a b).hom ▷ _)
      have hα' : ∀ {W} (f : (pbi.obj (T a) ⊗ pbi.obj (T b)) ⊗ pbi.obj μY ⟶ W),
          pbi.map (α_ (T a) (T b) μY).inv ≫ δ pbi _ _ ≫ (δ pbi _ _ ▷ _) ≫ f =
          δ pbi _ _ ≫ (_ ◁ δ pbi _ _) ≫ (α_ _ _ _).inv ≫ f := fun f ↦ by
        apply (cancel_epi (pbi.map (α_ _ _ _).hom)).mp
        rw [← pbi.map_comp_assoc, Iso.hom_inv_id, pbi.map_id, id_comp, ← assoc (pbi.map _),
          ← assoc (pbi.map _ ≫ _), ← assoc ((pbi.map _ ≫ _) ≫ _), ← assoc (δ pbi _ _)]
        have h0 : (pbi.map (α_ (T a) (T b) μY).hom ≫ δ pbi _ _ ≫ (_ ◁ δ pbi _ _)) ≫
            (α_ _ _ _).inv = δ pbi _ _ ≫ (δ pbi _ _ ▷ _) := by
          apply (cancel_mono (α_ _ _ _).hom).mp
          rw [assoc, Iso.inv_hom_id, comp_id, assoc, Functor.OplaxMonoidal.associativity pbi]
        rw [assoc (pbi.map _), h0]
      have h1 : (δ pbi (T a) (T b) ≫ (τ a ⊗ₘ τ b) ≫ (mZ a b).hom) ⊗ₘ μτ =
          (δ pbi _ _ ▷ _) ≫ ((τ a ⊗ₘ τ b) ⊗ₘ μτ) ≫ ((mZ a b).hom ▷ _) := by
        rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          id_comp, comp_id]
      rw [pbi.map_comp, assoc, ← δ_natural_left_assoc pbi (mY a b).hom _, ← tensorHom_id,
        tensorHom_comp_tensorHom, ih, id_comp, h1, hα', ← associator_inv_naturality_assoc,
        tensorHom_def' (τ a), ← assoc (pbi.obj _ ◁ _), ← whiskerLeft_comp_assoc, ← tensorHom_def']
/-- **Equivariant Gysin Evaluation on `1`**: `i_*(1) = ξ`. -/
theorem equivClosedGysin_one (n d : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤))) (hnZ : IsUnit (n : Γ(Z, ⊤)))
    (ξ₁ : EquivTateCohom H Y ρY n (2 * d) d)
    (θ : Ext (equivClosedUnitSheaf i hi n) (tateTwistEquivSheaf H Y ρY n d) (2 * d))
    (hθ : (Ext.mk₀ (equivClosedUnitHom i hi n)).comp θ (zero_add (2 * d)) = ξ₁) :
    equivClosedGysin i hi n d hnY hnZ θ 1 = equivEvenTateOf H Y ρY n hnY d ξ₁ := by
  have hdeg0 : equivClosedGysinDeg i hi n d hnY hnZ θ 0 (equivTateOne H Z ρZ n) =
      (zero_add d).symm ▸ ξ₁ := by
    let pbi := pbMod i hi n; let pfi := pfMod i hi n; let adji := adjMod i hi n
    let ΛZ := pfi.obj (𝟙_ (ModSh H Z ρZ (ZModULift.{u} n)))
    let uZ : 𝟙_ (ModSh H Y ρY (ZModULift.{u} n)) ⟶ ΛZ := equivClosedUnitHom i hi n
    let TY0 : ModSh H Y ρY (ZModULift.{u} n) := 𝟙_ _
    let e0 : ΛZ ⊗ TY0 ≅ ΛZ := equivClosedTateProjIso i hi n hnY hnZ 0
    let proj0 : ΛZ ⊗ TY0 ⟶ pfi.obj (pbi.obj TY0) := (equivClosedProjFormIso i hi n TY0).hom
    have hfe := exact_tensorLeft_of_isEquivStalkwiseFlat (ZModULift.{u} n)
      (isEquivStalkwiseFlat_tateTwistEquivSheaf H Y ρY n hnY 0)
    have := hfe.1; have := hfe.2
    have he0 : uZ ≫ e0.inv ≫ (β_ ΛZ TY0).hom = (ρ_ TY0).inv ≫ (TY0 ◁ uZ) := by
      have hcomp : (ρ_ TY0).inv ≫ (TY0 ◁ uZ) ≫ (β_ TY0 ΛZ).hom ≫ e0.hom = uZ := by
        have h1 : (uZ ▷ TY0) ≫ proj0 = (λ_ TY0).hom ≫ adji.unit.app TY0 := by
          change (equivClosedUnitHom i hi n ▷ TY0) ≫ (equivClosedProjFormIso i hi n TY0).hom = _
          rw [equivClosedProjFormIso_hom]; exact equivClosedUnitHom_whiskerRight_projFormHom _ _ _ _
        change (ρ_ TY0).inv ≫ (TY0 ◁ uZ) ≫ (β_ TY0 ΛZ).hom ≫ proj0 ≫ pfi.map (η pbi) = uZ
        rw [braiding_naturality_right_assoc TY0 uZ, rightUnitor_inv_braiding_assoc,
          ← assoc (uZ ▷ TY0), h1, assoc, Iso.inv_hom_id_assoc]
        exact Adjunction.unit_app_unit_comp_map_η (adj := adji)
      rw [← cancel_mono ((β_ TY0 ΛZ).hom ≫ e0.hom), assoc, assoc, assoc,
        SymmetricCategory.symmetry_assoc, Iso.inv_hom_id, comp_id]; exact hcomp.symm
    have hcast : ∀ {p q : ℕ} (h : q = p) (α : EquivTateCohom H Y ρY n (2 * p) p)
        (β : EquivTateCohom H Y ρY n (2 * q) q),
        (α.comp (Ext.mk₀ (eqToHom (cA (tateTwistEquivSheaf H Y ρY n) h.symm))) (by omega) = β) →
          α = h ▸ β := by rintro p _ rfl α β h; simpa [Ext.comp_mk₀_id] using h
    exact hcast (zero_add d).symm _ ξ₁ <| monoidalExtGysinDeg_zero_one pfi uZ e0
      (tateTwistEquivMulIso H Y ρY n 0 d).hom (eqToHom (cA (tateTwistEquivSheaf H Y ρY n)
        (zero_add d))) ξ₁ θ hθ he0 (ttMul_zero_left n d)
  let one₀ : EquivEvenTateComp H Z ρZ n hnZ 0 := equivTateOne H Z ρZ n
  change equivClosedGysin i hi n d hnY hnZ θ (equivEvenTateOf H Z ρZ n hnZ 0 one₀) = _
  rw [equivClosedGysin_of, hdeg0]
  exact (show ∀ {p q : ℕ} (h : p = q) (u : EquivTateCohom H Y ρY n (2 * q) q),
    equivEvenTateOf H Y ρY n hnY p (h.symm ▸ u) = equivEvenTateOf H Y ρY n hnY q u from by
      rintro p _ rfl _; rfl) (zero_add d) ξ₁
private def closedTateLeftNatIso (n : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (hnZ : IsUnit (n : Γ(Z, ⊤))) (b : ℕ) :
    pfMod i hi n ⋙ tensorLeft (tateTwistEquivSheaf H Y ρY n b) ≅
      tensorLeft (tateTwistEquivSheaf H Z ρZ n b) ⋙ pfMod i hi n :=
  let pbi := pbMod i hi n; let pfi := pfMod i hi n; let adji := adjMod i hi n
  let TYb := tateTwistEquivSheaf H Y ρY n b; have := isIso_tateTwistPullbackHom i hi n hnY hnZ b
  NatIso.ofComponents (fun N ↦ equivClosedProjFormLeftIso i hi n TYb N ≪≫
      pfi.mapIso (whiskerRightIso (asIso (tateTwistPullbackHom i hi n b)) N))
    (fun {N₁ N₂} f ↦ by
      have hex : (TYb ◁ pfi.map f) ≫ (adji.unit.app TYb ▷ pfi.obj N₂) =
          (adji.unit.app TYb ▷ pfi.obj N₁) ≫ (pfi.obj (pbi.obj TYb) ◁ pfi.map f) := by
        simpa only [Functor.id_obj, Functor.comp_obj] using
          whisker_exchange (adji.unit.app TYb) (pfi.map f)
      change (TYb ◁ pfi.map f) ≫ ((adji.unit.app TYb ▷ pfi.obj N₂) ≫
          μ pfi (pbi.obj TYb) N₂) ≫ pfi.map (tateTwistPullbackHom i hi n b ▷ N₂) =
        (((adji.unit.app TYb ▷ pfi.obj N₁) ≫ μ pfi (pbi.obj TYb) N₁) ≫
          pfi.map (tateTwistPullbackHom i hi n b ▷ N₁)) ≫
            pfi.map (tateTwistEquivSheaf H Z ρZ n b ◁ f)
      rw [assoc, assoc, ← pfi.map_comp, ← whisker_exchange (tateTwistPullbackHom i hi n b) f,
        pfi.map_comp, ← assoc (TYb ◁ pfi.map f), hex, assoc, assoc,
        μ_natural_right_assoc pfi (pbi.obj TYb) f])
private lemma equivClosedProjForm_braiding (n : ℕ) (M : ModSh H Y ρY (ZModULift.{u} n)) :
    let pbi := pbMod i hi n; let pfi := pfMod i hi n; let adji := adjMod i hi n
    let ΛZ := pfi.obj (𝟙_ (ModSh H Z ρZ (ZModULift.{u} n)))
    let proj : ΛZ ⊗ M ⟶ pfi.obj (pbi.obj M) := (equivClosedProjFormIso i hi n M).hom
    (β_ M ΛZ).hom ≫ proj =
      (adji.unit.app M ▷ ΛZ) ≫ μ pfi (pbi.obj M) (𝟙_ _) ≫ pfi.map (ρ_ (pbi.obj M)).hom := by
  let pbi := pbMod i hi n; let pfi := pfMod i hi n; let adji := adjMod i hi n
  let ΛZ := pfi.obj (𝟙_ (ModSh H Z ρZ (ZModULift.{u} n)))
  let uZ : 𝟙_ (ModSh H Y ρY (ZModULift.{u} n)) ⟶ ΛZ := equivClosedUnitHom i hi n
  let proj : ΛZ ⊗ M ⟶ pfi.obj (pbi.obj M) := (equivClosedProjFormIso i hi n M).hom
  have h1 : (uZ ▷ M) ≫ proj = (λ_ M).hom ≫ adji.unit.app M := by
    change (equivClosedUnitHom i hi n ▷ M) ≫ (equivClosedProjFormIso i hi n M).hom = _
    rw [equivClosedProjFormIso_hom]; exact equivClosedUnitHom_whiskerRight_projFormHom i hi n M
  have hex : (M ◁ uZ) ≫ (adji.unit.app M ▷ ΛZ) =
      (adji.unit.app M ▷ 𝟙_ _) ≫ (pfi.obj (pbi.obj M) ◁ uZ) := by
    simpa only [Functor.id_obj, Functor.comp_obj] using whisker_exchange (adji.unit.app M) uZ
  have hpre : (M ◁ uZ) ≫ ((β_ M ΛZ).hom ≫ proj) = (M ◁ uZ) ≫
      ((adji.unit.app M ▷ ΛZ) ≫ μ pfi (pbi.obj M) (𝟙_ _) ≫ pfi.map (ρ_ (pbi.obj M)).hom) := by
    rw [braiding_naturality_right_assoc M uZ, h1, ← assoc (β_ M _).hom, braiding_leftUnitor,
      ← assoc (M ◁ uZ), hex, assoc,
      show (pfi.obj (pbi.obj M) ◁ uZ) ≫ μ pfi (pbi.obj M) (𝟙_ _) ≫ pfi.map (ρ_ (pbi.obj M)).hom =
        (ρ_ (pfi.obj (pbi.obj M))).hom from
          (Functor.LaxMonoidal.right_unitality pfi (pbi.obj M)).symm, rightUnitor_naturality]; rfl
  refine hom_ext_of_forall_equivStalk H Y ρY (ZModULift.{u} n) fun y ↦ ?_
  let S := equivStalk H Y ρY (ZModULift.{u} n) y
  by_cases hy : y ∈ Set.range i
  · have hu : IsIso (S.map uZ) := isIso_equivStalk_closedUnitHom_of_mem i hi n y hy
    have : IsIso (S.map (M ◁ uZ)) := by
      have : IsIso (S.obj M ◁ S.map uZ) := Functor.map_isIso (tensorLeft (S.obj M)) (S.map uZ)
      have : IsIso (μ S M (𝟙_ _) ≫ S.map (M ◁ uZ)) := (μ_natural_right S M uZ) ▸ IsIso.comp_isIso
      exact IsIso.of_isIso_comp_left (μ S M (𝟙_ _)) _
    have hs := cA S.map hpre; rw [S.map_comp (M ◁ uZ), S.map_comp (M ◁ uZ)] at hs
    exact (cancel_epi (S.map (M ◁ uZ))).mp hs
  · exact (((tensorLeft (S.obj M)).map_isZero
      (isZero_equivStalk_closedPushforward_of_notMem i hi n (𝟙_ _) y hy)).of_iso
      (μIso S M ΛZ).symm).eq_of_src _ _
/-- **Full Equivariant Closed-Immersion Projection Formula (Left)**:
`i_*(i^*(z) * x) = z * i_*(x)`. -/
theorem equivClosedGysin_pullback_mul (n d : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (hnZ : IsUnit (n : Γ(Z, ⊤)))
    (θ : Ext (equivClosedUnitSheaf i hi n) (tateTwistEquivSheaf H Y ρY n d) (2 * d))
    (z : EquivEvenTateRing H Y ρY n hnY) (x : EquivEvenTateRing H Z ρZ n hnZ) :
    equivClosedGysin i hi n d hnY hnZ θ (equivEvenTatePullback i hi n hnY hnZ z * x) =
      z * equivClosedGysin i hi n d hnY hnZ θ x := by
  refine DirectSum.induction_on z (by simp) (fun b z₀ ↦ ?_)
    (fun _ _ hz₁ hz₂ ↦ by rw [map_add, add_mul, map_add, add_mul, hz₁, hz₂])
  refine DirectSum.induction_on x (by simp) (fun a x₀ ↦ ?_)
    (fun _ _ hx₁ hx₂ ↦ by rw [mul_add, map_add, map_add, mul_add, hx₁, hx₂])
  have hdeg_pm : equivClosedGysinDeg i hi n d hnY hnZ θ (b + a)
      (equivTateCup H Z ρZ n hnZ (by omega) rfl
        (equivTateMap (pbMod i hi n) (muModPullbackHom i hi n) (2 * b) b z₀) x₀) =
      equivTateCup H Y ρY n hnY (by omega) (by omega) z₀
        (equivClosedGysinDeg i hi n d hnY hnZ θ a x₀) := by
    let pbi := pbMod i hi n; let pfi := pfMod i hi n; let adji := adjMod i hi n
    let TY := tateTwistEquivSheaf H Y ρY n; let TZ := tateTwistEquivSheaf H Z ρZ n
    let mY := tateTwistEquivMulIso H Y ρY n; let mZ := tateTwistEquivMulIso H Z ρZ n
    let τ := tateTwistPullbackHom i hi n
    let ΛZ := pfi.obj (𝟙_ (ModSh H Z ρZ (ZModULift.{u} n)))
    let uZ : 𝟙_ (ModSh H Y ρY (ZModULift.{u} n)) ⟶ ΛZ := equivClosedUnitHom i hi n
    let ea : ΛZ ⊗ TY a ≅ pfi.obj (TZ a) := equivClosedTateProjIso i hi n hnY hnZ a
    let eba : ΛZ ⊗ TY (b + a) ≅ pfi.obj (TZ (b + a)) :=
      equivClosedTateProjIso i hi n hnY hnZ (b + a)
    let θ' : Ext ΛZ (TY d) (2 * d) := θ; let Φ := closedTateLeftNatIso i hi n hnY hnZ b
    have := isIso_tateTwistPullbackHom i hi n hnY hnZ b
    have := isIso_tateTwistPullbackHom i hi n hnY hnZ a
    have := isIso_tateTwistPullbackHom i hi n hnY hnZ (b + a)
    have hfb := exact_tensorLeft_of_isEquivStalkwiseFlat (ZModULift.{u} n)
      (isEquivStalkwiseFlat_tateTwistEquivSheaf H Y ρY n hnY b)
    have hfa := exact_tensorLeft_of_isEquivStalkwiseFlat (ZModULift.{u} n)
      (isEquivStalkwiseFlat_tateTwistEquivSheaf H Y ρY n hnY a)
    have hfba := exact_tensorLeft_of_isEquivStalkwiseFlat (ZModULift.{u} n)
      (isEquivStalkwiseFlat_tateTwistEquivSheaf H Y ρY n hnY (b + a))
    have hfZb := exact_tensorLeft_of_isEquivStalkwiseFlat (ZModULift.{u} n)
      (isEquivStalkwiseFlat_tateTwistEquivSheaf H Z ρZ n hnZ b)
    have hΦ_hom (N : ModSh H Z ρZ (ZModULift.{u} n)) :
        Φ.hom.app N = ((adji.unit.app (TY b) ≫ pfi.map (τ b)) ▷ pfi.obj N) ≫ μ pfi (TZ b) N := by
      change ((adji.unit.app (TY b) ▷ pfi.obj N) ≫ μ pfi (pbi.obj (TY b)) N) ≫
        pfi.map (τ b ▷ N) = _
      rw [assoc, ← μ_natural_left pfi (τ b) N, ← comp_whiskerRight_assoc]
    have hΦ1 : (ρ_ (TY b)).inv ≫ (TY b ◁ uZ) ≫ Φ.hom.app (𝟙_ _) =
        adji.unit.app (TY b) ≫ pfi.map (τ b) ≫ pfi.map (ρ_ (TZ b)).inv := by
      rw [hΦ_hom (𝟙_ _)]
      have hru : (ρ_ (pfi.obj (TZ b))).inv ≫ (pfi.obj (TZ b) ◁ uZ) ≫ μ pfi (TZ b) (𝟙_ _) =
          pfi.map (ρ_ (TZ b)).inv := by
        refine (@cancel_mono _ _ _ _ _ (pfi.map (ρ_ (TZ b)).hom)
          (@IsIso.mono_of_iso _ _ _ _ _ (pfi.mapIso (ρ_ (TZ b))).isIso_hom)).mp ?_
        have hru' : (pfi.obj (TZ b) ◁ uZ) ≫ μ pfi (TZ b) (𝟙_ _) ≫ pfi.map (ρ_ (TZ b)).hom =
            (ρ_ (pfi.obj (TZ b))).hom := (Functor.LaxMonoidal.right_unitality pfi (TZ b)).symm
        rw [assoc, assoc, ← pfi.map_comp, Iso.inv_hom_id, pfi.map_id, hru', Iso.inv_hom_id]
      have hex : (TY b ◁ uZ) ≫ ((adji.unit.app (TY b) ≫ pfi.map (τ b)) ▷ ΛZ) =
          ((adji.unit.app (TY b) ≫ pfi.map (τ b)) ▷ 𝟙_ _) ≫ (pfi.obj (TZ b) ◁ uZ) := by
        simpa only [Functor.id_obj] using whisker_exchange (adji.unit.app (TY b) ≫ pfi.map (τ b)) uZ
      have hru_nat : (ρ_ (TY b)).inv ≫ ((adji.unit.app (TY b) ≫ pfi.map (τ b)) ▷ 𝟙_ _) =
          (adji.unit.app (TY b) ≫ pfi.map (τ b)) ≫ (ρ_ (pfi.obj (TZ b))).inv := by
        simpa only [Functor.id_obj] using
          (rightUnitor_inv_naturality (adji.unit.app (TY b) ≫ pfi.map (τ b))).symm
      rw [← assoc (TY b ◁ uZ), hex, assoc, ← assoc (ρ_ (TY b)).inv, hru_nat, assoc, hru, assoc]
    have hΦa : Φ.hom.app (TZ a) ≫ pfi.map (mZ b a).hom ≫ eba.inv ≫ (β_ ΛZ (TY (b + a))).hom =
        (TY b ◁ (ea.inv ≫ (β_ ΛZ (TY a)).hom)) ≫ (α_ (TY b) (TY a) ΛZ).inv ≫
          ((mY b a).hom ▷ ΛZ) := by
      have hL : (TY b ◁ (β_ (TY a) ΛZ).hom) ≫ (TY b ◁ ea.hom) ≫ Φ.hom.app (TZ a) ≫
          pfi.map (mZ b a).hom = (α_ (TY b) (TY a) ΛZ).inv ≫ ((mY b a).hom ▷ ΛZ) ≫
            (β_ (TY (b + a)) ΛZ).hom ≫ eba.hom := by
        have he_eq (k : ℕ) : (β_ (TY k) ΛZ).hom ≫ ((equivClosedTateProjIso i hi n hnY hnZ k).hom :
              ΛZ ⊗ TY k ⟶ pfi.obj (TZ k)) = ((adji.unit.app (TY k) ≫ pfi.map (τ k)) ▷ ΛZ) ≫
              μ pfi (TZ k) (𝟙_ _) ≫ pfi.map (ρ_ (TZ k)).hom := by
          let projk : ΛZ ⊗ TY k ⟶ pfi.obj (pbi.obj (TY k)) := (equivClosedProjFormIso i hi n _).hom
          have hbr : (β_ (TY k) ΛZ).hom ≫ projk = (adji.unit.app (TY k) ▷ ΛZ) ≫
              μ pfi (pbi.obj (TY k)) (𝟙_ _) ≫ pfi.map (ρ_ (pbi.obj (TY k))).hom :=
            equivClosedProjForm_braiding i hi n (TY k)
          change (β_ _ ΛZ).hom ≫ projk ≫ pfi.map (τ k) = _
          rw [← assoc, hbr, assoc, assoc, ← pfi.map_comp, ← rightUnitor_naturality, pfi.map_comp,
            ← μ_natural_left_assoc pfi (τ k) (𝟙_ _), ← comp_whiskerRight_assoc]
        have hmul_unit : (mY b a).hom ≫ adji.unit.app (TY (b + a)) ≫ pfi.map (τ (b + a)) =
            ((adji.unit.app (TY b) ≫ pfi.map (τ b)) ⊗ₘ (adji.unit.app (TY a) ≫ pfi.map (τ a))) ≫
              μ pfi (TZ b) (TZ a) ≫ pfi.map (mZ b a).hom := by
          have hdu : adji.unit.app (TY b ⊗ TY a) ≫ pfi.map (δ pbi (TY b) (TY a)) =
              (adji.unit.app (TY b) ⊗ₘ adji.unit.app (TY a)) ≫
                μ pfi (pbi.obj (TY b)) (pbi.obj (TY a)) := by
            simpa only [Functor.comp_obj] using
              Adjunction.unit_app_tensor_comp_map_δ (adj := adji) (TY b) (TY a)
          have hnat : (mY b a).hom ≫ adji.unit.app (TY (b + a)) =
              adji.unit.app (TY b ⊗ TY a) ≫ pfi.map (pbi.map (mY b a).hom) :=
            adji.unit.naturality (mY b a).hom
          rw [← assoc, hnat, assoc, ← pfi.map_comp, tateTwistPullbackHom_mul i hi n b a,
            pfi.map_comp, pfi.map_comp, ← assoc (adji.unit.app (TY b ⊗ TY a)), hdu, assoc,
            ← μ_natural_assoc pfi (τ b) (τ a), ← tensorHom_comp_tensorHom_assoc]
        let fb : TY b ⟶ pfi.obj (TZ b) := adji.unit.app (TY b) ≫ pfi.map (τ b)
        let fa : TY a ⟶ pfi.obj (TZ a) := adji.unit.app (TY a) ≫ pfi.map (τ a)
        let fba : TY (b + a) ⟶ pfi.obj (TZ (b + a)) := adji.unit.app (TY (b + a)) ≫ pfi.map (τ _)
        rw [← whiskerLeft_comp_assoc, he_eq a, hΦ_hom (TZ a), he_eq (b + a)]
        change (TY b ◁ ((fa ▷ ΛZ) ≫ μ pfi (TZ a) (𝟙_ _) ≫ pfi.map (ρ_ (TZ a)).hom)) ≫
            (fb ▷ pfi.obj (TZ a)) ≫ μ pfi (TZ b) (TZ a) ≫ pfi.map (mZ b a).hom =
          (α_ (TY b) (TY a) ΛZ).inv ≫ ((mY b a).hom ▷ ΛZ) ≫ (fba ▷ ΛZ) ≫
            μ pfi (TZ (b + a)) (𝟙_ _) ≫ pfi.map (ρ_ (TZ (b + a))).hom
        rw [← comp_whiskerRight_assoc _ fba ΛZ, hmul_unit, comp_whiskerRight_assoc (fb ⊗ₘ fa),
          comp_whiskerRight_assoc (μ pfi (TZ b) (TZ a)), μ_natural_left_assoc pfi (mZ b a).hom _,
          ← pfi.map_comp, rightUnitor_naturality, pfi.map_comp]
        have hcomm : (TY b ◁ (fa ▷ ΛZ)) ≫ (fb ▷ (pfi.obj (TZ a) ⊗ ΛZ)) =
            (α_ (TY b) (TY a) ΛZ).inv ≫ ((fb ⊗ₘ fa) ▷ ΛZ) ≫
              (α_ (pfi.obj (TZ b)) (pfi.obj (TZ a)) ΛZ).hom := by
          apply (cancel_epi (α_ (TY b) (TY a) ΛZ).hom).mp
          rw [← assoc, ← associator_naturality_middle, assoc, ← associator_naturality_left,
            ← comp_whiskerRight_assoc, ← tensorHom_def', Iso.hom_inv_id_assoc]
        have hassμ : ∀ {W} (f : pfi.obj (TZ b ⊗ (TZ a ⊗ 𝟙_ (ModSh H Z ρZ (ZModULift.{u} n)))) ⟶ W),
            (α_ (pfi.obj (TZ b)) (pfi.obj (TZ a)) ΛZ).hom ≫ (pfi.obj (TZ b) ◁ μ pfi (TZ a) (𝟙_ _)) ≫
              μ pfi (TZ b) (TZ a ⊗ 𝟙_ _) ≫ f = (μ pfi (TZ b) (TZ a) ▷ ΛZ) ≫
                μ pfi (TZ b ⊗ TZ a) (𝟙_ _) ≫ pfi.map (α_ (TZ b) (TZ a) (𝟙_ _)).hom ≫ f := fun f ↦ by
          rw [← assoc (α_ _ _ _).hom, ← assoc ((α_ _ _ _).hom ≫ _),
            ← assoc (μ pfi (TZ b) (TZ a) ▷ _), ← assoc ((μ pfi (TZ b) (TZ a) ▷ _) ≫ _),
            assoc (α_ _ _ _).hom, ← Functor.LaxMonoidal.associativity pfi (TZ b) (TZ a) (𝟙_ _)]
          simp only [assoc]; rfl
        rw [whiskerLeft_comp, whiskerLeft_comp, assoc, assoc,
          whisker_exchange_assoc fb (pfi.map (ρ_ (TZ a)).hom),
          μ_natural_right_assoc pfi (TZ b) (ρ_ (TZ a)).hom,
          whisker_exchange_assoc fb (μ pfi (TZ a) (𝟙_ _)), ← assoc (TY b ◁ (fa ▷ ΛZ)), hcomm,
          assoc, assoc, hassμ, ← pfi.map_comp, ← pfi.map_comp]
        congr 3; congr 1; rw [← assoc, ← rightUnitor_tensor_hom, pfi.map_comp]
      apply (@cancel_epi _ _ _ _ _ (TY b ◁ ea.hom)
        (@IsIso.epi_of_iso _ _ _ _ _ ((tensorLeft (TY b)).mapIso ea).isIso_hom)).mp
      apply (@cancel_epi _ _ _ _ _ (TY b ◁ (β_ (TY a) ΛZ).hom)
        (@IsIso.epi_of_iso _ _ _ _ _ ((tensorLeft (TY b)).mapIso (β_ (TY a) ΛZ)).isIso_hom)).mp
      have hL' : (TY b ◁ (β_ (TY a) ΛZ).hom) ≫ (TY b ◁ ea.hom) ≫
          (TY b ◁ (ea.inv ≫ (β_ ΛZ (TY a)).hom)) = 𝟙 _ := by
        rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id_assoc,
          SymmetricCategory.symmetry, whiskerLeft_id]
      have hLHS : (TY b ◁ (β_ (TY a) ΛZ).hom) ≫ (TY b ◁ ea.hom) ≫ Φ.hom.app (TZ a) ≫
          pfi.map (mZ b a).hom ≫ eba.inv ≫ (β_ ΛZ (TY (b + a))).hom =
          ((TY b ◁ (β_ (TY a) ΛZ).hom) ≫ (TY b ◁ ea.hom) ≫ Φ.hom.app (TZ a) ≫
            pfi.map (mZ b a).hom) ≫ eba.inv ≫ (β_ ΛZ (TY (b + a))).hom := by simp only [assoc]
      rw [hLHS, hL, assoc, assoc, assoc, Iso.hom_inv_id_assoc, SymmetricCategory.symmetry, comp_id]
      calc (α_ (TY b) (TY a) ΛZ).inv ≫ ((mY b a).hom ▷ ΛZ)
          = 𝟙 _ ≫ (α_ (TY b) (TY a) ΛZ).inv ≫ ((mY b a).hom ▷ ΛZ) := (id_comp _).symm
        _ = _ := by rw [← hL']; simp only [assoc]
    have huZ : uZ ≫ pfi.map (inv (η pbi)) = adji.unit.app (𝟙_ _) := by
      refine (cA (· ≫ pfi.map (inv (η pbi)))
        (Adjunction.unit_app_unit_comp_map_η (adj := adji)).symm).trans ?_
      rw [assoc, ← pfi.map_comp, IsIso.hom_inv_id, pfi.map_id]; exact comp_id _
    have hass : ((mY b a).hom ▷ TY d) ≫ (mY (b + a) d).hom = (α_ (TY b) (TY a) (TY d)).hom ≫
        (TY b ◁ (mY a d).hom) ≫
          (tateTwistEquivMulIsoOfEq H Y ρY n (by omega : b + (a + d) = b + a + d)).hom := by
      change ((mY b a).hom ▷ TY d) ≫ (mY (b + a) d).hom = (α_ (TY b) (TY a) (TY d)).hom ≫
        (TY b ◁ (mY a d).hom) ≫ (mY b (a + d)).hom ≫
          eqToHom (cA (tateTwistEquivSheaf H Y ρY n) (by omega : b + (a + d) = b + a + d))
      apply (cancel_mono (eqToHom (cA (tateTwistEquivSheaf H Y ρY n) (Nat.add_assoc b a d)))).mp
      simpa only [assoc, eqToHom_trans, eqToHom_refl, comp_id] using ttMul_assoc n b a d
    have hΦ1' : (ρ_ (TY b)).inv ≫ (TY b ◁ uZ) ≫ Φ.hom.app (𝟙_ _) =
        adji.unit.app (TY b) ≫ pfi.map (tateTwistTransition pbi (muModPullbackHom i hi n) b) ≫
          pfi.map (ρ_ (TZ b)).inv := by rw [tateTwistTransition_eq_pullbackHom i hi n b]; exact hΦ1
    have hΦa' : Φ.hom.app (TZ a) ≫ pfi.map (tateTwistEquivMulIsoOfEq H Z ρZ n
          (rfl : b + a = b + a)).hom ≫ eba.inv ≫ (β_ ΛZ (TY (b + a))).hom =
        (TY b ◁ (ea.inv ≫ (β_ ΛZ (TY a)).hom)) ≫ (α_ (TY b) (TY a) ΛZ).inv ≫
          ((mY b a).hom ▷ ΛZ) := by
      rw [show (tateTwistEquivMulIsoOfEq H Z ρZ n (rfl : b + a = b + a)).hom = (mZ b a).hom from
        comp_id _]; exact hΦa
    exact monoidalExtGysinDeg_pullback_mul (hLb := hfb.1) (hCb := hfb.2) (hLa := hfa.1)
      (hCa := hfa.2) (hLba := hfba.1) (hCba := hfba.2) (hLZb := hfZb.1) (hCZb := hfZb.2)
      pbi pfi adji uZ (tateTwistTransition pbi (muModPullbackHom i hi n) b) ea eba (mY b a).hom
      (mY a d).hom (mY (b + a) d).hom
      (tateTwistEquivMulIsoOfEq H Y ρY n (by omega : b + (a + d) = b + a + d)).hom
      (tateTwistEquivMulIsoOfEq H Z ρZ n rfl).hom Φ huZ hΦ1' hΦa' hass θ' z₀ x₀
  have hL : equivClosedGysin i hi n d hnY hnZ θ
      (equivEvenTatePullback i hi n hnY hnZ (equivEvenTateOf H Y ρY n hnY b z₀) *
        equivEvenTateOf H Z ρZ n hnZ a x₀) = equivEvenTateOf H Y ρY n hnY (b + a + d)
      (equivClosedGysinDeg i hi n d hnY hnZ θ (b + a) (equivTateCup H Z ρZ n hnZ (by omega) rfl
        (equivTateMap (pbMod i hi n) (muModPullbackHom i hi n) (2 * b) b z₀) x₀)) :=
    (cA (equivClosedGysin i hi n d hnY hnZ θ) ((cA (· * equivEvenTateOf H Z ρZ n hnZ a x₀)
      (equivEvenTatePullback_of i hi n hnY hnZ b z₀)).trans
      (equivEvenTateOf_mul H Z ρZ n hnZ _ x₀))).trans (equivClosedGysin_of _ _ _ _ _ _ _ (b + a) _)
  have hR : equivEvenTateOf H Y ρY n hnY b z₀ *
      equivClosedGysin i hi n d hnY hnZ θ (equivEvenTateOf H Z ρZ n hnZ a x₀) =
      equivEvenTateOf H Y ρY n hnY (b + (a + d)) (equivTateCup H Y ρY n hnY (by omega) rfl z₀
        (equivClosedGysinDeg i hi n d hnY hnZ θ a x₀)) :=
    (cA (equivEvenTateOf H Y ρY n hnY b z₀ * ·)
      (equivClosedGysin_of i hi n d hnY hnZ θ a x₀)).trans (equivEvenTateOf_mul H Y ρY n hnY z₀ _)
  refine hL.trans (Eq.trans ?_ hR.symm)
  refine (show ∀ {p q : ℕ} (h : p = q) (u : EquivTateCohom H Y ρY n (2 * p) p),
    equivEvenTateOf H Y ρY n hnY p u = equivEvenTateOf H Y ρY n hnY q (h ▸ u) from by
      rintro p _ rfl _; rfl) (Nat.add_assoc b a d) _ |>.trans (cA (equivEvenTateOf _ _ _ _ _ _) ?_)
  have hdeg : ∀ {p q : ℕ} (h : p = q) (α : EquivTateCohom H Y ρY n (2 * b) b)
      (β : EquivTateCohom H Y ρY n (2 * (a + d)) (a + d))
      (h1 : 2 * b + 2 * (a + d) = 2 * p) (h2 : b + (a + d) = p)
      (h1' : 2 * b + 2 * (a + d) = 2 * q) (h2' : b + (a + d) = q),
      h ▸ equivTateCup H Y ρY n hnY h1 h2 α β = equivTateCup H Y ρY n hnY h1' h2' α β := by
    rintro p _ rfl _ _ _ _ _ _; rfl
  exact (cA (Nat.add_assoc b a d ▸ ·) hdeg_pm).trans
    (hdeg (Nat.add_assoc b a d) z₀ (equivClosedGysinDeg i hi n d hnY hnZ θ a x₀) _ _ _ _)
/-- **Full Equivariant Closed-Immersion Projection Formula (Right)**:
`i_*(x * i^*(z)) = i_*(x) * z`. -/
theorem equivClosedGysin_mul_pullback (n d : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (hnZ : IsUnit (n : Γ(Z, ⊤)))
    (θ : Ext (equivClosedUnitSheaf i hi n) (tateTwistEquivSheaf H Y ρY n d) (2 * d))
    (x : EquivEvenTateRing H Z ρZ n hnZ) (z : EquivEvenTateRing H Y ρY n hnY) :
    equivClosedGysin i hi n d hnY hnZ θ (x * equivEvenTatePullback i hi n hnY hnZ z) =
      equivClosedGysin i hi n d hnY hnZ θ x * z := by
  rw [mul_comm, equivClosedGysin_pullback_mul, mul_comm]
/-- **Equivariant Gysin Pullback Formula**: `i_*(i^*(z)) = ξ * z`. -/
theorem equivClosedGysin_pullback (n d : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (hnZ : IsUnit (n : Γ(Z, ⊤))) (ξ₁ : EquivTateCohom H Y ρY n (2 * d) d)
    (θ : Ext (equivClosedUnitSheaf i hi n) (tateTwistEquivSheaf H Y ρY n d) (2 * d))
    (hθ : (Ext.mk₀ (equivClosedUnitHom i hi n)).comp θ (zero_add (2 * d)) = ξ₁)
    (z : EquivEvenTateRing H Y ρY n hnY) :
    equivClosedGysin i hi n d hnY hnZ θ (equivEvenTatePullback i hi n hnY hnZ z) =
      equivEvenTateOf H Y ρY n hnY d ξ₁ * z := by
  rw [← one_mul (equivEvenTatePullback i hi n hnY hnZ z),
    equivClosedGysin_mul_pullback, equivClosedGysin_one i hi n d hnY hnZ ξ₁ θ hθ]
/-- Equivariant closed-immersion Gysin pushforward from open-complement vanishing of `ξ₁`. -/
@[expose] def equivClosedGysinOfVanishing (n d : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (hnZ : IsUnit (n : Γ(Z, ⊤))) (ξ₁ : EquivTateCohom H Y ρY n (2 * d) d)
    (hvan : equivTatePullbackHom (equivOpenComplIncl i) (equivOpenComplIncl_equivariant i hi)
      n (2 * d) d ξ₁ = 0) : EquivEvenTateRing H Z ρZ n hnZ →+ EquivEvenTateRing H Y ρY n hnY :=
  equivClosedGysin i hi n d hnY hnZ (exists_equivClosedSupportLift i hi n d hnY ξ₁ hvan).choose
/-- Pullback formula `i_*(i^*(z)) = of_d(ξ₁) * z` for `equivClosedGysinOfVanishing`. -/
theorem equivClosedGysinOfVanishing_pullback (n d : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (hnZ : IsUnit (n : Γ(Z, ⊤))) (ξ₁ : EquivTateCohom H Y ρY n (2 * d) d)
    (hvan : equivTatePullbackHom (equivOpenComplIncl i) (equivOpenComplIncl_equivariant i hi)
      n (2 * d) d ξ₁ = 0) (z : EquivEvenTateRing H Y ρY n hnY) :
    equivClosedGysinOfVanishing i hi n d hnY hnZ ξ₁ hvan (equivEvenTatePullback i hi n hnY hnZ z) =
      equivEvenTateOf H Y ρY n hnY d ξ₁ * z :=
  equivClosedGysin_pullback i hi n d hnY hnZ ξ₁ _
    (exists_equivClosedSupportLift i hi n d hnY ξ₁ hvan).choose_spec z

end GeneralClosedGysin

/-- Closed ground witness (`r = 3` over `ZMod 7`): nontrivial cohomology ring and nonzero Gysin
pushforward `i_*(1) = 1 ≠ 0` on `𝟙 (Spec (ZMod 7))`. -/
theorem ground_equivClosedGysin_zmod7_r3 :
    let R := ZMod 7; let S := Spec (.of R); let hn : IsUnit ((3 : ℕ) : R) := ⟨⟨3, 5, rfl, rfl⟩, rfl⟩
    let hnS := isUnit_natCast_spec R hn; let ρ : PUnit.{1} →* Aut S := 1
    let hi : ∀ g : PUnit.{1}, (ρ g).asIso.hom ≫ 𝟙 S = 𝟙 S ≫ (ρ g).asIso.hom := fun _ ↦ by simp
    Nontrivial (EquivEvenTateRing PUnit.{1} S ρ 3 hnS) ∧
    ∃ θ : Ext (equivClosedUnitSheaf (𝟙 S) hi 3) (tateTwistEquivSheaf PUnit.{1} S ρ 3 0) 0,
      equivClosedGysin (𝟙 S) hi 3 0 hnS hnS θ 1 = 1 := by
  let R := ZMod 7; let S := Spec (.of R); let hn : IsUnit ((3 : ℕ) : R) := ⟨⟨3, 5, rfl, rfl⟩, rfl⟩
  let hnS := isUnit_natCast_spec R hn; let ρ : PUnit.{1} →* Aut S := 1
  let hi : ∀ g : PUnit.{1}, (ρ g).asIso.hom ≫ 𝟙 S = 𝟙 S ≫ (ρ g).asIso.hom := fun _ ↦ by simp
  have : Nontrivial R := ⟨⟨0, 1, fun h ↦ Nat.zero_ne_one (cA ZMod.val h)⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have := isIso_of_forall_equivStalk PUnit.{1} S ρ (ZModULift.{0} 3)
    (equivClosedUnitHom (𝟙 S) hi 3) fun y ↦ isIso_equivStalk_closedUnitHom_of_mem _ hi 3 y ⟨y, rfl⟩
  let θ : Ext (equivClosedUnitSheaf (𝟙 S) hi 3) (tateTwistEquivSheaf PUnit.{1} S ρ 3 0) 0 :=
    Ext.mk₀ (inv (equivClosedUnitHom (𝟙 S) hi 3))
  have hθ : (Ext.mk₀ (equivClosedUnitHom (𝟙 S) hi 3)).comp θ (zero_add 0) =
      equivTateOne PUnit.{1} S ρ 3 := by
    change (Ext.mk₀ (equivClosedUnitHom (𝟙 S) hi 3)).comp
      (Ext.mk₀ (inv (equivClosedUnitHom (𝟙 S) hi 3))) (zero_add 0) = Ext.mk₀ (𝟙 _)
    rw [Ext.mk₀_comp_mk₀, IsIso.hom_inv_id]
  exact ⟨nontrivial_equivEvenTateRing_of_nonempty (⟨m, hm.isPrime⟩ : S) (by decide) _,
    ⟨θ, equivClosedGysin_one (𝟙 S) hi 3 0 hnS hnS (equivTateOne PUnit.{1} S ρ 3) θ hθ⟩⟩

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivClosedGysin
