/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleSheafExcision
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivClosedSupport

/-!
# Equivariant Open Extension by Zero and Open-Closed Localization Sequence

Following A. Grothendieck (SGA 4, Exposés IV & VIII, LNM **269**–**270**, 1972) and J. S. Milne
(*Étale Cohomology*, Princeton Math. Ser. **33**, 1980, Ch. II–III), this module constructs
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. The equivariant open complement `j : Z \setminus Z' ⟶ Z` of an equivariant closed immersion
   `i : Z' ⟶ Z`, and the continuous open-inclusion site functor `equivOpenIncl` matching `j^*`.
2. Equivariant extension by zero `j_! ⊣ j^*`, its exactness (`Additive`, `PreservesFiniteLimits`,
   `PreservesFiniteColimits`), and its geometric stalks (`0` outside `W`, `j_! j^* F ≅ F` on `W`).
3. The equivariant open-closed localization short exact sequence
   `0 → j_! j^* 𝟙_Z → 𝟙_Z → i_* 𝟙_{Z'} → 0`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Abelian
  Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti TauCeti.AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivClosedSupport
open scoped TensorProduct ZeroObject BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivOpenExtend

universe u

private abbrev Ab := AddCommGrpCat.{u}
private abbrev ESite := @EquivEtaleSite
private abbrev ETop := @equivEtaleTopology
private abbrev EBC := @equivBaseChangeFunctor
private abbrev ModSh := @EquivModSheaf
private abbrev MMod (n : ℕ) := ModuleCat.{u} (ZModULift.{u} n)
private abbrev S2P := @sheafToPresheaf
private abbrev cA := @congrArg
private abbrev cH := @ConcreteCategory.congr_hom

private lemma sh_ext {C A : Type*} [Category* C] [Category* A] {J : GrothendieckTopology C}
    {F G : Sheaf J A} {f g : F ⟶ G} (h : ∀ V, f.hom.app V = g.hom.app V) : f = g :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext h
private lemma ab_ext {A B : Ab.{u}} {f g : A ⟶ B} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext h)
private lemma aut_hom_comp {X : Scheme.{u}} {H : Type u} [Group H] (ρ : H →* Aut X) (a b : H) :
    (ρ a).asIso.hom ≫ (ρ b).asIso.hom = (ρ (b * a)).asIso.hom := by rw [map_mul, Aut.mul_asIso]; rfl
private lemma aut_hom_one {X : Scheme.{u}} {H : Type u} [Group H] (ρ : H →* Aut X) :
    (ρ 1).asIso.hom = 𝟙 X := by rw [map_one, Aut.one_asIso]; rfl
private lemma type_map_comp {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Type (u + 1)) {U V W : C}
    (f : U ⟶ V) (g : V ⟶ W) (s : F.obj (op W)) :
    F.map f.op (F.map g.op s) = F.map (f ≫ g).op s := by rw [op_comp, F.map_comp]; rfl
private lemma type_map_id {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Type (u + 1)) {U : C}
    (s : F.obj (op U)) : F.map (𝟙 U).op s = s := by rw [op_id, F.map_id]; rfl
private lemma mod_map_comp {C : Type*} [Category* C] {Λ : Type u} [CommRing Λ]
    (F : Cᵒᵖ ⥤ ModuleCat.{u} Λ) {U V W : C} (f : U ⟶ V) (g : V ⟶ W) (s : F.obj (op W)) :
    (F.map f.op).hom ((F.map g.op).hom s) = (F.map (f ≫ g).op).hom s := by
  rw [op_comp, F.map_comp]; rfl
private lemma mod_map_id {C : Type*} [Category* C] {Λ : Type u} [CommRing Λ]
    (F : Cᵒᵖ ⥤ ModuleCat.{u} Λ) {U : C} (s : F.obj (op U)) :
    (F.map (𝟙 U).op).hom s = s := by rw [op_id, F.map_id]; rfl
private lemma etale_hom_ext {X : Scheme.{u}} {U V : X.Etale} {f g : U ⟶ V} (h : f.left = g.left) :
    f = g := (Scheme.Etale.forget X).map_injective (Over.OverMorphism.ext h)
private lemma smallEtaleGeomPt_base (X : Scheme.{u}) (x : X) :
    ((SpecToEquivOfField (SeparableClosure (X.residueField x)) X).symm
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩) default = x := by
  let K := SeparableClosure (X.residueField x)
  let p : (x : X) × (X.residueField x ⟶ CommRingCat.of K) :=
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) K)⟩
  simpa [p, Subsingleton.elim (default : Spec (.of K)) (IsLocalRing.closedPoint _)] using
    cA Sigma.fst ((SpecToEquivOfField K X).apply_symm_apply p)

/-! ### 1. Equivariant Open Complement, Extension by Zero `j_! ⊣ j^*`, and Open-Closed SES -/

section OpenExtendAndLocalization
variable {H : Type u} [Group H]

section OpenCompl
variable {Z' Z : Scheme.{u}} {ρZ' : H →* Aut Z'} {ρZ : H →* Aut Z}

/-- Open complement `Z \ Z'` as an open subset of `Z` for a closed immersion `i : Z' ⟶ Z`. -/
@[expose] def equivOpenComplOpens (i : Z' ⟶ Z) [IsClosedImmersion i] : Z.Opens :=
  ⟨(Set.range i)ᶜ, (IsClosedImmersion.isClosedEmbedding i).isClosed_range.isOpen_compl⟩

/-- Open complement scheme `Z \ Z'` of a closed immersion `i : Z' ⟶ Z`. -/
@[expose] def equivOpenComplScheme (i : Z' ⟶ Z) [IsClosedImmersion i] : Scheme.{u} :=
  (equivOpenComplOpens i).toScheme

/-- Canonical open immersion `j : Z \ Z' ⟶ Z`. -/
@[expose] def equivOpenComplIncl (i : Z' ⟶ Z) [IsClosedImmersion i] :
    equivOpenComplScheme i ⟶ Z := (equivOpenComplOpens i).ι

instance isOpenImmersion_equivOpenComplIncl (i : Z' ⟶ Z) [IsClosedImmersion i] :
    IsOpenImmersion (equivOpenComplIncl i) :=
  inferInstanceAs (IsOpenImmersion (equivOpenComplOpens i).ι)

theorem range_equivOpenComplIncl (i : Z' ⟶ Z) [IsClosedImmersion i] :
    Set.range (equivOpenComplIncl i) = (Set.range i)ᶜ :=
  Scheme.Opens.range_ι (equivOpenComplOpens i)

private lemma openCompl_range_sub (i : Z' ⟶ Z) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ' h).asIso.hom ≫ i = i ≫ (ρZ h).asIso.hom) (h : H) :
    Set.range (equivOpenComplIncl i ≫ (ρZ h).asIso.hom) ⊆ Set.range (equivOpenComplIncl i) := by
  rintro _ ⟨w, rfl⟩
  rw [range_equivOpenComplIncl]
  rintro ⟨z', hz'⟩
  have hw : equivOpenComplIncl i w ∉ Set.range i := by
    have hmem : equivOpenComplIncl i w ∈ Set.range (equivOpenComplIncl i) := Set.mem_range_self w
    rwa [range_equivOpenComplIncl] at hmem
  refine hw ⟨(ρZ' h⁻¹).asIso.hom z', ?_⟩
  have h2 : ((ρZ' h⁻¹).asIso.hom ≫ i) z' = (ρZ h⁻¹).asIso.hom (i z') := by
    rw [hi h⁻¹]; rfl
  have h3 : (ρZ h⁻¹).asIso.hom ((ρZ h).asIso.hom (equivOpenComplIncl i w)) =
      equivOpenComplIncl i w := by
    change ((ρZ h).asIso.hom ≫ (ρZ h⁻¹).asIso.hom) (equivOpenComplIncl i w) = _
    rw [aut_hom_comp, inv_mul_cancel, aut_hom_one]; rfl
  exact h2.trans (hz'.symm ▸ h3)

/-- Induced `H`-action on the open complement `Z \ Z'`. -/
def equivOpenComplAction (i : Z' ⟶ Z) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ' h).asIso.hom ≫ i = i ≫ (ρZ h).asIso.hom) :
    H →* Aut (equivOpenComplScheme i) where
  toFun h := Aut.of
    { hom := IsOpenImmersion.lift (equivOpenComplIncl i)
        (equivOpenComplIncl i ≫ (ρZ h).asIso.hom) (openCompl_range_sub i hi h)
      inv := IsOpenImmersion.lift (equivOpenComplIncl i)
        (equivOpenComplIncl i ≫ (ρZ h⁻¹).asIso.hom) (openCompl_range_sub i hi h⁻¹)
      hom_inv_id := (cancel_mono (equivOpenComplIncl i)).mp <| by
        rw [assoc, IsOpenImmersion.lift_fac, ← assoc, IsOpenImmersion.lift_fac, assoc,
          aut_hom_comp, inv_mul_cancel, aut_hom_one, comp_id, id_comp]
      inv_hom_id := (cancel_mono (equivOpenComplIncl i)).mp <| by
        rw [assoc, IsOpenImmersion.lift_fac, ← assoc, IsOpenImmersion.lift_fac, assoc,
          aut_hom_comp, mul_inv_cancel, aut_hom_one, comp_id, id_comp] }
  map_one' := Aut.ext <| Iso.ext <| (cancel_mono (equivOpenComplIncl i)).mp <| by
    change IsOpenImmersion.lift _ _ _ ≫ equivOpenComplIncl i = 𝟙 _ ≫ equivOpenComplIncl i
    rw [IsOpenImmersion.lift_fac, aut_hom_one, comp_id, id_comp]
  map_mul' a b := Aut.ext <| Iso.ext <| (cancel_mono (equivOpenComplIncl i)).mp <| by
    change IsOpenImmersion.lift _ _ _ ≫ equivOpenComplIncl i =
      (IsOpenImmersion.lift _ _ _ ≫ IsOpenImmersion.lift _ _ _) ≫ equivOpenComplIncl i
    rw [IsOpenImmersion.lift_fac, assoc, IsOpenImmersion.lift_fac, ← assoc,
      IsOpenImmersion.lift_fac, assoc, aut_hom_comp]

theorem equivOpenComplIncl_equivariant (i : Z' ⟶ Z) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ' h).asIso.hom ≫ i = i ≫ (ρZ h).asIso.hom) (h : H) :
    (equivOpenComplAction i hi h).asIso.hom ≫ equivOpenComplIncl i =
      equivOpenComplIncl i ≫ (ρZ h).asIso.hom := IsOpenImmersion.lift_fac ..

end OpenCompl

section OpenExtensionByZero
variable {W Z : Scheme.{u}} {ρW : H →* Aut W} {ρZ : H →* Aut Z}
  (j : W ⟶ Z) [IsOpenImmersion j] (hj : ∀ h, (ρW h).asIso.hom ≫ j = j ≫ (ρZ h).asIso.hom)

include hj in
/-- Equivariant site inclusion `L_j : EquivEtaleSite H W ρW ⥤ EquivEtaleSite H Z ρZ`
for an equivariant open immersion `j : W ⟶ Z`. -/
@[expose] def equivOpenIncl : EquivEtaleSite H W ρW ⥤ EquivEtaleSite H Z ρZ where
  obj V := ⟨have := V.toEtale.prop; Scheme.Etale.mk (V.toEtale.hom ≫ j)⟩
  map {U V} ψ :=
    { groupElem := ψ.groupElem, left := ψ.left
      w := by
        change (U.toEtale.hom ≫ j) ≫ (ρZ ψ.groupElem).asIso.hom = ψ.left ≫ V.toEtale.hom ≫ j
        rw [assoc, ← hj, ← assoc, ψ.w, assoc] }
  map_id _ := EquivEtaleHom.hom_ext H Z ρZ rfl rfl
  map_comp _ _ := EquivEtaleHom.hom_ext H Z ρZ rfl rfl

/-- Site adjunction `equivOpenIncl j hj ⊣ equivBaseChangeFunctor j hj`. -/
def equivOpenInclAdj : equivOpenIncl j hj ⊣ equivBaseChangeFunctor j hj :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun V ↦
            { groupElem := 1
              left := pullback.lift (𝟙 V.toEtale.left) V.toEtale.hom (id_comp (V.toEtale.hom ≫ j))
              w := (cA (V.toEtale.hom ≫ ·) (aut_hom_one ρW)).trans <|
                (comp_id _).trans (pullback.lift_snd ..).symm }
          naturality := fun {V₁ V₂} φ ↦ EquivEtaleHom.hom_ext H W ρW
            ((one_mul φ.groupElem).trans (mul_one _).symm) <| pullback.hom_ext
              ((assoc ..).trans <| (cA (φ.left ≫ ·) (pullback.lift_fst ..)).trans <|
                (comp_id _).trans <| (id_comp _).symm.trans <|
                (cA (· ≫ φ.left) (pullback.lift_fst ..).symm).trans <| (assoc ..).trans <|
                (cA (_ ≫ ·) (pullback.lift_fst ..).symm).trans (assoc ..).symm)
              ((assoc ..).trans <| (cA (φ.left ≫ ·) (pullback.lift_snd ..)).trans <| φ.w.symm.trans
                <| (cA (· ≫ (ρW φ.groupElem).asIso.hom) (pullback.lift_snd ..).symm).trans <|
                (assoc ..).trans <|
                  (cA (_ ≫ ·) (pullback.lift_snd ..).symm).trans (assoc ..).symm) }
      counit :=
        { app := fun U ↦
            { groupElem := 1
              left := pullback.fst U.toEtale.hom j
              w := by
                change (pullback.snd U.toEtale.hom j ≫ j) ≫ (ρZ 1).asIso.hom =
                  pullback.fst U.toEtale.hom j ≫ U.toEtale.hom
                rw [aut_hom_one, comp_id, pullback.condition] }
          naturality := fun {U₁ U₂} ψ ↦ EquivEtaleHom.hom_ext H Z ρZ
            ((one_mul ψ.groupElem).trans (mul_one _).symm) (pullback.lift_fst ..) }
      left_triangle := NatTrans.ext <| funext fun V ↦
        EquivEtaleHom.hom_ext H Z ρZ
          (by change ((1 : H) * 1) * 1 = 1; exact (mul_one ((1 : H) * 1)).trans (mul_one 1))
          (pullback.lift_fst ..)
      right_triangle := NatTrans.ext <| funext fun U ↦
        EquivEtaleHom.hom_ext H W ρW
          (by change ((1 : H) * 1) * 1 = 1; exact (mul_one ((1 : H) * 1)).trans (mul_one 1)) <|
        pullback.hom_ext
          ((assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_fst ..)).trans <|
            (assoc ..).symm.trans <| (cA (· ≫ _) (pullback.lift_fst ..)).trans <|
            (id_comp _).trans (id_comp _).symm)
          ((assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_snd ..)).trans <|
            (assoc ..).symm.trans <| (cA (· ≫ _) (pullback.lift_snd ..)).trans <|
            (cA (_ ≫ ·) (aut_hom_one ρW)).trans <| (comp_id _).trans (id_comp _).symm) }

instance isContinuous_equivOpenIncl :
    (equivOpenIncl j hj).IsContinuous (equivEtaleTopology H W ρW) (equivEtaleTopology H Z ρZ) where
  op_comp_isSheaf_of_types G := by
    rw [isSheaf_equivEtaleTopology_iff]
    have hGZ : Presieve.IsSheaf Z.smallEtaleTopology ((forgetActionFunctor H Z ρZ).op ⋙ G.obj) :=
      (isSheaf_equivEtaleTopology_iff H Z ρZ G.obj).mp ((isSheaf_iff_isSheaf_of_type _ _).mp G.2)
    let P := (forgetActionFunctor H Z ρZ).op ⋙ G.obj
    let inc : W.Etale ⥤ Z.Etale :=
      { obj := fun V ↦ have := V.prop; Scheme.Etale.mk (V.hom ≫ j)
        map := fun ψ ↦ mkEtaleHom Z ψ.left (by
          change ψ.left ≫ _ ≫ j = _ ≫ j; rw [← assoc, MorphismProperty.Over.w ψ])
        map_id := fun _ ↦ etale_hom_ext rfl, map_comp := fun _ _ ↦ etale_hom_ext rfl }
    have hP : Presieve.IsSheaf W.smallEtaleTopology (inc.op ⋙ P) := fun V S hS x hx ↦ by
      let SZ : Sieve (inc.obj V) :=
        { arrows := fun {U} g ↦ ∃ (U' : W.Etale) (f : U' ⟶ V) (e : U.left ≅ U'.left),
            S.arrows f ∧ e.hom ≫ f.left = g.left
          downward_closed := fun {U₁ U₂} g ⟨U', f, e, hf, hg⟩ k ↦ by
            have hek : Etale (k.left ≫ e.hom ≫ f.left ≫ V.hom) := by
              have hcomp : k.left ≫ e.hom ≫ f.left ≫ V.hom ≫ j = U₂.hom :=
                (cA (k.left ≫ ·) ((assoc e.hom f.left (V.hom ≫ j)).symm.trans <|
                  (cA (· ≫ V.hom ≫ j) hg).trans (MorphismProperty.Over.w g))).trans
                    (MorphismProperty.Over.w k)
              have : Etale ((k.left ≫ e.hom ≫ f.left ≫ V.hom) ≫ j) := by
                rw [assoc, assoc, assoc]; exact hcomp ▸ U₂.prop
              exact Etale.of_comp _ j
            let U₂' : W.Etale := Scheme.Etale.mk (k.left ≫ e.hom ≫ f.left ≫ V.hom)
            let k' : U₂' ⟶ U' := mkEtaleHom W (k.left ≫ e.hom)
              ((assoc k.left e.hom U'.hom).trans <|
                cA (k.left ≫ e.hom ≫ ·) (MorphismProperty.Over.w f).symm)
            exact ⟨U₂', k' ≫ f, Iso.refl _, S.downward_closed hf k',
              (id_comp _).trans ((assoc k.left e.hom f.left).trans (cA (k.left ≫ ·) hg))⟩ }
      have hSZ : SZ ∈ Z.smallEtaleTopology (inc.obj V) := by
        rw [mem_smallEtaleTopology_iff] at hS ⊢; intro v
        obtain ⟨U', f, u, hf, hu⟩ := hS v
        exact ⟨inc.obj U', inc.map f, u, ⟨U', f, Iso.refl _, hf, id_comp _⟩, hu⟩
      let liftU {U : Z.Etale} (g : U ⟶ inc.obj V) : W.Etale :=
        have : Etale ((g.left ≫ V.hom) ≫ j) :=
          ((assoc g.left V.hom j).trans (MorphismProperty.Over.w g)).symm ▸ U.prop
        have := Etale.of_comp (g.left ≫ V.hom) j; Scheme.Etale.mk (g.left ≫ V.hom)
      let liftM {U : Z.Etale} (g : U ⟶ inc.obj V) : liftU g ⟶ V := mkEtaleHom W g.left rfl
      let liftIso {U : Z.Etale} (g : U ⟶ inc.obj V) : inc.obj (liftU g) ≅ U :=
        { hom := mkEtaleHom Z (𝟙 U.left)
            ((id_comp U.hom).trans ((assoc g.left V.hom j).trans (MorphismProperty.Over.w g)).symm)
          inv := mkEtaleHom Z (𝟙 U.left)
            ((id_comp ((g.left ≫ V.hom) ≫ j)).trans
              ((assoc g.left V.hom j).trans (MorphismProperty.Over.w g)))
          hom_inv_id := etale_hom_ext (id_comp _), inv_hom_id := etale_hom_ext (id_comp _) }
      have hmem {U : Z.Etale} (g : U ⟶ inc.obj V) (hg : SZ.arrows g) : S.arrows (liftM g) := by
        obtain ⟨U', f, e, hf, he⟩ := hg
        let q : liftU g ⟶ U' := mkEtaleHom W e.hom
          ((cA (e.hom ≫ ·) (MorphismProperty.Over.w f).symm).trans <|
            (assoc e.hom f.left V.hom).symm.trans (cA (· ≫ V.hom) he))
        have : q ≫ f = liftM g := etale_hom_ext he
        exact this ▸ S.downward_closed hf q
      let xZ : Presieve.FamilyOfElements P SZ := fun U g hg ↦
        P.map (liftIso g).inv.op (x (liftM g) (hmem g hg))
      have hxZ : xZ.Compatible := fun {Y₁ Y₂ T} g₁ g₂ f₁ f₂ h₁ h₂ hcomm ↦ by
        let q₁ : liftU (g₁ ≫ f₁) ⟶ liftU f₁ :=
          mkEtaleHom W g₁.left (assoc g₁.left f₁.left V.hom).symm
        let q₂ : liftU (g₁ ≫ f₁) ⟶ liftU f₂ := mkEtaleHom W g₂.left
          ((assoc g₂.left f₂.left V.hom).symm.trans (cA (· ≫ V.hom) (cA (·.left) hcomm).symm))
        have hq : q₁ ≫ liftM f₁ = q₂ ≫ liftM f₂ := etale_hom_ext (cA (·.left) hcomm)
        have hc := hx q₁ q₂ (hmem f₁ h₁) (hmem f₂ h₂) hq
        have h1 : g₁ ≫ (liftIso f₁).inv = (liftIso (g₁ ≫ f₁)).inv ≫ inc.map q₁ :=
          etale_hom_ext ((comp_id _).trans (id_comp _).symm)
        have h2 : g₂ ≫ (liftIso f₂).inv = (liftIso (g₁ ≫ f₁)).inv ≫ inc.map q₂ :=
          etale_hom_ext ((comp_id _).trans (id_comp _).symm)
        exact (type_map_comp P g₁ (liftIso f₁).inv _).trans <|
          (cA (fun θ : _ ⟶ _ ↦ P.map θ.op (x (liftM f₁) (hmem f₁ h₁))) h1).trans <|
          (type_map_comp P (liftIso (g₁ ≫ f₁)).inv (inc.map q₁) _).symm.trans <|
          (cA (P.map (liftIso (g₁ ≫ f₁)).inv.op) hc).trans <|
          (type_map_comp P (liftIso (g₁ ≫ f₁)).inv (inc.map q₂) _).trans <|
          (cA (fun θ : _ ⟶ _ ↦ P.map θ.op (x (liftM f₂) (hmem f₂ h₂))) h2.symm).trans
            (type_map_comp P g₂ (liftIso f₂).inv _).symm
      obtain ⟨t, ht, htu⟩ := hGZ SZ hSZ xZ hxZ
      refine ⟨t, fun U f hf ↦ ?_, fun y hy ↦ htu y fun U g hg ↦ ?_⟩
      · have h1 := ht (inc.map f) ⟨U, f, Iso.refl _, hf, id_comp _⟩
        let e : U ≅ liftU (inc.map f) :=
          { hom := mkEtaleHom W (𝟙 U.left) ((id_comp (f.left ≫ V.hom)).trans
              (MorphismProperty.Over.w f))
            inv := mkEtaleHom W (𝟙 U.left) ((id_comp U.hom).trans (MorphismProperty.Over.w f).symm)
            hom_inv_id := etale_hom_ext (id_comp _), inv_hom_id := etale_hom_ext (id_comp _) }
        have hcomp : e.hom ≫ liftM (inc.map f) = f := etale_hom_ext (id_comp _)
        have hinc : inc.map e.hom = (liftIso (inc.map f)).inv := etale_hom_ext rfl
        have hcx := hx e.hom (𝟙 U) (hmem (inc.map f) ⟨U, f, Iso.refl _, hf, id_comp _⟩) hf
          (hcomp.trans (id_comp f).symm)
        exact h1.trans <|
          (cA (fun θ : _ ⟶ _ ↦ P.map θ.op (x (liftM (inc.map f)) _)) hinc.symm).trans <|
          hcx.trans (type_map_id (inc.op ⋙ P) (x f hf))
      · have hy' := hy (liftM g) (hmem g hg)
        have hgi : (liftIso g).inv ≫ inc.map (liftM g) = g := etale_hom_ext (id_comp _)
        exact (cA (fun θ : _ ⟶ _ ↦ P.map θ.op y) hgi.symm).trans <|
          (type_map_comp P (liftIso g).inv (inc.map (liftM g)) y).symm.trans
            (cA (P.map (liftIso g).inv.op) hy')
    exact hP

/-- Natural isomorphism `L_{j,*} ≅ j^*` on `EquivModSheaf` for an equivariant open immersion `j`. -/
def equivOpenRestrictIsoPullback (Λ : Type u) [CommRing Λ] :
    (equivOpenIncl j hj).sheafPushforwardContinuous (ModuleCat.{u} Λ)
        (equivEtaleTopology H W ρW) (equivEtaleTopology H Z ρZ) ≅
      (equivBaseChangeFunctor j hj).sheafPullback (ModuleCat.{u} Λ)
        (equivEtaleTopology H Z ρZ) (equivEtaleTopology H W ρW) :=
  let L := equivOpenIncl j hj; let u := EBC j hj; let M := ModuleCat.{u} Λ
  let JW := ETop H W ρW; let JZ := ETop H Z ρZ; let adj := equivOpenInclAdj j hj
  let adjR : L.sheafPushforwardContinuous M JW JZ ⊣ u.sheafPushforwardContinuous M JZ JW :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun F G ↦
          { toFun := fun α ↦ ⟨⟨fun U ↦ F.obj.map (adj.counit.app U.unop).op ≫
                α.hom.app (op (u.obj U.unop)),
              fun {U₁ U₂} ψ ↦
                (assoc ..).symm.trans <| (cA (· ≫ α.hom.app (op (u.obj U₂.unop)))
                  ((F.obj.map_comp ..).symm.trans <| (cA F.obj.map (op_comp ..).symm).trans <|
                  (cA (fun θ : _ ⟶ _ ↦ F.obj.map θ.op) (adj.counit.naturality ψ.unop).symm).trans <|
                  (cA F.obj.map (op_comp ..)).trans (F.obj.map_comp ..))).trans <|
                (assoc ..).trans <| (cA (F.obj.map (adj.counit.app U₁.unop).op ≫ ·)
                  (α.hom.naturality (u.map ψ.unop).op)).trans (assoc ..).symm⟩⟩
            invFun := fun β ↦ ⟨⟨fun V ↦ β.hom.app (op (L.obj V.unop)) ≫
                G.obj.map (adj.unit.app V.unop).op,
              fun {V₁ V₂} ψ ↦
                (assoc ..).symm.trans <| (cA (· ≫ G.obj.map (adj.unit.app V₂.unop).op)
                  (β.hom.naturality (L.map ψ.unop).op)).trans <| (assoc ..).trans <|
                cA (β.hom.app (op (L.obj V₁.unop)) ≫ ·)
                  ((G.obj.map_comp ..).symm.trans <| (cA G.obj.map (op_comp ..).symm).trans <|
                  (cA (fun θ : _ ⟶ _ ↦ G.obj.map θ.op) (adj.unit.naturality ψ.unop).symm).trans <|
                  (cA G.obj.map (op_comp ..)).trans (G.obj.map_comp ..)) |>.trans (assoc ..).symm⟩⟩
            left_inv := fun α ↦ sh_ext fun V ↦
              (assoc ..).trans <| (cA (F.obj.map (adj.counit.app (L.obj V.unop)).op ≫ ·)
                (α.hom.naturality (adj.unit.app V.unop).op).symm).trans <| (assoc ..).symm.trans <|
              (cA (· ≫ α.hom.app V) ((F.obj.map_comp ..).symm.trans <|
                (cA F.obj.map (op_comp ..).symm).trans <|
                (cA (fun θ : _ ⟶ _ ↦ F.obj.map θ.op) (adj.left_triangle_components V.unop)).trans <|
                (cA F.obj.map op_id).trans (F.obj.map_id _))).trans (id_comp _)
            right_inv := fun β ↦ sh_ext fun U ↦
              (assoc ..).symm.trans <| (cA (· ≫ G.obj.map (adj.unit.app (u.obj U.unop)).op)
                (β.hom.naturality (adj.counit.app U.unop).op)).trans <| (assoc ..).trans <|
              (cA (β.hom.app U ≫ ·) ((G.obj.map_comp ..).symm.trans <|
                (cA G.obj.map (op_comp ..).symm).trans <|
                (cA (fun θ : _ ⟶ _ ↦ G.obj.map θ.op)
                  (adj.right_triangle_components U.unop)).trans <|
                (cA G.obj.map op_id).trans (G.obj.map_id _))).trans (comp_id _) }
        homEquiv_naturality_left_symm := fun _ _ ↦ sh_ext fun _ ↦ assoc ..
        homEquiv_naturality_right := fun _ _ ↦ sh_ext fun _ ↦ (assoc ..).symm }
  adjR.leftAdjointUniq (u.sheafAdjunctionContinuous M JZ JW)

omit [IsOpenImmersion j] in include hj in
private lemma openRange_of_hom {U₁ U₂ : ESite H Z ρZ} (ψ : U₁ ⟶ U₂)
    (h₂ : Set.range U₂.toEtale.hom ⊆ Set.range j) : Set.range U₁.toEtale.hom ⊆ Set.range j := by
  rintro _ ⟨x, rfl⟩
  have h1 : (U₁.toEtale.hom ≫ (ρZ ψ.groupElem).asIso.hom) x = U₂.toEtale.hom (ψ.left x) :=
    cA (fun θ : U₁.toEtale.left ⟶ Z ↦ θ x) ψ.w
  obtain ⟨w, hw⟩ := h₂ ⟨ψ.left x, rfl⟩
  refine ⟨(ρW ψ.groupElem⁻¹).asIso.hom w, ?_⟩
  have h2 : j ((ρW ψ.groupElem⁻¹).asIso.hom w) = (ρZ ψ.groupElem⁻¹).asIso.hom (j w) :=
    cA (fun θ : W ⟶ Z ↦ θ w) (hj ψ.groupElem⁻¹)
  have h3 : (ρZ ψ.groupElem⁻¹).asIso.hom ((ρZ ψ.groupElem).asIso.hom (U₁.toEtale.hom x)) =
      U₁.toEtale.hom x := by
    change (U₁.toEtale.hom ≫ (ρZ ψ.groupElem).asIso.hom ≫ (ρZ ψ.groupElem⁻¹).asIso.hom) x = _
    rw [aut_hom_comp, inv_mul_cancel, aut_hom_one, comp_id]
  exact h2.trans ((hw.trans h1.symm) ▸ h3)

private def openLiftObj (ρW : H →* Aut W) (U : ESite H Z ρZ)
    (hU : Set.range U.toEtale.hom ⊆ Set.range j) : ESite H W ρW :=
  have : Etale (IsOpenImmersion.lift j U.toEtale.hom hU) :=
    have : Etale (IsOpenImmersion.lift j U.toEtale.hom hU ≫ j) := by
      rw [IsOpenImmersion.lift_fac]; exact U.toEtale.prop
    Etale.of_comp _ j
  ⟨Scheme.Etale.mk (IsOpenImmersion.lift j U.toEtale.hom hU)⟩

private def openLiftHom {U₁ U₂ : ESite H Z ρZ} (ψ : U₁ ⟶ U₂)
    (h₁ : Set.range U₁.toEtale.hom ⊆ Set.range j) (h₂ : Set.range U₂.toEtale.hom ⊆ Set.range j) :
    openLiftObj j ρW U₁ h₁ ⟶ openLiftObj j ρW U₂ h₂ where
  groupElem := ψ.groupElem; left := ψ.left
  w := (cancel_mono j).mp <| by
    change (IsOpenImmersion.lift j U₁.toEtale.hom h₁ ≫ (ρW ψ.groupElem).asIso.hom) ≫ j =
      (ψ.left ≫ IsOpenImmersion.lift j U₂.toEtale.hom h₂) ≫ j
    rw [assoc, hj, ← assoc, IsOpenImmersion.lift_fac, assoc, IsOpenImmersion.lift_fac, ψ.w]

private def equivExtendByZeroPre (Λ : Type u) [CommRing Λ] :
    ((ESite H W ρW)ᵒᵖ ⥤ ModuleCat.{u} Λ) ⥤ ((ESite H Z ρZ)ᵒᵖ ⥤ ModuleCat.{u} Λ) where
  obj G :=
    { obj := fun U ↦ ModuleCat.of Λ (∀ h : PLift (Set.range U.unop.toEtale.hom ⊆ Set.range j),
        G.obj (op (openLiftObj j ρW U.unop h.down)))
      map := fun {V U} ψ ↦ ModuleCat.ofHom
        { toFun := fun f hU ↦ by
            classical
            exact if hV : Set.range V.unop.toEtale.hom ⊆ Set.range j then
              (G.map (openLiftHom j hj ψ.unop hU.down hV).op).hom (f ⟨hV⟩) else 0
          map_add' := fun f g ↦ funext fun hU ↦ by
            classical dsimp only; split_ifs with hV; · exact map_add _ (f ⟨hV⟩) (g ⟨hV⟩)
            · simp
          map_smul' := fun r f ↦ funext fun hU ↦ by
            classical dsimp only; split_ifs with hV; · exact map_smul _ r (f ⟨hV⟩)
            · simp }
      map_id := fun U ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ funext fun hU ↦ by
        classical
        change (if h : Set.range U.unop.toEtale.hom ⊆ Set.range j then _ else 0) = f hU
        split_ifs with hV
        · have hi : openLiftHom j hj (𝟙 U).unop hU.down hV = 𝟙 _ :=
            EquivEtaleHom.hom_ext H W ρW rfl rfl
          exact (cH (cA (fun θ : _ ⟶ _ ↦ G.map θ.op) hi) (f ⟨hV⟩)).trans (mod_map_id G (f ⟨hV⟩))
        · exact absurd hU.down hV
      map_comp := fun {W' V U} ψ₂ ψ₁ ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦
        funext fun hU ↦ by
          classical
          change (if h : Set.range W'.unop.toEtale.hom ⊆ Set.range j then _ else 0) =
            if hV : Set.range V.unop.toEtale.hom ⊆ Set.range j then
              (G.map _).hom (if hW : Set.range W'.unop.toEtale.hom ⊆ Set.range j then _ else 0)
            else 0
          split_ifs with hW hV
          · have hc : openLiftHom j hj (ψ₂ ≫ ψ₁).unop hU.down hW =
                openLiftHom j hj ψ₁.unop hU.down hV ≫ openLiftHom j hj ψ₂.unop hV hW :=
              EquivEtaleHom.hom_ext H W ρW rfl rfl
            exact (cH (cA (fun θ : _ ⟶ _ ↦ G.map θ.op) hc) (f ⟨hW⟩)).trans
              (mod_map_comp G _ _ (f ⟨hW⟩)).symm
          · exact absurd (openRange_of_hom j hj ψ₂.unop hW) hV
          · exact (map_zero _).symm
          · rfl }
  map {G₁ G₂} α :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun f hU ↦ (α.app (op (openLiftObj j ρW U.unop hU.down))).hom (f hU)
          map_add' := fun _ _ ↦ funext fun _ ↦ map_add ..
          map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul .. }
      naturality := fun {V U} ψ ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ funext fun hU ↦ by
        classical
        change (α.app (op (openLiftObj j ρW U.unop hU.down))).hom
            (if hV : Set.range V.unop.toEtale.hom ⊆ Set.range j then _ else 0) =
          if hV : Set.range V.unop.toEtale.hom ⊆ Set.range j then _ else 0
        split_ifs with hV
        · exact cH (α.naturality (openLiftHom j hj ψ.unop hU.down hV).op) (f ⟨hV⟩)
        · exact map_zero _ }
  map_id _ := NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    funext fun _ ↦ rfl
  map_comp _ _ := NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    funext fun _ ↦ rfl

private def openLiftIsoL (U : ESite H Z ρZ) (hU : Set.range U.toEtale.hom ⊆ Set.range j) :
    (equivOpenIncl j hj).obj (openLiftObj j ρW U hU) ≅ U where
  hom := ⟨1, 𝟙 U.toEtale.left,
    (cA (· ≫ (ρZ 1).asIso.hom) (IsOpenImmersion.lift_fac j U.toEtale.hom hU)).trans <|
      (cA (U.toEtale.hom ≫ ·) (aut_hom_one ρZ)).trans <| (comp_id _).trans (id_comp _).symm⟩
  inv := ⟨1, 𝟙 U.toEtale.left,
    (cA (U.toEtale.hom ≫ ·) (aut_hom_one ρZ)).trans <| (comp_id _).trans <|
      (id_comp U.toEtale.hom).symm.trans <|
        cA (𝟙 U.toEtale.left ≫ ·) (IsOpenImmersion.lift_fac j U.toEtale.hom hU).symm⟩
  hom_inv_id := EquivEtaleHom.hom_ext H Z ρZ (mul_one _) (id_comp _)
  inv_hom_id := EquivEtaleHom.hom_ext H Z ρZ (mul_one _) (id_comp _)

private lemma openRangeL (V : ESite H W ρW) :
    Set.range ((equivOpenIncl j hj).obj V).toEtale.hom ⊆ Set.range j :=
  fun _ ⟨x, hx⟩ ↦ ⟨V.toEtale.hom x, hx⟩

private def openBackIsoL (V : ESite H W ρW) :
    openLiftObj j ρW ((equivOpenIncl j hj).obj V) (openRangeL j hj V) ≅ V where
  hom := ⟨1, 𝟙 V.toEtale.left, (cancel_mono j).mp <|
    (assoc ..).trans <| (cA (_ ≫ ·) (hj 1)).trans <| (assoc ..).symm.trans <|
      (cA (· ≫ (ρZ 1).asIso.hom) (IsOpenImmersion.lift_fac j (V.toEtale.hom ≫ j) _)).trans <|
      (cA (_ ≫ ·) (aut_hom_one ρZ)).trans <| (comp_id _).trans <|
        cA (· ≫ j) (id_comp V.toEtale.hom).symm⟩
  inv := ⟨1, 𝟙 V.toEtale.left, (cancel_mono j).mp <|
    (assoc ..).trans <| (cA (_ ≫ ·) (hj 1)).trans <| (cA (_ ≫ ·) (aut_hom_one ρZ)).trans <|
      (comp_id _).trans <| (id_comp (V.toEtale.hom ≫ j)).symm.trans <|
        (cA (𝟙 V.toEtale.left ≫ ·) (IsOpenImmersion.lift_fac j (V.toEtale.hom ≫ j) _).symm).trans
          (assoc ..).symm⟩
  hom_inv_id := EquivEtaleHom.hom_ext H W ρW (mul_one _) (id_comp _)
  inv_hom_id := EquivEtaleHom.hom_ext H W ρW (mul_one _) (id_comp _)

private def preAdjTo (Λ : Type u) [CommRing Λ]
    {G : (ESite H W ρW)ᵒᵖ ⥤ ModuleCat.{u} Λ} {F : (ESite H Z ρZ)ᵒᵖ ⥤ ModuleCat.{u} Λ}
    (α : (equivExtendByZeroPre j hj Λ).obj G ⟶ F) :
    G ⟶ (equivOpenIncl j hj).op ⋙ F where
  app V := ModuleCat.ofHom
    { toFun := fun x ↦ (α.app (op ((equivOpenIncl j hj).obj V.unop))).hom fun _ ↦
        (G.map (openBackIsoL j hj V.unop).hom.op).hom x
      map_add' := fun x y ↦
        (cA (α.app (op ((equivOpenIncl j hj).obj V.unop))).hom <| funext fun _ ↦
          map_add (G.map (openBackIsoL j hj V.unop).hom.op).hom x y).trans (map_add ..)
      map_smul' := fun r x ↦
        (cA (α.app (op ((equivOpenIncl j hj).obj V.unop))).hom <| funext fun _ ↦
          map_smul (G.map (openBackIsoL j hj V.unop).hom.op).hom r x).trans
            ((α.app (op ((equivOpenIncl j hj).obj V.unop))).hom.map_smul r _) }
  naturality {V₁ V₂} ψ := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    let L := equivOpenIncl j hj; let backL := openBackIsoL j hj; let rangeL := openRangeL j hj
    have hn := cH (α.naturality (L.map ψ.unop).op) (fun _ ↦ (G.map (backL V₁.unop).hom.op).hom x)
    have hc : openLiftHom j hj (L.map ψ.unop) (rangeL V₂.unop) (rangeL V₁.unop) ≫
        (backL V₁.unop).hom = (backL V₂.unop).hom ≫ ψ.unop :=
      EquivEtaleHom.hom_ext H W ρW ((one_mul _).trans (mul_one _).symm)
        ((comp_id ψ.unop.left).trans (id_comp ψ.unop.left).symm)
    refine (cA (α.app (op (L.obj V₂.unop))).hom <| funext fun h ↦ ?_).trans hn
    classical
    refine (mod_map_comp G (backL V₂.unop).hom ψ.unop x).trans ?_
    change (G.map ((backL V₂.unop).hom ≫ ψ.unop).op).hom x =
      if hV : Set.range (L.obj V₁.unop).toEtale.hom ⊆ Set.range j then _ else 0
    split_ifs with hV
    · exact (cH (cA (fun θ : _ ⟶ _ ↦ G.map θ.op) hc.symm) x).trans (mod_map_comp G _ _ x).symm
    · exact absurd (rangeL V₁.unop) hV

private def preAdjInv (Λ : Type u) [CommRing Λ]
    {G : (ESite H W ρW)ᵒᵖ ⥤ ModuleCat.{u} Λ} {F : (ESite H Z ρZ)ᵒᵖ ⥤ ModuleCat.{u} Λ}
    (β : G ⟶ (equivOpenIncl j hj).op ⋙ F) :
    (equivExtendByZeroPre j hj Λ).obj G ⟶ F where
  app U := ModuleCat.ofHom
    { toFun := fun f ↦ by
        classical
        exact if hU : Set.range U.unop.toEtale.hom ⊆ Set.range j then
          (F.map (openLiftIsoL j hj U.unop hU).inv.op).hom
            ((β.app (op (openLiftObj j ρW U.unop hU))).hom (f ⟨hU⟩)) else 0
      map_add' := fun f g ↦ by
        classical dsimp only; split_ifs with hU; · rw [Pi.add_apply, map_add, map_add]
        · simp
      map_smul' := fun r f ↦ by
        classical dsimp only; split_ifs with hU; · rw [Pi.smul_apply, map_smul, map_smul]; rfl
        · simp }
  naturality {U₁ U₂} ψ := ModuleCat.hom_ext <| LinearMap.ext fun f ↦ by
    let L := equivOpenIncl j hj; let liftL := openLiftIsoL j hj
    classical
    change (if h₂ : Set.range U₂.unop.toEtale.hom ⊆ Set.range j then
        (F.map (liftL U₂.unop h₂).inv.op).hom
          ((β.app (op (openLiftObj j ρW U₂.unop h₂))).hom
            (if h₁ : Set.range U₁.unop.toEtale.hom ⊆ Set.range j then
              (G.map (openLiftHom j hj ψ.unop h₂ h₁).op).hom (f ⟨h₁⟩) else 0))
        else 0) =
      (F.map ψ).hom (if h₁ : Set.range U₁.unop.toEtale.hom ⊆ Set.range j then
        (F.map (liftL U₁.unop h₁).inv.op).hom
          ((β.app (op (openLiftObj j ρW U₁.unop h₁))).hom (f ⟨h₁⟩)) else 0)
    by_cases h₁ : Set.range U₁.unop.toEtale.hom ⊆ Set.range j
    · have h₂ := openRange_of_hom j hj ψ.unop h₁
      simp only [h₁, h₂, ↓reduceDIte]
      have hβ := cH (β.naturality (openLiftHom j hj ψ.unop h₂ h₁).op) (f ⟨h₁⟩)
      have hsq : (liftL U₂.unop h₂).inv ≫ L.map (openLiftHom j hj ψ.unop h₂ h₁) =
          ψ.unop ≫ (liftL U₁.unop h₁).inv :=
        EquivEtaleHom.hom_ext H Z ρZ ((mul_one _).trans (one_mul _).symm)
          ((id_comp _).trans (comp_id _).symm)
      exact (cA (F.map (liftL U₂.unop h₂).inv.op).hom hβ).trans <|
        (mod_map_comp F (liftL U₂.unop h₂).inv _ _).trans <|
        (cH (cA (fun θ : _ ⟶ _ ↦ F.map θ.op) hsq) _).trans
          (mod_map_comp F ψ.unop (liftL U₁.unop h₁).inv _).symm
    · simp only [h₁, ↓reduceDIte, map_zero]; split_ifs <;> rfl

private lemma preAdj_left_inv (Λ : Type u) [CommRing Λ]
    {G : (ESite H W ρW)ᵒᵖ ⥤ ModuleCat.{u} Λ} {F : (ESite H Z ρZ)ᵒᵖ ⥤ ModuleCat.{u} Λ}
    (α : (equivExtendByZeroPre j hj Λ).obj G ⟶ F) :
    preAdjInv j hj Λ (preAdjTo j hj Λ α) = α := NatTrans.ext <| funext fun U ↦
  ModuleCat.hom_ext <| LinearMap.ext fun f ↦ by
    let L := equivOpenIncl j hj; let liftL := openLiftIsoL j hj
    let rangeL := openRangeL j hj; let backL := openBackIsoL j hj
    classical
    change (if hU : Set.range U.unop.toEtale.hom ⊆ Set.range j then _ else 0) = (α.app U).hom f
    split_ifs with hU
    · let fL : ((equivExtendByZeroPre j hj Λ).obj G).obj
          (op (L.obj (openLiftObj j ρW U.unop hU))) :=
        fun _ ↦ (G.map (backL (openLiftObj j ρW U.unop hU)).hom.op).hom (f ⟨hU⟩)
      have hn := cH (α.naturality (liftL U.unop hU).inv.op) fL
      have hmap : (((equivExtendByZeroPre j hj Λ).obj G).map (liftL U.unop hU).inv.op).hom fL =
          f := funext fun h ↦ by
        change (if hV : Set.range (L.obj (openLiftObj j ρW U.unop hU)).toEtale.hom ⊆
            Set.range j then _ else 0) = f h
        split_ifs with hV
        · have h1 : openLiftHom j hj (liftL U.unop hU).inv h.down hV ≫
              (backL (openLiftObj j ρW U.unop hU)).hom = 𝟙 _ :=
            EquivEtaleHom.hom_ext H W ρW (mul_one _) (id_comp (𝟙 U.unop.toEtale.left))
          exact (mod_map_comp G _ _ (f ⟨hU⟩)).trans <|
            (cH (cA (fun θ : _ ⟶ _ ↦ G.map θ.op) h1) (f ⟨hU⟩)).trans (mod_map_id G _)
        · exact absurd (rangeL _) hV
      exact hn.symm.trans (cA (α.app U).hom hmap)
    · have hf0 : f = 0 := funext fun h ↦ absurd h.down hU
      rw [hf0, map_zero]

private lemma preAdj_right_inv (Λ : Type u) [CommRing Λ]
    {G : (ESite H W ρW)ᵒᵖ ⥤ ModuleCat.{u} Λ} {F : (ESite H Z ρZ)ᵒᵖ ⥤ ModuleCat.{u} Λ}
    (β : G ⟶ (equivOpenIncl j hj).op ⋙ F) :
    preAdjTo j hj Λ (preAdjInv j hj Λ β) = β := NatTrans.ext <| funext fun V ↦
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    let L := equivOpenIncl j hj; let liftL := openLiftIsoL j hj
    let rangeL := openRangeL j hj; let backL := openBackIsoL j hj
    classical
    change (if h : Set.range (L.obj V.unop).toEtale.hom ⊆ Set.range j then _ else 0) =
      (β.app V).hom x
    split_ifs with hV
    · have hβ := cH (β.naturality (backL V.unop).hom.op) x
      have hli : (liftL (L.obj V.unop) hV).inv ≫ L.map (backL V.unop).hom = 𝟙 (L.obj V.unop) :=
        EquivEtaleHom.hom_ext H Z ρZ (mul_one _) (id_comp (𝟙 V.unop.toEtale.left))
      exact (cA (F.map (liftL (L.obj V.unop) hV).inv.op).hom hβ).trans <|
        (mod_map_comp F (liftL (L.obj V.unop) hV).inv (L.map (backL V.unop).hom) _).trans <|
        (cH (cA (fun θ : _ ⟶ _ ↦ F.map θ.op) hli) _).trans (mod_map_id F _)
    · exact absurd (rangeL V.unop) hV

private def equivExtendByZeroPreAdj (Λ : Type u) [CommRing Λ] :
    equivExtendByZeroPre j hj Λ ⊣ (Functor.whiskeringLeft _ _ (ModuleCat.{u} Λ)).obj
      (equivOpenIncl j hj).op :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := preAdjTo j hj Λ, invFun := preAdjInv j hj Λ
          left_inv := preAdj_left_inv j hj Λ, right_inv := preAdj_right_inv j hj Λ }
      homEquiv_naturality_left_symm := fun {G₁ G₂ F} γ β ↦ NatTrans.ext <| funext fun U ↦
        ModuleCat.hom_ext <| LinearMap.ext fun f ↦ by
          classical
          change (if hU : Set.range U.unop.toEtale.hom ⊆ Set.range j then _ else 0) =
            (if hU : Set.range U.unop.toEtale.hom ⊆ Set.range j then _ else 0)
          split_ifs <;> rfl
      homEquiv_naturality_right := fun {G F₁ F₂} α δ ↦ NatTrans.ext <| funext fun V ↦
        ModuleCat.hom_ext <| LinearMap.ext fun x ↦ rfl }

private lemma equivExtendByZeroPreAdj_symm_id_apply (Λ : Type u) [CommRing Λ]
    (F : (ESite H Z ρZ)ᵒᵖ ⥤ ModuleCat.{u} Λ) (U : ESite H Z ρZ)
    (hU : Set.range U.toEtale.hom ⊆ Set.range j)
    (f : ((equivExtendByZeroPre j hj Λ).obj ((equivOpenIncl j hj).op ⋙ F)).obj (op U)) :
    ((((equivExtendByZeroPreAdj j hj Λ).homEquiv _ F).symm (𝟙 _)).app (op U)).hom f =
      (F.map (openLiftIsoL j hj U hU).inv.op).hom (f ⟨hU⟩) := by
  classical
  rw [equivExtendByZeroPreAdj, Adjunction.mkOfHomEquiv_homEquiv]
  change (if h : Set.range U.toEtale.hom ⊆ Set.range j then _ else 0) = _
  simp only [hU, ↓reduceDIte]; rfl

/-- **Equivariant Extension by Zero `j_!`** for an equivariant open immersion `j : W ⟶ Z`. -/
def equivExtendByZero (Λ : Type u) [CommRing Λ] :
    EquivModSheaf H W ρW Λ ⥤ EquivModSheaf H Z ρZ Λ :=
  sheafToPresheaf (ETop H W ρW) (ModuleCat.{u} Λ) ⋙ equivExtendByZeroPre j hj Λ ⋙
    presheafToSheaf (ETop H Z ρZ) (ModuleCat.{u} Λ)

/-- Adjunction `j_! ⊣ j^*` on `EquivModSheaf` for an equivariant open immersion `j : W ⟶ Z`. -/
def equivExtendByZeroAdj (Λ : Type u) [CommRing Λ] :
    equivExtendByZero j hj Λ ⊣ (equivBaseChangeFunctor j hj).sheafPullback (ModuleCat.{u} Λ)
      (equivEtaleTopology H Z ρZ) (equivEtaleTopology H W ρW) :=
  let JW := ETop H W ρW; let JZ := ETop H Z ρZ; let M := ModuleCat.{u} Λ
  let L := equivOpenIncl j hj; let eR := equivOpenRestrictIsoPullback j hj Λ
  let shAdj := sheafificationAdjunction JZ M; let preAdj := equivExtendByZeroPreAdj j hj Λ
  let toF {G : ModSh H W ρW Λ} {F : ModSh H Z ρZ Λ}
      (α : (equivExtendByZero j hj Λ).obj G ⟶ F) :
      G ⟶ ((EBC j hj).sheafPullback M JZ JW).obj F :=
    (⟨preAdj.homEquiv G.obj F.obj (shAdj.homEquiv _ F α)⟩ :
      G ⟶ (L.sheafPushforwardContinuous M JW JZ).obj F) ≫ eR.hom.app F
  let invF {G : ModSh H W ρW Λ} {F : ModSh H Z ρZ Λ}
      (β : G ⟶ ((EBC j hj).sheafPullback M JZ JW).obj F) :
      (equivExtendByZero j hj Λ).obj G ⟶ F :=
    (shAdj.homEquiv _ F).symm ((preAdj.homEquiv G.obj F.obj).symm (β ≫ eR.inv.app F).hom)
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        { toFun := toF, invFun := invF
          left_inv := fun α ↦ by
            have h1 : (toF α ≫ eR.inv.app F).hom =
                preAdj.homEquiv G.obj F.obj (shAdj.homEquiv _ F α) := by
              change ((⟨preAdj.homEquiv G.obj F.obj (shAdj.homEquiv _ F α)⟩ :
                G ⟶ (L.sheafPushforwardContinuous M JW JZ).obj F) ≫ eR.hom.app F ≫
                eR.inv.app F).hom = _
              rw [Iso.hom_inv_id_app, comp_id]
            exact (cA (shAdj.homEquiv _ F).symm <| (cA (preAdj.homEquiv G.obj F.obj).symm h1).trans
              ((preAdj.homEquiv G.obj F.obj).symm_apply_apply _)).trans
              ((shAdj.homEquiv _ F).symm_apply_apply α)
          right_inv := fun β ↦ by
            have h1 : preAdj.homEquiv G.obj F.obj (shAdj.homEquiv _ F (invF β)) =
                (β ≫ eR.inv.app F).hom :=
              (cA (preAdj.homEquiv G.obj F.obj) ((shAdj.homEquiv _ F).apply_symm_apply _)).trans
                ((preAdj.homEquiv G.obj F.obj).apply_symm_apply _)
            have h2 : (⟨preAdj.homEquiv G.obj F.obj (shAdj.homEquiv _ F (invF β))⟩ :
                G ⟶ (L.sheafPushforwardContinuous M JW JZ).obj F) = β ≫ eR.inv.app F :=
              ObjectProperty.hom_ext _ h1
            exact (cA (· ≫ eR.hom.app F) h2).trans <| (assoc ..).trans <|
              (cA (β ≫ ·) (eR.inv_hom_id_app F)).trans (comp_id β) }
      homEquiv_naturality_left_symm := fun {G₁ G₂ F} g β ↦
        (cA (shAdj.homEquiv _ F).symm
          (preAdj.homEquiv_naturality_left_symm g.hom (β ≫ eR.inv.app F).hom)).trans
          (shAdj.homEquiv_naturality_left_symm ((equivExtendByZeroPre j hj Λ).map g.hom) _)
      homEquiv_naturality_right := fun {G F₁ F₂} α h ↦ by
        have h1 : preAdj.homEquiv G.obj F₂.obj (shAdj.homEquiv _ F₂ (α ≫ h)) =
            ((⟨preAdj.homEquiv G.obj F₁.obj (shAdj.homEquiv _ F₁ α)⟩ :
              G ⟶ (L.sheafPushforwardContinuous M JW JZ).obj F₁) ≫
              (L.sheafPushforwardContinuous M JW JZ).map h).hom :=
          (cA (preAdj.homEquiv G.obj F₂.obj) (shAdj.homEquiv_naturality_right α h)).trans
            (preAdj.homEquiv_naturality_right _ h.hom)
        have h2 : (⟨preAdj.homEquiv G.obj F₂.obj (shAdj.homEquiv _ F₂ (α ≫ h))⟩ :
            G ⟶ (L.sheafPushforwardContinuous M JW JZ).obj F₂) =
            (⟨preAdj.homEquiv G.obj F₁.obj (shAdj.homEquiv _ F₁ α)⟩ :
              G ⟶ (L.sheafPushforwardContinuous M JW JZ).obj F₁) ≫
            (L.sheafPushforwardContinuous M JW JZ).map h := ObjectProperty.hom_ext _ h1
        exact (cA (· ≫ eR.hom.app F₂) h2).trans <| (assoc ..).trans <|
          (cA (_ ≫ ·) (eR.hom.naturality h)).trans (assoc ..).symm }

instance additive_equivExtendByZero (Λ : Type u) [CommRing Λ] :
    (equivExtendByZero j hj Λ).Additive := (equivExtendByZeroAdj j hj Λ).left_adjoint_additive

instance preservesFiniteColimits_equivExtendByZero (Λ : Type u) [CommRing Λ] :
    PreservesFiniteColimits (equivExtendByZero j hj Λ) :=
  (equivExtendByZeroAdj j hj Λ).leftAdjoint_preservesColimits.{0, 0}.preservesFiniteColimits

private lemma preservesLimits_equivExtendByZeroPre (Λ : Type u) [CommRing Λ] :
    PreservesLimitsOfSize.{0, 0} (equivExtendByZeroPre j hj Λ) := ⟨fun {J} _ ↦ ⟨fun {K} ↦
  ⟨fun {c} hc ↦ ⟨evaluationJointlyReflectsLimits _ fun (U : (ESite H Z ρZ)ᵒᵖ) ↦ by
    by_cases hU : Set.range U.unop.toEtale.hom ⊆ Set.range j
    · let evW := (evaluation (ESite H W ρW)ᵒᵖ (ModuleCat.{u} Λ)).obj
        (op (openLiftObj j ρW U.unop hU))
      let evZ := (evaluation (ESite H Z ρZ)ᵒᵖ (ModuleCat.{u} Λ)).obj U
      let eIso : equivExtendByZeroPre j hj Λ ⋙ evZ ≅ evW :=
        NatIso.ofComponents (fun G ↦ LinearEquiv.toModuleIso
          { toFun := fun f ↦ f ⟨hU⟩, invFun := fun x _ ↦ x
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ funext fun _ ↦ rfl, right_inv := fun _ ↦ rfl }) fun _ ↦ rfl
      have : PreservesLimit K (equivExtendByZeroPre j hj Λ ⋙ evZ) :=
        preservesLimit_of_natIso K eIso.symm
      exact isLimitOfPreserves (equivExtendByZeroPre j hj Λ ⋙ evZ) hc
    · exact { lift := fun _ ↦ 0
              fac := fun _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
                funext fun h ↦ absurd h.down hU
              uniq := fun _ _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
                funext fun h ↦ absurd h.down hU }⟩⟩⟩⟩

instance preservesFiniteLimits_equivExtendByZero (Λ : Type u) [CommRing Λ] :
    PreservesFiniteLimits (equivExtendByZero j hj Λ) :=
  have : PreservesFiniteLimits (equivExtendByZeroPre j hj Λ) :=
    preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} _ fun _ _ _ ↦
      (preservesLimits_equivExtendByZeroPre j hj Λ).preservesLimitsOfShape
  comp_preservesFiniteLimits (S2P (ETop H W ρW) (ModuleCat.{u} Λ))
    (equivExtendByZeroPre j hj Λ ⋙ presheafToSheaf (ETop H Z ρZ) (ModuleCat.{u} Λ))

/-- Outside `Set.range j`, the geometric stalk of `j_! G` vanishes. -/
theorem isZero_equivStalk_extendByZero_of_notMem (Λ : Type u) [CommRing Λ]
    (G : EquivModSheaf H W ρW Λ) (z : Z) (hz : z ∉ Set.range j) :
    IsZero ((equivStalk H Z ρZ Λ z).obj ((equivExtendByZero j hj Λ).obj G)) := by
  let M := ModuleCat.{u} Λ; let Φ₀ := smallEtaleGeomPt Z z; let Φ := equivGeomPoint H Z ρZ z
  let P := (equivExtendByZeroPre j hj Λ).obj G.obj
  let e1 : Φ.sheafFiber.obj ((presheafToSheaf (ETop H Z ρZ) M).obj P) ≅
      Φ₀.presheafFiber.obj ((forgetActionFunctor H Z ρZ).op ⋙ P) :=
    (Φ.presheafToSheafCompSheafFiberIso M).app P ≪≫
      (Φ₀.presheafFiberMapIso (forgetActionFunctor H Z ρZ) (ETop H Z ρZ) M).app P
  refine IsZero.of_iso ?_ e1
  rw [IsZero.iff_id_eq_zero]
  refine Φ₀.presheafFiber_hom_ext fun U u ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ ?_
  have hnot : ¬ Set.range U.hom ⊆ Set.range j := fun hsub ↦
    let p0 : Spec (.of (SeparableClosure (Z.residueField z))) := default
    hz (hsub ⟨u.left p0, (cA (fun θ : Spec _ ⟶ Z ↦ θ p0) (Over.w u)).trans
      (smallEtaleGeomPt_base Z z)⟩)
  have hf0 : f = 0 := funext fun h ↦ absurd h.down hnot
  rw [hf0, map_zero, map_zero]

private lemma isIso_presheafFiber_extendByZero_counit (Λ : Type u) [CommRing Λ]
    (F : EquivModSheaf H Z ρZ Λ) (z : Z) (hz : z ∈ Set.range j)
    (εF : ((forgetActionFunctor H Z ρZ).op ⋙ (equivExtendByZeroPre j hj Λ).obj
        (((equivOpenIncl j hj).sheafPushforwardContinuous (ModuleCat.{u} Λ)
          (ETop H W ρW) (ETop H Z ρZ)).obj F).obj) ⟶
      ((forgetActionFunctor H Z ρZ).op ⋙ F.obj))
    (hεF : ∀ (U : Z.Etale) (hU : Set.range U.hom ⊆ Set.range j) (f),
      (εF.app (op U)).hom f = (F.obj.map (openLiftIsoL j hj ⟨U⟩ hU).inv.op).hom (f ⟨hU⟩)) :
    IsIso ((smallEtaleGeomPt Z z).presheafFiber.map εF) := by
  let Φ₀ := smallEtaleGeomPt Z z; let L := equivOpenIncl j hj
  let G₀ := (L.sheafPushforwardContinuous (ModuleCat.{u} Λ) (ETop H W ρW) (ETop H Z ρZ)).obj F
  let P₁ := (forgetActionFunctor H Z ρZ).op ⋙ (equivExtendByZeroPre j hj Λ).obj G₀.obj
  let P₂ := (forgetActionFunctor H Z ρZ).op ⋙ F.obj
  let zbar : Spec (.of (SeparableClosure (Z.residueField z))) ⟶ Z :=
    (SpecToEquivOfField (SeparableClosure (Z.residueField z)) Z).symm
      ⟨z, CommRingCat.ofHom (algebraMap (Z.residueField z) _)⟩
  have hsub : Set.range zbar ⊆ Set.range j := by
    rintro _ ⟨a, rfl⟩; rw [Subsingleton.elim a default, smallEtaleGeomPt_base Z z]; exact hz
  let wbar : Spec (.of (SeparableClosure (Z.residueField z))) ⟶ W :=
    IsOpenImmersion.lift j zbar hsub
  have hwbar : wbar ≫ j = zbar := IsOpenImmersion.lift_fac j zbar hsub
  let UW (U : Z.Etale) : Z.Etale :=
    have : Etale (pullback.snd U.hom j) := MorphismProperty.pullback_snd U.hom j U.prop
    Scheme.Etale.mk (pullback.snd U.hom j ≫ j)
  let pU (U : Z.Etale) : UW U ⟶ U := mkEtaleHom Z (pullback.fst U.hom j) pullback.condition
  let hUW (U : Z.Etale) : Set.range (UW U).hom ⊆ Set.range j :=
    fun _ ⟨x, hx⟩ ↦ ⟨pullback.snd U.hom j x, hx⟩
  let uW (U : Z.Etale) (u : Φ₀.fiber.obj U) : Φ₀.fiber.obj (UW U) :=
    Over.homMk (pullback.lift u.left wbar ((Over.w u).trans hwbar.symm))
      ((pullback.lift_snd_assoc _ _ _ j).trans hwbar)
  let liftSec (U : Z.Etale) : P₂.obj (op U) ⟶ P₁.obj (op (UW U)) := ModuleCat.ofHom
    { toFun := fun s h ↦ (F.obj.map (openLiftIsoL j hj ⟨UW U⟩ h.down).hom.op).hom
        ((P₂.map (pU U).op).hom s)
      map_add' := fun s₁ s₂ ↦ funext fun _ ↦
        (cA (F.obj.map _).hom (map_add (P₂.map (pU U).op).hom s₁ s₂)).trans (map_add ..)
      map_smul' := fun r s ↦ funext fun _ ↦
        (cA (F.obj.map _).hom (map_smul (P₂.map (pU U).op).hom r s)).trans (map_smul ..) }
  have hinv_compat : ∀ ⦃U V : Z.Etale⦄ (φ : U ⟶ V) (u : Φ₀.fiber.obj U),
      P₂.map φ.op ≫ liftSec U ≫ Φ₀.toPresheafFiber (UW U) (uW U u) P₁ =
        liftSec V ≫ Φ₀.toPresheafFiber (UW V) (uW V (Φ₀.fiber.map φ u)) P₁ := fun {U V} φ u ↦ by
    let φW : UW U ⟶ UW V := mkEtaleHom Z
      (pullback.lift (pullback.fst U.hom j ≫ φ.left) (pullback.snd U.hom j)
        ((assoc ..).trans <| (cA (_ ≫ ·) (MorphismProperty.Over.w φ)).trans pullback.condition))
      ((pullback.lift_snd_assoc _ _ _ j).trans rfl)
    have hφW : φW ≫ pU V = pU U ≫ φ := etale_hom_ext (pullback.lift_fst ..)
    have huW : Φ₀.fiber.map φW (uW U u) = uW V (Φ₀.fiber.map φ u) :=
      Over.OverMorphism.ext <| pullback.hom_ext
        ((assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_fst ..)).trans <|
          (pullback.lift_fst_assoc ..).trans (pullback.lift_fst ..).symm)
        ((assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_snd ..)).trans <|
          (pullback.lift_snd ..).trans (pullback.lift_snd ..).symm)
    have hsq : P₂.map φ.op ≫ liftSec U = liftSec V ≫ P₁.map φW.op :=
      ModuleCat.hom_ext <| LinearMap.ext fun s ↦ funext fun h ↦ by
        classical
        change _ = if hV : Set.range (UW V).hom ⊆ Set.range j then _ else 0
        split_ifs with hV
        · have hc : L.map (openLiftHom j hj ((forgetActionFunctor H Z ρZ).map φW) h.down hV) ≫
              (openLiftIsoL j hj ⟨UW V⟩ hV).hom =
              (openLiftIsoL j hj ⟨UW U⟩ h.down).hom ≫ (forgetActionFunctor H Z ρZ).map φW :=
            EquivEtaleHom.hom_ext H Z ρZ ((mul_one _).trans (one_mul _).symm)
              ((comp_id _).trans (id_comp _).symm)
          exact (cA (F.obj.map (openLiftIsoL j hj ⟨UW U⟩ h.down).hom.op).hom
            ((mod_map_comp P₂ (pU U) φ s).trans <|
              (cH (cA (fun θ : _ ⟶ _ ↦ P₂.map θ.op) hφW.symm) s).trans
                (mod_map_comp P₂ φW (pU V) s).symm)).trans <|
            (mod_map_comp F.obj (openLiftIsoL j hj ⟨UW U⟩ h.down).hom
              ((forgetActionFunctor H Z ρZ).map φW) _).trans <|
            (cH (cA (fun θ : _ ⟶ _ ↦ F.obj.map θ.op) hc.symm) _).trans
              (mod_map_comp F.obj _ (openLiftIsoL j hj ⟨UW V⟩ hV).hom _).symm
        · exact absurd (hUW V) hV
    rw [← assoc, hsq, assoc, ← huW, Φ₀.toPresheafFiber_w φW (uW U u) P₁]
  let invMap : Φ₀.presheafFiber.obj P₂ ⟶ Φ₀.presheafFiber.obj P₁ :=
    Φ₀.presheafFiberDesc (fun U u ↦ liftSec U ≫ Φ₀.toPresheafFiber (UW U) (uW U u) P₁) hinv_compat
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · refine Φ₀.presheafFiber_hom_ext fun U u ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ ?_
    classical
    by_cases hU : Set.range U.hom ⊆ Set.range j
    · have hl : (liftSec U).hom ((εF.app (op U)).hom f) = (P₁.map (pU U).op).hom f :=
        funext fun h ↦ by
          change (F.obj.map (openLiftIsoL j hj ⟨UW U⟩ h.down).hom.op).hom
            ((P₂.map (pU U).op).hom ((εF.app (op U)).hom f)) =
            if hV : Set.range U.hom ⊆ Set.range j then _ else 0
          simp only [hU, ↓reduceDIte, hεF U hU f]
          have hc : (openLiftIsoL j hj ⟨UW U⟩ h.down).hom ≫ (forgetActionFunctor H Z ρZ).map
              (pU U) ≫ (openLiftIsoL j hj ⟨U⟩ hU).inv =
              L.map (openLiftHom j hj ((forgetActionFunctor H Z ρZ).map (pU U)) h.down hU) :=
            EquivEtaleHom.hom_ext H Z ρZ ((mul_one ((1 : H) * 1)).trans (mul_one 1))
              ((id_comp _).trans (comp_id _))
          exact (cA (F.obj.map (openLiftIsoL j hj ⟨UW U⟩ h.down).hom.op).hom
            (mod_map_comp F.obj ((forgetActionFunctor H Z ρZ).map (pU U))
              (openLiftIsoL j hj ⟨U⟩ hU).inv (f ⟨hU⟩))).trans <|
            (mod_map_comp F.obj (openLiftIsoL j hj ⟨UW U⟩ h.down).hom _ (f ⟨hU⟩)).trans <|
            cH (cA (fun θ : _ ⟶ _ ↦ F.obj.map θ.op) hc) (f ⟨hU⟩)
      have hstep : (Φ₀.toPresheafFiber U u P₁ ≫ Φ₀.presheafFiber.map εF ≫ invMap).hom f =
          (Φ₀.toPresheafFiber (UW U) (uW U u) P₁).hom ((P₁.map (pU U).op).hom f) :=
        (cH ((Φ₀.toPresheafFiber_naturality_assoc εF U u invMap).trans <|
          cA (εF.app (op U) ≫ ·) (Φ₀.toPresheafFiber_presheafFiberDesc _ hinv_compat U u)) f).trans
          (cA (Φ₀.toPresheafFiber (UW U) (uW U u) P₁).hom hl)
      have hu : Φ₀.fiber.map (pU U) (uW U u) = u := Over.OverMorphism.ext (pullback.lift_fst ..)
      have hw := cH (Φ₀.toPresheafFiber_w (pU U) (uW U u) P₁) f
      rw [hu] at hw; exact hstep.trans hw
    · have hf0 : f = 0 := funext fun h ↦ absurd h.down hU
      rw [hf0, map_zero, map_zero]
  · refine Φ₀.presheafFiber_hom_ext fun U u ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦ ?_
    have hstep : (Φ₀.toPresheafFiber U u P₂ ≫ invMap ≫ Φ₀.presheafFiber.map εF).hom s =
        (Φ₀.toPresheafFiber (UW U) (uW U u) P₂).hom
          ((εF.app (op (UW U))).hom ((liftSec U).hom s)) :=
      cH ((assoc ..).symm.trans <| (cA (· ≫ Φ₀.presheafFiber.map εF)
        (Φ₀.toPresheafFiber_presheafFiberDesc _ hinv_compat U u)).trans <| (assoc ..).trans <|
          cA (liftSec U ≫ ·) (Φ₀.toPresheafFiber_naturality εF (UW U) (uW U u))) s
    have hε : (εF.app (op (UW U))).hom ((liftSec U).hom s) = (P₂.map (pU U).op).hom s :=
      (hεF (UW U) (hUW U) ((liftSec U).hom s)).trans <|
        (mod_map_comp F.obj (openLiftIsoL j hj ⟨UW U⟩ (hUW U)).inv
          (openLiftIsoL j hj ⟨UW U⟩ (hUW U)).hom _).trans <|
        (cH (cA (fun θ : _ ⟶ _ ↦ F.obj.map θ.op) (openLiftIsoL j hj ⟨UW U⟩ (hUW U)).inv_hom_id)
          _).trans (mod_map_id F.obj _)
    have hu : Φ₀.fiber.map (pU U) (uW U u) = u := Over.OverMorphism.ext (pullback.lift_fst ..)
    have hw := cH (Φ₀.toPresheafFiber_w (pU U) (uW U u) P₂) s
    rw [hu] at hw; exact (hstep.trans (cA _ hε)).trans hw

/-- Inside `Set.range j`, the counit `j_! j^* F ⟶ F` is an isomorphism on geometric stalks. -/
theorem isIso_equivStalk_extendByZero_counit_of_mem (Λ : Type u) [CommRing Λ]
    (F : EquivModSheaf H Z ρZ Λ) (z : Z) (hz : z ∈ Set.range j) :
    IsIso ((equivStalk H Z ρZ Λ z).map ((equivExtendByZeroAdj j hj Λ).counit.app F)) := by
  let M := ModuleCat.{u} Λ; let Φ₀ := smallEtaleGeomPt Z z; let Φ := equivGeomPoint H Z ρZ z
  let L := equivOpenIncl j hj; let eR := equivOpenRestrictIsoPullback j hj Λ
  let shAdj := sheafificationAdjunction (ETop H Z ρZ) M
  let preAdj := equivExtendByZeroPreAdj j hj Λ
  let G₀ : EquivModSheaf H W ρW Λ := (L.sheafPushforwardContinuous M (ETop H W ρW)
    (ETop H Z ρZ)).obj F
  let εPre : (equivExtendByZeroPre j hj Λ).obj G₀.obj ⟶ F.obj :=
    (preAdj.homEquiv G₀.obj F.obj).symm (𝟙 G₀.obj)
  have hfac : (equivExtendByZero j hj Λ).map (eR.hom.app F) ≫
      (equivExtendByZeroAdj j hj Λ).counit.app F = (shAdj.homEquiv _ F).symm εPre := by
    have hc : (equivExtendByZeroAdj j hj Λ).counit.app F =
        (shAdj.homEquiv _ F).symm ((preAdj.homEquiv _ F.obj).symm (eR.inv.app F).hom) := by
      rw [← Adjunction.homEquiv_symm_id, equivExtendByZeroAdj, Adjunction.mkOfHomEquiv_homEquiv]
      change (shAdj.homEquiv _ F).symm ((preAdj.homEquiv _ F.obj).symm
        ((𝟙 _ ≫ eR.inv.app F).hom)) = _
      rw [id_comp]
    exact (cA ((equivExtendByZero j hj Λ).map (eR.hom.app F) ≫ ·) hc).trans <|
      (shAdj.homEquiv_naturality_left_symm ((equivExtendByZeroPre j hj Λ).map (eR.hom.app F).hom)
        _).symm.trans <|
      (cA (shAdj.homEquiv _ F).symm
        (preAdj.homEquiv_naturality_left_symm (eR.hom.app F).hom (eR.inv.app F).hom).symm).trans <|
      cA (fun θ : G₀.obj ⟶ G₀.obj ↦ (shAdj.homEquiv _ F).symm
        ((preAdj.homEquiv G₀.obj F.obj).symm θ))
        (cA (fun θ : G₀ ⟶ G₀ ↦ θ.hom) (eR.hom_inv_id_app F))
  have : IsIso ((equivExtendByZero j hj Λ).map (eR.hom.app F)) :=
    CategoryTheory.Functor.map_isIso _ (eR.hom.app F)
  suffices IsIso (Φ.sheafFiber.map ((shAdj.homEquiv _ F).symm εPre)) by
    have h1 : IsIso (Φ.sheafFiber.map ((equivExtendByZero j hj Λ).map (eR.hom.app F)) ≫
        Φ.sheafFiber.map ((equivExtendByZeroAdj j hj Λ).counit.app F)) := by
      rw [← Φ.sheafFiber.map_comp, hfac]; exact this
    exact IsIso.of_isIso_comp_left
      (Φ.sheafFiber.map ((equivExtendByZero j hj Λ).map (eR.hom.app F))) _
  let εF := Functor.whiskerLeft (forgetActionFunctor H Z ρZ).op εPre
  have hnat : (Φ.presheafToSheafCompSheafFiberIso M).inv.app _ ≫
      Φ.sheafFiber.map ((shAdj.homEquiv _ F).symm εPre) = Φ.presheafFiber.map εPre := by
    change Φ.presheafFiber.map (toSheafify (ETop H Z ρZ) _) ≫
      Φ.presheafFiber.map ((shAdj.homEquiv _ F).symm εPre).hom = Φ.presheafFiber.map εPre
    rw [← Φ.presheafFiber.map_comp]
    exact cA Φ.presheafFiber.map ((shAdj.homEquiv _ F).apply_symm_apply εPre)
  have hIsoF : IsIso (Φ₀.presheafFiber.map εF) :=
    isIso_presheafFiber_extendByZero_counit j hj Λ F z hz εF
      (fun U hU f ↦ equivExtendByZeroPreAdj_symm_id_apply j hj Λ F.obj ⟨U⟩ hU f)
  let eM := Φ₀.presheafFiberMapIso (forgetActionFunctor H Z ρZ) (ETop H Z ρZ) M
  have hIsoP : IsIso (Φ.presheafFiber.map εPre) := by
    let i1 := eM.app ((equivExtendByZeroPre j hj Λ).obj G₀.obj)
    let i2 := eM.app F.obj
    have hsq : Φ.presheafFiber.map εPre ≫ i2.hom = i1.hom ≫ Φ₀.presheafFiber.map εF :=
      eM.hom.naturality εPre
    have hcomp : IsIso (Φ.presheafFiber.map εPre ≫ i2.hom) :=
      hsq.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ i1.isIso_hom hIsoF
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ i2.isIso_hom hcomp
  have : IsIso ((Φ.presheafToSheafCompSheafFiberIso M).inv.app _ ≫
      Φ.sheafFiber.map ((shAdj.homEquiv _ F).symm εPre)) := hnat.symm ▸ hIsoP
  exact IsIso.of_isIso_comp_left ((Φ.presheafToSheafCompSheafFiberIso M).inv.app _) _

end OpenExtensionByZero

section OpenClosedSES
variable {Z' Z : Scheme.{u}} {ρZ' : H →* Aut Z'} {ρZ : H →* Aut Z}

/-- Open-closed unit short complex `0 → j_! j^* 𝟙_Z → 𝟙_Z → i_* 𝟙_{Z'} → 0` on `Z`. -/
@[expose] def equivOpenClosedUnitShortComplex (i : Z' ⟶ Z) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ' h).asIso.hom ≫ i = i ≫ (ρZ h).asIso.hom) (n : ℕ) :
    ShortComplex (EquivModSheaf H Z ρZ (ZModULift.{u} n)) :=
  let j := equivOpenComplIncl i; let hj := equivOpenComplIncl_equivariant i hi
  ShortComplex.mk
    ((equivExtendByZeroAdj j hj (ZModULift.{u} n)).counit.app (𝟙_ _))
    (equivClosedUnitHom i hi n)
    (hom_ext_of_forall_equivStalk H Z ρZ (ZModULift.{u} n) fun z ↦ by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_zero]
      by_cases hz : z ∈ Set.range i
      · have hnj : z ∉ Set.range j := by rw [range_equivOpenComplIncl]; exact not_not.mpr hz
        exact (isZero_equivStalk_extendByZero_of_notMem j hj _ _ z hnj).eq_of_src _ _
      · exact (isZero_equivStalk_closedPushforward_of_notMem i hi n (𝟙_ _) z hz).eq_of_tgt _ _)

/-- **Equivariant Open-Closed Localization Short Exact Sequence**:
`0 → j_! j^* 𝟙_Z → 𝟙_Z → i_* 𝟙_{Z'} → 0` is short exact. -/
theorem shortExact_equivOpenClosedUnitShortComplex (i : Z' ⟶ Z) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ' h).asIso.hom ≫ i = i ≫ (ρZ h).asIso.hom) (n : ℕ) :
    (equivOpenClosedUnitShortComplex i hi n).ShortExact := by
  let S := equivOpenClosedUnitShortComplex i hi n
  let j := equivOpenComplIncl i; let hj := equivOpenComplIncl_equivariant i hi
  have hEx : S.Exact := (exact_iff_forall_equivStalk H Z ρZ (ZModULift.{u} n)).mpr fun z ↦ by
    let Sx := equivStalk H Z ρZ (ZModULift.{u} n) z
    by_cases hz : z ∈ Set.range i
    · have : IsIso (S.map Sx).g := isIso_equivStalk_closedUnitHom_of_mem i hi n z hz
      have hnj : z ∉ Set.range j := by rw [range_equivOpenComplIncl]; exact not_not.mpr hz
      have hf0 : (S.map Sx).f = 0 :=
        (isZero_equivStalk_extendByZero_of_notMem j hj _ _ z hnj).eq_of_src _ _
      exact ShortComplex.exact_of_g_is_cokernel _ <| CokernelCofork.IsColimit.ofπ (S.map Sx).g _
        (fun s _ ↦ inv (S.map Sx).g ≫ s) (fun _ _ ↦ IsIso.hom_inv_id_assoc _ _)
        (fun _ _ _ hm ↦ (cancel_epi (S.map Sx).g).mp (hm.trans (IsIso.hom_inv_id_assoc _ _).symm))
    · have hmj : z ∈ Set.range j := by rw [range_equivOpenComplIncl]; exact hz
      have : IsIso (S.map Sx).f :=
        isIso_equivStalk_extendByZero_counit_of_mem j hj (ZModULift.{u} n) (𝟙_ _) z hmj
      exact ShortComplex.exact_of_f_is_kernel _ <| KernelFork.IsLimit.ofι (S.map Sx).f _
        (fun s _ ↦ s ≫ inv (S.map Sx).f) (fun _ _ ↦ by rw [assoc, IsIso.inv_hom_id, comp_id])
        (fun _ _ _ hm ↦ (cancel_mono (S.map Sx).f).mp
          (hm.trans (by rw [assoc, IsIso.inv_hom_id, comp_id])))
  have hMono : Mono S.f := by
    have hK : IsZero (kernel S.f) := isZero_of_forall_equivStalk H Z ρZ _ fun z ↦ by
      let Sx := equivStalk H Z ρZ (ZModULift.{u} n) z
      have hM : Mono (Sx.map S.f) := by
        by_cases hz : z ∈ Set.range i
        · have hnj : z ∉ Set.range j := by rw [range_equivOpenComplIncl]; exact not_not.mpr hz
          exact ⟨fun _ _ _ ↦
            (isZero_equivStalk_extendByZero_of_notMem j hj _ _ z hnj).eq_of_tgt _ _⟩
        · have hmj : z ∈ Set.range j := by rw [range_equivOpenComplIncl]; exact hz
          have : IsIso (Sx.map S.f) :=
            isIso_equivStalk_extendByZero_counit_of_mem j hj (ZModULift.{u} n) (𝟙_ _) z hmj
          infer_instance
      have h0 : IsZero (kernel (Sx.map S.f)) :=
        IsZero.of_mono_eq_zero (kernel.ι (Sx.map S.f)) (kernel.ι_of_mono (Sx.map S.f))
      exact h0.of_iso (PreservesKernel.iso Sx S.f)
    exact Preadditive.mono_of_kernel_zero (hK.eq_of_src _ _)
  have hEpi : Epi S.g := by
    have hC : IsZero (cokernel S.g) := isZero_of_forall_equivStalk H Z ρZ _ fun z ↦ by
      let Sx := equivStalk H Z ρZ (ZModULift.{u} n) z
      have hE : Epi (Sx.map S.g) := by
        by_cases hz : z ∈ Set.range i
        · have : IsIso (Sx.map S.g) := isIso_equivStalk_closedUnitHom_of_mem i hi n z hz
          infer_instance
        · exact ⟨fun _ _ _ ↦
            (isZero_equivStalk_closedPushforward_of_notMem i hi n (𝟙_ _) z hz).eq_of_src _ _⟩
      have h0 : IsZero (cokernel (Sx.map S.g)) :=
        IsZero.of_epi_eq_zero (cokernel.π (Sx.map S.g)) (cokernel.π_of_epi (Sx.map S.g))
      exact h0.of_iso (PreservesCokernel.iso Sx S.g)
    exact Preadditive.epi_of_cokernel_zero (hC.eq_of_tgt _ _)
  exact ShortComplex.ShortExact.mk' hEx hMono hEpi

/-- Middle object of `equivOpenClosedUnitShortComplex` is `𝟙_Z`. -/
@[simp] theorem equivOpenClosedUnitShortComplex_X₂ (i : Z' ⟶ Z) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ' h).asIso.hom ≫ i = i ≫ (ρZ h).asIso.hom) (n : ℕ) :
    (equivOpenClosedUnitShortComplex i hi n).X₂ =
      𝟙_ (EquivModSheaf H Z ρZ (ZModULift.{u} n)) := rfl

end OpenClosedSES
end OpenExtendAndLocalization

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivOpenExtend
