/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import PaperLib.AlgebraicGeometry.Sites.ZariskiComparison
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf

/-!
# Small Étale and Nisnevich Sheaves Associated to Quasi-Coherent Modules

For a scheme $S$ and a quasi-coherent $\mathcal{O}_S$-module $\mathcal{M}$, this module restricts
the big fpqc sheaf $\mathcal{M}^a$ along `Etale.forget S` to define the small étale and small
Nisnevich abelian sheaves `smallEtaleSheafAb M` and `smallNisnevichSheafAb M`, packages them into
additive functors `smallEtaleQuasicoherentAbFunctor S` and `smallNisnevichQuasicoherentAbFunctor S`
compatible with pushforward $\pi_{S,*}$, identifies their $H^0$ with global sections
$\Gamma(S, \mathcal{M})$, and constructs canonical isomorphisms
$(\mathcal{O}_S)_{\text{ét}} \cong \mathbb{G}_a$ and
$(\mathcal{O}_S)_{\mathrm{Nis}} \cong \mathbb{G}_a$. All declarations live in
`namespace PaperLib.AlgebraicGeometry.Cohomology`, and all results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleSheafAb`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallNisnevichSheafAb`: small étale and Nisnevich abelian
  sheaves associated to a quasi-coherent $\mathcal{O}_S$-module.
- `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleSheafAbH0AddEquiv`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallNisnevichSheafAbH0AddEquiv`: degree-$0$ cohomology
  identifications $H^0(S_{\text{ét}}, \mathcal{M}_{\text{ét}}) \simeq_+ \Gamma(S, \mathcal{M})$
  and $H^0(S_{\mathrm{Nis}}, \mathcal{M}_{\mathrm{Nis}}) \simeq_+ \Gamma(S, \mathcal{M})$.
- `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleQuasicoherentAbFunctor`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallNisnevichQuasicoherentAbFunctor`: additive functors
  from `Scheme.QuasicoherentSheaf S` into small étale and Nisnevich abelian sheaves.
- `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleUnitSheafAbIsoGa`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallNisnevichUnitSheafAbIsoGa`: canonical isomorphisms
  identifying the small étale and Nisnevich sheaves of $\mathcal{O}_S$ with $\mathbb{G}_a$.

## Main results

- `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleToNisnevichPushforward_smallEtaleSheafAb`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleQuasicoherentAbFunctor_comp_pushforward`:
  compatibility of the small étale and Nisnevich quasi-coherent sheaf constructions with site
  pushforward $\pi_{S,*}$.
- `PaperLib.AlgebraicGeometry.Cohomology.instAdditiveSmallEtaleQuasicoherentAbFunctor`,
  `PaperLib.AlgebraicGeometry.Cohomology.instAdditiveSmallNisnevichQuasicoherentAbFunctor`:
  additivity of `smallEtaleQuasicoherentAbFunctor S` and `smallNisnevichQuasicoherentAbFunctor S`.

## References

- [M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale
  des schémas (SGA 4), Tome 1*][sga-4-tome-1] (1972), Lecture Notes in Mathematics **269**,
  Springer, doi:10.1007/BFb0081551.
- [Y. A. Nisnevich, *The completely decomposed topology on schemes and associated descent spectral
  sequences in algebraic K-theory*][nisnevich1989] (1989), in *Algebraic K-Theory: Connections with
  Geometry and Topology*, Springer, pp. 241–342, doi:10.1007/978-94-009-2399-7_11.
- [G. Tamme, *Introduction to Étale Cohomology*][tamme1994] (1994), Springer,
  doi:10.1007/978-3-642-78421-7.
- [E. Freitag and R. Kiehl, *Etale Cohomology and the Weil Conjecture*][freitag-kiehl1988] (1988),
  Springer, doi:10.1007/978-3-662-02541-3.
- [C. Mazza, V. Voevodsky, and C. Weibel, *Lecture Notes on Motivic Cohomology*][mvw2006] (2006),
  Clay Mathematics Monographs **2**.

## Tags

étale cohomology, Nisnevich topology, quasi-coherent module, fpqc descent, additive group
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology

noncomputable section

section QuasicoherentSheaves

variable {S : Scheme.{u}} (M : S.Modules) [M.IsQuasicoherent]

/-- Small étale abelian sheaf `M_ét : (U_0 ⟶ S) ↦ Γ(U_0, h^* M)` of a quasi-coherent `M`. -/
@[expose] def smallEtaleSheafAb : Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)).obj
    ⟨M.bigPresheaf.presheaf, M.isSheaf_bigPresheaf_fpqcTopology⟩

/-- Definitional expansion of `smallEtaleSheafAb`. -/
theorem smallEtaleSheafAb_def : smallEtaleSheafAb M =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology (fpqcTopology.over S)).obj
      ⟨M.bigPresheaf.presheaf, M.isSheaf_bigPresheaf_fpqcTopology⟩ := rfl

/-- Sections of `smallEtaleSheafAb M` on `U : S.Etale` are global sections
`Γ((Modules.pullback U.hom).obj M, ⊤)`. -/
@[grind =] lemma smallEtaleSheafAb_obj (U : S.Etale) :
    (smallEtaleSheafAb M).obj.obj (op U) =
      AddCommGrpCat.of Γ((Modules.pullback U.hom).obj M, ⊤) := rfl

/-- Restriction maps of `smallEtaleSheafAb M` coincide with `Modules.bigSectionsRestrict M`. -/
@[simp, grind =] lemma smallEtaleSheafAb_map_apply {U V : S.Etale} (f : U ⟶ V)
    (s : Γ((Modules.pullback V.hom).obj M, ⊤)) :
    (smallEtaleSheafAb M).obj.map f.op s =
      Modules.bigSectionsRestrict M ((Etale.forget S).map f) s := rfl

/-- Small Nisnevich abelian sheaf `M_Nis : (U_0 ⟶ S) ↦ Γ(U_0, h^* M)` of a quasi-coherent `M`. -/
@[expose] def smallNisnevichSheafAb : Sheaf S.smallNisnevichTopology AddCommGrpCat.{u} :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)).obj
    ⟨M.bigPresheaf.presheaf, M.isSheaf_bigPresheaf_fpqcTopology⟩

/-- Definitional expansion of `smallNisnevichSheafAb`. -/
theorem smallNisnevichSheafAb_def : smallNisnevichSheafAb M =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallNisnevichTopology (fpqcTopology.over S)).obj
      ⟨M.bigPresheaf.presheaf, M.isSheaf_bigPresheaf_fpqcTopology⟩ := rfl

/-- Sections of `smallNisnevichSheafAb M` on `U : S.Etale` are global sections
`Γ((Modules.pullback U.hom).obj M, ⊤)`. -/
@[grind =] lemma smallNisnevichSheafAb_obj (U : S.Etale) :
    (smallNisnevichSheafAb M).obj.obj (op U) =
      AddCommGrpCat.of Γ((Modules.pullback U.hom).obj M, ⊤) := rfl

/-- Restriction maps of `smallNisnevichSheafAb M` coincide with
`Modules.bigSectionsRestrict M`. -/
@[simp, grind =] lemma smallNisnevichSheafAb_map_apply {U V : S.Etale} (f : U ⟶ V)
    (s : Γ((Modules.pullback V.hom).obj M, ⊤)) :
    (smallNisnevichSheafAb M).obj.map f.op s =
      Modules.bigSectionsRestrict M ((Etale.forget S).map f) s := rfl

/-- Pushing `smallEtaleSheafAb M` forward to `S.smallNisnevichTopology` gives
`smallNisnevichSheafAb M`. -/
@[simp, grind =] theorem smallEtaleToNisnevichPushforward_smallEtaleSheafAb :
    (S.smallEtaleToNisnevichPushforward AddCommGrpCat.{u}).obj (smallEtaleSheafAb M) =
      smallNisnevichSheafAb M := rfl

/-- Canonical additive equivalence `H^0(S_ét, M_ét) ≃+ Γ(M, ⊤)` for quasi-coherent `M`. -/
def smallEtaleSheafAbH0AddEquiv : (smallEtaleSheafAb M).H 0 ≃+ Γ(M, ⊤) :=
  (Sheaf.H.equiv₀ (smallEtaleSheafAb M) (Etale.mkIdTerminal S)).trans
    (((SheafOfModules.toSheaf S.ringCatSheaf ⋙ sheafToPresheaf _ _ ⋙
      (CategoryTheory.evaluation _ _).obj (op ⊤)).mapIso
        ((Modules.pullbackId S).app M)).addCommGroupIsoToAddEquiv)

/-- Definitional expansion of `smallEtaleSheafAbH0AddEquiv`. -/
theorem smallEtaleSheafAbH0AddEquiv_def : smallEtaleSheafAbH0AddEquiv M =
    (Sheaf.H.equiv₀ (smallEtaleSheafAb M) (Etale.mkIdTerminal S)).trans
      (((SheafOfModules.toSheaf S.ringCatSheaf ⋙ sheafToPresheaf _ _ ⋙
        (CategoryTheory.evaluation _ _).obj (op ⊤)).mapIso
          ((Modules.pullbackId S).app M)).addCommGroupIsoToAddEquiv) := by rfl

/-- Evaluates `smallEtaleSheafAbH0AddEquiv M` via `Sheaf.H.equiv₀` at the terminal object and
`(Modules.pullbackId S).hom`. -/
@[simp, grind =] lemma smallEtaleSheafAbH0AddEquiv_apply (x : (smallEtaleSheafAb M).H 0) :
    smallEtaleSheafAbH0AddEquiv M x = ((Modules.pullbackId S).hom.app M).app ⊤
      (Sheaf.H.equiv₀ (smallEtaleSheafAb M) (Etale.mkIdTerminal S) x) := by rfl

/-- Evaluates `(smallEtaleSheafAbH0AddEquiv M).symm` via `(Modules.pullbackId S).inv` and
`(Sheaf.H.equiv₀ _ _).symm`. -/
@[simp, grind =] lemma smallEtaleSheafAbH0AddEquiv_symm_apply (s : Γ(M, ⊤)) :
    (smallEtaleSheafAbH0AddEquiv M).symm s =
      (Sheaf.H.equiv₀ (smallEtaleSheafAb M) (Etale.mkIdTerminal S)).symm
        (((Modules.pullbackId S).inv.app M).app ⊤ s) := by rfl

/-- Canonical additive equivalence `H^0(S_Nis, M_Nis) ≃+ Γ(M, ⊤)` for quasi-coherent `M`. -/
def smallNisnevichSheafAbH0AddEquiv : (smallNisnevichSheafAb M).H 0 ≃+ Γ(M, ⊤) :=
  (Sheaf.H.equiv₀ (smallNisnevichSheafAb M) (Etale.mkIdTerminal S)).trans
    (((SheafOfModules.toSheaf S.ringCatSheaf ⋙ sheafToPresheaf _ _ ⋙
      (CategoryTheory.evaluation _ _).obj (op ⊤)).mapIso
        ((Modules.pullbackId S).app M)).addCommGroupIsoToAddEquiv)

/-- Definitional expansion of `smallNisnevichSheafAbH0AddEquiv`. -/
theorem smallNisnevichSheafAbH0AddEquiv_def : smallNisnevichSheafAbH0AddEquiv M =
    (Sheaf.H.equiv₀ (smallNisnevichSheafAb M) (Etale.mkIdTerminal S)).trans
      (((SheafOfModules.toSheaf S.ringCatSheaf ⋙ sheafToPresheaf _ _ ⋙
        (CategoryTheory.evaluation _ _).obj (op ⊤)).mapIso
          ((Modules.pullbackId S).app M)).addCommGroupIsoToAddEquiv) := by rfl

/-- Evaluates `smallNisnevichSheafAbH0AddEquiv M` via `Sheaf.H.equiv₀` at the terminal object and
`(Modules.pullbackId S).hom`. -/
@[simp, grind =] lemma smallNisnevichSheafAbH0AddEquiv_apply (x : (smallNisnevichSheafAb M).H 0) :
    smallNisnevichSheafAbH0AddEquiv M x = ((Modules.pullbackId S).hom.app M).app ⊤
      (Sheaf.H.equiv₀ (smallNisnevichSheafAb M) (Etale.mkIdTerminal S) x) := by rfl

/-- Evaluates `(smallNisnevichSheafAbH0AddEquiv M).symm` via `(Modules.pullbackId S).inv` and
`(Sheaf.H.equiv₀ _ _).symm`. -/
@[simp, grind =] lemma smallNisnevichSheafAbH0AddEquiv_symm_apply (s : Γ(M, ⊤)) :
    (smallNisnevichSheafAbH0AddEquiv M).symm s =
      (Sheaf.H.equiv₀ (smallNisnevichSheafAb M) (Etale.mkIdTerminal S)).symm
        (((Modules.pullbackId S).inv.app M).app ⊤ s) := by rfl

end QuasicoherentSheaves

section QuasicoherentFunctors

variable (S : Scheme.{u})

private local instance instAdditiveBigPresheafFunctor : (bigPresheafFunctor S).Additive where
  map_add {M N f g} := by
    ext T s
    change ((Modules.pullback T.unop.hom).map (f + g)).app ⊤ s =
      ((Modules.pullback T.unop.hom).map f).app ⊤ s + ((Modules.pullback T.unop.hom).map g).app ⊤ s
    rw [Functor.map_add]; rfl

/-- Additive functor `M ↦ M_ét` from `QuasicoherentSheaf S` to
`Sheaf S.smallEtaleTopology AddCommGrpCat`. -/
@[expose] def smallEtaleQuasicoherentAbFunctor :
    QuasicoherentSheaf S ⥤ Sheaf S.smallEtaleTopology AddCommGrpCat.{u} where
  obj M := smallEtaleSheafAb M.obj
  map φ := ⟨Functor.whiskerLeft (Etale.forget S).op
    ((PresheafOfModules.toPresheaf (bigRingCatSheaf S).obj).map
      ((bigPresheafFunctor S).map φ.hom))⟩
  map_id M := by
    ext U s
    exact congr($((bigPresheafFunctor S).map_id M.obj).app
      (op ((Etale.forget S).obj U.unop)) s)
  map_comp φ ψ := by
    ext U s; exact congr($((bigPresheafFunctor S).map_comp φ.hom ψ.hom).app
      (op ((Etale.forget S).obj U.unop)) s)

/-- Object action of `smallEtaleQuasicoherentAbFunctor`, sending `M` to
`smallEtaleSheafAb M.obj`. -/
@[simp, grind =] lemma smallEtaleQuasicoherentAbFunctor_obj (M : QuasicoherentSheaf S) :
    (smallEtaleQuasicoherentAbFunctor S).obj M = smallEtaleSheafAb M.obj := rfl

/-- Action of `smallEtaleQuasicoherentAbFunctor` on morphisms, evaluated on sections over
`U : S.Etale`. -/
@[grind =] lemma smallEtaleQuasicoherentAbFunctor_map_app_apply
    {M N : QuasicoherentSheaf S} (φ : M ⟶ N) (U : S.Etale)
    (s : Γ((Modules.pullback U.hom).obj M.obj, ⊤)) :
    ((smallEtaleQuasicoherentAbFunctor S).map φ).hom.app (op U) s =
      ((Modules.pullback U.hom).map φ.hom).app ⊤ s := rfl

/-- `smallEtaleQuasicoherentAbFunctor S` is an additive functor. -/
instance instAdditiveSmallEtaleQuasicoherentAbFunctor :
    (smallEtaleQuasicoherentAbFunctor S).Additive where
  map_add {_ _ f g} := by
    ext U s; exact congr($((bigPresheafFunctor S).map_add (f := f.hom) (g := g.hom)).app
      (op ((Etale.forget S).obj U.unop)) s)

/-- Additive functor `M ↦ M_Nis` from `QuasicoherentSheaf S` to
`Sheaf S.smallNisnevichTopology AddCommGrpCat`. -/
@[expose] def smallNisnevichQuasicoherentAbFunctor :
    QuasicoherentSheaf S ⥤ Sheaf S.smallNisnevichTopology AddCommGrpCat.{u} where
  obj M := smallNisnevichSheafAb M.obj
  map φ := ⟨Functor.whiskerLeft (Etale.forget S).op
    ((PresheafOfModules.toPresheaf (bigRingCatSheaf S).obj).map
      ((bigPresheafFunctor S).map φ.hom))⟩
  map_id M := by
    ext U s
    exact congr($((bigPresheafFunctor S).map_id M.obj).app
      (op ((Etale.forget S).obj U.unop)) s)
  map_comp φ ψ := by
    ext U s; exact congr($((bigPresheafFunctor S).map_comp φ.hom ψ.hom).app
      (op ((Etale.forget S).obj U.unop)) s)

/-- Object action of `smallNisnevichQuasicoherentAbFunctor`, sending `M` to
`smallNisnevichSheafAb M.obj`. -/
@[simp, grind =] lemma smallNisnevichQuasicoherentAbFunctor_obj (M : QuasicoherentSheaf S) :
    (smallNisnevichQuasicoherentAbFunctor S).obj M =
      smallNisnevichSheafAb M.obj := rfl

/-- Action of `smallNisnevichQuasicoherentAbFunctor` on morphisms, evaluated on sections over
`U : S.Etale`. -/
@[grind =] lemma smallNisnevichQuasicoherentAbFunctor_map_app_apply
    {M N : QuasicoherentSheaf S} (φ : M ⟶ N) (U : S.Etale)
    (s : Γ((Modules.pullback U.hom).obj M.obj, ⊤)) :
    ((smallNisnevichQuasicoherentAbFunctor S).map φ).hom.app (op U) s =
      ((Modules.pullback U.hom).map φ.hom).app ⊤ s := rfl

/-- `smallNisnevichQuasicoherentAbFunctor S` is an additive functor. -/
instance instAdditiveSmallNisnevichQuasicoherentAbFunctor :
    (smallNisnevichQuasicoherentAbFunctor S).Additive where
  map_add {_ _ f g} := by
    ext U s; exact congr($((bigPresheafFunctor S).map_add (f := f.hom) (g := g.hom)).app
      (op ((Etale.forget S).obj U.unop)) s)

/-- Composing `smallEtaleQuasicoherentAbFunctor S` with `smallEtaleToNisnevichPushforward` equals
`smallNisnevichQuasicoherentAbFunctor S` definitionally. -/
@[simp, grind =] theorem smallEtaleQuasicoherentAbFunctor_comp_pushforward :
    smallEtaleQuasicoherentAbFunctor S ⋙ S.smallEtaleToNisnevichPushforward AddCommGrpCat.{u} =
      smallNisnevichQuasicoherentAbFunctor S := rfl

private def unitBigPresheafIsoGaObj : (𝟙_ S.Modules).bigPresheaf.presheaf ≅ S.Ga.obj :=
  NatIso.ofComponents
    (fun T ↦ ((SheafOfModules.toSheaf T.unop.left.ringCatSheaf ⋙ sheafToPresheaf _ _ ⋙
      (CategoryTheory.evaluation _ _).obj (op ⊤)).mapIso
        (Modules.pullbackObjUnitIso T.unop.hom)))
    (fun {T₁ T₂} f ↦ by
      ext s
      let g := f.unop
      let e₁ := Modules.pullbackObjUnitIso T₁.unop.hom
      let e₂ := Modules.pullbackObjUnitIso T₂.unop.hom
      let r : Γ(T₁.unop.left, ⊤) := e₁.hom.app ⊤ s
      have hs : e₁.inv.app ⊤ r = s := congr($(e₁.hom_inv_id).app ⊤ s)
      -- Step 1: express the functoriality coherence iso `C` and its inverse `C_inv`.
      let C := (Modules.pullbackComp g.left T₁.unop.hom).hom.app (𝟙_ S.Modules) ≫
        (Modules.pullbackCongr (CategoryTheory.Over.w g)).hom.app (𝟙_ S.Modules)
      let C_inv := (Modules.pullbackCongr (CategoryTheory.Over.w g)).inv.app (𝟙_ S.Modules) ≫
        (Modules.pullbackComp g.left T₁.unop.hom).inv.app (𝟙_ S.Modules)
      have hCC : C_inv ≫ C = 𝟙 _ := by
        dsimp [C, C_inv]
        rw [Category.assoc,
          ← Category.assoc ((Modules.pullbackComp g.left T₁.unop.hom).inv.app (𝟙_ S.Modules)),
          Iso.inv_hom_id_app, Category.id_comp, Iso.inv_hom_id_app]
      -- Step 2: show `Modules.bigSectionsRestrict` preserves the unit section `1`.
      have hu : C_inv.app ⊤ (e₂.inv.app ⊤ (1 : Γ(T₂.unop.left, ⊤))) =
          g.left.pullbackSections _ ⊤ (e₁.inv.app ⊤ (1 : Γ(T₁.unop.left, ⊤))) := by
        have hu₀ := (Hom.pullbackSections_comp_of_eq T₁.unop.hom (𝟙_ S.Modules) g.left
          (CategoryTheory.Over.w g) (1 : Γ(S, ⊤))).trans
          (congrArg (g.left.pullbackSections _ ⊤)
            (Hom.pullbackObjUnitIso_inv_app_one T₁.unop.hom).symm)
        rw [← Hom.pullbackObjUnitIso_inv_app_one] at hu₀
        exact hu₀
      have h1 : Modules.bigSectionsRestrict (𝟙_ S.Modules) g
          (e₁.inv.app ⊤ (1 : Γ(T₁.unop.left, ⊤))) = e₂.inv.app ⊤ (1 : Γ(T₂.unop.left, ⊤)) := by
        rw [Modules.bigSectionsRestrict_apply]
        change C.app ⊤
          (g.left.pullbackSections _ ⊤ (e₁.inv.app ⊤ (1 : Γ(T₁.unop.left, ⊤)))) = _
        rw [← hu]
        exact congr($(hCC).app ⊤ (e₂.inv.app ⊤ (1 : Γ(T₂.unop.left, ⊤))))
      -- Step 3: deduce naturality on arbitrary sections by `r • 1` semilinearity.
      have hr : e₁.inv.app ⊤ r = r • e₁.inv.app ⊤ (1 : Γ(T₁.unop.left, ⊤)) :=
        (congrArg (e₁.inv.app ⊤) (mul_one r).symm).trans
          (Modules.Hom.app_smul e₁.inv r (1 : Γ(T₁.unop.left, ⊤)))
      change e₂.hom.app ⊤ (Modules.bigSectionsRestrict (𝟙_ S.Modules) g s) = g.left.appTop r
      rw [← hs, hr, map_smulₛₗ, h1]
      exact (Modules.Hom.app_smul e₂.hom (g.left.appTop r)
        (e₂.inv.app ⊤ (1 : Γ(T₂.unop.left, ⊤)))).trans
        ((congrArg (g.left.appTop r • ·)
          (congr($(e₂.inv_hom_id).app ⊤ (1 : Γ(T₂.unop.left, ⊤))))).trans
          (mul_one (g.left.appTop r))))

/-- Canonical isomorphism `smallEtaleSheafAb (𝟙_ S.Modules) ≅ S.smallEtaleGa`. -/
def smallEtaleUnitSheafAbIsoGa : smallEtaleSheafAb (𝟙_ S.Modules) ≅ S.smallEtaleGa :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)).mapIso
    (ObjectProperty.isoMk _ (unitBigPresheafIsoGaObj S))

/-- Evaluates the forward component of `smallEtaleUnitSheafAbIsoGa` on sections over
`U : S.Etale`. -/
@[simp, grind =] lemma smallEtaleUnitSheafAbIsoGa_hom_app_apply (U : S.Etale)
    (s : Γ((Modules.pullback U.hom).obj (𝟙_ S.Modules), ⊤)) :
    (smallEtaleUnitSheafAbIsoGa S).hom.hom.app (op U) s =
      (Modules.pullbackObjUnitIso U.hom).hom.app ⊤ s := by
  dsimp [smallEtaleUnitSheafAbIsoGa, unitBigPresheafIsoGaObj]; rfl

/-- Evaluates the inverse component of `smallEtaleUnitSheafAbIsoGa` on sections over
`U : S.Etale`. -/
@[simp, grind =] lemma smallEtaleUnitSheafAbIsoGa_inv_app_apply (U : S.Etale)
    (r : Γ(U.left, ⊤)) :
    (smallEtaleUnitSheafAbIsoGa S).inv.hom.app (op U) r =
      (Modules.pullbackObjUnitIso U.hom).inv.app ⊤ r := by
  dsimp [smallEtaleUnitSheafAbIsoGa, unitBigPresheafIsoGaObj]; rfl

/-- Canonical isomorphism `smallNisnevichSheafAb (𝟙_ S.Modules) ≅ S.smallNisnevichGa`. -/
def smallNisnevichUnitSheafAbIsoGa : smallNisnevichSheafAb (𝟙_ S.Modules) ≅ S.smallNisnevichGa :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)).mapIso
    (ObjectProperty.isoMk _ (unitBigPresheafIsoGaObj S))

/-- Evaluates the forward component of `smallNisnevichUnitSheafAbIsoGa` on sections over
`U : S.Etale`. -/
@[simp, grind =] lemma smallNisnevichUnitSheafAbIsoGa_hom_app_apply (U : S.Etale)
    (s : Γ((Modules.pullback U.hom).obj (𝟙_ S.Modules), ⊤)) :
    (smallNisnevichUnitSheafAbIsoGa S).hom.hom.app (op U) s =
      (Modules.pullbackObjUnitIso U.hom).hom.app ⊤ s := by
  dsimp [smallNisnevichUnitSheafAbIsoGa, unitBigPresheafIsoGaObj]; rfl

/-- Evaluates the inverse component of `smallNisnevichUnitSheafAbIsoGa` on sections over
`U : S.Etale`. -/
@[simp, grind =] lemma smallNisnevichUnitSheafAbIsoGa_inv_app_apply (U : S.Etale)
    (r : Γ(U.left, ⊤)) :
    (smallNisnevichUnitSheafAbIsoGa S).inv.hom.app (op U) r =
      (Modules.pullbackObjUnitIso U.hom).inv.app ⊤ r := by
  dsimp [smallNisnevichUnitSheafAbIsoGa, unitBigPresheafIsoGaObj]; rfl

end QuasicoherentFunctors

end

end PaperLib.AlgebraicGeometry.Cohomology
