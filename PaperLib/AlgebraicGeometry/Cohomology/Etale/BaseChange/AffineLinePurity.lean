/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange.AffineLineDiag
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange.AffineLineDerive
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleTwistLine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
/-!
# Strict-Henselian Tate Trivialization, Projection Formula, and Diagonal `Ext` Interchange
For any strictly Henselian local ring `A` and `n ≥ 1` with `IsUnit (n : A)`, proves on
`Scheme.smallEtaleTopology` the geometric and homological inputs for relative purity along
`∞ : Spec A ↪ ℙ¹_A` (Milne VI.5.1 / SGA 4 XVI 3.7): Tate trivialization
(`smallEtaleUnitIsoMuModOver`, `smallEtaleMuIsoUnitOver`), closed-immersion projection formula
(`closedPushforwardTensorIso`), self-product geometry and presheaf pullback vanishing, and the
closed-support `Ext` lifting (`exists_closed_ext_lift_of_open_vanish`) and abstract diagonal
`Ext` interchange (`exists_diag_interchange_abstract`).
All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open Category (assoc id_comp comp_id)
open scoped TensorProduct PaperLib Polynomial
universe u
namespace PaperLib
section
/-- Local `HasExt` instance on abelian étale sheaves aligned with the ambient `Abelian` instance. -/
local instance (priority := high) instHasExtSmallEtaleAb (X : Scheme.{u}) :
    HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  IsGrothendieckAbelian.hasExt.{u} _

/-- Local `HasExt` instance on module étale sheaves aligned with the ambient `Abelian` instance. -/
local instance (priority := high) instHasExtSmallEtaleMod (X : Scheme.{u}) (Λ : Type u)
    [CommRing Λ] : HasExt.{u} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  IsGrothendieckAbelian.hasExt.{u} _

private abbrev Ab := AddCommGrpCat.{u}

private abbrev ModC (Λ : Type u) [CommRing Λ] := ModuleCat.{u} Λ

private abbrev EtMod (S : Scheme.{u}) (Λ : Type u) [CommRing Λ] := Sheaf (smallEtaleTopology S)
    (ModC Λ)

private abbrev pbMod {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ] :=
  f.smallEtalePullback (ModC Λ)

private abbrev pfMod {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ] :=
  f.smallEtalePushforward (ModC Λ)

private abbrev adjMod {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ] :=
  f.smallEtaleAdjunction (ModC Λ)

private abbrev pbAb {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePullback Ab.{u}

private abbrev pfAb {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePushforward Ab.{u}

private abbrev adjAb {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleAdjunction Ab.{u}
open Ext (mk₀ mapExactFunctor comp_assoc mk₀_comp_mk₀ mapExactFunctor_comp mapExactFunctor_mk₀
  mapExactFunctor_comp_mk₀_natTransApp)
open Functor.Monoidal (εIso)
open Scheme (smallEtaleTopology pointSmallEtale smallEtaleMu)
open projectiveLine (infinitySection)

section AbstractExtHelpers
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasExt.{u}
    C] [HasExt.{u} D]
private theorem ext_precomp_hom_inv {A B F : C} (e : A ≅ B) {q : ℕ} (α : Ext.{u} A F q) : (mk₀
    e.hom).comp ((mk₀ e.inv).comp α (zero_add q)) (zero_add q) = α := by
  rw [← comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q), mk₀_comp_mk₀, Iso.hom_inv_id,
    Ext.mk₀_id_comp]

private theorem ext_postcomp_hom_inv {Z F G : C} (e : F ≅ G) {q : ℕ} (α : Ext.{u} Z F q) : (α.comp
    (mk₀ e.hom) (add_zero q)).comp (mk₀ e.inv) (add_zero q) = α := by
  rw [comp_assoc _ _ _ (add_zero q) (add_zero 0) (add_zero q), mk₀_comp_mk₀, Iso.hom_inv_id,
    Ext.comp_mk₀_id]

private theorem ext_precomp_eq_zero_of_iso {A B E F G : C} (e : A ≅ B) (f : B ⟶ E) (i : E ≅ F) {q :
    ℕ} (x : Ext.{u} E G q) (α : Ext.{u} F G q) (hx : α = (mk₀ i.inv).comp x (zero_add q)) (h0 : (mk₀
    (e.hom ≫ f ≫ i.hom)).comp α (zero_add q) = 0) : (mk₀ f).comp x (zero_add q) = 0 := by
  have hx' : x = (mk₀ i.hom).comp α (zero_add q) := hx ▸ (ext_precomp_hom_inv i x).symm
  rw [hx', ← comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q), mk₀_comp_mk₀]
  have h1 := congrArg (fun γ ↦ (mk₀ e.inv).comp γ (zero_add q)) h0
  rwa [← comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q), mk₀_comp_mk₀,
    Iso.inv_hom_id_assoc, Ext.comp_zero] at h1

private theorem ext_eq_zero_of_conj_iso {A A' B B' : C} (u : A' ⟶ A) (v : B ⟶ B') [IsIso u] [IsIso
    v] {q : ℕ} (β : Ext.{u} A B q) (h0 : ((mk₀ u).comp β (zero_add q)).comp (mk₀ v) (add_zero q) =
    0) : β = 0 := by
  have h1 := congrArg (fun γ ↦ (mk₀ (inv u)).comp (γ.comp (mk₀ (inv v)) (add_zero q)) (zero_add q))
    h0
  rwa [Ext.zero_comp, Ext.comp_zero, comp_assoc _ _ _ (add_zero q) (add_zero 0) (add_zero q),
    mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id, ← comp_assoc _ _ _ (zero_add 0) (zero_add q)
    (zero_add q), mk₀_comp_mk₀, IsIso.inv_hom_id, Ext.mk₀_id_comp] at h1

private theorem eq_of_eq_neg_one_pow_mul_two_zsmul {G : Type*} [AddCommGroup G] {a b : G} (q : ℕ) (h
    : a = ((-1 : ℤ) ^ (q * 2)) • b) : a = b := by
  rwa [mul_comm, pow_mul, show (-1 : ℤ) ^ 2 = 1 from rfl, one_pow, one_zsmul] at h

private theorem bijective_of_fun_eq {α β : Type*} {f g : α → β} (h : ∀ x, g x = f x) (hg :
    Function.Bijective g) : Function.Bijective f := (funext h) ▸ hg

private theorem lift_eq_abstract {M R U H HR H' : Type*} (eF : U → H) (heF : Function.Injective eF)
    (eR : R → HR) (toH' : HR → H') (iHom : H' → H) (iInv : H → H') (hinv : ∀ x, iHom (iInv x) = x)
    (preU : M → U) (preR : M → R) (hcomm : ∀ δ, iHom (toH' (eR (preR δ))) = eF (preU δ)) (δ : M) (r
    : R) (rΔ : HR) (ω : U) (hpre : preR δ = r) (hr : eR r = rΔ) (hrΔ : toH' rΔ = iInv (eF ω)) : preU
    δ = ω := heF <| (hcomm δ).symm.trans <| by rw [hpre, hr, hrΔ, hinv]

private theorem pullback_diag_abstract {M1 M2 H1 H2 : Type*} (toMu1 : M1 → H1) (toMu2 : M2 → H2)
    (hinj1 : Function.Injective toMu1) (pbMod_i : M2 → M1) (pbMu_i : H2 → H1) (hnat : ∀ y, toMu1
    (pbMod_i y) = pbMu_i (toMu2 y)) (ξ : M1) (sumMod : M2) (ξAb : H1) (sumAb : H2) (hξ : toMu1 ξ =
    ξAb) (hsum : toMu2 sumMod = sumAb) (hi1 : pbMu_i sumAb = ξAb) : pbMod_i sumMod = ξ := hinj1
    ((hnat sumMod).trans ((congrArg pbMu_i hsum).trans (hi1.trans hξ.symm)))

private theorem ext_precomp_postcomp_eq_zero {A B E F G : C} (j : A ⟶ B) (i : B ≅ E) (φ : F ⟶ G) {q
    : ℕ} (α : Ext.{u} E F q) (x : Ext.{u} B F q) (y : Ext.{u} B G q) (hx : α = (mk₀ i.inv).comp x
    (zero_add q)) (hy : α.comp (mk₀ φ) (add_zero q) = (mk₀ i.inv).comp y (zero_add q)) (h0 : (mk₀
    j).comp x (zero_add q) = 0) : (mk₀ j).comp y (zero_add q) = 0 := by
  have h1 : (mk₀ i.hom).comp ((mk₀ i.inv).comp y (zero_add q)) (zero_add q) = (mk₀ i.hom).comp
      (((mk₀ i.inv).comp x (zero_add q)).comp (mk₀ φ) (add_zero q)) (zero_add q) := by rw [← hy, hx]
  rw [ext_precomp_hom_inv, ← comp_assoc _ _ _ (zero_add q) (add_zero q) (zero_add q),
    ext_precomp_hom_inv] at h1
  rw [h1, ← comp_assoc _ _ _ (zero_add q) (add_zero q) (zero_add q), h0, Ext.zero_comp]

private theorem sheafH_map_comp_inv {X : Scheme.{u}} {F G : Sheaf (smallEtaleTopology X) Ab.{u}} (e
  : F ≅ G) (q : ℕ) (x : F.H q) : Sheaf.H.map e.inv q (Sheaf.H.map e.hom q x) = x :=
  (Sheaf.H.map_apply e.inv _).trans <| (congrArg (·.comp (mk₀ e.inv) (add_zero q))
  (Sheaf.H.map_apply e.hom x)).trans (ext_postcomp_hom_inv e x)

private theorem bijective_sheafH_map_inv {X : Scheme.{u}} {F G : Sheaf (smallEtaleTopology X)
    Ab.{u}} (e : F ≅ G) (q : ℕ) : Function.Bijective (Sheaf.H.map e.inv q) :=
    Function.bijective_iff_has_inverse.mpr
  ⟨Sheaf.H.map e.hom q, sheafH_map_comp_inv e.symm q, sheafH_map_comp_inv e q⟩

private theorem sheaf_cohomologyPresheaf_map_eq_zero_of_hom {S : Type (u + 1)} [LargeCategory S] {J
    : GrothendieckTopology S} [HasSheafify J Ab.{u}] [HasExt.{u} (Sheaf J Ab.{u})] {U T : S} (hT :
    IsTerminal T) (j : U ⟶ T) {F G : Sheaf J Ab.{u}} (φ : F ⟶ G) (q : ℕ) (α : F.H q) (h0 :
    ((F.cohomologyPresheaf q).map j.op) ((F.cohomologyPresheafObjIsoH q hT).inv α) = 0) :
    ((G.cohomologyPresheaf q).map j.op) ((G.cohomologyPresheafObjIsoH q hT).inv (Sheaf.H.map φ q α))
    = 0 := (Sheaf.cohomologyPresheaf_map_apply G j q _).trans <| ext_precomp_postcomp_eq_zero
    ((freeYonedaSheafFunctor J).map j) hT.freeYonedaSheafIsoConstant φ α
    ((F.cohomologyPresheafObjIsoH q hT).inv α) ((G.cohomologyPresheafObjIsoH q hT).inv (Sheaf.H.map
    φ q α)) ((Iso.inv_hom_id_apply (F.cohomologyPresheafObjIsoH q hT) α).symm.trans
    (F.cohomologyPresheafObjIsoH_hom_apply q hT _)) ((Sheaf.H.map_apply φ α).symm.trans <|
    (Iso.inv_hom_id_apply (G.cohomologyPresheafObjIsoH q hT) _).symm.trans
    (G.cohomologyPresheafObjIsoH_hom_apply q hT _)) ((Sheaf.cohomologyPresheaf_map_apply F j q
    _).symm.trans h0)

private theorem ext_forget_pullback_comm {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category*
    C₂] [Category* D₁] [Category* D₂] [Abelian C₁] [Abelian C₂] [Abelian D₁] [Abelian
    D₂] [HasExt.{u} C₁] [HasExt.{u} C₂] [HasExt.{u} D₁] [HasExt.{u} D₂] (U₁ : C₁ ⥤ D₁) (U₂ : C₂ ⥤
    D₂) (pbC : C₂ ⥤ C₁) (pbD : D₂ ⥤
    D₁) [U₁.Additive] [U₂.Additive] [pbC.Additive] [pbD.Additive] [PreservesFiniteLimits
    U₁] [PreservesFiniteColimits U₁] [PreservesFiniteLimits U₂] [PreservesFiniteColimits
    U₂] [PreservesFiniteLimits pbC] [PreservesFiniteColimits pbC] [PreservesFiniteLimits
    pbD] [PreservesFiniteColimits pbD] (τ : U₂ ⋙ pbD ⟶ pbC ⋙ U₁) {M₂ : C₂} {M₁ : C₁} {Z₂ F₂ : D₂}
    {Z₁ F₁ : D₁} (c₂ : Z₂ ⟶ U₂.obj M₂) (c₁ : Z₁ ⟶ U₁.obj M₁) (cZ : Z₁ ⟶ pbD.obj Z₂) (ε : M₁ ≅
    pbC.obj M₂) (ψ₂ : U₂.obj M₂ ⟶ F₂) (ψ₁ : U₁.obj M₁ ⟶ F₁) (φ : pbD.obj F₂ ⟶ F₁) (hL : cZ ≫ pbD.map
    c₂ ≫ τ.app M₂ = c₁ ≫ U₁.map ε.hom) (hR : pbD.map ψ₂ ≫ φ = τ.app M₂ ≫ U₁.map ε.inv ≫ ψ₁) {q : ℕ}
    (ω : Ext.{u} M₂ M₂ q) : ((mk₀ c₁).comp (mapExactFunctor U₁ ((mk₀ ε.hom).comp ((mapExactFunctor
    pbC ω).comp (mk₀ ε.inv) (add_zero q)) (zero_add q))) (zero_add q)).comp (mk₀ ψ₁) (add_zero q) =
    ((mk₀ cZ).comp (mapExactFunctor pbD (((mk₀ c₂).comp (mapExactFunctor U₂ ω) (zero_add q)).comp
    (mk₀ ψ₂) (add_zero q))) (zero_add q)).comp (mk₀ φ) (add_zero q) := by
  have hnat := mapExactFunctor_comp_mk₀_natTransApp ω τ
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hnat
  rw [mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀, mapExactFunctor_mk₀,
    mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀, mapExactFunctor_mk₀]
  conv_lhs => rw [comp_assoc _ _ _ (zero_add q) (add_zero q) (zero_add q), comp_assoc _ _ _
    (zero_add q) (add_zero q) (zero_add q), comp_assoc _ _ _ (add_zero q) (add_zero 0) (add_zero q),
    mk₀_comp_mk₀, ← comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q), mk₀_comp_mk₀]
  conv_rhs => rw [comp_assoc _ _ _ (zero_add q) (add_zero q) (zero_add q), comp_assoc _ _ _
    (add_zero q) (add_zero 0) (add_zero q), mk₀_comp_mk₀, hR, ← mk₀_comp_mk₀, ← comp_assoc _ _ _
    (add_zero q) (add_zero 0) (add_zero q), comp_assoc _ _ _ (zero_add q) (add_zero q) (zero_add q),
    hnat, ← comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q), mk₀_comp_mk₀, comp_assoc _ _ _
    (zero_add q) (add_zero q) (zero_add q), ← comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add
    q), mk₀_comp_mk₀, hL]

/-- Abstract monoidal diagonal `Ext` tensor-interchange factorization. -/
theorem exists_diag_interchange_abstract [MonoidalCategory D] [MonoidalPreadditive D] (pb1 pb2 : D ⥤
    C) (pbP1 : C ⥤ D) (pf1 pf2 : C ⥤
    D) [pb1.Additive] [pb2.Additive] [pbP1.Additive] [pf1.Additive] [pf2.Additive]
    [PreservesFiniteLimits pb1] [PreservesFiniteColimits pb1] [PreservesFiniteLimits
    pb2] [PreservesFiniteColimits pb2] [PreservesFiniteLimits pbP1] [PreservesFiniteColimits
    pbP1] [PreservesFiniteLimits pf1] [PreservesFiniteColimits pf1] [PreservesFiniteLimits
    pf2] [PreservesFiniteColimits pf2] {Ms U1 : C} {A : D} [PreservesFiniteLimits (tensorLeft
    (pf1.obj U1))] [PreservesFiniteColimits (tensorLeft (pf1.obj U1))] [PreservesFiniteLimits
    (tensorLeft (𝟙_ D))] [PreservesFiniteColimits (tensorLeft (𝟙_ D))] [PreservesFiniteLimits
    (tensorRight (pf2.obj U1))] [PreservesFiniteColimits (tensorRight (pf2.obj
    U1))] [PreservesFiniteLimits (tensorRight (𝟙_ D))] [PreservesFiniteColimits (tensorRight (𝟙_
    D))] (eTen1 : tensorLeft (pf1.obj U1) ≅ pb1 ⋙ pf1) (eTen2 : tensorRight (pf2.obj U1) ≅ pb2 ⋙
    pf2) (e12 : pb1.obj (pf2.obj U1) ≅ Ms) (e21 : pb2.obj (pf1.obj U1) ≅ Ms) (eP1 : pbP1.obj Ms ≅
    pf1.obj U1) (e2P1 : pbP1 ⋙ pb2 ≅ 𝟭 C) (ε1 : U1 ≅ pb1.obj (𝟙_ D)) (ε2 : U1 ≅ pb2.obj (𝟙_ D)) (εP1
    : 𝟙_ D ≅ pbP1.obj U1) (u_s : U1 ⟶ Ms) (u_2 : 𝟙_ D ⟶ pf2.obj U1) (h1u : pb1.map u_2 ≫ e12.hom =
    ε1.inv ≫ u_s) (h2P1_Ms : pb2.map eP1.hom ≫ e21.hom = e2P1.hom.app Ms) (h2P1_U : pb2.map εP1.inv
    ≫ ε2.inv = e2P1.hom.app U1) (he1U : eTen1.hom.app (𝟙_ D) ≫ pf1.map ε1.inv = (ρ_ (pf1.obj
    U1)).hom) (he2U : eTen2.hom.app (𝟙_ D) ≫ pf2.map ε2.inv = (λ_ (pf2.obj U1)).hom) (τ2 : A ⟶
    pf2.obj Ms) (τ1 : A ⟶ pf1.obj Ms) (hτeq : τ2 ≫ (eTen2.app (pf1.obj U1) ≪≫ pf2.mapIso e21).inv =
    τ1 ≫ (eTen1.app (pf2.obj U1) ≪≫ pf1.mapIso e12).inv) (δ : Ext.{u} (pf2.obj U1) (𝟙_ D) 2) (ξ :
    Ext.{u} U1 U1 2) (hξ : (mk₀ ε1.hom).comp ((mapExactFunctor pb1 ((mk₀ u_2).comp δ (zero_add
    2))).comp (mk₀ ε1.inv) (add_zero 2)) (zero_add 2) = ξ) (hinter : ∀ (q : ℕ) (α' : Ext.{u}
    (pf1.obj U1) (𝟙_ D) q), (mapExactFunctor (tensorRight (pf2.obj U1)) α').comp (mapExactFunctor
    (tensorLeft (𝟙_ D)) δ) rfl = (mapExactFunctor (tensorLeft (pf1.obj U1)) δ).comp (mapExactFunctor
    (tensorRight (𝟙_ D)) α') (add_comm 2 q)) : ∃ η : Ext.{u} Ms U1 2, (mk₀ u_s).comp η (zero_add 2)
    = ξ ∧ ∀ (q : ℕ) (α : Ext.{u} Ms U1 q), ∃ α' : Ext.{u} (pf1.obj U1) (𝟙_ D) q, (mk₀ τ2).comp
    ((mapExactFunctor pf2 α).comp δ rfl) (zero_add (q + 2)) = (mk₀ τ1).comp ((mapExactFunctor pf1
    η).comp α' (add_comm 2 q)) (zero_add (q + 2)) := by
  let η : Ext.{u} Ms U1 2 := (mk₀ e12.inv).comp ((mapExactFunctor pb1 δ).comp (mk₀ ε1.inv) (add_zero
    2)) (zero_add 2)
  refine ⟨η, ?_, fun q α ↦ ?_⟩
  · have hu : u_s ≫ e12.inv = ε1.hom ≫ pb1.map u_2 := by
      rw [← cancel_mono e12.hom, assoc, Iso.inv_hom_id, comp_id, assoc, h1u, Iso.hom_inv_id_assoc]
    refine Eq.trans ?_ hξ
    rw [← comp_assoc _ _ _ (zero_add 0) (zero_add 2) (zero_add 2), mk₀_comp_mk₀, hu, ← mk₀_comp_mk₀,
      comp_assoc _ _ _ (zero_add 0) (zero_add 2) (zero_add 2), ← comp_assoc _ _ _ (zero_add 2)
      (add_zero 2) (zero_add 2), ← mapExactFunctor_mk₀, ← mapExactFunctor_comp]
  · let α' : Ext.{u} (pf1.obj U1) (𝟙_ D) q := (mk₀ eP1.inv).comp ((mapExactFunctor pbP1 α).comp (mk₀
    εP1.inv) (add_zero q)) (zero_add q)
    have hΔα' : (mk₀ e21.inv).comp ((mapExactFunctor pb2 α').comp (mk₀ ε2.inv) (add_zero q))
      (zero_add q) = α := by
      have hinv : e21.inv ≫ pb2.map eP1.inv = e2P1.inv.app Ms := (cancel_mono (e2P1.hom.app Ms)).mp
        (by rw [Iso.inv_hom_id_app, ← h2P1_Ms, assoc, ← pb2.map_comp_assoc, Iso.inv_hom_id,
        pb2.map_id, id_comp, Iso.inv_hom_id]; rfl)
      rw [mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀, mapExactFunctor_mk₀,
        comp_assoc _ _ _ (zero_add q) (add_zero q) (zero_add q), comp_assoc _ _ _ (add_zero q)
        (add_zero 0) (add_zero q), ← comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q),
        mk₀_comp_mk₀, mk₀_comp_mk₀, hinv, h2P1_U]
      have hnat := mapExactFunctor_comp_mk₀_natTransApp α e2P1.hom
      rw [Ext.comp_mapExactFunctor, Ext.id_mapExactFunctor] at hnat
      rw [hnat, ← comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q), mk₀_comp_mk₀,
        Iso.inv_hom_id_app]
      exact Ext.mk₀_id_comp α
    let lNat : tensorLeft (𝟙_ D) ⟶ 𝟭 D := ⟨fun X ↦ (λ_ X).hom, fun {_ _} f ↦ leftUnitor_naturality
      f⟩
    let rNat : tensorRight (𝟙_ D) ⟶ 𝟭 D := ⟨fun X ↦ (ρ_ X).hom, fun {_ _} f ↦ rightUnitor_naturality
      f⟩
    have hStep {T₁ T₂ : D ⥤ D} {pb : D ⥤ C} {pf : C ⥤
        D} [T₁.Additive] [T₂.Additive] [pb.Additive] [pf.Additive] [PreservesFiniteLimits
        T₁] [PreservesFiniteColimits T₁] [PreservesFiniteLimits T₂] [PreservesFiniteColimits
        T₂] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb] [PreservesFiniteLimits
        pf] [PreservesFiniteColimits pf] {X₁ : D} {M U : C} (eT : T₁ ≅ pb ⋙ pf) (uN : T₂ ⟶ 𝟭 D) (eM
        : pb.obj X₁ ≅ M) (ε : U ≅ pb.obj (𝟙_ D)) (eMid : T₁.obj (𝟙_ D) ≅ T₂.obj (pf.obj U)) (hu :
        eT.hom.app (𝟙_ D) ≫ pf.map ε.inv = eMid.hom ≫ uN.app (pf.obj U)) {a b c : ℕ} (hab : a + b =
        c) (γ₁ : Ext.{u} X₁ (𝟙_ D) a) (γ₂ : Ext.{u} (pf.obj U) (𝟙_ D) b) (γ' : Ext.{u} M U a) (hγ :
        (mk₀ eM.inv).comp ((mapExactFunctor pb γ₁).comp (mk₀ ε.inv) (add_zero a)) (zero_add a) = γ')
        : (mk₀ (eT.hom.app X₁ ≫ pf.map eM.hom)).comp ((mapExactFunctor pf γ').comp γ₂ hab) (zero_add
        c) = (((mapExactFunctor T₁ γ₁).comp (mk₀ eMid.hom) (add_zero a)).comp (mapExactFunctor T₂
        γ₂) hab).comp (mk₀ (uN.app (𝟙_ D))) (add_zero c) := by
      have h1 := mapExactFunctor_comp_mk₀_natTransApp γ₂ uN; rw [Ext.id_mapExactFunctor] at h1
      have h2 := mapExactFunctor_comp_mk₀_natTransApp γ₁ eT.hom; rw [Ext.comp_mapExactFunctor] at h2
      rw [comp_assoc _ _ _ hab (add_zero b) (by omega : a + b + 0 = c), h1, ← comp_assoc _ _ _
        (add_zero a) (zero_add b) hab, comp_assoc _ _ _ (add_zero a) (add_zero 0) (add_zero a),
        mk₀_comp_mk₀, ← hu, ← mk₀_comp_mk₀ (eT.hom.app (𝟙_ D)) (pf.map ε.inv), ← comp_assoc _ _ _
        (add_zero a) (add_zero 0) (add_zero a), h2, comp_assoc _ _ _ (zero_add a) (add_zero a)
        (zero_add a), ← mapExactFunctor_mk₀, ← mapExactFunctor_comp, comp_assoc _ _ _ (zero_add a)
        hab (by omega : 0 + a + b = c), ← mk₀_comp_mk₀ (eT.hom.app X₁) (pf.map eM.hom),
        comp_assoc _ _ _ (zero_add 0) (zero_add c) (zero_add c)]
      congr 1; rw [← comp_assoc _ _ _ (zero_add a) hab (by omega : 0 + a + b = c)]; congr 1
      rw [← hγ, mapExactFunctor_comp, mapExactFunctor_mk₀, ← comp_assoc _ _ _ (zero_add 0) (zero_add
        a) (zero_add a), mk₀_comp_mk₀, ← pf.map_comp, Iso.hom_inv_id, pf.map_id]
      exact Ext.mk₀_id_comp (mapExactFunctor pf ((mapExactFunctor pb γ₁).comp (mk₀ ε.inv) (add_zero
        a)))
    have hmid : (mk₀ (eTen2.app (pf1.obj U1) ≪≫ pf2.mapIso e21).hom).comp ((mapExactFunctor pf2
        α).comp δ rfl) (zero_add (q + 2)) = (mk₀ (eTen1.app (pf2.obj U1) ≪≫ pf1.mapIso
        e12).hom).comp ((mapExactFunctor pf1 η).comp α' (add_comm 2 q)) (zero_add (q + 2)) := by
      change (mk₀ (eTen2.hom.app (pf1.obj U1) ≫ pf2.map e21.hom)).comp _ _ = (mk₀ (eTen1.hom.app
        (pf2.obj U1) ≫ pf1.map e12.hom)).comp _ _
      rw [hStep eTen2 lNat e21 ε2 (Iso.refl _) (he2U.trans (id_comp _).symm) rfl α' δ α hΔα', hStep
        eTen1 rNat e12 ε1 (Iso.refl _) (he1U.trans (id_comp _).symm) (add_comm 2 q) δ α' η rfl];
        dsimp only [lNat, rNat, Iso.refl_hom]
      rw [Ext.comp_mk₀_id, Ext.comp_mk₀_id, hinter q α', unitors_equal]
    refine ⟨α', ?_⟩
    have h := congrArg (fun γ ↦ (mk₀ (τ2 ≫ (eTen2.app (pf1.obj U1) ≪≫ pf2.mapIso e21).inv)).comp γ
      (zero_add (q + 2))) hmid
    conv_rhs at h => rw [hτeq]
    rwa [← comp_assoc _ _ _ (zero_add 0) (zero_add (q + 2)) (zero_add (q + 2)),
      ← comp_assoc _ _ _ (zero_add 0) (zero_add (q + 2)) (zero_add (q + 2)), mk₀_comp_mk₀,
      mk₀_comp_mk₀, assoc, assoc, Iso.inv_hom_id, Iso.inv_hom_id, comp_id, comp_id] at h
end AbstractExtHelpers

/-! ### Section 1: Strict-Henselian Tate Trivialization and Projection Formula -/
private theorem isPrimitiveRoot_map_of_sep {A Ω : Type u} [CommRing A] [Field Ω] {n : ℕ} (hn :
    IsUnit (n : A)) (ζ : rootsOfUnity n A) (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^
    i.val - ((ζ : Aˣ) : A) ^ j.val)) (φ : A →+* Ω) : IsPrimitiveRoot ((restrictRootsOfUnity φ n ζ).1
    : Ω) n := IsPrimitiveRoot.coe_units_iff.mpr <| isPrimitiveRoot_of_sep
    (by simpa only [map_natCast] using hn.map φ) (restrictRootsOfUnity φ n ζ) fun i j hij ↦ by
      have hu := (hsep i j hij).map φ; rw [map_sub, map_pow, map_pow] at hu; exact hu

attribute [-instance] ULift.ring in
private def rootsOfUnityFreeIsoMod {Ω : Type u} [Field Ω] (n : ℕ) [NeZero n] (ζ : rootsOfUnity n Ω)
    (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) :
    let _ := rootsOfUnityZModModule Ω n
    ModuleCat.of (ZModLift.{u} n) (ZModLift.{u} n) ≅ ModuleCat.of (ZModLift.{u} n) (Additive
      (rootsOfUnity n Ω)) := by
  let _ := rootsOfUnityZModModule Ω n
  let φ : ZModLift.{u} n →ₗ[ZModLift.{u} n] Additive (rootsOfUnity n Ω) := LinearMap.toSpanSingleton
    (ZModLift.{u} n) _ (Additive.ofMul ζ)
  have hφ_nat (m : ℕ) : (φ (m : ZModLift.{u} n)).toMul = ζ ^ m := by
    rw [show φ (m : ZModLift.{u} n) = m • φ 1 by rw [← map_nsmul, nsmul_eq_mul, mul_one],
      LinearMap.toSpanSingleton_apply_one]; rfl
  have hbij : Function.Bijective φ := ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ ULift.ext <|
    (ZMod.val_eq_zero c.down).mp <| Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one _ (by
        have h1 : (φ c).toMul = 1 := congrArg Additive.toMul hc
        rw [show (φ c).toMul = ζ ^ c.down.val by
          conv_lhs => rw [zmodLift_eq_natCast c]; exact hφ_nat c.down.val] at h1
        simpa [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] using congrArg (fun a :
          rootsOfUnity n Ω ↦ (a.1 : Ω)) h1)) (ZMod.val_lt c.down),
     fun x ↦ by
      obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' n _).mp x.toMul.2)
      refine ⟨(k : ZModLift.{u} n), Additive.toMul.injective <| Subtype.ext <| Units.ext ?_⟩
      rw [hφ_nat k, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, hk]⟩
  exact @asIso _ _ _ _ (ModuleCat.ofHom φ) ((ConcreteCategory.isIso_iff_bijective _).mpr hbij)

attribute [-instance] ULift.ring in
/-- Pre-sheafification morphism `𝟙_ ⟶ (smallEtaleMuMod Y n).obj` over `f : Y ⟶ Spec A` sending
`1 ↦ ζ`. -/
@[expose] def smallEtaleUnitToMuModOverPre {A : Type u} [CommRing A] {Y : Scheme.{u}} (f : Y ⟶ Spec
    (.of A)) (n : ℕ) [NeZero n] (ζ : rootsOfUnity n A) : 𝟙_ (Y.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModLift.{u}
    n)) ⟶ (smallEtaleMuMod Y n).obj :=
  let Λ := ZModLift.{u} n
  let bH (U : Y.Etale) : A →+* Γ(U.left, ⊤) := ((U.hom ≫ f).appTop.hom).comp (Scheme.ΓSpecIso (.of
    A)).inv.hom
  { app U :=
      let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) n
      ModuleCat.ofHom
        (LinearMap.toSpanSingleton Λ _ (Additive.ofMul (restrictRootsOfUnity (bH U.unop) n ζ)))
    naturality {U V} g := by
      let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) n
      let _ := rootsOfUnityZModModule Γ(V.unop.left, ⊤) n
      refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
      let r' : Λ := r
      let uζ : (smallEtaleMuMod Y n).obj.obj U := Additive.ofMul (restrictRootsOfUnity (bH U.unop) n
        ζ)
      let vζ : (smallEtaleMuMod Y n).obj.obj V := Additive.ofMul (restrictRootsOfUnity (bH V.unop) n
        ζ)
      have h1 : (smallEtaleMuMod Y n).obj.map g uζ = vζ := by
        apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
        change g.unop.left.appTop ((U.unop.hom ≫ f).appTop ((Scheme.ΓSpecIso (.of A)).inv ζ.1.1)) =
          (V.unop.hom ≫ f).appTop ((Scheme.ΓSpecIso (.of A)).inv ζ.1.1)
        rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← assoc,
          MorphismProperty.Over.w g.unop]
      change r' • vζ = (smallEtaleMuMod Y n).obj.map g (r' • uζ); rw [map_smul, h1] }

attribute [-instance] ULift.ring in
/-- Canonical morphism `𝟙_ ⟶ smallEtaleMuMod Y n` over `f : Y ⟶ Spec A` sending `1 ↦ ζ`. -/
@[expose] def smallEtaleUnitToMuModOver {A : Type u} [CommRing A] {Y : Scheme.{u}} (f : Y ⟶ Spec
    (.of A)) (n : ℕ) [NeZero n] (ζ : rootsOfUnity n A) : 𝟙_ (Sheaf (smallEtaleTopology Y)
    (ModuleCat.{u} (ZModLift.{u} n))) ⟶ smallEtaleMuMod Y n :=
  let Λ := ZModLift.{u} n
  (εIso (presheafToSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))).hom ≫ ((sheafificationAdjunction
    (smallEtaleTopology Y) (ModuleCat.{u} Λ)).homEquiv _ _).symm (smallEtaleUnitToMuModOverPre f n
    ζ)

attribute [-instance] ULift.ring in
private theorem smallEtaleUnitToMuModOver_stalk_eval {A : Type u} [CommRing A] {Z : Scheme.{u}} (h :
    Z ⟶ Spec (.of A)) (n : ℕ) [NeZero n] (hnZ : IsUnit (n : Γ(Z, ⊤))) (ζ : rootsOfUnity n A) {Ω :
    Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Z) :
    let Λ := ZModLift.{u} n; let _ := rootsOfUnityZModModule Ω n
    ((εIso (etaleStalk Λ t)).hom ≫ (etaleStalk Λ t).map (smallEtaleUnitToMuModOver h n ζ) ≫
      (etaleStalkMuIso t n hnZ).hom) (1 : Λ) = Additive.ofMul (restrictRootsOfUnity
      (((Scheme.ΓSpecIso (.of A)).inv ≫ (t ≫ h).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom) n ζ) :=
      by
  intro Λ _; let Φt := pointSmallEtale t; let T := Scheme.Etale.mk (𝟙 Z)
  let uT : Φt.fiber.obj T := Over.homMk t (comp_id t)
  let cPre := smallEtaleUnitToMuModOverPre h n ζ
  have hst : (εIso (etaleStalk Λ t)).hom ≫ (etaleStalk Λ t).map (smallEtaleUnitToMuModOver h n ζ) =
      Functor.LaxMonoidal.ε Φt.presheafFiber ≫ Φt.presheafFiber.map cPre := by
    let adj := sheafificationAdjunction (smallEtaleTopology Z) (ModC Λ)
    have hε' : (εIso (etaleStalk Λ t)).hom ≫ Φt.sheafFiber.map (εIso (presheafToSheaf
        (smallEtaleTopology Z) (ModC Λ))).hom = Functor.LaxMonoidal.ε Φt.presheafFiber ≫
        Φt.presheafFiber.map (toSheafify (smallEtaleTopology Z) (𝟙_ _)) :=
      (Functor.LaxMonoidal.comp_ε (presheafToSheaf (smallEtaleTopology Z) (ModC Λ))
        Φt.sheafFiber).symm.trans <| (Iso.eq_comp_inv ((Φt.presheafToSheafCompSheafFiberIso (ModC
        Λ)).app (𝟙_ _))).mpr (NatTrans.IsMonoidal.unit (τ := (Φt.presheafToSheafCompSheafFiberIso
        _).hom))
    have htri : toSheafify (smallEtaleTopology Z) (𝟙_ _) ≫ ((adj.homEquiv _ _).symm cPre).hom = cPre
      := by
      have h' := adj.homEquiv_unit (𝟙_ _) (smallEtaleMuMod Z n) ((adj.homEquiv _ _).symm cPre)
      rw [Equiv.apply_symm_apply] at h'; exact h'.symm
    dsimp only [smallEtaleUnitToMuModOver]; rw [Functor.map_comp, ← assoc, hε']
    exact (assoc ..).trans <| congrArg (Functor.LaxMonoidal.ε Φt.presheafFiber ≫ ·)
      ((Φt.presheafFiber.map_comp _ _).symm.trans (congrArg Φt.presheafFiber.map htri))
  have hev : ((εIso (etaleStalk Λ t)).hom ≫ (etaleStalk Λ t).map (smallEtaleUnitToMuModOver h n ζ))
      (1 : Λ) = Φt.toPresheafFiber T uT (smallEtaleMuMod Z n).obj (cPre.app (op T) (1 : Λ)) := by
    rw [hst]; change Φt.presheafFiber.map cPre ((Functor.LaxMonoidal.ε (Φt.presheafFiber (A := ModC
      Λ))) (1 : Λ)) = _
    rw [Φt.toPresheafFiber_ε T uT]
    exact ConcreteCategory.congr_hom (Φt.toPresheafFiber_naturality cPre T uT) (1 : Λ)
  apply Additive.toMul.injective
  change ((etaleStalkMuIso t n hnZ).hom (((εIso (etaleStalk Λ t)).hom ≫ (etaleStalk Λ t).map
    (smallEtaleUnitToMuModOver h n ζ)) (1 : Λ))).toMul = _
  rw [hev, etaleStalkMuIso_hom_toPresheafFiber t n hnZ T uT (cPre.app (op T) (1 : Λ))]
  have hc1 : (cPre.app (op T) (1 : Λ)).toMul = restrictRootsOfUnity ((((𝟙 Z ≫ h) : Z ⟶ Spec (.of
      A)).appTop.hom).comp (Scheme.ΓSpecIso (.of A)).inv.hom) n ζ := by
    let _ := rootsOfUnityZModModule Γ(T.left, ⊤) n
    exact congrArg Additive.toMul (LinearMap.toSpanSingleton_apply_one Λ (Additive (rootsOfUnity n
      Γ(T.left, ⊤))) _)
  change restrictRootsOfUnity _ n (cPre.app (op T) (1 : Λ)).toMul = _; rw [hc1]
  apply Subtype.ext; apply Units.ext
  change (Scheme.ΓSpecIso (.of Ω)).hom (t.appTop ((𝟙 Z ≫ h).appTop ((Scheme.ΓSpecIso (.of A)).inv
    ζ.1.1))) = _
  rw [id_comp, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← assoc, ←
    Scheme.Hom.comp_appTop]; rfl

attribute [-instance] ULift.ring in
/-- When `ζ ∈ μ_n(A)` has unit differences `ζ^i - ζ^j ∈ Aˣ` (`i ≠ j`), `smallEtaleUnitToMuModOver`
is an isomorphism of étale `ZModLift n`-module sheaves on every `A`-scheme `Y`. -/
theorem isIso_smallEtaleUnitToMuModOver {A : Type u} [CommRing A] {Y : Scheme.{u}} (f : Y ⟶ Spec
    (.of A)) (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) (ζ : rootsOfUnity n A) (hsep : ∀ i j : Fin n,
    i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val)) : IsIso
    (smallEtaleUnitToMuModOver f n ζ) := by
  let Λ := ZModLift.{u} n; let φ := smallEtaleUnitToMuModOver f n ζ
  have hnY : IsUnit (n : Γ(Y, ⊤)) := isUnit_natCast_of_hom f (by
    simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  refine isIso_of_forall_isIso_etaleStalk φ fun Ω _ _ s ↦ ?_
  let _ := rootsOfUnityZModModule Ω n
  let fA : A →+* Ω := ((Scheme.ΓSpecIso (.of A)).inv ≫ (s ≫ f).appTop ≫ (Scheme.ΓSpecIso (.of
    Ω)).hom).hom
  let eT := etaleStalkMuIso s n hnY
  have hcomp : (εIso (etaleStalk Λ s)).hom ≫ (etaleStalk Λ s).map φ ≫ eT.hom =
    (rootsOfUnityFreeIsoMod n (restrictRootsOfUnity fA n ζ) (isPrimitiveRoot_map_of_sep hn ζ hsep
    fA)).hom :=
    ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
      rw [show r = r • (1 : Λ) from (mul_one r).symm, map_smul, map_smul]; congr 1
      exact (smallEtaleUnitToMuModOver_stalk_eval f n hnY ζ s).trans
        (LinearMap.toSpanSingleton_apply_one Λ (Additive (rootsOfUnity n Ω)) _).symm
  have _ : IsIso ((εIso (etaleStalk Λ s)).hom ≫ (etaleStalk Λ s).map φ ≫ eT.hom) := hcomp ▸
    inferInstance
  have _ := IsIso.of_isIso_comp_left (εIso (etaleStalk Λ s)).hom ((etaleStalk Λ s).map φ ≫ eT.hom)
  exact IsIso.of_isIso_comp_right _ eT.hom

attribute [-instance] ULift.ring in
/-- Over a strictly Henselian local ring `A` with `IsUnit (n : A)`, every `A`-scheme `Y` admits
a canonical isomorphism `𝟙_ ≅ smallEtaleMuMod Y n` in `Sh(Y_ét, Mod_{ZModLift n})`. -/
@[expose] def smallEtaleUnitIsoMuModOver {A : Type u} [CommRing A] [HenselianLocalRing
    A] [IsSepClosed (IsLocalRing.ResidueField A)] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) (n :
    ℕ) [NeZero n] (hn : IsUnit (n : A)) : 𝟙_ (Sheaf (smallEtaleTopology Y) (ModuleCat.{u}
    (ZModLift.{u} n))) ≅ smallEtaleMuMod Y n :=
  let hζ := exists_primitiveRoot_of_strictlyHenselian A hn
  @asIso _ _ _ _ (smallEtaleUnitToMuModOver f n hζ.choose) (isIso_smallEtaleUnitToMuModOver f n hn
    hζ.choose hζ.choose_spec.1)

attribute [-instance] ULift.ring in
/-- Over a strictly Henselian local ring `A` with `IsUnit (n : A)`, `smallEtaleMu Y n` is
isomorphic to `U(𝟙_)`. -/
@[expose] def smallEtaleMuIsoUnitOver {A : Type u} [CommRing A] [HenselianLocalRing A] [IsSepClosed
    (IsLocalRing.ResidueField A)] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) (n : ℕ) [NeZero n] (hn :
    IsUnit (n : A)) : smallEtaleMu Y n ≅ (forgetModSheaf Y (ZModLift.{u} n)).obj (𝟙_ (Sheaf
    (smallEtaleTopology Y) (ModuleCat.{u} (ZModLift.{u} n)))) := (smallEtaleMuModForgetIso Y n).symm
    ≪≫ (forgetModSheaf Y (ZModLift.{u} n)).mapIso (smallEtaleUnitIsoMuModOver f n hn).symm

private theorem etaleMod_hom_ext_of_stalk {X : Scheme.{u}} {Λ : Type u} [CommRing Λ] {F G : EtMod X
    Λ} {φ ψ : F ⟶ G} (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
    (etaleStalk Λ s).map φ = (etaleStalk Λ s).map ψ) : φ = ψ := by
  have : IsIso (kernel.ι (φ - ψ)) := isIso_of_forall_isIso_etaleStalk (kernel.ι (φ - ψ)) fun Ω _ _ s
    ↦ by
      let Φ := etaleStalk Λ s
      have h0 : Φ.map (φ - ψ) = 0 := by rw [Functor.map_sub, sub_eq_zero]; exact h Ω s
      have : IsIso (kernel.ι (Φ.map (φ - ψ))) := ⟨⟨kernel.lift _ (𝟙 _) (by simp [h0]), (cancel_mono
        (kernel.ι _)).mp (by simp), kernel.lift_ι _ _ _⟩⟩
      rw [← kernelComparison_comp_ι (φ - ψ) Φ]; exact IsIso.comp_isIso
  exact sub_eq_zero.mp ((cancel_epi (kernel.ι (φ - ψ))).mp (by rw [kernel.condition, comp_zero]))

private theorem exists_lift_closedImmersion_of_field' {Z X : Scheme.{u}} (i : Z ⟶
    X) [IsClosedImmersion i] {Ω : Type u} [Field Ω] (xbar : Spec (.of Ω) ⟶ X) (hx : xbar default ∈
    Set.range i) : ∃ zbar : Spec (.of Ω) ⟶ Z, zbar ≫ i = xbar := by
  obtain ⟨z, hz⟩ := hx
  have hker : i.ker ≤ xbar.ker := Scheme.IdealSheafData.le_def.mpr fun U s hs ↦ by
    by_cases hmem : xbar default ∈ U.1
    · have hi0 : i.stalkMap z (X.presheaf.germ U.1 (i z) (hz ▸ hmem) s) = 0 := by
        rw [Scheme.Hom.germ_stalkMap_apply, show i.app U.1 s = 0 by simpa [Scheme.Hom.ker_apply]
          using hs, map_zero]
      have hmem' : X.presheaf.germ U.1 (xbar default) hmem s ∈ IsLocalRing.maximalIdeal _ := (fun (y
        : X) (hy : y ∈ U.1) (heq : y = xbar default) (h : X.presheaf.germ U.1 y hy s ∈
        IsLocalRing.maximalIdeal _) ↦ by subst heq; exact h) (i z) (hz ▸ hmem) hz (by_contra fun hu
        ↦ not_isUnit_zero (hi0 ▸ (IsLocalRing.notMem_maximalIdeal.mp hu).map (i.stalkMap z).hom))
      have hF : IsField Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) := MulEquiv.isField (Field.toIsField Ω)
        (((Spec (.of Ω)).presheaf.mapIso (eqToIso (eq_top_iff.mpr fun a _ ↦ Subsingleton.elim a
        default ▸ hmem).symm).op ≪≫ Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv.toMulEquiv)
      rw [Scheme.Hom.ker_apply]; by_contra hne
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem' (isUnit_of_map_unit (xbar.stalkMap
        default).hom _ (by rw [Scheme.Hom.germ_stalkMap_apply]; exact (isUnit_iff_exists_inv.mpr
        (hF.mul_inv_cancel hne)).map ((Spec (.of Ω)).presheaf.germ _ default hmem).hom))
    · have hU_bot : xbar ⁻¹ᵁ U.1 = ⊥ := eq_bot_iff.mpr fun a ha ↦ hmem (Subsingleton.elim a default
        ▸ ha)
      have hsub : Subsingleton Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) := by rw [hU_bot]; infer_instance
      rw [Scheme.Hom.ker_apply]; exact hsub.elim _ _
  exact ⟨IsClosedImmersion.lift i xbar hker, IsClosedImmersion.lift_fac i xbar hker⟩

attribute [-instance] ULift.ring in
/-- Pullback compatibility of `smallEtaleUnitIsoMuModOver` along a morphism `g : X ⟶ Y` of
`A`-schemes. -/
theorem smallEtaleUnitIsoMuModOver_pullback {A : Type u} [CommRing A] [HenselianLocalRing
    A] [IsSepClosed (IsLocalRing.ResidueField A)] {X Y : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Spec (.of
    A)) (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) :
    let Λ := ZModLift.{u} n
    let hnY : IsUnit (n : Γ(Y, ⊤)) := isUnit_natCast_of_hom f (by
      simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of A)).inv.hom)
    (Functor.Monoidal.εIso (g.smallEtalePullback (ModuleCat.{u} Λ))).hom ≫ (g.smallEtalePullback
      (ModuleCat.{u} Λ)).map (smallEtaleUnitIsoMuModOver f n hn).hom ≫ (smallEtaleMuModPullbackIso g
      n hnY).hom = (smallEtaleUnitIsoMuModOver (g ≫ f) n hn).hom := by
  intro Λ hnY; let ζ := (exists_primitiveRoot_of_strictlyHenselian A hn).choose; let pb := pbMod g Λ
  refine etaleMod_hom_ext_of_stalk fun Ω _ _ s ↦ ?_
  let _ := rootsOfUnityZModModule Ω n; let stX := etaleStalk Λ s; let stY := etaleStalk Λ (s ≫ g)
  let eSt := smallEtalePullbackStalkIsoMod g Λ s
  let eμX := etaleStalkMuIso s n (isUnit_natCast_of_hom g hnY)
  apply (cancel_epi (εIso stX).hom).mp; apply (cancel_mono eμX.hom).mp
  refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
  rw [show r = r • (1 : Λ) from (mul_one r).symm, map_smul, map_smul]; congr 1
  have hεpb : (εIso stX).hom ≫ stX.map (εIso pb).hom = (εIso stY).hom ≫ eSt.inv.app (𝟙_ _) := by
    have hη := etaleStalk_smallEtalePullback_η g Λ s
    rw [← Functor.Monoidal.εIso_hom, ← Functor.Monoidal.εIso_hom] at hη
    rw [show (εIso stX).hom = (εIso stY).hom ≫ eSt.inv.app (𝟙_ _) ≫ stX.map (εIso pb).inv from
      hη.symm, assoc, assoc, ← stX.map_comp, Iso.inv_hom_id, stX.map_id]
    exact congrArg ((εIso stY).hom ≫ ·) (comp_id _)
  have hnat : eSt.inv.app (𝟙_ _) ≫ stX.map (pb.map (smallEtaleUnitToMuModOver f n ζ)) = stY.map
    (smallEtaleUnitToMuModOver f n ζ) ≫ eSt.inv.app (smallEtaleMuMod Y n) := (eSt.inv.naturality
    (smallEtaleUnitToMuModOver f n ζ)).symm
  simp only [Functor.map_comp, assoc]
  change ((εIso stX).hom ≫ stX.map (εIso pb).hom ≫ stX.map (pb.map (smallEtaleUnitToMuModOver f n
    ζ)) ≫ stX.map (smallEtaleMuModPullbackIso g n hnY).hom ≫ eμX.hom) (1 : Λ) = _
  rw [← assoc (εIso stX).hom, hεpb, assoc, ← assoc (eSt.inv.app _), hnat, assoc,
    etaleStalk_smallEtaleMuModPullbackIso g n hnY s]
  refine (smallEtaleUnitToMuModOver_stalk_eval f n hnY ζ (s ≫ g)).trans
    ((smallEtaleUnitToMuModOver_stalk_eval (g ≫ f) n (isUnit_natCast_of_hom g hnY) ζ s).symm ▸ ?_)
  congr 1

private theorem isIso_stalk_closedPushforwardUnitHom {Z Y : Scheme.{u}} (i : Z ⟶
    Y) [IsClosedImmersion i] (Λ : Type u) [CommRing Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (zbar
    : Spec (.of Ω) ⟶ Z) : IsIso ((etaleStalk Λ (zbar ≫ i)).map (closedPushforwardUnitHom i Λ)) := by
  rw [show closedPushforwardUnitHom i Λ = (adjMod i Λ).homEquiv (𝟙_ _) (𝟙_ _) (εIso (pbMod i Λ)).inv
    from rfl, (adjMod i Λ).homEquiv_unit, Functor.map_comp]
  have _ := instIsIsoStalkClosedPushforwardModUnit i Λ (𝟙_ _) zbar; exact IsIso.comp_isIso

private def closedPushforwardTensorNat {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] (Λ :
    Type u) [CommRing Λ] : tensorLeft ((pfMod i Λ).obj (𝟙_ _)) ⟶ pbMod i Λ ⋙ pfMod i Λ :=
  let eCou : (pbMod i Λ).obj ((pfMod i Λ).obj (𝟙_ _)) ≅ 𝟙_ _ := asIso ((adjMod i Λ).counit.app (𝟙_
    _))
  { app M := (adjMod i Λ).homEquiv ((pfMod i Λ).obj (𝟙_ _) ⊗ M) ((pbMod i Λ).obj M)
      ((Functor.Monoidal.μIso (pbMod i Λ) ((pfMod i Λ).obj (𝟙_ _)) M).inv ≫ (eCou.hom ▷ (pbMod i
      Λ).obj M) ≫ (λ_ ((pbMod i Λ).obj M)).hom)
    naturality {M₁ M₂} φ := by
      apply ((adjMod i Λ).homEquiv ((pfMod i Λ).obj (𝟙_ _) ⊗ M₁) _).symm.injective
      dsimp only [curriedTensor_obj_obj, curriedTensor_obj_map, Functor.comp_map]
      rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, Functor.Monoidal.μIso_inv,
        Functor.Monoidal.μIso_inv, ← assoc, ← Functor.OplaxMonoidal.δ_natural_right (pbMod i Λ) _ φ,
        assoc, ← assoc ((pbMod i Λ).obj _ ◁ _), whisker_exchange, assoc, leftUnitor_naturality,
        assoc, assoc] }

private theorem closedPushforwardTensorNat_unit {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (Λ : Type u) [CommRing Λ] (M : EtMod Y Λ) : (λ_ M).inv ≫ (closedPushforwardUnitHom i Λ ▷ M) ≫
    (closedPushforwardTensorNat i Λ).app M = (adjMod i Λ).unit.app M := by
  let pb := pbMod i Λ; let adj := adjMod i Λ; apply (adj.homEquiv M (pb.obj M)).symm.injective
  rw [← assoc, Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_symm_unit]
  dsimp only [closedPushforwardTensorNat]; rw [Equiv.symm_apply_apply]
  have h2' : pb.map (closedPushforwardUnitHom i Λ) ≫ (asIso (adj.counit.app (𝟙_ _))).hom = (εIso
    pb).inv := (adj.homEquiv_counit (𝟙_ _) (𝟙_ _) (closedPushforwardUnitHom i Λ)).symm.trans
    (Equiv.symm_apply_apply _ _)
  rw [Functor.map_comp, assoc, Functor.Monoidal.μIso_inv, ← assoc (pb.map (_ ▷ M)), ←
    Functor.OplaxMonoidal.δ_natural_left pb (closedPushforwardUnitHom i Λ) M, assoc, ←
    comp_whiskerRight_assoc, h2', ← Functor.Monoidal.μIso_inv]
  have hlu := Functor.OplaxMonoidal.left_unitality pb M
  rw [← Functor.Monoidal.μIso_inv, ← Functor.Monoidal.εIso_inv] at hlu
  rw [← assoc (Functor.Monoidal.μIso pb (𝟙_ _) M).inv, ← assoc (pb.map (λ_ M).inv), ← hlu,
    Iso.inv_hom_id]

/-- **Closed-Immersion Projection Formula** (`tensorLeft (i_* Λ_Z) ≅ i^* ⋙ i_*`): for any closed
immersion `i : Z ↪ Y` and commutative ring `Λ`, tensoring with `i_* Λ_Z` is naturally isomorphic
to `i_* ∘ i^*` in `Sh(Y_ét, Mod_Λ)`. -/
def closedPushforwardTensorIso {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] (Λ : Type
    u) [CommRing Λ] : tensorLeft ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj (𝟙_ (Sheaf
    (smallEtaleTopology Z) (ModuleCat.{u} Λ)))) ≅ i.smallEtalePullback (ModuleCat.{u} Λ) ⋙
    i.smallEtalePushforward (ModuleCat.{u} Λ) := by
  let nat := closedPushforwardTensorNat i Λ
  have _ (M : EtMod Y Λ) : IsIso (nat.app M) := isIso_of_forall_isIso_etaleStalk (nat.app M) fun Ω _
    _ ybar ↦ by
      let stY := etaleStalk Λ ybar
      by_cases hmem : ybar default ∈ Set.range i
      · obtain ⟨zbar, rfl⟩ := exists_lift_closedImmersion_of_field' i ybar hmem
        have hst : stY.map ((adjMod i Λ).unit.app M) = stY.map (λ_ M).inv ≫ stY.map
          (closedPushforwardUnitHom i Λ ▷ M) ≫ stY.map (nat.app M) := by
          rw [← closedPushforwardTensorNat_unit i Λ M, stY.map_comp, stY.map_comp]
        have _ : IsIso (stY.map (closedPushforwardUnitHom i Λ ▷ M)) := by
          have hμ := Functor.LaxMonoidal.μ_natural stY (closedPushforwardUnitHom i Λ) (𝟙 M);
            rw [stY.map_id] at hμ
          have _ := isIso_stalk_closedPushforwardUnitHom i Λ zbar
          have _ : IsIso (Functor.LaxMonoidal.μ stY (𝟙_ _) M ≫ stY.map (closedPushforwardUnitHom i Λ
            ⊗ₘ 𝟙 M)) := hμ ▸ IsIso.comp_isIso
          rw [← tensorHom_id]; exact IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ stY (𝟙_ _) M) _
        have _ : IsIso (stY.map (λ_ M).inv ≫ stY.map (closedPushforwardUnitHom i Λ ▷ M) ≫ stY.map
          (nat.app M)) := hst ▸ instIsIsoStalkClosedPushforwardModUnit i Λ M zbar
        have _ := IsIso.of_isIso_comp_left (stY.map (λ_ M).inv) (stY.map (closedPushforwardUnitHom i
          Λ ▷ M) ≫ stY.map (nat.app M))
        exact IsIso.of_isIso_comp_left (stY.map (closedPushforwardUnitHom i Λ ▷ M)) _
      · have hZsrc : IsZero (stY.obj ((pfMod i Λ).obj (𝟙_ _) ⊗ M)) := ((tensorRight (stY.obj
          M)).map_isZero (isZero_closedPushforwardModStalk_of_notMem i Λ (𝟙_ _) ybar hmem)).of_iso
          (Functor.Monoidal.μIso stY ((pfMod i Λ).obj (𝟙_ _)) M).symm
        exact ⟨⟨0, hZsrc.eq_of_src _ _, (isZero_closedPushforwardModStalk_of_notMem i Λ ((pbMod i
          Λ).obj M) ybar hmem).eq_of_src _ _⟩⟩
  have _ : IsIso nat := NatIso.isIso_of_isIso_app nat; exact asIso nat

/-- Under `closedPushforwardTensorIso`, precomposing with `closedPushforwardUnitHom i Λ ▷ M`
recovers the adjunction unit `M ⟶ i_* i^* M`. -/
theorem closedPushforwardUnitHom_whiskerRight_comp_tensorIso {Z Y : Scheme.{u}} (i : Z ⟶
    Y) [IsClosedImmersion i] (Λ : Type u) [CommRing Λ] (M : Sheaf (smallEtaleTopology Y)
    (ModuleCat.{u} Λ)) : (λ_ M).inv ≫ (closedPushforwardUnitHom i Λ ▷ M) ≫
    (closedPushforwardTensorIso i Λ).hom.app M = (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app
    M := closedPushforwardTensorNat_unit i Λ M

/-! ### Section 2: Self-Product Section Geometry and Presheaf Pullback Vanishing -/
/-- Horizontal infinity section `i₁ : ℙ¹_A ↪ ℙ¹_A ×_A ℙ¹_A` (`y ↦ (∞, y)`). -/
@[expose] def projLineHorizSection (A : Type u) [CommRing A] : projectiveLine A ⟶ projLineSelfProd A
    :=
  pullback.lift ((projectiveLine A ↘ Spec (.of A)) ≫ infinitySection A ≫ (projSpaceSchemeIsoOver A
    2).hom ≫ projSpaceToZ (Spec (.of A)) 2) (𝟙 (projectiveLine A)) (by rw [assoc, assoc, assoc,
    pullback.condition, comp_schemeToSpecULiftZ, comp_schemeToSpecULiftZ, comp_schemeToSpecULiftZ,
    comp_schemeToSpecULiftZ, id_comp])

/-- `i₁ ≫ p₂ = 𝟙`. -/
@[reassoc (attr := simp)] theorem projLineHorizSection_snd (A : Type u) [CommRing A] :
    projLineHorizSection A ≫ projLineSelfProdSnd A = 𝟙 (projectiveLine A) := pullback.lift_snd ..

/-- `i₁ ≫ p₁ = π ≫ ∞`. -/
@[reassoc (attr := simp)] theorem projLineHorizSection_fst (A : Type u) [CommRing A] :
    projLineHorizSection A ≫ projLineSelfProdFst A = (projectiveLine A ↘ Spec (.of A)) ≫
    infinitySection A := by
  have h1 : projLineHorizSection A ≫ projSpaceBaseChangeMap (projectiveLine A ↘ Spec (.of A)) 2 =
      (projectiveLine A ↘ Spec (.of A)) ≫ infinitySection A ≫ (projSpaceSchemeIsoOver A 2).hom :=
      pullback.hom_ext
    (by rw [assoc, projSpaceBaseChangeMap_toZ]; exact pullback.lift_fst ..)
    (by
      rw [assoc, projSpaceBaseChangeMap_proj, projLineHorizSection_snd_assoc, assoc, assoc,
        projSpaceSchemeIsoOver_hom_proj]
      exact (comp_id _).symm.trans (congrArg (_ ≫ ·) (infinitySection A |> fun _ ↦
        (projectiveLine.infinitySection_over A).symm)))
  change projLineHorizSection A ≫ (projSpaceBaseChangeMap (projectiveLine A ↘ Spec (.of A)) 2 ≫
    (projSpaceSchemeIsoOver A 2).inv) = _; rw [← assoc, h1, assoc, assoc, Iso.hom_inv_id, comp_id]

/-- The horizontal infinity section `i₁ : ℙ¹_A ↪ ℙ¹_A ×_A ℙ¹_A` is a closed immersion. -/
instance instIsClosedImmersionProjLineHorizSection (A : Type u) [CommRing A] : IsClosedImmersion
    (projLineHorizSection A) := by
  have _ : IsSeparated (projLineSelfProdSnd A) := show IsSeparated (pullback.snd _ _) from
    inferInstance
  exact (projLineHorizSection A).isClosedImmersion_of_comp_eq_id (projLineHorizSection_snd A)

/-- `p₁ ≫ π = p₂ ≫ π` on `ℙ¹_A ×_A ℙ¹_A`. -/
theorem projLineSelfProd_fst_comp_over (A : Type u) [CommRing A] : projLineSelfProdFst A ≫
    (projectiveLine A ↘ Spec (.of A)) = projLineSelfProdSnd A ≫ (projectiveLine A ↘ Spec (.of A)) :=
  (assoc ..).trans <| (congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).mpr (projSpaceSchemeIsoOver_hom_proj A
    2).symm)).trans (projSpaceBaseChangeMap_proj _ 2)

/-- `∞ ≫ Δ = ∞ ≫ i₁`. -/
theorem infinitySection_comp_diag_eq_horizSection (A : Type u) [CommRing A] :
    projectiveLine.infinitySection A ≫ projLineDiag A = projectiveLine.infinitySection A ≫
    projLineHorizSection A := pullback.hom_ext (by
      change (infinitySection A ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = (infinitySection A ≫
        projLineHorizSection A) ≫ pullback.fst _ _
      dsimp only [projLineHorizSection]
      rw [assoc, assoc, pullback.lift_fst, pullback.lift_fst, ← assoc (infinitySection A)
        (projectiveLine A ↘ Spec (.of A)), projectiveLine.infinitySection_over, id_comp])
    (by rw [assoc, assoc, projLineDiag_snd, projLineHorizSection_snd])

private theorem unit_hom_ext_of_ε {Y : Scheme.{u}} (Λ : Type u) [CommRing Λ] {M : EtMod Y Λ} {φ ψ :
    𝟙_ (EtMod Y Λ) ⟶ M} (h : ∀ U : Y.Etale,
      let _ := (sheafificationAdjunction (smallEtaleTopology Y) (ModC Λ)).rightAdjointLaxMonoidal
      (Functor.LaxMonoidal.ε (sheafToPresheaf (smallEtaleTopology Y) (ModC Λ))).app (op U) ≫
        φ.hom.app (op U) = (Functor.LaxMonoidal.ε (sheafToPresheaf (smallEtaleTopology Y) (ModC
        Λ))).app (op U) ≫ ψ.hom.app (op U)) : φ = ψ := by
  let L := presheafToSheaf (smallEtaleTopology Y) (ModC Λ); let ad := sheafificationAdjunction
    (smallEtaleTopology Y) (ModC Λ)
  apply (cancel_epi (εIso L).inv).mp; apply (ad.homEquiv (𝟙_ (Y.Etaleᵒᵖ ⥤ ModC Λ)) M).injective
  refine NatTrans.ext <| funext fun U ↦ ?_
  have hε (g : 𝟙_ (EtMod Y Λ) ⟶ M) : (ad.homEquiv (𝟙_ _) M ((εIso L).inv ≫ g)).app U = (let _ :=
      ad.rightAdjointLaxMonoidal; (Functor.LaxMonoidal.ε (sheafToPresheaf (smallEtaleTopology Y)
      (ModC Λ))).app U ≫ g.hom.app U) := by
    rw [ad.homEquiv_unit]
    change (toSheafify (smallEtaleTopology Y) (𝟙_ _) ≫ (Functor.OplaxMonoidal.η L).hom ≫ g.hom).app
      U = _
    rw [← assoc]; congr 1
  rw [hε φ, hε ψ]; exact h U.unop

private theorem closedPushforwardUnitHom_eq_ε {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing
    Λ] : closedPushforwardUnitHom f Λ = Functor.LaxMonoidal.ε (pfMod f Λ) := by
  rw [show closedPushforwardUnitHom f Λ = (adjMod f Λ).homEquiv (𝟙_ _) (𝟙_ _) (εIso (pbMod f Λ)).inv
    from rfl,
    show (εIso (pbMod f Λ)).inv = Functor.OplaxMonoidal.η (pbMod f Λ) from rfl,
    Adjunction.leftAdjointOplaxMonoidal_η, Equiv.apply_symm_apply]

private def smallEtaleBaseChangeCompIso {X Y Z : Scheme.{u}} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) : (g₁ ≫
    g₂).smallEtaleBaseChange ≅ g₂.smallEtaleBaseChange ⋙ g₁.smallEtaleBaseChange :=
    ((Functor.FullyFaithful.ofFullyFaithful (Scheme.Etale.forget X)).whiskeringRight
    Z.Etale).preimageIso <| (g₁ ≫ g₂).smallEtaleBaseChangeCompForgetIso ≪≫ Functor.isoWhiskerLeft
    (Scheme.Etale.forget Z) (Over.pullbackComp g₁ g₂) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight g₂.smallEtaleBaseChangeCompForgetIso.symm _ ≪≫ Functor.associator _ _ _
    ≪≫ Functor.isoWhiskerLeft g₂.smallEtaleBaseChange g₁.smallEtaleBaseChangeCompForgetIso.symm ≪≫
    (Functor.associator _ _ _).symm

private def smallEtalePushforwardCompIsoMod {X Y Z : Scheme.{u}} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (Λ : Type
    u) [CommRing Λ] : pfMod g₁ Λ ⋙ pfMod g₂ Λ ≅ pfMod (g₁ ≫ g₂) Λ :=
  let e := smallEtaleBaseChangeCompIso g₁ g₂
  NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ <| NatIso.ofComponents (fun U ↦ M.obj.mapIso
    (e.app U.unop).op) fun {_ _} h ↦ ((M.obj.map_comp _ _).symm.trans (congrArg (fun m ↦ M.obj.map
    m.op) (e.hom.naturality h.unop).symm)).trans (M.obj.map_comp _ _)) fun {_ _} α ↦ Sheaf.hom_ext
    <| NatTrans.ext <| funext fun U ↦
    (α.hom.naturality (e.hom.app U.unop).op).symm

@[reassoc] private theorem closedPushforwardUnitHom_comp {X Y Z : Scheme.{u}} (g₁ : X ⟶ Y) (g₂ : Y ⟶
    Z) (Λ : Type u) [CommRing Λ] : closedPushforwardUnitHom g₂ Λ ≫ (pfMod g₂ Λ).map
    (closedPushforwardUnitHom g₁ Λ) ≫ (smallEtalePushforwardCompIsoMod g₁ g₂ Λ).hom.app (𝟙_ _) =
    closedPushforwardUnitHom (g₁ ≫ g₂) Λ := by
  refine unit_hom_ext_of_ε Λ fun U ↦ ?_; dsimp only
  let _ := (sheafificationAdjunction (smallEtaleTopology Z) (ModC Λ)).rightAdjointLaxMonoidal
  let _ := (sheafificationAdjunction (smallEtaleTopology Y) (ModC Λ)).rightAdjointLaxMonoidal
  let _ := (sheafificationAdjunction (smallEtaleTopology X) (ModC Λ)).rightAdjointLaxMonoidal
  rw [closedPushforwardUnitHom_eq_ε g₂ Λ, closedPushforwardUnitHom_eq_ε g₁ Λ,
    closedPushforwardUnitHom_eq_ε (g₁ ≫ g₂) Λ]
  have hRHS := ε_sheafToPresheaf_comp_pushforward (g₁ ≫ g₂) Λ U
  have h2 := ε_sheafToPresheaf_comp_pushforward g₂ Λ U
  have h1 := ε_sheafToPresheaf_comp_pushforward g₁ Λ (g₂.smallEtaleBaseChange.obj U)
  dsimp only at hRHS h2 h1; rw [hRHS]; let εX := Functor.LaxMonoidal.ε (sheafToPresheaf
    (smallEtaleTopology X) (ModC Λ))
  change (Functor.LaxMonoidal.ε (sheafToPresheaf (smallEtaleTopology Z) (ModC Λ))).app (op U) ≫
    (Functor.LaxMonoidal.ε (pfMod g₂ Λ)).hom.app (op U) ≫ (Functor.LaxMonoidal.ε (pfMod g₁
    Λ)).hom.app (op (g₂.smallEtaleBaseChange.obj U)) ≫ ((smallEtalePushforwardCompIsoMod g₁ g₂
    Λ).hom.app _).hom.app (op U) = _
  refine (assoc ..).symm.trans <| (congrArg (· ≫ _) h2).trans <| (assoc ..).symm.trans <| (congrArg
    (· ≫ _) h1).trans ?_
  change εX.app (op (g₁.smallEtaleBaseChange.obj (g₂.smallEtaleBaseChange.obj U))) ≫ (𝟙_ (EtMod X
    Λ)).obj.map ((smallEtaleBaseChangeCompIso g₁ g₂).hom.app U).op = εX.app (op ((g₁ ≫
    g₂).smallEtaleBaseChange.obj U))
  simpa using (εX.naturality ((smallEtaleBaseChangeCompIso g₁ g₂).hom.app U).op).symm

private def closedUnitBaseChangeHom {Z' Z X Y : Scheme.{u}} (i' : Z' ⟶ X) (i : Z ⟶ Y) (g : Z' ⟶ Z)
    (f : X ⟶ Y) (hsq : i' ≫ f = g ≫ i) (Λ : Type u) [CommRing Λ] : (pbMod f Λ).obj ((pfMod i Λ).obj
    (𝟙_ _)) ⟶ (pfMod i' Λ).obj (𝟙_ _) :=
  let eComp : pfMod i' Λ ⋙ pfMod f Λ ≅ pfMod g Λ ⋙ pfMod i Λ := smallEtalePushforwardCompIsoMod i' f
    Λ ≪≫ eqToIso (congrArg (fun h ↦ pfMod h Λ) hsq) ≪≫ (smallEtalePushforwardCompIsoMod g i Λ).symm
  ((adjMod f Λ).homEquiv _ _).symm ((pfMod i Λ).map (closedPushforwardUnitHom g Λ) ≫ eComp.inv.app
    (𝟙_ _))

private theorem closedUnitBaseChangeHom_unit {Z' Z X Y : Scheme.{u}} (i' : Z' ⟶ X) (i : Z ⟶ Y) (g :
    Z' ⟶ Z) (f : X ⟶ Y) (hsq : i' ≫ f = g ≫ i) (Λ : Type u) [CommRing Λ] : (pbMod f Λ).map
    (closedPushforwardUnitHom i Λ) ≫ closedUnitBaseChangeHom i' i g f hsq Λ = (εIso (pbMod f Λ)).inv
    ≫ closedPushforwardUnitHom i' Λ := by
  let eEq : pfMod (i' ≫ f) Λ ≅ pfMod (g ≫ i) Λ := eqToIso (congrArg (fun h ↦ pfMod h Λ) hsq)
  apply ((adjMod f Λ).homEquiv (𝟙_ _) ((pfMod i' Λ).obj (𝟙_ _))).injective
  dsimp only [closedUnitBaseChangeHom]
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
  have hL : (adjMod f Λ).homEquiv (𝟙_ _) ((pfMod i' Λ).obj (𝟙_ _)) ((εIso (pbMod f Λ)).inv ≫
    closedPushforwardUnitHom i' Λ) = closedPushforwardUnitHom f Λ ≫ (pfMod f Λ).map
    (closedPushforwardUnitHom i' Λ) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← assoc]
    exact congrArg (· ≫ _) ((adjMod f Λ).homEquiv_unit (𝟙_ _) (𝟙_ _) (εIso (pbMod f Λ)).inv).symm
  rw [hL, ← cancel_mono ((smallEtalePushforwardCompIsoMod i' f Λ).hom.app (𝟙_ _)), assoc
    (closedPushforwardUnitHom f Λ), closedPushforwardUnitHom_comp i' f Λ]
  have heq : ∀ {h₁ h₂ : Z' ⟶ Y} (hh : h₁ = h₂), closedPushforwardUnitHom h₂ Λ ≫ ((eqToIso (congrArg
    (fun h ↦ pfMod h Λ) hh) : pfMod h₁ Λ ≅ pfMod h₂ Λ).inv.app (𝟙_ _)) = closedPushforwardUnitHom h₁
    Λ := by rintro h₁ _ rfl; simp
  have hR : ((smallEtalePushforwardCompIsoMod i' f Λ ≪≫ eEq ≪≫ (smallEtalePushforwardCompIsoMod g i
    Λ).symm).inv.app (𝟙_ _)) ≫ (smallEtalePushforwardCompIsoMod i' f Λ).hom.app (𝟙_ _) =
    (smallEtalePushforwardCompIsoMod g i Λ).hom.app (𝟙_ _) ≫ eEq.inv.app (𝟙_ _) := by
    simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, assoc, Iso.inv_hom_id_app, comp_id]
  rw [assoc, assoc, hR, closedPushforwardUnitHom_comp_assoc g i Λ]; exact heq hsq

/-- Base-change isomorphism `f^* (i_* Λ_Z) ≅ i'_* Λ_{Z'}` for a Cartesian closed-immersion
square `i' ≫ f = g ≫ i`. -/
def closedUnitBaseChangeIso {Z' Z X Y : Scheme.{u}} (i' : Z' ⟶ X) (i : Z ⟶ Y) (g : Z' ⟶ Z) (f : X ⟶
    Y) [IsClosedImmersion i'] [IsClosedImmersion i] (hsq : i' ≫ f = g ≫ i) (hcart : ∀ (Ω : Type
    u) [Field Ω] (xbar : Spec (.of Ω) ⟶ X), xbar default ∈ Set.range i' ↔ (xbar ≫ f) default ∈
    Set.range i)
    (Λ : Type u) [CommRing Λ] : (f.smallEtalePullback (ModuleCat.{u} Λ)).obj
    ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj (𝟙_ _)) ≅
      (i'.smallEtalePushforward (ModuleCat.{u} Λ)).obj (𝟙_ _) :=
  let φ := closedUnitBaseChangeHom i' i g f hsq Λ
  have hIso : IsIso φ := isIso_of_forall_isIso_etaleStalk φ fun Ω _ _ xbar ↦ by
    by_cases hmem : xbar default ∈ Set.range i'
    · obtain ⟨z'bar, hz'⟩ := exists_lift_closedImmersion_of_field' i' xbar hmem
      obtain ⟨zbar, hz⟩ := exists_lift_closedImmersion_of_field' i (xbar ≫ f) ((hcart Ω xbar).mp
        hmem)
      have _ : IsIso ((etaleStalk Λ xbar).map (closedPushforwardUnitHom i' Λ)) := hz' ▸
        isIso_stalk_closedPushforwardUnitHom i' Λ z'bar
      have _ : IsIso ((etaleStalk Λ xbar).map ((pbMod f Λ).map (closedPushforwardUnitHom i Λ))) :=
        by
        have hnat := (smallEtalePullbackStalkIsoMod f Λ xbar).hom.naturality
          (closedPushforwardUnitHom i Λ)
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
        have _ : IsIso ((etaleStalk Λ (xbar ≫ f)).map (closedPushforwardUnitHom i Λ)) := hz ▸
          isIso_stalk_closedPushforwardUnitHom i Λ zbar
        have _ : IsIso ((etaleStalk Λ xbar).map ((pbMod f Λ).map (closedPushforwardUnitHom i Λ)) ≫
          (smallEtalePullbackStalkIsoMod f Λ xbar).hom.app _) := hnat.symm ▸ IsIso.comp_isIso
        exact IsIso.of_isIso_comp_right _ ((smallEtalePullbackStalkIsoMod f Λ xbar).hom.app _)
      have _ : IsIso ((etaleStalk Λ xbar).map ((pbMod f Λ).map (closedPushforwardUnitHom i Λ)) ≫
          (etaleStalk Λ xbar).map φ) := by
        rw [← Functor.map_comp, closedUnitBaseChangeHom_unit, Functor.map_comp]
        exact IsIso.comp_isIso
      exact IsIso.of_isIso_comp_left ((etaleStalk Λ xbar).map ((pbMod f Λ).map
        (closedPushforwardUnitHom i Λ))) _
    · have hZ1 : IsZero ((etaleStalk Λ xbar).obj ((pbMod f Λ).obj ((pfMod i Λ).obj (𝟙_ _)))) :=
        (isZero_closedPushforwardModStalk_of_notMem i Λ (𝟙_ _) (xbar ≫ f) (fun h ↦ hmem ((hcart Ω
        xbar).mpr h))).of_iso ((smallEtalePullbackStalkIsoMod f Λ xbar).app ((pfMod i Λ).obj _))
      exact ⟨⟨0, hZ1.eq_of_src _ _, (isZero_closedPushforwardModStalk_of_notMem i' Λ (𝟙_ _) xbar
        hmem).eq_of_src _ _⟩⟩
  asIso φ

/-- Unit compatibility of `closedUnitBaseChangeIso`. -/
theorem closedUnitBaseChangeIso_unit {Z' Z X Y : Scheme.{u}} (i' : Z' ⟶ X) (i : Z ⟶ Y) (g : Z' ⟶ Z)
    (f : X ⟶ Y) [IsClosedImmersion i'] [IsClosedImmersion i] (hsq : i' ≫ f = g ≫ i) (hcart : ∀ (Ω :
    Type u) [Field Ω] (xbar : Spec (.of Ω) ⟶ X), xbar default ∈ Set.range i' ↔ (xbar ≫ f) default ∈
    Set.range i)
    (Λ : Type u) [CommRing Λ] : (f.smallEtalePullback (ModuleCat.{u} Λ)).map
    (closedPushforwardUnitHom i Λ) ≫ (closedUnitBaseChangeIso i' i g f hsq hcart Λ).hom =
      (εIso (f.smallEtalePullback (ModuleCat.{u} Λ))).inv ≫ closedPushforwardUnitHom i' Λ :=
    closedUnitBaseChangeHom_unit i' i g f hsq Λ

private def smallEtalePushforwardIdIsoMod (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ] : 𝟭 (EtMod Y Λ)
    ≅ pfMod (𝟙 Y) Λ :=
  let e := Scheme.Hom.smallEtaleBaseChangeId Y
  NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ <| NatIso.ofComponents (fun U ↦ M.obj.mapIso
    (e.app U.unop).op) fun {_ _} h ↦ ((M.obj.map_comp _ _).symm.trans (congrArg (fun m ↦ M.obj.map
    m.op) (e.hom.naturality h.unop).symm)).trans (M.obj.map_comp _ _)) fun {_ _} α ↦ Sheaf.hom_ext
    <| NatTrans.ext <| funext fun U ↦
    (α.hom.naturality (e.hom.app U.unop).op).symm

/-- Canonical pushforward-section isomorphism `k_* ⋙ p_* ≅ 𝟭` for `k ≫ p = 𝟙 Y`. -/
def sectionPushforwardCompIso {X Y : Scheme.{u}} (k : Y ⟶ X) (p : X ⟶ Y) (hkp : k ≫ p = 𝟙 Y) (Λ :
    Type u) [CommRing Λ] : k.smallEtalePushforward (ModuleCat.{u} Λ) ⋙ p.smallEtalePushforward
    (ModuleCat.{u} Λ) ≅ 𝟭 (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) :=
    smallEtalePushforwardCompIsoMod k p Λ ≪≫ eqToIso (congrArg (fun h ↦ pfMod h Λ) hkp) ≪≫
    (smallEtalePushforwardIdIsoMod Y Λ).symm

/-- Canonical natural transformation `p^* ⟶ k_*` attached to a section `k : Y ⟶ X` of `p : X ⟶ Y`
(`k ≫ p = 𝟙 Y`). -/
def sectionPullbackToPushforwardNat {X Y : Scheme.{u}} (k : Y ⟶ X) (p : X ⟶ Y) (hkp : k ≫ p = 𝟙 Y)
    (Λ : Type u) [CommRing Λ] : p.smallEtalePullback (ModuleCat.{u} Λ) ⟶ k.smallEtalePushforward
    (ModuleCat.{u} Λ)
    where
  app M := ((adjMod p Λ).homEquiv M ((pfMod k Λ).obj M)).symm ((sectionPushforwardCompIso k p hkp
    Λ).inv.app M)
  naturality {M₁ M₂} φ := ((adjMod p Λ).homEquiv M₁ _).injective <| by
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact (sectionPushforwardCompIso k p hkp
      Λ).inv.naturality φ

/-- Action of `(sectionPushforwardCompIso k p hkp Λ).inv` on the monoidal unit `Λ_Y`. -/
theorem sectionPushforwardCompIso_inv_app_unit {X Y : Scheme.{u}} (k : Y ⟶ X) (p : X ⟶ Y) (hkp : k ≫
    p = 𝟙 Y) (Λ : Type u) [CommRing Λ] : (sectionPushforwardCompIso k p hkp Λ).inv.app (𝟙_ _) =
    closedPushforwardUnitHom p Λ ≫ (p.smallEtalePushforward (ModuleCat.{u} Λ)).map
    (closedPushforwardUnitHom k Λ) := by
  rw [← cancel_mono ((sectionPushforwardCompIso k p hkp Λ).hom.app (𝟙_ _)), Iso.inv_hom_id_app]
  refine (unit_hom_ext_of_ε Λ fun U ↦ ?_).symm; dsimp only
  let _ := (sheafificationAdjunction (smallEtaleTopology Y) (ModC Λ)).rightAdjointLaxMonoidal
  let eId := smallEtalePushforwardIdIsoMod Y Λ; let εY := Functor.LaxMonoidal.ε (sheafToPresheaf
    (smallEtaleTopology Y) (ModC Λ))
  have h1 : closedPushforwardUnitHom p Λ ≫ (pfMod p Λ).map (closedPushforwardUnitHom k Λ) ≫
      (sectionPushforwardCompIso k p hkp Λ).hom.app (𝟙_ _) = closedPushforwardUnitHom (𝟙 Y) Λ ≫
      eId.inv.app (𝟙_ _) := by
    have heq : ∀ {h₁ h₂ : Y ⟶ Y} (hh : h₁ = h₂), closedPushforwardUnitHom h₁ Λ ≫ ((eqToIso (congrArg
      (fun h ↦ pfMod h Λ) hh) : pfMod h₁ Λ ≅ pfMod h₂ Λ).hom.app (𝟙_ _)) = closedPushforwardUnitHom
      h₂ Λ := by rintro h₁ _ rfl; simp
    dsimp only [sectionPushforwardCompIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    rw [← assoc ((pfMod p Λ).map _), ← assoc, closedPushforwardUnitHom_comp k p Λ, ← assoc, heq hkp]
  have hid := ε_sheafToPresheaf_comp_pushforward (𝟙 Y) Λ U; dsimp only at hid
  rw [assoc, h1, closedPushforwardUnitHom_eq_ε (𝟙 Y) Λ]
  change εY.app (op U) ≫ ((Functor.LaxMonoidal.ε (pfMod (𝟙 Y) Λ)).hom.app (op U) ≫ (eId.inv.app
    _).hom.app (op U)) = εY.app (op U) ≫ 𝟙 _; rw [← assoc, hid, comp_id]
  change εY.app (op ((𝟙 Y : Y ⟶ Y).smallEtaleBaseChange.obj U)) ≫ (𝟙_ (EtMod Y Λ)).obj.map
    ((Scheme.Hom.smallEtaleBaseChangeId Y).inv.app U).op = εY.app (op U)
  simpa using (εY.naturality ((Scheme.Hom.smallEtaleBaseChangeId Y).inv.app U).op).symm

/-- Value of `sectionPullbackToPushforwardNat k p hkp Λ` on the monoidal unit `Λ_Y`. -/
theorem sectionPullbackToPushforwardNat_app_unit {X Y : Scheme.{u}} (k : Y ⟶ X) (p : X ⟶ Y) (hkp : k
    ≫ p = 𝟙 Y) (Λ : Type u) [CommRing Λ] : (sectionPullbackToPushforwardNat k p hkp Λ).app (𝟙_ _) =
    (εIso (p.smallEtalePullback (ModuleCat.{u} Λ))).inv ≫ closedPushforwardUnitHom k Λ := by
  apply ((adjMod p Λ).homEquiv (𝟙_ _) _).injective; dsimp only [sectionPullbackToPushforwardNat]
  rw [Equiv.apply_symm_apply, sectionPushforwardCompIso_inv_app_unit k p hkp Λ,
    Adjunction.homEquiv_unit]
  rw [show closedPushforwardUnitHom p Λ = (adjMod p Λ).homEquiv (𝟙_ _) (𝟙_ _) (εIso (pbMod p Λ)).inv
    from rfl, Adjunction.homEquiv_unit, Functor.map_comp, ← assoc]

/-- Adjunction factorization of `(sectionPullbackToPushforwardNat k p hkp Λ).app M ≫ g`. -/
theorem sectionPullbackToPushforwardNat_comp {X Y : Scheme.{u}} (k : Y ⟶ X) (p : X ⟶ Y) (hkp : k ≫ p
    = 𝟙 Y) (Λ : Type u) [CommRing Λ] (M : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) {G : Sheaf
    (smallEtaleTopology X) (ModuleCat.{u} Λ)} (g : (k.smallEtalePushforward (ModuleCat.{u} Λ)).obj M
    ⟶ G) : (sectionPullbackToPushforwardNat k p hkp Λ).app M ≫ g = (p.smallEtalePullback
    (ModuleCat.{u} Λ)).map ((sectionPushforwardCompIso k p hkp Λ).inv.app M ≫
    (p.smallEtalePushforward (ModuleCat.{u} Λ)).map g) ≫ (p.smallEtaleAdjunction (ModuleCat.{u}
    Λ)).counit.app G := by
  apply ((adjMod p Λ).homEquiv M G).injective; rw [Adjunction.homEquiv_naturality_right]
  dsimp only [sectionPullbackToPushforwardNat]; rw [Equiv.apply_symm_apply]
  exact (((adjMod p Λ).homEquiv M G).apply_symm_apply _).symm.trans (congrArg ((adjMod p Λ).homEquiv
    M G) ((adjMod p Λ).homEquiv_counit M G _))

private def openExtByZeroConstIsoFreeYoneda {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    (smallEtaleExtendByZero j).obj ((pbAb j).obj ((constantSheaf (smallEtaleTopology X) Ab.{u}).obj
    (.of (ULift.{u} ℤ)))) ≅ (freeYonedaSheafFunctor (smallEtaleTopology X)).obj (Scheme.Etale.mk j)
    := by
  let U₀ := Scheme.Etale.mk j; let TX := Scheme.Etale.mk (𝟙 X)
  let hTX := Scheme.Etale.mkIdTerminal X; let jHom : U₀ ⟶ TX := hTX.from U₀
  let CX := (constantSheaf (smallEtaleTopology X) Ab.{u}).obj (.of (ULift.{u} ℤ))
  let m : (freeYonedaSheafFunctor (smallEtaleTopology X)).obj U₀ ⟶ CX := (freeYonedaSheafFunctor
    (smallEtaleTopology X)).map jHom ≫ hTX.freeYonedaSheafIsoConstant.hom
  let adj! := smallEtaleExtendByZeroAdjunction j
  have hst_m {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ubar : Spec (.of Ω) ⟶ U) : IsIso
      ((pointSmallEtale (ubar ≫ j)).sheafFiber.map m) := by
    let Φ := pointSmallEtale (ubar ≫ j); let fSt := (Φ.sheafFiber (A := Ab.{u})).map
      ((freeYonedaSheafFunctor (smallEtaleTopology X)).map jHom)
    have _ : IsIso (Φ.fiber.map jHom) := (isIso_iff_bijective _).mpr ⟨fun a b _ ↦
      Over.OverMorphism.ext ((cancel_mono j).mp ((Over.w a).trans (Over.w b).symm)), fun b ↦
      ⟨Over.homMk ubar rfl, Over.OverMorphism.ext ((Over.w (Φ.fiber.map jHom (Over.homMk ubar
      rfl))).trans (Over.w b).symm)⟩⟩
    have hpre (M : Ab.{u}) : Function.Bijective (fun g : _ ⟶ M ↦ fSt ≫ g) := by
      let adjPt := Φ.skyscraperSheafAdjunction (A := Ab.{u})
      let e1 := (adjPt.homEquiv _ M).trans (freeYonedaSheafSectionsEquiv (smallEtaleTopology X) TX
        (Φ.skyscraperSheaf M)).toEquiv
      let e2 := (adjPt.homEquiv _ M).trans (freeYonedaSheafSectionsEquiv (smallEtaleTopology X) U₀
        (Φ.skyscraperSheaf M)).toEquiv
      have hsq (g) : e2 (fSt ≫ g) = (Φ.skyscraperSheaf M).obj.map jHom.op (e1 g) := by
        dsimp only [e1, e2, fSt, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
        rw [Adjunction.homEquiv_naturality_left, freeYonedaSheafSectionsEquiv_naturality_left]
      rw [show (fun g ↦ fSt ≫ g) = e2.symm ∘ ((Φ.skyscraperSheaf M).obj.map jHom.op) ∘ e1 from
        funext fun g ↦ (e2.symm_apply_apply _).symm.trans (congrArg e2.symm (hsq g))]
      exact e2.symm.bijective.comp <| ((ConcreteCategory.isIso_iff_bijective _).mp
        (Functor.map_isIso (Limits.piConst.obj M) (Φ.fiber.map jHom).op)).comp e1.bijective
    obtain ⟨r, hr⟩ := (hpre _).2 (𝟙 _); dsimp only at hr
    have _ : IsIso fSt := ⟨r, hr, (hpre _).1 <| by
      change fSt ≫ r ≫ fSt = fSt ≫ 𝟙 _; rw [← assoc, hr, id_comp, comp_id]⟩
    dsimp only [m]; rw [Functor.map_comp]; exact IsIso.comp_isIso
  have _ : IsIso ((pbAb j).map m) := isIso_of_stalks_isIso _ fun Ω _ _ ubar ↦ by
    let e := j.smallEtalePullbackStalkIso ubar Ab.{u}; have _ := hst_m ubar
    have hnat := e.hom.naturality m; dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    have _ : IsIso ((pointSmallEtale ubar).sheafFiber.map ((pbAb j).map m) ≫ e.hom.app CX) := hnat ▸
      IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right _ (e.hom.app CX)
  let φ := (adj!.homEquiv ((pbAb j).obj CX) _).symm (inv ((pbAb j).map m))
  have hφm : φ ≫ m = adj!.counit.app CX := (adj!.homEquiv ((pbAb j).obj CX) CX).injective <| by
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, IsIso.inv_hom_id,
      Adjunction.homEquiv_unit, adj!.right_triangle_components]
  have _ : IsIso φ := isIso_of_stalks_isIso φ fun Ω _ _ xbar ↦ by
    by_cases hmem : xbar default ∈ Set.range j
    · have hsub : Set.range xbar ⊆ Set.range j := fun _ ⟨z, hz⟩ ↦ hz ▸ Subsingleton.elim z default ▸
        hmem
      let ubar := IsOpenImmersion.lift j xbar hsub
      have hubar : ubar ≫ j = xbar := IsOpenImmersion.lift_fac j xbar hsub
      have _ : IsIso ((pointSmallEtale xbar).sheafFiber.map m) := hubar ▸ hst_m ubar
      have _ : IsIso ((pointSmallEtale xbar).sheafFiber.map φ ≫ (pointSmallEtale
        xbar).sheafFiber.map m) := by
        rw [← Functor.map_comp, hφm, ← hubar]; infer_instance
      exact IsIso.of_isIso_comp_right _ ((pointSmallEtale xbar).sheafFiber.map m)
    · have hZ2 : IsZero ((pointSmallEtale xbar).sheafFiber.obj ((freeYonedaSheafFunctor
      (smallEtaleTopology X)).obj U₀)) := by
        have hEmp : IsEmpty ((pointSmallEtale xbar).fiber.obj U₀) := ⟨fun v ↦ by
          let vl : Spec (.of Ω) ⟶ U := v.left
          exact hmem ⟨vl default, (Scheme.Hom.comp_apply vl j default).symm.trans (congrArg (fun ψ :
            Spec (.of Ω) ⟶ X ↦ ψ default) (Over.w v))⟩⟩
        let Φ := pointSmallEtale xbar
        let A := (Φ.sheafFiber (A := Ab.{u})).obj ((freeYonedaSheafFunctor (smallEtaleTopology
          X)).obj U₀)
        have hsub : Subsingleton ((Φ.skyscraperSheaf A).obj.obj (op U₀)) :=
          AddCommGrpCat.isZero_iff_subsingleton.mp ((IsZero.iff_id_eq_zero _).mpr <|
          Limits.Pi.hom_ext _ _ fun u ↦ hEmp.elim u)
        rw [IsZero.iff_id_eq_zero]
        exact (((Φ.skyscraperSheafAdjunction (A := Ab.{u})).homEquiv _ A).trans
          (freeYonedaSheafSectionsEquiv (smallEtaleTopology X) U₀ (Φ.skyscraperSheaf
          A)).toEquiv).injective (hsub.elim _ _)
      exact ⟨⟨0, (isZero_stalk_smallEtaleExtendByZero_of_notMem j _ xbar hmem).eq_of_src _ _,
        hZ2.eq_of_src _ _⟩⟩
  exact asIso φ

private theorem openExtByZeroConstIsoFreeYoneda_comp {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion
    j] : (openExtByZeroConstIsoFreeYoneda j).hom ≫ (freeYonedaSheafFunctor X.smallEtaleTopology).map
    ((Scheme.Etale.mkIdTerminal X).from (Scheme.Etale.mk j)) ≫ (Scheme.Etale.mkIdTerminal
    X).freeYonedaSheafIsoConstant.hom = (smallEtaleExtendByZeroAdjunction j).counit.app
    ((constantSheaf X.smallEtaleTopology Ab.{u}).obj (.of (ULift.{u} ℤ))) := by
  let adj! := smallEtaleExtendByZeroAdjunction j; apply (adj!.homEquiv _ _).injective
  change (adj!.homEquiv _ _) (((adj!.homEquiv _ _).symm _) ≫ _) = _
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, IsIso.inv_hom_id,
    Adjunction.homEquiv_unit, adj!.right_triangle_components]

/-- For an open immersion `j : U ↪ X` and any `F : Sh(X_ét, Ab)`, vanishing of
`α.mapExactFunctor j^*` implies vanishing of the presheaf restriction of `α` along `j`. -/
theorem cohomologyPresheaf_map_eq_zero_of_mapExactFunctor_pullback {U X : Scheme.{u}} (j : U ⟶
    X) [IsOpenImmersion j] (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (q : ℕ) (α : F.H q)
    (h0 : α.mapExactFunctor (j.smallEtalePullback AddCommGrpCat.{u}) = 0) : ((F.cohomologyPresheaf
    q).map ((Scheme.Etale.mkIdTerminal X).from (Scheme.Etale.mk j)).op)
    ((F.cohomologyPresheafObjIsoH q (Scheme.Etale.mkIdTerminal X)).inv α) = 0 := by
  let hTX := Scheme.Etale.mkIdTerminal X; let jHom := hTX.from (Scheme.Etale.mk j)
  let adj! := smallEtaleExtendByZeroAdjunction j; let x := (F.cohomologyPresheafObjIsoH q hTX).inv α
  have h4 : adj!.extEquiv ((mk₀ (adj!.counit.app _)).comp α (zero_add q)) = 0 :=
    (adj!.extEquiv_naturality_right _ _ (zero_add q)).trans <| (congrArg (fun γ ↦ γ.comp
    (mapExactFunctor (pbAb j) α) (zero_add q)) (adj!.extEquiv_mk₀_counit_app _)).trans <|
    (Ext.mk₀_id_comp _).trans h0
  exact (F.cohomologyPresheaf_map_apply jHom q x).trans <| ext_precomp_eq_zero_of_iso
    (openExtByZeroConstIsoFreeYoneda j) ((freeYonedaSheafFunctor (smallEtaleTopology X)).map jHom)
    hTX.freeYonedaSheafIsoConstant x α ((Iso.inv_hom_id_apply (F.cohomologyPresheafObjIsoH q hTX)
    α).symm.trans (F.cohomologyPresheafObjIsoH_hom_apply q hTX x))
    ((congrArg (fun f ↦ (mk₀ f).comp α (zero_add q)) (openExtByZeroConstIsoFreeYoneda_comp j)).trans
      (adj!.extEquiv.map_eq_zero_iff.mp h4))

attribute [-instance] ULift.ring in
private theorem smallEtaleMuPullbackHom_eq {X Y : Scheme.{u}} (g : X ⟶ Y) (n : ℕ) [NeZero n] (hnY :
    IsUnit (n : Γ(Y, ⊤))) :
    let Λ := ZModLift.{u} n
    (pbAb g).map (smallEtaleMuModForgetIso Y n).inv ≫ (smallEtalePullbackForgetIso g Λ).hom.app
      (smallEtaleMuMod Y n) ≫ (forgetModSheaf X Λ).map (smallEtaleMuModPullbackIso g n hnY).hom ≫
      (smallEtaleMuModForgetIso X n).hom = ((adjAb g).homEquiv _ _).symm (smallEtaleMuPushforwardHom
      g n) := by
  intro Λ; let eFY := smallEtaleMuModForgetIso Y n; let eFX := smallEtaleMuModForgetIso X n
  apply ((adjAb g).homEquiv _ _).injective; rw [Equiv.apply_symm_apply]
  have htri : (adjAb g).homEquiv (smallEtaleMu Y n) (smallEtaleMu X n) ((pbAb g).map eFY.inv ≫
      (smallEtalePullbackForgetIso g Λ).hom.app (smallEtaleMuMod Y n) ≫ (forgetModSheaf X Λ).map
      (smallEtaleMuModPullbackIso g n hnY).hom ≫ eFX.hom) = eFY.inv ≫ (forgetModSheaf Y Λ).map
      (smallEtaleMuModPushforwardHom g n) ≫ (forgetModSheafPushforwardIso g Λ).hom.app _ ≫ (pfAb
      g).map eFX.hom := by
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]; congr 1
    rw [Functor.map_comp]
    have hstep : (adjAb g).homEquiv ((forgetModSheaf Y Λ).obj (smallEtaleMuMod Y n)) _
        ((smallEtalePullbackForgetIso g Λ).hom.app (smallEtaleMuMod Y n)) = (forgetModSheaf Y Λ).map
        ((adjMod g Λ).unit.app (smallEtaleMuMod Y n)) ≫ (forgetModSheafPushforwardIso g Λ).hom.app _
        := Equiv.apply_symm_apply _ _
    change (adjAb g).homEquiv _ _ _ ≫ (pfAb g).map _ ≫ (pfAb g).map _ = _; rw [hstep, assoc]
    have hnat := (forgetModSheafPushforwardIso g Λ).hom.naturality_assoc (smallEtaleMuModPullbackIso
      g n hnY).hom ((pfAb g).map eFX.hom)
    dsimp only [Functor.comp_map] at hnat
    rw [← hnat, ← assoc _ ((forgetModSheaf Y Λ).map _), ← (forgetModSheaf Y Λ).map_comp, ← (adjMod g
      Λ).homEquiv_unit (smallEtaleMuMod Y n) (smallEtaleMuMod X n), smallEtaleMuModPullbackIso_hom,
      Equiv.apply_symm_apply]
  rw [htri]; apply Sheaf.hom_ext; apply NatTrans.ext; funext W; ext a; rfl

attribute [-instance] ULift.ring in
/-- For an open immersion `j : U ↪ X`, vanishing of `smallEtaleMuCohomologyPullback j n q α`
implies vanishing of the presheaf restriction of `α` to `U`. -/
theorem cohomologyPresheaf_map_mu_eq_zero_of_pullback {U X : Scheme.{u}} (j : U ⟶
    X) [IsOpenImmersion j] (n : ℕ) [NeZero n] (hnX : IsUnit (n : Γ(X, ⊤))) (q : ℕ) (α :
    (smallEtaleMu X n).H q) (h0 : smallEtaleMuCohomologyPullback j n q α = 0) : (((smallEtaleMu X
    n).cohomologyPresheaf q).map ((Scheme.Etale.mkIdTerminal X).from (Scheme.Etale.mk j)).op)
    (((smallEtaleMu X n).cohomologyPresheafObjIsoH q (Scheme.Etale.mkIdTerminal X)).inv α) = 0 := by
  let φAb : (pbAb j).obj (smallEtaleMu X n) ⟶ smallEtaleMu U n := ((adjAb j).homEquiv _ _).symm
    (smallEtaleMuPushforwardHom j n)
  have _ : IsIso φAb := by
    dsimp only [φAb]; rw [← smallEtaleMuPullbackHom_eq j n hnX]; exact IsIso.comp_isIso
  have _ : (j.smallEtaleBaseChange.sheafPushforwardContinuous Ab.{u} (smallEtaleTopology X)
      (smallEtaleTopology U)).IsRightAdjoint := j.instIsRightAdjointSmallEtalePushforward Ab.{u}
  have _ : IsIso j.smallEtaleConstantSheafComparison :=
    (j.smallEtaleBaseChange.sheafPullbackConstantSheafIso Ab.{u} (smallEtaleTopology X)
    (smallEtaleTopology U) (.of (ULift.{u} ℤ))).symm.isIso_hom
  exact cohomologyPresheaf_map_eq_zero_of_mapExactFunctor_pullback j (smallEtaleMu X n) q α <|
    ext_eq_zero_of_conj_iso j.smallEtaleConstantSheafComparison φAb (mapExactFunctor (pbAb j) α) <|
    by
      rw [← h0, smallEtaleMuCohomologyPullback_eq, Sheaf.H.map_apply,
        Scheme.Hom.smallEtaleCohomologyPullback_apply]; rfl

/-! ### Section 3: Diagonal Support Lift and `Ext` Tensor Interchange -/
/-- Contravariant pullback on unit-sheaf module `Ext` groups along `g : X ⟶ Y`. -/
@[expose] def modUnitExtPullback {X Y : Scheme.{u}} (g : X ⟶ Y) (Λ : Type u) [CommRing Λ] (q : ℕ) (ω
    : Ext.{u} (𝟙_ (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))) (𝟙_ (Sheaf (smallEtaleTopology
    Y) (ModuleCat.{u} Λ))) q) : Ext.{u} (𝟙_ (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) (𝟙_
    (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) q :=
  (mk₀ (εIso (g.smallEtalePullback (ModuleCat.{u} Λ))).hom).comp ((mapExactFunctor
    (g.smallEtalePullback (ModuleCat.{u} Λ)) ω).comp (mk₀ (εIso (g.smallEtalePullback (ModuleCat.{u}
    Λ))).inv) (add_zero q)) (zero_add q)

attribute [-instance] ULift.ring in
/-- Forward comparison `Ext^q_Z(Λ_Z, Λ_Z) → H^q_ét(Z, μ_n)` over a strictly Henselian local
ring `A`. -/
@[expose] def modUnitToMuH {A : Type u} [CommRing A] [HenselianLocalRing A] [IsSepClosed
    (IsLocalRing.ResidueField A)] {Z : Scheme.{u}} (h : Z ⟶ Spec (.of A)) (n : ℕ) [NeZero n] (hn :
    IsUnit (n : A)) (q : ℕ) : Ext.{u} (𝟙_ (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} (ZModLift.{u}
    n)))) (𝟙_ (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} (ZModLift.{u} n)))) q →+ (smallEtaleMu Z
    n).H q :=
  (Sheaf.H.map (smallEtaleMuIsoUnitOver h n hn).inv q).comp (forgetModuleExtHom Z (ZModLift.{u} n)
    (𝟙_ _) q)

attribute [-instance] ULift.ring in
/-- `modUnitToMuH` is bijective in every degree `q`. -/
theorem bijective_modUnitToMuH {A : Type u} [CommRing A] [HenselianLocalRing A] [IsSepClosed
    (IsLocalRing.ResidueField A)] {Z : Scheme.{u}} (h : Z ⟶ Spec (.of A)) (n : ℕ) [NeZero n] (hn :
    IsUnit (n : A)) (q : ℕ) : Function.Bijective (modUnitToMuH h n hn q) :=
  (bijective_sheafH_map_inv (smallEtaleMuIsoUnitOver h n hn) q).comp <| bijective_of_fun_eq
    (forgetModuleExtAddEquiv_apply Z (ZModLift.{u} n) (𝟙_ _) q) (forgetModuleExtAddEquiv Z
    (ZModLift.{u} n) (𝟙_ _) q).bijective

private theorem constantIntToForgetUnit_pullback {X Y : Scheme.{u}} (g : X ⟶ Y) (Λ : Type
    u) [CommRing Λ] : g.smallEtaleConstantSheafComparison ≫ (pbAb g).map (constantIntToForgetUnit Y
    Λ) ≫ (smallEtalePullbackForgetIso g Λ).hom.app (𝟙_ _) = constantIntToForgetUnit X Λ ≫
    (forgetModSheaf X Λ).map (εIso (pbMod g Λ)).hom := by
  let pb := pbMod g Λ; let τ := (smallEtalePullbackForgetIso g Λ).hom
  have _ : (g.smallEtaleBaseChange.sheafPushforwardContinuous Ab.{u} (smallEtaleTopology Y)
      (smallEtaleTopology X)).IsRightAdjoint := g.instIsRightAdjointSmallEtalePushforward Ab.{u}
  let isog := g.smallEtaleBaseChange.sheafPullbackConstantSheafIso Ab.{u} (smallEtaleTopology Y)
    (smallEtaleTopology X) (.of (ULift ℤ))
  change isog.inv ≫ ((pbAb g).map (constantIntToForgetUnit Y Λ) ≫ τ.app (𝟙_ _)) = _
  rw [← cancel_epi isog.hom, Iso.hom_inv_id_assoc,
    g.smallEtaleBaseChange.sheafPullbackConstantSheafIso_hom]
  let adjC := (sheafificationAdjunction (smallEtaleTopology Y) Ab.{u}).comp
    (g.smallEtaleBaseChange.sheafAdjunctionContinuous Ab.{u} (smallEtaleTopology Y)
    (smallEtaleTopology X))
  apply (adjC.homEquiv _ _).injective
  rw [g.smallEtaleBaseChange.homEquiv_sheafPullbackConstantSheafHom_comp]; ext U z
  let _ := (sheafificationAdjunction (smallEtaleTopology Y) (ModC Λ)).rightAdjointLaxMonoidal
  let _ := (sheafificationAdjunction (smallEtaleTopology X) (ModC Λ)).rightAdjointLaxMonoidal
  let Vg := op (g.smallEtaleBaseChange.obj U.unop)
  let εY := Functor.LaxMonoidal.ε (sheafToPresheaf (smallEtaleTopology Y) (ModC Λ)); let εX :=
    Functor.LaxMonoidal.ε (sheafToPresheaf (smallEtaleTopology X) (ModC Λ))
  have heval (S : Scheme.{u}) (V : S.Etaleᵒᵖ) (w : ULift.{u} ℤ) : (((sheafificationAdjunction
      (smallEtaleTopology S) Ab.{u}).homEquiv _ _) (constantIntToForgetUnit S Λ)).app V w = (let _
      := (sheafificationAdjunction (smallEtaleTopology S) (ModC Λ)).rightAdjointLaxMonoidal;
      (Functor.LaxMonoidal.ε (sheafToPresheaf (smallEtaleTopology S) (ModC Λ))).app V (w.down : Λ))
      := by
    let P0 : S.Etaleᵒᵖ ⥤ Ab.{u} := (Functor.const S.Etaleᵒᵖ).obj (.of (ULift.{u} ℤ))
    have hdef : (((sheafificationAdjunction (smallEtaleTopology S) Ab.{u}).homEquiv P0 _)
        (constantIntToForgetUnit S Λ)).app V w = ((toSheafify (smallEtaleTopology S) (𝟙_ _) ≫ (εIso
        (presheafToSheaf (smallEtaleTopology S) (ModC Λ))).inv.hom).app V (w.down : Λ)) := by
      change (((sheafificationAdjunction (smallEtaleTopology S) Ab.{u}).homEquiv P0 _)
        (((sheafificationAdjunction (smallEtaleTopology S) Ab.{u}).homEquiv P0 _).symm _)).app V w =
        _; rw [Equiv.apply_symm_apply]; rfl
    exact hdef.trans <| by
      simp only [Adjunction.rightAdjointLaxMonoidal_ε, Adjunction.homEquiv_unit]; rfl
  have hL : ((adjC.homEquiv _ _) ((pbAb g).map (constantIntToForgetUnit Y Λ) ≫ τ.app (𝟙_ _))).app U
      z = ((εY ≫ ((adjMod g Λ).unit.app (𝟙_ _)).hom).app U) (z.down : Λ) := by
    dsimp only [adjC]; rw [Adjunction.comp_homEquiv, Equiv.trans_apply]
    let g2 : (forgetModSheaf Y Λ).obj (𝟙_ (EtMod Y Λ)) ⟶
        (g.smallEtaleBaseChange.sheafPushforwardContinuous Ab.{u} (smallEtaleTopology Y)
        (smallEtaleTopology X)).obj ((pb ⋙ forgetModSheaf X Λ).obj (𝟙_ _)) :=
      (forgetModSheaf Y Λ).map ((adjMod g Λ).unit.app (𝟙_ _)) ≫ (forgetModSheafPushforwardIso g
        Λ).hom.app _
    have h1 : (g.smallEtaleBaseChange.sheafAdjunctionContinuous Ab.{u} (smallEtaleTopology Y)
        (smallEtaleTopology X)).homEquiv _ ((pb ⋙ forgetModSheaf X Λ).obj (𝟙_ _)) ((pbAb g).map
        (constantIntToForgetUnit Y Λ) ≫ τ.app (𝟙_ _)) = constantIntToForgetUnit Y Λ ≫ g2 := by
      rw [← g.smallEtaleAdjunction_def Ab.{u}]
      exact ((adjAb g).homEquiv_naturality_left _ _).trans <| congrArg (constantIntToForgetUnit Y Λ
        ≫ ·) (Equiv.apply_symm_apply _ g2)
    rw [h1, Adjunction.homEquiv_naturality_right]
    change (((adjMod g Λ).unit.app (𝟙_ _)).hom.app U) ((((sheafificationAdjunction
      (smallEtaleTopology Y) Ab.{u}).homEquiv _ _) (constantIntToForgetUnit Y Λ)).app U z) = _;
      rw [heval Y U z]; rfl
  have hR : (Functor.whiskerLeft g.smallEtaleBaseChange.op (((sheafificationAdjunction
      (smallEtaleTopology X) Ab.{u}).homEquiv _ _) (constantIntToForgetUnit X Λ ≫ (forgetModSheaf X
      Λ).map (εIso pb).hom))).app U z = ((εX ≫ (εIso pb).hom.hom).app Vg) (z.down : Λ) := by
    rw [Functor.whiskerLeft_app, Adjunction.homEquiv_naturality_right]
    change ((εIso pb).hom.hom.app Vg) ((((sheafificationAdjunction (smallEtaleTopology X)
      Ab.{u}).homEquiv _ _) (constantIntToForgetUnit X Λ)).app Vg z) = _
    rw [heval X Vg z]; rfl
  have hε_eq : ((adjMod g Λ).unit.app (𝟙_ _)).hom ≫ ((pfMod g Λ).map (εIso pb).inv).hom =
      (Functor.LaxMonoidal.ε (pfMod g Λ)).hom := by
    change ((adjMod g Λ).unit.app (𝟙_ _) ≫ (pfMod g Λ).map (εIso pb).inv).hom = _; congr 1
    rw [show (εIso pb).inv = Functor.OplaxMonoidal.η pb from rfl, ← (adjMod g Λ).homEquiv_unit (𝟙_
      _) (𝟙_ _) (Functor.OplaxMonoidal.η pb), (adjMod g Λ).leftAdjointOplaxMonoidal_η,
      Equiv.apply_symm_apply]
  have h3 := congrArg (((εIso pb).hom).hom.app Vg) ((congrArg (fun σ ↦ σ.app U (εY.app U (z.down :
    Λ))) hε_eq).trans (ConcreteCategory.congr_hom (ε_sheafToPresheaf_comp_pushforward g Λ U.unop)
    (z.down : Λ)))
  exact hL.trans ((ConcreteCategory.congr_hom (congrArg (fun σ ↦ σ.app Vg) (show ((εIso pb).inv ≫
    (εIso pb).hom).hom = 𝟙 _ by rw [Iso.inv_hom_id]; rfl)) _).symm.trans (h3.trans hR.symm))

attribute [-instance] ULift.ring in
/-- Pullback compatibility of `modUnitToMuH` along a morphism `g : X ⟶ Y` of `A`-schemes. -/
theorem modUnitToMuH_pullback {A : Type u} [CommRing A] [HenselianLocalRing A] [IsSepClosed
    (IsLocalRing.ResidueField A)] {X Y : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Spec (.of A)) {h : X ⟶
    Spec (.of A)} (hcomp : g ≫ f = h) (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) (q : ℕ) (ω : Ext.{u}
    (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n)))) (𝟙_ (Sheaf
    Y.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n)))) q) : modUnitToMuH h n hn q
    (modUnitExtPullback g (ZModLift.{u} n) q ω) = smallEtaleMuCohomologyPullback g n q (modUnitToMuH
    f n hn q ω) := by
  subst hcomp; let Λ := ZModLift.{u} n
  have hnY : IsUnit (n : Γ(Y, ⊤)) := isUnit_natCast_of_hom f (by
    simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let φAb : (pbAb g).obj (smallEtaleMu Y n) ⟶ smallEtaleMu X n := ((adjAb g).homEquiv _ _).symm
    (smallEtaleMuPushforwardHom g n)
  have hR : (pbAb g).map (smallEtaleMuIsoUnitOver f n hn).inv ≫ φAb = (smallEtalePullbackForgetIso g
      Λ).hom.app (𝟙_ _) ≫ (forgetModSheaf X Λ).map (εIso (pbMod g Λ)).inv ≫ (smallEtaleMuIsoUnitOver
      (g ≫ f) n hn).inv := by
    dsimp only [smallEtaleMuIsoUnitOver, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, φAb]
    rw [← smallEtaleMuPullbackHom_eq g n hnY, (pbAb g).map_comp_assoc, ← (pbAb g).map_comp_assoc
      (smallEtaleMuModForgetIso Y n).hom, Iso.hom_inv_id, (pbAb g).map_id, id_comp]
    have hnat := (smallEtalePullbackForgetIso g Λ).hom.naturality (smallEtaleUnitIsoMuModOver f n
      hn).hom
    dsimp only [Functor.comp_map] at hnat; rw [← assoc ((pbAb g).map _), hnat, assoc]
    change _ ≫ ((forgetModSheaf X Λ).map ((pbMod g Λ).map _) ≫ (forgetModSheaf X Λ).map _ ≫ _) = _
    rw [← (forgetModSheaf X Λ).map_comp_assoc, show (pbMod g Λ).map (smallEtaleUnitIsoMuModOver f n
      hn).hom ≫ (smallEtaleMuModPullbackIso g n hnY).hom = (εIso (pbMod g Λ)).inv ≫
      (smallEtaleUnitIsoMuModOver (g ≫ f) n hn).hom by
        rw [← cancel_epi (εIso (pbMod g Λ)).hom, Iso.hom_inv_id_assoc]
        exact smallEtaleUnitIsoMuModOver_pullback g f n hn, (forgetModSheaf X Λ).map_comp, assoc]
  exact (Sheaf.H.map_apply (smallEtaleMuIsoUnitOver (g ≫ f) n hn).inv _).trans <|
    (ext_forget_pullback_comm (forgetModSheaf X Λ) (forgetModSheaf Y Λ) (pbMod g Λ) (pbAb g)
    (smallEtalePullbackForgetIso g Λ).hom (constantIntToForgetUnit Y Λ) (constantIntToForgetUnit X
    Λ) g.smallEtaleConstantSheafComparison (εIso (pbMod g Λ)) (smallEtaleMuIsoUnitOver f n hn).inv
    (smallEtaleMuIsoUnitOver (g ≫ f) n hn).inv φAb (constantIntToForgetUnit_pullback g Λ) hR
    ω).trans <|
    ((smallEtaleMuCohomologyPullback_eq g n q _).trans <| (Sheaf.H.map_apply φAb _).trans <|
      congrArg (fun x : ((pbAb g).obj (smallEtaleMu Y n)).H q ↦ x.comp (mk₀ φAb) (add_zero q)) <|
      (Scheme.Hom.smallEtaleCohomologyPullback_apply g _).trans <| congrArg (fun γ ↦ (mk₀
      g.smallEtaleConstantSheafComparison).comp (mapExactFunctor (pbAb g) γ) (zero_add q))
      (Sheaf.H.map_apply (smallEtaleMuIsoUnitOver f n hn).inv _)).symm

private theorem epi_closedPushforwardUnitHom {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] (Λ
    : Type u) [CommRing Λ] : Epi (closedPushforwardUnitHom i Λ) := by
  refine epi_of_epi_forgetModSheaf Λ _ <| (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale'
    Y).jointlyReflectEpimorphisms Ab.{u}).epi_iff _).mpr fun ⟨_, ⟨y⟩⟩ ↦ ?_
  let Ω := SeparableClosure (Y.residueField y)
  let xbar := (Scheme.SpecToEquivOfField Ω Y).2 ⟨y, CommRingCat.ofHom (algebraMap (Y.residueField y)
    Ω)⟩
  have h1 : Epi ((etaleStalk Λ xbar).map (closedPushforwardUnitHom i Λ)) := by
    by_cases hmem : xbar default ∈ Set.range i
    · obtain ⟨zbar, hzbar⟩ := exists_lift_closedImmersion_of_field' i xbar hmem
      have _ : IsIso ((etaleStalk Λ xbar).map (closedPushforwardUnitHom i Λ)) := hzbar ▸
        isIso_stalk_closedPushforwardUnitHom i Λ zbar
      infer_instance
    · exact ⟨fun _ _ _ ↦ (isZero_closedPushforwardModStalk_of_notMem i Λ (𝟙_ _) xbar hmem).eq_of_src
        _ _⟩
  have _ : Epi ((forget₂ (ModC Λ) Ab.{u}).map ((etaleStalk Λ xbar).map (closedPushforwardUnitHom i
    Λ))) := (AddCommGrpCat.epi_iff_surjective _).mpr ((ModuleCat.epi_iff_surjective _).mp h1)
  have hnat := (forgetModSheafStalkIso Λ xbar).hom.naturality (closedPushforwardUnitHom i Λ)
  dsimp only [Functor.comp_map] at hnat
  have _ : Epi ((pointSmallEtale xbar).sheafFiber.map ((forgetModSheaf Y Λ).map
    (closedPushforwardUnitHom i Λ)) ≫ (forgetModSheafStalkIso Λ xbar).hom.app _) := hnat.symm ▸
    epi_comp _ _
  have heq : (pointSmallEtale xbar).sheafFiber.map ((forgetModSheaf Y Λ).map
      (closedPushforwardUnitHom i Λ)) = ((pointSmallEtale xbar).sheafFiber.map ((forgetModSheaf Y
      Λ).map (closedPushforwardUnitHom i Λ)) ≫ (forgetModSheafStalkIso Λ xbar).hom.app _) ≫
      (forgetModSheafStalkIso Λ xbar).inv.app _ := by
    rw [assoc, Iso.hom_inv_id_app]; exact (comp_id _).symm
  rw [heq]; exact epi_comp _ _

attribute [-instance] ULift.ring in
/-- **Closed-Support `Ext` Lifting**: if a unit-sheaf `Ext` class `ω` on an `A`-scheme `X` has
`μ_n`-cohomology vanishing on an open complement `j : U ↪ X` of a closed immersion `i : Z ↪ X`,
then `ω` lifts to `Ext^q_X(i_* Λ_Z, Λ_X)`. -/
theorem exists_closed_ext_lift_of_open_vanish {A : Type u} [CommRing A] [HenselianLocalRing
    A] [IsSepClosed (IsLocalRing.ResidueField A)] {U Z X : Scheme.{u}} (πX : X ⟶ Spec (.of A)) (j :
    U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j] [IsClosedImmersion i] (hcompl : Set.range j = (Set.range
    i)ᶜ) (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) (q : ℕ) (ω : Ext.{u} (𝟙_ (Sheaf
    (smallEtaleTopology X) (ModuleCat.{u} (ZModLift.{u} n)))) (𝟙_ (Sheaf (smallEtaleTopology X)
    (ModuleCat.{u} (ZModLift.{u} n)))) q) (αAb : (smallEtaleMu X n).H q) (hω : modUnitToMuH πX n hn
    q ω = αAb) (hV0 : smallEtaleMuCohomologyPullback j n q αAb = 0) : ∃ δ : Ext.{u}
    ((i.smallEtalePushforward (ModuleCat.{u} (ZModLift.{u} n))).obj (𝟙_ _)) (𝟙_ (Sheaf
    (smallEtaleTopology X) (ModuleCat.{u} (ZModLift.{u} n)))) q, (mk₀ (closedPushforwardUnitHom i
    (ZModLift.{u} n))).comp δ (zero_add q) = ω := by
  let Λ := ZModLift.{u} n; let eμX := smallEtaleMuIsoUnitOver πX n hn
  have hnX : IsUnit (n : Γ(X, ⊤)) := isUnit_natCast_of_hom πX (by
    simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let hTX := Scheme.Etale.mkIdTerminal X; let jHom := hTX.from (Scheme.Etale.mk j)
  have hUeq : Sheaf.H.map eμX.hom q αAb = forgetModuleExtAddEquiv X Λ (𝟙_ _) q ω := (congrArg
    (Sheaf.H.map eμX.hom q) hω.symm).trans <| (sheafH_map_comp_inv eμX.symm q _).trans
    (forgetModuleExtAddEquiv_apply X Λ (𝟙_ _) q ω).symm
  have _ : Mono jHom := ⟨fun {_} f g _ ↦ MorphismProperty.Over.Hom.ext ((cancel_mono j).mp
    (f.w.trans g.w.symm))⟩
  obtain ⟨rΔ, hrΔ⟩ := (Sheaf.relativeH'.exact_toH'_cohomologyPresheaf_map ((forgetModSheaf X Λ).obj
    (𝟙_ (EtMod X Λ))) jHom q _).mp (hUeq ▸ sheaf_cohomologyPresheaf_map_eq_zero_of_hom hTX jHom
    eμX.hom q αAb (cohomologyPresheaf_map_mu_eq_zero_of_pullback j n hnX q αAb hV0))
  obtain ⟨rMod, hrMod⟩ := (relativeModExtAddEquiv X Λ j (𝟙_ _) q).surjective rΔ
  let eRM := relativeFreeModIsoClosedPushforward j i hcompl Λ
  let isoH := ((forgetModSheaf X Λ).obj (𝟙_ _)).cohomologyPresheafObjIsoH q hTX
  exact ⟨(mk₀ eRM.inv).comp rMod (zero_add q), lift_eq_abstract (forgetModuleExtAddEquiv X Λ (𝟙_ _)
    q) (forgetModuleExtAddEquiv X Λ (𝟙_ _) q).injective (relativeModExtAddEquiv X Λ j (𝟙_ _) q)
    (Sheaf.relativeH'.toH' ((forgetModSheaf X Λ).obj (𝟙_ _)) jHom q) isoH.hom isoH.inv
    (Iso.inv_hom_id_apply isoH) (fun δ ↦ (mk₀ (closedPushforwardUnitHom i Λ)).comp δ (zero_add q))
    (fun δ ↦ (mk₀ eRM.hom).comp δ (zero_add q))
    (cohomologyPresheafObjIsoH_toH'_relativeModExtAddEquiv j i hcompl Λ (𝟙_ _) q) ((mk₀
    eRM.inv).comp rMod (zero_add q)) rMod rΔ ω (ext_precomp_hom_inv eRM rMod) hrMod hrΔ⟩

/-- Right-unitor compatibility of `closedPushforwardTensorIso` on the monoidal unit `Λ_Y`. -/
theorem closedPushforwardTensorIso_unit {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] (Λ :
    Type u) [CommRing Λ] : (closedPushforwardTensorIso i Λ).hom.app (𝟙_ _) ≫
    (i.smallEtalePushforward (ModuleCat.{u} Λ)).map (εIso (i.smallEtalePullback (ModuleCat.{u}
    Λ))).inv =
      (ρ_ ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj (𝟙_ _))).hom := by
  have _ : Epi (closedPushforwardUnitHom i Λ) := epi_closedPushforwardUnitHom i Λ
  have _ : Epi ((λ_ (𝟙_ (EtMod Y Λ))).inv ≫ (closedPushforwardUnitHom i Λ ▷ 𝟙_ _)) := epi_comp _ _
  apply (cancel_epi ((λ_ (𝟙_ (EtMod Y Λ))).inv ≫ (closedPushforwardUnitHom i Λ ▷ 𝟙_ _))).mp
  rw [assoc, assoc, ← assoc (closedPushforwardUnitHom i Λ ▷ _), ← assoc (λ_ _).inv,
    closedPushforwardUnitHom_whiskerRight_comp_tensorIso, ← (adjMod i Λ).homEquiv_unit,
    rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]; rfl

/-- Left-unitor compatibility of the right-tensored closed-immersion projection formula. -/
theorem closedPushforwardTensorRightIso_unit {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] (Λ
    : Type u) [CommRing Λ] : (((BraidedCategory.tensorLeftIsoTensorRight ((i.smallEtalePushforward
    (ModuleCat.{u} Λ)).obj (𝟙_ _))).symm ≪≫ closedPushforwardTensorIso i Λ).hom.app (𝟙_ _)) ≫
    (i.smallEtalePushforward (ModuleCat.{u} Λ)).map (εIso (i.smallEtalePullback (ModuleCat.{u}
    Λ))).inv =
      (λ_ ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj (𝟙_ _))).hom := by
  dsimp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    BraidedCategory.tensorLeftIsoTensorRight]
  rw [assoc, closedPushforwardTensorIso_unit, ← SymmetricCategory.braiding_swap_eq_inv_braiding,
    braiding_tensorUnit_left, assoc, Iso.inv_hom_id, comp_id]

/-- Monoidal-unit compatibility of `p^* ⋙ k^* ≅ 𝟭` for a section `k ≫ p = 𝟙 Y`. -/
theorem sectionPullbackCompIso_unit {X Y : Scheme.{u}} (k : Y ⟶ X) (p : X ⟶ Y) (hkp : k ≫ p = 𝟙 Y)
    (Λ : Type u) [CommRing Λ] :
    let e : p.smallEtalePullback (ModuleCat.{u} Λ) ⋙ k.smallEtalePullback (ModuleCat.{u} Λ) ≅ 𝟭
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
      (((p.smallEtaleAdjunction (ModuleCat.{u} Λ)).comp (k.smallEtaleAdjunction (ModuleCat.{u}
          Λ))).ofNatIsoRight
        (sectionPushforwardCompIso k p hkp Λ)).leftAdjointUniq Adjunction.id
    (k.smallEtalePullback (ModuleCat.{u} Λ)).map (εIso (p.smallEtalePullback (ModuleCat.{u} Λ))).inv
        ≫
      (εIso (k.smallEtalePullback (ModuleCat.{u} Λ))).inv = e.hom.app (𝟙_ _) := by
  intro e; let adjC := (adjMod p Λ).comp (adjMod k Λ); let eIso := sectionPushforwardCompIso k p hkp
    Λ
  apply (adjC.homEquiv (𝟙_ _) (𝟙_ _)).injective
  rw [show adjC.homEquiv (𝟙_ _) (𝟙_ _) (e.hom.app (𝟙_ _)) = eIso.inv.app (𝟙_ _) by
    have h1 := (adjC.ofNatIsoRight eIso).homEquiv_leftAdjointUniq_hom_app Adjunction.id (𝟙_ _)
    change adjC.unit.app (𝟙_ _) ≫ eIso.hom.app _ ≫ (𝟭 _).map (e.hom.app (𝟙_ _)) = 𝟙 _ at h1
    rw [← eIso.hom.naturality (e.hom.app (𝟙_ _)), ← assoc] at h1
    rw [← cancel_mono (eIso.hom.app (𝟙_ _)), Iso.inv_hom_id_app]
    exact (congrArg (· ≫ eIso.hom.app (𝟙_ _)) (adjC.homEquiv_unit (𝟙_ _) (𝟙_ _) _)).trans h1,
    sectionPushforwardCompIso_inv_app_unit k p hkp Λ]
  dsimp only [adjC]; rw [Adjunction.comp_homEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_left]
  change ((adjMod p Λ).homEquiv _ _) ((εIso (pbMod p Λ)).inv ≫ closedPushforwardUnitHom k Λ) = _
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← assoc]
  exact congrArg (· ≫ _) ((adjMod p Λ).homEquiv_unit (𝟙_ _) (𝟙_ _) (εIso (pbMod p Λ)).inv).symm
end
end PaperLib
