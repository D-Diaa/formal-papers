module

public import PaperLib.AlgebraicGeometry.Cohomology.AffineTildeExt
public import PaperLib.AlgebraicGeometry.Cohomology.ConormalExt
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Foundational Affine Chart Identifications for Pushforward and Canonical Sheaves

This module defines the affine-chart isomorphisms and base-change maps for `(i_* 𝒪_X)|_V` and
`ω_Y|_V` over affine opens `V ⊆ P`, together with their defining characterization lemmas. Keeping
these definitions in a dedicated module preserves opacity across module boundaries when proving
base-change and `Ext` compatibilities in `ChartExt`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits Opposite
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct ChangeOfRings AlgebraicGeometry.SerreDualityProof

universe u

namespace AlgebraicGeometry.SerreDualityProof

section ChartHelpers

/-- Coerce an affine open subtype membership to `IsAffineOpen` cleanly at implicit transparency. -/
lemma affOf {X : Scheme.{u}} (V : X.affineOpens) : IsAffineOpen V.1 := V.2

scoped instance isOpenImmersionFromSpec {X : Scheme.{u}} (V : X.affineOpens) :
    IsOpenImmersion (affOf V).fromSpec :=
  (affOf V).isOpenImmersion_fromSpec

private abbrev chartBaseAlg {k : Type u} [Field k] (S : Scheme.{u}) [S.Over (Spec (.of k))]
    (U : S.Opens) : Algebra k Γ(S, U) :=
  ((S.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra

/-- Restriction of the structure-sheaf scalar map from `k` between nested opens. -/
lemma baseRingToStructurePresheaf_res {k : Type u} [CommRing k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {U V : Y.Opens} (hUV : U ≤ V) (r : k) :
    ((Y.baseRingToStructurePresheaf k).app (op U)).hom r =
      (Y.presheaf.map (homOfLE hUV).op).hom
        (((Y.baseRingToStructurePresheaf k).app (op V)).hom r) := by
  have hnat := (Y.baseRingToStructurePresheaf k).naturality (homOfLE hUV).op
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at hnat
  exact ConcreteCategory.congr_hom hnat r

/-- For a scheme `Y` smooth of relative dimension `n` over `k`, identify `(canonicalSheaf k Y).obj`
with `(SheafOfModules.exteriorPower Y.sheaf n).obj (Y.relativeDifferentials k)`. -/
def canonicalObjIsoExteriorPower (k : Type u) [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] (n : ℕ) [SmoothOfRelativeDimension n (Y ↘ Spec (.of k))] :
    let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
    (canonicalSheaf k Y).obj ≅
      (SheafOfModules.exteriorPower Y.sheaf n).obj (Y.relativeDifferentials k) :=
  let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
  ((SheafOfModules.isInvertible Y).ι.mapIso (canonicalSheafIsoDeterminant k Y n)) ≪≫
    eqToIso (by
      change ((FiniteLocallyFreeSheaf.determinant Y n).obj
          (fixedRankRelativeDifferentials k Y n)).obj =
        (SheafOfModules.exteriorPower Y.sheaf n).obj (Y.relativeDifferentials k)
      rw [FiniteLocallyFreeSheaf.determinant_obj_obj, fixedRankRelativeDifferentials_obj,
        FiniteLocallyFreeSheaf.relativeDifferentials_obj])

lemma tildeExtBaseChangeMap_eq_moduleSpecΓPullback {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (N : (Spec R).Modules) :
    tildeExtBaseChangeMap φ N = (CommRingCat.Hom.moduleSpecΓPullback φ).app N := by
  rw [← Equiv.apply_symm_apply ((tilde.adjunction (R := S)).homEquiv _ _)
    (tildeExtBaseChangeMap φ N)]
  have h : ((tilde.adjunction (R := S)).homEquiv _ _).symm (tildeExtBaseChangeMap φ N) =
      (tildeFunctorCompPullbackIso φ).inv.app ((moduleSpecΓFunctor (R := R)).obj N) ≫
        (Scheme.Modules.pullback (Spec.map φ)).map (fromTildeΓHom N) :=
    tildeExtBaseChangeMap_adjunct φ N
  rw [h, CommRingCat.Hom.moduleSpecΓPullback_app, Adjunction.homEquiv_unit,
    Functor.map_comp]
  rfl

private def restrictPullbackNatIsoGen {P Q Q' : Scheme.{u}} (f : Q ⟶ P) (f' : Q' ⟶ P)
    (g : Q' ⟶ Q) [IsOpenImmersion f] [IsOpenImmersion f'] (hg : g ≫ f = f') :
    Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.pullback g ≅
      Scheme.Modules.restrictFunctor f' :=
  Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback f)
      (Scheme.Modules.pullback g) ≪≫
    Scheme.Modules.pullbackComp g f ≪≫
    Scheme.Modules.pullbackCongr hg ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback f').symm

private lemma restrictPullbackNatIsoGen_hom_app {P Q Q' : Scheme.{u}} (f : Q ⟶ P) (f' : Q' ⟶ P)
    (g : Q' ⟶ Q) [IsOpenImmersion f] [IsOpenImmersion f'] (hg : g ≫ f = f')
    (e : Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.pullback g ≅
      Scheme.Modules.restrictFunctor f')
    (he : e = restrictPullbackNatIsoGen f f' g hg) (M : P.Modules) :
    e.hom.app M =
      (Scheme.Modules.pullback g).map
          ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M) ≫
        (Scheme.Modules.pullbackComp g f).hom.app M ≫
        (Scheme.Modules.pullbackCongr hg).hom.app M ≫
        (Scheme.Modules.restrictFunctorIsoPullback f').inv.app M := by
  subst he; rfl

/-- Natural isomorphism `(Spec res)^* (M|_V) ≅ M|_{V'}` for nested affine opens `V' ≤ V`
of `P`. -/
def restrictPullbackNatIso {P : Scheme.{u}} {V V' : P.affineOpens} (hV'V : V'.1 ≤ V.1) :
    Scheme.Modules.restrictFunctor (affOf V).fromSpec ⋙
        Scheme.Modules.pullback (Spec.map (P.presheaf.map (homOfLE hV'V).op)) ≅
      Scheme.Modules.restrictFunctor (affOf V').fromSpec :=
  restrictPullbackNatIsoGen (affOf V).fromSpec (affOf V').fromSpec
    (Spec.map (P.presheaf.map (homOfLE hV'V).op))
    ((affOf V).map_fromSpec (affOf V') (homOfLE hV'V).op)

private def isoTrans4 {C : Type*} [Category C] {A B D E F : C}
    (e₁ : A ≅ B) (e₂ : B ≅ D) (e₃ : D ≅ E) (e₄ : F ≅ E) : A ≅ F :=
  e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄.symm

private lemma isoTrans4_hom_comp {C : Type*} [Category C] {A B D E F : C}
    (e₁ : A ≅ B) (e₂ : B ≅ D) (e₃ : D ≅ E) (e₄ : F ≅ E)
    (e : A ≅ F) (he : e = isoTrans4 e₁ e₂ e₃ e₄) :
    e.hom ≫ e₄.hom = e₁.hom ≫ e₂.hom ≫ e₃.hom := by
  subst he; simp [isoTrans4, Category.assoc]

private def baseChangeHomNat {P : Scheme.{u}} {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (f : Spec R ⟶ P) (f' : Spec S ⟶ P) [IsOpenImmersion f] [IsOpenImmersion f']
    (G : P.Modules) {M : ModuleCat.{u} R} {M' : ModuleCat.{u} S}
    (s : M ≅ (moduleSpecΓFunctor (R := R)).obj (G.restrict f))
    (s' : M' ≅ (moduleSpecΓFunctor (R := S)).obj (G.restrict f'))
    (r : Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      Scheme.Modules.restrictFunctor f') :
    (ModuleCat.extendScalars φ.hom).obj M ⟶ M' :=
  (ModuleCat.extendScalars φ.hom).map s.hom ≫
    tildeExtBaseChangeMap φ (G.restrict f) ≫
    (moduleSpecΓFunctor (R := S)).map (r.hom.app G) ≫
    s'.inv

private lemma baseChangeHomNat_comp {P : Scheme.{u}} {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (f : Spec R ⟶ P) (f' : Spec S ⟶ P) [IsOpenImmersion f] [IsOpenImmersion f']
    (G : P.Modules) {M : ModuleCat.{u} R} {M' : ModuleCat.{u} S}
    (s : M ≅ (moduleSpecΓFunctor (R := R)).obj (G.restrict f))
    (s' : M' ≅ (moduleSpecΓFunctor (R := S)).obj (G.restrict f'))
    (r : Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      Scheme.Modules.restrictFunctor f')
    (h : (ModuleCat.extendScalars φ.hom).obj M ⟶ M')
    (hh : h = baseChangeHomNat φ f f' G s s' r) :
    h ≫ s'.hom =
      (ModuleCat.extendScalars φ.hom).map s.hom ≫
        tildeExtBaseChangeMap φ (G.restrict f) ≫
        (moduleSpecΓFunctor (R := S)).map (r.hom.app G) := by
  subst hh
  dsimp only [baseChangeHomNat]
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma restrictPullbackNatIso_hom_app {P : Scheme.{u}} {V V' : P.affineOpens}
    (hV'V : V'.1 ≤ V.1) (M : P.Modules) :
    (restrictPullbackNatIso hV'V).hom.app M =
      (Scheme.Modules.pullback (Spec.map (P.presheaf.map (homOfLE hV'V).op))).map
          ((Scheme.Modules.restrictFunctorIsoPullback (affOf V).fromSpec).hom.app M) ≫
        (Scheme.Modules.pullbackComp (Spec.map (P.presheaf.map (homOfLE hV'V).op))
          (affOf V).fromSpec).hom.app M ≫
        (Scheme.Modules.pullbackCongr
          ((affOf V).map_fromSpec (affOf V') (homOfLE hV'V).op)).hom.app M ≫
        (Scheme.Modules.restrictFunctorIsoPullback (affOf V').fromSpec).inv.app M :=
  restrictPullbackNatIsoGen_hom_app (affOf V).fromSpec (affOf V').fromSpec
    (Spec.map (P.presheaf.map (homOfLE hV'V).op))
    ((affOf V).map_fromSpec (affOf V') (homOfLE hV'V).op)
    (restrictPullbackNatIso hV'V) rfl M

private lemma restrictPullback_unit {P : Scheme.{u}} (M : P.Modules) (V : P.affineOpens)
    (s : Γ(M, V.1)) :
    ((Scheme.Modules.restrictFunctorIsoPullback (affOf V).fromSpec).hom.app M).app ⊤
        (M.fromSpecSectionsEquiv (affOf V) s) =
      Scheme.Hom.pullbackSectionsLE (affOf V).fromSpec M V.1 ⊤
        ((affOf V).fromSpec_preimage_self.ge) s := by
  let f := (affOf V).fromSpec
  let η := (Scheme.Modules.restrictFunctorIsoPullback f).hom.app M
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction f) (Scheme.Modules.pullbackPushforwardAdjunction f) M
  have he := congrArg (fun a ↦ a.app V.1 s) h
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app] at he
  have he' : η.app (f ⁻¹ᵁ V.1) (M.presheaf.map (homOfLE (f.image_preimage_le V.1)).op s) =
      f.pullbackSections M V.1 s := by
    rw [Scheme.Hom.pullbackSections_apply]; exact he
  have hn := PresheafOfModules.naturality_apply η.val
    (homOfLE ((affOf V).fromSpec_preimage_self.ge)).op
    (M.presheaf.map (homOfLE (f.image_preimage_le V.1)).op s)
  have hs : M.fromSpecSectionsEquiv (affOf V) s =
      (M.restrict f).presheaf.map (homOfLE ((affOf V).fromSpec_preimage_self.ge)).op
        (M.presheaf.map (homOfLE (f.image_preimage_le V.1)).op s) := by
    rw [Scheme.Modules.fromSpecSectionsEquiv_apply]
    apply (ConcreteCategory.bijective_of_isIso (M.restrictAppIso f ⊤).hom).injective
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
    change M.presheaf.map _ s = M.presheaf.map _ (M.presheaf.map _ s)
    rw [← M.presheaf.map_comp_apply]; rfl
  refine (congrArg (η.app ⊤) hs).trans (hn.trans ?_)
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  exact congrArg (((Scheme.Modules.pullback f).obj M).presheaf.map
    (homOfLE ((affOf V).fromSpec_preimage_self.ge)).op) he'

private lemma restrictPullback_unit_inv {P : Scheme.{u}} (M : P.Modules) (V : P.affineOpens)
    (s : Γ(M, V.1)) :
    ((Scheme.Modules.restrictFunctorIsoPullback (affOf V).fromSpec).inv.app M).app ⊤
        (Scheme.Hom.pullbackSectionsLE (affOf V).fromSpec M V.1 ⊤
          ((affOf V).fromSpec_preimage_self.ge) s) =
      M.fromSpecSectionsEquiv (affOf V) s := by
  rw [← restrictPullback_unit M V]
  exact congrArg (fun a ↦ a.app ⊤ (M.fromSpecSectionsEquiv (affOf V) s))
    ((Scheme.Modules.restrictFunctorIsoPullback (affOf V).fromSpec).app M).hom_inv_id

private lemma tildeExtBaseChangeMap_restrict_one_tmul_gen {P : Scheme.{u}}
    {R S : CommRingCat.{u}} (φ : R ⟶ S) (f : Spec R ⟶ P) (f' : Spec S ⟶ P)
    [IsOpenImmersion f] [IsOpenImmersion f'] (hc : Spec.map φ ≫ f = f')
    (r : Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      Scheme.Modules.restrictFunctor f')
    (M : P.Modules)
    (hr : r.hom.app M =
      (Scheme.Modules.pullback (Spec.map φ)).map
          ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M) ≫
        (Scheme.Modules.pullbackComp (Spec.map φ) f).hom.app M ≫
        (Scheme.Modules.pullbackCongr hc).hom.app M ≫
        (Scheme.Modules.restrictFunctorIsoPullback f').inv.app M)
    {U U' : P.Opens} (hU'U : U' ≤ U) (hU : ⊤ ≤ f ⁻¹ᵁ U) (hU' : ⊤ ≤ f' ⁻¹ᵁ U')
    (m : Γ(M, U)) (x : Γ(M.restrict f, ⊤)) (y : Γ(M.restrict f', ⊤))
    (hu : ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M).app ⊤ x =
      Scheme.Hom.pullbackSectionsLE f M U ⊤ hU m)
    (hu' : ((Scheme.Modules.restrictFunctorIsoPullback f').inv.app M).app ⊤
        (Scheme.Hom.pullbackSectionsLE f' M U' ⊤ hU' (M.presheaf.map (homOfLE hU'U).op m)) = y) :
    (moduleSpecΓFunctor (R := S)).map (r.hom.app M)
        (tildeExtBaseChangeMap φ (M.restrict f) ((1 : S) ⊗ₜ[R, φ.hom] x)) = y := by
  rw [tildeExtBaseChangeMap_eq_moduleSpecΓPullback]
  refine (congrArg ((moduleSpecΓFunctor (R := S)).map (r.hom.app M))
    (CommRingCat.Hom.moduleSpecΓPullback_app_one_tmul φ (M.restrict f) x)).trans ?_
  have hsec : ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
        (M.restrict f)).app ⊤ x =
      Scheme.Hom.pullbackSectionsLE (Spec.map φ) (M.restrict f) ⊤ ⊤
        (Scheme.Hom.preimage_top (Spec.map φ)).ge x := by
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    simp only [Scheme.Hom.pullbackSections_apply]
    have hmap : ∀ {W₁ W₂ : (Spec S).Opens} (hW : W₁ = W₂) (H : (Spec S).Modules)
        (z : Γ(H, W₁)), HEq (H.presheaf.map (homOfLE hW.ge).op z) z := by
      rintro W₁ _ rfl H z
      simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      rfl
    exact (eq_of_heq (hmap (Scheme.Hom.preimage_top (Spec.map φ)) _ _)).symm
  refine (congrArg ((r.hom.app M).app ⊤) hsec).trans ?_
  refine (congrArg (fun g ↦ g.app ⊤ (Scheme.Hom.pullbackSectionsLE (Spec.map φ) (M.restrict f)
      ⊤ ⊤ (Scheme.Hom.preimage_top (Spec.map φ)).ge x)) hr).trans ?_
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_naturality, hu,
    Scheme.Hom.pullbackSectionsLE_comp_hom (f := Spec.map φ) (g := f) (hV := hU)
      (hW := (Scheme.Hom.preimage_top (Spec.map φ)).ge),
    Scheme.Hom.pullbackSectionsLE_congr (h := hc),
    ← Scheme.Hom.pullbackSectionsLE_map f' M U ⊤ _ (homOfLE hU'U) hU', hu']

/-- Under `tildeExtBaseChangeMap` followed by `restrictPullbackNatIso`, `1 ⊗ m` maps to the
restricted section `m|_{V'}` for any `P`-module `M`. -/
lemma tildeExtBaseChangeMap_restrict_one_tmul {P : Scheme.{u}} {V V' : P.affineOpens}
    (hV'V : V'.1 ≤ V.1) (M : P.Modules) (m : Γ(M, V.1)) :
    (moduleSpecΓFunctor (R := Γ(P, V'.1))).map ((restrictPullbackNatIso hV'V).hom.app M)
        (tildeExtBaseChangeMap (P.presheaf.map (homOfLE hV'V).op) (M.restrict (affOf V).fromSpec)
          ((1 : Γ(P, V'.1)) ⊗ₜ[Γ(P, V.1), (P.presheaf.map (homOfLE hV'V).op).hom]
            (M.fromSpecSectionsEquiv (affOf V) m))) =
      M.fromSpecSectionsEquiv (affOf V') (M.presheaf.map (homOfLE hV'V).op m) :=
  tildeExtBaseChangeMap_restrict_one_tmul_gen (P.presheaf.map (homOfLE hV'V).op)
    (affOf V).fromSpec (affOf V').fromSpec ((affOf V).map_fromSpec (affOf V') (homOfLE hV'V).op)
    (restrictPullbackNatIso hV'V) M (restrictPullbackNatIso_hom_app hV'V M) hV'V
    ((affOf V).fromSpec_preimage_self.ge) ((affOf V').fromSpec_preimage_self.ge) m
    (M.fromSpecSectionsEquiv (affOf V) m)
    (M.fromSpecSectionsEquiv (affOf V') (M.presheaf.map (homOfLE hV'V).op m))
    (restrictPullback_unit M V m) (restrictPullback_unit_inv M V' _)

private lemma multilinearMap_eq_of_eq_on_span {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} {S : Set M}
    (hS : Submodule.span R S = ⊤) (f g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ M) N)
    (hfg : ∀ v : Fin n → M, (∀ j, v j ∈ S) → f v = g v) : f = g := by
  ext v
  suffices ∀ (k : ℕ) (w : Fin n → M),
      (∀ j : Fin n, k ≤ j.1 → w j ∈ S) → f w = g w from
    this n v fun j hj ↦ absurd hj (not_le.mpr j.2)
  intro k
  induction k with
  | zero => exact fun w hw ↦ hfg w fun j ↦ hw j (Nat.zero_le _)
  | succ k ih =>
    intro w hw
    by_cases hk : k < n
    · let idx : Fin n := ⟨k, hk⟩
      rw [← Function.update_eq_self idx w]
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [f.map_update_add, g.map_update_add, hx, hy])
        (fun r x _ hx ↦ by rw [f.map_update_smul, g.map_update_smul, hx])
        (hS ▸ Submodule.mem_top : w idx ∈ Submodule.span R S)
      intro x hx
      refine ih (Function.update w idx x) fun j hj ↦ ?_
      by_cases hji : j = idx
      · subst hji; simpa using hx
      · have : k + 1 ≤ j.1 := by have : j.1 ≠ k := fun h ↦ hji (Fin.ext h); omega
        simpa [hji] using hw j this
    · exact ih w fun j hj ↦ hw j (by omega)

end ChartHelpers

section PushforwardChart

variable {X P : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i]

/-- On an affine open `V ⊆ P`, identify `Γ(X, i⁻¹V)` as a `Γ(P, V)`-module with the global
sections of `((pushforward i).obj (structureModule X))|_V`. -/
def chartPushforwardSectionsIso (V : P.affineOpens) :
    let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
    ModuleCat.of Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) ≅
      (moduleSpecΓFunctor (R := Γ(P, V.1))).obj
        (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf V).fromSpec) := by
  let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
  let M := (Scheme.Modules.pushforward i).obj (structureModule X)
  let eSec : Γ(X, i ⁻¹ᵁ V.1) ≃ₗ[Γ(P, V.1)] Γ(M, V.1) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (eSec.trans (M.fromSpecSectionsEquiv (affOf V))).toModuleIso

omit [IsClosedImmersion i] in
@[simp]
lemma chartPushforwardSectionsIso_hom_apply (V : P.affineOpens) (b : Γ(X, i ⁻¹ᵁ V.1)) :
    let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
    (chartPushforwardSectionsIso i V).hom b =
      ((Scheme.Modules.pushforward i).obj (structureModule X)).fromSpecSectionsEquiv
        (affOf V) b := by
  rfl

private def tildeStrIso {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {F : (Spec R).Modules}
    (s : M ≅ (moduleSpecΓFunctor (R := R)).obj F) [IsIso (fromTildeΓHom F)] :
    (tilde.functor R).obj M ≅ F :=
  (tilde.functor R).mapIso s ≪≫ asIso (fromTildeΓHom F)

private lemma tildeStrIso_hom {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {F : (Spec R).Modules}
    (s : M ≅ (moduleSpecΓFunctor (R := R)).obj F) [IsIso (fromTildeΓHom F)]
    (e : (tilde.functor R).obj M ≅ F) (he : e = tildeStrIso s) :
    e.hom = (tilde.functor R).map s.hom ≫ fromTildeΓHom F := by
  subst he; rfl

private lemma isIso_tildeExtBaseChangeMap_of_isQC {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (F : (Spec R).Modules) [F.IsQuasicoherent] : IsIso (tildeExtBaseChangeMap φ F) := by
  rw [tildeExtBaseChangeMap_eq_moduleSpecΓPullback]
  exact CommRingCat.Hom.isIso_moduleSpecΓPullback_app φ F

private lemma isQC_pfRestr (V : P.affineOpens) :
    (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict
      (affOf V).fromSpec).IsQuasicoherent :=
  have _ := Scheme.Modules.isQuasicoherent_pushforward (structureModule X) i
  Scheme.Modules.isQuasicoherent_restrictFunctor _ _

/-- On an affine open `V ⊆ P`, identify `B~` with `((pushforward i).obj (structureModule X))|_V`
for `B = Γ(X, i⁻¹V)`. -/
def chartPushforwardStructureIso (V : P.affineOpens) :
    let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
    tilde (ModuleCat.of Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1)) ≅
      ((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf V).fromSpec :=
  let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
  have _ := isQC_pfRestr i V
  have _ : IsIso (fromTildeΓHom (((Scheme.Modules.pushforward i).obj
      (structureModule X)).restrict (affOf V).fromSpec)) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _
  tildeStrIso (chartPushforwardSectionsIso i V)

lemma chartPushforwardStructureIso_hom_eq (V : P.affineOpens) :
    let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
    (chartPushforwardStructureIso i V).hom =
      (tilde.functor Γ(P, V.1)).map (chartPushforwardSectionsIso i V).hom ≫
        fromTildeΓHom
          (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict
            (affOf V).fromSpec) := by
  let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
  let M := (Scheme.Modules.pushforward i).obj (structureModule X)
  have _ := isQC_pfRestr i V
  have _ : IsIso (fromTildeΓHom (M.restrict (affOf V).fromSpec)) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _
  have h0 : chartPushforwardStructureIso i V = tildeStrIso (chartPushforwardSectionsIso i V) := by
    unfold chartPushforwardStructureIso; rfl
  exact tildeStrIso_hom (chartPushforwardSectionsIso i V) (chartPushforwardStructureIso i V) h0

/-- Base-change isomorphism `A' ⊗_A B ≅ B'` for nested affine opens `V' ≤ V`, defined via
`tildeExtBaseChangeMap` and `restrictPullbackNatIso`. -/
def chartPushforwardBaseChangeIso {V V' : P.affineOpens} (hV'V : V'.1 ≤ V.1) :
    let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
    let _ : Algebra Γ(P, V'.1) Γ(X, i ⁻¹ᵁ V'.1) := (i.app V'.1).hom.toAlgebra
    (ModuleCat.extendScalars (P.presheaf.map (homOfLE hV'V).op).hom).obj
        (ModuleCat.of Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1)) ≅
      ModuleCat.of Γ(P, V'.1) Γ(X, i ⁻¹ᵁ V'.1) :=
  let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
  let _ : Algebra Γ(P, V'.1) Γ(X, i ⁻¹ᵁ V'.1) := (i.app V'.1).hom.toAlgebra
  let φ := P.presheaf.map (homOfLE hV'V).op
  let M := (Scheme.Modules.pushforward i).obj (structureModule X)
  have _ := isQC_pfRestr i V
  have _ := isIso_tildeExtBaseChangeMap_of_isQC φ (M.restrict (affOf V).fromSpec)
  isoTrans4 ((ModuleCat.extendScalars φ.hom).mapIso (chartPushforwardSectionsIso i V))
    (asIso (tildeExtBaseChangeMap φ (M.restrict (affOf V).fromSpec)))
    ((moduleSpecΓFunctor (R := Γ(P, V'.1))).mapIso ((restrictPullbackNatIso hV'V).app M))
    (chartPushforwardSectionsIso i V')

lemma chartPushforwardBaseChangeIso_hom_comp {V V' : P.affineOpens} (hV'V : V'.1 ≤ V.1) :
    let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
    let _ : Algebra Γ(P, V'.1) Γ(X, i ⁻¹ᵁ V'.1) := (i.app V'.1).hom.toAlgebra
    let φ := P.presheaf.map (homOfLE hV'V).op
    let M := (Scheme.Modules.pushforward i).obj (structureModule X)
    (chartPushforwardBaseChangeIso i hV'V).hom ≫ (chartPushforwardSectionsIso i V').hom =
      (ModuleCat.extendScalars φ.hom).map (chartPushforwardSectionsIso i V).hom ≫
        tildeExtBaseChangeMap φ (M.restrict (affOf V).fromSpec) ≫
        (moduleSpecΓFunctor (R := Γ(P, V'.1))).map
          ((restrictPullbackNatIso hV'V).hom.app M) := by
  let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
  let _ : Algebra Γ(P, V'.1) Γ(X, i ⁻¹ᵁ V'.1) := (i.app V'.1).hom.toAlgebra
  let φ := P.presheaf.map (homOfLE hV'V).op
  let M := (Scheme.Modules.pushforward i).obj (structureModule X)
  have _ := isQC_pfRestr i V
  have _ := isIso_tildeExtBaseChangeMap_of_isQC φ (M.restrict (affOf V).fromSpec)
  have h0 : chartPushforwardBaseChangeIso i hV'V =
      isoTrans4 ((ModuleCat.extendScalars φ.hom).mapIso (chartPushforwardSectionsIso i V))
        (asIso (tildeExtBaseChangeMap φ (M.restrict (affOf V).fromSpec)))
        ((moduleSpecΓFunctor (R := Γ(P, V'.1))).mapIso ((restrictPullbackNatIso hV'V).app M))
        (chartPushforwardSectionsIso i V') := by
    unfold chartPushforwardBaseChangeIso; rfl
  exact isoTrans4_hom_comp
    ((ModuleCat.extendScalars φ.hom).mapIso (chartPushforwardSectionsIso i V))
    (asIso (tildeExtBaseChangeMap φ (M.restrict (affOf V).fromSpec)))
    ((moduleSpecΓFunctor (R := Γ(P, V'.1))).mapIso ((restrictPullbackNatIso hV'V).app M))
    (chartPushforwardSectionsIso i V') (chartPushforwardBaseChangeIso i hV'V) h0

end PushforwardChart

section CanonicalChart

variable (k : Type u) [Field k]

private abbrev extPowMod {Y : Scheme.{u}} (M : Y.Modules) (n : ℕ) : Y.Modules :=
  (SheafOfModules.exteriorPower Y.sheaf n).obj M

/-- Sheafified wedge map on sections of a module sheaf `M` over an open `U`. -/
def chartSheafWedge {Y : Scheme.{u}} (M : Y.Modules) (n : ℕ) (U : Y.Opens)
    (s : Fin n → Γ(M, U)) :
    Γ((SheafOfModules.exteriorPower Y.sheaf n).obj M, U) :=
  (SheafOfModules.exteriorPowerIso (R := Y.sheaf) n M).inv.val.app (op U)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) n).obj M.val)).app (op U)
      (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val (op U)) s))

private lemma res_chartSheafWedge {Y : Scheme.{u}} (M : Y.Modules) (n : ℕ) {U V : Y.Opens}
    (j : V ⟶ U) (s : Fin n → Γ(M, U)) :
    (extPowMod M n).presheaf.map j.op (chartSheafWedge M n U s) =
      chartSheafWedge M n V (fun m ↦ M.presheaf.map j.op (s m)) := by
  let ε := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) n).obj M.val) ≫
    (SheafOfModules.forget _).map (SheafOfModules.exteriorPowerIso (R := Y.sheaf) n M).inv
  have hnat := PresheafOfModules.naturality_apply ε j.op
    (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val (op U)) s)
  refine hnat.symm.trans ?_
  exact congrArg (ε.app (op V))
    (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk n M.val j.op s)

private def trans5SpecΓIso {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    {F₁ F₂ F₃ F₄ F₅ : (Spec R).Modules}
    (e₁ : (tilde.functor R).obj M ≅ F₁) (e₂ : F₁ ≅ F₂) (e₃ : F₂ ≅ F₃)
    (e₄ : F₃ ≅ F₄) (e₅ : F₄ ≅ F₅) : M ≅ (moduleSpecΓFunctor (R := R)).obj F₅ :=
  (tilde.toTildeΓNatIso (R := R)).app M ≪≫
    (moduleSpecΓFunctor (R := R)).mapIso (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ e₅)

private lemma trans5SpecΓIso_hom_apply {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    {F₁ F₂ F₃ F₄ F₅ : (Spec R).Modules}
    (e₁ : (tilde.functor R).obj M ≅ F₁) (e₂ : F₁ ≅ F₂) (e₃ : F₂ ≅ F₃)
    (e₄ : F₃ ≅ F₄) (e₅ : F₄ ≅ F₅)
    (e : M ≅ (moduleSpecΓFunctor (R := R)).obj F₅)
    (he : e = trans5SpecΓIso M e₁ e₂ e₃ e₄ e₅) (x : M) :
    e.hom x =
      e₅.hom.val.app (op ⊤) (e₄.hom.val.app (op ⊤) (e₃.hom.val.app (op ⊤)
        (e₂.hom.val.app (op ⊤) (e₁.hom.val.app (op ⊤) (tilde.toOpen M ⊤ x))))) := by
  subst he; rfl

/-- Global-sections isomorphism `⋀^n Ω[Γ(Y, V)⁄k] ≅ Γ(ω_Y|_V, ⊤)`. -/
def chartCanonicalSectionsIso (Y : Scheme.{u}) [Y.Over (Spec (.of k))] (n : ℕ)
    [SmoothOfRelativeDimension n (Y ↘ Spec (.of k))] (V : Y.affineOpens) :
    let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
    let _ : Algebra k Γ(Y, V.1) :=
      ((Y.baseRingToStructurePresheaf k).app (op V.1)).hom.toAlgebra
    ModuleCat.of Γ(Y, V.1) (⋀[Γ(Y, V.1)]^n Ω[Γ(Y, V.1)⁄k]) ≅
      (moduleSpecΓFunctor (R := Γ(Y, V.1))).obj
        ((canonicalSheaf k Y).obj.restrict (affOf V).fromSpec) :=
  let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
  let _ : Algebra k Γ(Y, V.1) := chartBaseAlg Y V.1
  have _ : (affOf V).fromSpec.IsOver (Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.isOver_fromSpec k Y V
  trans5SpecΓIso ((ModuleCat.of Γ(Y, V.1) Ω[Γ(Y, V.1)⁄k]).exteriorPower n)
    (tildeExteriorPowerIso n (ModuleCat.of Γ(Y, V.1) Ω[Γ(Y, V.1)⁄k]))
    ((SheafOfModules.exteriorPower (Spec Γ(Y, V.1)).sheaf n).mapIso
      (relativeDifferentialsSpecIso k Γ(Y, V.1)).symm)
    ((SheafOfModules.exteriorPower (Spec Γ(Y, V.1)).sheaf n).mapIso
      (relativeDifferentialsRestrictIso k (affOf V).fromSpec).symm)
    ((restrictExteriorPowerIso (affOf V).fromSpec n).app (Y.relativeDifferentials k))
    ((Scheme.Modules.restrictFunctor (affOf V).fromSpec).mapIso
      (canonicalObjIsoExteriorPower k Y n).symm)

/-- Explicit `Γ(Y, V)`-linear isomorphism `⋀^n Ω[Γ(Y, V)⁄k] ≃ₗ Γ(ω_Y, V)`. -/
def chartCanonicalSectionsEquiv (Y : Scheme.{u}) [Y.Over (Spec (.of k))] (n : ℕ)
    [SmoothOfRelativeDimension n (Y ↘ Spec (.of k))] (V : Y.affineOpens) :
    let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
    let _ : Algebra k Γ(Y, V.1) :=
      ((Y.baseRingToStructurePresheaf k).app (op V.1)).hom.toAlgebra
    (⋀[Γ(Y, V.1)]^n Ω[Γ(Y, V.1)⁄k]) ≃ₗ[Γ(Y, V.1)] Γ((canonicalSheaf k Y).obj, V.1) :=
  let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
  let _ : Algebra k Γ(Y, V.1) := chartBaseAlg Y V.1
  (chartCanonicalSectionsIso k Y n V).toLinearEquiv.trans
    ((canonicalSheaf k Y).obj.fromSpecSectionsEquiv (affOf V)).symm

lemma chartCanonicalSectionsEquiv_fromSpec (Y : Scheme.{u}) [Y.Over (Spec (.of k))] (n : ℕ)
    [SmoothOfRelativeDimension n (Y ↘ Spec (.of k))] (V : Y.affineOpens)
    (ω : let _ : Algebra k Γ(Y, V.1) :=
        ((Y.baseRingToStructurePresheaf k).app (op V.1)).hom.toAlgebra
      ⋀[Γ(Y, V.1)]^n Ω[Γ(Y, V.1)⁄k]) :
    let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
    let _ : Algebra k Γ(Y, V.1) :=
      ((Y.baseRingToStructurePresheaf k).app (op V.1)).hom.toAlgebra
    (canonicalSheaf k Y).obj.fromSpecSectionsEquiv (affOf V)
        (chartCanonicalSectionsEquiv k Y n V ω) =
      (chartCanonicalSectionsIso k Y n V).hom ω := by
  let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
  let _ : Algebra k Γ(Y, V.1) := chartBaseAlg Y V.1
  exact LinearEquiv.apply_symm_apply ((canonicalSheaf k Y).obj.fromSpecSectionsEquiv (affOf V))
    ((chartCanonicalSectionsIso k Y n V).hom ω)

private lemma chartCanonicalSectionsIso_hom_apply (Y : Scheme.{u}) [Y.Over (Spec (.of k))] (n : ℕ)
    [SmoothOfRelativeDimension n (Y ↘ Spec (.of k))] (V : Y.affineOpens)
    (x : let _ : Algebra k Γ(Y, V.1) := chartBaseAlg Y V.1
      ⋀[Γ(Y, V.1)]^n Ω[Γ(Y, V.1)⁄k]) :
    let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
    let _ : Algebra k Γ(Y, V.1) := chartBaseAlg Y V.1
    have _ : (affOf V).fromSpec.IsOver (Spec (.of k)) :=
      TauCeti.AlgebraicGeometry.isOver_fromSpec k Y V
    (chartCanonicalSectionsIso k Y n V).hom x =
      ((Scheme.Modules.restrictFunctor (affOf V).fromSpec).map
          (canonicalObjIsoExteriorPower k Y n).inv).val.app (op ⊤)
        (((restrictExteriorPowerIso (affOf V).fromSpec n).hom.app
            (Y.relativeDifferentials k)).val.app (op ⊤)
          (((SheafOfModules.exteriorPower (Spec Γ(Y, V.1)).sheaf n).map
              (relativeDifferentialsRestrictIso k (affOf V).fromSpec).inv).val.app (op ⊤)
            (((SheafOfModules.exteriorPower (Spec Γ(Y, V.1)).sheaf n).map
                (relativeDifferentialsSpecIso k Γ(Y, V.1)).inv).val.app (op ⊤)
              ((tildeExteriorPowerIso n
                  (ModuleCat.of Γ(Y, V.1) Ω[Γ(Y, V.1)⁄k])).hom.val.app (op ⊤)
                (tilde.toOpen
                  ((ModuleCat.of Γ(Y, V.1) Ω[Γ(Y, V.1)⁄k]).exteriorPower n) ⊤ x))))) :=
  let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
  let _ : Algebra k Γ(Y, V.1) := chartBaseAlg Y V.1
  have _ : (affOf V).fromSpec.IsOver (Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.isOver_fromSpec k Y V
  trans5SpecΓIso_hom_apply ((ModuleCat.of Γ(Y, V.1) Ω[Γ(Y, V.1)⁄k]).exteriorPower n)
    (tildeExteriorPowerIso n (ModuleCat.of Γ(Y, V.1) Ω[Γ(Y, V.1)⁄k]))
    ((SheafOfModules.exteriorPower (Spec Γ(Y, V.1)).sheaf n).mapIso
      (relativeDifferentialsSpecIso k Γ(Y, V.1)).symm)
    ((SheafOfModules.exteriorPower (Spec Γ(Y, V.1)).sheaf n).mapIso
      (relativeDifferentialsRestrictIso k (affOf V).fromSpec).symm)
    ((restrictExteriorPowerIso (affOf V).fromSpec n).app (Y.relativeDifferentials k))
    ((Scheme.Modules.restrictFunctor (affOf V).fromSpec).mapIso
      (canonicalObjIsoExteriorPower k Y n).symm)
    (chartCanonicalSectionsIso k Y n V) rfl x

private lemma chartCanonical_step1234 (Y : Scheme.{u}) [Y.Over (Spec (.of k))] (n : ℕ)
    {R : CommRingCat.{u}} [Algebra k R] (f : Spec R ⟶ Y) [IsOpenImmersion f]
    [f.IsOver (Spec (.of k))] (a : Fin n → R) :
    ((restrictExteriorPowerIso f n).hom.app (Y.relativeDifferentials k)).val.app (op ⊤)
      (((SheafOfModules.exteriorPower (Spec R).sheaf n).map
          (relativeDifferentialsRestrictIso k f).inv).val.app (op ⊤)
        (((SheafOfModules.exteriorPower (Spec R).sheaf n).map
            (relativeDifferentialsSpecIso k R).inv).val.app (op ⊤)
          ((tildeExteriorPowerIso n (ModuleCat.of R Ω[R⁄k])).hom.val.app (op ⊤)
            (tilde.toOpen ((ModuleCat.of R Ω[R⁄k]).exteriorPower n) ⊤
              (exteriorPower.ιMulti R n (fun j ↦ KaehlerDifferential.D k R (a j))))))) =
      chartSheafWedge (Y.relativeDifferentials k) n (f ''ᵁ ⊤)
        (fun j ↦ (Y.universalDerivation k).d
          ((f.appIso ⊤).inv (algebraMap R Γ(Spec R, ⊤) (a j)))) := by
  have h1 := tildeExteriorPowerIso_hom_toOpen_mk n (ModuleCat.of R Ω[R⁄k]) ⊤
    (fun j ↦ KaehlerDifferential.D k R (a j))
  have h2 := SheafOfModules.exteriorPower_map_val_app_mk n
    (relativeDifferentialsSpecIso k R).inv (op ⊤)
    (fun j ↦ tilde.toOpen (ModuleCat.of R Ω[R⁄k]) ⊤ (KaehlerDifferential.D k R (a j)))
  rw [show (fun j ↦ (relativeDifferentialsSpecIso k R).inv.val.app (op ⊤)
      (tilde.toOpen (ModuleCat.of R Ω[R⁄k]) ⊤ (KaehlerDifferential.D k R (a j)))) =
      (fun j ↦ ((Spec R).universalDerivation k).d (algebraMap R Γ(Spec R, ⊤) (a j))) from
    funext fun j ↦ relativeDifferentialsSpecIso_inv_app_toOpen k R ⊤ (a j)] at h2
  have h3 := SheafOfModules.exteriorPower_map_val_app_mk n
    (relativeDifferentialsRestrictIso k f).inv (op ⊤)
    (fun j ↦ ((Spec R).universalDerivation k).d (algebraMap R Γ(Spec R, ⊤) (a j)))
  rw [show (fun j ↦ (relativeDifferentialsRestrictIso k f).inv.val.app (op ⊤)
      (((Spec R).universalDerivation k).d (algebraMap R Γ(Spec R, ⊤) (a j)))) =
      (fun j ↦ (Y.universalDerivation k).d ((f.appIso ⊤).inv
        (algebraMap R Γ(Spec R, ⊤) (a j)))) from
    funext fun j ↦ relativeDifferentialsRestrictIso_inv_app_d k f ⊤ _] at h3
  have h4 := (congrArg (fun g ↦ g.val.app (op ⊤)
      (chartSheafWedge ((Y.relativeDifferentials k).restrict f) n ⊤
        (fun j ↦ (Y.universalDerivation k).d ((f.appIso ⊤).inv
          (algebraMap R Γ(Spec R, ⊤) (a j))))))
    (restrictExteriorPowerIso_hom_app f n (Y.relativeDifferentials k))).trans
    (_root_.SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
      (S := (Spec R).sheaf) (R := Y.sheaf)
      (Scheme.Modules.restrictRingCatSheafHom f) n (Y.relativeDifferentials k) (op ⊤) _)
  have h12 := (congrArg (((SheafOfModules.exteriorPower (Spec R).sheaf n).map
      (relativeDifferentialsSpecIso k R).inv).val.app (op ⊤)) h1).trans h2
  have h123 := (congrArg (((SheafOfModules.exteriorPower (Spec R).sheaf n).map
      (relativeDifferentialsRestrictIso k f).inv).val.app (op ⊤)) h12).trans h3
  exact (congrArg (((restrictExteriorPowerIso f n).hom.app
      (Y.relativeDifferentials k)).val.app (op ⊤)) h123).trans h4

private lemma restrictMap_top_eq_fromSpec {Y : Scheme.{u}} {M N : Y.Modules} (f : M ⟶ N)
    (V : Y.affineOpens) (sV : Γ(M, V.1))
    (sImg : Γ(M, (affOf V).fromSpec ''ᵁ ⊤)) (htop : (affOf V).fromSpec ''ᵁ ⊤ = V.1)
    (hres : sImg = M.presheaf.map (homOfLE htop.le).op sV) :
    ((Scheme.Modules.restrictFunctor (affOf V).fromSpec).map f).val.app (op ⊤) sImg =
      N.fromSpecSectionsEquiv (affOf V) (f.app V.1 sV) := by
  rw [Scheme.Modules.fromSpecSectionsEquiv_apply]
  exact (congrArg (f.val.app (op ((affOf V).fromSpec ''ᵁ ⊤))) hres).trans
    (PresheafOfModules.naturality_apply f.val (homOfLE htop.le).op sV)

lemma chartCanonicalSectionsEquiv_ιMulti_D (Y : Scheme.{u}) [Y.Over (Spec (.of k))] (n : ℕ)
    [SmoothOfRelativeDimension n (Y ↘ Spec (.of k))] (V : Y.affineOpens)
    (a : Fin n → Γ(Y, V.1)) :
    let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
    let _ : Algebra k Γ(Y, V.1) :=
      ((Y.baseRingToStructurePresheaf k).app (op V.1)).hom.toAlgebra
    chartCanonicalSectionsEquiv k Y n V
        (exteriorPower.ιMulti Γ(Y, V.1) n (fun j ↦ KaehlerDifferential.D k Γ(Y, V.1) (a j))) =
      (canonicalObjIsoExteriorPower k Y n).inv.app V.1
        (chartSheafWedge (Y.relativeDifferentials k) n V.1
          (fun j ↦ (Y.universalDerivation k).d (a j))) := by
  let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
  let _ : Algebra k Γ(Y, V.1) := chartBaseAlg Y V.1
  have _ : (affOf V).fromSpec.IsOver (Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.isOver_fromSpec k Y V
  apply ((canonicalSheaf k Y).obj.fromSpecSectionsEquiv (affOf V)).injective
  rw [chartCanonicalSectionsEquiv_fromSpec, chartCanonicalSectionsIso_hom_apply,
    chartCanonical_step1234]
  have htop : (affOf V).fromSpec ''ᵁ ⊤ = V.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, (affOf V).opensRange_fromSpec]
  have hda : (fun j ↦ (Y.universalDerivation k).d
      (((affOf V).fromSpec.appIso ⊤).inv
        (algebraMap Γ(Y, V.1) Γ(Spec Γ(Y, V.1), ⊤) (a j)))) =
      (fun j ↦ (Y.universalDerivation k).d (Y.presheaf.map (homOfLE htop.le).op (a j))) :=
    funext fun j ↦ congrArg (Y.universalDerivation k).d <| by
      have h := ConcreteCategory.congr_hom ((affOf V).presheaf_map_fromSpec_appIso_hom ⊤) (a j)
      simp only [ConcreteCategory.comp_apply] at h
      exact (congrArg ((affOf V).fromSpec.appIso ⊤).inv h.symm).trans (Iso.hom_inv_id_apply _ _)
  have hres : chartSheafWedge (Y.relativeDifferentials k) n ((affOf V).fromSpec ''ᵁ ⊤)
      (fun j ↦ (Y.universalDerivation k).d (Y.presheaf.map (homOfLE htop.le).op (a j))) =
      (extPowMod (Y.relativeDifferentials k) n).presheaf.map (homOfLE htop.le).op
        (chartSheafWedge (Y.relativeDifferentials k) n V.1
          (fun j ↦ (Y.universalDerivation k).d (a j))) :=
    ((res_chartSheafWedge (Y.relativeDifferentials k) n (homOfLE htop.le)
        (fun j ↦ (Y.universalDerivation k).d (a j))).trans
      (congrArg (chartSheafWedge (Y.relativeDifferentials k) n ((affOf V).fromSpec ''ᵁ ⊤))
        (funext fun j ↦ ((Y.universalDerivation k).d_map (homOfLE htop.le).op (a j)).symm))).symm
  rw [hda]
  exact restrictMap_top_eq_fromSpec (canonicalObjIsoExteriorPower k Y n).inv V _ _ htop hres

private def linearEquivCompLinearMap {R S M N P : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module S N] [IsScalarTower R S N] [Module S P] [Module R P]
    (hsm : ∀ (r : R) (p : P), r • p = algebraMap R S r • p)
    (f : M →ₗ[R] N) (e : N ≃ₗ[S] P) : M →ₗ[R] P where
  toFun x := e (f x)
  map_add' x y := by rw [f.map_add, e.map_add]
  map_smul' r x := by
    change e (f (r • x)) = r • e (f x)
    rw [hsm, f.map_smul, ← algebraMap_smul S r (f x), e.map_smul]

/-- Restriction of canonical sheaf sections between nested affine opens `V' ≤ V` corresponds to
`exteriorPowerKaehlerMap`. -/
lemma chartCanonicalSectionsEquiv_res (Y : Scheme.{u}) [Y.Over (Spec (.of k))] (n : ℕ)
    [SmoothOfRelativeDimension n (Y ↘ Spec (.of k))] {V V' : Y.affineOpens} (hV'V : V'.1 ≤ V.1)
    (ω : let _ : Algebra k Γ(Y, V.1) :=
        ((Y.baseRingToStructurePresheaf k).app (op V.1)).hom.toAlgebra
      ⋀[Γ(Y, V.1)]^n Ω[Γ(Y, V.1)⁄k]) :
    let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
    let _ : Algebra k Γ(Y, V.1) :=
      ((Y.baseRingToStructurePresheaf k).app (op V.1)).hom.toAlgebra
    let _ : Algebra k Γ(Y, V'.1) :=
      ((Y.baseRingToStructurePresheaf k).app (op V'.1)).hom.toAlgebra
    let _ : Algebra Γ(Y, V.1) Γ(Y, V'.1) :=
      (Y.presheaf.map (homOfLE hV'V).op).hom.toAlgebra
    have _ : IsScalarTower k Γ(Y, V.1) Γ(Y, V'.1) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ baseRingToStructurePresheaf_res hV'V r
    (canonicalSheaf k Y).obj.presheaf.map (homOfLE hV'V).op
        (chartCanonicalSectionsEquiv k Y n V ω) =
      chartCanonicalSectionsEquiv k Y n V'
        (exteriorPowerKaehlerMap (k := k) (B := Γ(Y, V.1)) (B' := Γ(Y, V'.1)) n ω) := by
  let _ := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of k))
  let _ : Algebra k Γ(Y, V.1) := chartBaseAlg Y V.1
  let _ : Algebra k Γ(Y, V'.1) := chartBaseAlg Y V'.1
  let res := Y.presheaf.map (homOfLE hV'V).op
  let _ : Algebra Γ(Y, V.1) Γ(Y, V'.1) := res.hom.toAlgebra
  have _ : IsScalarTower k Γ(Y, V.1) Γ(Y, V'.1) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ baseRingToStructurePresheaf_res hV'V r
  let _ : Module Γ(Y, V.1) Γ((canonicalSheaf k Y).obj, V'.1) :=
    Module.compHom Γ((canonicalSheaf k Y).obj, V'.1) res.hom
  let lhs :
      ⋀[Γ(Y, V.1)]^n Ω[Γ(Y, V.1)⁄k] →ₗ[Γ(Y, V.1)] Γ((canonicalSheaf k Y).obj, V'.1) :=
    { toFun := fun x ↦ (canonicalSheaf k Y).obj.presheaf.map (homOfLE hV'V).op
        (chartCanonicalSectionsEquiv k Y n V x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun r x ↦ by
        rw [map_smul, (canonicalSheaf k Y).obj.map_smul]
        rfl }
  let rhs :
      ⋀[Γ(Y, V.1)]^n Ω[Γ(Y, V.1)⁄k] →ₗ[Γ(Y, V.1)] Γ((canonicalSheaf k Y).obj, V'.1) :=
    linearEquivCompLinearMap (S := Γ(Y, V'.1)) (fun _ _ ↦ rfl)
      (exteriorPowerKaehlerMap (k := k) (B := Γ(Y, V.1)) (B' := Γ(Y, V'.1)) n)
      (chartCanonicalSectionsEquiv k Y n V')
  suffices h : lhs = rhs from congrArg (fun f ↦ f ω) h
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.coe_multilinearMap_injective
  refine multilinearMap_eq_of_eq_on_span
    (S := Set.range (KaehlerDifferential.D k Γ(Y, V.1)))
    (KaehlerDifferential.span_range_derivation k Γ(Y, V.1)) _ _ fun v hv ↦ ?_
  choose a ha using hv
  have hv_eq : v = fun j ↦ KaehlerDifferential.D k Γ(Y, V.1) (a j) :=
    funext fun j ↦ (ha j).symm
  subst hv_eq
  change (canonicalSheaf k Y).obj.presheaf.map (homOfLE hV'V).op
      (chartCanonicalSectionsEquiv k Y n V
        (exteriorPower.ιMulti Γ(Y, V.1) n (fun j ↦ KaehlerDifferential.D k Γ(Y, V.1) (a j)))) =
    chartCanonicalSectionsEquiv k Y n V'
      (exteriorPowerKaehlerMap (k := k) (B := Γ(Y, V.1)) (B' := Γ(Y, V'.1)) n
        (exteriorPower.ιMulti Γ(Y, V.1) n (fun j ↦ KaehlerDifferential.D k Γ(Y, V.1) (a j))))
  rw [chartCanonicalSectionsEquiv_ιMulti_D, exteriorPowerKaehlerMap_ιMulti]
  have hcomp : KaehlerDifferential.map k k Γ(Y, V.1) Γ(Y, V'.1) ∘
      (fun j ↦ KaehlerDifferential.D k Γ(Y, V.1) (a j)) =
      fun j ↦ KaehlerDifferential.D k Γ(Y, V'.1) (res (a j)) := by
    funext j
    exact KaehlerDifferential.map_D k k Γ(Y, V.1) Γ(Y, V'.1) (a j)
  rw [hcomp, chartCanonicalSectionsEquiv_ιMulti_D]
  have hnat := PresheafOfModules.naturality_apply
    (canonicalObjIsoExteriorPower k Y n).inv.val (homOfLE hV'V).op
    (chartSheafWedge (Y.relativeDifferentials k) n V.1
      (fun j ↦ (Y.universalDerivation k).d (a j)))
  have hres :
      (extPowMod (Y.relativeDifferentials k) n).presheaf.map (homOfLE hV'V).op
          (chartSheafWedge (Y.relativeDifferentials k) n V.1
            (fun j ↦ (Y.universalDerivation k).d (a j))) =
        chartSheafWedge (Y.relativeDifferentials k) n V'.1
          (fun j ↦ (Y.universalDerivation k).d (res (a j))) :=
    (res_chartSheafWedge (Y.relativeDifferentials k) n (homOfLE hV'V)
        (fun j ↦ (Y.universalDerivation k).d (a j))).trans
      (congrArg (chartSheafWedge (Y.relativeDifferentials k) n V'.1)
        (funext fun j ↦ ((Y.universalDerivation k).d_map (homOfLE hV'V).op (a j)).symm))
  exact hnat.symm.trans (congrArg ((canonicalObjIsoExteriorPower k Y n).inv.app V'.1) hres)

/-- Base-change morphism on ambient canonical sheaf sections between nested affine opens `V' ≤ V`,
built via `tildeExtBaseChangeMap` and `restrictPullbackNatIso`. -/
def chartCanonicalBaseChangeHom (P : Scheme.{u}) [P.Over (Spec (.of k))] (N : ℕ)
    [SmoothOfRelativeDimension N (P ↘ Spec (.of k))] {V V' : P.affineOpens}
    (hV'V : V'.1 ≤ V.1) :
    let _ : Algebra k Γ(P, V.1) :=
      ((P.baseRingToStructurePresheaf k).app (op V.1)).hom.toAlgebra
    let _ : Algebra k Γ(P, V'.1) :=
      ((P.baseRingToStructurePresheaf k).app (op V'.1)).hom.toAlgebra
    (ModuleCat.extendScalars (P.presheaf.map (homOfLE hV'V).op).hom).obj
        (ModuleCat.of Γ(P, V.1) (⋀[Γ(P, V.1)]^N Ω[Γ(P, V.1)⁄k])) ⟶
      ModuleCat.of Γ(P, V'.1) (⋀[Γ(P, V'.1)]^N Ω[Γ(P, V'.1)⁄k]) :=
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let _ : Algebra k Γ(P, V.1) := chartBaseAlg P V.1
  let _ : Algebra k Γ(P, V'.1) := chartBaseAlg P V'.1
  baseChangeHomNat (P.presheaf.map (homOfLE hV'V).op) (affOf V).fromSpec (affOf V').fromSpec
    (canonicalSheaf k P).obj (chartCanonicalSectionsIso k P N V)
    (chartCanonicalSectionsIso k P N V') (restrictPullbackNatIso hV'V)

lemma chartCanonicalBaseChangeHom_comp (P : Scheme.{u}) [P.Over (Spec (.of k))] (N : ℕ)
    [SmoothOfRelativeDimension N (P ↘ Spec (.of k))] {V V' : P.affineOpens}
    (hV'V : V'.1 ≤ V.1) :
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    let _ : Algebra k Γ(P, V.1) :=
      ((P.baseRingToStructurePresheaf k).app (op V.1)).hom.toAlgebra
    let _ : Algebra k Γ(P, V'.1) :=
      ((P.baseRingToStructurePresheaf k).app (op V'.1)).hom.toAlgebra
    let φ := P.presheaf.map (homOfLE hV'V).op
    chartCanonicalBaseChangeHom k P N hV'V ≫ (chartCanonicalSectionsIso k P N V').hom =
      (ModuleCat.extendScalars φ.hom).map (chartCanonicalSectionsIso k P N V).hom ≫
        tildeExtBaseChangeMap φ ((canonicalSheaf k P).obj.restrict (affOf V).fromSpec) ≫
        (moduleSpecΓFunctor (R := Γ(P, V'.1))).map
          ((restrictPullbackNatIso hV'V).hom.app (canonicalSheaf k P).obj) := by
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let _ : Algebra k Γ(P, V.1) := chartBaseAlg P V.1
  let _ : Algebra k Γ(P, V'.1) := chartBaseAlg P V'.1
  have h0 : chartCanonicalBaseChangeHom k P N hV'V =
      baseChangeHomNat (P.presheaf.map (homOfLE hV'V).op) (affOf V).fromSpec (affOf V').fromSpec
        (canonicalSheaf k P).obj (chartCanonicalSectionsIso k P N V)
        (chartCanonicalSectionsIso k P N V') (restrictPullbackNatIso hV'V) := by
    unfold chartCanonicalBaseChangeHom; rfl
  exact baseChangeHomNat_comp (P.presheaf.map (homOfLE hV'V).op) (affOf V).fromSpec
    (affOf V').fromSpec (canonicalSheaf k P).obj (chartCanonicalSectionsIso k P N V)
    (chartCanonicalSectionsIso k P N V') (restrictPullbackNatIso hV'V)
    (chartCanonicalBaseChangeHom k P N hV'V) h0

end CanonicalChart

end AlgebraicGeometry.SerreDualityProof

end
