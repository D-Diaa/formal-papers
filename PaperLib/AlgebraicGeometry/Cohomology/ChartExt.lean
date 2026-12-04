module

public import PaperLib.AlgebraicGeometry.Cohomology.ChartBase
public import PaperLib.AlgebraicGeometry.Cohomology.LocalRegularCover
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# Chart-Level `Ext` Isomorphisms for Smooth Closed Immersions

For a closed immersion `i : X ⟶ P` between smooth `k`-schemes of relative dimensions `d` and `N`
and a `RegularChart` `C` of codimension `c = N - d` on an affine open `V ⊆ P`, this module builds:

1. `chartPushforwardBaseChangeIso_hom_one_tmul`, `chartPushforwardStructureIso_pullback`, and
   `chartCanonicalBaseChangeHom_one_tmul_ιMulti`: base-change formulas on sections and structure
   isomorphisms between nested affine opens `V' ≤ V`.
2. `regularChart_ext_subsingleton`, `regularChartExtEquiv`, `regularChartExtEquiv_indep`,
   `regularChartExtEquiv_smul`, and `regularChartExtEquiv_basicOpen`: vanishing in degrees
   `r ≠ c`, the canonical isomorphism
   `Γ(ω_X, i⁻¹V) ≃+ Ext^c_{Spec Γ(P, V)}((i_* 𝒪_X)|_V, ω_P|_V)`,
   independence of the regular sequence, `Γ(X, i⁻¹V)`-linearity, and basic-open compatibility.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits Opposite
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct ChangeOfRings AlgebraicGeometry.SerreDualityProof

universe u

namespace AlgebraicGeometry.SerreDualityProof

section ChartBaseChange

private abbrev chartBaseAlg {k : Type u} [Field k] (S : Scheme.{u}) [S.Over (Spec (.of k))]
    (U : S.Opens) : Algebra k Γ(S, U) :=
  ((S.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra

private lemma inv_sq_of_pullback_sq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B : C} {X Y Z : D} (str : A ≅ B) (str' : Y ≅ Z) (f : F.obj A ⟶ X) (g : X ⟶ Y)
    (r : F.obj B ⟶ Z) (h : F.map str.hom ≫ r = f ≫ g ≫ str'.hom) :
    F.map str.inv ≫ f ≫ g = r ≫ str'.inv := by
  rw [← cancel_mono str'.hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← h, ← Category.assoc, ← F.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

private lemma comp_apply_of_eq {R : Type u} [CommRing R] {A B C D E : ModuleCat.{u} R}
    {f₁ : A ⟶ B} {f₂ : B ⟶ E} {g₁ : A ⟶ C} {g₂ : C ⟶ D} {g₃ : D ⟶ E}
    (h : f₁ ≫ f₂ = g₁ ≫ g₂ ≫ g₃) (x : A) :
    f₂ (f₁ x) = g₃ (g₂ (g₁ x)) := by
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom h x

private lemma baseChange_one_tmul_of_comp {R S : CommRingCat.{u}} (φ : R ⟶ S)
    {F : (Spec R).Modules} {F' : (Spec S).Modules}
    {A : Type u} [AddCommGroup A] [Module R A]
    {A' : Type u} [AddCommGroup A'] [Module S A']
    (s : ModuleCat.of R A ≅ (moduleSpecΓFunctor (R := R)).obj F)
    (s' : ModuleCat.of S A' ≅ (moduleSpecΓFunctor (R := S)).obj F')
    (r : (Scheme.Modules.pullback (Spec.map φ)).obj F ⟶ F')
    (bc : (ModuleCat.extendScalars φ.hom).obj (ModuleCat.of R A) ⟶ ModuleCat.of S A')
    (hcomp : bc ≫ s'.hom = (ModuleCat.extendScalars φ.hom).map s.hom ≫
      tildeExtBaseChangeMap φ F ≫ (moduleSpecΓFunctor (R := S)).map r)
    (a : A) (x : Γ(F, ⊤)) (y : Γ(F', ⊤)) (a' : A') (hs : s.hom a = x)
    (hr : (moduleSpecΓFunctor (R := S)).map r
      (tildeExtBaseChangeMap φ F ((1 : S) ⊗ₜ[R, φ.hom] x)) = y)
    (hs' : s'.hom a' = y) : bc ((1 : S) ⊗ₜ[R, φ.hom] a) = a' := by
  apply (ConcreteCategory.bijective_of_isIso s'.hom).injective
  have hL0 := comp_apply_of_eq hcomp ((1 : S) ⊗ₜ[R, φ.hom] a)
  have h1 : (ModuleCat.extendScalars φ.hom).map s.hom ((1 : S) ⊗ₜ[R, φ.hom] a) =
      (1 : S) ⊗ₜ[R, φ.hom] x :=
    (ModuleCat.ExtendScalars.map_tmul φ.hom s.hom 1 a).trans
      (congrArg ((1 : S) ⊗ₜ[R, φ.hom] ·) hs)
  exact hL0.trans ((congrArg (fun z ↦ (moduleSpecΓFunctor (R := S)).map r
    (tildeExtBaseChangeMap φ F z)) h1).trans (hr.trans hs'.symm))

variable {X P : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i]

lemma chartPushforwardBaseChangeIso_hom_one_tmul {V V' : P.affineOpens} (hV'V : V'.1 ≤ V.1)
    (b : Γ(X, i ⁻¹ᵁ V.1)) :
    let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
    let _ : Algebra Γ(P, V'.1) Γ(X, i ⁻¹ᵁ V'.1) := (i.app V'.1).hom.toAlgebra
    (chartPushforwardBaseChangeIso i hV'V).hom
        ((1 : Γ(P, V'.1)) ⊗ₜ[Γ(P, V.1), (P.presheaf.map (homOfLE hV'V).op).hom] b) =
      X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono i hV'V)).op b := by
  let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
  let _ : Algebra Γ(P, V'.1) Γ(X, i ⁻¹ᵁ V'.1) := (i.app V'.1).hom.toAlgebra
  let φ := P.presheaf.map (homOfLE hV'V).op
  let M := (Scheme.Modules.pushforward i).obj (structureModule X)
  exact baseChange_one_tmul_of_comp φ (chartPushforwardSectionsIso i V)
    (chartPushforwardSectionsIso i V') ((restrictPullbackNatIso hV'V).hom.app M)
    (chartPushforwardBaseChangeIso i hV'V).hom (chartPushforwardBaseChangeIso_hom_comp i hV'V)
    b _ _ _ (chartPushforwardSectionsIso_hom_apply i V b)
    (tildeExtBaseChangeMap_restrict_one_tmul hV'V M b)
    (chartPushforwardSectionsIso_hom_apply i V'
      (X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono i hV'V)).op b))

private lemma chartPushforwardStructureIso_pullback_aux {R S : CommRingCat.{u}} (φ : R ⟶ S)
    {M : ModuleCat.{u} R} {M' : ModuleCat.{u} S}
    {F : (Spec R).Modules} {F' : (Spec S).Modules}
    (s : M ≅ (moduleSpecΓFunctor (R := R)).obj F)
    (s' : M' ≅ (moduleSpecΓFunctor (R := S)).obj F')
    (r : (Scheme.Modules.pullback (Spec.map φ)).obj F ⟶ F')
    (str : (tilde.functor R).obj M ≅ F) (str' : (tilde.functor S).obj M' ≅ F')
    (bc : (ModuleCat.extendScalars φ.hom).obj M ≅ M')
    (hstr : str.hom = (tilde.functor R).map s.hom ≫ fromTildeΓHom F)
    (hstr' : str'.hom = (tilde.functor S).map s'.hom ≫ fromTildeΓHom F')
    (hbc : bc.hom ≫ s'.hom = (ModuleCat.extendScalars φ.hom).map s.hom ≫
      tildeExtBaseChangeMap φ F ≫ (moduleSpecΓFunctor (R := S)).map r) :
    (Scheme.Modules.pullback (Spec.map φ)).map str.hom ≫ r =
      (tildeFunctorCompPullbackIso φ).hom.app M ≫
        (tilde.functor S).map bc.hom ≫ str'.hom := by
  have hcancel :
      (tilde.functor S).map bc.hom ≫ str'.hom =
        (tilde.functor S).map ((ModuleCat.extendScalars φ.hom).map s.hom) ≫
          (tildeFunctorCompPullbackIso φ).inv.app ((moduleSpecΓFunctor (R := R)).obj F) ≫
          (Scheme.Modules.pullback (Spec.map φ)).map (fromTildeΓHom F) ≫ r := by
    rw [hstr', ← Category.assoc, ← Functor.map_comp, hbc, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc]
    have hnat : (tilde.functor S).map ((moduleSpecΓFunctor (R := S)).map r) ≫
        fromTildeΓHom F' =
        fromTildeΓHom ((Scheme.Modules.pullback (Spec.map φ)).obj F) ≫ r :=
      (Scheme.Modules.fromTildeΓNatTrans (R := S)).naturality r
    rw [hnat, ← Category.assoc _ (fromTildeΓHom _), tildeExtBaseChangeMap_adjunct φ F,
      Category.assoc]
  rw [hcancel]
  have hnatT :
      (tildeFunctorCompPullbackIso φ).hom.app M ≫
        (tilde.functor S).map ((ModuleCat.extendScalars φ.hom).map s.hom) =
      (Scheme.Modules.pullback (Spec.map φ)).map ((tilde.functor R).map s.hom) ≫
        (tildeFunctorCompPullbackIso φ).hom.app ((moduleSpecΓFunctor (R := R)).obj F) := by
    simpa using ((tildeFunctorCompPullbackIso φ).hom.naturality s.hom).symm
  rw [← Category.assoc _ ((tilde.functor S).map _), hnatT, Category.assoc,
    Iso.hom_inv_id_app_assoc, hstr, Functor.map_comp, Category.assoc]

lemma chartPushforwardStructureIso_pullback {V V' : P.affineOpens} (hV'V : V'.1 ≤ V.1) :
    let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
    let _ : Algebra Γ(P, V'.1) Γ(X, i ⁻¹ᵁ V'.1) := (i.app V'.1).hom.toAlgebra
    let φ := P.presheaf.map (homOfLE hV'V).op
    (Scheme.Modules.pullback (Spec.map φ)).map (chartPushforwardStructureIso i V).hom ≫
        (restrictPullbackNatIso hV'V).hom.app
          ((Scheme.Modules.pushforward i).obj (structureModule X)) =
      (tildeFunctorCompPullbackIso φ).hom.app (ModuleCat.of Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1)) ≫
        (tilde.functor Γ(P, V'.1)).map (chartPushforwardBaseChangeIso i hV'V).hom ≫
        (chartPushforwardStructureIso i V').hom := by
  let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
  let _ : Algebra Γ(P, V'.1) Γ(X, i ⁻¹ᵁ V'.1) := (i.app V'.1).hom.toAlgebra
  let φ := P.presheaf.map (homOfLE hV'V).op
  let M := (Scheme.Modules.pushforward i).obj (structureModule X)
  exact chartPushforwardStructureIso_pullback_aux φ
    (chartPushforwardSectionsIso i V) (chartPushforwardSectionsIso i V')
    ((restrictPullbackNatIso hV'V).hom.app M)
    (chartPushforwardStructureIso i V) (chartPushforwardStructureIso i V')
    (chartPushforwardBaseChangeIso i hV'V)
    (chartPushforwardStructureIso_hom_eq i V) (chartPushforwardStructureIso_hom_eq i V')
    (chartPushforwardBaseChangeIso_hom_comp i hV'V)

lemma chartCanonicalBaseChangeHom_one_tmul_ιMulti (k : Type u) [Field k]
    (P : Scheme.{u}) [P.Over (Spec (.of k))]
    (N : ℕ) [SmoothOfRelativeDimension N (P ↘ Spec (.of k))] {V V' : P.affineOpens}
    (hV'V : V'.1 ≤ V.1)
    (v : let _ : Algebra k Γ(P, V.1) :=
        ((P.baseRingToStructurePresheaf k).app (op V.1)).hom.toAlgebra
      Fin N → Ω[Γ(P, V.1)⁄k]) :
    let _ : Algebra k Γ(P, V.1) :=
      ((P.baseRingToStructurePresheaf k).app (op V.1)).hom.toAlgebra
    let _ : Algebra k Γ(P, V'.1) :=
      ((P.baseRingToStructurePresheaf k).app (op V'.1)).hom.toAlgebra
    let _ : Algebra Γ(P, V.1) Γ(P, V'.1) :=
      (P.presheaf.map (homOfLE hV'V).op).hom.toAlgebra
    have _ : IsScalarTower k Γ(P, V.1) Γ(P, V'.1) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ baseRingToStructurePresheaf_res hV'V r
    chartCanonicalBaseChangeHom k P N hV'V
        ((1 : Γ(P, V'.1)) ⊗ₜ[Γ(P, V.1), (P.presheaf.map (homOfLE hV'V).op).hom]
          exteriorPower.ιMulti Γ(P, V.1) N v) =
      exteriorPower.ιMulti Γ(P, V'.1) N
        (KaehlerDifferential.map k k Γ(P, V.1) Γ(P, V'.1) ∘ v) := by
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let _ : Algebra k Γ(P, V.1) := chartBaseAlg P V.1
  let _ : Algebra k Γ(P, V'.1) := chartBaseAlg P V'.1
  let φ := P.presheaf.map (homOfLE hV'V).op
  let _ : Algebra Γ(P, V.1) Γ(P, V'.1) := φ.hom.toAlgebra
  have _ : IsScalarTower k Γ(P, V.1) Γ(P, V'.1) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ baseRingToStructurePresheaf_res hV'V r
  let ω := exteriorPower.ιMulti Γ(P, V.1) N v
  have hs' : (chartCanonicalSectionsIso k P N V').hom
      (exteriorPower.ιMulti Γ(P, V'.1) N
        (KaehlerDifferential.map k k Γ(P, V.1) Γ(P, V'.1) ∘ v)) =
      (canonicalSheaf k P).obj.fromSpecSectionsEquiv (affOf V')
        ((canonicalSheaf k P).obj.presheaf.map (homOfLE hV'V).op
          (chartCanonicalSectionsEquiv k P N V ω)) :=
    ((congrArg ((canonicalSheaf k P).obj.fromSpecSectionsEquiv (affOf V'))
        (chartCanonicalSectionsEquiv_res k P N hV'V ω)).trans
      ((chartCanonicalSectionsEquiv_fromSpec k P N V' _).trans
        (congrArg (chartCanonicalSectionsIso k P N V').hom
          (exteriorPowerKaehlerMap_ιMulti (k := k) (B := Γ(P, V.1))
            (B' := Γ(P, V'.1)) N v)))).symm
  exact baseChange_one_tmul_of_comp φ (chartCanonicalSectionsIso k P N V)
    (chartCanonicalSectionsIso k P N V')
    ((restrictPullbackNatIso hV'V).hom.app (canonicalSheaf k P).obj)
    (chartCanonicalBaseChangeHom k P N hV'V) (chartCanonicalBaseChangeHom_comp k P N hV'V)
    ω _ _ _ (chartCanonicalSectionsEquiv_fromSpec k P N V ω).symm
    (tildeExtBaseChangeMap_restrict_one_tmul hV'V (canonicalSheaf k P).obj
      (chartCanonicalSectionsEquiv k P N V ω)) hs'

end ChartBaseChange

private lemma conormalExtEquiv_baseChange_trans {k A B A' B' : Type u}
    [CommRing k] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra k A'] [Algebra k B'] [Algebra A' B'] [IsScalarTower k A' B']
    [Algebra A A'] [Algebra B B'] [Algebra A B'] [IsScalarTower k A A'] [IsScalarTower k B B']
    [IsScalarTower A A' B'] [IsScalarTower A B B']
    [Algebra.FormallySmooth k B] [Algebra.FormallySmooth k B']
    (hflat : (algebraMap A A').Flat) {c d N : ℕ} (hcd : c + d = N)
    (f : Fin c → A) (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hsurj : Function.Surjective (algebraMap A B))
    (hI : Ideal.span (Set.range f) = RingHom.ker (algebraMap A B))
    (bΩB : Module.Basis (Fin d) B Ω[B⁄k]) (f' : Fin c → A')
    (hf'eq : f' = algebraMap A A' ∘ f)
    (hf' : RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn f'))
    (hsurj' : Function.Surjective (algebraMap A' B'))
    (hI' : Ideal.span (Set.range f') = RingHom.ker (algebraMap A' B'))
    (bΩB' : Module.Basis (Fin d) B' Ω[B'⁄k])
    (eB : (ModuleCat.extendScalars (algebraMap A A')).obj (ModuleCat.of A B) ≅ ModuleCat.of A' B')
    (heB : ∀ b : B, eB.hom ((1 : A') ⊗ₜ[A, algebraMap A A'] b) = algebraMap B B' b)
    (ψΩ : (ModuleCat.extendScalars (algebraMap A A')).obj
        (ModuleCat.of A (⋀[A]^N Ω[A⁄k])) ⟶ ModuleCat.of A' (⋀[A']^N Ω[A'⁄k]))
    (hψΩ : ∀ v : Fin N → Ω[A⁄k],
      ψΩ ((1 : A') ⊗ₜ[A, algebraMap A A'] exteriorPower.ιMulti A N v) =
        exteriorPower.ιMulti A' N (KaehlerDifferential.map k k A A' ∘ v))
    (ω : ⋀[B]^d Ω[B⁄k]) (ω' : ⋀[B']^d Ω[B'⁄k])
    (hω' : ω' = exteriorPowerKaehlerMap (k := k) (B := B) (B' := B') d ω) :
    let _ : PreservesFiniteLimits (ModuleCat.extendScalars (algebraMap A A')) :=
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
    ((conormalExtEquiv k A B hcd f hf hsurj hI bΩB ω).mapExactFunctor
        (ModuleCat.extendScalars (algebraMap A A'))).comp (Ext.mk₀ ψΩ) (add_zero c) =
      (Ext.mk₀ eB.hom).comp
        (conormalExtEquiv k A' B' hcd f' hf' hsurj' hI' bΩB' ω') (zero_add c) := by
  subst hf'eq; subst hω'
  exact conormalExtEquiv_baseChange hflat hcd f hf hsurj hI bΩB hf' hsurj' hI' bΩB'
    eB heB ψΩ hψΩ ω

section RegularChartExt

variable {k : Type u} [Field k] {X P : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over P (Spec (.of k))]
  {i : X ⟶ P} [i.IsOver (Spec (.of k))] [IsClosedImmersion i] {c d N : ℕ}
  [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension N (P ↘ Spec (.of k))]

omit [IsClosedImmersion i] in
private lemma chartScalarTower (V : P.affineOpens) :
    let _ : Algebra k Γ(P, V.1) := chartBaseAlg P V.1
    let _ : Algebra k Γ(X, i ⁻¹ᵁ V.1) := chartBaseAlg X (i ⁻¹ᵁ V.1)
    let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
    IsScalarTower k Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) :=
  let _ : Algebra k Γ(P, V.1) := chartBaseAlg P V.1
  let _ : Algebra k Γ(X, i ⁻¹ᵁ V.1) := chartBaseAlg X (i ⁻¹ᵁ V.1)
  let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
  IsScalarTower.of_algebraMap_eq fun r ↦
    (Scheme.Modules.app_baseRingToStructurePresheaf k i V.1 r).symm

omit [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension N (P ↘ Spec (.of k))] in
private lemma chartNoetherianP (C : RegularChart k i c d N) : IsNoetherianRing Γ(P, C.V.1) := by
  let _ : Algebra k Γ(P, C.V.1) := chartBaseAlg P C.V.1
  have _ : Algebra.IsStandardSmoothOfRelativeDimension N k _ := C.hStdP.toAlgebra
  have _ : Algebra.IsStandardSmooth k Γ(P, C.V.1) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth N
  exact Algebra.FiniteType.isNoetherianRing k Γ(P, C.V.1)

omit [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension N (P ↘ Spec (.of k))] in
private lemma chartFiniteB (C : RegularChart k i c d N) :
    let _ : Algebra Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := (i.app C.V.1).hom.toAlgebra
    Module.Finite Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) :=
  let _ : Algebra Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := (i.app C.V.1).hom.toAlgebra
  Module.Finite.of_surjective (Algebra.linearMap Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1))
    (i.app_surjective C.V.1 (affOf C.V))

omit [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] in
/-- On any `RegularChart`, the chart-local `Ext^r` vanishes in every degree `r ≠ c`. -/
theorem regularChart_ext_subsingleton (C : RegularChart k i c d N) {r : ℕ} (hr : r ≠ c) :
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    Subsingleton (Ext.{u}
      (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf C.V).fromSpec)
      ((canonicalSheaf k P).obj.restrict (affOf C.V).fromSpec) r) := by
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let _ : Algebra k Γ(P, C.V.1) := chartBaseAlg P C.V.1
  let _ : Algebra Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := (i.app C.V.1).hom.toAlgebra
  have _ : (Spec Γ(P, C.V.1)).Over (Spec (.of k)) :=
    ⟨(affOf C.V).fromSpec ≫ (P ↘ Spec (.of k))⟩
  have _ : Algebra.IsStandardSmoothOfRelativeDimension N k _ := C.hStdP.toAlgebra
  have _ : IsNoetherianRing Γ(P, C.V.1) := chartNoetherianP C
  have _ : Module.Finite Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := chartFiniteB C
  have _ : ((canonicalSheaf k P).obj.restrict (affOf C.V).fromSpec).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor _ _
  obtain ⟨bΩP⟩ := nonempty_basis_kaehler_of_isStandardSmoothOfRelativeDimension
    (k := k) (B := Γ(P, C.V.1)) N
  have _ : Subsingleton (Ext.{u} (ModuleCat.of Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1))
      (ModuleCat.of Γ(P, C.V.1) (⋀[Γ(P, C.V.1)]^N Ω[Γ(P, C.V.1)⁄k])) r) :=
    subsingleton_ext_of_isWeaklyRegular_ne (i.app_surjective C.V.1 (affOf C.V)) C.f C.hf C.hI
      bΩP.exteriorPowerTopEquiv r hr
  exact (((TauCeti.extAddEquivOfIso (Iso.refl _) (chartCanonicalSectionsIso k P N C.V) r).trans
    (tildeExtAddEquiv k (ModuleCat.of Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1))
      ((canonicalSheaf k P).obj.restrict (affOf C.V).fromSpec) r)).trans
    (TauCeti.extAddEquivOfIso (chartPushforwardStructureIso i C.V) (Iso.refl _) r)).symm.toEquiv
    |>.subsingleton

omit [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension N (P ↘ Spec (.of k))] in
private lemma chartFormallySmoothX (C : RegularChart k i c d N) :
    let _ : Algebra k Γ(X, i ⁻¹ᵁ C.V.1) := chartBaseAlg X (i ⁻¹ᵁ C.V.1)
    Algebra.FormallySmooth k Γ(X, i ⁻¹ᵁ C.V.1) := by
  let _ : Algebra k Γ(X, i ⁻¹ᵁ C.V.1) := chartBaseAlg X (i ⁻¹ᵁ C.V.1)
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d k _ := C.hStdX.toAlgebra
  have _ : Algebra.IsStandardSmooth k Γ(X, i ⁻¹ᵁ C.V.1) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  infer_instance

/-- Canonical top-degree chart isomorphism
`Γ(ω_X, i⁻¹V) ≃+ Ext^c_{Spec Γ(P, V)}((i_* 𝒪_X)|_V, ω_P|_V)` for a `RegularChart`. -/
def regularChartExtEquiv (C : RegularChart k i c d N) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C.V.1) ≃+ Ext.{u}
      (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf C.V).fromSpec)
      ((canonicalSheaf k P).obj.restrict (affOf C.V).fromSpec) c := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let _ : Algebra k Γ(P, C.V.1) := chartBaseAlg P C.V.1
  let _ : Algebra k Γ(X, i ⁻¹ᵁ C.V.1) := chartBaseAlg X (i ⁻¹ᵁ C.V.1)
  let _ : Algebra Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := (i.app C.V.1).hom.toAlgebra
  have _ : IsScalarTower k Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := chartScalarTower (i := i) C.V
  have _ : (Spec Γ(P, C.V.1)).Over (Spec (.of k)) :=
    ⟨(affOf C.V).fromSpec ≫ (P ↘ Spec (.of k))⟩
  have _ : IsNoetherianRing Γ(P, C.V.1) := chartNoetherianP C
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d k _ := C.hStdX.toAlgebra
  have _ : Algebra.FormallySmooth k Γ(X, i ⁻¹ᵁ C.V.1) := chartFormallySmoothX C
  have _ : Module.Finite Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := chartFiniteB C
  have _ : ((canonicalSheaf k P).obj.restrict (affOf C.V).fromSpec).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor _ _
  let bΩX : Module.Basis (Fin d) Γ(X, i ⁻¹ᵁ C.V.1) Ω[Γ(X, i ⁻¹ᵁ C.V.1)⁄k] :=
    (nonempty_basis_kaehler_of_isStandardSmoothOfRelativeDimension
      (k := k) (B := Γ(X, i ⁻¹ᵁ C.V.1)) d).some
  exact (chartCanonicalSectionsEquiv k X d C.U).symm.toAddEquiv.trans <|
    (conormalExtEquiv k Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) C.hcd C.f C.hf
      (i.app_surjective C.V.1 (affOf C.V)) C.hI bΩX).toAddEquiv.trans <|
    (TauCeti.extAddEquivOfIso (Iso.refl _) (chartCanonicalSectionsIso k P N C.V) c).trans <|
    (tildeExtAddEquiv k (ModuleCat.of Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1))
      ((canonicalSheaf k P).obj.restrict (affOf C.V).fromSpec) c).trans <|
    TauCeti.extAddEquivOfIso (chartPushforwardStructureIso i C.V) (Iso.refl _) c

private def extWrap {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} {F G : (Spec R).Modules}
    (f : N ≅ (moduleSpecΓFunctor (R := R)).obj G) (g : tilde M ≅ F) (r : ℕ)
    (α : Ext.{u} M N r) : Ext.{u} F G r :=
  (Ext.mk₀ g.inv).comp
    (tildeExtAddHom M G r (α.comp (Ext.mk₀ f.hom) (add_zero r))) (zero_add r)

private lemma ext_mk₀_comp_left {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]
    {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) {n : ℕ} (e : Ext.{u} D E n) :
    (Ext.mk₀ f).comp ((Ext.mk₀ g).comp e (zero_add n)) (zero_add n) =
      (Ext.mk₀ (f ≫ g)).comp e (zero_add n) := by
  rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n), Ext.mk₀_comp_mk₀]

private lemma extPipeline_apply {R : CommRingCat.{u}}
    {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {M N : ModuleCat.{u} R} {F G : (Spec R).Modules} {r : ℕ}
    (e1 : A ≃+ B) (e2 : B ≃+ Ext.{u} M N r)
    (f : N ≅ (moduleSpecΓFunctor (R := R)).obj G)
    (e4 : Ext.{u} M ((moduleSpecΓFunctor (R := R)).obj G) r ≃+ Ext.{u} (tilde M) G r)
    (h4 : ∀ z, e4 z = tildeExtAddHom M G r z)
    (g : tilde M ≅ F) (x : A) :
    (e1.trans <| e2.trans <|
      (TauCeti.extAddEquivOfIso (Iso.refl M) f r).trans <|
      e4.trans <|
      TauCeti.extAddEquivOfIso g (Iso.refl G) r) x =
      extWrap f g r (e2 (e1 x)) := by
  simp only [AddEquiv.trans_apply, TauCeti.extAddEquivOfIso_apply, Iso.refl_inv, Iso.refl_hom,
    Ext.mk₀_id_comp, Ext.comp_mk₀_id, h4, extWrap]

private lemma regularChartExtEquiv_apply_eq (C : RegularChart k i c d N)
    (bΩX : let _ : Algebra k Γ(X, i ⁻¹ᵁ C.V.1) := chartBaseAlg X (i ⁻¹ᵁ C.V.1)
      Module.Basis (Fin d) Γ(X, i ⁻¹ᵁ C.V.1) Ω[Γ(X, i ⁻¹ᵁ C.V.1)⁄k])
    (ω : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C.V.1)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    let _ : Algebra k Γ(P, C.V.1) := chartBaseAlg P C.V.1
    let _ : Algebra k Γ(X, i ⁻¹ᵁ C.V.1) := chartBaseAlg X (i ⁻¹ᵁ C.V.1)
    let _ : Algebra Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := (i.app C.V.1).hom.toAlgebra
    have _ : IsScalarTower k Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := chartScalarTower (i := i) C.V
    have _ : Algebra.FormallySmooth k Γ(X, i ⁻¹ᵁ C.V.1) := chartFormallySmoothX C
    regularChartExtEquiv C ω =
      extWrap (chartCanonicalSectionsIso k P N C.V) (chartPushforwardStructureIso i C.V) c
        (conormalExtEquiv k Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) C.hcd C.f C.hf
          (i.app_surjective C.V.1 (affOf C.V)) C.hI bΩX
          ((chartCanonicalSectionsEquiv k X d C.U).symm ω)) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let _ : Algebra k Γ(P, C.V.1) := chartBaseAlg P C.V.1
  let _ : Algebra k Γ(X, i ⁻¹ᵁ C.V.1) := chartBaseAlg X (i ⁻¹ᵁ C.V.1)
  let _ : Algebra Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := (i.app C.V.1).hom.toAlgebra
  have _ : IsScalarTower k Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := chartScalarTower (i := i) C.V
  have _ : IsNoetherianRing Γ(P, C.V.1) := chartNoetherianP C
  have _ : Algebra.FormallySmooth k Γ(X, i ⁻¹ᵁ C.V.1) := chartFormallySmoothX C
  have _ : Module.Finite Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := chartFiniteB C
  have _ : ((canonicalSheaf k P).obj.restrict (affOf C.V).fromSpec).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor _ _
  refine (extPipeline_apply _ _ _ _
    (fun z ↦ @tildeExtAddEquiv_apply Γ(P, C.V.1) k _
      ⟨(affOf C.V).fromSpec ≫ (P ↘ Spec (.of k))⟩ _ _ _ _ _ c z) _ ω).trans ?_
  exact congrArg
    (extWrap (chartCanonicalSectionsIso k P N C.V) (chartPushforwardStructureIso i C.V) c)
    (congrArg (fun e ↦ e ((chartCanonicalSectionsEquiv k X d C.U).symm ω))
      (conormalExtEquiv_eq k Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) C.hcd C.f C.f C.hf C.hf
        (i.app_surjective C.V.1 (affOf C.V)) C.hI C.hI _ bΩX))

/-- `regularChartExtEquiv` depends only on the underlying affine open `C.V`, not on the choice of
weakly regular sequence cutting out `X`. -/
theorem regularChartExtEquiv_indep (C₁ C₂ : RegularChart k i c d N) (hV : C₁.V = C₂.V) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    HEq (regularChartExtEquiv C₁) (regularChartExtEquiv C₂) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  cases C₁ with | mk V₁ hStdP₁ hStdX₁ f₁ hf₁ hI₁ hcd₁ =>
  cases C₂ with | mk V₂ hStdP₂ hStdX₂ f₂ hf₂ hI₂ hcd₂ =>
  dsimp only at hV
  subst hV
  let D₁ : RegularChart k i c d N := ⟨V₁, hStdP₁, hStdX₁, f₁, hf₁, hI₁, hcd₁⟩
  let D₂ : RegularChart k i c d N := ⟨V₁, hStdP₂, hStdX₂, f₂, hf₂, hI₂, hcd₂⟩
  refine heq_of_eq (AddEquiv.ext fun ω ↦ ?_)
  let _ : Algebra k Γ(P, V₁.1) := chartBaseAlg P V₁.1
  let _ : Algebra k Γ(X, i ⁻¹ᵁ V₁.1) := chartBaseAlg X (i ⁻¹ᵁ V₁.1)
  let _ : Algebra Γ(P, V₁.1) Γ(X, i ⁻¹ᵁ V₁.1) := (i.app V₁.1).hom.toAlgebra
  have _ : IsScalarTower k Γ(P, V₁.1) Γ(X, i ⁻¹ᵁ V₁.1) := chartScalarTower (i := i) V₁
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d k Γ(X, i ⁻¹ᵁ V₁.1) :=
    hStdX₁.toAlgebra
  have _ : Algebra.FormallySmooth k Γ(X, i ⁻¹ᵁ V₁.1) := chartFormallySmoothX D₁
  obtain ⟨bΩX⟩ := nonempty_basis_kaehler_of_isStandardSmoothOfRelativeDimension
    (k := k) (B := Γ(X, i ⁻¹ᵁ V₁.1)) d
  rw [regularChartExtEquiv_apply_eq D₁ bΩX ω, regularChartExtEquiv_apply_eq D₂ bΩX ω]
  exact congrArg
    (extWrap (chartCanonicalSectionsIso k P N V₁) (chartPushforwardStructureIso i V₁) c)
    (congrArg (fun e ↦ e ((chartCanonicalSectionsEquiv k X d D₁.U).symm ω))
      (conormalExtEquiv_eq k Γ(P, V₁.1) Γ(X, i ⁻¹ᵁ V₁.1) hcd₁ f₁ f₂ hf₁ hf₂
        (i.app_surjective V₁.1 (affOf V₁)) hI₁ hI₂ bΩX bΩX))

private lemma regularChart_smul_step {R : CommRingCat.{u}}
    {M N : ModuleCat.{u} R} {G P' : (Spec R).Modules}
    (f : N ≅ (moduleSpecΓFunctor (R := R)).obj G)
    (g : tilde M ≅ P') (r : ℕ) (a : R) (α : Ext.{u} M N r) :
    extWrap f g r (a • α) =
      (Ext.mk₀ (P'.globalSectionsSmul ((Scheme.ΓSpecIso R).inv a))).comp
        (extWrap f g r α) (zero_add r) := by
  dsimp only [extWrap]
  rw [Ext.smul_comp, tildeExtAddHom_smul_eq, ext_mk₀_comp_left, ext_mk₀_comp_left]
  congr 2
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.globalSectionsSmul_app]
  exact (Scheme.Modules.Hom.app_smul g.inv _ s).symm

/-- `regularChartExtEquiv` is linear for `Γ(P, V)`-scalars acting on `Γ(ω_X, i⁻¹V)`
via `i.app V` and on `Ext^c` via `globalSectionsSmul`. -/
theorem regularChartExtEquiv_smul (C : RegularChart k i c d N) (a : Γ(P, C.V.1))
    (ω : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C.V.1)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    regularChartExtEquiv C ((i.app C.V.1 a) • ω) =
      (Ext.mk₀ ((((Scheme.Modules.pushforward i).obj (structureModule X)).restrict
          (affOf C.V).fromSpec).globalSectionsSmul ((Scheme.ΓSpecIso Γ(P, C.V.1)).inv a))).comp
        (regularChartExtEquiv C ω) (zero_add c) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let _ : Algebra k Γ(P, C.V.1) := chartBaseAlg P C.V.1
  let _ : Algebra k Γ(X, i ⁻¹ᵁ C.V.1) := chartBaseAlg X (i ⁻¹ᵁ C.V.1)
  let _ : Algebra Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := (i.app C.V.1).hom.toAlgebra
  have _ : IsScalarTower k Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := chartScalarTower (i := i) C.V
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d k Γ(X, i ⁻¹ᵁ C.V.1) :=
    C.hStdX.toAlgebra
  have _ : Algebra.FormallySmooth k Γ(X, i ⁻¹ᵁ C.V.1) := chartFormallySmoothX C
  obtain ⟨bΩX⟩ := nonempty_basis_kaehler_of_isStandardSmoothOfRelativeDimension
    (k := k) (B := Γ(X, i ⁻¹ᵁ C.V.1)) d
  rw [regularChartExtEquiv_apply_eq C bΩX ((i.app C.V.1 a) • ω),
    regularChartExtEquiv_apply_eq C bΩX ω]
  let eX :
      ⋀[Γ(X, i ⁻¹ᵁ C.V.1)]^d Ω[Γ(X, i ⁻¹ᵁ C.V.1)⁄k] ≃ₗ[Γ(X, i ⁻¹ᵁ C.V.1)]
        Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C.V.1) := chartCanonicalSectionsEquiv k X d C.U
  have hsmX : eX.symm ((i.app C.V.1 a) • ω) = a • eX.symm ω := by
    refine (eX.symm.map_smul (i.app C.V.1 a) ω).trans ?_
    exact algebraMap_smul (R := Γ(P, C.V.1)) Γ(X, i ⁻¹ᵁ C.V.1) a (eX.symm ω)
  let eC := conormalExtEquiv k Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) C.hcd C.f C.hf
    (i.app_surjective C.V.1 (affOf C.V)) C.hI bΩX
  have hcon : eC (eX.symm ((i.app C.V.1 a) • ω)) = a • eC (eX.symm ω) :=
    (congrArg eC hsmX).trans (eC.map_smul a (eX.symm ω))
  refine (congrArg
    (extWrap (chartCanonicalSectionsIso k P N C.V) (chartPushforwardStructureIso i C.V) c)
    hcon).trans ?_
  exact regularChart_smul_step (chartCanonicalSectionsIso k P N C.V)
    (chartPushforwardStructureIso i C.V) c a (eC (eX.symm ω))

private lemma regularChart_basicOpen_calc {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hflat : φ.hom.Flat) [IsOpenImmersion (Spec.map φ)]
    {M N : ModuleCat.{u} R} {M' N' : ModuleCat.{u} S}
    {F G : (Spec R).Modules} {F' G' : (Spec S).Modules}
    (str : tilde M ≅ F) (str' : tilde M' ≅ F')
    (bc : (ModuleCat.extendScalars φ.hom).obj M ≅ M')
    (can : N ≅ (moduleSpecΓFunctor (R := R)).obj G)
    (can' : N' ≅ (moduleSpecΓFunctor (R := S)).obj G')
    (canBC : (ModuleCat.extendScalars φ.hom).obj N ⟶ N')
    (rF : (Scheme.Modules.pullback (Spec.map φ)).obj F ⟶ F')
    (rG : (Scheme.Modules.pullback (Spec.map φ)).obj G ⟶ G')
    (c : ℕ) (e_alg : Ext.{u} M N c) (e_alg' : Ext.{u} M' N' c)
    (hbc_alg : let _ := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
      (e_alg.mapExactFunctor (ModuleCat.extendScalars φ.hom)).comp (Ext.mk₀ canBC) (add_zero c) =
        (Ext.mk₀ bc.hom).comp e_alg' (zero_add c))
    (hinv_sq : (Scheme.Modules.pullback (Spec.map φ)).map str.inv ≫
        (tildeFunctorCompPullbackIso φ).hom.app M ≫ (tilde.functor S).map bc.hom =
      rF ≫ str'.inv)
    (hω_comp : ((ModuleCat.extendScalars φ.hom).map can.hom ≫ tildeExtBaseChangeMap φ G) ≫
        (moduleSpecΓFunctor (R := S)).map rG = canBC ≫ can'.hom) :
    let _ := (Spec.map φ).preservesLimits_pullback_of_isOpenImmersion
    let _ := PreservesLimits.preservesFiniteLimits (Scheme.Modules.pullback (Spec.map φ))
    ((extWrap can str c e_alg).mapExactFunctor (Scheme.Modules.pullback (Spec.map φ))).comp
        (Ext.mk₀ rG) (add_zero c) =
      (Ext.mk₀ rF).comp (extWrap can' str' c e_alg') (zero_add c) := by
  let _ : PreservesFiniteLimits (ModuleCat.extendScalars φ.hom) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  let _ : PreservesLimits (Scheme.Modules.pullback (Spec.map φ)) :=
    (Spec.map φ).preservesLimits_pullback_of_isOpenImmersion
  let _ : PreservesFiniteLimits (Scheme.Modules.pullback (Spec.map φ)) :=
    PreservesLimits.preservesFiniteLimits _
  let extS := ModuleCat.extendScalars φ.hom
  let pb := Scheme.Modules.pullback (Spec.map φ)
  let α := e_alg.comp (Ext.mk₀ can.hom) (add_zero c)
  let f : pb.obj (tilde M) ⟶ tilde (extS.obj M) := (tildeFunctorCompPullbackIso φ).hom.app M
  have hbc_tilde : (tildeExtAddHom M G c α).mapExactFunctor pb =
      (Ext.mk₀ f).comp (tildeExtAddHom (extS.obj M) (pb.obj G) c
        ((α.mapExactFunctor extS).comp (Ext.mk₀ (tildeExtBaseChangeMap φ G)) (add_zero c)))
        (zero_add c) :=
    tildeExtAddHom_baseChange φ hflat M G c α
  have hinv_sq' : pb.map str.inv ≫ f ≫ tilde.map bc.hom = rF ≫ str'.inv := hinv_sq
  have hs3 :
      ((α.mapExactFunctor extS).comp (Ext.mk₀ (tildeExtBaseChangeMap φ G)) (add_zero c)).comp
          (Ext.mk₀ ((moduleSpecΓFunctor (R := S)).map rG)) (add_zero c) =
        ((Ext.mk₀ bc.hom).comp e_alg' (zero_add c)).comp (Ext.mk₀ can'.hom) (add_zero c) := by
    dsimp only [α]
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc _ _ _ (add_zero c) (add_zero 0) (add_zero c), Ext.mk₀_comp_mk₀,
      Ext.comp_assoc _ _ _ (add_zero c) (add_zero 0) (add_zero c), Ext.mk₀_comp_mk₀,
      ← Category.assoc, hω_comp, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc _ _ _ (add_zero c) (add_zero 0) (add_zero c), hbc_alg]
  dsimp only [extWrap]
  change (((Ext.mk₀ str.inv).comp (tildeExtAddHom M G c α) (zero_add c)).mapExactFunctor pb).comp
      (Ext.mk₀ rG) (add_zero c) =
    (Ext.mk₀ rF).comp ((Ext.mk₀ str'.inv).comp
      (tildeExtAddHom M' G' c (e_alg'.comp (Ext.mk₀ can'.hom) (add_zero c))) (zero_add c))
      (zero_add c)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc _ _ _ (zero_add c) (add_zero c) (zero_add c), hbc_tilde,
    Ext.comp_assoc _ _ _ (zero_add c) (add_zero c) (zero_add c),
    ← tildeExtAddHom_postcomp (extS.obj M) rG c, hs3,
    Ext.comp_assoc _ _ _ (zero_add c) (add_zero c) (zero_add c),
    tildeExtAddHom_precomp bc.hom G' c, ext_mk₀_comp_left, ext_mk₀_comp_left,
    Category.assoc, hinv_sq', ← ext_mk₀_comp_left]

omit [Scheme.Over X (Spec (.of k))] [Scheme.Over P (Spec (.of k))] [i.IsOver (Spec (.of k))]
  [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension N (P ↘ Spec (.of k))] in
private lemma chartPushforwardStructureIso_inv_sq {V V' : P.affineOpens} (hV'V : V'.1 ≤ V.1) :
    let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
    let _ : Algebra Γ(P, V'.1) Γ(X, i ⁻¹ᵁ V'.1) := (i.app V'.1).hom.toAlgebra
    let φ := P.presheaf.map (homOfLE hV'V).op
    (Scheme.Modules.pullback (Spec.map φ)).map (chartPushforwardStructureIso i V).inv ≫
        (tildeFunctorCompPullbackIso φ).hom.app (ModuleCat.of Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1)) ≫
        (tilde.functor Γ(P, V'.1)).map (chartPushforwardBaseChangeIso i hV'V).hom =
      (restrictPullbackNatIso hV'V).hom.app
          ((Scheme.Modules.pushforward i).obj (structureModule X)) ≫
        (chartPushforwardStructureIso i V').inv :=
  let _ : Algebra Γ(P, V.1) Γ(X, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
  let _ : Algebra Γ(P, V'.1) Γ(X, i ⁻¹ᵁ V'.1) := (i.app V'.1).hom.toAlgebra
  inv_sq_of_pullback_sq
    (Scheme.Modules.pullback (Spec.map (P.presheaf.map (homOfLE hV'V).op)))
    (chartPushforwardStructureIso i V) (chartPushforwardStructureIso i V') _ _ _
    (chartPushforwardStructureIso_pullback i hV'V)

private lemma regularChart_hbc_alg (C : RegularChart k i c d N) (g : Γ(P, C.V.1))
    (hflat : (P.presheaf.map (homOfLE (P.basicOpen_le g)).op).hom.Flat)
    (bΩX : let _ : Algebra k Γ(X, i ⁻¹ᵁ C.V.1) := chartBaseAlg X (i ⁻¹ᵁ C.V.1)
      Module.Basis (Fin d) Γ(X, i ⁻¹ᵁ C.V.1) Ω[Γ(X, i ⁻¹ᵁ C.V.1)⁄k])
    (bΩX' : let _ : Algebra k Γ(X, i ⁻¹ᵁ (C.basicOpen g).V.1) :=
        chartBaseAlg X (i ⁻¹ᵁ (C.basicOpen g).V.1)
      Module.Basis (Fin d) Γ(X, i ⁻¹ᵁ (C.basicOpen g).V.1)
        Ω[Γ(X, i ⁻¹ᵁ (C.basicOpen g).V.1)⁄k])
    (ω : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C.V.1)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    let C' := C.basicOpen g
    have hV'V : C'.V.1 ≤ C.V.1 := P.basicOpen_le g
    let φ := P.presheaf.map (homOfLE hV'V).op
    let _ : PreservesFiniteLimits (ModuleCat.extendScalars φ.hom) :=
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
    let _ : Algebra k Γ(P, C.V.1) := chartBaseAlg P C.V.1
    let _ : Algebra k Γ(X, i ⁻¹ᵁ C.V.1) := chartBaseAlg X (i ⁻¹ᵁ C.V.1)
    let _ : Algebra Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := (i.app C.V.1).hom.toAlgebra
    let _ : Algebra k Γ(P, C'.V.1) := chartBaseAlg P C'.V.1
    let _ : Algebra k Γ(X, i ⁻¹ᵁ C'.V.1) := chartBaseAlg X (i ⁻¹ᵁ C'.V.1)
    let _ : Algebra Γ(P, C'.V.1) Γ(X, i ⁻¹ᵁ C'.V.1) := (i.app C'.V.1).hom.toAlgebra
    have _ : IsScalarTower k Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := chartScalarTower (i := i) C.V
    have _ : IsScalarTower k Γ(P, C'.V.1) Γ(X, i ⁻¹ᵁ C'.V.1) :=
      chartScalarTower (i := i) C'.V
    have _ : Algebra.FormallySmooth k Γ(X, i ⁻¹ᵁ C.V.1) := chartFormallySmoothX C
    have _ : Algebra.FormallySmooth k Γ(X, i ⁻¹ᵁ C'.V.1) := chartFormallySmoothX C'
    ((conormalExtEquiv k Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) C.hcd C.f C.hf
        (i.app_surjective C.V.1 (affOf C.V)) C.hI bΩX
        ((chartCanonicalSectionsEquiv k X d C.U).symm ω)).mapExactFunctor
          (ModuleCat.extendScalars φ.hom)).comp
        (Ext.mk₀ (chartCanonicalBaseChangeHom k P N hV'V)) (add_zero c) =
      (Ext.mk₀ (chartPushforwardBaseChangeIso i hV'V).hom).comp
        (conormalExtEquiv k Γ(P, C'.V.1) Γ(X, i ⁻¹ᵁ C'.V.1) C'.hcd C'.f C'.hf
          (i.app_surjective C'.V.1 (affOf C'.V)) C'.hI bΩX'
          ((chartCanonicalSectionsEquiv k X d C'.U).symm
            ((canonicalSheaf k X).obj.presheaf.map
              (homOfLE (Scheme.Hom.preimage_mono i hV'V)).op ω)))
        (zero_add c) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let C' := C.basicOpen g
  have hV'V : C'.V.1 ≤ C.V.1 := P.basicOpen_le g
  have hU'U : i ⁻¹ᵁ C'.V.1 ≤ i ⁻¹ᵁ C.V.1 := Scheme.Hom.preimage_mono i hV'V
  let φ := P.presheaf.map (homOfLE hV'V).op
  let _ : Algebra k Γ(P, C.V.1) := chartBaseAlg P C.V.1
  let _ : Algebra k Γ(X, i ⁻¹ᵁ C.V.1) := chartBaseAlg X (i ⁻¹ᵁ C.V.1)
  let _ : Algebra Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := (i.app C.V.1).hom.toAlgebra
  let _ : Algebra k Γ(P, C'.V.1) := chartBaseAlg P C'.V.1
  let _ : Algebra k Γ(X, i ⁻¹ᵁ C'.V.1) := chartBaseAlg X (i ⁻¹ᵁ C'.V.1)
  let _ : Algebra Γ(P, C'.V.1) Γ(X, i ⁻¹ᵁ C'.V.1) := (i.app C'.V.1).hom.toAlgebra
  let _ : Algebra Γ(P, C.V.1) Γ(P, C'.V.1) := φ.hom.toAlgebra
  let _ : Algebra Γ(X, i ⁻¹ᵁ C.V.1) Γ(X, i ⁻¹ᵁ C'.V.1) :=
    (X.presheaf.map (homOfLE hU'U).op).hom.toAlgebra
  let _ : Algebra Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C'.V.1) :=
    ((X.presheaf.map (homOfLE hU'U).op).hom.comp (i.app C.V.1).hom).toAlgebra
  have _ : IsScalarTower k Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) := chartScalarTower (i := i) C.V
  have _ : IsScalarTower k Γ(P, C'.V.1) Γ(X, i ⁻¹ᵁ C'.V.1) := chartScalarTower (i := i) C'.V
  have _ : IsScalarTower k Γ(P, C.V.1) Γ(P, C'.V.1) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ baseRingToStructurePresheaf_res hV'V r
  have _ : IsScalarTower k Γ(X, i ⁻¹ᵁ C.V.1) Γ(X, i ⁻¹ᵁ C'.V.1) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ baseRingToStructurePresheaf_res hU'U r
  have _ : IsScalarTower Γ(P, C.V.1) Γ(X, i ⁻¹ᵁ C.V.1) Γ(X, i ⁻¹ᵁ C'.V.1) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Γ(P, C.V.1) Γ(P, C'.V.1) Γ(X, i ⁻¹ᵁ C'.V.1) :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      (ConcreteCategory.congr_hom (i.naturality (homOfLE hV'V).op) a).symm
  have _ : Algebra.FormallySmooth k Γ(X, i ⁻¹ᵁ C.V.1) := chartFormallySmoothX C
  have _ : Algebra.FormallySmooth k Γ(X, i ⁻¹ᵁ C'.V.1) := chartFormallySmoothX C'
  let ωK := (chartCanonicalSectionsEquiv k X d C.U).symm ω
  have hωK' : (chartCanonicalSectionsEquiv k X d C'.U).symm
      ((canonicalSheaf k X).obj.presheaf.map (homOfLE hU'U).op ω) =
      exteriorPowerKaehlerMap (k := k) (B := Γ(X, i ⁻¹ᵁ C.V.1))
        (B' := Γ(X, i ⁻¹ᵁ C'.V.1)) d ωK := by
    apply (chartCanonicalSectionsEquiv k X d C'.U).injective
    refine (LinearEquiv.apply_symm_apply _ _).trans <|
      (congrArg ((canonicalSheaf k X).obj.presheaf.map (homOfLE hU'U).op)
        ((chartCanonicalSectionsEquiv k X d C.U).apply_symm_apply ω).symm).trans
        (chartCanonicalSectionsEquiv_res k X d (V := C.U) (V' := C'.U) hU'U ωK)
  exact conormalExtEquiv_baseChange_trans (k := k) (A := Γ(P, C.V.1))
    (B := Γ(X, i ⁻¹ᵁ C.V.1)) (A' := Γ(P, C'.V.1)) (B' := Γ(X, i ⁻¹ᵁ C'.V.1))
    hflat C.hcd C.f C.hf
    (i.app_surjective C.V.1 (affOf C.V)) C.hI bΩX C'.f rfl C'.hf
    (i.app_surjective C'.V.1 (affOf C'.V)) C'.hI bΩX'
    (chartPushforwardBaseChangeIso i hV'V) (chartPushforwardBaseChangeIso_hom_one_tmul i hV'V)
    (chartCanonicalBaseChangeHom k P N hV'V)
    (fun v ↦ chartCanonicalBaseChangeHom_one_tmul_ιMulti k P N hV'V v) ωK _ hωK'

/-- Compatibility of `regularChartExtEquiv` with restriction to any basic open `C.basicOpen g`. -/
theorem regularChartExtEquiv_basicOpen (C : RegularChart k i c d N) (g : Γ(P, C.V.1))
    (ω : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C.V.1)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    let C' := C.basicOpen g
    have hV'V : C'.V.1 ≤ C.V.1 := P.basicOpen_le g
    let φ := P.presheaf.map (homOfLE hV'V).op
    let _ : IsOpenImmersion (Spec.map φ) :=
      (affOf C.V).isOpenImmersion_SpecMap_presheaf_map (affOf C'.V) (homOfLE hV'V).op
    let _ : PreservesLimits (Scheme.Modules.pullback (Spec.map φ)) :=
      (Spec.map φ).preservesLimits_pullback_of_isOpenImmersion
    let _ : PreservesFiniteLimits (Scheme.Modules.pullback (Spec.map φ)) :=
      PreservesLimits.preservesFiniteLimits _
    ((regularChartExtEquiv C ω).mapExactFunctor (Scheme.Modules.pullback (Spec.map φ))).comp
        (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app (canonicalSheaf k P).obj)) (add_zero c) =
      (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app
          ((Scheme.Modules.pushforward i).obj (structureModule X)))).comp
        (regularChartExtEquiv C'
          ((canonicalSheaf k X).obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono i hV'V)).op ω))
        (zero_add c) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let C' := C.basicOpen g
  have hV'V : C'.V.1 ≤ C.V.1 := P.basicOpen_le g
  let φ := P.presheaf.map (homOfLE hV'V).op
  have _ : IsOpenImmersion (Spec.map φ) :=
    (affOf C.V).isOpenImmersion_SpecMap_presheaf_map (affOf C'.V) (homOfLE hV'V).op
  let _ : PreservesLimits (Scheme.Modules.pullback (Spec.map φ)) :=
    (Spec.map φ).preservesLimits_pullback_of_isOpenImmersion
  let _ : PreservesFiniteLimits (Scheme.Modules.pullback (Spec.map φ)) :=
    PreservesLimits.preservesFiniteLimits _
  have hflat : φ.hom.Flat := by
    let _ : Algebra Γ(P, C.V.1) Γ(P, C'.V.1) := φ.hom.toAlgebra
    have _ : IsLocalization.Away g Γ(P, C'.V.1) := (affOf C.V).isLocalization_basicOpen g
    exact IsLocalization.flat Γ(P, C'.V.1) (Submonoid.powers g)
  let _ : Algebra k Γ(P, C.V.1) := chartBaseAlg P C.V.1
  let _ : Algebra k Γ(P, C'.V.1) := chartBaseAlg P C'.V.1
  let _ : Algebra k Γ(X, i ⁻¹ᵁ C.V.1) := chartBaseAlg X (i ⁻¹ᵁ C.V.1)
  let _ : Algebra k Γ(X, i ⁻¹ᵁ C'.V.1) := chartBaseAlg X (i ⁻¹ᵁ C'.V.1)
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d k _ := C.hStdX.toAlgebra
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d k _ := C'.hStdX.toAlgebra
  obtain ⟨bΩX⟩ := nonempty_basis_kaehler_of_isStandardSmoothOfRelativeDimension
    (k := k) (B := Γ(X, i ⁻¹ᵁ C.V.1)) d
  obtain ⟨bΩX'⟩ := nonempty_basis_kaehler_of_isStandardSmoothOfRelativeDimension
    (k := k) (B := Γ(X, i ⁻¹ᵁ C'.V.1)) d
  have hcalc := regularChart_basicOpen_calc φ hflat
    (chartPushforwardStructureIso i C.V) (chartPushforwardStructureIso i C'.V)
    (chartPushforwardBaseChangeIso i hV'V)
    (chartCanonicalSectionsIso k P N C.V) (chartCanonicalSectionsIso k P N C'.V)
    (chartCanonicalBaseChangeHom k P N hV'V)
    ((restrictPullbackNatIso hV'V).hom.app
      ((Scheme.Modules.pushforward i).obj (structureModule X)))
    ((restrictPullbackNatIso hV'V).hom.app (canonicalSheaf k P).obj) c _ _
    (regularChart_hbc_alg C g hflat bΩX bΩX' ω) (chartPushforwardStructureIso_inv_sq hV'V)
    ((Category.assoc _ _ _).trans (chartCanonicalBaseChangeHom_comp k P N hV'V).symm)
  have h1 := regularChartExtEquiv_apply_eq C bΩX ω
  have h2 := regularChartExtEquiv_apply_eq C' bΩX'
    ((canonicalSheaf k X).obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono i hV'V)).op ω)
  exact (congrArg (fun e ↦ (e.mapExactFunctor (Scheme.Modules.pullback (Spec.map φ))).comp
      (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app (canonicalSheaf k P).obj)) (add_zero c))
      h1).trans (hcalc.trans (congrArg (fun e ↦ (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app
      ((Scheme.Modules.pushforward i).obj (structureModule X)))).comp e (zero_add c)) h2.symm))

end RegularChartExt

end AlgebraicGeometry.SerreDualityProof

end
