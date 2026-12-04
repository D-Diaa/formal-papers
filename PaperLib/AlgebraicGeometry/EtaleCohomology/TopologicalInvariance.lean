module

public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge

import TauCeti.RingTheory.Smooth.Lifting

/-!
# Cohomology Functoriality and Topological Invariance of Étale Cohomology

Every scheme morphism $f : X \to Y$ induces the continuous, finite-limit-preserving base-change
functor $f^{-1}_{\text{ét}} : Y_{\text{ét}} \to X_{\text{ét}}$ and exact inverse-image functor
$f^*_{\text{ét}} : \mathbf{Sh}(Y_{\text{ét}}, \mathbf{Ab}) \to
\mathbf{Sh}(X_{\text{ét}}, \mathbf{Ab})$ left adjoint to $f_{*,\text{ét}}$. This module packages
contravariant pullback and covariant Leray edge maps on étale cohomology and proves Grothendieck's
topological invariance theorem across arbitrary thickenings of schemes:

1. **Pullback and Leray edge maps**: `Hom.smallEtaleCohomologyPullback` and
   `Hom.smallEtaleLerayEdge`, with naturality, `ShortExact` preservation, `Sheaf.H.δ`
   compatibility, degree-`0` bijectivity, degree-`1` injectivity, Leray acyclicity, unit
   factorization, and agreement with `f.appTop` on $H^0(-, \mathbb{G}_a)$.
2. **Affine étale lifting and $1$-hypercover density**: affine étale schemes lift along surjective
   ring maps (`Scheme.exists_etale_Spec_lift_of_surjective`), surjective morphisms reflect étale
   covering sieves, and `i.smallEtaleBaseChange` is `1`-hypercover dense for thickenings $i$.
3. **Topological invariance and infinitesimal witness**: along any thickening $i$,
   `Hom.smallEtaleSheafEquiv` is an equivalence of étale topoi and `i.smallEtaleLerayEdge` and
   `i.smallEtaleCohomologyPullback` are bijective in all degrees, specializing to
   `X.nilradical.subschemeι` and `specRatToDualNumber : Spec ℚ ⟶ Spec (DualNumber ℚ)`.

## Main declarations

- `Hom.instFinalSmallEtaleBaseChange`, `Hom.smallEtaleConstantSheafComparison`,
  `Hom.smallEtaleCohomologyPullback`, `Hom.smallEtaleLerayEdge`, `Hom.smallEtaleHigherDirectImage`
- `Hom.smallEtaleCohomologyPullback_naturality`, `Hom.shortExact_map_smallEtalePullback`,
  `Hom.smallEtaleCohomologyPullback_δ`, `Hom.smallEtaleLerayEdge_naturality`,
  `Hom.bijective_smallEtaleLerayEdge_zero`, `Hom.injective_smallEtaleLerayEdge_one`,
  `Hom.bijective_smallEtaleLerayEdge_of_isZero_higherDirectImage`,
  `Hom.smallEtaleLerayEdge_unit_apply`,
  `Hom.smallEtaleStructureSheafPushforwardHom`, `Hom.smallEtaleGaPushforwardHom`,
  `Hom.smallEtaleGaCohomologyMap`, `Hom.smallEtaleGaH0AddEquiv_smallEtaleGaCohomologyMap_zero`
- `Scheme.exists_etale_Spec_lift_of_surjective`, `Hom.exists_smallEtaleBaseChange_covering`,
  `Hom.functorPushforward_smallEtaleBaseChange_mem_iff`, `Hom.instIsCoverDenseSmallEtaleBaseChange`,
  `Hom.instIsDenseSubsiteSmallEtaleBaseChange`, `Hom.instIsOneHypercoverDenseSmallEtaleBaseChange`
- `Hom.instIsEquivalenceSmallEtalePushforward`, `Hom.smallEtaleSheafEquiv`,
  `Hom.instIsEquivalenceSmallEtalePullback`, `Hom.bijective_smallEtaleLerayEdge`,
  `Hom.smallEtaleLerayEdgeAddEquiv`, `Hom.bijective_smallEtaleCohomologyPullback`,
  `Hom.smallEtaleCohomologyPullbackAddEquiv`, `Scheme.nilradicalSmallEtaleSheafEquiv`,
  `Scheme.nilradicalSmallEtaleLerayEdgeAddEquiv`,
  `Scheme.nilradicalSmallEtaleCohomologyPullbackAddEquiv`, `Scheme.specToSpecDualNumber`,
  `Scheme.specRatToDualNumber`, `Scheme.not_isIso_specRatToDualNumber`,
  `Scheme.specDualNumberGaH0AddEquiv`,
  `Scheme.mem_ker_smallEtaleGaCohomologyMap_specToSpecDualNumber_iff`,
  `Scheme.mem_ker_smallEtaleGaCohomologyMap_specRatToDualNumber_iff`,
  `Scheme.exists_ne_zero_mem_ker_smallEtaleGaCohomologyMap_specRatToDualNumber`,
  `Scheme.bijective_smallEtaleCohomologyPullback_specRatToDualNumber`,
  `Scheme.bijective_smallEtaleLerayEdge_specRatToDualNumber`
-/

@[expose] public noncomputable section

open CategoryTheory Abelian Limits MorphismProperty Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry

universe u w u'

namespace AlgebraicGeometry.Scheme

/-! ### 1. Contravariant Pullback and Leray Edge Maps on Étale Cohomology -/

private lemma equiv₀_isTerminal_map {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    (F : Sheaf J AddCommGrpCat.{u}) {T₁ T₂ : C} (hT₁ : IsTerminal T₁) (hT₂ : IsTerminal T₂)
    (m : T₁ ⟶ T₂) (x : F.H 0) :
    F.obj.map m.op (Sheaf.H.equiv₀ F hT₂ x) = Sheaf.H.equiv₀ F hT₁ x := by
  obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  simp only [Sheaf.H.equiv₀, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  have hM : (constantSheafAdj J AddCommGrpCat.{u} hT₂).homAddEquiv _ F g ≫ F.obj.map m.op =
      (constantSheafAdj J AddCommGrpCat.{u} hT₁).homAddEquiv _ F g := by
    let Z₀ := (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
    have hnat := (toSheafify J Z₀ ≫ g.hom).naturality m.op
    change (toSheafify J Z₀ ≫ g.hom).app (op T₂) ≫ F.obj.map m.op =
      (toSheafify J Z₀ ≫ g.hom).app (op T₁)
    have hZ : Z₀.map m.op = 𝟙 _ := rfl
    exact hnat.symm.trans ((congrArg (· ≫ _) hZ).trans (Category.id_comp _))
  exact congr($hM (ULift.up (1 : ℤ)))

private lemma equiv₀_lerayEdge_sheafAdjunctionContinuous
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {D : Type*} [Category* D] {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    (u : C ⥤ D) [u.IsContinuous J K]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).IsRightAdjoint] [u.Final]
    [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{u} J K)]
    {T : C} (hT : IsTerminal T) (huT : IsTerminal (u.obj T))
    (F : Sheaf K AddCommGrpCat.{u})
    (x : ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F).H 0) :
    (Sheaf.H.equiv₀ F huT
      (Sheaf.H.lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K)
        (u.sheafPullbackConstantSheafIso AddCommGrpCat.{u} J K (AddCommGrpCat.of (ULift ℤ))).inv
        F 0 x) : F.obj.obj (op (u.obj T))) =
      Sheaf.H.equiv₀ ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F) hT x := by
  let p := Sheaf.H.pullback (u.sheafPullback AddCommGrpCat.{u} J K)
    (u.sheafPullbackConstantSheafIso AddCommGrpCat.{u} J K (AddCommGrpCat.of (ULift ℤ))).inv
    ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F) 0 x
  have h0 : Sheaf.H.lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K)
      (u.sheafPullbackConstantSheafIso AddCommGrpCat.{u} J K (AddCommGrpCat.of (ULift ℤ))).inv
      F 0 x = Sheaf.H.map ((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).counit.app F) 0 p :=
    Sheaf.H.lerayEdge_apply _ _ x
  have h1 : (((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).counit.app F).hom.app
      (op (u.obj T)))
      (Sheaf.H.equiv₀
        ((u.sheafPullback AddCommGrpCat.{u} J K).obj
          ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F)) huT p) =
      Sheaf.H.equiv₀ F huT
        (Sheaf.H.map ((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).counit.app F) 0 p) :=
    Sheaf.H.equiv₀_naturality huT
      ((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).counit.app F) p
  have h2 := Sheaf.H.equiv₀_pullback_sheafPullback (J := J) (K := K) u hT huT
    ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F) x
  have htri : (((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).unit.app
      ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F)).hom.app (op T) ≫
    (((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).counit.app F).hom.app (op (u.obj T)))) =
      𝟙 _ :=
    congrArg (fun η ↦ η.hom.app (op T))
      ((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).right_triangle_components F)
  have h3 : (((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).counit.app F).hom.app
      (op (u.obj T)))
      ((((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).unit.app
        ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F)).hom.app (op T))
        (Sheaf.H.equiv₀ ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F) hT x)) =
      Sheaf.H.equiv₀ ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F) hT x :=
    congr($htri (Sheaf.H.equiv₀ ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F) hT x))
  exact (congrArg (Sheaf.H.equiv₀ F huT) h0).trans (h1.symm.trans ((congrArg _ h2).trans h3))

private noncomputable def smallEtaleGaH0AddEquiv (S : Scheme.{u}) : S.smallEtaleGa.H 0 ≃+ Γ(S, ⊤) :=
  Sheaf.H.equiv₀ S.smallEtaleGa (Etale.mkIdTerminal S)

namespace Hom

section CohomologyFunctoriality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Because `f.smallEtaleBaseChange : Y.Etale ⥤ X.Etale` is representably flat, it is final. -/
instance instFinalSmallEtaleBaseChange : f.smallEtaleBaseChange.Final :=
  final_of_representablyFlat f.smallEtaleBaseChange

/-- The canonical inverse constant-sheaf comparison `ℤ_{X_ét} ⟶ f^*_ét ℤ_{Y_ét}`. -/
def smallEtaleConstantSheafComparison :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ)) ⟶
      (f.smallEtalePullback AddCommGrpCat.{u}).obj
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ))) :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))).inv

/-- Definitional expansion of `smallEtaleConstantSheafComparison`. -/
theorem smallEtaleConstantSheafComparison_def :
    f.smallEtaleConstantSheafComparison =
      have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
        f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
      (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))).inv := rfl

/-- The constant-sheaf comparison `smallEtaleConstantSheafComparison f` is an isomorphism. -/
instance instIsIsoSmallEtaleConstantSheafComparison :
    IsIso f.smallEtaleConstantSheafComparison := by
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  exact Iso.isIso_inv _

/-- **Contravariant étale cohomology pullback homomorphism**
`f_ét^* : H^n(Y_ét, G) →+ H^n(X_ét, f^*_ét G)` along a morphism of schemes `f : X ⟶ Y`. -/
def smallEtaleCohomologyPullback (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    G.H n →+ ((f.smallEtalePullback AddCommGrpCat.{u}).obj G).H n :=
  Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison G n

/-- Definitional expansion of `smallEtaleCohomologyPullback`. -/
theorem smallEtaleCohomologyPullback_def
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    f.smallEtaleCohomologyPullback G n =
      Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
        f.smallEtaleConstantSheafComparison G n := rfl

/-- Action of `smallEtaleCohomologyPullback` on a cohomology class via `Ext.comp` and
`Ext.mapExactFunctor`. -/
@[simp, grind =] lemma smallEtaleCohomologyPullback_apply
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} {n : ℕ} (x : G.H n) :
    f.smallEtaleCohomologyPullback G n x =
      (Ext.mk₀ f.smallEtaleConstantSheafComparison).comp
        (x.mapExactFunctor (f.smallEtalePullback AddCommGrpCat.{u})) (zero_add n) :=
  Sheaf.H.pullback_apply _ _ x

/-- **Morphism Leray edge homomorphism**
`e_f^n(F) : H^n(Y_ét, f_{*,ét} F) →+ H^n(X_ét, F)` along a morphism of schemes `f : X ⟶ Y`. -/
def smallEtaleLerayEdge (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F).H n →+ F.H n :=
  Sheaf.H.lerayEdge (f.smallEtaleAdjunction AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison F n

/-- Definitional expansion of `smallEtaleLerayEdge`. -/
theorem smallEtaleLerayEdge_def
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    f.smallEtaleLerayEdge F n =
      Sheaf.H.lerayEdge (f.smallEtaleAdjunction AddCommGrpCat.{u})
        f.smallEtaleConstantSheafComparison F n := rfl

/-- Action of `smallEtaleLerayEdge` as cohomology pullback followed by the adjunction counit. -/
@[simp, grind =] lemma smallEtaleLerayEdge_apply
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {n : ℕ}
    (x : ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F).H n) :
    f.smallEtaleLerayEdge F n x =
      Sheaf.H.map ((f.smallEtaleAdjunction AddCommGrpCat.{u}).counit.app F) n
        (f.smallEtaleCohomologyPullback
          ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F) n x) :=
  Sheaf.H.lerayEdge_apply _ _ x

/-- The `q`-th étale higher direct image functor `R^q f_{*,ét}` along `f : X ⟶ Y`. -/
def smallEtaleHigherDirectImage (q : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤ Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  f.smallEtaleBaseChange.sheafHigherDirectImage AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology q

/-- Definitional expansion of `smallEtaleHigherDirectImage`. -/
theorem smallEtaleHigherDirectImage_def (q : ℕ) :
    f.smallEtaleHigherDirectImage q =
      f.smallEtaleBaseChange.sheafHigherDirectImage AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology q := rfl

/-- Naturality of `smallEtaleCohomologyPullback` in the coefficient sheaf `G`. -/
theorem smallEtaleCohomologyPullback_naturality
    {G₁ G₂ : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (φ : G₁ ⟶ G₂) (n : ℕ) (x : G₁.H n) :
    f.smallEtaleCohomologyPullback G₂ n (Sheaf.H.map φ n x) =
      Sheaf.H.map ((f.smallEtalePullback AddCommGrpCat.{u}).map φ) n
        (f.smallEtaleCohomologyPullback G₁ n x) :=
  Sheaf.H.pullback_naturality (f.smallEtalePullback AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison φ x

/-- Inverse image `f.smallEtalePullback AddCommGrpCat.{u}` preserves short exact sequences. -/
theorem shortExact_map_smallEtalePullback
    {S : ShortComplex (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact) :
    (S.map (f.smallEtalePullback AddCommGrpCat.{u})).ShortExact :=
  hS.map_of_exact (f.smallEtalePullback AddCommGrpCat.{u})

/-- `smallEtaleCohomologyPullback` commutes with connecting homomorphisms `Sheaf.H.δ`. -/
theorem smallEtaleCohomologyPullback_δ
    {S : ShortComplex (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : S.X₃.H n₀) :
    f.smallEtaleCohomologyPullback S.X₁ n₁ (Sheaf.H.δ hS n₀ n₁ h x) =
      Sheaf.H.δ (f.shortExact_map_smallEtalePullback hS) n₀ n₁ h
        (f.smallEtaleCohomologyPullback S.X₃ n₀ x) :=
  Sheaf.H.pullback_δ (f.smallEtalePullback AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison hS n₀ n₁ h x

/-- Naturality of the morphism Leray edge homomorphism `smallEtaleLerayEdge` in `F`. -/
theorem smallEtaleLerayEdge_naturality
    {F₁ F₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F₁ ⟶ F₂) (n : ℕ)
    (x : ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F₁).H n) :
    f.smallEtaleLerayEdge F₂ n
        (Sheaf.H.map ((f.smallEtalePushforward AddCommGrpCat.{u}).map φ) n x) =
      Sheaf.H.map φ n (f.smallEtaleLerayEdge F₁ n x) :=
  Sheaf.H.lerayEdge_naturality (f.smallEtaleAdjunction AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison φ x

/-- Compatibility of `smallEtaleLerayEdge` with connecting homomorphisms of short exact sequences
whose direct image under `f.smallEtalePushforward AddCommGrpCat.{u}` remains short exact. -/
theorem smallEtaleLerayEdge_δ
    {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact)
    (hS' : (S.map (f.smallEtalePushforward AddCommGrpCat.{u})).ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : ((f.smallEtalePushforward AddCommGrpCat.{u}).obj S.X₃).H n₀) :
    f.smallEtaleLerayEdge S.X₁ n₁ (Sheaf.H.δ hS' n₀ n₁ h x) =
      Sheaf.H.δ hS n₀ n₁ h (f.smallEtaleLerayEdge S.X₃ n₀ x) := by
  have := (f.smallEtaleAdjunction AddCommGrpCat.{u}).right_adjoint_additive
  exact Sheaf.H.lerayEdge_δ (f.smallEtaleAdjunction AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison hS hS' n₀ n₁ h x

/-- In degree `0`, `f.smallEtaleLerayEdge F 0` is bijective for every abelian étale sheaf `F`. -/
theorem bijective_smallEtaleLerayEdge_zero
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective (f.smallEtaleLerayEdge F 0) :=
  Sheaf.H.lerayEdge_zero_bijective (f.smallEtaleAdjunction AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison F

/-- In degree `1`, `f.smallEtaleLerayEdge F 1` is injective for every abelian étale sheaf `F`. -/
theorem injective_smallEtaleLerayEdge_one
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Injective (f.smallEtaleLerayEdge F 1) :=
  Sheaf.H.lerayEdge_one_injective (f.smallEtaleAdjunction AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison F

/-- **Leray acyclicity for étale cohomology along a scheme morphism.** If all positive étale higher
direct images `R^{q+1} f_{*,ét} F` vanish (`q ≥ 0`), then `f.smallEtaleLerayEdge F n` is bijective
in every degree `n : ℕ`. -/
theorem bijective_smallEtaleLerayEdge_of_isZero_higherDirectImage
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (hF : ∀ q, IsZero ((f.smallEtaleHigherDirectImage (q + 1)).obj F)) (n : ℕ) :
    Function.Bijective (f.smallEtaleLerayEdge F n) := by
  have := (f.smallEtaleAdjunction AddCommGrpCat.{u}).right_adjoint_additive
  exact Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived
    (f.smallEtaleAdjunction AddCommGrpCat.{u}) f.smallEtaleConstantSheafComparison
    fun q _ ↦ hF q

/-- **Unit factorization of étale cohomology pullback.** Composing `H^n(η_G)` with
`e_f^n(f^*_ét G)` recovers `f.smallEtaleCohomologyPullback G n`. -/
@[grind =] theorem smallEtaleLerayEdge_unit_apply
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) (x : G.H n) :
    f.smallEtaleLerayEdge ((f.smallEtalePullback AddCommGrpCat.{u}).obj G) n
        (Sheaf.H.map ((f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app G) n x) =
      f.smallEtaleCohomologyPullback G n x := by
  have h1 := f.smallEtaleLerayEdge_apply
    (Sheaf.H.map ((f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app G) n x)
  have h2 := f.smallEtaleCohomologyPullback_naturality
    ((f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app G) n x
  have h3 := Sheaf.H.map_comp_apply
    ((f.smallEtalePullback AddCommGrpCat.{u}).map
      ((f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app G))
    ((f.smallEtaleAdjunction AddCommGrpCat.{u}).counit.app
      ((f.smallEtalePullback AddCommGrpCat.{u}).obj G))
    (f.smallEtaleCohomologyPullback G n x)
  have htri : (f.smallEtalePullback AddCommGrpCat.{u}).map
      ((f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app G) ≫
      (f.smallEtaleAdjunction AddCommGrpCat.{u}).counit.app
        ((f.smallEtalePullback AddCommGrpCat.{u}).obj G) = 𝟙 _ :=
    (f.smallEtaleAdjunction AddCommGrpCat.{u}).left_triangle_components G
  exact h1.trans ((congrArg _ h2).trans (h3.symm.trans (by rw [htri, Sheaf.H.map_id_apply])))

/-- Covariant morphism `𝒪_{Y_ét} ⟶ f_{*,ét} 𝒪_{X_ét}` of small étale structure sheaves. -/
def smallEtaleStructureSheafPushforwardHom :
    Y.smallEtaleStructureSheaf ⟶
      (f.smallEtalePushforward CommRingCat.{u}).obj X.smallEtaleStructureSheaf where
  hom :=
    { app U :=
        ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫
          pullback.fst ((Etale.forget Y).obj U.unop).hom f).appTop
      naturality {U V} φ := by
        let eU := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)
        let eV := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V.unop)
        have hnat : ((Etale.forget X).map (f.smallEtaleBaseChange.map φ.unop)).left ≫ eU.hom =
            eV.hom ≫ ((CategoryTheory.Over.pullback f).map ((Etale.forget Y).map φ.unop)).left :=
          congrArg CommaMorphism.left (f.smallEtaleBaseChangeCompForgetIso.hom.naturality φ.unop)
        have hcomm : ((CategoryTheory.Over.pullback f).map ((Etale.forget Y).map φ.unop)).left ≫
            pullback.fst ((Etale.forget Y).obj U.unop).hom f =
            pullback.fst ((Etale.forget Y).obj V.unop).hom f ≫
              ((Etale.forget Y).map φ.unop).left := by
          dsimp [CategoryTheory.Over.pullback]; exact pullback.lift_fst _ _ _
        have hcomp : ((Etale.forget X).map (f.smallEtaleBaseChange.map φ.unop)).left ≫
            (eU.hom ≫ pullback.fst ((Etale.forget Y).obj U.unop).hom f) =
            (eV.hom ≫ pullback.fst ((Etale.forget Y).obj V.unop).hom f) ≫
            ((Etale.forget Y).map φ.unop).left := by
          rw [← Category.assoc, hnat, Category.assoc, hcomm, ← Category.assoc]
        exact (Scheme.Hom.comp_appTop _ _).symm.trans
          ((congrArg Scheme.Hom.appTop hcomp.symm).trans (Scheme.Hom.comp_appTop _ _)) }

/-- Component of `smallEtaleStructureSheafPushforwardHom` at an étale `Y`-scheme `U`. -/
@[simp, grind =] lemma smallEtaleStructureSheafPushforwardHom_app (U : Y.Etale) :
    f.smallEtaleStructureSheafPushforwardHom.hom.app (op U) =
      ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.fst ((Etale.forget Y).obj U).hom f).appTop := rfl

/-- Covariant morphism `𝔾_{a,Y_ét} ⟶ f_{*,ét} 𝔾_{a,X_ét}` of small étale additive group sheaves. -/
def smallEtaleGaPushforwardHom :
    Y.smallEtaleGa ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj X.smallEtaleGa where
  hom :=
    { app U := AddCommGrpCat.ofHom
        (f.smallEtaleStructureSheafPushforwardHom.hom.app U).hom.toAddMonoidHom
      naturality {U V} φ := by
        ext a
        exact congr($(f.smallEtaleStructureSheafPushforwardHom.hom.naturality φ) a) }

/-- Component of `smallEtaleGaPushforwardHom` at an étale `Y`-scheme `U`. -/
@[simp, grind =] lemma smallEtaleGaPushforwardHom_app (U : Y.Etale) :
    f.smallEtaleGaPushforwardHom.hom.app (op U) = AddCommGrpCat.ofHom
      (((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.fst ((Etale.forget Y).obj U).hom f).appTop.hom.toAddMonoidHom) := rfl

/-- Evaluation of `smallEtaleGaPushforwardHom` on a section over an étale `Y`-scheme `U`. -/
@[grind =] lemma smallEtaleGaPushforwardHom_app_apply (U : Y.Etale) (a : Γ(U.left, ⊤)) :
    f.smallEtaleGaPushforwardHom.hom.app (op U) a =
      ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.fst ((Etale.forget Y).obj U).hom f).appTop a := rfl

/-- Induced contravariant restriction homomorphism `H^n(Y_ét, 𝔾_a) →+ H^n(X_ét, 𝔾_a)`. -/
def smallEtaleGaCohomologyMap (n : ℕ) : Y.smallEtaleGa.H n →+ X.smallEtaleGa.H n :=
  (f.smallEtaleLerayEdge X.smallEtaleGa n).comp (Sheaf.H.map f.smallEtaleGaPushforwardHom n)

/-- Definitional expansion of `smallEtaleGaCohomologyMap`. -/
theorem smallEtaleGaCohomologyMap_def (n : ℕ) :
    f.smallEtaleGaCohomologyMap n =
      (f.smallEtaleLerayEdge X.smallEtaleGa n).comp
        (Sheaf.H.map f.smallEtaleGaPushforwardHom n) := rfl

/-- Action of `smallEtaleGaCohomologyMap` as pushforward on `H^n` followed by the Leray edge
homomorphism. -/
@[simp, grind =] lemma smallEtaleGaCohomologyMap_apply (n : ℕ) (y : Y.smallEtaleGa.H n) :
    f.smallEtaleGaCohomologyMap n y =
      f.smallEtaleLerayEdge X.smallEtaleGa n (Sheaf.H.map f.smallEtaleGaPushforwardHom n y) := rfl

/-- Under `Sheaf.H.equiv₀` at `Etale.mkIdTerminal`, `f.smallEtaleGaCohomologyMap 0` coincides with
`f.appTop`. -/
@[grind =]
theorem smallEtaleGaH0AddEquiv_smallEtaleGaCohomologyMap_zero (y : Y.smallEtaleGa.H 0) :
    Sheaf.H.equiv₀ X.smallEtaleGa (Etale.mkIdTerminal X) (f.smallEtaleGaCohomologyMap 0 y) =
      f.appTop (Sheaf.H.equiv₀ Y.smallEtaleGa (Etale.mkIdTerminal Y) y) := by
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have : PreservesFiniteLimits (f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology) :=
    f.instPreservesFiniteLimitsSmallEtalePullback AddCommGrpCat.{u}
  let TY : Y.Etale := Etale.mk (𝟙 Y)
  let TX : X.Etale := Etale.mk (𝟙 X)
  have hTY : IsTerminal TY := Etale.mkIdTerminal Y
  have hTX : IsTerminal TX := Etale.mkIdTerminal X
  have hfTY : IsTerminal (f.smallEtaleBaseChange.obj TY) := hTY.isTerminalObj f.smallEtaleBaseChange
  let m : TX ⟶ f.smallEtaleBaseChange.obj TY := hfTY.from TX
  let z := Sheaf.H.map f.smallEtaleGaPushforwardHom 0 y
  have hmap := equiv₀_isTerminal_map X.smallEtaleGa hTX hfTY m
    (f.smallEtaleLerayEdge X.smallEtaleGa 0 z)
  have hedge0 : f.smallEtaleLerayEdge X.smallEtaleGa 0 z =
      Sheaf.H.lerayEdge
        (f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology)
        (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))).inv
        X.smallEtaleGa 0 z := by
    rw [smallEtaleLerayEdge_def, f.smallEtaleAdjunction_def AddCommGrpCat.{u},
      smallEtaleConstantSheafComparison_def]
    rfl
  have hedge := (congrArg (Sheaf.H.equiv₀ X.smallEtaleGa hfTY) hedge0).trans
    (equiv₀_lerayEdge_sheafAdjunctionContinuous
      (J := Y.smallEtaleTopology) (K := X.smallEtaleTopology)
      f.smallEtaleBaseChange hTY hfTY X.smallEtaleGa z)
  have hnat_z := Sheaf.H.equiv₀_naturality hTY f.smallEtaleGaPushforwardHom y
  have hstep1 : X.smallEtaleGaH0AddEquiv (f.smallEtaleGaCohomologyMap 0 y) =
      X.smallEtaleGa.obj.map m.op (f.smallEtaleGaPushforwardHom.hom.app (op TY)
        (Sheaf.H.equiv₀ Y.smallEtaleGa hTY y)) :=
    hmap.symm.trans (congrArg (X.smallEtaleGa.obj.map m.op) (hedge.trans hnat_z.symm))
  let eTY : ((Etale.forget X).obj (f.smallEtaleBaseChange.obj TY)).left ≅
      pullback ((Etale.forget Y).obj TY).hom f :=
    Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app TY)
  have hsnd_TY : ((Etale.forget X).obj (f.smallEtaleBaseChange.obj TY)).hom =
      eTY.hom ≫ pullback.snd ((Etale.forget Y).obj TY).hom f :=
    (CategoryTheory.Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app TY)).symm
  have hm_w : ((Etale.forget X).map m).left ≫
      ((Etale.forget X).obj (f.smallEtaleBaseChange.obj TY)).hom =
      ((Etale.forget X).obj TX).hom :=
    CategoryTheory.Over.w ((Etale.forget X).map m)
  have hcomp_f : (((Etale.forget X).map m).left ≫
      (eTY.hom ≫ pullback.fst ((Etale.forget Y).obj TY).hom f)) ≫
        ((Etale.forget Y).obj TY).hom = ((Etale.forget X).obj TX).hom ≫ f := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc eTY.hom, ← hsnd_TY,
      ← Category.assoc, hm_w]
  refine hstep1.trans ?_
  have h1 := congr($(congrArg Scheme.Hom.appTop hcomp_f) (Y.smallEtaleGaH0AddEquiv y))
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h1
  exact h1

end CohomologyFunctoriality

end Hom

/-! ### 2. Affine Lifting of Étale Schemes and `1`-Hypercover Density on Thickenings -/

/-- **Affine lifting of étale schemes along surjective ring homomorphisms.** Given a surjective
morphism `φ : R ⟶ R₀` in `CommRingCat.{u}` and an étale morphism `p₀ : Spec B₀ ⟶ Spec R₀` of
affine schemes, there exist `A : CommRingCat.{u}`, an étale morphism `p : Spec A ⟶ Spec R`, and an
isomorphism `e : Spec B₀ ≅ pullback p (Spec.map φ)` over `Spec R₀`. -/
theorem exists_etale_Spec_lift_of_surjective {R R₀ B₀ : CommRingCat.{u}}
    (φ : R ⟶ R₀) (hφ : Function.Surjective φ)
    (p₀ : Spec B₀ ⟶ Spec R₀) [Etale p₀] :
    ∃ (A : CommRingCat.{u}) (p : Spec A ⟶ Spec R) (_ : Etale p)
      (e : Spec B₀ ≅ pullback p (Spec.map φ)),
      e.hom ≫ pullback.snd p (Spec.map φ) = p₀ := by
  let ψ : R₀ ⟶ B₀ := Spec.preimage p₀
  have hp₀ : Spec.map ψ = p₀ := Spec.map_preimage p₀
  have het_ψ : RingHom.Etale ψ.hom := HasRingHomProperty.Spec_iff.mp (hp₀ ▸ ‹Etale p₀›)
  let _ : Algebra R R₀ := φ.hom.toAlgebra
  let _ : Algebra R₀ B₀ := ψ.hom.toAlgebra
  have : Algebra.Etale R₀ B₀ := RingHom.etale_algebraMap.mp het_ψ
  have hsurj : Function.Surjective (algebraMap R R₀) := hφ
  obtain ⟨A_ty, _, _, het_A, ⟨e_alg⟩⟩ :=
    Algebra.Etale.exists_tensorProduct_algEquiv_of_surjective R R₀ B₀ hsurj
  let A : CommRingCat.{u} := CommRingCat.of A_ty
  let fA : R ⟶ A := CommRingCat.ofHom (algebraMap R A_ty)
  let p : Spec A ⟶ Spec R := Spec.map fA
  have het_p : Etale p :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr het_A)
  let TP : CommRingCat.{u} := CommRingCat.of (TensorProduct R R₀ A_ty)
  have hpush : IsPushout fA φ
      (CommRingCat.ofHom (S := TensorProduct R R₀ A_ty)
        Algebra.TensorProduct.includeRight.toRingHom)
      (CommRingCat.ofHom (S := TensorProduct R R₀ A_ty)
        Algebra.TensorProduct.includeLeftRingHom) :=
    (CommRingCat.isPushout_tensorProduct R R₀ A_ty).flip
  have hpb : IsPullback
      (Spec.map (CommRingCat.ofHom (S := TensorProduct R R₀ A_ty)
        Algebra.TensorProduct.includeRight.toRingHom))
      (Spec.map (CommRingCat.ofHom (S := TensorProduct R R₀ A_ty)
        Algebra.TensorProduct.includeLeftRingHom))
      p (Spec.map φ) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ hpush
  let e_ring : TP ≅ B₀ := e_alg.toRingEquiv.toCommRingCatIso
  let e_spec : Spec B₀ ≅ Spec TP := Scheme.Spec.mapIso e_ring.op
  refine ⟨A, p, het_p, e_spec ≪≫ hpb.isoPullback, ?_⟩
  rw [Iso.trans_hom, Category.assoc, hpb.isoPullback_hom_snd]
  change Spec.map e_ring.hom ≫ Spec.map _ = p₀
  rw [← Spec.map_comp, ← hp₀]
  congr 1; ext x; exact e_alg.commutes x

private lemma exists_etale_lift_affine_chart_aux {X₀ X W₀X : Scheme.{u}} (i : X₀ ⟶ X)
    [IsThickening i] (q₀ : W₀X ⟶ X₀) [Etale q₀]
    (U : X.Opens) (hU : IsAffineOpen U) (V : W₀X.Opens)
    (hV_aff : IsAffineOpen V) (hV : V ≤ q₀ ⁻¹ᵁ (i ⁻¹ᵁ U)) :
    ∃ (Z : X.Etale) (g_hom : ((Etale.forget X₀).obj (i.smallEtaleBaseChange.obj Z)).left ⟶ W₀X),
      g_hom ≫ q₀ = ((Etale.forget X₀).obj (i.smallEtaleBaseChange.obj Z)).hom ∧
      Set.range g_hom = (V : Set W₀X) := by
  have hU₀ : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  let φ : Γ(X, U) ⟶ Γ(X₀, i ⁻¹ᵁ U) := i.app U
  have hφ : Function.Surjective φ := i.app_surjective U hU
  let p₀ : Spec Γ(W₀X, V) ⟶ Spec Γ(X₀, i ⁻¹ᵁ U) :=
    hV_aff.isoSpec.inv ≫ q₀.resLE (i ⁻¹ᵁ U) V hV ≫ hU₀.isoSpec.hom
  have : Etale p₀ :=
    MorphismProperty.comp_mem @Etale _ _ inferInstance
      (MorphismProperty.comp_mem @Etale _ _ inferInstance inferInstance)
  obtain ⟨A, p, het_p, e_lift, he_snd⟩ := exists_etale_Spec_lift_of_surjective φ hφ p₀
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  have het_comp : Etale (p ≫ hU.fromSpec) :=
    MorphismProperty.comp_mem @Etale p hU.fromSpec het_p inferInstance
  let Z : X.Etale := @Etale.mk X _ (p ≫ hU.fromSpec) het_comp
  have hsq_nat : (i ⁻¹ᵁ U).toSpecΓ ≫ Spec.map φ = (i ∣_ U) ≫ U.toSpecΓ :=
    Scheme.Opens.toSpecΓ_naturality i U
  have hpb_fromSpec : IsPullback (Spec.map φ) hU₀.fromSpec hU.fromSpec i :=
    IsPullback.of_iso (isPullback_morphismRestrict i U) hU₀.isoSpec hU.isoSpec
      (Iso.refl X₀) (Iso.refl X) hsq_nat.symm
      ((Category.comp_id _).trans hU₀.isoSpec_hom_fromSpec.symm)
      ((Category.comp_id _).trans hU.isoSpec_hom_fromSpec.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hpb_tot : IsPullback (pullback.fst p (Spec.map φ))
      (pullback.snd p (Spec.map φ) ≫ hU₀.fromSpec) (p ≫ hU.fromSpec) i :=
    (IsPullback.of_hasPullback p (Spec.map φ)).paste_vert hpb_fromSpec
  let ZX₀ : Scheme.{u} := ((Etale.forget X₀).obj (i.smallEtaleBaseChange.obj Z)).left
  let eZ : ZX₀ ≅ pullback (p ≫ hU.fromSpec) i :=
    Comma.leftIso (i.smallEtaleBaseChangeCompForgetIso.app Z)
  have hsnd_Z : ((Etale.forget X₀).obj (i.smallEtaleBaseChange.obj Z)).hom =
      eZ.hom ≫ pullback.snd (p ≫ hU.fromSpec) i :=
    (CategoryTheory.Over.w (i.smallEtaleBaseChangeCompForgetIso.hom.app Z)).symm
  let iso_V : ZX₀ ≅ V.toScheme :=
    eZ ≪≫ hpb_tot.isoPullback.symm ≪≫ e_lift.symm ≪≫ hV_aff.isoSpec.symm
  have hw_V : (iso_V.hom ≫ V.ι) ≫ q₀ =
      ((Etale.forget X₀).obj (i.smallEtaleBaseChange.obj Z)).hom := by
    have h1 : hV_aff.isoSpec.inv ≫ V.ι ≫ q₀ = p₀ ≫ hU₀.fromSpec := by
      dsimp [p₀]
      rw [Category.assoc, Category.assoc, hU₀.isoSpec_hom_fromSpec, Scheme.Hom.resLE_comp_ι]
    have h2 : e_lift.inv ≫ p₀ = pullback.snd p (Spec.map φ) := by rw [Iso.inv_comp_eq, he_snd]
    calc (iso_V.hom ≫ V.ι) ≫ q₀
      _ = eZ.hom ≫ hpb_tot.isoPullback.inv ≫ e_lift.inv ≫ (hV_aff.isoSpec.inv ≫ V.ι ≫ q₀) := by
          simp [iso_V]
      _ = eZ.hom ≫ hpb_tot.isoPullback.inv ≫ (e_lift.inv ≫ p₀) ≫ hU₀.fromSpec := by
          rw [h1, ← Category.assoc e_lift.inv]
      _ = eZ.hom ≫ hpb_tot.isoPullback.inv ≫ (pullback.snd p (Spec.map φ) ≫ hU₀.fromSpec) := by
          rw [h2]
      _ = eZ.hom ≫ pullback.snd (p ≫ hU.fromSpec) i := by rw [hpb_tot.isoPullback_inv_snd]
      _ = ((Etale.forget X₀).obj (i.smallEtaleBaseChange.obj Z)).hom := hsnd_Z.symm
  refine ⟨Z, iso_V.hom ≫ V.ι, hw_V, ?_⟩
  have hsurj : Function.Surjective iso_V.hom := fun v ↦
    ⟨iso_V.inv v, congr($(iso_V.inv_hom_id) v)⟩
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr hsurj, Set.image_univ]
  exact V.range_ι

namespace Hom

/-- Along any surjective morphism of schemes `f : X₀ ⟶ X`, base change `f.smallEtaleBaseChange`
both preserves and reflects covering sieves for the small étale topologies. -/
theorem functorPushforward_smallEtaleBaseChange_mem_iff
    {X₀ X : Scheme.{u}} (f : X₀ ⟶ X) [Surjective f] {U : X.Etale} {S : Sieve U} :
    S.functorPushforward f.smallEtaleBaseChange ∈
      X₀.smallEtaleTopology (f.smallEtaleBaseChange.obj U) ↔
      S ∈ X.smallEtaleTopology U := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ f.coverPreserving_smallEtaleBaseChange_etale.cover_preserve hS⟩
  obtain ⟨α, W, h, rfl⟩ := S.exists_eq_ofArrows
  rw [Sieve.functorPushforward_ofArrows, ofArrows_mem_smallEtaleTopology_iff] at hS
  rw [ofArrows_mem_smallEtaleTopology_iff]
  ext u
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨x₀, hx₀⟩ := f.surjective (U.hom u)
  obtain ⟨y, hy_fst, -⟩ := exists_preimage_of_isPullback
    (IsPullback.of_hasPullback ((Etale.forget X).obj U).hom f) u x₀ hx₀.symm
  let eU : ((Etale.forget X₀).obj (f.smallEtaleBaseChange.obj U)).left ≅
      pullback ((Etale.forget X).obj U).hom f :=
    Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)
  have hy_mem : eU.inv y ∈ (Set.univ : Set (f.smallEtaleBaseChange.obj U).left) := Set.mem_univ _
  rw [← hS] at hy_mem
  obtain ⟨_, ⟨a, rfl⟩, z, hz⟩ := hy_mem
  let eWa : ((Etale.forget X₀).obj (f.smallEtaleBaseChange.obj (W a))).left ≅
      pullback ((Etale.forget X).obj (W a)).hom f :=
    Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (W a))
  have hnat : ((Etale.forget X₀).map (f.smallEtaleBaseChange.map (h a))).left ≫ eU.hom =
      eWa.hom ≫ ((CategoryTheory.Over.pullback f).map ((Etale.forget X).map (h a))).left :=
    congrArg CommaMorphism.left (f.smallEtaleBaseChangeCompForgetIso.hom.naturality (h a))
  have hcomm : ((CategoryTheory.Over.pullback f).map ((Etale.forget X).map (h a))).left ≫
      pullback.fst ((Etale.forget X).obj U).hom f =
      pullback.fst ((Etale.forget X).obj (W a)).hom f ≫ ((Etale.forget X).map (h a)).left := by
    dsimp [CategoryTheory.Over.pullback]; exact pullback.lift_fst _ _ _
  have heval1 : (h a).left (pullback.fst ((Etale.forget X).obj (W a)).hom f (eWa.hom z)) =
      pullback.fst ((Etale.forget X).obj U).hom f
        (((CategoryTheory.Over.pullback f).map ((Etale.forget X).map (h a))).left (eWa.hom z)) := by
    change (pullback.fst ((Etale.forget X).obj (W a)).hom f ≫ ((Etale.forget X).map (h a)).left)
        (eWa.hom z) =
      (((CategoryTheory.Over.pullback f).map ((Etale.forget X).map (h a))).left ≫
        pullback.fst ((Etale.forget X).obj U).hom f) (eWa.hom z)
    rw [hcomm]
  have heval2 :
      (((CategoryTheory.Over.pullback f).map ((Etale.forget X).map (h a))).left) (eWa.hom z) =
      eU.hom ((f.smallEtaleBaseChange.map (h a)).left z) := by
    change (eWa.hom ≫ ((CategoryTheory.Over.pullback f).map ((Etale.forget X).map (h a))).left) z =
      (((Etale.forget X₀).map (f.smallEtaleBaseChange.map (h a))).left ≫ eU.hom) z
    rw [hnat]
  have heval3 : eU.hom ((f.smallEtaleBaseChange.map (h a)).left z) = y := by
    rw [hz]; exact congrArg (fun k ↦ k y) eU.inv_hom_id
  exact ⟨a, pullback.fst ((Etale.forget X).obj (W a)).hom f (eWa.hom z),
    heval1.trans ((congrArg _ (heval2.trans heval3)).trans hy_fst)⟩

section ThickeningSite

variable {X₀ X : Scheme.{u}} (i : X₀ ⟶ X) [IsThickening i]

/-- Every `W₀ : X₀.Etale` admits a `u`-small étale covering family by images of
`i.smallEtaleBaseChange` along a thickening `i : X₀ ⟶ X`. -/
theorem exists_smallEtaleBaseChange_covering (W₀ : X₀.Etale) :
    ∃ (ι : Type u) (Z : ι → X.Etale) (g : ∀ a, i.smallEtaleBaseChange.obj (Z a) ⟶ W₀),
      Sieve.ofArrows _ g ∈ X₀.smallEtaleTopology W₀ := by
  let W₀X : Scheme.{u} := ((Etale.forget X₀).obj W₀).left
  let q₀ : W₀X ⟶ X₀ := ((Etale.forget X₀).obj W₀).hom
  have : Etale q₀ := W₀.prop
  let Idx : Type u :=
    { p : X.affineOpens × W₀X.affineOpens // p.2.1 ≤ q₀ ⁻¹ᵁ (i ⁻¹ᵁ p.1.1) }
  choose Z g_hom hw_V hg_range using fun (p : Idx) ↦
    exists_etale_lift_affine_chart_aux i q₀ p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2
  let g : ∀ a : Idx, i.smallEtaleBaseChange.obj (Z a) ⟶ W₀ := fun a ↦
    (Etale.forget X₀).preimage (CategoryTheory.Over.homMk (g_hom a) (hw_V a))
  refine ⟨Idx, Z, g, ?_⟩
  rw [ofArrows_mem_smallEtaleTopology_iff]
  ext w
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨U, hU_aff, hwU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := i (q₀ w)) (U := ⊤) trivial
  obtain ⟨V, hV_aff, hwV, hV_sub⟩ :=
    exists_isAffineOpen_mem_and_subset (x := w) (U := q₀ ⁻¹ᵁ (i ⁻¹ᵁ U)) hwU
  let idx : Idx := ⟨(⟨U, hU_aff⟩, ⟨V, hV_aff⟩), hV_sub⟩
  have hg_left : ((Etale.forget X₀).map (g idx)).left = g_hom idx :=
    congrArg CommaMorphism.left ((Etale.forget X₀).map_preimage _)
  have hw_range : w ∈ Set.range ((Etale.forget X₀).map (g idx)).left := by
    rw [hg_left, hg_range idx]; exact hwV
  obtain ⟨z, hz⟩ := hw_range
  exact ⟨idx, z, hz⟩

/-- For any thickening `i : X₀ ⟶ X`, `i.smallEtaleBaseChange` is cover-dense. -/
instance instIsCoverDenseSmallEtaleBaseChange :
    i.smallEtaleBaseChange.IsCoverDense X₀.smallEtaleTopology where
  is_cover W₀ := by
    obtain ⟨ι, Z, g, hcov⟩ := i.exists_smallEtaleBaseChange_covering W₀
    refine X₀.smallEtaleTopology.superset_covering ?_ hcov
    rintro Y f ⟨W, a, b, ⟨idx⟩, rfl⟩
    exact ⟨⟨Z idx, a, g idx, rfl⟩⟩

/-- For any thickening `i : X₀ ⟶ X`, `i.smallEtaleBaseChange` exhibits `X.Etale` as a dense
subsite of `X₀.Etale`. -/
instance instIsDenseSubsiteSmallEtaleBaseChange :
    i.smallEtaleBaseChange.IsDenseSubsite X.smallEtaleTopology X₀.smallEtaleTopology where
  functorPushforward_mem_iff := i.functorPushforward_smallEtaleBaseChange_mem_iff

/-- For any thickening `i : X₀ ⟶ X`, `i.smallEtaleBaseChange` satisfies `1`-hypercover density. -/
instance instIsOneHypercoverDenseSmallEtaleBaseChange :
    i.smallEtaleBaseChange.IsOneHypercoverDense.{u}
      X.smallEtaleTopology X₀.smallEtaleTopology :=
  Functor.IsOneHypercoverDense.of_hasPullbacks i.exists_smallEtaleBaseChange_covering

/-! ### 3. Topological Invariance of Étale Sheaves and Étale Cohomology -/

/-- **Topological invariance of étale topoi (direct image).** For any thickening `i : X₀ ⟶ X` and
any category `A` admitting `u`-small limits, `i.smallEtalePushforward A` is an equivalence. -/
instance instIsEquivalenceSmallEtalePushforward (A : Type u') [Category.{w} A]
    [HasLimitsOfSize.{u, u} A] :
    (i.smallEtalePushforward A).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense i.smallEtaleBaseChange
    X.smallEtaleTopology X₀.smallEtaleTopology A

/-- **Equivalence of étale sheaf categories along a thickening.** For any thickening
`i : X₀ ⟶ X` and category `A` with `u`-small limits such that `i.smallEtalePushforward A` is a
right adjoint, `i.smallEtalePullback A` and `i.smallEtalePushforward A` form an equivalence
`Sheaf X.smallEtaleTopology A ≌ Sheaf X₀.smallEtaleTopology A`. -/
def smallEtaleSheafEquiv (A : Type u') [Category.{w} A]
    [HasLimitsOfSize.{u, u} A] [(i.smallEtalePushforward A).IsRightAdjoint] :
    Sheaf X.smallEtaleTopology A ≌ Sheaf X₀.smallEtaleTopology A :=
  have : (i.smallEtalePushforward A).IsEquivalence := inferInstance
  (i.smallEtaleAdjunction A).toEquivalence

/-- Definitional expansion of `smallEtaleSheafEquiv`. -/
theorem smallEtaleSheafEquiv_def (A : Type u') [Category.{w} A]
    [HasLimitsOfSize.{u, u} A] [(i.smallEtalePushforward A).IsRightAdjoint] :
    i.smallEtaleSheafEquiv A =
      have : (i.smallEtalePushforward A).IsEquivalence := inferInstance
      (i.smallEtaleAdjunction A).toEquivalence := rfl

/-- The forward functor of `smallEtaleSheafEquiv` is `smallEtalePullback`. -/
@[simp, grind =] lemma smallEtaleSheafEquiv_functor (A : Type u') [Category.{w} A]
    [HasLimitsOfSize.{u, u} A] [(i.smallEtalePushforward A).IsRightAdjoint] :
    (i.smallEtaleSheafEquiv A).functor = i.smallEtalePullback A := rfl

/-- The inverse functor of `smallEtaleSheafEquiv` is `smallEtalePushforward`. -/
@[simp, grind =] lemma smallEtaleSheafEquiv_inverse (A : Type u') [Category.{w} A]
    [HasLimitsOfSize.{u, u} A] [(i.smallEtalePushforward A).IsRightAdjoint] :
    (i.smallEtaleSheafEquiv A).inverse = i.smallEtalePushforward A := rfl

/-- **Topological invariance of étale topoi (inverse image).** For any thickening `i : X₀ ⟶ X`
and category `A` with `u`-small limits such that `i.smallEtalePushforward A` is a right adjoint,
the inverse-image functor `i.smallEtalePullback A` is an equivalence of categories. -/
instance instIsEquivalenceSmallEtalePullback (A : Type u') [Category.{w} A]
    [HasLimitsOfSize.{u, u} A] [(i.smallEtalePushforward A).IsRightAdjoint] :
    (i.smallEtalePullback A).IsEquivalence :=
  (i.smallEtaleSheafEquiv A).isEquivalence_functor

/-- **Topological invariance of étale cohomology (Leray edge map).** Along any thickening
`i : X₀ ⟶ X`, `i.smallEtaleLerayEdge F n` is bijective for every abelian étale sheaf `F` on `X₀`
and every degree `n : ℕ`. -/
theorem bijective_smallEtaleLerayEdge
    (F : Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective (i.smallEtaleLerayEdge F n) := by
  have : (i.smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction
      (i.smallEtaleSheafEquiv AddCommGrpCat.{u}).symm.toAdjunction
  exact Sheaf.H.lerayEdge_bijective (i.smallEtaleAdjunction AddCommGrpCat.{u})
    i.smallEtaleConstantSheafComparison F n

/-- Bundled additive isomorphism `H^n(X_ét, i_{*,ét} F) ≃+ H^n((X₀)_ét, F)` along a thickening. -/
def smallEtaleLerayEdgeAddEquiv
    (F : Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    ((i.smallEtalePushforward AddCommGrpCat.{u}).obj F).H n ≃+ F.H n :=
  AddEquiv.ofBijective (i.smallEtaleLerayEdge F n) (i.bijective_smallEtaleLerayEdge F n)

/-- Definitional expansion of `smallEtaleLerayEdgeAddEquiv`. -/
theorem smallEtaleLerayEdgeAddEquiv_def
    (F : Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    i.smallEtaleLerayEdgeAddEquiv F n =
      AddEquiv.ofBijective (i.smallEtaleLerayEdge F n) (i.bijective_smallEtaleLerayEdge F n) := rfl

/-- Applying `smallEtaleLerayEdgeAddEquiv` agrees with `smallEtaleLerayEdge`. -/
@[simp, grind =] lemma smallEtaleLerayEdgeAddEquiv_apply
    (F : Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (x : ((i.smallEtalePushforward AddCommGrpCat.{u}).obj F).H n) :
    i.smallEtaleLerayEdgeAddEquiv F n x = i.smallEtaleLerayEdge F n x := rfl

/-- Right inverse identity for `smallEtaleLerayEdge` and `(smallEtaleLerayEdgeAddEquiv).symm`. -/
@[grind =] lemma smallEtaleLerayEdge_symm_apply
    (F : Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) (y : F.H n) :
    i.smallEtaleLerayEdge F n ((i.smallEtaleLerayEdgeAddEquiv F n).symm y) = y :=
  (i.smallEtaleLerayEdgeAddEquiv F n).apply_symm_apply y

/-- **Topological invariance of étale cohomology (pullback map).** Along any thickening
`i : X₀ ⟶ X`, `i.smallEtaleCohomologyPullback G n` is bijective for every abelian étale sheaf `G`
on `X` and every degree `n : ℕ`. -/
theorem bijective_smallEtaleCohomologyPullback
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective (i.smallEtaleCohomologyPullback G n) := by
  let η : G ≅ (i.smallEtalePushforward AddCommGrpCat.{u}).obj
      ((i.smallEtalePullback AddCommGrpCat.{u}).obj G) :=
    (i.smallEtaleSheafEquiv AddCommGrpCat.{u}).unitIso.app G
  have hη_hom : η.hom = (i.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app G := rfl
  have hη_bij : Function.Bijective
      (Sheaf.H.map ((i.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app G) n) := by
    rw [← hη_hom]
    exact ({ toFun := Sheaf.H.map η.hom n
             invFun := Sheaf.H.map η.inv n
             left_inv := fun x ↦ by
               rw [← Sheaf.H.map_comp_apply, η.hom_inv_id, Sheaf.H.map_id_apply]
             right_inv := fun y ↦ by
               rw [← Sheaf.H.map_comp_apply, η.inv_hom_id, Sheaf.H.map_id_apply] } :
      G.H n ≃ _).bijective
  have hcomp : ⇑(i.smallEtaleCohomologyPullback G n) =
      ⇑(i.smallEtaleLerayEdge ((i.smallEtalePullback AddCommGrpCat.{u}).obj G) n) ∘
        ⇑(Sheaf.H.map ((i.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app G) n) :=
    funext fun x ↦ (i.smallEtaleLerayEdge_unit_apply G n x).symm
  rw [hcomp]
  exact (i.bijective_smallEtaleLerayEdge _ n).comp hη_bij

/-- Bundled additive isomorphism `H^n(X_ét, G) ≃+ H^n((X₀)_ét, i^*_ét G)` along a thickening. -/
def smallEtaleCohomologyPullbackAddEquiv
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    G.H n ≃+ ((i.smallEtalePullback AddCommGrpCat.{u}).obj G).H n :=
  AddEquiv.ofBijective (i.smallEtaleCohomologyPullback G n)
    (i.bijective_smallEtaleCohomologyPullback G n)

/-- Definitional expansion of `smallEtaleCohomologyPullbackAddEquiv`. -/
theorem smallEtaleCohomologyPullbackAddEquiv_def
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    i.smallEtaleCohomologyPullbackAddEquiv G n =
      AddEquiv.ofBijective (i.smallEtaleCohomologyPullback G n)
        (i.bijective_smallEtaleCohomologyPullback G n) := rfl

/-- Applying `smallEtaleCohomologyPullbackAddEquiv` agrees with `smallEtaleCohomologyPullback`. -/
@[simp, grind =] lemma smallEtaleCohomologyPullbackAddEquiv_apply
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) (x : G.H n) :
    i.smallEtaleCohomologyPullbackAddEquiv G n x = i.smallEtaleCohomologyPullback G n x := rfl

/-- Right inverse identity for `smallEtaleCohomologyPullback` and
`(smallEtaleCohomologyPullbackAddEquiv).symm`. -/
@[grind =] lemma smallEtaleCohomologyPullback_symm_apply
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (y : ((i.smallEtalePullback AddCommGrpCat.{u}).obj G).H n) :
    i.smallEtaleCohomologyPullback G n
      ((i.smallEtaleCohomologyPullbackAddEquiv G n).symm y) = y :=
  (i.smallEtaleCohomologyPullbackAddEquiv G n).apply_symm_apply y

end ThickeningSite

end Hom

/-! ### 4. Canonical Nilreduction Topological Invariance and Dual-Number Infinitesimal Witness -/

/-- For every scheme `X : Scheme.{u}`, the canonical nilreduction closed immersion
`X.nilradical.subschemeι` is a thickening. -/
instance instIsThickeningNilradicalSubschemeι (X : Scheme.{u}) :
    IsThickening X.nilradical.subschemeι := by
  rw [isThickening_iff_ker_le_nilradical, Scheme.IdealSheafData.ker_subschemeι]

/-- Canonical equivalence of étale sheaf categories between `X` and `X.nilradical.subscheme`. -/
def nilradicalSmallEtaleSheafEquiv (X : Scheme.{u}) (A : Type u') [Category.{w} A]
    [HasLimitsOfSize.{u, u} A] [(X.nilradical.subschemeι.smallEtalePushforward A).IsRightAdjoint] :
    Sheaf X.smallEtaleTopology A ≌ Sheaf X.nilradical.subscheme.smallEtaleTopology A :=
  X.nilradical.subschemeι.smallEtaleSheafEquiv A

/-- Definitional expansion of `nilradicalSmallEtaleSheafEquiv`. -/
theorem nilradicalSmallEtaleSheafEquiv_def (X : Scheme.{u}) (A : Type u') [Category.{w} A]
    [HasLimitsOfSize.{u, u} A] [(X.nilradical.subschemeι.smallEtalePushforward A).IsRightAdjoint] :
    X.nilradicalSmallEtaleSheafEquiv A = X.nilradical.subschemeι.smallEtaleSheafEquiv A := rfl

/-- Canonical Leray edge isomorphism on étale cohomology between `X` and its nilreduction. -/
def nilradicalSmallEtaleLerayEdgeAddEquiv (X : Scheme.{u})
    (F : Sheaf X.nilradical.subscheme.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    ((X.nilradical.subschemeι.smallEtalePushforward AddCommGrpCat.{u}).obj F).H n ≃+ F.H n :=
  X.nilradical.subschemeι.smallEtaleLerayEdgeAddEquiv F n

/-- Definitional expansion of `nilradicalSmallEtaleLerayEdgeAddEquiv`. -/
theorem nilradicalSmallEtaleLerayEdgeAddEquiv_def (X : Scheme.{u})
    (F : Sheaf X.nilradical.subscheme.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    X.nilradicalSmallEtaleLerayEdgeAddEquiv F n =
      X.nilradical.subschemeι.smallEtaleLerayEdgeAddEquiv F n := rfl

/-- Canonical pullback isomorphism on étale cohomology between `X` and its nilreduction. -/
def nilradicalSmallEtaleCohomologyPullbackAddEquiv (X : Scheme.{u})
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    G.H n ≃+ ((X.nilradical.subschemeι.smallEtalePullback AddCommGrpCat.{u}).obj G).H n :=
  X.nilradical.subschemeι.smallEtaleCohomologyPullbackAddEquiv G n

/-- Definitional expansion of `nilradicalSmallEtaleCohomologyPullbackAddEquiv`. -/
theorem nilradicalSmallEtaleCohomologyPullbackAddEquiv_def (X : Scheme.{u})
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    X.nilradicalSmallEtaleCohomologyPullbackAddEquiv G n =
      X.nilradical.subschemeι.smallEtaleCohomologyPullbackAddEquiv G n := rfl

section DualNumberWitness

/-- Augmentation ring homomorphism `DualNumber R ⟶ R` (`a + b ε ↦ a`) in `CommRingCat.{u}`. -/
def dualNumberFstHom (R : Type u) [CommRing R] :
    CommRingCat.of (DualNumber R) ⟶ CommRingCat.of R :=
  CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom

/-- Definitional expansion of `dualNumberFstHom`. -/
theorem dualNumberFstHom_def (R : Type u) [CommRing R] :
    dualNumberFstHom R = CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom := rfl

/-- Evaluation of the augmentation homomorphism `dualNumberFstHom` projects to the `fst`
component. -/
@[simp, grind =] lemma dualNumberFstHom_apply (R : Type u) [CommRing R] (z : DualNumber R) :
    dualNumberFstHom R z = z.fst := rfl

private lemma surjective_dualNumberFstHom (R : Type u) [CommRing R] :
    Function.Surjective (dualNumberFstHom R) :=
  TrivSqZeroExt.fst_surjective

/-- The affine augmentation closed immersion `Spec R ⟶ Spec (DualNumber R)`. -/
def specToSpecDualNumber (R : Type u) [CommRing R] :
    Spec (.of R) ⟶ Spec (.of (DualNumber R)) :=
  Spec.map (dualNumberFstHom R)

/-- Definitional expansion of `specToSpecDualNumber`. -/
theorem specToSpecDualNumber_def (R : Type u) [CommRing R] :
    specToSpecDualNumber R = Spec.map (dualNumberFstHom R) := rfl

/-- For every commutative ring `R`, `specToSpecDualNumber R : Spec R ⟶ Spec (DualNumber R)` is a
first-order thickening (and hence a thickening). -/
instance instIsFirstOrderThickeningSpecToSpecDualNumber (R : Type u) [CommRing R] :
    IsFirstOrderThickening (specToSpecDualNumber R) := by
  rw [specToSpecDualNumber_def,
    IsFirstOrderThickening.SpecMap_iff _ (surjective_dualNumberFstHom R), eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_)
    (fun a b ha hb ↦ by rw [ha, hb, add_zero])
  have hx' : x.fst = 0 := hx
  have hy' : y.fst = 0 := hy
  ext
  · change x.fst * y.fst = 0; rw [hx', zero_mul]
  · change x.fst * y.snd + x.snd * y.fst = 0; rw [hx', hy', zero_mul, mul_zero, add_zero]

/-- Over any nontrivial commutative ring `R`, `specToSpecDualNumber R` is not an isomorphism. -/
theorem not_isIso_specToSpecDualNumber (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsIso (specToSpecDualNumber R) := by
  intro hIso
  have : IsIso (Scheme.Spec.map (dualNumberFstHom R).op) := hIso
  have : IsIso (dualNumberFstHom R).op :=
    isIso_of_fully_faithful Scheme.Spec (dualNumberFstHom R).op
  have : IsIso (dualNumberFstHom R) := isIso_of_op (dualNumberFstHom R)
  have hbij := ConcreteCategory.bijective_of_isIso (dualNumberFstHom R)
  have heq : (DualNumber.eps : DualNumber R) = 0 :=
    hbij.1 ((dualNumberFstHom_apply R DualNumber.eps).trans
      (DualNumber.fst_eps.trans (map_zero (dualNumberFstHom R).hom).symm))
  exact one_ne_zero (α := R) (by simpa using congrArg TrivSqZeroExt.snd heq)

/-- The rational dual-number augmentation closed immersion `Spec ℚ ⟶ Spec (DualNumber ℚ)`. -/
def specRatToDualNumber : Spec (.of ℚ) ⟶ Spec (.of (DualNumber ℚ)) :=
  specToSpecDualNumber ℚ

/-- Definitional expansion of `specRatToDualNumber`. -/
theorem specRatToDualNumber_def : specRatToDualNumber = specToSpecDualNumber ℚ := rfl

/-- `specRatToDualNumber : Spec ℚ ⟶ Spec (DualNumber ℚ)` is a first-order thickening. -/
scoped instance instIsFirstOrderThickeningSpecRatToDualNumber :
    IsFirstOrderThickening specRatToDualNumber :=
  instIsFirstOrderThickeningSpecToSpecDualNumber ℚ

/-- `specRatToDualNumber : Spec ℚ ⟶ Spec (DualNumber ℚ)` is not an isomorphism of schemes. -/
theorem not_isIso_specRatToDualNumber : ¬ IsIso specRatToDualNumber :=
  not_isIso_specToSpecDualNumber ℚ

/-- Canonical additive equivalence `H^0(Spec(R[ε])_ét, 𝔾_a) ≃+ DualNumber R`. -/
def specDualNumberGaH0AddEquiv (R : Type u) [CommRing R] :
    (Spec (.of (DualNumber R))).smallEtaleGa.H 0 ≃+ DualNumber R :=
  (Sheaf.H.equiv₀ (Spec (.of (DualNumber R))).smallEtaleGa
    (Etale.mkIdTerminal (Spec (.of (DualNumber R))))).trans
    (Scheme.ΓSpecIso (.of (DualNumber R))).commRingCatIsoToRingEquiv.toAddEquiv

/-- Definitional expansion of `specDualNumberGaH0AddEquiv`. -/
theorem specDualNumberGaH0AddEquiv_def (R : Type u) [CommRing R] :
    specDualNumberGaH0AddEquiv R =
      (Sheaf.H.equiv₀ (Spec (.of (DualNumber R))).smallEtaleGa
        (Etale.mkIdTerminal (Spec (.of (DualNumber R))))).trans
        (Scheme.ΓSpecIso (.of (DualNumber R))).commRingCatIsoToRingEquiv.toAddEquiv := rfl

/-- Evaluation of `specDualNumberGaH0AddEquiv` via `Sheaf.H.equiv₀` and `Scheme.ΓSpecIso`. -/
@[simp, grind =] lemma specDualNumberGaH0AddEquiv_apply (R : Type u) [CommRing R]
    (x : (Spec (.of (DualNumber R))).smallEtaleGa.H 0) :
    specDualNumberGaH0AddEquiv R x =
      (Scheme.ΓSpecIso (.of (DualNumber R))).hom
        (Sheaf.H.equiv₀ (Spec (.of (DualNumber R))).smallEtaleGa
          (Etale.mkIdTerminal (Spec (.of (DualNumber R)))) x) := rfl

/-- Evaluation of `(specDualNumberGaH0AddEquiv).symm` via `(Scheme.ΓSpecIso).inv` and
`(Sheaf.H.equiv₀).symm`. -/
@[simp, grind =] lemma specDualNumberGaH0AddEquiv_symm_apply (R : Type u) [CommRing R]
    (z : DualNumber R) :
    (specDualNumberGaH0AddEquiv R).symm z =
      (Sheaf.H.equiv₀ (Spec (.of (DualNumber R))).smallEtaleGa
        (Etale.mkIdTerminal (Spec (.of (DualNumber R))))).symm
        ((Scheme.ΓSpecIso (.of (DualNumber R))).inv z) := rfl

/-- Exact kernel characterization of the contravariant structure-sheaf restriction map
`H^0(Spec(R[ε])_ét, 𝔾_a) →+ H^0(Spec(R)_ét, 𝔾_a)` as the square-zero ideal `R ε`. -/
theorem mem_ker_smallEtaleGaCohomologyMap_specToSpecDualNumber_iff (R : Type u) [CommRing R]
    (x : (Spec (.of (DualNumber R))).smallEtaleGa.H 0) :
    x ∈ ((specToSpecDualNumber R).smallEtaleGaCohomologyMap 0).ker ↔
      ∃ b : R, specDualNumberGaH0AddEquiv R x = b • (DualNumber.eps : DualNumber R) := by
  let Xε := Spec (.of (DualNumber R))
  let X₀ := Spec (.of R)
  let s : Γ(Xε, ⊤) := Sheaf.H.equiv₀ Xε.smallEtaleGa (Etale.mkIdTerminal Xε) x
  let z : DualNumber R := (Scheme.ΓSpecIso (.of (DualNumber R))).hom s
  have hz : specDualNumberGaH0AddEquiv R x = z := rfl
  have hs : (Scheme.ΓSpecIso (.of (DualNumber R))).inv z = s :=
    (Scheme.ΓSpecIso (.of (DualNumber R))).hom_inv_id_apply s
  have hnat := congr($(Scheme.ΓSpecIso_inv_naturality (dualNumberFstHom R)) z)
  have happ : (Scheme.ΓSpecIso (.of R)).hom ((specToSpecDualNumber R).appTop s) = z.fst := by
    rw [← hs]
    exact ((congrArg (Scheme.ΓSpecIso (.of R)).hom hnat.symm).trans
      ((Scheme.ΓSpecIso (.of R)).inv_hom_id_apply _)).trans (dualNumberFstHom_apply R z)
  have hker : x ∈ ((specToSpecDualNumber R).smallEtaleGaCohomologyMap 0).ker ↔ z.fst = 0 := by
    rw [AddMonoidHom.mem_ker]
    refine ⟨fun hx ↦ ?_, fun hzfst ↦ ?_⟩
    · have h0 :=
        (specToSpecDualNumber R).smallEtaleGaH0AddEquiv_smallEtaleGaCohomologyMap_zero x
      rw [hx, map_zero] at h0
      have h0' : (specToSpecDualNumber R).appTop s = 0 := h0.symm
      exact happ.symm.trans ((congrArg (Scheme.ΓSpecIso (.of R)).hom h0').trans
        (map_zero (Scheme.ΓSpecIso (.of R)).hom.hom))
    · apply (Sheaf.H.equiv₀ X₀.smallEtaleGa (Etale.mkIdTerminal X₀)).injective
      rw [map_zero, Hom.smallEtaleGaH0AddEquiv_smallEtaleGaCohomologyMap_zero]
      change (specToSpecDualNumber R).appTop s = 0
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1
      exact happ.trans (hzfst.trans (map_zero (Scheme.ΓSpecIso (.of R)).hom.hom).symm)
  rw [hker, hz]
  refine ⟨fun hzfst ↦ ⟨z.snd, ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  · ext
    · exact hzfst.trans ((TrivSqZeroExt.fst_smul z.snd (DualNumber.eps : DualNumber R)).trans
        (by rw [DualNumber.fst_eps, smul_zero])).symm
    · exact ((TrivSqZeroExt.snd_smul z.snd (DualNumber.eps : DualNumber R)).trans
        (by rw [DualNumber.snd_eps, smul_eq_mul, mul_one])).symm
  · exact (congrArg TrivSqZeroExt.fst hb).trans
      ((TrivSqZeroExt.fst_smul b (DualNumber.eps : DualNumber R)).trans
        (by rw [DualNumber.fst_eps, smul_zero]))

/-- Over `ℚ`, the contravariant structure-sheaf restriction map
`H^0(Spec(ℚ[ε])_ét, 𝔾_a) →+ H^0(Spec(ℚ)_ét, 𝔾_a)` has kernel equal to `ℚ ε`. -/
theorem mem_ker_smallEtaleGaCohomologyMap_specRatToDualNumber_iff
    (x : (Spec (.of (DualNumber ℚ))).smallEtaleGa.H 0) :
    x ∈ (specRatToDualNumber.smallEtaleGaCohomologyMap 0).ker ↔
      ∃ b : ℚ, specDualNumberGaH0AddEquiv ℚ x = b • (DualNumber.eps : DualNumber ℚ) :=
  mem_ker_smallEtaleGaCohomologyMap_specToSpecDualNumber_iff ℚ x

/-- The contravariant structure-sheaf restriction map
`H^0(Spec(ℚ[ε])_ét, 𝔾_a) →+ H^0(Spec(ℚ)_ét, 𝔾_a)` has nontrivial kernel (witnessed by `ε ≠ 0`). -/
theorem exists_ne_zero_mem_ker_smallEtaleGaCohomologyMap_specRatToDualNumber :
    ∃ x : (Spec (.of (DualNumber ℚ))).smallEtaleGa.H 0,
      x ≠ 0 ∧ specRatToDualNumber.smallEtaleGaCohomologyMap 0 x = 0 := by
  refine ⟨(specDualNumberGaH0AddEquiv ℚ).symm DualNumber.eps, ?_, ?_⟩
  · intro hx0
    have heps : (DualNumber.eps : DualNumber ℚ) = 0 :=
      ((specDualNumberGaH0AddEquiv ℚ).apply_symm_apply DualNumber.eps).symm.trans
        ((congrArg (specDualNumberGaH0AddEquiv ℚ) hx0).trans
          (map_zero (specDualNumberGaH0AddEquiv ℚ)))
    exact one_ne_zero (α := ℚ)
      ((DualNumber.snd_eps (R := ℚ)).symm.trans (congrArg TrivSqZeroExt.snd heps))
  · exact (mem_ker_smallEtaleGaCohomologyMap_specRatToDualNumber_iff _).mpr
      ⟨1, by rw [AddEquiv.apply_symm_apply, one_smul]⟩

/-- Along `specRatToDualNumber : Spec ℚ ⟶ Spec (DualNumber ℚ)`, étale cohomology pullback is
bijective for every abelian étale sheaf `G` and every degree `n : ℕ`. -/
theorem bijective_smallEtaleCohomologyPullback_specRatToDualNumber
    (G : Sheaf (Spec (.of (DualNumber ℚ))).smallEtaleTopology AddCommGrpCat.{0}) (n : ℕ) :
    Function.Bijective (specRatToDualNumber.smallEtaleCohomologyPullback G n) :=
  specRatToDualNumber.bijective_smallEtaleCohomologyPullback G n

/-- Along `specRatToDualNumber : Spec ℚ ⟶ Spec (DualNumber ℚ)`, the Leray edge map is bijective
for every abelian étale sheaf `F` and every degree `n : ℕ`. -/
theorem bijective_smallEtaleLerayEdge_specRatToDualNumber
    (F : Sheaf (Spec (.of ℚ)).smallEtaleTopology AddCommGrpCat.{0}) (n : ℕ) :
    Function.Bijective (specRatToDualNumber.smallEtaleLerayEdge F n) :=
  specRatToDualNumber.bijective_smallEtaleLerayEdge F n

end DualNumberWitness

end AlgebraicGeometry.Scheme
