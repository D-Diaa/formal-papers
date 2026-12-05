module

public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.TateTwist

/-!
# Strong Monoidality of Small Étale Pullback and Tate-Twist Pullback

This module establishes the lax monoidal structure on small étale pushforward
`f.smallEtalePushforward (ModuleCat Λ)`, proves via geometric stalks that small étale pullback
`f.smallEtalePullback (ModuleCat Λ)` is strong monoidal (`instMonoidalSmallEtalePullbackMod`),
constructs the pullback isomorphisms `smallEtaleMuModPullbackIso` ($f^* \mu_n \cong \mu_n$)
and `smallEtaleTateTwistModPullbackIso` ($f^* \mu_n^{\otimes i} \cong \mu_n^{\otimes i}$) for
every $i \in \mathbb{Z}$ and every scheme morphism $f : X \to Y$ when
$n \in \Gamma(Y, \mathcal{O}_Y)^\times$, and proves compatibility with the additive law
`smallEtaleTateTwistModPullbackIso_add`. All proofs use standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.smallEtaleBaseChangeFiberIso`, `PaperLib.smallEtalePullbackStalkIsoMod`,
  `PaperLib.toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map`.
* `PaperLib.instLaxMonoidalSmallEtalePushforwardMod`, `PaperLib.instMonoidalSmallEtalePullbackMod`,
  `PaperLib.etaleStalk_smallEtalePullback_η`, `PaperLib.etaleStalk_smallEtalePullback_δ`.
* `PaperLib.smallEtaleMuModPushforwardApp`, `PaperLib.smallEtaleMuModPushforwardHom`,
  `PaperLib.smallEtaleMuModPullbackIso`, `PaperLib.smallEtalePullbackSheafTensorPowerIso`,
  `PaperLib.sheafTensorPowerMapIso`, `PaperLib.smallEtaleTateTwistModPullbackIso`,
  `PaperLib.smallEtaleTateTwistModPullbackIso_add`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter II & Chapter V.
-/

public noncomputable section

open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open scoped TensorProduct

universe u

namespace PaperLib

open scoped PaperLib

/-! ### 1. Transparent Geometric Stalk Compatibility -/

section PullbackStalk
/-- Transparent fiber isomorphism `(f.smallEtaleBaseChange ⋙ (Scheme.pointSmallEtale s).fiber) ≅
(Scheme.pointSmallEtale (s ≫ f)).fiber`. -/
@[expose] def smallEtaleBaseChangeFiberIso {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    f.smallEtaleBaseChange ⋙ (Scheme.pointSmallEtale s).fiber ≅
      (Scheme.pointSmallEtale (s ≫ f)).fiber :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight f.smallEtaleBaseChangeCompForgetIso _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Scheme.Etale.forget Y) (Functor.corepresentableByEquiv
      ((Over.mapPullbackAdj f).corepresentableBy (Over.mk s))).symm

/-- Explicit left-component formula for `(smallEtaleBaseChangeFiberIso f s).inv.app U u`. -/
lemma smallEtaleBaseChangeFiberIso_inv_app_left {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (U : Y.Etale)
    (u : (Scheme.pointSmallEtale (s ≫ f)).fiber.obj U) :
    ((smallEtaleBaseChangeFiberIso f s).inv.app U u).left ≫
      (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
      pullback.fst U.hom f = u.left := by
  have h1 : (smallEtaleBaseChangeFiberIso f s).inv.app U u =
      ((Over.mapPullbackAdj f).homEquiv (Over.mk s) ((Scheme.Etale.forget Y).obj U) u) ≫
        f.smallEtaleBaseChangeCompForgetIso.inv.app U := rfl
  have h2 : (f.smallEtaleBaseChangeCompForgetIso.inv.app U).left ≫
      ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫ pullback.fst U.hom f) =
      pullback.fst U.hom f :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst U.hom f)
        (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).inv_hom_id).trans
          (Category.id_comp _))
  rw [h1, Over.comp_left, Category.assoc, h2]
  exact congrArg CommaMorphism.left
    (((Over.mapPullbackAdj f).homEquiv (Over.mk s) ((Scheme.Etale.forget Y).obj U)).left_inv u)

private def elementsEquivOfFiberIso {C : Type*} [Category* C] {F G : C ⥤ Type u} (e : F ≅ G) :
    F.Elements ≌ G.Elements where
  functor := NatTrans.mapElements e.hom
  inverse := NatTrans.mapElements e.inv
  unitIso := NatIso.ofComponents (fun a ↦ Functor.Elements.isoMk (.refl a.1) (by simp))
  counitIso := NatIso.ofComponents (fun b ↦ Functor.Elements.isoMk (.refl b.1) (by simp))

private lemma initiallySmall_baseChangeFiber {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    InitiallySmall.{u} (f.smallEtaleBaseChange ⋙ (Scheme.pointSmallEtale s).fiber).Elements :=
  let eqv := elementsEquivOfFiberIso (smallEtaleBaseChangeFiberIso f s).symm
  have : eqv.functor.IsLeftAdjoint := eqv.toAdjunction.isLeftAdjoint
  initiallySmall_of_initial_of_initiallySmall eqv.functor

/-- Transparent geometric stalk isomorphism `f^*_ét ⋙ etaleStalk Λ s ≅ etaleStalk Λ (s ≫ f)`
for étale sheaves of `Λ`-modules. -/
def smallEtalePullbackStalkIsoMod {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    f.smallEtalePullback (ModuleCat.{u} Λ) ⋙ etaleStalk Λ s ≅ etaleStalk Λ (s ≫ f) :=
  have := initiallySmall_baseChangeFiber f s
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward (ModuleCat.{u} Λ)
  let hcp := f.coverPreserving_smallEtaleBaseChange_etale
  let pIso := smallEtaleBaseChangeFiberIso f s
  let ptIso : Scheme.pointSmallEtale (s ≫ f) ≅
      (Scheme.pointSmallEtale s).comap f.smallEtaleBaseChange hcp :=
    ⟨⟨pIso.hom⟩, ⟨pIso.inv⟩, GrothendieckTopology.Point.hom_ext pIso.inv_hom_id,
      GrothendieckTopology.Point.hom_ext pIso.hom_inv_id⟩
  ((Scheme.pointSmallEtale s).sheafFiberComapIso f.smallEtaleBaseChange hcp
      (ModuleCat.{u} Λ)).symm ≪≫
    ⟨ptIso.hom.sheafFiber, ptIso.inv.sheafFiber,
      by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.inv_hom_id]; simp,
      by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.hom_inv_id]; simp⟩

/-- Universal germ formula for the adjunction mate along `smallEtalePullbackStalkIsoMod`. -/
theorem toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    {G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)}
    {H : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)}
    (α : G ⟶ (f.smallEtalePushforward (ModuleCat.{u} Λ)).obj H) (U : Y.Etale)
    (u : (Scheme.pointSmallEtale (s ≫ f)).fiber.obj U) :
    (Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber U u G.obj ≫
      (smallEtalePullbackStalkIsoMod f Λ s).inv.app G ≫
      (etaleStalk Λ s).map (((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv G H).symm α) =
    α.hom.app (op U) ≫
      (Scheme.pointSmallEtale s).toPresheafFiber (f.smallEtaleBaseChange.obj U)
        ((smallEtaleBaseChangeFiberIso f s).inv.app U u) H.obj := by
  have := initiallySmall_baseChangeFiber f s
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward (ModuleCat.{u} Λ)
  let hcp := f.coverPreserving_smallEtaleBaseChange_etale
  let ΦX := Scheme.pointSmallEtale s
  let ΦY := Scheme.pointSmallEtale (s ≫ f)
  let ΦC := ΦX.comap f.smallEtaleBaseChange hcp
  rw [f.smallEtaleAdjunction_def (ModuleCat.{u} Λ)]
  let pf := f.smallEtaleBaseChange.sheafPushforwardContinuous (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology
  let adjF := f.smallEtaleBaseChange.sheafAdjunctionContinuous (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology
  let adjX := ΦX.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)
  let adjC := ΦC.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)
  let v := (smallEtaleBaseChangeFiberIso f s).inv.app U u
  let αb := (adjF.homEquiv G H).symm α
  let θ := (ΦX.sheafFiberComapIso f.smallEtaleBaseChange hcp (ModuleCat.{u} Λ)).hom.app G ≫
    ΦX.sheafFiber.map αb
  have h1 : ΦY.toPresheafFiber U u G.obj ≫ (smallEtalePullbackStalkIsoMod f Λ s).inv.app G ≫
      (etaleStalk Λ s).map αb = ΦC.toPresheafFiber U v G.obj ≫ θ := by
    have hdesc : ΦY.toPresheafFiber U u G.obj ≫
        (⟨(smallEtaleBaseChangeFiberIso f s).inv⟩ : ΦC ⟶ ΦY).sheafFiber.app G =
        ΦC.toPresheafFiber U v G.obj :=
      ΦY.toPresheafFiber_presheafFiberDesc (P := G.obj)
        (fun X x ↦ ΦC.toPresheafFiber X ((smallEtaleBaseChangeFiberIso f s).inv.app X x) G.obj)
        (fun _ _ g x ↦ (ΦC.toPresheafFiber_w g _ G.obj).trans (congrArg
          (fun z ↦ ΦC.toPresheafFiber _ z G.obj)
          (congrArg (fun k : (ΦY.fiber.obj _ ⟶ ΦC.fiber.obj _) ↦ ConcreteCategory.hom k x)
            ((smallEtaleBaseChangeFiberIso f s).inv.naturality g)).symm)) U u
    have hpt : ΦY.toPresheafFiber U u G.obj ≫
        (smallEtalePullbackStalkIsoMod f Λ s).inv.app G =
        ΦC.toPresheafFiber U v G.obj ≫
          (ΦX.sheafFiberComapIso f.smallEtaleBaseChange hcp (ModuleCat.{u} Λ)).hom.app G :=
      (Category.assoc _ _ _).symm.trans (congrArg
        (· ≫ (ΦX.sheafFiberComapIso f.smallEtaleBaseChange hcp (ModuleCat.{u} Λ)).hom.app G) hdesc)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (etaleStalk Λ s).map αb) hpt).trans (Category.assoc _ _ _))
  have hπ : ΦC.toPresheafFiber U v G.obj ≫ θ =
      (adjC.homEquiv G _ θ).hom.app (op U) ≫ Pi.π (fun _ ↦ ΦX.sheafFiber.obj H) v := by
    change ΦC.toPresheafFiber U v ((sheafToPresheaf Y.smallEtaleTopology _).obj G) ≫ θ = _
    rw [← ΦC.skyscraperPresheafHomEquiv_app_π θ U v]; congr 1
    exact (congrArg (fun τ ↦ τ.app (op U)) (ΦC.skyscraperSheafAdjunction_homEquiv_apply_hom θ)).symm
  have hmate : adjC.homEquiv G _ θ = α ≫ pf.map (adjX.unit.app H) := by
    have hu' : adjF.unit.app G ≫ pf.map
        (adjX.unit.app ((f.smallEtaleBaseChange.sheafPullback (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G)) =
        adjC.unit.app G ≫ ΦC.skyscraperSheafFunctor.map
          ((ΦX.sheafFiberComapIso f.smallEtaleBaseChange hcp (ModuleCat.{u} Λ)).hom.app G) :=
      (Category.comp_id _).symm.trans (unit_conjugateEquiv_symm (adjF.comp adjX) adjC
        (ΦX.skyscraperSheafFunctorCompSheafPushforwardContinuous f.smallEtaleBaseChange hcp
          (ModuleCat.{u} Λ)).hom G)
    rw [Adjunction.homEquiv_unit, ΦC.skyscraperSheafFunctor.map_comp, ← Category.assoc, ← hu']
    have hnatX : αb ≫ adjX.unit.app H =
        adjX.unit.app _ ≫ ΦX.skyscraperSheafFunctor.map (ΦX.sheafFiber.map αb) :=
      adjX.unit.naturality αb
    change (adjF.unit.app G ≫ pf.map (adjX.unit.app _)) ≫
        pf.map (ΦX.skyscraperSheafFunctor.map (ΦX.sheafFiber.map αb)) = _
    rw [Category.assoc, ← pf.map_comp, ← hnatX, pf.map_comp, ← Category.assoc]
    exact congrArg (· ≫ pf.map (adjX.unit.app H))
      ((adjF.homEquiv_unit G H αb).symm.trans (Equiv.apply_symm_apply _ α))
  have hX : (adjX.unit.app H).hom.app (op (f.smallEtaleBaseChange.obj U)) ≫
      Pi.π (fun _ ↦ ΦX.sheafFiber.obj H) v =
      ΦX.toPresheafFiber (f.smallEtaleBaseChange.obj U) v H.obj := by
    have hunitX :
        (adjX.unit.app H).hom = ΦX.skyscraperPresheafHomEquiv (𝟙 (ΦX.sheafFiber.obj H)) := by
      rw [← Adjunction.homEquiv_id]; exact ΦX.skyscraperSheafAdjunction_homEquiv_apply_hom _
    exact (congrArg (· ≫ Pi.π _ v)
      (congrArg (fun τ ↦ τ.app (op (f.smallEtaleBaseChange.obj U))) hunitX)).trans
      ((ΦX.skyscraperPresheafHomEquiv_app_π (𝟙 (ΦX.sheafFiber.obj H))
        (f.smallEtaleBaseChange.obj U) v).trans (Category.comp_id _))
  exact h1.trans (hπ.trans
    ((congrArg (fun m : G ⟶ ΦC.skyscraperSheafFunctor.obj (ΦX.sheafFiber.obj H) ↦
        m.hom.app (op U) ≫ Pi.π _ v) hmate).trans
      ((Category.assoc (α.hom.app (op U))
          ((adjX.unit.app H).hom.app (op (f.smallEtaleBaseChange.obj U)))
          (Pi.π (fun _ ↦ ΦX.sheafFiber.obj H) v)).trans
        (congrArg (α.hom.app (op U) ≫ ·) hX))))

end PullbackStalk

/-! ### 2. Strong Monoidality of Small Étale Pullback and Tate-Twist Pullback -/

section MonoidalPullback
/-- Canonical factorization of `f.smallEtalePushforward (ModuleCat.{u} Λ)` through
sheafification. -/
@[expose] def smallEtalePushforwardFactorIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] :
    (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⋙
      (Functor.whiskeringLeft Y.Etaleᵒᵖ X.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj f.smallEtaleBaseChange.op)
      ⋙ presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ) ≅
    f.smallEtalePushforward (ModuleCat.{u} Λ) :=
  NatIso.ofComponents
    (fun A ↦ @asIso _ _ _ _
      ((sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).counit.app
        ((f.smallEtalePushforward (ModuleCat.{u} Λ)).obj A))
      (isIso_sheafificationAdjunction_counit _))
    (fun g ↦ (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).counit.naturality
      ((f.smallEtalePushforward (ModuleCat.{u} Λ)).map g))

/-- Lax monoidal structure on `f.smallEtalePushforward (ModuleCat.{u} Λ)` for any morphism
$f : X \to Y$. -/
scoped instance instLaxMonoidalSmallEtalePushforwardMod {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] :
    (f.smallEtalePushforward (ModuleCat.{u} Λ)).LaxMonoidal :=
  let _ : (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let F := (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⋙
      (Functor.whiskeringLeft Y.Etaleᵒᵖ X.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj f.smallEtaleBaseChange.op)
      ⋙ presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)
  let e : F ≅ f.smallEtalePushforward (ModuleCat.{u} Λ) := smallEtalePushforwardFactorIso f Λ
  { ε := Functor.LaxMonoidal.ε F ≫ e.hom.app (𝟙_ _)
    μ A B := (e.inv.app A ⊗ₘ e.inv.app B) ≫ Functor.LaxMonoidal.μ F A B ≫ e.hom.app (A ⊗ B)
    μ_natural_left {A₁ A₂} g B := by
      rw [← tensorHom_id, ← tensorHom_id]
      simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, e.inv.naturality, Category.id_comp,
        ← e.hom.naturality]
      rw [← Category.comp_id (e.inv.app B), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
        tensorHom_id, Functor.LaxMonoidal.μ_natural_left_assoc, Category.comp_id]
    μ_natural_right A {B₁ B₂} g := by
      rw [← id_tensorHom, ← id_tensorHom]
      simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, e.inv.naturality, Category.id_comp,
        ← e.hom.naturality]
      rw [← Category.comp_id (e.inv.app B₂), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        id_tensorHom, Functor.LaxMonoidal.μ_natural_right_assoc, Category.comp_id]
    associativity A B C := by
      have hL : (((e.inv.app A ⊗ₘ e.inv.app B) ≫ Functor.LaxMonoidal.μ F A B ≫
          e.hom.app (A ⊗ B)) ▷ (f.smallEtalePushforward (ModuleCat.{u} Λ)).obj C) ≫
          (e.inv.app (A ⊗ B) ⊗ₘ e.inv.app C) =
          ((e.inv.app A ⊗ₘ e.inv.app B) ⊗ₘ e.inv.app C) ≫
            (Functor.LaxMonoidal.μ F A B ▷ F.obj C) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
          Iso.hom_inv_id_app, Category.comp_id, Category.id_comp, ← tensorHom_id,
          tensorHom_comp_tensorHom, Category.comp_id]
      have hR : ((f.smallEtalePushforward (ModuleCat.{u} Λ)).obj A ◁
          ((e.inv.app B ⊗ₘ e.inv.app C) ≫ Functor.LaxMonoidal.μ F B C ≫ e.hom.app (B ⊗ C))) ≫
          (e.inv.app A ⊗ₘ e.inv.app (B ⊗ C)) =
          (e.inv.app A ⊗ₘ (e.inv.app B ⊗ₘ e.inv.app C)) ≫
            (F.obj A ◁ Functor.LaxMonoidal.μ F B C) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
          Iso.hom_inv_id_app, Category.comp_id, Category.id_comp, ← id_tensorHom (F.obj A),
          tensorHom_comp_tensorHom, Category.comp_id]
      simp only [Category.assoc, ← e.hom.naturality]
      rw [← Category.assoc _ (e.inv.app (A ⊗ B) ⊗ₘ e.inv.app C), hL, Category.assoc,
        ← Category.assoc _ (e.inv.app A ⊗ₘ e.inv.app (B ⊗ C)), hR, Category.assoc,
        ← associator_naturality_assoc]
      exact congrArg (((e.inv.app A ⊗ₘ e.inv.app B) ⊗ₘ e.inv.app C) ≫ ·)
        (by simpa only [Category.assoc] using
          congrArg (· ≫ e.hom.app (A ⊗ B ⊗ C)) (Functor.LaxMonoidal.associativity F A B C))
    left_unitality A := by
      simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        Iso.hom_inv_id_app, Category.comp_id, Category.id_comp]
      rw [← e.hom.naturality, ← Category.comp_id (e.inv.app A),
        ← Category.id_comp (Functor.LaxMonoidal.ε F), ← tensorHom_comp_tensorHom_assoc,
        tensorHom_id, ← Category.assoc (Functor.LaxMonoidal.μ F _ _),
        ← Category.assoc (Functor.LaxMonoidal.ε F ▷ F.obj A),
        ← Functor.LaxMonoidal.left_unitality, id_tensorHom, leftUnitor_naturality_assoc,
        Iso.inv_hom_id_app, Category.comp_id]
    right_unitality A := by
      simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Iso.hom_inv_id_app, Category.comp_id, Category.id_comp]
      rw [← e.hom.naturality, ← Category.comp_id (e.inv.app A),
        ← Category.id_comp (Functor.LaxMonoidal.ε F), ← tensorHom_comp_tensorHom_assoc,
        id_tensorHom, ← Category.assoc (Functor.LaxMonoidal.μ F _ _),
        ← Category.assoc (F.obj A ◁ Functor.LaxMonoidal.ε F),
        ← Functor.LaxMonoidal.right_unitality, tensorHom_id, rightUnitor_naturality_assoc,
        Iso.inv_hom_id_app, Category.comp_id] }

private lemma toPresheafFiber_ε_sheafToPresheaf {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (U : S.Etale)
    (u : (Scheme.pointSmallEtale s).fiber.obj U) :
    let _ : (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    (Functor.LaxMonoidal.ε (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).app (op U) ≫
      (Scheme.pointSmallEtale s).toPresheafFiber U u
        (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).obj =
    Functor.LaxMonoidal.ε (etaleStalk Λ s) := by
  let _ : (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let Φ := Scheme.pointSmallEtale s
  let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
  let e := Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)
  have h1 : (Functor.LaxMonoidal.ε (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).app
      (op U) ≫ Φ.toPresheafFiber U u (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).obj =
      Φ.toPresheafFiber U u (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)) ≫
        (e.app (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ))).inv ≫
        Φ.sheafFiber.map (Functor.OplaxMonoidal.η L) := by
    have hε : Functor.LaxMonoidal.ε (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) =
        toSheafify S.smallEtaleTopology (𝟙_ _) ≫ (Functor.OplaxMonoidal.η L).hom := by
      rw [Adjunction.rightAdjointLaxMonoidal_ε, Adjunction.homEquiv_unit]; rfl
    exact (congrArg (· ≫ Φ.toPresheafFiber U u _) (congrArg (fun τ ↦ τ.app (op U)) hε)).trans
      ((Φ.toPresheafFiber_naturality _ U u).symm.trans
        (congrArg (Φ.toPresheafFiber U u _ ≫ ·) (Φ.presheafFiber.map_comp _ _)))
  have h2 : Functor.LaxMonoidal.ε Φ.presheafFiber ≫
      (e.app (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ))).inv =
      Functor.LaxMonoidal.ε Φ.sheafFiber ≫ Φ.sheafFiber.map (Functor.LaxMonoidal.ε L) :=
    ((Iso.eq_comp_inv (e.app (𝟙_ _))).mpr
      (NatTrans.IsMonoidal.unit (τ := e.hom))).symm.trans
      (Functor.LaxMonoidal.comp_ε L Φ.sheafFiber)
  refine h1.trans ?_
  rw [← Φ.toPresheafFiber_ε U u]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ.sheafFiber.map
    (Functor.OplaxMonoidal.η L)) h2).trans ?_)
  rw [Category.assoc, ← Φ.sheafFiber.map_comp, Functor.Monoidal.ε_η, Φ.sheafFiber.map_id,
    Category.comp_id]

private lemma toPresheafFiber_μ_sheafToPresheaf {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (U : S.Etale)
    (u : (Scheme.pointSmallEtale s).fiber.obj U)
    (F₁ F₂ : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    let _ : (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    (Functor.LaxMonoidal.μ (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) F₁ F₂).app
        (op U) ≫ (Scheme.pointSmallEtale s).toPresheafFiber U u (F₁ ⊗ F₂).obj =
      ((Scheme.pointSmallEtale s).toPresheafFiber U u F₁.obj ⊗ₘ
        (Scheme.pointSmallEtale s).toPresheafFiber U u F₂.obj) ≫
        Functor.LaxMonoidal.μ (etaleStalk Λ s) F₁ F₂ := by
  let _ : (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let Φ := Scheme.pointSmallEtale s
  let adj := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)
  let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
  let e := Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)
  have h1 : (Functor.LaxMonoidal.μ (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
      F₁ F₂).app (op U) ≫ Φ.toPresheafFiber U u (F₁ ⊗ F₂).obj =
      (Φ.toPresheafFiber U u F₁.obj ⊗ₘ Φ.toPresheafFiber U u F₂.obj) ≫
        Functor.LaxMonoidal.μ Φ.presheafFiber F₁.obj F₂.obj ≫
        (e.app (F₁.obj ⊗ F₂.obj)).inv ≫
        Φ.sheafFiber.map (Functor.OplaxMonoidal.δ L F₁.obj F₂.obj ≫
          (adj.counit.app F₁ ⊗ₘ adj.counit.app F₂)) := by
    have hμ : Functor.LaxMonoidal.μ (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) F₁ F₂ =
        toSheafify S.smallEtaleTopology (F₁.obj ⊗ F₂.obj) ≫
          (Functor.OplaxMonoidal.δ L F₁.obj F₂.obj ≫
            (adj.counit.app F₁ ⊗ₘ adj.counit.app F₂)).hom := by
      rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]; rfl
    exact (congrArg (· ≫ Φ.toPresheafFiber U u _) (congrArg (fun τ ↦ τ.app (op U)) hμ)).trans
      ((Φ.toPresheafFiber_naturality _ U u).symm.trans
        ((congrArg (· ≫ _) (Φ.tensorHom_comp_toPresheafFiber_μ U u F₁.obj F₂.obj).symm).trans
          ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Φ.presheafFiber.map_comp _ _))))))
  have h2 : Functor.LaxMonoidal.μ Φ.presheafFiber F₁.obj F₂.obj ≫
      (e.app (F₁.obj ⊗ F₂.obj)).inv =
      ((e.app F₁.obj).inv ⊗ₘ (e.app F₂.obj).inv) ≫
        Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj F₁.obj) (L.obj F₂.obj) ≫
        Φ.sheafFiber.map (Functor.LaxMonoidal.μ L F₁.obj F₂.obj) := by
    have ht := congrArg ((e.inv.app F₁.obj ⊗ₘ e.inv.app F₂.obj) ≫ ·)
      ((Iso.eq_comp_inv (e.app (F₁.obj ⊗ F₂.obj))).mpr
        (NatTrans.IsMonoidal.tensor (τ := e.hom) F₁.obj F₂.obj))
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app,
      tensorHom_id, id_whiskerRight, Category.id_comp] at ht
    exact ht.symm.trans (by rw [Functor.LaxMonoidal.comp_μ]; rfl)
  have htri (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
      (e.app G.obj).inv ≫ Φ.sheafFiber.map (adj.counit.app G) = 𝟙 (Φ.sheafFiber.obj G) := by
    change Φ.presheafFiber.map (toSheafify S.smallEtaleTopology G.obj) ≫
      Φ.presheafFiber.map (adj.counit.app G).hom = _
    have ht : toSheafify S.smallEtaleTopology G.obj ≫ (adj.counit.app G).hom = 𝟙 G.obj :=
      adj.right_triangle_components G
    rw [← Φ.presheafFiber.map_comp, ht, Φ.presheafFiber.map_id]; rfl
  have hmid : (Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj F₁.obj) (L.obj F₂.obj) ≫
      Φ.sheafFiber.map (Functor.LaxMonoidal.μ L F₁.obj F₂.obj)) ≫
      Φ.sheafFiber.map (Functor.OplaxMonoidal.δ L F₁.obj F₂.obj ≫
        (adj.counit.app F₁ ⊗ₘ adj.counit.app F₂)) =
      (Φ.sheafFiber.map (adj.counit.app F₁) ⊗ₘ Φ.sheafFiber.map (adj.counit.app F₂)) ≫
        Functor.LaxMonoidal.μ Φ.sheafFiber F₁ F₂ := by
    rw [Category.assoc, ← Φ.sheafFiber.map_comp, ← Category.assoc (Functor.LaxMonoidal.μ L _ _),
      Functor.Monoidal.μ_δ, Category.id_comp]
    exact (Functor.LaxMonoidal.μ_natural Φ.sheafFiber (adj.counit.app F₁) (adj.counit.app F₂)).symm
  have hcan : ((e.app F₁.obj).inv ⊗ₘ (e.app F₂.obj).inv) ≫
      (Φ.sheafFiber.map (adj.counit.app F₁) ⊗ₘ Φ.sheafFiber.map (adj.counit.app F₂)) = 𝟙 _ :=
    (tensorHom_comp_tensorHom _ _ _ _).trans (by
      rw [htri F₁, htri F₂]; exact id_tensorHom_id (Φ.sheafFiber.obj F₁) (Φ.sheafFiber.obj F₂))
  refine h1.trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h2).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hmid).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Functor.LaxMonoidal.μ Φ.sheafFiber F₁ F₂) hcan).trans
          (Category.id_comp _))))))))

/-- Compatibility of `sheafToPresheaf` monoidal unit with small étale pushforward. -/
lemma ε_sheafToPresheaf_comp_pushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] (U : Y.Etale) :
    let _ : (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    let _ : (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    (Functor.LaxMonoidal.ε (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))).app (op U) ≫
      (Functor.LaxMonoidal.ε (f.smallEtalePushforward (ModuleCat.{u} Λ))).hom.app (op U) =
    (Functor.LaxMonoidal.ε (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).app
      (op (f.smallEtaleBaseChange.obj U)) := by
  let _ : (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let _ : (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let adjY := sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)
  let LY := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)
  let Fpre := sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⋙
    (Functor.whiskeringLeft Y.Etaleᵒᵖ X.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj f.smallEtaleBaseChange.op
  let eF := smallEtalePushforwardFactorIso f Λ
  have h : Functor.LaxMonoidal.ε (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) ≫
      (Functor.LaxMonoidal.ε (f.smallEtalePushforward (ModuleCat.{u} Λ))).hom =
      Functor.LaxMonoidal.ε Fpre := by
    have hεY : Functor.LaxMonoidal.ε (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) =
        toSheafify Y.smallEtaleTopology (𝟙_ _) ≫ (Functor.OplaxMonoidal.η LY).hom := by
      rw [Adjunction.rightAdjointLaxMonoidal_ε, Adjunction.homEquiv_unit]; rfl
    have hsh : Functor.OplaxMonoidal.η LY ≫
        Functor.LaxMonoidal.ε (f.smallEtalePushforward (ModuleCat.{u} Λ)) =
        LY.map (Functor.LaxMonoidal.ε Fpre) ≫ eF.hom.app (𝟙_ _) := by
      have hε : Functor.LaxMonoidal.ε (f.smallEtalePushforward (ModuleCat.{u} Λ)) =
          (Functor.LaxMonoidal.ε LY ≫ LY.map (Functor.LaxMonoidal.ε Fpre)) ≫ eF.hom.app (𝟙_ _) :=
        congrArg (· ≫ eF.hom.app (𝟙_ _)) (Functor.LaxMonoidal.comp_ε Fpre LY)
      rw [hε, ← Category.assoc, ← Category.assoc, Functor.Monoidal.η_ε LY, Category.id_comp]
    have hstep : toSheafify Y.smallEtaleTopology (𝟙_ _) ≫
        (Functor.OplaxMonoidal.η LY ≫
          Functor.LaxMonoidal.ε (f.smallEtalePushforward (ModuleCat.{u} Λ))).hom =
        toSheafify Y.smallEtaleTopology (𝟙_ _) ≫
          (LY.map (Functor.LaxMonoidal.ε Fpre)).hom ≫ (eF.hom.app (𝟙_ _)).hom :=
      congrArg (fun m ↦ toSheafify Y.smallEtaleTopology (𝟙_ _) ≫ m.hom) hsh
    have hnat : toSheafify Y.smallEtaleTopology (𝟙_ _) ≫
        (LY.map (Functor.LaxMonoidal.ε Fpre)).hom =
        Functor.LaxMonoidal.ε Fpre ≫ toSheafify Y.smallEtaleTopology (Fpre.obj (𝟙_ _)) :=
      (adjY.unit.naturality (Functor.LaxMonoidal.ε Fpre)).symm
    have htri : toSheafify Y.smallEtaleTopology (Fpre.obj (𝟙_ _)) ≫ (eF.hom.app (𝟙_ _)).hom =
        𝟙 (Fpre.obj (𝟙_ _)) :=
      adjY.right_triangle_components ((f.smallEtalePushforward (ModuleCat.{u} Λ)).obj (𝟙_ _))
    exact (congrArg (· ≫ _) hεY).trans ((Category.assoc _ _ _).trans (hstep.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) htri).trans (Category.comp_id _)))))))
  simpa [Fpre, Functor.LaxMonoidal.comp_ε, Category.id_comp] using congrArg (fun τ ↦ τ.app (op U)) h

private lemma μ_sheafToPresheaf_comp_pushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] (U : Y.Etale)
    (A B : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    let _ : (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    let _ : (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    (Functor.LaxMonoidal.μ (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
        ((f.smallEtalePushforward (ModuleCat.{u} Λ)).obj A)
        ((f.smallEtalePushforward (ModuleCat.{u} Λ)).obj B)).app (op U) ≫
      (Functor.LaxMonoidal.μ (f.smallEtalePushforward (ModuleCat.{u} Λ)) A B).hom.app (op U) =
    (Functor.LaxMonoidal.μ (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) A B).app
      (op (f.smallEtaleBaseChange.obj U)) := by
  let _ : (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let _ : (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let adjY := sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)
  let LY := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)
  let Fpre := sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⋙
    (Functor.whiskeringLeft Y.Etaleᵒᵖ X.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj f.smallEtaleBaseChange.op
  let eF := smallEtalePushforwardFactorIso f Λ
  let pf := f.smallEtalePushforward (ModuleCat.{u} Λ)
  have h : Functor.LaxMonoidal.μ (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
      (pf.obj A) (pf.obj B) ≫ (Functor.LaxMonoidal.μ pf A B).hom =
      Functor.LaxMonoidal.μ Fpre A B := by
    have hμY : Functor.LaxMonoidal.μ (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
        (pf.obj A) (pf.obj B) = toSheafify Y.smallEtaleTopology (Fpre.obj A ⊗ Fpre.obj B) ≫
          (Functor.OplaxMonoidal.δ LY (Fpre.obj A) (Fpre.obj B) ≫
            (eF.hom.app A ⊗ₘ eF.hom.app B)).hom := by
      rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]; rfl
    have hcan : (Functor.OplaxMonoidal.δ LY (Fpre.obj A) (Fpre.obj B) ≫
        (eF.hom.app A ⊗ₘ eF.hom.app B)) ≫ Functor.LaxMonoidal.μ pf A B =
        LY.map (Functor.LaxMonoidal.μ Fpre A B) ≫ eF.hom.app (A ⊗ B) := by
      have heq : Functor.LaxMonoidal.μ pf A B = (eF.inv.app A ⊗ₘ eF.inv.app B) ≫
          (Functor.LaxMonoidal.μ LY (Fpre.obj A) (Fpre.obj B) ≫
            LY.map (Functor.LaxMonoidal.μ Fpre A B)) ≫ eF.hom.app (A ⊗ B) :=
        congrArg ((eF.inv.app A ⊗ₘ eF.inv.app B) ≫ · ≫ eF.hom.app (A ⊗ B))
          (Functor.LaxMonoidal.comp_μ Fpre LY A B)
      rw [heq]; simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app]
      have hid : (𝟙 ((Fpre ⋙ LY).obj A) ⊗ₘ 𝟙 ((Fpre ⋙ LY).obj B)) =
          𝟙 (LY.obj (Fpre.obj A) ⊗ LY.obj (Fpre.obj B)) :=
        id_tensorHom_id (LY.obj (Fpre.obj A)) (LY.obj (Fpre.obj B))
      rw [hid, Category.id_comp, Functor.Monoidal.δ_μ_assoc]
    have hstep := congrArg
      (fun m ↦ toSheafify Y.smallEtaleTopology (Fpre.obj A ⊗ Fpre.obj B) ≫ m.hom) hcan
    have hnat := (adjY.unit.naturality (Functor.LaxMonoidal.μ Fpre A B)).symm
    have htri := adjY.right_triangle_components (pf.obj (A ⊗ B))
    exact (congrArg (· ≫ _) hμY).trans ((Category.assoc _ _ _).trans (hstep.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) htri).trans (Category.comp_id _)))))))
  exact (congrArg (fun τ ↦ τ.app (op U)) h).trans (by rw [Functor.LaxMonoidal.comp_μ])

/-- Pushforward component on étale sections `U` for `smallEtaleMuModPushforwardHom`. -/
@[expose] def smallEtaleMuModPushforwardApp {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (U : Y.Etaleᵒᵖ) :
    (smallEtaleMuMod Y n).obj.obj U ⟶
      (smallEtaleMuMod X n).obj.obj (op (f.smallEtaleBaseChange.obj U.unop)) :=
  let V := f.smallEtaleBaseChange.obj U.unop
  let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) n
  let _ := rootsOfUnityZModModule Γ(V.left, ⊤) n
  let φ : Additive (rootsOfUnity n Γ(U.unop.left, ⊤)) →+
      Additive (rootsOfUnity n Γ(V.left, ⊤)) :=
    MonoidHom.toAdditive (restrictRootsOfUnity
      (f.smallEtaleStructureSheafPushforwardHom.hom.app U).hom n)
  ModuleCat.ofHom (X := (smallEtaleMuMod Y n).obj.obj U)
    (Y := (smallEtaleMuMod X n).obj.obj (op V))
    { toFun := φ, map_add' := φ.map_add'
      map_smul' := fun c x ↦ by
        let x' : Additive (rootsOfUnity n Γ(U.unop.left, ⊤)) := x
        change φ (c • x') = c • φ x'
        conv_lhs => rw [zmodLift_eq_natCast c, Nat.cast_smul_eq_nsmul, map_nsmul]
        conv_rhs => rw [zmodLift_eq_natCast c, Nat.cast_smul_eq_nsmul] }

/-- Pushforward morphism $\mu_n \to f_* \mu_n$ in
`Sheaf Y.smallEtaleTopology (ModuleCat (ZModLift n))`. -/
@[expose] def smallEtaleMuModPushforwardHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n] :
    smallEtaleMuMod Y n ⟶
      (f.smallEtalePushforward (ModuleCat.{u} (ZModLift n))).obj (smallEtaleMuMod X n) :=
  ObjectProperty.homMk
    { app U := smallEtaleMuModPushforwardApp f n U
      naturality {U V} h := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        let x' : Additive (rootsOfUnity n Γ(U.unop.left, ⊤)) := x
        apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
        exact congrArg (fun φ : _ →+* _ ↦ φ x'.toMul.1.1)
          (congrArg CommRingCat.Hom.hom
            (f.smallEtaleStructureSheafPushforwardHom.hom.naturality h)) }

private lemma etaleStalk_smallEtaleMuModPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) :
    let φ := ((f.smallEtaleAdjunction (ModuleCat.{u} (ZModLift n))).homEquiv _ _).symm
      (smallEtaleMuModPushforwardHom f n)
    (smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app (smallEtaleMuMod Y n) ≫
      (etaleStalk (ZModLift n) s).map φ ≫
      (etaleStalkMuIso s n (isUnit_natCast_of_hom f hnY)).hom =
    (etaleStalkMuIso (s ≫ f) n hnY).hom := by
  let _ := rootsOfUnityZModModule Ω n
  let hnX := isUnit_natCast_of_hom f hnY
  apply (Scheme.pointSmallEtale (s ≫ f)).presheafFiber_hom_ext; intro U u
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro ζ
  apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
  have hgerm := ConcreteCategory.congr_hom
    (toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map f (ZModLift n) s
      (smallEtaleMuModPushforwardHom f n) U u) ζ
  have hL : (((Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber U u (smallEtaleMuMod Y n).obj ≫
      (smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app (smallEtaleMuMod Y n) ≫
      (etaleStalk (ZModLift n) s).map _ ≫ (etaleStalkMuIso s n hnX).hom) ζ).toMul.1.1 =
      (Scheme.ΓSpecIso (.of Ω)).hom
        (((smallEtaleBaseChangeFiberIso f s).inv.app U u).left.appTop
          ((f.smallEtaleStructureSheafPushforwardHom.hom.app (op U)).hom ζ.toMul.1.1)) :=
    (congrArg (fun a : Additive (rootsOfUnity n Ω) ↦ a.toMul.1.1)
      (congrArg (etaleStalkMuIso s n hnX).hom hgerm)).trans
      (congrArg (fun r : rootsOfUnity n Ω ↦ (r.1 : Ω))
        (etaleStalkMuIso_hom_toPresheafFiber s n hnX (f.smallEtaleBaseChange.obj U)
          ((smallEtaleBaseChangeFiberIso f s).inv.app U u)
          ((smallEtaleMuModPushforwardHom f n).hom.app (op U) ζ)))
  have hR : (((Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber U u (smallEtaleMuMod Y n).obj ≫
      (etaleStalkMuIso (s ≫ f) n hnY).hom) ζ).toMul.1.1 =
      (Scheme.ΓSpecIso (.of Ω)).hom (u.left.appTop ζ.toMul.1.1) :=
    congrArg (fun r : rootsOfUnity n Ω ↦ (r.1 : Ω))
      (etaleStalkMuIso_hom_toPresheafFiber (s ≫ f) n hnY U u ζ)
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [Scheme.Hom.smallEtaleStructureSheafPushforwardHom_app]
  have hcomp : ((smallEtaleBaseChangeFiberIso f s).inv.app U u).left ≫
      ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.fst U.hom f) = u.left :=
    smallEtaleBaseChangeFiberIso_inv_app_left f s U u
  have htop := congrArg (fun g : Spec (.of Ω) ⟶ U.left ↦ g.appTop ζ.toMul.1.1) hcomp
  rw [Scheme.Hom.comp_appTop] at htop; exact congrArg (Scheme.ΓSpecIso (.of Ω)).hom htop

/-- Pullback isomorphism $f^* \mu_n \cong \mu_n$ in `Mod (ZModLift n)` when
$n \in \Gamma(Y, \top)^\times$. -/
def smallEtaleMuModPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (hnY : IsUnit (n : Γ(Y, ⊤))) :
    (f.smallEtalePullback (ModuleCat.{u} (ZModLift n))).obj (smallEtaleMuMod Y n) ≅
      smallEtaleMuMod X n :=
  let φ := ((f.smallEtaleAdjunction (ModuleCat.{u} (ZModLift n))).homEquiv _ _).symm
    (smallEtaleMuModPushforwardHom f n)
  have hφ : IsIso φ := isIso_of_forall_isIso_etaleStalk φ fun Ω _ _ s ↦ by
    have hsq := etaleStalk_smallEtaleMuModPullbackHom f n hnY s
    have h1 : IsIso ((smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app _ ≫
        (etaleStalk (ZModLift n) s).map φ ≫
        (etaleStalkMuIso s n (isUnit_natCast_of_hom f hnY)).hom) := hsq ▸ inferInstance
    have h2 : IsIso ((etaleStalk (ZModLift n) s).map φ ≫
        (etaleStalkMuIso s n (isUnit_natCast_of_hom f hnY)).hom) :=
      IsIso.of_isIso_comp_left ((smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app _) _
    exact IsIso.of_isIso_comp_right _ (etaleStalkMuIso s n (isUnit_natCast_of_hom f hnY)).hom
  @asIso _ _ _ _ φ hφ

/-- Explicit formula for `(smallEtaleMuModPullbackIso f n hnY).hom`. -/
@[simp] lemma smallEtaleMuModPullbackIso_hom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (hnY : IsUnit (n : Γ(Y, ⊤))) :
    (smallEtaleMuModPullbackIso f n hnY).hom =
      ((f.smallEtaleAdjunction (ModuleCat.{u} (ZModLift n))).homEquiv _ _).symm
        (smallEtaleMuModPushforwardHom f n) := by rfl

/-- Geometric stalk identification for `smallEtaleMuModPullbackIso`. -/
lemma etaleStalk_smallEtaleMuModPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (hnY : IsUnit (n : Γ(Y, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    (smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app (smallEtaleMuMod Y n) ≫
      (etaleStalk (ZModLift n) s).map (smallEtaleMuModPullbackIso f n hnY).hom ≫
      (etaleStalkMuIso s n (isUnit_natCast_of_hom f hnY)).hom =
    (etaleStalkMuIso (s ≫ f) n hnY).hom :=
  etaleStalk_smallEtaleMuModPullbackHom f n hnY s

/-- Geometric stalk identification for the unit comparison `η` of `f^*_ét`. -/
lemma etaleStalk_smallEtalePullback_η {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    let _ := (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).leftAdjointOplaxMonoidal
    Functor.LaxMonoidal.ε (etaleStalk Λ (s ≫ f)) ≫
      (smallEtalePullbackStalkIsoMod f Λ s).inv.app (𝟙_ _) ≫
      (etaleStalk Λ s).map (Functor.OplaxMonoidal.η (f.smallEtalePullback (ModuleCat.{u} Λ))) =
    Functor.LaxMonoidal.ε (etaleStalk Λ s) := by
  let _ := (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).leftAdjointOplaxMonoidal
  let _ : (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let _ : (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let U : Y.Etale := Scheme.Etale.mk (𝟙 Y)
  let u : (Scheme.pointSmallEtale (s ≫ f)).fiber.obj U := Over.homMk (s ≫ f) (Category.comp_id _)
  have hgerm := toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map f Λ s
    (Functor.LaxMonoidal.ε (f.smallEtalePushforward (ModuleCat.{u} Λ))) U u
  exact (congrArg (· ≫ _) (toPresheafFiber_ε_sheafToPresheaf Λ (s ≫ f) U u).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hgerm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (ε_sheafToPresheaf_comp_pushforward f Λ U)).trans
          (toPresheafFiber_ε_sheafToPresheaf Λ s (f.smallEtaleBaseChange.obj U) _)))))

/-- Geometric stalk identification for the tensor comparison `δ` of `f^*_ét`. -/
lemma etaleStalk_smallEtalePullback_δ {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (F₁ F₂ : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    let _ := (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).leftAdjointOplaxMonoidal
    Functor.LaxMonoidal.μ (etaleStalk Λ (s ≫ f)) F₁ F₂ ≫
      (smallEtalePullbackStalkIsoMod f Λ s).inv.app (F₁ ⊗ F₂) ≫
      (etaleStalk Λ s).map
        (Functor.OplaxMonoidal.δ (f.smallEtalePullback (ModuleCat.{u} Λ)) F₁ F₂) =
    ((smallEtalePullbackStalkIsoMod f Λ s).inv.app F₁ ⊗ₘ
      (smallEtalePullbackStalkIsoMod f Λ s).inv.app F₂) ≫
      Functor.LaxMonoidal.μ (etaleStalk Λ s)
        ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F₁)
        ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F₂) := by
  let _ := (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).leftAdjointOplaxMonoidal
  let _ : (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let _ : (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let ΦY := Scheme.pointSmallEtale (s ≫ f); let adjF := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let pb := f.smallEtalePullback (ModuleCat.{u} Λ)
  let pf := f.smallEtalePushforward (ModuleCat.{u} Λ)
  have hW (W : Y.Etale) (w : ΦY.fiber.obj W) :
      (ΦY.toPresheafFiber W w F₁.obj ⊗ₘ ΦY.toPresheafFiber W w F₂.obj) ≫
        Functor.LaxMonoidal.μ (etaleStalk Λ (s ≫ f)) F₁ F₂ ≫
        (smallEtalePullbackStalkIsoMod f Λ s).inv.app (F₁ ⊗ F₂) ≫
        (etaleStalk Λ s).map (Functor.OplaxMonoidal.δ pb F₁ F₂) =
      (ΦY.toPresheafFiber W w F₁.obj ⊗ₘ ΦY.toPresheafFiber W w F₂.obj) ≫
        ((smallEtalePullbackStalkIsoMod f Λ s).inv.app F₁ ⊗ₘ
          (smallEtalePullbackStalkIsoMod f Λ s).inv.app F₂) ≫
        Functor.LaxMonoidal.μ (etaleStalk Λ s) (pb.obj F₁) (pb.obj F₂) := by
    let ΦX := Scheme.pointSmallEtale s; let W' := f.smallEtaleBaseChange.obj W
    let w' := (smallEtaleBaseChangeFiberIso f s).inv.app W w
    have hμY := toPresheafFiber_μ_sheafToPresheaf Λ (s ≫ f) W w F₁ F₂
    have hgerm : ΦY.toPresheafFiber W w (F₁ ⊗ F₂).obj ≫
        (smallEtalePullbackStalkIsoMod f Λ s).inv.app (F₁ ⊗ F₂) ≫
        (etaleStalk Λ s).map (Functor.OplaxMonoidal.δ pb F₁ F₂) =
        (adjF.unit.app F₁ ⊗ₘ adjF.unit.app F₂).hom.app (op W) ≫
        (Functor.LaxMonoidal.μ pf (pb.obj F₁) (pb.obj F₂)).hom.app (op W) ≫
        ΦX.toPresheafFiber W' w' (pb.obj F₁ ⊗ pb.obj F₂).obj := by
      have hg := toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map f Λ s
        ((adjF.unit.app F₁ ⊗ₘ adjF.unit.app F₂) ≫
          Functor.LaxMonoidal.μ pf (pb.obj F₁) (pb.obj F₂)) W w
      dsimp only [Functor.id_obj] at hg
      rw [← Adjunction.leftAdjointOplaxMonoidal_δ adjF F₁ F₂] at hg
      exact hg.trans (Category.assoc _ _ _)
    have hnat : (Functor.LaxMonoidal.μ (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
        F₁ F₂).app (op W) ≫ (adjF.unit.app F₁ ⊗ₘ adjF.unit.app F₂).hom.app (op W) =
        ((adjF.unit.app F₁).hom.app (op W) ⊗ₘ (adjF.unit.app F₂).hom.app (op W)) ≫
          (Functor.LaxMonoidal.μ (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
            (pf.obj (pb.obj F₁)) (pf.obj (pb.obj F₂))).app (op W) :=
      congrArg (fun τ ↦ τ.app (op W))
        (Functor.LaxMonoidal.μ_natural (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
          (adjF.unit.app F₁) (adjF.unit.app F₂)).symm
    have hu (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
        (adjF.unit.app G).hom.app (op W) ≫ ΦX.toPresheafFiber W' w' (pb.obj G).obj =
        ΦY.toPresheafFiber W w G.obj ≫ (smallEtalePullbackStalkIsoMod f Λ s).inv.app G := by
      have hg := toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map f Λ s
        (adjF.unit.app G) W w
      dsimp only [Functor.id_obj] at hg
      have hid : (etaleStalk Λ s).map (((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv G
          (pb.obj G)).symm (adjF.unit.app G)) = 𝟙 _ := by
        rw [Adjunction.homEquiv_symm_unit, (etaleStalk Λ s).map_id]
      exact hg.symm.trans (congrArg (ΦY.toPresheafFiber W w G.obj ≫ ·)
        ((congrArg ((smallEtalePullbackStalkIsoMod f Λ s).inv.app G ≫ ·) hid).trans
          (Category.comp_id _)))
    have hstep1 : (ΦY.toPresheafFiber W w F₁.obj ⊗ₘ ΦY.toPresheafFiber W w F₂.obj) ≫
        Functor.LaxMonoidal.μ (etaleStalk Λ (s ≫ f)) F₁ F₂ ≫
        (smallEtalePullbackStalkIsoMod f Λ s).inv.app (F₁ ⊗ F₂) ≫
        (etaleStalk Λ s).map (Functor.OplaxMonoidal.δ pb F₁ F₂) =
        ((Functor.LaxMonoidal.μ (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
          F₁ F₂).app (op W) ≫ (adjF.unit.app F₁ ⊗ₘ adjF.unit.app F₂).hom.app (op W)) ≫
        (Functor.LaxMonoidal.μ pf (pb.obj F₁) (pb.obj F₂)).hom.app (op W) ≫
        ΦX.toPresheafFiber W' w' (pb.obj F₁ ⊗ pb.obj F₂).obj :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hμY.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hgerm).trans (Category.assoc _ _ _).symm)))
    have hstep2 : ((adjF.unit.app F₁).hom.app (op W) ⊗ₘ (adjF.unit.app F₂).hom.app (op W)) ≫
        (ΦX.toPresheafFiber W' w' (pb.obj F₁).obj ⊗ₘ ΦX.toPresheafFiber W' w' (pb.obj F₂).obj) =
        (ΦY.toPresheafFiber W w F₁.obj ⊗ₘ ΦY.toPresheafFiber W w F₂.obj) ≫
          ((smallEtalePullbackStalkIsoMod f Λ s).inv.app F₁ ⊗ₘ
            (smallEtalePullbackStalkIsoMod f Λ s).inv.app F₂) :=
      (tensorHom_comp_tensorHom _ _ _ _).trans
        ((congrArg₂ (· ⊗ₘ ·) (hu F₁) (hu F₂)).trans (tensorHom_comp_tensorHom _ _ _ _).symm)
    have hmid : (Functor.LaxMonoidal.μ (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
          (pf.obj (pb.obj F₁)) (pf.obj (pb.obj F₂))).app (op W) ≫
        (Functor.LaxMonoidal.μ pf (pb.obj F₁) (pb.obj F₂)).hom.app (op W) ≫
        ΦX.toPresheafFiber W' w' (pb.obj F₁ ⊗ pb.obj F₂).obj =
        (ΦX.toPresheafFiber W' w' (pb.obj F₁).obj ⊗ₘ ΦX.toPresheafFiber W' w' (pb.obj F₂).obj) ≫
          Functor.LaxMonoidal.μ (etaleStalk Λ s) (pb.obj F₁) (pb.obj F₂) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (μ_sheafToPresheaf_comp_pushforward f Λ W (pb.obj F₁) (pb.obj F₂))).trans
          (toPresheafFiber_μ_sheafToPresheaf Λ s W' w' (pb.obj F₁) (pb.obj F₂)))
    exact hstep1.trans ((congrArg (· ≫ _) hnat).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hmid).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hstep2).trans (Category.assoc _ _ _))))))
  apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro a b
  obtain ⟨U₁, u₁, x₁, rfl⟩ := ΦY.toPresheafFiber_jointly_surjective (P := F₁.obj) a
  obtain ⟨U₂, u₂, x₂, rfl⟩ := ΦY.toPresheafFiber_jointly_surjective (P := F₂.obj) b
  let e₁ : ΦY.fiber.Elementsᵒᵖ := op (Functor.elementsMk ΦY.fiber U₁ u₁)
  let e₂ : ΦY.fiber.Elementsᵒᵖ := op (Functor.elementsMk ΦY.fiber U₂ u₂)
  let eM := IsFiltered.max e₁ e₂
  let g₁ := (IsFiltered.leftToMax e₁ e₂).unop; let g₂ := (IsFiltered.rightToMax e₁ e₂).unop
  have hx₁ : ΦY.toPresheafFiber U₁ u₁ F₁.obj x₁ =
      ΦY.toPresheafFiber eM.unop.1 eM.unop.2 F₁.obj (F₁.obj.map g₁.1.op x₁) := by
    have hw := ConcreteCategory.congr_hom (ΦY.toPresheafFiber_w g₁.1 eM.unop.2 F₁.obj) x₁
    rw [g₁.2, ConcreteCategory.comp_apply] at hw; exact hw.symm
  have hx₂ : ΦY.toPresheafFiber U₂ u₂ F₂.obj x₂ =
      ΦY.toPresheafFiber eM.unop.1 eM.unop.2 F₂.obj (F₂.obj.map g₂.1.op x₂) := by
    have hw := ConcreteCategory.congr_hom (ΦY.toPresheafFiber_w g₂.1 eM.unop.2 F₂.obj) x₂
    rw [g₂.2, ConcreteCategory.comp_apply] at hw; exact hw.symm
  rw [hx₁, hx₂]
  have h1 := ConcreteCategory.congr_hom (hW eM.unop.1 eM.unop.2)
    (F₁.obj.map g₁.1.op x₁ ⊗ₜ[Λ] F₂.obj.map g₂.1.op x₂)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at h1; exact h1

/-- Strong monoidality of `f.smallEtalePullback (ModuleCat.{u} Λ)` via geometric stalks. -/
scoped instance instMonoidalSmallEtalePullbackMod {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] : (f.smallEtalePullback (ModuleCat.{u} Λ)).Monoidal :=
  let _ := (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).leftAdjointOplaxMonoidal
  have : IsIso (Functor.OplaxMonoidal.η (f.smallEtalePullback (ModuleCat.{u} Λ))) :=
    isIso_of_forall_isIso_etaleStalk _ fun Ω _ _ s ↦ by
      have h1 : IsIso (Functor.LaxMonoidal.ε (etaleStalk Λ (s ≫ f)) ≫
          (smallEtalePullbackStalkIsoMod f Λ s).inv.app (𝟙_ _) ≫
          (etaleStalk Λ s).map
            (Functor.OplaxMonoidal.η (f.smallEtalePullback (ModuleCat.{u} Λ)))) :=
        etaleStalk_smallEtalePullback_η f Λ s ▸ inferInstance
      have h2 : IsIso ((smallEtalePullbackStalkIsoMod f Λ s).inv.app (𝟙_ _) ≫
          (etaleStalk Λ s).map
            (Functor.OplaxMonoidal.η (f.smallEtalePullback (ModuleCat.{u} Λ)))) :=
        IsIso.of_isIso_comp_left (Functor.LaxMonoidal.ε (etaleStalk Λ (s ≫ f))) _
      exact IsIso.of_isIso_comp_left ((smallEtalePullbackStalkIsoMod f Λ s).inv.app (𝟙_ _)) _
  have : ∀ F₁ F₂, IsIso (Functor.OplaxMonoidal.δ (f.smallEtalePullback (ModuleCat.{u} Λ)) F₁ F₂) :=
    fun F₁ F₂ ↦ isIso_of_forall_isIso_etaleStalk _ fun Ω _ _ s ↦ by
      have h1 : IsIso (Functor.LaxMonoidal.μ (etaleStalk Λ (s ≫ f)) F₁ F₂ ≫
          (smallEtalePullbackStalkIsoMod f Λ s).inv.app (F₁ ⊗ F₂) ≫
          (etaleStalk Λ s).map
            (Functor.OplaxMonoidal.δ (f.smallEtalePullback (ModuleCat.{u} Λ)) F₁ F₂)) :=
        etaleStalk_smallEtalePullback_δ f Λ s F₁ F₂ ▸ inferInstance
      have h2 : IsIso ((smallEtalePullbackStalkIsoMod f Λ s).inv.app (F₁ ⊗ F₂) ≫
          (etaleStalk Λ s).map
            (Functor.OplaxMonoidal.δ (f.smallEtalePullback (ModuleCat.{u} Λ)) F₁ F₂)) :=
        IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ (etaleStalk Λ (s ≫ f)) F₁ F₂) _
      exact IsIso.of_isIso_comp_left ((smallEtalePullbackStalkIsoMod f Λ s).inv.app (F₁ ⊗ F₂)) _
  Functor.Monoidal.ofOplaxMonoidal (f.smallEtalePullback (ModuleCat.{u} Λ))

/-- Pullback of a sheaf tensor power along any morphism $f : X \to Y$. -/
@[expose] def smallEtalePullbackSheafTensorPowerIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Λ : Type u} [CommRing Λ] (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    ∀ k : ℕ, (f.smallEtalePullback (ModuleCat.{u} Λ)).obj (sheafTensorPower F k) ≅
      sheafTensorPower ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F) k
  | 0 => (Functor.Monoidal.εIso (f.smallEtalePullback (ModuleCat.{u} Λ))).symm
  | k + 1 =>
      (Functor.Monoidal.μIso (f.smallEtalePullback (ModuleCat.{u} Λ))
        (sheafTensorPower F k) F).symm ≪≫
      whiskerRightIso (smallEtalePullbackSheafTensorPowerIso f F k) _

/-- Functoriality of `sheafTensorPower` on an isomorphism of sheaves. -/
@[expose] def sheafTensorPowerMapIso {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (e : F ≅ G) :
    ∀ k : ℕ, sheafTensorPower F k ≅ sheafTensorPower G k
  | 0 => Iso.refl _
  | k + 1 => tensorIso (sheafTensorPowerMapIso e k) e

/-- Pullback isomorphism $f^* \mu_n^{\otimes i} \cong \mu_n^{\otimes i}$ for all $i \in \mathbb{Z}$
and any morphism $f : X \to Y$ when $n \in \Gamma(Y, \top)^\times$. -/
@[expose] def smallEtaleTateTwistModPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) :
    (f.smallEtalePullback (ModuleCat.{u} (ZModLift n))).obj
        (smallEtaleTateTwistMod Y n i) ≅ smallEtaleTateTwistMod X n i :=
  smallEtalePullbackSheafTensorPowerIso f (smallEtaleMuMod Y n) (tateTwistExponent n i) ≪≫
    sheafTensorPowerMapIso (smallEtaleMuModPullbackIso f n hnY) (tateTwistExponent n i)

/-- Value of `smallEtaleTateTwistModPullbackIso` at twist $0$. -/
@[simp] lemma smallEtaleTateTwistModPullbackIso_zero_hom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) :
    (smallEtaleTateTwistModPullbackIso f n hnY 0).hom =
      (Functor.Monoidal.εIso (f.smallEtalePullback (ModuleCat.{u} (ZModLift n)))).inv :=
  Category.comp_id _

/-- Value of `smallEtaleTateTwistModPullbackIso` at twist $1$. -/
lemma smallEtaleTateTwistModPullbackIso_one_hom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) :
    (smallEtaleTateTwistModPullbackIso f n hnY 1).hom =
      (Functor.Monoidal.μIso (f.smallEtalePullback (ModuleCat.{u} (ZModLift n)))
        (𝟙_ _) (smallEtaleMuMod Y n)).inv ≫
        ((Functor.Monoidal.εIso (f.smallEtalePullback (ModuleCat.{u} (ZModLift n)))).inv ▷ _) ≫
        (𝟙 _ ⊗ₘ (smallEtaleMuModPullbackIso f n hnY).hom) := rfl

/-- Compatibility of `smallEtaleMuModPushforwardHom` with forgetting module structure. -/
lemma smallEtaleMuModPushforwardHom_forget {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n] :
    (sheafCompose Y.smallEtaleTopology
      (forget₂ (ModuleCat.{u} (ZModLift n)) AddCommGrpCat.{u})).map
        (smallEtaleMuModPushforwardHom f n) ≫
      (f.smallEtalePushforward AddCommGrpCat.{u}).map (smallEtaleMuModForgetIso X n).hom =
    (smallEtaleMuModForgetIso Y n).hom ≫ smallEtaleMuPushforwardHom f n := by
  ext U x; rfl

private lemma eq_of_forall_etaleStalk_eq {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} {φ ψ : F ⟶ G}
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      (etaleStalk Λ s).map φ = (etaleStalk Λ s).map ψ) : φ = ψ := by
  ext U x; refine eq_of_forall_toPresheafFiber_eq G U.unop _ _ fun Ω _ _ q ↦ ?_
  have h1 := ConcreteCategory.congr_hom
    ((Scheme.pointSmallEtale (q ≫ U.unop.hom)).toPresheafFiber_naturality φ.hom U.unop
      (Over.homMk q rfl)) x
  have h2 := ConcreteCategory.congr_hom
    ((Scheme.pointSmallEtale (q ≫ U.unop.hom)).toPresheafFiber_naturality ψ.hom U.unop
      (Over.homMk q rfl)) x
  simp only [ConcreteCategory.comp_apply] at h1 h2
  exact h1.symm.trans ((ConcreteCategory.congr_hom (h Ω (q ≫ U.unop.hom)) _).trans h2)

private lemma etaleStalk_smallEtalePullbackSheafTensorPowerIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) : ∀ k : ℕ,
    let pb := f.smallEtalePullback (ModuleCat.{u} Λ)
    (smallEtalePullbackStalkIsoMod f Λ s).inv.app (sheafTensorPower F k) ≫
      (etaleStalk Λ s).map (smallEtalePullbackSheafTensorPowerIso f F k).hom ≫
      (etaleStalkSheafTensorPowerIso s (pb.obj F) k).hom =
    (etaleStalkSheafTensorPowerIso (s ≫ f) F k).hom ≫
      (moduleTensorPowerMapIso ((smallEtalePullbackStalkIsoMod f Λ s).symm.app F) k).hom
  | 0 => by
      change (smallEtalePullbackStalkIsoMod f Λ s).inv.app (𝟙_ _) ≫
          (etaleStalk Λ s).map
            (Functor.Monoidal.εIso (f.smallEtalePullback (ModuleCat.{u} Λ))).inv ≫
          (Functor.Monoidal.εIso (etaleStalk Λ s)).inv =
        (Functor.Monoidal.εIso (etaleStalk Λ (s ≫ f))).inv ≫ 𝟙 (𝟙_ _)
      rw [Category.comp_id, ← cancel_epi (Functor.Monoidal.εIso (etaleStalk Λ (s ≫ f))).hom,
        Iso.hom_inv_id, ← Category.assoc _ _ (Functor.Monoidal.εIso (etaleStalk Λ s)).inv,
        ← Category.assoc (Functor.Monoidal.εIso (etaleStalk Λ (s ≫ f))).hom]
      rw [show (Functor.Monoidal.εIso (etaleStalk Λ (s ≫ f))).hom ≫
          (smallEtalePullbackStalkIsoMod f Λ s).inv.app (𝟙_ _) ≫
          (etaleStalk Λ s).map
            (Functor.Monoidal.εIso (f.smallEtalePullback (ModuleCat.{u} Λ))).inv =
          (Functor.Monoidal.εIso (etaleStalk Λ s)).hom from
        by simpa [Category.assoc] using etaleStalk_smallEtalePullback_η f Λ s, Iso.hom_inv_id]
  | k + 1 => by
      have ih := etaleStalk_smallEtalePullbackSheafTensorPowerIso f Λ s F k
      let pb := f.smallEtalePullback (ModuleCat.{u} Λ)
      let e := smallEtalePullbackStalkIsoMod f Λ s
      change e.inv.app (sheafTensorPower F k ⊗ F) ≫
          (etaleStalk Λ s).map ((Functor.Monoidal.μIso pb (sheafTensorPower F k) F).inv ≫
            ((smallEtalePullbackSheafTensorPowerIso f F k).hom ▷ pb.obj F)) ≫
          ((Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower (pb.obj F) k) (pb.obj F)).inv ≫
            ((etaleStalkSheafTensorPowerIso s (pb.obj F) k).hom ▷ (etaleStalk Λ s).obj (pb.obj F)))
          = ((Functor.Monoidal.μIso (etaleStalk Λ (s ≫ f)) (sheafTensorPower F k) F).inv ≫
            ((etaleStalkSheafTensorPowerIso (s ≫ f) F k).hom ▷ (etaleStalk Λ (s ≫ f)).obj F)) ≫
          ((moduleTensorPowerMapIso (e.symm.app F) k).hom ⊗ₘ e.inv.app F)
      rw [← cancel_epi (Functor.Monoidal.μIso (etaleStalk Λ (s ≫ f)) (sheafTensorPower F k) F).hom]
      simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
      have hδ := etaleStalk_smallEtalePullback_δ f Λ s (sheafTensorPower F k) F
      have hδ' : ∀ {Z : ModuleCat.{u} Λ} (h : _ ⟶ Z),
          (Functor.Monoidal.μIso (etaleStalk Λ (s ≫ f)) (sheafTensorPower F k) F).hom ≫
            e.inv.app (sheafTensorPower F k ⊗ F) ≫
            (etaleStalk Λ s).map (Functor.Monoidal.μIso pb (sheafTensorPower F k) F).inv ≫ h =
          (e.inv.app (sheafTensorPower F k) ⊗ₘ e.inv.app F) ≫
            (Functor.Monoidal.μIso (etaleStalk Λ s) (pb.obj (sheafTensorPower F k)) (pb.obj F)).hom
              ≫ h := fun h ↦ by simpa [Category.assoc] using congrArg (· ≫ h) hδ
      rw [hδ', Functor.Monoidal.μIso_hom, ← Functor.LaxMonoidal.μ_natural_left_assoc,
        ← Functor.Monoidal.μIso_hom, Iso.hom_inv_id_assoc]
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]; rw [ih]; rfl

private lemma etaleStalk_sheafTensorPowerMapIso {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (e : F ≅ G) : ∀ k : ℕ,
    (etaleStalk Λ s).map (sheafTensorPowerMapIso e k).hom ≫
      (etaleStalkSheafTensorPowerIso s G k).hom =
    (etaleStalkSheafTensorPowerIso s F k).hom ≫
      (moduleTensorPowerMapIso ((etaleStalk Λ s).mapIso e) k).hom
  | 0 => by
      change (etaleStalk Λ s).map (𝟙 (𝟙_ _)) ≫ (Functor.Monoidal.εIso (etaleStalk Λ s)).inv =
        (Functor.Monoidal.εIso (etaleStalk Λ s)).inv ≫ 𝟙 (𝟙_ _)
      rw [(etaleStalk Λ s).map_id, Category.id_comp, Category.comp_id]
  | k + 1 => by
      have ih := etaleStalk_sheafTensorPowerMapIso Λ s e k
      change (etaleStalk Λ s).map ((sheafTensorPowerMapIso e k).hom ⊗ₘ e.hom) ≫
          ((Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower G k) G).inv ≫
            ((etaleStalkSheafTensorPowerIso s G k).hom ▷ (etaleStalk Λ s).obj G)) =
        ((Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F k) F).inv ≫
          ((etaleStalkSheafTensorPowerIso s F k).hom ▷ (etaleStalk Λ s).obj F)) ≫
        ((moduleTensorPowerMapIso ((etaleStalk Λ s).mapIso e) k).hom ⊗ₘ (etaleStalk Λ s).map e.hom)
      rw [← cancel_epi (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F k) F).hom]
      simp only [Category.assoc, Functor.Monoidal.μIso_hom]
      rw [← Functor.LaxMonoidal.μ_natural_assoc, ← Functor.Monoidal.μIso_hom,
        ← Functor.Monoidal.μIso_hom, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, ih,
        ← Category.id_comp ((etaleStalk Λ s).map e.hom), ← tensorHom_comp_tensorHom]; rfl

private lemma moduleTensorPowerMapIso_diag' {Λ : Type u} [CommRing Λ] {M N : ModuleCat.{u} Λ}
    (e : M ≅ N) (x : M) : ∀ k : ℕ,
    (moduleTensorPowerMapIso e k).hom (moduleTensorPowerDiag x k) =
      moduleTensorPowerDiag (e.hom x) k
  | 0 => rfl
  | k + 1 => by
      change ((moduleTensorPowerMapIso e k).hom (moduleTensorPowerDiag x k)) ⊗ₜ[Λ] (e.hom x) = _
      rw [moduleTensorPowerMapIso_diag' e x k]; rfl

private lemma moduleTensorPower_eq_smul_diag {Λ : Type u} [CommRing Λ] {M : ModuleCat.{u} Λ}
    (m₀ : M) (hM : ∀ y : M, ∃ c : Λ, y = c • m₀) :
    ∀ (k : ℕ) (x : moduleTensorPower M k), ∃ c : Λ, x = c • moduleTensorPowerDiag m₀ k
  | 0, x => let x' : Λ := x; ⟨x', (mul_one x').symm⟩
  | k + 1, x => by
      have h : ∀ y : (moduleTensorPower M k : Type u) ⊗[Λ] (M : Type u),
          ∃ c : Λ, y = c • (moduleTensorPowerDiag m₀ k ⊗ₜ[Λ] m₀) := fun y ↦
        TensorProduct.inductionOn y (fun a b ↦ by
          obtain ⟨c₁, rfl⟩ := moduleTensorPower_eq_smul_diag m₀ hM k a
          obtain ⟨c₂, rfl⟩ := hM b
          exact ⟨c₁ * c₂, TensorProduct.smul_tmul_smul c₁ c₂ _ _⟩)
          (fun _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [h₁, h₂, add_smul]⟩)
      exact h x

private lemma rootsOfUnity_eq_smul {Ω : Type u} [Field Ω] (n : ℕ) [NeZero n]
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) :
    let _ := rootsOfUnityZModModule Ω n
    ∀ y : ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω)),
      ∃ c : ZModLift n, y = c • Additive.ofMul ζ := by
  dsimp only; let _ := rootsOfUnityZModModule Ω n; intro y
  let y' : Additive (rootsOfUnity n Ω) := y
  have hy : (y'.toMul.1 : Ω) ^ n = 1 :=
    congrArg Units.val ((mem_rootsOfUnity n y'.toMul.1).mp y'.toMul.2)
  obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one hy
  refine ⟨ULift.up (m : ZMod n), Additive.toMul.injective <| Subtype.ext <| Units.ext ?_⟩
  have hsm : ((ULift.up (m : ZMod n) : ZModLift n) • Additive.ofMul ζ).toMul = ζ ^ m := by
    have hc : (ULift.up (m : ZMod n) : ZModLift n) = (m : ZModLift n) := rfl
    rw [hc, Nat.cast_smul_eq_nsmul, toMul_nsmul]; rfl
  rw [hsm]; simpa [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] using hm.symm

private lemma etaleStalk_sheafTensorPowerAddIso_diag {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (x : (etaleStalk Λ s).obj F) (a : ℕ) :
    ∀ b : ℕ,
    (((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ (etaleStalkSheafTensorPowerIso s F b).inv) ≫
      Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a) (sheafTensorPower F b) ≫
      (etaleStalk Λ s).map (sheafTensorPowerAddIso F a b).hom ≫
      (etaleStalkSheafTensorPowerIso s F (a + b)).hom)
      (moduleTensorPowerDiag x a ⊗ₜ[Λ] moduleTensorPowerDiag x b) =
    moduleTensorPowerDiag x (a + b)
  | 0 => by
      change (((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
            (Functor.Monoidal.εIso (etaleStalk Λ s)).hom) ≫
          Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a) (𝟙_ _) ≫
          (etaleStalk Λ s).map (ρ_ (sheafTensorPower F a)).hom ≫
          (etaleStalkSheafTensorPowerIso s F a).hom)
          (moduleTensorPowerDiag x a ⊗ₜ[Λ] (1 : Λ)) = moduleTensorPowerDiag x a
      have hru := Functor.LaxMonoidal.right_unitality (etaleStalk Λ s) (sheafTensorPower F a)
      have h1 : ((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
            (Functor.Monoidal.εIso (etaleStalk Λ s)).hom) ≫
          Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a) (𝟙_ _) ≫
          (etaleStalk Λ s).map (ρ_ (sheafTensorPower F a)).hom ≫
          (etaleStalkSheafTensorPowerIso s F a).hom = (ρ_ _).hom := by
        rw [tensorHom_def, Category.assoc, Functor.Monoidal.εIso_hom,
          ← Category.assoc (Functor.LaxMonoidal.μ (etaleStalk Λ s) _ _),
          ← Category.assoc (_ ◁ _), ← hru, rightUnitor_naturality_assoc, Iso.inv_hom_id,
          Category.comp_id]
      exact (ConcreteCategory.congr_hom h1 _).trans
        ((TensorProduct.rid_tmul (moduleTensorPowerDiag x a) (1 : Λ)).trans (one_smul Λ _))
  | b + 1 => by
      have ih := etaleStalk_sheafTensorPowerAddIso_diag s F x a b
      have hassoc := Functor.LaxMonoidal.associativity (etaleStalk Λ s) (sheafTensorPower F a)
        (sheafTensorPower F b) F
      let G : MonoidalCategory.tensorObj (moduleTensorPower ((etaleStalk Λ s).obj F) a)
          (moduleTensorPower ((etaleStalk Λ s).obj F) b) ⟶
          moduleTensorPower ((etaleStalk Λ s).obj F) (a + b) :=
        ((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
          (etaleStalkSheafTensorPowerIso s F b).inv) ≫
        Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a) (sheafTensorPower F b) ≫
        (etaleStalk Λ s).map (sheafTensorPowerAddIso F a b).hom ≫
        (etaleStalkSheafTensorPowerIso s F (a + b)).hom
      have hgoal : (((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
            (etaleStalkSheafTensorPowerIso s F (b + 1)).inv) ≫
          Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a)
            (sheafTensorPower F (b + 1)) ≫
          (etaleStalk Λ s).map (sheafTensorPowerAddIso F a (b + 1)).hom ≫
          (etaleStalkSheafTensorPowerIso s F (a + (b + 1))).hom :
          MonoidalCategory.tensorObj (moduleTensorPower ((etaleStalk Λ s).obj F) a)
            (MonoidalCategory.tensorObj (moduleTensorPower ((etaleStalk Λ s).obj F) b)
              ((etaleStalk Λ s).obj F)) ⟶
          MonoidalCategory.tensorObj (moduleTensorPower ((etaleStalk Λ s).obj F) (a + b))
            ((etaleStalk Λ s).obj F)) = (α_ _ _ _).inv ≫ (G ▷ _) := by
        change ((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
            (((etaleStalkSheafTensorPowerIso s F b).inv ▷ _) ≫
              (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F b) F).hom)) ≫
          Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a)
            (sheafTensorPower F b ⊗ F) ≫
          (etaleStalk Λ s).map ((α_ _ _ _).inv ≫ ((sheafTensorPowerAddIso F a b).hom ▷ F)) ≫
          ((Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F (a + b)) F).inv ≫
            ((etaleStalkSheafTensorPowerIso s F (a + b)).hom ▷ _)) = (α_ _ _ _).inv ≫ (G ▷ _)
        dsimp only [G]
        have hμl : (etaleStalk Λ s).map ((sheafTensorPowerAddIso F a b).hom ▷ F) ≫
            (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F (a + b)) F).inv =
            (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F a ⊗ sheafTensorPower F b)
              F).inv ≫ ((etaleStalk Λ s).map (sheafTensorPowerAddIso F a b).hom ▷ _) := by
          rw [Iso.comp_inv_eq, Category.assoc]
          exact (Iso.eq_inv_comp _).mpr (Functor.LaxMonoidal.μ_natural_left (etaleStalk Λ s)
            (sheafTensorPowerAddIso F a b).hom F).symm
        have hα : ((etaleStalk Λ s).obj (sheafTensorPower F a) ◁
              Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F b) F) ≫
            Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a)
              (sheafTensorPower F b ⊗ F) ≫
            (etaleStalk Λ s).map (α_ _ _ _).inv ≫
            (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F a ⊗ sheafTensorPower F b)
              F).inv =
            (α_ _ _ _).inv ≫ (Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a)
              (sheafTensorPower F b) ▷ _) := by
          rw [← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, ← cancel_epi (α_ _ _ _).hom,
            Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
          have h := congrArg (· ≫ (etaleStalk Λ s).map (α_ _ _ _).inv) hassoc
          simp only [Category.assoc, ← (etaleStalk Λ s).map_comp, Iso.hom_inv_id,
            (etaleStalk Λ s).map_id, Category.comp_id] at h
          exact h.symm
        have hα_assoc : ∀ {Z : ModuleCat.{u} Λ} (h : _ ⟶ Z),
            ((etaleStalk Λ s).obj (sheafTensorPower F a) ◁
              Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F b) F) ≫
            Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a)
              (sheafTensorPower F b ⊗ F) ≫
            (etaleStalk Λ s).map (α_ _ _ _).inv ≫
            (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F a ⊗ sheafTensorPower F b)
              F).inv ≫ h =
            (α_ _ _ _).inv ≫ (Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a)
              (sheafTensorPower F b) ▷ _) ≫ h := fun h ↦ by
          simpa only [Category.assoc] using congrArg (· ≫ h) hα
        rw [Functor.map_comp, Category.assoc,
          ← Category.assoc ((etaleStalk Λ s).map ((sheafTensorPowerAddIso F a b).hom ▷ F)), hμl]
        have hsplit : (etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
            (((etaleStalkSheafTensorPowerIso s F b).inv ▷ _) ≫
              (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F b) F).hom) =
            ((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
              ((etaleStalkSheafTensorPowerIso s F b).inv ▷ _)) ≫
              ((etaleStalk Λ s).obj (sheafTensorPower F a) ◁
                Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F b) F) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]; rfl
        rw [hsplit]; simp only [Category.assoc]
        rw [hα_assoc, ← tensorHom_id (etaleStalkSheafTensorPowerIso s F b).inv,
          associator_inv_naturality_assoc, tensorHom_id, ← comp_whiskerRight,
          ← comp_whiskerRight, ← comp_whiskerRight]
      have h1 := ConcreteCategory.congr_hom hgoal
        (moduleTensorPowerDiag x a ⊗ₜ[Λ] (moduleTensorPowerDiag x b ⊗ₜ[Λ] x))
      conv_rhs at h1 =>
        rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.associator_inv_apply,
          ModuleCat.MonoidalCategory.whiskerRight_apply]
      exact h1.trans (congrArg (· ⊗ₜ[Λ] x) ih)

private def etaleStalkMuPowIso {S : Scheme.{u}} (n : ℕ) [NeZero n] (hn : IsUnit (n : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (k : ℕ) :
    let _ := rootsOfUnityZModModule Ω n
    (etaleStalk (ZModLift n) s).obj (sheafTensorPower (smallEtaleMuMod S n) k) ≅
      moduleTensorPower (ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))) k :=
  etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) k ≪≫
    moduleTensorPowerMapIso (etaleStalkMuIso s n hn) k

private lemma etaleStalk_muPowAddIso_diag {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (ζ : rootsOfUnity n Ω) (a b : ℕ) :
    let _ := rootsOfUnityZModModule Ω n
    let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
    (((etaleStalkMuPowIso n hn s a).inv ⊗ₘ (etaleStalkMuPowIso n hn s b).inv) ≫
      Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
      (etaleStalk (ZModLift n) s).map (sheafTensorPowerAddIso (smallEtaleMuMod S n) a b).hom ≫
      (etaleStalkMuPowIso n hn s (a + b)).hom)
      (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) a ⊗ₜ[ZModLift n]
        moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) b) =
    moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (a + b) := by
  dsimp only; let _ := rootsOfUnityZModModule Ω n; let e1 := etaleStalkMuIso s n hn
  have hinv (k : ℕ) :
      (moduleTensorPowerMapIso e1 k).inv = (moduleTensorPowerMapIso e1.symm k).hom := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [moduleTensorPowerMapIso_succ, moduleTensorPowerMapIso_succ]
        simp only [tensorIso_inv, tensorIso_hom]; rw [ih]; rfl
  have hdiag := etaleStalk_sheafTensorPowerAddIso_diag s (smallEtaleMuMod S n)
    (e1.inv (Additive.ofMul ζ)) a b
  dsimp only [etaleStalkMuPowIso, Iso.trans_hom, Iso.trans_inv]
  have hl : ((moduleTensorPowerMapIso e1 a).inv ⊗ₘ (moduleTensorPowerMapIso e1 b).inv)
      (moduleTensorPowerDiag (Additive.ofMul ζ) a ⊗ₜ[ZModLift n]
        moduleTensorPowerDiag (Additive.ofMul ζ) b) =
      moduleTensorPowerDiag (e1.inv (Additive.ofMul ζ)) a ⊗ₜ[ZModLift n]
        moduleTensorPowerDiag (e1.inv (Additive.ofMul ζ)) b :=
    congrArg₂ (· ⊗ₜ[ZModLift n] ·)
      ((ConcreteCategory.congr_hom (hinv a) _).trans (moduleTensorPowerMapIso_diag' e1.symm _ a))
      ((ConcreteCategory.congr_hom (hinv b) _).trans (moduleTensorPowerMapIso_diag' e1.symm _ b))
  have hassoc : (((moduleTensorPowerMapIso e1 a).inv ≫
          (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) a).inv) ⊗ₘ
        ((moduleTensorPowerMapIso e1 b).inv ≫
          (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) b).inv)) ≫
      Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
      (etaleStalk (ZModLift n) s).map (sheafTensorPowerAddIso (smallEtaleMuMod S n) a b).hom ≫
      (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) (a + b)).hom ≫
      (moduleTensorPowerMapIso e1 (a + b)).hom =
      ((moduleTensorPowerMapIso e1 a).inv ⊗ₘ (moduleTensorPowerMapIso e1 b).inv) ≫
        (((etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) a).inv ⊗ₘ
            (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) b).inv) ≫
          Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
          (etaleStalk (ZModLift n) s).map (sheafTensorPowerAddIso (smallEtaleMuMod S n) a b).hom ≫
          (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) (a + b)).hom) ≫
        (moduleTensorPowerMapIso e1 (a + b)).hom := by
    rw [← tensorHom_comp_tensorHom_assoc]; simp only [Category.assoc]
  rw [hassoc, ConcreteCategory.comp_apply, hl, ConcreteCategory.comp_apply, hdiag,
    moduleTensorPowerMapIso_diag']
  exact congrArg (moduleTensorPowerDiag · (a + b))
    ((ConcreteCategory.comp_apply e1.inv e1.hom _).symm.trans (by rw [e1.inv_hom_id]; rfl))

private lemma etaleStalk_sheafTensorPowerTotientCancel_inv_diag {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) (m : ℕ) : ∀ q : ℕ,
    let _ := rootsOfUnityZModModule Ω n
    let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
    ((etaleStalkMuPowIso n hn s m).inv ≫
      (etaleStalk (ZModLift n) s).map (sheafTensorPowerTotientCancel S n hn m q).inv ≫
      (etaleStalkMuPowIso n hn s (m + q * Nat.totient n)).hom)
      (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) m) =
    moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (m + q * Nat.totient n)
  | 0 => by
      dsimp only; let _ := rootsOfUnityZModModule Ω n
      let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
      have hcast : ∀ {a : ℕ} (ha : a = m),
          ((etaleStalkMuPowIso n hn s m).inv ≫
            (etaleStalk (ZModLift n) s).map (eqToIso (by rw [ha])).inv ≫
            (etaleStalkMuPowIso n hn s a).hom)
            (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) m) =
          moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) a := by intro a ha; subst ha; simp
      exact hcast (by simp)
  | q + 1 => by
      dsimp only; have ih := etaleStalk_sheafTensorPowerTotientCancel_inv_diag n hn s ζ hζ m q
      dsimp only at ih; let _ := rootsOfUnityZModModule Ω n
      let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
      let k := m + q * Nat.totient n; let Fk := sheafTensorPower (smallEtaleMuMod S n) k
      have hk : k + Nat.totient n = m + (q + 1) * Nat.totient n := by dsimp [k]; ring
      rw [sheafTensorPowerTotientCancel_succ]
      simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Functor.map_comp, Category.assoc]
      have hstep : ((etaleStalkMuPowIso n hn s k).inv ≫
          (etaleStalk (ZModLift n) s).map (ρ_ Fk).inv ≫
          (etaleStalk (ZModLift n) s).map (Fk ◁ (smallEtaleMuPowTotientIso S n hn).hom) ≫
          (etaleStalk (ZModLift n) s).map
            (sheafTensorPowerAddIso (smallEtaleMuMod S n) k (Nat.totient n)).hom ≫
          (etaleStalkMuPowIso n hn s (k + Nat.totient n)).hom)
          (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) k) =
          moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (k + Nat.totient n) := by
        have hru := Functor.LaxMonoidal.right_unitality (etaleStalk (ZModLift n) s) Fk
        have hru_inv : (ρ_ ((etaleStalk (ZModLift n) s).obj Fk)).inv ≫
            ((etaleStalk (ZModLift n) s).obj Fk ◁
              (Functor.Monoidal.εIso (etaleStalk (ZModLift n) s)).hom) ≫
            Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) Fk (𝟙_ _) =
            (etaleStalk (ZModLift n) s).map (ρ_ Fk).inv := by
          rw [← cancel_mono ((etaleStalk (ZModLift n) s).map (ρ_ Fk).hom), Category.assoc,
            Category.assoc, Functor.Monoidal.εIso_hom, ← hru, Iso.inv_hom_id,
            ← (etaleStalk (ZModLift n) s).map_comp, Iso.inv_hom_id,
            (etaleStalk (ZModLift n) s).map_id]
        have hrew : (etaleStalkMuPowIso n hn s k).inv ≫
            (etaleStalk (ZModLift n) s).map (ρ_ Fk).inv ≫
            (etaleStalk (ZModLift n) s).map (Fk ◁ (smallEtaleMuPowTotientIso S n hn).hom) =
            (ρ_ _).inv ≫
              (𝟙 _ ⊗ₘ ((Functor.Monoidal.εIso (etaleStalk (ZModLift n) s)).hom ≫
                (etaleStalk (ZModLift n) s).map (smallEtaleMuPowTotientIso S n hn).hom ≫
                (etaleStalkMuPowIso n hn s (Nat.totient n)).hom)) ≫
              ((etaleStalkMuPowIso n hn s k).inv ⊗ₘ (etaleStalkMuPowIso n hn s (Nat.totient n)).inv)
              ≫ Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ := by
          rw [← hru_inv, Category.assoc, Category.assoc, ← Category.assoc _ (ρ_ _).inv,
            rightUnitor_inv_naturality, Category.assoc,
            ← Functor.LaxMonoidal.μ_natural_right]
          simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
            Category.assoc, Category.comp_id, Category.id_comp, Iso.hom_inv_id, Fk]
        have h1 : (((ρ_ _).inv ≫
            (𝟙 _ ⊗ₘ ((Functor.Monoidal.εIso (etaleStalk (ZModLift n) s)).hom ≫
              (etaleStalk (ZModLift n) s).map (smallEtaleMuPowTotientIso S n hn).hom ≫
              (etaleStalkMuPowIso n hn s (Nat.totient n)).hom)))
            (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) k)) =
            moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) k ⊗ₜ[ZModLift n]
              moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (Nat.totient n) :=
          congrArg (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) k ⊗ₜ[ZModLift n] ·)
            (etaleStalk_smallEtaleMuPowTotientIso_hom S n hn s ζ hζ)
        refine (ConcreteCategory.congr_hom (by
          simpa only [Category.assoc] using congrArg (· ≫ (etaleStalk (ZModLift n) s).map
            (sheafTensorPowerAddIso (smallEtaleMuMod S n) k (Nat.totient n)).hom ≫
            (etaleStalkMuPowIso n hn s (k + Nat.totient n)).hom) hrew : _ =
          ((ρ_ _).inv ≫
              (𝟙 _ ⊗ₘ ((Functor.Monoidal.εIso (etaleStalk (ZModLift n) s)).hom ≫
                (etaleStalk (ZModLift n) s).map (smallEtaleMuPowTotientIso S n hn).hom ≫
                (etaleStalkMuPowIso n hn s (Nat.totient n)).hom))) ≫
            (((etaleStalkMuPowIso n hn s k).inv ⊗ₘ
                (etaleStalkMuPowIso n hn s (Nat.totient n)).inv) ≫
              Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
              (etaleStalk (ZModLift n) s).map
                (sheafTensorPowerAddIso (smallEtaleMuMod S n) k (Nat.totient n)).hom ≫
              (etaleStalkMuPowIso n hn s (k + Nat.totient n)).hom)) _).trans ?_
        rw [ConcreteCategory.comp_apply, h1]
        exact etaleStalk_muPowAddIso_diag n hn s ζ k (Nat.totient n)
      have hcast : ∀ {a : ℕ} (hab : a = k + Nat.totient n),
          ((etaleStalkMuPowIso n hn s k).inv ≫
            (etaleStalk (ZModLift n) s).map (ρ_ Fk).inv ≫
            (etaleStalk (ZModLift n) s).map (Fk ◁ (smallEtaleMuPowTotientIso S n hn).hom) ≫
            (etaleStalk (ZModLift n) s).map
              (sheafTensorPowerAddIso (smallEtaleMuMod S n) k (Nat.totient n)).hom ≫
            (etaleStalk (ZModLift n) s).map (eqToIso (by rw [hab])).inv ≫
            (etaleStalkMuPowIso n hn s a).hom)
            (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) k) =
          moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) a := by
        intro a hab; subst hab; simpa [Category.assoc, Functor.map_id] using hstep
      refine (ConcreteCategory.congr_hom (by
        simp [Category.assoc, Fk, k] : _ =
          ((etaleStalkMuPowIso n hn s m).inv ≫
            (etaleStalk (ZModLift n) s).map (sheafTensorPowerTotientCancel S n hn m q).inv ≫
            (etaleStalkMuPowIso n hn s k).hom) ≫
          ((etaleStalkMuPowIso n hn s k).inv ≫
            (etaleStalk (ZModLift n) s).map (ρ_ Fk).inv ≫
            (etaleStalk (ZModLift n) s).map (Fk ◁ (smallEtaleMuPowTotientIso S n hn).hom) ≫
            (etaleStalk (ZModLift n) s).map
              (sheafTensorPowerAddIso (smallEtaleMuMod S n) k (Nat.totient n)).hom ≫
            (etaleStalk (ZModLift n) s).map (eqToIso (by rw [hk.symm])).inv ≫
            (etaleStalkMuPowIso n hn s (m + (q + 1) * Nat.totient n)).hom)) _).trans ?_
      rw [ConcreteCategory.comp_apply, ih]; exact hcast hk.symm

private lemma etaleStalk_sheafTensorPowerTotientCancel_diag {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) (m q : ℕ) :
    let _ := rootsOfUnityZModModule Ω n
    let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
    ((etaleStalkMuPowIso n hn s (m + q * Nat.totient n)).inv ≫
      (etaleStalk (ZModLift n) s).map (sheafTensorPowerTotientCancel S n hn m q).hom ≫
      (etaleStalkMuPowIso n hn s m).hom)
      (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (m + q * Nat.totient n)) =
    moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) m := by
  dsimp only; let _ := rootsOfUnityZModModule Ω n
  have hinv := etaleStalk_sheafTensorPowerTotientCancel_inv_diag n hn s ζ hζ m q
  dsimp only at hinv
  have hid : ((etaleStalkMuPowIso n hn s m).inv ≫
      (etaleStalk (ZModLift n) s).map (sheafTensorPowerTotientCancel S n hn m q).inv ≫
      (etaleStalkMuPowIso n hn s (m + q * Nat.totient n)).hom) ≫
      ((etaleStalkMuPowIso n hn s (m + q * Nat.totient n)).inv ≫
      (etaleStalk (ZModLift n) s).map (sheafTensorPowerTotientCancel S n hn m q).hom ≫
      (etaleStalkMuPowIso n hn s m).hom) = 𝟙 _ := by
    simp [Category.assoc, ← Functor.map_comp_assoc]
  rw [← hinv, ← ConcreteCategory.comp_apply, hid]; rfl

private lemma etaleStalk_smallEtaleTateTwistModAddIso_gen {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) (i j : ℤ) :
    let _ := rootsOfUnityZModModule Ω n
    let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
    (((etaleStalkMuPowIso n hn s (tateTwistExponent n i)).inv ⊗ₘ
      (etaleStalkMuPowIso n hn s (tateTwistExponent n j)).inv) ≫
      Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) (smallEtaleTateTwistMod S n i)
        (smallEtaleTateTwistMod S n j) ≫
      (etaleStalk (ZModLift n) s).map (smallEtaleTateTwistModAddIso S n hn i j).hom ≫
      (etaleStalkMuPowIso n hn s (tateTwistExponent n (i + j))).hom)
      (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (tateTwistExponent n i) ⊗ₜ[ZModLift n]
        moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (tateTwistExponent n j)) =
    moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (tateTwistExponent n (i + j)) := by
  dsimp only; let _ := rootsOfUnityZModModule Ω n
  let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
  have hadd := etaleStalk_muPowAddIso_diag n hn s ζ (tateTwistExponent n i) (tateTwistExponent n j)
  have hcan := etaleStalk_sheafTensorPowerTotientCancel_diag n hn s ζ hζ
    (tateTwistExponent n (i + j)) (tateTwistQuotient i j)
  dsimp only at hadd hcan; have hexp := tateTwistExponent_add n i j
  change (((etaleStalkMuPowIso n hn s (tateTwistExponent n i)).inv ⊗ₘ
      (etaleStalkMuPowIso n hn s (tateTwistExponent n j)).inv) ≫
      Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s)
        (sheafTensorPower (smallEtaleMuMod S n) (tateTwistExponent n i))
        (sheafTensorPower (smallEtaleMuMod S n) (tateTwistExponent n j)) ≫
      (etaleStalk (ZModLift n) s).map ((sheafTensorPowerAddIso (smallEtaleMuMod S n)
          (tateTwistExponent n i) (tateTwistExponent n j)).hom ≫
        (eqToIso (congrArg _ hexp)).hom ≫
        (sheafTensorPowerTotientCancel S n hn (tateTwistExponent n (i + j))
          (tateTwistQuotient i j)).hom) ≫
      (etaleStalkMuPowIso n hn s (tateTwistExponent n (i + j))).hom) _ = _
  simp only [Functor.map_comp, Category.assoc]
  have hcast : ∀ {b : ℕ} (hab : tateTwistExponent n i + tateTwistExponent n j = b),
      (((etaleStalkMuPowIso n hn s (tateTwistExponent n i)).inv ⊗ₘ
        (etaleStalkMuPowIso n hn s (tateTwistExponent n j)).inv) ≫
        Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
        (etaleStalk (ZModLift n) s).map
          (sheafTensorPowerAddIso (smallEtaleMuMod S n) (tateTwistExponent n i)
            (tateTwistExponent n j)).hom ≫
        (etaleStalk (ZModLift n) s).map (eqToIso (by rw [hab])).hom ≫
        (etaleStalkMuPowIso n hn s b).hom)
        (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (tateTwistExponent n i) ⊗ₜ[ZModLift n]
          moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (tateTwistExponent n j)) =
      moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) b := by
    intro b hab; subst hab; simpa [Category.assoc, Functor.map_id] using hadd
  refine (ConcreteCategory.congr_hom (by
    simp [Category.assoc] : _ =
      (((etaleStalkMuPowIso n hn s (tateTwistExponent n i)).inv ⊗ₘ
          (etaleStalkMuPowIso n hn s (tateTwistExponent n j)).inv) ≫
        Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
        (etaleStalk (ZModLift n) s).map
          (sheafTensorPowerAddIso (smallEtaleMuMod S n) (tateTwistExponent n i)
            (tateTwistExponent n j)).hom ≫
        (etaleStalk (ZModLift n) s).map (eqToIso (congrArg _ hexp)).hom ≫
        (etaleStalkMuPowIso n hn s (tateTwistExponent n (i + j) +
          tateTwistQuotient i j * Nat.totient n)).hom) ≫
      ((etaleStalkMuPowIso n hn s (tateTwistExponent n (i + j) +
          tateTwistQuotient i j * Nat.totient n)).inv ≫
        (etaleStalk (ZModLift n) s).map
          (sheafTensorPowerTotientCancel S n hn (tateTwistExponent n (i + j))
            (tateTwistQuotient i j)).hom ≫
        (etaleStalkMuPowIso n hn s (tateTwistExponent n (i + j))).hom)) _).trans ?_
  rw [ConcreteCategory.comp_apply, hcast hexp]; exact hcan

private lemma etaleStalk_smallEtaleTateTwistModPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (i : ℤ) :
    (smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app (smallEtaleTateTwistMod Y n i) ≫
      (etaleStalk (ZModLift n) s).map (smallEtaleTateTwistModPullbackIso f n hnY i).hom ≫
      (etaleStalkMuPowIso n (isUnit_natCast_of_hom f hnY) s (tateTwistExponent n i)).hom =
    (etaleStalkMuPowIso n hnY (s ≫ f) (tateTwistExponent n i)).hom := by
  let hnX := isUnit_natCast_of_hom f hnY; let k := tateTwistExponent n i
  have hcomp_pow {A B C : ModuleCat.{u} (ZModLift n)} (e₁ : A ≅ B) (e₂ : B ≅ C) (m : ℕ) :
      (moduleTensorPowerMapIso e₁ m).hom ≫ (moduleTensorPowerMapIso e₂ m).hom =
        (moduleTensorPowerMapIso (e₁ ≪≫ e₂) m).hom := by
    induction m with
    | zero => exact Category.comp_id _
    | succ m ih =>
        change ((moduleTensorPowerMapIso e₁ m).hom ⊗ₘ e₁.hom) ≫
            ((moduleTensorPowerMapIso e₂ m).hom ⊗ₘ e₂.hom) =
          (moduleTensorPowerMapIso (e₁ ≪≫ e₂) m).hom ⊗ₘ (e₁.hom ≫ e₂.hom)
        exact (tensorHom_comp_tensorHom _ _ _ _).trans (by rw [ih])
  change (smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app
      (sheafTensorPower (smallEtaleMuMod Y n) k) ≫
      (etaleStalk (ZModLift n) s).map
        ((smallEtalePullbackSheafTensorPowerIso f (smallEtaleMuMod Y n) k).hom ≫
          (sheafTensorPowerMapIso (smallEtaleMuModPullbackIso f n hnY) k).hom) ≫
      ((etaleStalkSheafTensorPowerIso s (smallEtaleMuMod X n) k).hom ≫
        (moduleTensorPowerMapIso (etaleStalkMuIso s n hnX) k).hom) =
    (etaleStalkSheafTensorPowerIso (s ≫ f) (smallEtaleMuMod Y n) k).hom ≫
      (moduleTensorPowerMapIso (etaleStalkMuIso (s ≫ f) n hnY) k).hom
  have h1 := etaleStalk_smallEtalePullbackSheafTensorPowerIso f (ZModLift n) s
    (smallEtaleMuMod Y n) k
  have h2 := etaleStalk_sheafTensorPowerMapIso (ZModLift n) s
    (smallEtaleMuModPullbackIso f n hnY) k
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc _ (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod X n) k).hom, h2]
  simp only [Category.assoc]
  rw [← Category.assoc ((etaleStalk (ZModLift n) s).map _),
    ← Category.assoc ((smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app _),
    ← Category.assoc ((smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app _),
    Category.assoc ((smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app _), h1]
  simp only [Category.assoc]; dsimp only [k]; rw [hcomp_pow, hcomp_pow]
  refine congrArg (fun g ↦ (etaleStalkSheafTensorPowerIso (s ≫ f) (smallEtaleMuMod Y n)
      (tateTwistExponent n i)).hom ≫ (moduleTensorPowerMapIso g (tateTwistExponent n i)).hom)
    (Iso.ext ?_)
  simpa [Category.assoc] using etaleStalk_smallEtaleMuModPullbackIso f n hnY s

/-- Compatibility of `smallEtaleTateTwistModPullbackIso` with the additive law
`smallEtaleTateTwistModAddIso`. -/
theorem smallEtaleTateTwistModPullbackIso_add {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (hnY : IsUnit (n : Γ(Y, ⊤))) (i j : ℤ) :
    let pb := f.smallEtalePullback (ModuleCat.{u} (ZModLift n))
    (Functor.Monoidal.μIso pb (smallEtaleTateTwistMod Y n i) (smallEtaleTateTwistMod Y n j)).hom ≫
      pb.map (smallEtaleTateTwistModAddIso Y n hnY i j).hom ≫
      (smallEtaleTateTwistModPullbackIso f n hnY (i + j)).hom =
    ((smallEtaleTateTwistModPullbackIso f n hnY i).hom ⊗ₘ
      (smallEtaleTateTwistModPullbackIso f n hnY j).hom) ≫
      (smallEtaleTateTwistModAddIso X n (isUnit_natCast_of_hom f hnY) i j).hom := by
  let hnX := isUnit_natCast_of_hom f hnY
  let pb := f.smallEtalePullback (ModuleCat.{u} (ZModLift n))
  refine eq_of_forall_etaleStalk_eq fun Ω _ _ s ↦ ?_
  let _ := rootsOfUnityZModModule Ω n
  let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
  let e := smallEtalePullbackStalkIsoMod f (ZModLift n) s
  let eYi : (etaleStalk (ZModLift n) (s ≫ f)).obj (smallEtaleTateTwistMod Y n i) ≅
      moduleTensorPower M (tateTwistExponent n i) :=
    etaleStalkMuPowIso n hnY (s ≫ f) (tateTwistExponent n i)
  let eYj : (etaleStalk (ZModLift n) (s ≫ f)).obj (smallEtaleTateTwistMod Y n j) ≅
      moduleTensorPower M (tateTwistExponent n j) :=
    etaleStalkMuPowIso n hnY (s ≫ f) (tateTwistExponent n j)
  let eXij : (etaleStalk (ZModLift n) s).obj (smallEtaleTateTwistMod X n (i + j)) ≅
      moduleTensorPower M (tateTwistExponent n (i + j)) :=
    etaleStalkMuPowIso n hnX s (tateTwistExponent n (i + j))
  let eSrc := (tensorIso eYi.symm eYj.symm) ≪≫
    (tensorIso (e.symm.app _) (e.symm.app _)) ≪≫
    Functor.Monoidal.μIso (etaleStalk (ZModLift n) s)
      (pb.obj (smallEtaleTateTwistMod Y n i)) (pb.obj (smallEtaleTateTwistMod Y n j))
  rw [← cancel_epi eSrc.hom, ← cancel_mono eXij.hom]
  have hnΩ : IsUnit (n : Ω) := by
    simpa only [map_natCast] using (hnX.map s.appTop.hom).map (Scheme.ΓSpecIso (.of Ω)).hom.hom
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_of_isSepClosed n hnΩ
  let ζ : rootsOfUnity n Ω := ⟨Units.mk0 ζ₀ (hζ₀.ne_zero (NeZero.ne n)),
    (mem_rootsOfUnity n _).mpr (Units.ext hζ₀.pow_eq_one)⟩
  let z : M := (Additive.ofMul ζ : Additive (rootsOfUnity n Ω))
  have hδ : (e.inv.app (smallEtaleTateTwistMod Y n i) ⊗ₘ e.inv.app (smallEtaleTateTwistMod Y n j)) ≫
      Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫ (etaleStalk (ZModLift n) s).map
        (Functor.LaxMonoidal.μ pb (smallEtaleTateTwistMod Y n i) (smallEtaleTateTwistMod Y n j)) =
      Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) (s ≫ f)) _ _ ≫ e.inv.app _ := by
    rw [← Category.assoc, ← etaleStalk_smallEtalePullback_δ f (ZModLift n) s, Category.assoc,
      Category.assoc, ← (etaleStalk _ s).map_comp,
      show Functor.OplaxMonoidal.δ pb _ _ ≫ Functor.LaxMonoidal.μ pb _ _ = 𝟙 _ from
        Functor.Monoidal.δ_μ pb _ _,
      (etaleStalk _ s).map_id]; exact congrArg (_ ≫ ·) (Category.comp_id _)
  have hL : (eSrc.hom ≫ (etaleStalk (ZModLift n) s).map ((Functor.Monoidal.μIso pb _ _).hom ≫
        pb.map (smallEtaleTateTwistModAddIso Y n hnY i j).hom ≫
        (smallEtaleTateTwistModPullbackIso f n hnY (i + j)).hom) ≫ eXij.hom)
      (moduleTensorPowerDiag z (tateTwistExponent n i) ⊗ₜ[ZModLift n]
        moduleTensorPowerDiag z (tateTwistExponent n j)) =
      moduleTensorPowerDiag z (tateTwistExponent n (i + j)) := by
    have hnat := e.inv.naturality (smallEtaleTateTwistModAddIso Y n hnY i j).hom
    dsimp only [Functor.comp_map] at hnat
    dsimp only [eSrc, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Iso.app_hom]
    simp only [Functor.map_comp, Category.assoc, Functor.Monoidal.μIso_hom]
    rw [← Category.assoc (Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _),
      ← Category.assoc (e.inv.app _ ⊗ₘ e.inv.app _), hδ, Category.assoc,
      ← Category.assoc (e.inv.app _), ← hnat, Category.assoc,
      etaleStalk_smallEtaleTateTwistModPullbackIso f n hnY s (i + j)]
    exact etaleStalk_smallEtaleTateTwistModAddIso_gen n hnY (s ≫ f) ζ hζ₀ i j
  have hR : (eSrc.hom ≫ (etaleStalk (ZModLift n) s).map
        (((smallEtaleTateTwistModPullbackIso f n hnY i).hom ⊗ₘ
          (smallEtaleTateTwistModPullbackIso f n hnY j).hom) ≫
        (smallEtaleTateTwistModAddIso X n hnX i j).hom) ≫ eXij.hom)
      (moduleTensorPowerDiag z (tateTwistExponent n i) ⊗ₜ[ZModLift n]
        moduleTensorPowerDiag z (tateTwistExponent n j)) =
      moduleTensorPowerDiag z (tateTwistExponent n (i + j)) := by
    have hpi (k : ℤ)
        (eYk : (etaleStalk (ZModLift n) (s ≫ f)).obj (smallEtaleTateTwistMod Y n k) ≅
          moduleTensorPower M (tateTwistExponent n k))
        (heYk : eYk = etaleStalkMuPowIso n hnY (s ≫ f) (tateTwistExponent n k)) :
        eYk.inv ≫ e.inv.app (smallEtaleTateTwistMod Y n k) ≫ (etaleStalk (ZModLift n) s).map
          (smallEtaleTateTwistModPullbackIso f n hnY k).hom =
        (etaleStalkMuPowIso n hnX s (tateTwistExponent n k)).inv := by
      let eXk : (etaleStalk (ZModLift n) s).obj (smallEtaleTateTwistMod X n k) ≅
          moduleTensorPower M (tateTwistExponent n k) :=
        etaleStalkMuPowIso n hnX s (tateTwistExponent n k)
      change eYk.inv ≫ _ = eXk.inv; rw [Iso.inv_comp_eq, Iso.eq_comp_inv, Category.assoc]
      subst heYk; exact etaleStalk_smallEtaleTateTwistModPullbackIso f n hnY s k
    dsimp only [eSrc, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Iso.app_hom]
    simp only [Functor.map_comp, Category.assoc, Functor.Monoidal.μIso_hom]
    rw [← Category.assoc (Functor.LaxMonoidal.μ _ _ _), ← Functor.LaxMonoidal.μ_natural]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
    rw [hpi i eYi rfl, hpi j eYj rfl]
    exact etaleStalk_smallEtaleTateTwistModAddIso_gen n hnX s ζ hζ₀ i j
  simp only [Category.assoc]; apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro a b
  obtain ⟨c₁, rfl⟩ := moduleTensorPower_eq_smul_diag z (rootsOfUnity_eq_smul n ζ hζ₀) _ a
  obtain ⟨c₂, rfl⟩ := moduleTensorPower_eq_smul_diag z (rootsOfUnity_eq_smul n ζ hζ₀) _ b
  change (eSrc.hom ≫ (etaleStalk (ZModLift n) s).map _ ≫ eXij.hom) _ =
    (eSrc.hom ≫ (etaleStalk (ZModLift n) s).map _ ≫ eXij.hom) _
  rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, hL, hR]
end MonoidalPullback

end PaperLib
