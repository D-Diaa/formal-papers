module

public import Mathlib.FieldTheory.SeparableClosure
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.AffineComplement
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative

/-!
# Étale Cohomology of Projective Space over Separably Closed Fields

Contravariant functoriality $(f \circ g)^* = g^* \circ f^*$ and thickening invariance of
Tate-twisted small étale cohomology (yielding $\mathbb{P}^0_S$ and $\mathbb{A}^0_R$
unconditionally), the canonical Leray–Hirsch term map $a \mapsto \pi^*(a) \smile \xi^j$ with
$\mathrm{GL}_N(R)$-invariance, and the dimension-induction computation of
$H^q_{\mathrm{ét}}(\mathbb{P}^{N-1}_\Omega, \mu_n^{\otimes i})$ over a separably closed field
$\Omega$ ($n \in \Omega^\times$) with $\mathrm{GL}_N(\Omega)$-triviality and concrete witnesses.
All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `PaperLib.smallEtalePushforwardCompIso`, `PaperLib.smallEtaleTateTwistCohomologyPullback_id`,
  `PaperLib.smallEtaleTateTwistPushforwardHom_comp`,
  `PaperLib.smallEtaleTateTwistCohomologyPullback_comp`,
  `PaperLib.bijective_smallEtaleTateTwistCohomologyPullback_of_isThickening`,
  `PaperLib.projSpaceZeroEtaleCohomologyAddEquiv`, `PaperLib.projSpaceHyperplanePow_gl_invariant`,
  `PaperLib.projSpaceCohomologyTermMap`, `PaperLib.projSpaceCohomologyTermMap_gl_invariant`.
* `PaperLib.IsEtaleAffineAcyclic`, `PaperLib.HasHyperplaneGysin`,
  `PaperLib.projSpaceEtaleCohomologyEvenEquiv`, `PaperLib.subsingleton_projSpaceEtaleCohomology`,
  `PaperLib.projSpaceEtaleCohomology_gl_trivial`, and concrete witnesses over $\mathbb{Q}$,
  $\mathrm{SeparableClosure}(\mathbb{Q})$, and $\mathrm{SeparableClosure}(\mathbb{F}_2)$.
## References
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, LNM **270, 305**, 1972–1973;
  P. Deligne, *SGA 4½*, LNM **569**, 1977; J. S. Milne, *Étale Cohomology*, Ch. VI, §5.
-/
public noncomputable section
open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open scoped TensorProduct PaperLib
universe u
namespace PaperLib

/-! ### 1. Functoriality, Thickening Invariance, and Unconditional $\mathbb{P}^0_S$ -/
section FunctorialityAndBase
/-- Small étale pushforward on abelian sheaves is additive. -/
scoped instance instAdditiveSmallEtalePushforwardAddCommGrp {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (f.smallEtalePushforward AddCommGrpCat.{u}).Additive := by
  have _ : (f.smallEtalePushforward AddCommGrpCat.{u}).IsRightAdjoint :=
    (f.smallEtaleAdjunction AddCommGrpCat.{u}).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _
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
    (n : ℕ) [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (k : ℕ) :
    (etaleStalkSheafTensorPowerIso (s ≫ f) (smallEtaleMuMod Y n) k).inv ≫
      (smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app
        (sheafTensorPower (smallEtaleMuMod Y n) k) ≫
      (etaleStalk (ZModLift n) s).map
        ((smallEtalePullbackSheafTensorPowerIso f (smallEtaleMuMod Y n) k).hom ≫
          (sheafTensorPowerMapIso (smallEtaleMuModPullbackIso f n hnY) k).hom) ≫
      (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod X n) k).hom ≫
      (moduleTensorPowerMapIso (etaleStalkMuIso s n (isUnit_natCast_of_hom f hnY)) k).hom =
    (moduleTensorPowerMapIso (etaleStalkMuIso (s ≫ f) n hnY) k).hom := by
  let pb := f.smallEtalePullback (ModuleCat.{u} (ZModLift n))
  let stX := etaleStalk (ZModLift n) s; let stY := etaleStalk (ZModLift n) (s ≫ f)
  let pbs := smallEtalePullbackStalkIsoMod f (ZModLift n) s
  induction k with
  | zero =>
      change (Functor.Monoidal.εIso stY).hom ≫ pbs.inv.app (𝟙_ _) ≫
        stX.map ((Functor.Monoidal.εIso pb).inv ≫ 𝟙 _) ≫ (Functor.Monoidal.εIso stX).inv ≫ 𝟙 _ = 𝟙 _
      rw [Category.comp_id, Category.comp_id, ← Category.assoc _ _ (Functor.Monoidal.εIso stX).inv,
        ← Category.assoc (Functor.Monoidal.εIso stY).hom]
      have hη : (Functor.Monoidal.εIso stY).hom ≫ pbs.inv.app (𝟙_ _) ≫
          stX.map (Functor.Monoidal.εIso pb).inv = (Functor.Monoidal.εIso stX).hom :=
        etaleStalk_smallEtalePullback_η f (ZModLift n) s
      rw [hη, Iso.hom_inv_id]
  | succ k ih =>
      let μY := smallEtaleMuMod Y n; let μX := smallEtaleMuMod X n
      let G := sheafTensorPower μY k; let Gx := sheafTensorPower μX k
      let ψk := (smallEtalePullbackSheafTensorPowerIso f μY k).hom ≫
        (sheafTensorPowerMapIso (smallEtaleMuModPullbackIso f n hnY) k).hom
      let ψ1 := (smallEtaleMuModPullbackIso f n hnY).hom
      have hδ : (Functor.Monoidal.μIso stY G μY).hom ≫ pbs.inv.app (G ⊗ μY) ≫
          stX.map (Functor.Monoidal.μIso pb G μY).inv = (pbs.inv.app G ⊗ₘ pbs.inv.app μY) ≫
            (Functor.Monoidal.μIso stX (pb.obj G) (pb.obj μY)).hom :=
        etaleStalk_smallEtalePullback_δ f (ZModLift n) s G μY
      have hsucc : (smallEtalePullbackSheafTensorPowerIso f μY (k + 1)).hom ≫
          (sheafTensorPowerMapIso (smallEtaleMuModPullbackIso f n hnY) (k + 1)).hom =
          (Functor.Monoidal.μIso pb G μY).inv ≫ (ψk ⊗ₘ ψ1) := by
        change ((Functor.Monoidal.μIso pb G μY).inv ≫
            ((smallEtalePullbackSheafTensorPowerIso f μY k).hom ▷ pb.obj μY)) ≫
            ((sheafTensorPowerMapIso (smallEtaleMuModPullbackIso f n hnY) k).hom ⊗ₘ ψ1) = _
        rw [Category.assoc, ← MonoidalCategory.tensorHom_id,
          MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
      rw [hsucc]
      change ((etaleStalkSheafTensorPowerIso (s ≫ f) μY k).inv ▷ stY.obj μY) ≫
          (Functor.Monoidal.μIso stY G μY).hom ≫ pbs.inv.app (G ⊗ μY) ≫
          stX.map ((Functor.Monoidal.μIso pb G μY).inv ≫ (ψk ⊗ₘ ψ1)) ≫
          (Functor.Monoidal.μIso stX Gx μX).inv ≫
          ((etaleStalkSheafTensorPowerIso s μX k).hom ▷ stX.obj μX) ≫
          ((moduleTensorPowerMapIso (etaleStalkMuIso s n (isUnit_natCast_of_hom f hnY)) k).hom ⊗ₘ
            (etaleStalkMuIso s n (isUnit_natCast_of_hom f hnY)).hom) =
        ((moduleTensorPowerMapIso (etaleStalkMuIso (s ≫ f) n hnY) k).hom ⊗ₘ
          (etaleStalkMuIso (s ≫ f) n hnY).hom)
      have hδ' := reassoc_of% hδ
      have hμnat : (Functor.Monoidal.μIso stX (pb.obj G) (pb.obj μY)).hom ≫ stX.map (ψk ⊗ₘ ψ1) =
          (stX.map ψk ⊗ₘ stX.map ψ1) ≫ (Functor.Monoidal.μIso stX Gx μX).hom :=
        (Functor.LaxMonoidal.μ_natural stX ψk ψ1).symm
      rw [stX.map_comp]; simp only [Category.assoc, ← MonoidalCategory.tensorHom_id]
      rw [hδ', reassoc_of% hμnat, Iso.hom_inv_id_assoc,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_comp_tensorHom]
      dsimp only [pbs, stX, μY, μX, ψ1]
      simp only [Category.assoc, Category.id_comp]
      rw [ih, etaleStalk_smallEtaleMuModPullbackIso f n hnY s]
private def pullbackIdIsoScheme {X U : Scheme.{u}} (u : U ⟶ X) : pullback u (𝟙 X) ≅ U where
  hom := pullback.fst u (𝟙 X); inv := pullback.lift (𝟙 U) u (by simp)
  hom_inv_id := by apply pullback.hom_ext <;> simp [pullback.condition]
  inv_hom_id := pullback.lift_fst _ _ _
private def baseChangeIdIso (X : Scheme.{u}) : Scheme.Hom.smallEtaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale :=
  NatIso.ofComponents (fun U ↦
      let e := Comma.leftIso ((Scheme.Hom.smallEtaleBaseChangeCompForgetIso (𝟙 X)).app U)
      MorphismProperty.Over.isoMk (e ≪≫ pullbackIdIsoScheme U.hom)
        ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (pullback.condition.trans
          (Category.comp_id _))).trans (Over.w
            ((Scheme.Hom.smallEtaleBaseChangeCompForgetIso (𝟙 X)).hom.app U)))))
    (fun {_ V} h ↦ MorphismProperty.Over.Hom.ext <|
      let hnat := congrArg Over.Hom.left
        ((Scheme.Hom.smallEtaleBaseChangeCompForgetIso (𝟙 X)).hom.naturality h)
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ pullback.fst V.hom (𝟙 X)) hnat).trans <|
        (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
private def pullbackCompIsoScheme {Z X Y U W : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    (u : U ⟶ Y) (w : W ⟶ X) (eF : W ≅ pullback u f) (hwF : eF.hom ≫ pullback.snd u f = w) :
    pullback u (g ≫ f) ≅ pullback w g where
  hom := pullback.lift
    (pullback.lift (pullback.fst u (g ≫ f)) (pullback.snd u (g ≫ f) ≫ g)
      (by rw [Category.assoc, pullback.condition]) ≫ eF.inv)
    (pullback.snd u (g ≫ f))
    (by rw [Category.assoc, ← hwF, Iso.inv_hom_id_assoc, pullback.lift_snd])
  inv := pullback.lift (pullback.fst w g ≫ eF.hom ≫ pullback.fst u f) (pullback.snd w g)
    (by rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc eF.hom, hwF,
      ← Category.assoc, pullback.condition, Category.assoc])
  hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← cancel_mono eF.hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      apply pullback.hom_ext
      · simp [Category.assoc]
      · simp [Category.assoc, hwF, pullback.condition]
    · simp
private lemma pullbackCompIsoScheme_nat {Z X Y U V W_U W_V A_U A_V B_U B_V : Scheme.{u}}
    (g : Z ⟶ X) (f : X ⟶ Y) {u : U ⟶ Y} {v : V ⟶ Y} {wU : W_U ⟶ X} {wV : W_V ⟶ X}
    (h : U ⟶ V) (hh : h ≫ v = u) (kW : W_U ⟶ W_V) (hkW : kW ≫ wV = wU) (kA : A_U ⟶ A_V)
    (kB : B_U ⟶ B_V) (eF_U : W_U ≅ pullback u f) (hwF_U : eF_U.hom ≫ pullback.snd u f = wU)
    (eF_V : W_V ≅ pullback v f) (hwF_V : eF_V.hom ≫ pullback.snd v f = wV)
    (eGF_U : A_U ≅ pullback u (g ≫ f)) (eGF_V : A_V ≅ pullback v (g ≫ f))
    (eG_U : B_U ≅ pullback wU g) (eG_V : B_V ≅ pullback wV g)
    (hGF : kA ≫ eGF_V.hom = eGF_U.hom ≫ pullback.lift (pullback.fst u (g ≫ f) ≫ h)
      (pullback.snd u (g ≫ f)) (by rw [Category.assoc, hh, pullback.condition]))
    (hF : kW ≫ eF_V.hom = eF_U.hom ≫ pullback.lift (pullback.fst u f ≫ h)
      (pullback.snd u f) (by rw [Category.assoc, hh, pullback.condition]))
    (hG : kB ≫ eG_V.hom = eG_U.hom ≫ pullback.lift (pullback.fst wU g ≫ kW)
      (pullback.snd wU g) (by rw [Category.assoc, hkW, pullback.condition])) :
    kA ≫ (eGF_V ≪≫ pullbackCompIsoScheme g f v wV eF_V hwF_V ≪≫ eG_V.symm).hom =
      (eGF_U ≪≫ pullbackCompIsoScheme g f u wU eF_U hwF_U ≪≫ eG_U.symm).hom ≫ kB := by
  dsimp only [Iso.trans_hom, Iso.symm_hom, pullbackCompIsoScheme]
  rw [← cancel_mono eG_V.hom]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hG, Iso.inv_hom_id_assoc, ← Category.assoc kA eGF_V.hom, hGF, Category.assoc]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [← cancel_mono eF_V.hom]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hF, Iso.inv_hom_id_assoc]
    apply pullback.hom_ext <;> simp [Category.assoc]
  · simp [Category.assoc]
private def baseChangeCompIso {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y) :
    (g ≫ f).smallEtaleBaseChange ≅ f.smallEtaleBaseChange ⋙ g.smallEtaleBaseChange :=
  NatIso.ofComponents (fun U ↦
      let eGF := Comma.leftIso ((g ≫ f).smallEtaleBaseChangeCompForgetIso.app U)
      let eF := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)
      let eG := Comma.leftIso (g.smallEtaleBaseChangeCompForgetIso.app _)
      let p := pullbackCompIsoScheme g f U.hom (f.smallEtaleBaseChange.obj U).hom eF
        (Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app U))
      MorphismProperty.Over.isoMk (eGF ≪≫ p ≪≫ eG.symm)
        ((Category.assoc _ _ _).trans <| (Category.assoc _ _ _).trans <|
          (congrArg (eGF.hom ≫ ·) ((Category.assoc _ _ _).trans <|
            (congrArg (p.hom ≫ ·) (Over.w (g.smallEtaleBaseChangeCompForgetIso.inv.app _))).trans
              (pullback.lift_snd _ _ _))).trans
            (Over.w ((g ≫ f).smallEtaleBaseChangeCompForgetIso.hom.app U))))
    (fun {U V} h ↦ MorphismProperty.Over.Hom.ext <|
      let bcF := f.smallEtaleBaseChangeCompForgetIso; let bcG := g.smallEtaleBaseChangeCompForgetIso
      let bcGF := (g ≫ f).smallEtaleBaseChangeCompForgetIso
      pullbackCompIsoScheme_nat g f h.left (MorphismProperty.Over.w h)
        (f.smallEtaleBaseChange.map h).left (MorphismProperty.Over.w _)
        ((g ≫ f).smallEtaleBaseChange.map h).left
        (g.smallEtaleBaseChange.map (f.smallEtaleBaseChange.map h)).left
        (Comma.leftIso (bcF.app U)) (Over.w (bcF.hom.app U)) (Comma.leftIso (bcF.app V))
        (Over.w (bcF.hom.app V)) (Comma.leftIso (bcGF.app U)) (Comma.leftIso (bcGF.app V))
        (Comma.leftIso (bcG.app _)) (Comma.leftIso (bcG.app _))
        (congrArg Over.Hom.left (bcGF.hom.naturality h))
        (congrArg Over.Hom.left (bcF.hom.naturality h))
        (congrArg Over.Hom.left (bcG.hom.naturality _)))
/-- Canonical composition isomorphism
$f_*^{\mathrm{ét}} \circ g_*^{\mathrm{ét}} \cong (f \circ g)_*^{\mathrm{ét}}$
for small étale pushforwards along $g : Z \to X$ and $f : X \to Y$. -/
def smallEtalePushforwardCompIso {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    (A : Type*) [Category.{u} A] :
    g.smallEtalePushforward A ⋙ f.smallEtalePushforward A ≅
      (g ≫ f).smallEtalePushforward A :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ <|
      NatIso.ofComponents (fun U ↦ F.obj.mapIso ((baseChangeCompIso g f).app U.unop).op)
        (fun {_ _} h ↦ ((F.obj.map_comp _ _).symm.trans
          (congrArg (fun k ↦ F.obj.map k.op)
            ((baseChangeCompIso g f).hom.naturality h.unop).symm)).trans (F.obj.map_comp _ _)))
    (fun {_ _} α ↦ by
      ext U; exact (α.hom.naturality ((baseChangeCompIso g f).hom.app U.unop).op).symm)
private def smallEtalePushforwardIdIso (X : Scheme.{u}) (A : Type*) [Category.{u} A] :
    𝟭 (Sheaf X.smallEtaleTopology A) ≅ Scheme.Hom.smallEtalePushforward (𝟙 X) A :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ <|
      NatIso.ofComponents (fun U ↦ F.obj.mapIso ((baseChangeIdIso X).app U.unop).op)
        (fun {_ _} h ↦ ((F.obj.map_comp _ _).symm.trans
          (congrArg (fun k ↦ F.obj.map k.op)
            ((baseChangeIdIso X).hom.naturality h.unop).symm)).trans (F.obj.map_comp _ _)))
    (fun {_ _} α ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
      (α.hom.naturality ((baseChangeIdIso X).hom.app U.unop).op).symm)
private def smallEtalePullbackIdIsoMod (X : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    Scheme.Hom.smallEtalePullback (𝟙 X) (ModuleCat.{u} Λ) ≅
      𝟭 (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  (Scheme.Hom.smallEtaleAdjunction (𝟙 X) (ModuleCat.{u} Λ)).leftAdjointUniq
    (Adjunction.id.ofNatIsoRight (smallEtalePushforwardIdIso X (ModuleCat.{u} Λ)))
private def smallEtalePullbackCompIsoMod {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] :
    f.smallEtalePullback (ModuleCat.{u} Λ) ⋙ g.smallEtalePullback (ModuleCat.{u} Λ) ≅
      (g ≫ f).smallEtalePullback (ModuleCat.{u} Λ) :=
  (((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).comp
    (g.smallEtaleAdjunction (ModuleCat.{u} Λ))).ofNatIsoRight
    (smallEtalePushforwardCompIso g f (ModuleCat.{u} Λ))).leftAdjointUniq
    ((g ≫ f).smallEtaleAdjunction (ModuleCat.{u} Λ))
private lemma eqToHom_pointSmallEtale_fiber_left {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] {s t : Spec (.of Ω) ⟶ X} (hs : s = t) (U : X.Etale)
    (u : (Scheme.pointSmallEtale s).fiber.obj U) :
    ((eqToHom (by rw [hs]) : (Scheme.pointSmallEtale s).fiber.obj U ⟶
      (Scheme.pointSmallEtale t).fiber.obj U) u).left = u.left := by subst hs; rfl
private lemma toPresheafFiber_eqToHom_pointSmallEtale {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s t : Spec (.of Ω) ⟶ X} (hs : s = t) (U : X.Etale)
    (u : (Scheme.pointSmallEtale s).fiber.obj U)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (Scheme.pointSmallEtale t).toPresheafFiber U ((eqToHom (by rw [hs]) :
        (Scheme.pointSmallEtale s).fiber.obj U ⟶ (Scheme.pointSmallEtale t).fiber.obj U) u) F.obj =
      (Scheme.pointSmallEtale s).toPresheafFiber U u F.obj ≫ eqToHom (by rw [hs]) := by
  subst hs; simp
private lemma smallEtalePullbackIdIsoMod_stalk (X : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (smallEtalePullbackStalkIsoMod (𝟙 X) Λ s).inv.app F ≫
      (etaleStalk Λ s).map ((smallEtalePullbackIdIsoMod X Λ).hom.app F) =
      eqToHom (by rw [Category.comp_id]; rfl) := by
  let Φ1 := Scheme.pointSmallEtale (s ≫ 𝟙 X); let Φ2 := Scheme.pointSmallEtale s
  apply Φ1.presheafFiber_hom_ext; intro U u
  have hadj : (((Scheme.Hom.smallEtaleAdjunction (𝟙 X) (ModuleCat.{u} Λ)).homEquiv F F)
      ((smallEtalePullbackIdIsoMod X Λ).hom.app F)).hom.app (op U) =
      F.obj.map ((baseChangeIdIso X).hom.app U).op :=
    (congrArg (fun τ ↦ τ.hom.app (op U)) (Adjunction.homEquiv_leftAdjointUniq_hom_app
      (Scheme.Hom.smallEtaleAdjunction (𝟙 X) (ModuleCat.{u} Λ))
      (Adjunction.id.ofNatIsoRight (smallEtalePushforwardIdIso X (ModuleCat.{u} Λ))) F)).trans
      (Category.id_comp _)
  have h1 := toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map (𝟙 X) Λ s
    (((Scheme.Hom.smallEtaleAdjunction (𝟙 X) (ModuleCat.{u} Λ)).homEquiv F F)
      ((smallEtalePullbackIdIsoMod X Λ).hom.app F)) U u
  rw [Equiv.symm_apply_apply] at h1
  have hstep := Φ2.toPresheafFiber_w ((baseChangeIdIso X).hom.app U)
    ((smallEtaleBaseChangeFiberIso (𝟙 X) s).inv.app U u) F.obj
  refine h1.trans <| ((congrArg (· ≫ _) hadj).trans hstep).trans ?_
  have hmap : Φ2.fiber.map ((baseChangeIdIso X).hom.app U)
      ((smallEtaleBaseChangeFiberIso (𝟙 X) s).inv.app U u) =
      (eqToHom (congrArg (fun t ↦ (Scheme.pointSmallEtale t).fiber.obj U) (Category.comp_id s)) :
        Φ1.fiber.obj U ⟶ Φ2.fiber.obj U) u := by
    apply Over.OverMorphism.ext
    change ((smallEtaleBaseChangeFiberIso (𝟙 X) s).inv.app U u).left ≫
        ((Comma.leftIso ((Scheme.Hom.smallEtaleBaseChangeCompForgetIso (𝟙 X)).app U)).hom ≫
          pullback.fst U.hom (𝟙 X)) = _
    exact (smallEtaleBaseChangeFiberIso_inv_app_left (𝟙 X) s U u).trans
      (eqToHom_pointSmallEtale_fiber_left (Category.comp_id s) U u).symm
  rw [hmap]
  exact toPresheafFiber_eqToHom_pointSmallEtale (Category.comp_id s) U u F
private lemma pullback_fiber_comp_eq {Z X Y U W A B T : Scheme.{u}} {g : Z ⟶ X} {f : X ⟶ Y}
    {u : U ⟶ Y} {wF : W ⟶ X} {uGF : A ⟶ Z} {uG : B ⟶ Z} {s : T ⟶ Z}
    (eF : W ≅ pullback u f) (eG : B ≅ pullback wF g) (eGF : A ≅ pullback u (g ≫ f))
    (a : T ⟶ A) (b : A ⟶ B) (y : T ⟶ B) (x : T ⟶ W) (u' : T ⟶ U)
    (hZ : a ≫ uGF = s) (hZ' : y ≫ uG = s) (hF' : x ≫ wF = s ≫ g)
    (hwF : eF.hom ≫ pullback.snd u f = wF) (hwG : eG.hom ≫ pullback.snd wF g = uG)
    (hwC : b ≫ uG = uGF) (hG_fst : y ≫ eG.hom ≫ pullback.fst wF g = x)
    (hF_fst : x ≫ eF.hom ≫ pullback.fst u f = u')
    (hGF_fst : a ≫ eGF.hom ≫ pullback.fst u (g ≫ f) = u')
    (hcomp : b ≫ eG.hom ≫ pullback.fst wF g ≫ eF.hom ≫ pullback.fst u f =
      eGF.hom ≫ pullback.fst u (g ≫ f)) : a ≫ b = y := by
  rw [← cancel_mono eG.hom]; apply pullback.hom_ext
  · simp only [Category.assoc]; rw [hG_fst, ← cancel_mono eF.hom]; apply pullback.hom_ext
    · simp only [Category.assoc]; rw [hF_fst, hcomp, hGF_fst]
    · simp only [Category.assoc]
      rw [hwF, hF', pullback.condition, ← Category.assoc eG.hom, hwG, ← Category.assoc b, hwC,
        ← Category.assoc a, hZ]
  · simp only [Category.assoc]; rw [hwG, hZ', hwC, hZ]
private lemma pullbackCompIsoScheme_hom_fst {Z X Y U W A B : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    {u : U ⟶ Y} {wF : W ⟶ X} (eF : W ≅ pullback u f) (hwF : eF.hom ≫ pullback.snd u f = wF)
    (eGF : A ≅ pullback u (g ≫ f)) (eG : B ≅ pullback wF g) :
    (eGF.hom ≫ (pullbackCompIsoScheme g f u wF eF hwF).hom ≫ eG.inv) ≫ eG.hom ≫
        pullback.fst wF g ≫ eF.hom ≫ pullback.fst u f =
      eGF.hom ≫ pullback.fst u (g ≫ f) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, pullbackCompIsoScheme,
    pullback.lift_fst_assoc, pullback.lift_fst]
private lemma smallEtalePullbackCompIsoMod_stalk {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Z)
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (smallEtalePullbackStalkIsoMod (g ≫ f) Λ s).inv.app F ≫
      (etaleStalk Λ s).map ((smallEtalePullbackCompIsoMod g f Λ).inv.app F) =
      eqToHom (by rw [Category.assoc]) ≫
        (smallEtalePullbackStalkIsoMod f Λ (s ≫ g)).inv.app F ≫
        (smallEtalePullbackStalkIsoMod g Λ s).inv.app
          ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F) := by
  let ΦY := Scheme.pointSmallEtale (s ≫ (g ≫ f)); let ΦY' := Scheme.pointSmallEtale ((s ≫ g) ≫ f)
  let ΦZ := Scheme.pointSmallEtale s; let pbF := f.smallEtalePullback (ModuleCat.{u} Λ)
  let pbG := g.smallEtalePullback (ModuleCat.{u} Λ)
  let adjF := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let adjG := g.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let adjGF := (g ≫ f).smallEtaleAdjunction (ModuleCat.{u} Λ)
  apply ΦY.presheafFiber_hom_ext; intro U u
  have hadj : adjGF.homEquiv F ((pbF ⋙ pbG).obj F)
      ((smallEtalePullbackCompIsoMod g f Λ).inv.app F) =
      adjF.unit.app F ≫ (f.smallEtalePushforward (ModuleCat.{u} Λ)).map
          (adjG.unit.app (pbF.obj F)) ≫
        (smallEtalePushforwardCompIso g f (ModuleCat.{u} Λ)).hom.app (pbG.obj (pbF.obj F)) := by
    dsimp only [smallEtalePullbackCompIsoMod]
    rw [Adjunction.leftAdjointUniq_inv_app, Adjunction.homEquiv_leftAdjointUniq_hom_app]
    apply Sheaf.hom_ext; apply NatTrans.ext; funext V; rfl
  have h1 := toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map (g ≫ f) Λ s
    (adjGF.homEquiv F ((pbF ⋙ pbG).obj F) ((smallEtalePullbackCompIsoMod g f Λ).inv.app F)) U u
  rw [Equiv.symm_apply_apply] at h1
  let FU := f.smallEtaleBaseChange.obj U; let G := pbG.obj (pbF.obj F)
  let w := (smallEtaleBaseChangeFiberIso (g ≫ f) s).inv.app U u
  have hhadj : ((adjGF.homEquiv F ((pbF ⋙ pbG).obj F)
        ((smallEtalePullbackCompIsoMod g f Λ).inv.app F)).hom.app (op U)) =
      (adjF.unit.app F).hom.app (op U) ≫
        ((f.smallEtalePushforward (ModuleCat.{u} Λ)).map (adjG.unit.app (pbF.obj F))).hom.app
          (op U) ≫ ((smallEtalePushforwardCompIso g f (ModuleCat.{u} Λ)).hom.app G).hom.app
            (op U) := by rw [hadj]; rfl
  have hstep := ΦZ.toPresheafFiber_w ((baseChangeCompIso g f).hom.app U) w G.obj
  have h1' : (Scheme.pointSmallEtale (s ≫ (g ≫ f))).toPresheafFiber U u F.obj ≫
      (smallEtalePullbackStalkIsoMod (g ≫ f) Λ s).inv.app F ≫
      (etaleStalk Λ s).map ((smallEtalePullbackCompIsoMod g f Λ).inv.app F) =
      (adjF.unit.app F).hom.app (op U) ≫
        ((f.smallEtalePushforward (ModuleCat.{u} Λ)).map (adjG.unit.app (pbF.obj F))).hom.app
          (op U) ≫ ΦZ.toPresheafFiber (g.smallEtaleBaseChange.obj FU)
            (ΦZ.fiber.map ((baseChangeCompIso g f).hom.app U) w) G.obj :=
    h1.trans <| (congrArg (· ≫ _) hhadj).trans <| (Category.assoc _ _ _).trans <|
      congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) hstep)
  refine h1'.trans ?_
  let u' : ΦY'.fiber.obj U := (eqToHom (congrArg (fun t ↦ (Scheme.pointSmallEtale t).fiber.obj U)
      (Category.assoc s g f).symm) : ΦY.fiber.obj U ⟶ ΦY'.fiber.obj U) u
  have hfib : ΦZ.fiber.map ((baseChangeCompIso g f).hom.app U) w =
      (smallEtaleBaseChangeFiberIso g s).inv.app FU
        ((smallEtaleBaseChangeFiberIso f (s ≫ g)).inv.app U u') :=
    Over.OverMorphism.ext <|
      let eG := Comma.leftIso (g.smallEtaleBaseChangeCompForgetIso.app FU)
      let eF := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)
      let eGF := Comma.leftIso ((g ≫ f).smallEtaleBaseChangeCompForgetIso.app U)
      pullback_fiber_comp_eq eF eG eGF w.left ((baseChangeCompIso g f).hom.app U).left
        ((smallEtaleBaseChangeFiberIso g s).inv.app FU
          ((smallEtaleBaseChangeFiberIso f (s ≫ g)).inv.app U u')).left
        ((smallEtaleBaseChangeFiberIso f (s ≫ g)).inv.app U u').left u'.left
        (Over.w w) (Over.w _) (Over.w _) (Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app U))
        (Over.w (g.smallEtaleBaseChangeCompForgetIso.hom.app FU))
        (MorphismProperty.Over.w ((baseChangeCompIso g f).hom.app U))
        (smallEtaleBaseChangeFiberIso_inv_app_left g s FU _)
        (smallEtaleBaseChangeFiberIso_inv_app_left f (s ≫ g) U u')
        ((smallEtaleBaseChangeFiberIso_inv_app_left (g ≫ f) s U u).trans
          (eqToHom_pointSmallEtale_fiber_left (Category.assoc s g f).symm U u).symm)
        (pullbackCompIsoScheme_hom_fst g f eF
          (Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app U)) eGF eG)
  have hUnit {A B : Scheme.{u}} (u : A ⟶ B) (t : Spec (.of Ω) ⟶ A)
      (H : Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) (V : B.Etale)
      (v : (Scheme.pointSmallEtale (t ≫ u)).fiber.obj V) :
      (Scheme.pointSmallEtale (t ≫ u)).toPresheafFiber V v H.obj ≫
        (smallEtalePullbackStalkIsoMod u Λ t).inv.app H =
        ((u.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app H).hom.app (op V) ≫
          (Scheme.pointSmallEtale t).toPresheafFiber (u.smallEtaleBaseChange.obj V)
            ((smallEtaleBaseChangeFiberIso u t).inv.app V v)
            ((u.smallEtalePullback (ModuleCat.{u} Λ)).obj H).obj := by
    let adj := u.smallEtaleAdjunction (ModuleCat.{u} Λ)
    have h := toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map u Λ t (adj.unit.app H) V v
    have hid : (adj.homEquiv _ _).symm (adj.unit.app H) =
        𝟙 ((u.smallEtalePullback (ModuleCat.{u} Λ)).obj H) :=
      (adj.homEquiv _ _).injective <| (Equiv.apply_symm_apply _ _).trans <|
        ((Category.comp_id _).symm.trans <| congrArg (adj.unit.app H ≫ ·)
          (CategoryTheory.Functor.map_id (u.smallEtalePushforward (ModuleCat.{u} Λ))
            ((u.smallEtalePullback (ModuleCat.{u} Λ)).obj H)).symm).trans
          (adj.homEquiv_unit H _ (𝟙 _)).symm
    exact ((Category.comp_id _).symm.trans <| congrArg (_ ≫ ·)
      ((CategoryTheory.Functor.map_id (etaleStalk Λ t) _).symm.trans <|
        congrArg (etaleStalk Λ t).map hid.symm)).trans <| (Category.assoc _ _ _).trans h
  have h2' := hUnit g s (pbF.obj F) FU ((smallEtaleBaseChangeFiberIso f (s ≫ g)).inv.app U u')
  have h3' := hUnit f (s ≫ g) F U u'
  have hEq := toPresheafFiber_eqToHom_pointSmallEtale (Category.assoc s g f).symm U u F
  exact (congrArg (_ ≫ ·) ((congrArg (fun x ↦
      ((f.smallEtalePushforward (ModuleCat.{u} Λ)).map (adjG.unit.app (pbF.obj F))).hom.app
        (op U) ≫ ΦZ.toPresheafFiber _ x G.obj) hfib).trans h2'.symm)).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h3'.symm).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (· ≫ _) hEq).trans (Category.assoc _ _ _)
private lemma monoidal_εIso_comp_eqToHom {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s t : Spec (.of Ω) ⟶ X} (hs : s = t) :
    (Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
      eqToHom (by rw [hs] : (etaleStalk Λ s).obj (𝟙_ _) = (etaleStalk Λ t).obj (𝟙_ _)) =
      (Functor.Monoidal.εIso (etaleStalk Λ t)).hom := by subst hs; simp
private lemma etaleStalkSheafTensorPowerIso_id_eqToHom {X : Scheme.{u}} (n : ℕ) [NeZero n]
    (hnX : IsUnit (n : Γ(X, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s t : Spec (.of Ω) ⟶ X} (hs : s = t) (k : ℕ) :
    (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod X n) k).inv ≫
      eqToHom (by rw [hs] : (etaleStalk (ZModLift n) s).obj
          (sheafTensorPower (smallEtaleMuMod X n) k) =
        (etaleStalk (ZModLift n) t).obj (sheafTensorPower (smallEtaleMuMod X n) k)) ≫
      (etaleStalkSheafTensorPowerIso t (smallEtaleMuMod X n) k).hom ≫
      (moduleTensorPowerMapIso (etaleStalkMuIso t n hnX) k).hom =
    (moduleTensorPowerMapIso (etaleStalkMuIso s n hnX) k).hom := by subst hs; simp
private lemma etaleStalkSheafTensorPowerIso_comp_eqToHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (n : ℕ) [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s : Spec (.of Ω) ⟶ X} {t : Spec (.of Ω) ⟶ Y} (hs : t = s ≫ f) (k : ℕ) :
    (etaleStalkSheafTensorPowerIso t (smallEtaleMuMod Y n) k).inv ≫
      eqToHom (by rw [hs] : (etaleStalk (ZModLift n) t).obj
          (sheafTensorPower (smallEtaleMuMod Y n) k) =
        (etaleStalk (ZModLift n) (s ≫ f)).obj (sheafTensorPower (smallEtaleMuMod Y n) k)) ≫
      (smallEtalePullbackStalkIsoMod f (ZModLift n) s).inv.app
        (sheafTensorPower (smallEtaleMuMod Y n) k) ≫
      (etaleStalk (ZModLift n) s).map
        ((smallEtalePullbackSheafTensorPowerIso f (smallEtaleMuMod Y n) k).hom ≫
          (sheafTensorPowerMapIso (smallEtaleMuModPullbackIso f n hnY) k).hom) ≫
      (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod X n) k).hom ≫
      (moduleTensorPowerMapIso (etaleStalkMuIso s n (isUnit_natCast_of_hom f hnY)) k).hom =
    (moduleTensorPowerMapIso (etaleStalkMuIso t n hnY) k).hom := by
  subst hs; simpa only [eqToHom_refl, Category.id_comp] using
    etaleStalk_smallEtalePullbackSheafTensorPowerIso f n hnY s k
/-- Pulling back Tate-twisted cohomology along the identity morphism is the identity. -/
@[simp]
theorem smallEtaleTateTwistCohomologyPullback_id (X : Scheme.{u}) (n : ℕ) [NeZero n]
    (hnX : IsUnit (n : Γ(X, ⊤))) (i : ℤ) (q : ℕ) (α : (smallEtaleTateTwist X n i).H q) :
    smallEtaleTateTwistCohomologyPullback (𝟙 X) n hnX i q α = α := by
  let Λ := ZModLift.{u} n
  let pb := Scheme.Hom.smallEtalePullback (𝟙 X) (ModuleCat.{u} Λ)
  let eId := smallEtalePullbackIdIsoMod X Λ
  apply (forgetModuleExtAddEquiv X Λ (smallEtaleTateTwistMod X n i) q).symm.injective
  rw [forgetModuleExtAddEquiv_smallEtaleTateTwistPullback]
  have h1 : (smallEtaleTateTwistModPullbackIso (𝟙 X) n hnX i).hom =
      eId.hom.app (smallEtaleTateTwistMod X n i) := by
    let k := tateTwistExponent n i
    change (smallEtalePullbackSheafTensorPowerIso (𝟙 X) (smallEtaleMuMod X n) k).hom ≫
        (sheafTensorPowerMapIso (smallEtaleMuModPullbackIso (𝟙 X) n hnX) k).hom =
      (smallEtalePullbackIdIsoMod X (ZModLift n)).hom.app (sheafTensorPower (smallEtaleMuMod X n) k)
    apply eq_of_forall_etaleStalk_eq; intro Ω _ _ s
    have hst := etaleStalk_smallEtalePullbackSheafTensorPowerIso (𝟙 X) n hnX s k
    have hid := smallEtalePullbackIdIsoMod_stalk X (ZModLift n) s
      (sheafTensorPower (smallEtaleMuMod X n) k)
    apply (cancel_epi ((smallEtalePullbackStalkIsoMod (𝟙 X) (ZModLift n) s).inv.app _)).mp
    apply (cancel_epi ((etaleStalkSheafTensorPowerIso (s ≫ 𝟙 X) (smallEtaleMuMod X n) k).inv)).mp
    apply (cancel_mono ((etaleStalkSheafTensorPowerIso s (smallEtaleMuMod X n) k).hom ≫
      (moduleTensorPowerMapIso (etaleStalkMuIso s n (isUnit_natCast_of_hom (𝟙 X) hnX)) k).hom)).mp
    simp only [Category.assoc]
    rw [hst, ← Category.assoc ((smallEtalePullbackStalkIsoMod (𝟙 X) (ZModLift n) s).inv.app _), hid]
    exact (etaleStalkSheafTensorPowerIso_id_eqToHom n hnX (Category.comp_id s) k).symm
  have hunit : (Functor.Monoidal.εIso pb).hom ≫ eId.hom.app (𝟙_ _) = 𝟙 _ := by
    apply eq_of_forall_etaleStalk_eq; intro Ω _ _ s
    have hη := etaleStalk_smallEtalePullback_η (𝟙 X) Λ s
    have hid := smallEtalePullbackIdIsoMod_stalk X Λ s (𝟙_ _)
    change (Functor.Monoidal.εIso (etaleStalk Λ (s ≫ 𝟙 X))).hom ≫
        (smallEtalePullbackStalkIsoMod (𝟙 X) Λ s).inv.app (𝟙_ _) ≫
        (etaleStalk Λ s).map (Functor.Monoidal.εIso pb).inv =
      (Functor.Monoidal.εIso (etaleStalk Λ s)).hom at hη
    rw [Functor.map_comp, CategoryTheory.Functor.map_id,
      ← cancel_epi (Functor.Monoidal.εIso (etaleStalk Λ s)).hom]
    conv_lhs => rw [← hη]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, hid]
    exact (monoidal_εIso_comp_eqToHom Λ (Category.comp_id s)).trans (Category.comp_id _).symm
  rw [h1, Ext.mapExactFunctor_comp_mk₀_natTransApp _ eId.hom, Ext.id_mapExactFunctor,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hunit, Ext.mk₀_id_comp]
private lemma smallEtaleTateTwistModPullbackIso_comp {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    (n : ℕ) [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) :
    (smallEtalePullbackCompIsoMod g f (ZModLift.{u} n)).inv.app (smallEtaleTateTwistMod Y n i) ≫
      (g.smallEtalePullback (ModuleCat.{u} (ZModLift.{u} n))).map
        (smallEtaleTateTwistModPullbackIso f n hnY i).hom ≫
      (smallEtaleTateTwistModPullbackIso g n (isUnit_natCast_of_hom f hnY) i).hom =
      (smallEtaleTateTwistModPullbackIso (g ≫ f) n hnY i).hom := by
  let hnX := isUnit_natCast_of_hom f hnY; let k := tateTwistExponent n i
  change (smallEtalePullbackCompIsoMod g f (ZModLift n)).inv.app
      (sheafTensorPower (smallEtaleMuMod Y n) k) ≫
    (g.smallEtalePullback (ModuleCat.{u} (ZModLift n))).map
      ((smallEtalePullbackSheafTensorPowerIso f (smallEtaleMuMod Y n) k).hom ≫
        (sheafTensorPowerMapIso (smallEtaleMuModPullbackIso f n hnY) k).hom) ≫
    ((smallEtalePullbackSheafTensorPowerIso g (smallEtaleMuMod X n) k).hom ≫
      (sheafTensorPowerMapIso (smallEtaleMuModPullbackIso g n hnX) k).hom) =
    (smallEtalePullbackSheafTensorPowerIso (g ≫ f) (smallEtaleMuMod Y n) k).hom ≫
      (sheafTensorPowerMapIso (smallEtaleMuModPullbackIso (g ≫ f) n hnY) k).hom
  apply eq_of_forall_etaleStalk_eq; intro Ω _ _ s
  have hstG := etaleStalk_smallEtalePullbackSheafTensorPowerIso g n hnX s k
  have hstGF := etaleStalk_smallEtalePullbackSheafTensorPowerIso (g ≫ f) n hnY s k
  have hcmp := smallEtalePullbackCompIsoMod_stalk g f (ZModLift n) s
    (sheafTensorPower (smallEtaleMuMod Y n) k)
  apply (cancel_epi ((smallEtalePullbackStalkIsoMod (g ≫ f) (ZModLift n) s).inv.app _)).mp
  apply (cancel_epi ((etaleStalkSheafTensorPowerIso (s ≫ (g ≫ f)) (smallEtaleMuMod Y n) k).inv)).mp
  apply (cancel_mono ((etaleStalkSheafTensorPowerIso s (smallEtaleMuMod Z n) k).hom ≫
    (moduleTensorPowerMapIso (etaleStalkMuIso s n (isUnit_natCast_of_hom (g ≫ f) hnY)) k).hom)).mp
  simp only [Category.assoc]
  rw [hstGF, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc ((smallEtalePullbackStalkIsoMod (g ≫ f) (ZModLift n) s).inv.app _),
    hcmp, Category.assoc (eqToHom _),
    Category.assoc ((smallEtalePullbackStalkIsoMod f (ZModLift n) (s ≫ g)).inv.app _),
    ← Functor.comp_map (g.smallEtalePullback (ModuleCat.{u} (ZModLift n)))
      (etaleStalk (ZModLift n) s),
    ← (smallEtalePullbackStalkIsoMod g (ZModLift n) s).inv.naturality_assoc]
  have hstG' : (smallEtalePullbackStalkIsoMod g (ZModLift n) s).inv.app
        (sheafTensorPower (smallEtaleMuMod X n) k) ≫
      (etaleStalk (ZModLift n) s).map
        ((smallEtalePullbackSheafTensorPowerIso g (smallEtaleMuMod X n) k).hom ≫
          (sheafTensorPowerMapIso (smallEtaleMuModPullbackIso g n hnX) k).hom) ≫
      (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod Z n) k).hom ≫
      (moduleTensorPowerMapIso (etaleStalkMuIso s n (isUnit_natCast_of_hom (g ≫ f) hnY)) k).hom =
      (etaleStalkSheafTensorPowerIso (s ≫ g) (smallEtaleMuMod X n) k).hom ≫
      (moduleTensorPowerMapIso (etaleStalkMuIso (s ≫ g) n hnX) k).hom := by
    rw [← cancel_epi ((etaleStalkSheafTensorPowerIso (s ≫ g) (smallEtaleMuMod X n) k).inv),
      Iso.inv_hom_id_assoc]; exact hstG
  rw [hstG']
  exact etaleStalkSheafTensorPowerIso_comp_eqToHom f n hnY (Category.assoc s g f).symm k
/-- Composition compatibility of `smallEtaleTateTwistPushforwardHom` along composable morphisms
$g : Z \to X$ and $f : X \to Y$. -/
theorem smallEtaleTateTwistPushforwardHom_comp {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    (n : ℕ) [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) :
    smallEtaleTateTwistPushforwardHom f n hnY i ≫
      (f.smallEtalePushforward AddCommGrpCat.{u}).map
        (smallEtaleTateTwistPushforwardHom g n (isUnit_natCast_of_hom f hnY) i) ≫
      (smallEtalePushforwardCompIso g f AddCommGrpCat.{u}).hom.app (smallEtaleTateTwist Z n i) =
      smallEtaleTateTwistPushforwardHom (g ≫ f) n hnY i := by
  let Λ := ZModLift.{u} n; let hnX := isUnit_natCast_of_hom f hnY
  let MY := smallEtaleTateTwistMod Y n i; let adjF := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let adjG := g.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let adjGF := (g ≫ f).smallEtaleAdjunction (ModuleCat.{u} Λ)
  let pfF := f.smallEtalePushforward (ModuleCat.{u} Λ)
  let pfCompMod := smallEtalePushforwardCompIso g f (ModuleCat.{u} Λ)
  have hMod : adjF.homEquiv _ _ (smallEtaleTateTwistModPullbackIso f n hnY i).hom ≫
      pfF.map (adjG.homEquiv _ _ (smallEtaleTateTwistModPullbackIso g n hnX i).hom) ≫
      pfCompMod.hom.app (smallEtaleTateTwistMod Z n i) =
      adjGF.homEquiv _ _ (smallEtaleTateTwistModPullbackIso (g ≫ f) n hnY i).hom := by
    rw [← smallEtaleTateTwistModPullbackIso_comp g f n hnY i]
    have hadj : adjGF.homEquiv MY
        ((f.smallEtalePullback (ModuleCat.{u} Λ) ⋙ g.smallEtalePullback (ModuleCat.{u} Λ)).obj MY)
        ((smallEtalePullbackCompIsoMod g f Λ).inv.app MY) =
        adjF.unit.app MY ≫ pfF.map (adjG.unit.app ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj
          MY)) ≫ pfCompMod.hom.app ((g.smallEtalePullback (ModuleCat.{u} Λ)).obj
            ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj MY)) := by
      dsimp only [smallEtalePullbackCompIsoMod]
      rw [Adjunction.leftAdjointUniq_inv_app, Adjunction.homEquiv_leftAdjointUniq_hom_app]
      apply Sheaf.hom_ext; apply NatTrans.ext; funext V; rfl
    have hnat : (smallEtaleTateTwistModPullbackIso f n hnY i).hom ≫
        adjG.unit.app (smallEtaleTateTwistMod X n i) =
        adjG.unit.app ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj MY) ≫
          (g.smallEtalePushforward (ModuleCat.{u} Λ)).map
            ((g.smallEtalePullback (ModuleCat.{u} Λ)).map
              (smallEtaleTateTwistModPullbackIso f n hnY i).hom) :=
      adjG.unit.naturality (smallEtaleTateTwistModPullbackIso f n hnY i).hom
    rw [adjGF.homEquiv_naturality_right, hadj, Category.assoc, Category.assoc,
      ← pfCompMod.hom.naturality, Functor.comp_map, ← pfF.map_comp_assoc,
      adjF.homEquiv_unit, adjG.homEquiv_unit, Category.assoc]
    dsimp only [pfF]
    rw [← (f.smallEtalePushforward (ModuleCat.{u} Λ)).map_comp_assoc, Functor.map_comp,
      ← (f.smallEtalePushforward (ModuleCat.{u} Λ)).map_comp, reassoc_of% hnat,
      ← (g.smallEtalePushforward (ModuleCat.{u} Λ)).map_comp]
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  let fg := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  have h1 := congrArg (fun m ↦ fg.map (m.hom.app U)) hMod
  change (fg.map ((adjF.homEquiv _ _ (smallEtaleTateTwistModPullbackIso f n hnY i).hom).hom.app
        U) ≫ 𝟙 _) ≫
      (fg.map ((pfF.map (adjG.homEquiv _ _
        (smallEtaleTateTwistModPullbackIso g n hnX i).hom)).hom.app U) ≫ 𝟙 _) ≫
      fg.map ((pfCompMod.hom.app (smallEtaleTateTwistMod Z n i)).hom.app U) =
    fg.map ((adjGF.homEquiv _ _
        (smallEtaleTateTwistModPullbackIso (g ≫ f) n hnY i).hom).hom.app U) ≫ 𝟙 _
  simp only [Category.comp_id, ← Functor.map_comp]; exact h1
private lemma extPullbackCompCore {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [HasExt.{u} C] [HasExt.{u} D] [HasExt.{u} E]
    (pbF : C ⥤ D) (pbG : D ⥤ E) (pbGF : C ⥤ E)
    [pbF.Additive] [PreservesFiniteLimits pbF] [PreservesFiniteColimits pbF]
    [pbG.Additive] [PreservesFiniteLimits pbG] [PreservesFiniteColimits pbG]
    [pbGF.Additive] [PreservesFiniteLimits pbGF] [PreservesFiniteColimits pbGF]
    (eComp : pbF ⋙ pbG ≅ pbGF) {OneC M_C : C} {OneD M_D : D} {OneE M_E : E}
    (εF : OneD ⟶ pbF.obj OneC) (εG : OneE ⟶ pbG.obj OneD) (εGF : OneE ⟶ pbGF.obj OneC)
    (φF : pbF.obj M_C ⟶ M_D) (φG : pbG.obj M_D ⟶ M_E) (φGF : pbGF.obj M_C ⟶ M_E)
    (hunit : εGF ≫ eComp.inv.app OneC = εG ≫ pbG.map εF)
    (hφ : eComp.inv.app M_C ≫ pbG.map φF ≫ φG = φGF) {q : ℕ} (x : Ext.{u} OneC M_C q) :
    (Ext.mk₀ εGF).comp ((x.mapExactFunctor pbGF).comp (Ext.mk₀ φGF) (add_zero q)) (zero_add q) =
      (Ext.mk₀ εG).comp ((((Ext.mk₀ εF).comp ((x.mapExactFunctor pbF).comp (Ext.mk₀ φF)
        (add_zero q)) (zero_add q)).mapExactFunctor pbG).comp (Ext.mk₀ φG) (add_zero q))
        (zero_add q) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (pbG.map εF)),
    Ext.comp_assoc_of_third_deg_zero ((x.mapExactFunctor pbF).mapExactFunctor pbG),
    Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ εG), Ext.mk₀_comp_mk₀,
    ← hunit, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ εGF),
    ← Ext.comp_mapExactFunctor, ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (eComp.inv.app OneC)),
    ← Ext.mapExactFunctor_comp_mk₀_natTransApp x eComp.inv,
    Ext.comp_assoc_of_third_deg_zero (x.mapExactFunctor pbGF), Ext.mk₀_comp_mk₀, hφ]
/-- Contravariant functoriality $(f \circ g)^* = g^* \circ f^*$ of Tate-twisted étale
cohomology pullback in every degree $q \in \mathbb{N}$ and twist $i \in \mathbb{Z}$. -/
theorem smallEtaleTateTwistCohomologyPullback_comp {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    (n : ℕ) [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) (q : ℕ)
    (α : (smallEtaleTateTwist Y n i).H q) :
    smallEtaleTateTwistCohomologyPullback (g ≫ f) n hnY i q α =
      smallEtaleTateTwistCohomologyPullback g n (isUnit_natCast_of_hom f hnY) i q
        (smallEtaleTateTwistCohomologyPullback f n hnY i q α) := by
  let Λ := ZModLift.{u} n; let pbF := f.smallEtalePullback (ModuleCat.{u} Λ)
  let pbG := g.smallEtalePullback (ModuleCat.{u} Λ)
  let pbGF := (g ≫ f).smallEtalePullback (ModuleCat.{u} Λ)
  let eComp := smallEtalePullbackCompIsoMod g f Λ; let hnX := isUnit_natCast_of_hom f hnY
  apply (forgetModuleExtAddEquiv Z Λ (smallEtaleTateTwistMod Z n i) q).symm.injective
  rw [forgetModuleExtAddEquiv_smallEtaleTateTwistPullback,
    forgetModuleExtAddEquiv_smallEtaleTateTwistPullback,
    forgetModuleExtAddEquiv_smallEtaleTateTwistPullback]
  have hunit : (Functor.Monoidal.εIso pbGF).hom ≫ eComp.inv.app (𝟙_ _) =
      (Functor.Monoidal.εIso pbG).hom ≫ pbG.map (Functor.Monoidal.εIso pbF).hom := by
    apply eq_of_forall_etaleStalk_eq; intro Ω _ _ s
    have hη {A B : Scheme.{u}} (u : A ⟶ B) (t : Spec (.of Ω) ⟶ A) :
        (Functor.Monoidal.εIso (etaleStalk Λ (t ≫ u))).hom ≫
          (smallEtalePullbackStalkIsoMod u Λ t).inv.app (𝟙_ _) ≫
          (etaleStalk Λ t).map
            (Functor.Monoidal.εIso (u.smallEtalePullback (ModuleCat.{u} Λ))).inv =
        (Functor.Monoidal.εIso (etaleStalk Λ t)).hom := etaleStalk_smallEtalePullback_η u Λ t
    have hcmp := smallEtalePullbackCompIsoMod_stalk g f Λ s (𝟙_ _)
    rw [← cancel_epi (Functor.Monoidal.εIso (etaleStalk Λ s)).hom, Functor.map_comp,
      Functor.map_comp]
    conv_lhs => rw [← hη (g ≫ f) s]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, hcmp]
    conv_rhs =>
      rw [← hη g s, Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp, ← hη f (s ≫ g),
        Category.assoc ((Functor.Monoidal.εIso (etaleStalk Λ ((s ≫ g) ≫ f))).hom),
        Category.assoc ((smallEtalePullbackStalkIsoMod f Λ (s ≫ g)).inv.app _),
        (smallEtalePullbackStalkIsoMod g Λ s).inv.naturality_assoc, Functor.comp_map,
        ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
    exact ((Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ _) (monoidal_εIso_comp_eqToHom Λ (Category.assoc s g f).symm)).trans
      (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _).symm))
  exact extPullbackCompCore pbF pbG pbGF eComp (Functor.Monoidal.εIso pbF).hom
    (Functor.Monoidal.εIso pbG).hom (Functor.Monoidal.εIso pbGF).hom
    (smallEtaleTateTwistModPullbackIso f n hnY i).hom
    (smallEtaleTateTwistModPullbackIso g n hnX i).hom
    (smallEtaleTateTwistModPullbackIso (g ≫ f) n hnY i).hom
    hunit (smallEtaleTateTwistModPullbackIso_comp g f n hnY i)
    ((forgetModuleExtAddEquiv Y Λ (smallEtaleTateTwistMod Y n i) q).symm α)
/-- **Thickening invariance of Tate-twisted étale cohomology**: along any thickening $f : X \to Y$
(in particular any scheme isomorphism), $f^* : H^q_{\mathrm{ét}}(Y, \mu_n^{\otimes i}) \to
H^q_{\mathrm{ét}}(X, \mu_n^{\otimes i})$ is bijective. -/
theorem bijective_smallEtaleTateTwistCohomologyPullback_of_isThickening {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsThickening f] (n : ℕ) [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤)))
    (i : ℤ) (q : ℕ) :
    Function.Bijective (smallEtaleTateTwistCohomologyPullback f n hnY i q) := by
  let Λ := ZModLift.{u} n
  have hpfIso : IsIso (smallEtaleTateTwistPushforwardHom f n hnY i) := by
    have : IsIso ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app
        (smallEtaleTateTwistMod Y n i)) :=
      ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).toEquivalence.unitIso.app _).isIso_hom
    change IsIso ((forgetModSheaf Y Λ).map (((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv _
        _) (smallEtaleTateTwistModPullbackIso f n hnY i).hom) ≫
      (forgetModSheafPushforwardIso f Λ).hom.app (smallEtaleTateTwistMod X n i))
    rw [(f.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv_unit]; infer_instance
  exact (f.bijective_smallEtaleLerayEdge (smallEtaleTateTwist X n i) q).comp
    ((Sheaf.functorH Y.smallEtaleTopology q).mapIso
      (asIso (smallEtaleTateTwistPushforwardHom f n hnY i))).addCommGroupIsoToAddEquiv.bijective
/-- Additive equivalence $H^q_{\mathrm{ét}}(Y, \mu_n^{\otimes i}) \simeq+
H^q_{\mathrm{ét}}(X, \mu_n^{\otimes i})$ induced by any thickening (in particular any isomorphism)
$f : X \to Y$. -/
def smallEtaleTateTwistCohomologyPullbackAddEquivOfThickening {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsThickening f] (n : ℕ) [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) (q : ℕ) :
    (smallEtaleTateTwist Y n i).H q ≃+ (smallEtaleTateTwist X n i).H q :=
  AddEquiv.ofBijective (smallEtaleTateTwistCohomologyPullback f n hnY i q)
    (bijective_smallEtaleTateTwistCohomologyPullback_of_isThickening f n hnY i q)
@[simp] lemma smallEtaleTateTwistCohomologyPullbackAddEquivOfThickening_apply {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsThickening f] (n : ℕ) [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) (q : ℕ)
    (α : (smallEtaleTateTwist Y n i).H q) :
    smallEtaleTateTwistCohomologyPullbackAddEquivOfThickening f n hnY i q α =
      smallEtaleTateTwistCohomologyPullback f n hnY i q α := AddEquiv.ofBijective_apply _ _ _
/-- Unconditional computation of $H^q_{\mathrm{ét}}(\mathbb{P}^0_S, \mu_n^{\otimes i}) \simeq
H^q_{\mathrm{ét}}(S, \mu_n^{\otimes i})$ for every base scheme $S$, twist $i$, and degree $q$. -/
def projSpaceZeroEtaleCohomologyAddEquiv (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) (q : ℕ) :
    (smallEtaleTateTwist S n i).H q ≃+ (smallEtaleTateTwist (projSpaceOver S 1) n i).H q :=
  smallEtaleTateTwistCohomologyPullbackAddEquivOfThickening (projSpaceProj S 1) n hn i q
@[simp] lemma projSpaceZeroEtaleCohomologyAddEquiv_apply (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) (q : ℕ) (α : (smallEtaleTateTwist S n i).H q) :
    projSpaceZeroEtaleCohomologyAddEquiv S n hn i q α =
      smallEtaleTateTwistCohomologyPullback (projSpaceProj S 1) n hn i q α :=
  smallEtaleTateTwistCohomologyPullbackAddEquivOfThickening_apply _ n hn i q α
/-- Unconditional computation of $H^q_{\mathrm{ét}}(\mathbb{A}^0_R, \mu_n^{\otimes i}) \simeq
H^q_{\mathrm{ét}}(\mathrm{Spec}(R), \mu_n^{\otimes i})$. -/
def affineSpaceZeroEtaleCohomologyAddEquiv (R : Type u) [CommRing R] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(Spec (.of R), ⊤))) (i : ℤ) (q : ℕ) :
    (smallEtaleTateTwist (Spec (.of R)) n i).H q ≃+
      (smallEtaleTateTwist (affineSpaceScheme R 0) n i).H q := by
  have : IsIso (affineSpaceToSpec R 0) := by rw [← affineSpaceZeroIso_hom_eq]; infer_instance
  exact smallEtaleTateTwistCohomologyPullbackAddEquivOfThickening (affineSpaceToSpec R 0) n hn i q
@[simp] lemma affineSpaceZeroEtaleCohomologyAddEquiv_apply (R : Type u) [CommRing R] (n : ℕ)
    [NeZero n] (hn : IsUnit (n : Γ(Spec (.of R), ⊤))) (i : ℤ) (q : ℕ)
    (α : (smallEtaleTateTwist (Spec (.of R)) n i).H q) :
    affineSpaceZeroEtaleCohomologyAddEquiv R n hn i q α =
      smallEtaleTateTwistCohomologyPullback (affineSpaceToSpec R 0) n hn i q α :=
  AddEquiv.ofBijective_apply _ _ _
/-- $\mathrm{GL}_N(R)$-invariance of $\xi^j$ on the relative model
$\mathbb{P}^{N-1}_{\mathrm{Spec}(R)}$. -/
theorem projSpaceHyperplanePow_gl_invariant (R : Type u) [CommRing R] (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) (g : Matrix.GeneralLinearGroup (Fin N) R) (j : ℕ) :
    let hnSpec : IsUnit (n : Γ(Spec (.of R), ⊤)) := by
      simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom
    smallEtaleTateTwistCohomologyPullback (projSpaceOverGLAut R N g).asIso.hom n
        (isUnit_natCast_of_hom (projSpaceProj (Spec (.of R)) N) hnSpec) j (2 * j)
        (projSpaceHyperplanePow (Spec (.of R)) N n hnSpec j) =
      projSpaceHyperplanePow (Spec (.of R)) N n hnSpec j := by
  intro hnSpec; let e := projSpaceSchemeIsoOver R N
  let hnP := isUnit_natCast_of_hom (projSpaceProj (Spec (.of R)) N) hnSpec
  apply (bijective_smallEtaleTateTwistCohomologyPullback_of_isThickening e.hom n hnP j (2 * j)).1
  rw [← smallEtaleTateTwistCohomologyPullback_comp]
  have hconj : e.hom ≫ (projSpaceOverGLAut R N g).asIso.hom =
      (projSpaceGLAut R N g).asIso.hom ≫ e.hom := by
    change e.hom ≫ (e.inv ≫ (projSpaceGLAut R N g).asIso.hom ≫ e.hom) = _
    rw [Iso.hom_inv_id_assoc]
  rw [congrArg (fun u ↦ smallEtaleTateTwistCohomologyPullback u n hnP j (2 * j)
      (projSpaceHyperplanePow (Spec (.of R)) N n hnSpec j)) hconj,
    smallEtaleTateTwistCohomologyPullback_comp, projSpaceHyperplanePow_spec_eq R N n hn j,
    projSpaceHyperplanePowScheme_gl_invariant]
/-- Explicit `Ext^{2j}` cup-product class
$\mu_n^{\otimes (i - j)} \to \mu_n^{\otimes i}[2j]$ on $\mathbb{P}^{N-1}_S$ induced by the
hyperplane power $\xi^j$. -/
@[expose] def projSpaceHyperplaneExtClass (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) :
    ∀ j : ℕ, Ext (smallEtaleTateTwist (projSpaceOver S N) n (i - j))
      (smallEtaleTateTwist (projSpaceOver S N) n i) (2 * j)
  | 0 => Ext.mk₀ (eqToHom (by congr 1; omega))
  | j + 1 =>
      let P := projSpaceOver S N; let hnP := isUnit_natCast_of_hom (projSpaceProj S N) hn
      let M_a := smallEtaleTateTwistMod P n (i - (j + 1 : ℕ))
      let M_b := smallEtaleTateTwistMod P n (j + 1 : ℕ)
      let _ := preservesFiniteLimits_tensorLeft_tateTwist P n hnP (i - (j + 1 : ℕ))
      let _ := preservesFiniteColimits_tensorLeft_tateTwist P n hnP (i - (j + 1 : ℕ))
      let _ : (tensorLeft M_a).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _
        ((ObjectProperty.preservesFiniteLimits_iff _).mpr inferInstance)
      let β := (forgetModuleExtAddEquiv P (ZModLift n) M_b (2 * (j + 1))).symm
        (projSpaceHyperplanePow S N n hn (j + 1))
      let addHom : M_a ⊗ M_b ⟶ smallEtaleTateTwistMod P n i :=
        (smallEtaleTateTwistModAddIso P n hnP (i - (j + 1 : ℕ)) (j + 1 : ℕ)).hom ≫
          eqToHom (by congr 1; omega)
      let αMod : Ext M_a (smallEtaleTateTwistMod P n i) (2 * (j + 1)) :=
        ((Ext.mk₀ (ρ_ M_a).inv).comp (β.mapExactFunctor (tensorLeft M_a))
          (zero_add (2 * (j + 1)))).comp (Ext.mk₀ addHom) (add_zero (2 * (j + 1)))
      αMod.mapExactFunctor (forgetModSheaf P (ZModLift n))
/-- At $j = 0$, `projSpaceHyperplaneExtClass` is the degree-$0$ canonical identification
$\mu_n^{\otimes (i - 0)} \to \mu_n^{\otimes i}$. -/
@[simp]
lemma projSpaceHyperplaneExtClass_zero (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) :
    projSpaceHyperplaneExtClass S N n hn i 0 =
      Ext.mk₀ (eqToHom (by congr 1; omega) :
        smallEtaleTateTwist (projSpaceOver S N) n (i - 0) ⟶
          smallEtaleTateTwist (projSpaceOver S N) n i) := by rw [projSpaceHyperplaneExtClass]
private lemma extGlInvariantCore {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{u} C] [HasExt.{u} D]
    (pb pf : C ⥤ C) [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    [pf.Additive] [PreservesFiniteLimits pf] [PreservesFiniteColimits pf]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (pfD : D ⥤ D) [pfD.Additive] [PreservesFiniteLimits pfD] [PreservesFiniteColimits pfD]
    (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (unitIso : 𝟭 C ≅ pb ⋙ pf) (counit : pf ⋙ pb ⟶ 𝟭 C) (ePF : pf ⋙ U ≅ U ⋙ pfD)
    {One M_a M_b M_i : C} [IsIso (counit.app M_i)]
    (ρinv : M_a ⟶ T.obj One) (addHom : T.obj M_b ⟶ M_i)
    (ε : One ⟶ pb.obj One) (φ_a : pb.obj M_a ⟶ M_a) (φ_b : pb.obj M_b ⟶ M_b)
    (φ_i : pb.obj M_i ⟶ M_i) (ψ_a : M_a ⟶ pf.obj M_a) (ψ_i : M_i ⟶ pf.obj M_i)
    (σ : T ⋙ pb ⟶ pb ⋙ T) (hadd : pb.map addHom ≫ φ_i = σ.app M_b ≫ (T.map φ_b ≫ addHom))
    (hru : pb.map ρinv ≫ σ.app One = φ_a ≫ ρinv ≫ T.map ε)
    (hAdj_a : pb.map ψ_a ≫ counit.app M_a = φ_a) (hAdj_i : pb.map ψ_i ≫ counit.app M_i = φ_i)
    {k : ℕ} (β : Ext.{u} One M_b k)
    (hβ : (Ext.mk₀ ε).comp ((β.mapExactFunctor pb).comp (Ext.mk₀ φ_b) (add_zero k))
        (zero_add k) = β) :
    let αMod : Ext.{u} M_a M_i k :=
      ((Ext.mk₀ ρinv).comp (β.mapExactFunctor T) (zero_add k)).comp (Ext.mk₀ addHom) (add_zero k)
    (αMod.mapExactFunctor U).comp (Ext.mk₀ (U.map ψ_i ≫ ePF.hom.app M_i)) (add_zero k) =
      (Ext.mk₀ (U.map ψ_a ≫ ePF.hom.app M_a)).comp
        ((αMod.mapExactFunctor U).mapExactFunctor pfD) (zero_add k) := by
  intro αMod
  have hModPb : (αMod.mapExactFunctor pb).comp (Ext.mk₀ φ_i) (add_zero k) =
      (Ext.mk₀ φ_a).comp αMod (zero_add k) := by
    have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp β σ
    rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hnat; dsimp only [αMod]
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hadd,
      ← Ext.mk₀_comp_mk₀ (σ.app M_b), ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (σ.app M_b)),
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (pb.map ρinv)), hnat,
      ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (pb.map ρinv)), Ext.mk₀_comp_mk₀, hru,
      ← Ext.mk₀_comp_mk₀ φ_a, ← Ext.mk₀_comp_mk₀ ρinv,
      Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ φ_a),
      Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ ρinv),
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ φ_a),
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ ρinv),
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (T.map ε))]
    conv_rhs => rw [← hβ]
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ ρinv),
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (T.map ε)),
      Ext.comp_assoc_of_third_deg_zero ((β.mapExactFunctor pb).mapExactFunctor T), Ext.mk₀_comp_mk₀]
  have hModPf : αMod.comp (Ext.mk₀ ψ_i) (add_zero k) =
      (Ext.mk₀ ψ_a).comp (αMod.mapExactFunctor pf) (zero_add k) := by
    have hInj : Function.Injective (fun γ : Ext.{u} M_a (pf.obj M_i) k ↦ γ.mapExactFunctor pb) := by
      intro γ₁ γ₂ hγ
      have h1 := Ext.mapExactFunctor_comp_mk₀_natTransApp γ₁ unitIso.hom
      have h2 := Ext.mapExactFunctor_comp_mk₀_natTransApp γ₂ unitIso.hom
      rw [Ext.id_mapExactFunctor, Ext.comp_mapExactFunctor] at h1 h2
      have hEq : (Ext.mk₀ (unitIso.hom.app M_a)).comp ((γ₁.mapExactFunctor pb).mapExactFunctor pf)
            (zero_add k) = (Ext.mk₀ (unitIso.hom.app M_a)).comp
            ((γ₂.mapExactFunctor pb).mapExactFunctor pf) (zero_add k) := by
        dsimp only at hγ; rw [hγ]
      rw [← h1, ← h2] at hEq
      simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app,
        Ext.comp_mk₀_id] using
        congrArg (fun x ↦ x.comp (Ext.mk₀ (unitIso.inv.app (pf.obj M_i))) (add_zero k)) hEq
    have hnatC := Ext.mapExactFunctor_comp_mk₀_natTransApp αMod counit
    rw [Ext.id_mapExactFunctor, Ext.comp_mapExactFunctor] at hnatC
    have hpost : Function.Injective (fun x : Ext.{u} (pb.obj M_a) (pb.obj (pf.obj M_i)) k ↦
        x.comp (Ext.mk₀ (counit.app M_i)) (add_zero k)) := fun _ _ hxy ↦ by
      simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id,
        Ext.comp_mk₀_id] using congrArg (fun z ↦ z.comp (Ext.mk₀ (inv (counit.app M_i)))
        (add_zero k)) hxy
    apply hInj; dsimp only; apply hpost; dsimp only
    rw [Ext.mapExactFunctor_comp (F := pb) αMod (Ext.mk₀ ψ_i),
      Ext.mapExactFunctor_comp (F := pb) (Ext.mk₀ ψ_a) (αMod.mapExactFunctor pf),
      Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hAdj_i, hnatC,
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hAdj_a, hModPb]
  have hU := congrArg (fun x ↦ (x.mapExactFunctor U).comp (Ext.mk₀ (ePF.hom.app M_i)) (add_zero k))
    hModPf
  have hnatPF := Ext.mapExactFunctor_comp_mk₀_natTransApp αMod ePF.hom
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hnatPF
  simpa only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hnatPF] using hU
/-- $\mathrm{GL}_N(R)$-compatibility of `projSpaceHyperplaneExtClass` under pushforward along
$g \in \mathrm{GL}_N(R)$. -/
theorem projSpaceHyperplaneExtClass_gl_invariant (R : Type u) [CommRing R] (N n : ℕ)
    [NeZero n] (hn : IsUnit (n : R)) (g : Matrix.GeneralLinearGroup (Fin N) R) (i : ℤ) (j : ℕ) :
    let S := Spec (.of R)
    let hnS : IsUnit (n : Γ(S, ⊤)) := by
      simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom
    let hnP := isUnit_natCast_of_hom (projSpaceProj S N) hnS
    let gHom := (projSpaceOverGLAut R N g).asIso.hom
    (projSpaceHyperplaneExtClass S N n hnS i j).comp
        (Ext.mk₀ (smallEtaleTateTwistPushforwardHom gHom n hnP i)) (add_zero (2 * j)) =
      (Ext.mk₀ (smallEtaleTateTwistPushforwardHom gHom n hnP (i - j))).comp
        ((projSpaceHyperplaneExtClass S N n hnS i j).mapExactFunctor
          (gHom.smallEtalePushforward AddCommGrpCat.{u})) (zero_add (2 * j)) := by
  intro S hnS hnP gHom
  cases j with
  | zero =>
      rw [projSpaceHyperplaneExtClass_zero, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
        Ext.mk₀_comp_mk₀]
      congr 1
      have heq : ∀ {k : ℤ} (hk : k = i),
          (eqToHom (by rw [hk]) : smallEtaleTateTwist (projSpaceOver S N) n k ⟶ _) ≫
            smallEtaleTateTwistPushforwardHom gHom n hnP i =
          smallEtaleTateTwistPushforwardHom gHom n hnP k ≫
            (gHom.smallEtalePushforward AddCommGrpCat.{u}).map (eqToHom (by rw [hk])) := by
        rintro _ rfl; simp
      exact heq (by omega)
  | succ j =>
      let P := projSpaceOver S N; let Λ := ZModLift.{u} n; let k : ℤ := (j + 1 : ℕ)
      let pb := gHom.smallEtalePullback (ModuleCat.{u} Λ)
      let pf := gHom.smallEtalePushforward (ModuleCat.{u} Λ)
      let adjMod := gHom.smallEtaleAdjunction (ModuleCat.{u} Λ)
      have _ : pf.IsRightAdjoint := adjMod.isRightAdjoint
      have _ : pf.IsLeftAdjoint := adjMod.toEquivalence.symm.toAdjunction.isLeftAdjoint
      let _ : pf.Additive := adjMod.right_adjoint_additive
      let ePF := forgetModSheafPushforwardIso gHom Λ
      let M_a := smallEtaleTateTwistMod P n (i - k); let M_b := smallEtaleTateTwistMod P n k
      let M_i := smallEtaleTateTwistMod P n i
      let _ := preservesFiniteLimits_tensorLeft_tateTwist P n hnP (i - k)
      let _ := preservesFiniteColimits_tensorLeft_tateTwist P n hnP (i - k)
      let _ : (tensorLeft M_a).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _
        ((ObjectProperty.preservesFiniteLimits_iff _).mpr inferInstance)
      let φ_a := (smallEtaleTateTwistModPullbackIso gHom n hnP (i - k)).hom
      let φ_b := (smallEtaleTateTwistModPullbackIso gHom n hnP k).hom
      let φ_i := (smallEtaleTateTwistModPullbackIso gHom n hnP i).hom
      let addHom : M_a ⊗ M_b ⟶ M_i :=
        (smallEtaleTateTwistModAddIso P n hnP (i - k) k).hom ≫ eqToHom (by congr 1; omega)
      let σ : tensorLeft M_a ⋙ pb ⟶ pb ⋙ tensorLeft M_a :=
        { app := fun G ↦ (Functor.Monoidal.μIso pb M_a G).inv ≫ (φ_a ▷ pb.obj G)
          naturality := fun {G₁ G₂} f ↦ by
            change pb.map (M_a ◁ f) ≫ (Functor.Monoidal.μIso pb M_a G₂).inv ≫ (φ_a ▷ pb.obj G₂) =
              (Functor.Monoidal.μIso pb M_a G₁).inv ≫ (φ_a ▷ pb.obj G₁) ≫ (M_a ◁ pb.map f)
            rw [← MonoidalCategory.whisker_exchange, ← Category.assoc, ← Category.assoc]
            congr 1; exact (Functor.OplaxMonoidal.δ_natural_right pb M_a f).symm }
      have hadd : pb.map addHom ≫ φ_i = σ.app M_b ≫ ((M_a ◁ φ_b) ≫ addHom) := by
        dsimp only [σ, addHom]; rw [Functor.map_comp, Category.assoc, Category.assoc]
        have heq_pb : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂),
            pb.map (eqToHom (by rw [hk])) ≫ (smallEtaleTateTwistModPullbackIso gHom n hnP k₂).hom =
            (smallEtaleTateTwistModPullbackIso gHom n hnP k₁).hom ≫ eqToHom (by rw [hk]) := by
          rintro k₁ _ rfl; simp
        rw [heq_pb (show (i - k) + k = i by omega),
          ← Category.assoc _ (smallEtaleTateTwistModPullbackIso gHom n hnP _).hom,
          ← cancel_epi (Functor.Monoidal.μIso pb M_a M_b).hom, Iso.hom_inv_id_assoc,
          ← Category.assoc _ (M_a ◁ φ_b), ← MonoidalCategory.tensorHom_def,
          ← Category.assoc (Functor.Monoidal.μIso pb M_a M_b).hom]
        exact congrArg (· ≫ eqToHom (by congr 1; omega))
          (smallEtaleTateTwistModPullbackIso_add gHom n hnP (i - k) k)
      have hru : pb.map (ρ_ M_a).inv ≫ σ.app (𝟙_ _) =
          φ_a ≫ (ρ_ M_a).inv ≫ (M_a ◁ (Functor.Monoidal.εIso pb).hom) := by
        dsimp only [σ]
        have h1 := Functor.OplaxMonoidal.oplax_right_unitality pb M_a
        have h2 : pb.map (ρ_ M_a).inv ≫ (Functor.Monoidal.μIso pb M_a (𝟙_ _)).inv =
            (ρ_ (pb.obj M_a)).inv ≫ (pb.obj M_a ◁ (Functor.Monoidal.εIso pb).hom) := by
          rw [h1, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
            Functor.Monoidal.εIso_hom, Functor.Monoidal.η_ε, MonoidalCategory.whiskerLeft_id,
            Category.comp_id]; rfl
        rw [← Category.assoc, h2, Category.assoc, MonoidalCategory.whisker_exchange,
          ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]
      have hAdj (m : ℤ) : pb.map (adjMod.homEquiv _ _
            (smallEtaleTateTwistModPullbackIso gHom n hnP m).hom) ≫
          adjMod.counit.app (smallEtaleTateTwistMod P n m) =
          (smallEtaleTateTwistModPullbackIso gHom n hnP m).hom :=
        (adjMod.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
      let β := (forgetModuleExtAddEquiv P Λ M_b (2 * (j + 1))).symm
        (projSpaceHyperplanePow S N n hnS (j + 1))
      have hβ : (Ext.mk₀ (Functor.Monoidal.εIso pb).hom).comp
          ((β.mapExactFunctor pb).comp (Ext.mk₀ φ_b) (add_zero (2 * (j + 1))))
          (zero_add (2 * (j + 1))) = β := by
        have hpb := forgetModuleExtAddEquiv_smallEtaleTateTwistPullback gHom n hnP k
          (2 * (j + 1)) (projSpaceHyperplanePow S N n hnS (j + 1))
        rw [show smallEtaleTateTwistCohomologyPullback gHom n hnP k (2 * (j + 1))
            (projSpaceHyperplanePow S N n hnS (j + 1)) =
          projSpaceHyperplanePow S N n hnS (j + 1) from
            projSpaceHyperplanePow_gl_invariant R N n hn g (j + 1)] at hpb
        exact hpb.symm
      have _ : IsIso (adjMod.counit.app M_i) := (adjMod.toEquivalence.counitIso.app M_i).isIso_hom
      dsimp only [projSpaceHyperplaneExtClass]
      exact extGlInvariantCore pb pf (forgetModSheaf P Λ)
        (gHom.smallEtalePushforward AddCommGrpCat.{u}) (tensorLeft M_a)
        adjMod.toEquivalence.unitIso adjMod.counit ePF (ρ_ M_a).inv addHom
        (Functor.Monoidal.εIso pb).hom φ_a φ_b φ_i (adjMod.homEquiv _ _ φ_a)
        (adjMod.homEquiv _ _ φ_i) σ hadd hru (hAdj (i - k)) (hAdj i) β hβ
/-- Canonical Leray–Hirsch term map $a \mapsto \pi^*(a) \smile \xi^j$ from
$H^q_{\mathrm{ét}}(S, \mu_n^{\otimes (i - j)})$ to
$H^{q + 2j}_{\mathrm{ét}}(\mathbb{P}^{N-1}_S, \mu_n^{\otimes i})$. -/
@[expose] def projSpaceCohomologyTermMap (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) (j q : ℕ) :
    (smallEtaleTateTwist S n (i - j)).H q →+
      (smallEtaleTateTwist (projSpaceOver S N) n i).H (q + 2 * j) :=
  { toFun := fun a ↦
      Sheaf.H.map (eqToHom (by congr 1; omega)) (q + 2 * j)
        (etaleTateCup (projSpaceOver S N) n (isUnit_natCast_of_hom (projSpaceProj S N) hn)
          (i - j) j q (2 * j)
          (smallEtaleTateTwistCohomologyPullback (projSpaceProj S N) n hn (i - j) q a)
          (projSpaceHyperplanePow S N n hn j))
    map_zero' := by simp
    map_add' := fun a b ↦ by simp }
/-- In degree $j = 0$, `projSpaceCohomologyTermMap` reduces to pullback along $\pi$. -/
lemma projSpaceCohomologyTermMap_zero (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) (q : ℕ) (a : (smallEtaleTateTwist S n (i - 0)).H q) :
    projSpaceCohomologyTermMap S N n hn i 0 q a =
      smallEtaleTateTwistCohomologyPullback (projSpaceProj S N) n hn i q
        (Sheaf.H.map (eqToHom (by congr 1; omega)) q a) := by
  let P := projSpaceOver S N; let π := projSpaceProj S N
  have h1 := etaleTateCup_one_right P n (isUnit_natCast_of_hom π hn) (i - (0 : ℕ)) q
    (smallEtaleTateTwistCohomologyPullback π n hn (i - (0 : ℕ)) q a)
  dsimp only [projSpaceCohomologyTermMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hcast : (eqToHom (by congr 1; omega) :
        smallEtaleTateTwist P n ((i - (0 : ℕ)) + (0 : ℕ)) ⟶ smallEtaleTateTwist P n i) =
      eqToHom (show smallEtaleTateTwist P n ((i - (0 : ℕ)) + (0 : ℕ)) =
          smallEtaleTateTwist P n (i - (0 : ℕ)) by congr 1; omega) ≫
        eqToHom (show smallEtaleTateTwist P n (i - (0 : ℕ)) =
          smallEtaleTateTwist P n i by congr 1; omega) := (eqToHom_trans _ _).symm
  rw [hcast, Sheaf.H.map_comp_apply]
  change Sheaf.H.map (eqToHom (show smallEtaleTateTwist P n (i - (0 : ℕ)) =
      smallEtaleTateTwist P n i by congr 1; omega)) q
      (Sheaf.H.map (eqToHom _) q (etaleTateCup P n _ (i - (0 : ℕ)) 0 q 0 _ (etaleTateOne _ n))) = _
  rw [h1]
  have hpull : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (x : (smallEtaleTateTwist S n k₁).H q),
      Sheaf.H.map (eqToHom (by rw [hk])) q (smallEtaleTateTwistCohomologyPullback π n hn k₁ q x) =
      smallEtaleTateTwistCohomologyPullback π n hn k₂ q (Sheaf.H.map (eqToHom (by rw [hk])) q x) :=
    by rintro k₁ _ rfl x; simp
  exact hpull (by omega) a
/-- `projSpaceCohomologyTermMap` is invariant under every $g \in \mathrm{GL}_N(R)$. -/
theorem projSpaceCohomologyTermMap_gl_invariant (R : Type u) [CommRing R] (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) (g : Matrix.GeneralLinearGroup (Fin N) R) (i : ℤ) (j q : ℕ)
    (a : (smallEtaleTateTwist (Spec (.of R)) n (i - j)).H q) :
    let hnSpec : IsUnit (n : Γ(Spec (.of R), ⊤)) := by
      simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom
    smallEtaleTateTwistCohomologyPullback (projSpaceOverGLAut R N g).asIso.hom n
        (isUnit_natCast_of_hom (projSpaceProj (Spec (.of R)) N) hnSpec) i (q + 2 * j)
        (projSpaceCohomologyTermMap (Spec (.of R)) N n hnSpec i j q a) =
      projSpaceCohomologyTermMap (Spec (.of R)) N n hnSpec i j q a := by
  intro hnSpec; let P := projSpaceOver (Spec (.of R)) N
  let gH := (projSpaceOverGLAut R N g).asIso.hom
  let hnP := isUnit_natCast_of_hom (projSpaceProj (Spec (.of R)) N) hnSpec
  dsimp only [projSpaceCohomologyTermMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hnat : ∀ {k k' : ℤ} (hk : k = k') (x : (smallEtaleTateTwist P n k).H (q + 2 * j)),
      smallEtaleTateTwistCohomologyPullback gH n hnP k' (q + 2 * j)
          (Sheaf.H.map (eqToHom (by rw [hk])) (q + 2 * j) x) =
      Sheaf.H.map (eqToHom (by rw [hk])) (q + 2 * j)
        (smallEtaleTateTwistCohomologyPullback gH n hnP k (q + 2 * j) x) := by
    rintro k _ rfl x; simp
  rw [hnat (show i - j + j = i by omega), etaleTateCup_pullback,
    ← smallEtaleTateTwistCohomologyPullback_comp, projSpaceHyperplanePow_gl_invariant R N n hn g j]
  congr 2; rw [projSpaceOverGLAut_hom_proj]
end FunctorialityAndBase
/-! ### 2. Geometric-Fiber Computation for All $N \ge 1$ and $\mathrm{GL}_N$-Triviality -/
section GeometricFiberInduction
/-- Invertibility of $n$ in $\Gamma(\mathrm{Spec}(\Omega), \top)$ from `IsUnit (n : Ω)`. -/
theorem isUnitSpecOfField {Ω : Type u} [Field Ω] {n : ℕ} (hn : IsUnit (n : Ω)) :
    IsUnit (n : Γ(Spec (.of Ω), ⊤)) := by
  simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of Ω)).inv.hom
/-- Acyclicity of affine $d$-space $\mathbb{A}^d_\Omega$ over a field $\Omega$ for Tate-twisted
small étale sheaves $\mu_n^{\otimes i}$ ($n \in \Omega^\times$): positive-degree cohomology
vanishes and pullback along $\mathbb{A}^d_\Omega \to \mathrm{Spec}(\Omega)$ is bijective on
$H^0$. -/
@[expose] def IsEtaleAffineAcyclic (Ω : Type u) [Field Ω] (d n : ℕ) [NeZero n]
    (hn : IsUnit (n : Ω)) : Prop :=
  (∀ (i : ℤ) (q : ℕ), Subsingleton ((smallEtaleTateTwist (affineSpaceScheme Ω d) n i).H (q + 1))) ∧
    (∀ (i : ℤ), Function.Bijective (smallEtaleTateTwistCohomologyPullback (affineSpaceToSpec Ω d) n
      (isUnitSpecOfField hn) i 0))
/-- Unconditional proof of `IsEtaleAffineAcyclic` for $d = 0$ ($\mathbb{A}^0_\Omega \cong
\mathrm{Spec}(\Omega)$). -/
theorem isEtaleAffineAcyclic_zero (Ω : Type u) [Field Ω] [IsSepClosed Ω] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Ω)) : IsEtaleAffineAcyclic Ω 0 n hn :=
  ⟨fun i q ↦ (affineSpaceZeroEtaleCohomologyAddEquiv Ω n (isUnitSpecOfField hn) i
      (q + 1)).symm.injective.subsingleton,
   fun i ↦ (affineSpaceZeroEtaleCohomologyAddEquiv Ω n (isUnitSpecOfField hn) i 0).bijective⟩
/-- Purity and Gysin isomorphism for the closed hyperplane $\mathbb{P}^{d-1}_\Omega \hookrightarrow
\mathbb{P}^d_\Omega$ with open affine complement $\mathbb{A}^d_\Omega$: relative cohomology
vanishes in degrees $0$ and $1$, and in degrees $r + 2$ ($r \ge 0$) is canonically isomorphic to
$H^r_{\mathrm{ét}}(\mathbb{P}^{d-1}_\Omega, \mu_n^{\otimes (i - 1)})$ compatibly with cupping by
the hyperplane class $\xi$. -/
@[expose] def HasHyperplaneGysin (Ω : Type u) [Field Ω] (d n : ℕ) [NeZero n]
    (hn : IsUnit (n : Ω)) : Prop :=
  let S := Spec (.of Ω); let hnS := isUnitSpecOfField hn
  let j := projSpaceOpenComplementEtaleHom Ω d
  ∀ (i : ℤ),
    let F := smallEtaleTateTwist (projSpaceOver S (d + 1)) n i
    Subsingleton (F.relativeH' j 0) ∧ Subsingleton (F.relativeH' j 1) ∧
    ∀ (r : ℕ), ∃ (gysin : (smallEtaleTateTwist (projSpaceOver S d) n (i - 1)).H r ≃+
        F.relativeH' j (r + 2)),
      ∀ (k : ℕ) (hk : r = 2 * k) (a : (smallEtaleTateTwist S n (i - (k + 1 : ℕ))).H 0),
        (F.cohomologyPresheafObjIsoH (r + 2)
          (Scheme.Etale.mkIdTerminal (projSpaceOver S (d + 1)))).hom
          (Sheaf.relativeH'.toH' F j (r + 2)
            (gysin (eqToHom (congrArg
                (smallEtaleTateTwist (projSpaceOver S d) n (i - 1)).H
                (show 0 + 2 * k = r by omega))
              (projSpaceCohomologyTermMap S d n hnS (i - 1) k 0
                (Sheaf.H.map (eqToHom (by congr 1; omega)) 0 a))))) =
        eqToHom (congrArg F.H (show 0 + 2 * (k + 1) = r + 2 by omega))
          (projSpaceCohomologyTermMap S (d + 1) n hnS i (k + 1) 0 a)
private lemma openImmersion_tateTwist_H0_bijective {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (n : ℕ) [NeZero n] (hnX : IsUnit (n : Γ(X, ⊤))) (i : ℤ)
    (hbij : Function.Bijective
      (((smallEtaleTateTwist X n i).cohomologyPresheaf 0).map
        ((Scheme.Etale.mkIdTerminal X).from (Scheme.Etale.mk j)).op)) :
    Function.Bijective (smallEtaleTateTwistCohomologyPullback j n hnX i 0) := by
  let Λ := ZModLift.{u} n; let F := smallEtaleTateTwist X n i; let G := smallEtaleTateTwist U n i
  let MX := smallEtaleTateTwistMod X n i; let MU := smallEtaleTateTwistMod U n i
  let TX := Scheme.Etale.mk (𝟙 X); let TU := Scheme.Etale.mk (𝟙 U); let U₀ := Scheme.Etale.mk j
  let m : U₀ ⟶ TX := (Scheme.Etale.mkIdTerminal X).from U₀
  have hsec_bij : Function.Bijective (F.obj.map m.op) := by
    let eT := TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv F TX
    let eU := TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv F U₀
    have hcomm : ⇑eU ∘ ⇑((F.cohomologyPresheaf 0).map m.op) = ⇑(F.obj.map m.op) ∘ ⇑eT :=
      funext fun x ↦ TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_naturality_left F m x
    exact (Function.Bijective.of_comp_iff (F.obj.map m.op) eT.bijective).mp
      (hcomm ▸ eU.bijective.comp hbij)
  let pfJ := j.smallEtalePushforward (ModuleCat.{u} Λ)
  let adjJ := j.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let comm1 : sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⋙
      (Functor.whiskeringLeft U₀.left.Etaleᵒᵖ X.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj
        ((Scheme.Etale.overEquivalence U₀).inverse ⋙ Over.forget U₀).op ≅
      Scheme.Etale.sheafRestrict U₀ (ModuleCat.{u} Λ) ⋙
        sheafToPresheaf U.smallEtaleTopology (ModuleCat.{u} Λ) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm
  let comm2 : sheafToPresheaf U.smallEtaleTopology (ModuleCat.{u} Λ) ⋙
      (Functor.whiskeringLeft X.Etaleᵒᵖ U₀.left.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj
        j.smallEtaleBaseChange.op ≅ pfJ ⋙ sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm
  let adjS : Scheme.Etale.sheafRestrict U₀ (ModuleCat.{u} Λ) ⊣ pfJ :=
    (Adjunction.whiskerLeft (ModuleCat.{u} Λ)
      (etaleSheafRestrictSiteAdj j).op).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
      (fullyFaithfulSheafToPresheaf U.smallEtaleTopology (ModuleCat.{u} Λ)) comm1 comm2
  let eR : Scheme.Etale.sheafRestrict U₀ (ModuleCat.{u} Λ) ≅
      j.smallEtalePullback (ModuleCat.{u} Λ) := adjS.leftAdjointUniq adjJ
  have hpf_fac : (adjJ.homEquiv MX MU) (smallEtaleTateTwistModPullbackIso j n hnX i).hom =
      adjS.unit.app MX ≫ pfJ.map
        (eR.hom.app MX ≫ (smallEtaleTateTwistModPullbackIso j n hnX i).hom) := by
    have h1 : adjS.unit.app MX ≫ pfJ.map (eR.hom.app MX) = adjJ.unit.app MX :=
      (adjS.homEquiv_unit MX _ (eR.hom.app MX)).symm.trans
        (Adjunction.homEquiv_leftAdjointUniq_hom_app adjS adjJ MX)
    exact (adjJ.homEquiv_unit MX MU _).trans <| (congrArg (· ≫ pfJ.map _) h1.symm).trans <|
      (Category.assoc _ _ _).trans <| congrArg (adjS.unit.app MX ≫ ·) (pfJ.map_comp _ _).symm
  have hunit_bij : Function.Bijective ((adjS.unit.app MX).hom.app (op TX)) := by
    let bcT := j.smallEtaleBaseChange.obj TX
    have hbcT : IsTerminal bcT := by
      have : IsIso (pullback.snd (𝟙 X) j) :=
        MorphismProperty.pullback_snd (P := MorphismProperty.isomorphisms Scheme.{u}) (𝟙 X) j
          inferInstance
      have hTiso : IsIso bcT.hom :=
        Eq.mp (congrArg IsIso (Over.w (j.smallEtaleBaseChangeCompForgetIso.hom.app TX)))
          (@IsIso.comp_isIso _ _ _ _ _ _ _
            (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app TX)).isIso_hom ‹_›)
      exact IsTerminal.ofUniqueHom
        (fun W ↦ MorphismProperty.Over.homMk (W.hom ≫ inv bcT.hom) ((Category.assoc _ _ _).trans
          ((congrArg (W.hom ≫ ·) (IsIso.inv_hom_id bcT.hom)).trans (Category.comp_id _))))
        (fun W f ↦ MorphismProperty.Over.Hom.ext <| (cancel_mono bcT.hom).mp <|
          (MorphismProperty.Over.w f).trans <| ((Category.comp_id W.hom).symm.trans <|
            (congrArg (W.hom ≫ ·) (IsIso.inv_hom_id bcT.hom).symm).trans
              (Category.assoc _ _ _).symm))
    let L := (Scheme.Etale.overEquivalence U₀).inverse ⋙ Over.forget U₀
    have hOverT : IsTerminal ((Scheme.Etale.overEquivalence U₀).inverse.obj TU) := by
      have _ : IsIso ((Scheme.Etale.overEquivalence U₀).counit.app TU) :=
        ((Scheme.Etale.overEquivalence U₀).counitIso.app TU).isIso_hom
      exact IsTerminal.ofUniqueHom
        (fun W ↦ (Scheme.Etale.overEquivalence U₀).unit.app W ≫
          (Scheme.Etale.overEquivalence U₀).inverse.map ((Scheme.Etale.mkIdTerminal U).from _))
        (fun _ _ ↦ (Scheme.Etale.overEquivalence U₀).functor.map_injective <|
          (cancel_mono ((Scheme.Etale.overEquivalence U₀).counit.app TU)).mp
            ((Scheme.Etale.mkIdTerminal U).hom_ext _ _))
    let eL : L.obj bcT ≅ U₀ := L.mapIso (hbcT.uniqueUpToIso (Scheme.Etale.mkIdTerminal U)) ≪≫
      (Over.forget U₀).mapIso (hOverT.uniqueUpToIso (Over.mkIdTerminal (X := U₀)))
    have hcomp : MX.obj.map ((etaleSheafRestrictSiteAdj j).counit.app TX).op ≫
        MX.obj.map eL.inv.op = MX.obj.map m.op := (MX.obj.map_comp _ _).symm.trans
      (congrArg (fun k ↦ MX.obj.map k.op) ((Scheme.Etale.mkIdTerminal X).hom_ext _ m))
    have hbij_e : Function.Bijective (MX.obj.map eL.inv.op) :=
      (ConcreteCategory.isIso_iff_bijective (MX.obj.map eL.inv.op)).mp inferInstance
    have hunit_eq : (adjS.unit.app MX).hom.app (op TX) =
        MX.obj.map ((etaleSheafRestrictSiteAdj j).counit.app TX).op := by
      have h : (adjS.unit.app MX).hom.app (op TX) =
          MX.obj.map ((etaleSheafRestrictSiteAdj j).counit.app TX).op ≫ 𝟙 _ ≫ 𝟙 _ :=
        congrArg (fun τ ↦ τ.app (op TX)) (Adjunction.map_restrictFullyFaithful_unit_app
          (Adjunction.whiskerLeft (ModuleCat.{u} Λ) (etaleSheafRestrictSiteAdj j).op)
          (fullyFaithfulSheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
          (fullyFaithfulSheafToPresheaf U.smallEtaleTopology (ModuleCat.{u} Λ)) comm1 comm2 MX)
      simpa only [Category.comp_id] using h
    rw [hunit_eq]
    have hcomp_fun : ⇑(MX.obj.map eL.inv.op) ∘
        ⇑(MX.obj.map ((etaleSheafRestrictSiteAdj j).counit.app TX).op) = ⇑(F.obj.map m.op) := by
      funext x; exact congrArg (fun k ↦ k x) hcomp
    exact (Function.Bijective.of_comp_iff' hbij_e _).mp (hcomp_fun ▸ hsec_bij)
  have hpf_bij : Function.Bijective ((smallEtaleTateTwistPushforwardHom j n hnX i).hom.app
      (op TX)) := by
    change Function.Bijective (((forgetModSheaf X Λ).map
        ((adjJ.homEquiv MX MU) (smallEtaleTateTwistModPullbackIso j n hnX i).hom) ≫
      (forgetModSheafPushforwardIso j Λ).hom.app MU).hom.app (op TX))
    rw [hpf_fac, Functor.map_comp, Category.assoc]
    let rIso := (forgetModSheaf X Λ).mapIso (pfJ.mapIso
      (eR.app MX ≪≫ smallEtaleTateTwistModPullbackIso j n hnX i)) ≪≫
      (forgetModSheafPushforwardIso j Λ).app MU
    have hiso_r : IsIso (rIso.hom.hom.app (op TX)) :=
      (((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapIso rIso).app (op TX)).isIso_hom
    exact ((ConcreteCategory.isIso_iff_bijective _).mp hiso_r).comp hunit_bij
  have hH_bij :
      Function.Bijective (Sheaf.H.map (smallEtaleTateTwistPushforwardHom j n hnX i) 0) := by
    let e0X := Sheaf.H.equiv₀ F (Scheme.Etale.mkIdTerminal X)
    let e0P := Sheaf.H.equiv₀ ((j.smallEtalePushforward AddCommGrpCat.{u}).obj G)
      (Scheme.Etale.mkIdTerminal X)
    have hnat : ⇑e0P ∘ ⇑(Sheaf.H.map (smallEtaleTateTwistPushforwardHom j n hnX i) 0) =
        ⇑((smallEtaleTateTwistPushforwardHom j n hnX i).hom.app (op TX)) ∘ ⇑e0X := funext fun x ↦
      (Sheaf.H.equiv₀_naturality (Scheme.Etale.mkIdTerminal X) _ x).symm
    exact (Function.Bijective.of_comp_iff' e0P.bijective _).mp (hnat ▸ hpf_bij.comp e0X.bijective)
  exact (j.bijective_smallEtaleLerayEdge_zero G).comp hH_bij
private theorem projSpaceEtaleCohomology_ind (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (N : ℕ) (hN : 1 ≤ N)
    (hAff : ∀ d, 1 ≤ d → d < N → IsEtaleAffineAcyclic Ω d n hn)
    (hGysin : ∀ d, 1 ≤ d → d < N → HasHyperplaneGysin Ω d n hn) :
    (∀ (i : ℤ) (j : ℕ), j < N →
      Function.Bijective (projSpaceCohomologyTermMap (Spec (.of Ω)) N n
        (isUnitSpecOfField hn) i j 0)) ∧
    (∀ (i : ℤ) (q : ℕ), (Odd q ∨ 2 * N ≤ q) →
      Subsingleton ((smallEtaleTateTwist (projSpaceOver (Spec (.of Ω)) N) n i).H q)) := by
  let S := Spec (.of Ω); let hnS := isUnitSpecOfField hn
  induction N with
  | zero => omega
  | succ d ih =>
      by_cases hd : d = 0
      · subst hd
        refine ⟨fun i j hj ↦ ?_, fun i q hq ↦ ?_⟩
        · obtain rfl : j = 0 := by omega
          rw [show ⇑(projSpaceCohomologyTermMap S 1 n hnS i 0 0) =
              ⇑(projSpaceZeroEtaleCohomologyAddEquiv S n hnS i 0) ∘
                ⇑(Sheaf.H.map (eqToHom (by congr 1; omega) :
                  smallEtaleTateTwist S n (i - 0) ⟶ smallEtaleTateTwist S n i) 0) from
            funext fun a ↦ projSpaceCohomologyTermMap_zero S 1 n hnS i 0 a]
          exact (projSpaceZeroEtaleCohomologyAddEquiv S n hnS i 0).bijective.comp
            ((Sheaf.functorH S.smallEtaleTopology 0).mapIso
              (eqToIso (by congr 1; omega))).addCommGroupIsoToAddEquiv.bijective
        · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by rcases hq with ⟨k, rfl⟩ | hge <;> omega⟩
          exact (projSpaceZeroEtaleCohomologyAddEquiv S n hnS i
            (q' + 1)).symm.injective.subsingleton
      · have hd1 : 1 ≤ d := by omega
        obtain ⟨ihEven, ihVan⟩ := ih hd1
          (fun m hm1 hmd ↦ hAff m hm1 (by omega)) (fun m hm1 hmd ↦ hGysin m hm1 (by omega))
        have hAd := hAff d hd1 (by omega); have hGd := hGysin d hd1 (by omega)
        let P := projSpaceOver S (d + 1); let j := projSpaceOpenComplementEtaleHom Ω d
        let incl := projSpaceOpenComplementIncl Ω d; let T := Scheme.Etale.mk (𝟙 P)
        let hT := Scheme.Etale.mkIdTerminal P
        have hnP : IsUnit (n : Γ(P, ⊤)) := isUnit_natCast_of_hom (projSpaceProj S (d + 1)) hnS
        have hOpenSub (i : ℤ) (r : ℕ) :
            Subsingleton ((smallEtaleTateTwist P n i).H' (r + 1) (Scheme.Etale.mk incl)) :=
          have := hAd.1 i r
          (openImmersionTateTwistH'AddEquiv incl n hnP i (r + 1)).injective.subsingleton
        have htoH'_bij (i : ℤ) (r : ℕ) :
            Function.Bijective (Sheaf.relativeH'.toH' (smallEtaleTateTwist P n i) j (r + 2)) := by
          let F := smallEtaleTateTwist P n i; have := hOpenSub i r; have := hOpenSub i (r + 1)
          refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦
            (Sheaf.relativeH'.exact_toH'_cohomologyPresheaf_map F j (r + 2) y).mp
              (Subsingleton.elim _ _)⟩
          obtain ⟨u, hu⟩ := (Sheaf.relativeH'.exact_δ_toH' F j (show 1 + (r + 1) = r + 2 by omega)
            x).mp hx
          rw [Subsingleton.elim u 0, map_zero] at hu; exact hu.symm
        refine ⟨fun i k hk ↦ ?_, fun i q hq ↦ ?_⟩
        · cases k with
          | zero =>
              let F := smallEtaleTateTwist P n i; obtain ⟨hR0, hR1, _⟩ := hGd i
              have hres_bij : Function.Bijective ((F.cohomologyPresheaf 0).map j.op) := by
                refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦
                  (Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ F j rfl y).mp
                    (Subsingleton.elim _ _)⟩
                obtain ⟨u, hu⟩ := (Sheaf.relativeH'.exact_toH'_cohomologyPresheaf_map F j 0 x).mp hx
                rw [Subsingleton.elim u 0, map_zero] at hu; exact hu.symm
              have hincl_bij := openImmersion_tateTwist_H0_bijective incl n hnP i hres_bij
              have hcomp : ⇑(smallEtaleTateTwistCohomologyPullback incl n hnP i 0) ∘
                  ⇑(smallEtaleTateTwistCohomologyPullback (projSpaceProj S (d + 1)) n hnS i 0) =
                  ⇑(smallEtaleTateTwistCohomologyPullback (affineSpaceToSpec Ω d) n hnS i 0) :=
                funext fun a ↦ by
                  rw [Function.comp_apply, ← smallEtaleTateTwistCohomologyPullback_comp,
                    projSpaceOpenComplementIncl_proj Ω d]
              have hπ_bij := (Function.Bijective.of_comp_iff' hincl_bij _).mp (hcomp ▸ hAd.2 i)
              rw [show ⇑(projSpaceCohomologyTermMap S (d + 1) n hnS i 0 0) =
                  ⇑(smallEtaleTateTwistCohomologyPullback (projSpaceProj S (d + 1)) n hnS i 0) ∘
                    ⇑(Sheaf.H.map (eqToHom (by congr 1; omega) :
                      smallEtaleTateTwist S n (i - 0) ⟶ smallEtaleTateTwist S n i) 0) from
                funext fun a ↦ projSpaceCohomologyTermMap_zero S (d + 1) n hnS i 0 a]
              exact hπ_bij.comp ((Sheaf.functorH S.smallEtaleTopology 0).mapIso
                (eqToIso (by congr 1; omega))).addCommGroupIsoToAddEquiv.bijective
          | succ k =>
              let F := smallEtaleTateTwist P n i; obtain ⟨_, _, hgys⟩ := hGd i
              obtain ⟨gysin, hcompat⟩ := hgys (2 * k); have hIH := ihEven (i - 1) k (by omega)
              let fIso := (F.cohomologyPresheafObjIsoH (2 * k + 2) hT).hom
              let fC1 := eqToHom (congrArg (smallEtaleTateTwist (projSpaceOver S d) n (i - 1)).H
                (show 0 + 2 * k = 2 * k by omega))
              let fC2 := eqToHom (congrArg F.H (show 0 + 2 * (k + 1) = 2 * k + 2 by omega))
              let hTw : smallEtaleTateTwist S n (i - (k + 1 : ℕ)) =
                  smallEtaleTateTwist S n ((i - 1) - k) := by congr 1; omega
              have hEq : ⇑fC2 ∘ ⇑(projSpaceCohomologyTermMap S (d + 1) n hnS i (k + 1) 0) =
                  ⇑fIso ∘ ⇑(Sheaf.relativeH'.toH' F j (2 * k + 2)) ∘ ⇑gysin ∘ ⇑fC1 ∘
                  ⇑(projSpaceCohomologyTermMap S d n hnS (i - 1) k 0) ∘
                  ⇑(Sheaf.H.map (eqToHom hTw) 0) := funext fun a ↦ (hcompat k rfl a).symm
              refine (Function.Bijective.of_comp_iff'
                ((ConcreteCategory.isIso_iff_bijective fC2).mp inferInstance) _).mp ?_
              rw [hEq]
              exact ((ConcreteCategory.isIso_iff_bijective fIso).mp inferInstance).comp <|
                (htoH'_bij i (2 * k)).comp <| gysin.bijective.comp <|
                ((ConcreteCategory.isIso_iff_bijective fC1).mp inferInstance).comp <| hIH.comp <|
                ((Sheaf.functorH S.smallEtaleTopology 0).mapIso
                  (eqToIso hTw)).addCommGroupIsoToAddEquiv.bijective
        · match q with
          | 0 => exfalso; rcases hq with ⟨k, hk⟩ | hge <;> omega
          | 1 =>
              let F := smallEtaleTateTwist P n i; obtain ⟨_, hR1, _⟩ := hGd i; have := hOpenSub i 0
              have : Subsingleton (F.H' 1 T) := subsingleton_of_forall_eq 0 fun x ↦ by
                obtain ⟨u, hu⟩ := (Sheaf.relativeH'.exact_toH'_cohomologyPresheaf_map F j 1 x).mp
                  (Subsingleton.elim _ _)
                rw [Subsingleton.elim u 0, map_zero] at hu; exact hu.symm
              exact (F.cohomologyPresheafObjIsoH 1
                hT).addCommGroupIsoToAddEquiv.symm.injective.subsingleton
          | r + 2 =>
              let F := smallEtaleTateTwist P n i; obtain ⟨_, _, hgys⟩ := hGd i
              obtain ⟨gysin, _⟩ := hgys r
              have hr : Odd r ∨ 2 * d ≤ r :=
                hq.elim (fun ⟨k, hk⟩ ↦ .inl ⟨k - 1, by omega⟩) fun hge ↦ .inr (by omega)
              have := ihVan (i - 1) r hr
              have : Subsingleton (F.relativeH' j (r + 2)) := gysin.symm.injective.subsingleton
              have : Subsingleton (F.H' (r + 2) T) :=
                (AddEquiv.ofBijective _ (htoH'_bij i r)).symm.injective.subsingleton
              exact (F.cohomologyPresheafObjIsoH (r + 2)
                hT).addCommGroupIsoToAddEquiv.symm.injective.subsingleton
/-- **Étale cohomology of $\mathbb{P}^{N-1}_\Omega$ in even degrees $0 \le 2j < 2N$**: assuming
`IsEtaleAffineAcyclic` and `HasHyperplaneGysin` for all $1 \le d < N$, the canonical map
$a \mapsto \pi^*(a) \smile \xi^j$ is an isomorphism of abelian groups
$H^0_{\mathrm{ét}}(\mathrm{Spec}(\Omega), \mu_n^{\otimes (i - j)}) \xrightarrow{\sim}
H^{2j}_{\mathrm{ét}}(\mathbb{P}^{N-1}_\Omega, \mu_n^{\otimes i})$. -/
def projSpaceEtaleCohomologyEvenEquiv (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (N n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (i : ℤ) (j : ℕ) (hj : j < N)
    (hAff : ∀ d, 1 ≤ d → d < N → IsEtaleAffineAcyclic Ω d n hn)
    (hGysin : ∀ d, 1 ≤ d → d < N → HasHyperplaneGysin Ω d n hn) :
    (smallEtaleTateTwist (Spec (.of Ω)) n (i - j)).H 0 ≃+
      (smallEtaleTateTwist (projSpaceOver (Spec (.of Ω)) N) n i).H (0 + 2 * j) :=
  AddEquiv.ofBijective
    (projSpaceCohomologyTermMap (Spec (.of Ω)) N n (isUnitSpecOfField hn) i j 0)
    ((projSpaceEtaleCohomology_ind Ω n hn N (by omega) hAff hGysin).1 i j hj)
@[simp] lemma projSpaceEtaleCohomologyEvenEquiv_apply (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (N n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (i : ℤ) (j : ℕ) (hj : j < N)
    (hAff : ∀ d, 1 ≤ d → d < N → IsEtaleAffineAcyclic Ω d n hn)
    (hGysin : ∀ d, 1 ≤ d → d < N → HasHyperplaneGysin Ω d n hn)
    (a : (smallEtaleTateTwist (Spec (.of Ω)) n (i - j)).H 0) :
    projSpaceEtaleCohomologyEvenEquiv Ω N n hn i j hj hAff hGysin a =
      projSpaceCohomologyTermMap (Spec (.of Ω)) N n (isUnitSpecOfField hn) i j 0 a :=
  AddEquiv.ofBijective_apply _ _ _
/-- **Vanishing of étale cohomology of $\mathbb{P}^{N-1}_\Omega$** in all odd degrees and all
degrees $q \ge 2N$ (for $N \ge 1$), assuming `IsEtaleAffineAcyclic` and `HasHyperplaneGysin` for
all $1 \le d < N$. -/
theorem subsingleton_projSpaceEtaleCohomology (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (N n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (hN : 1 ≤ N) (i : ℤ) (q : ℕ)
    (hq : Odd q ∨ 2 * N ≤ q)
    (hAff : ∀ d, 1 ≤ d → d < N → IsEtaleAffineAcyclic Ω d n hn)
    (hGysin : ∀ d, 1 ≤ d → d < N → HasHyperplaneGysin Ω d n hn) :
    Subsingleton ((smallEtaleTateTwist (projSpaceOver (Spec (.of Ω)) N) n i).H q) :=
  (projSpaceEtaleCohomology_ind Ω n hn N hN hAff hGysin).2 i q hq
/-- **Triviality of the $\mathrm{GL}_N(\Omega)$-action on
$H^q_{\mathrm{ét}}(\mathbb{P}^{N-1}_\Omega, \mu_n^{\otimes i})$**: for $N \ge 1$, assuming
`IsEtaleAffineAcyclic` and `HasHyperplaneGysin` for all $1 \le d < N$, every
$g \in \mathrm{GL}_N(\Omega)$ acts as the identity in every degree $q \in \mathbb{N}$ and twist
$i \in \mathbb{Z}$. -/
theorem projSpaceEtaleCohomology_gl_trivial (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (N n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (hN : 1 ≤ N)
    (g : Matrix.GeneralLinearGroup (Fin N) Ω) (i : ℤ) (q : ℕ)
    (hAff : ∀ d, 1 ≤ d → d < N → IsEtaleAffineAcyclic Ω d n hn)
    (hGysin : ∀ d, 1 ≤ d → d < N → HasHyperplaneGysin Ω d n hn)
    (x : (smallEtaleTateTwist (projSpaceOver (Spec (.of Ω)) N) n i).H q) :
    smallEtaleTateTwistCohomologyPullback (projSpaceOverGLAut Ω N g).asIso.hom n
        (isUnit_natCast_of_hom (projSpaceProj (Spec (.of Ω)) N) (isUnitSpecOfField hn)) i q x =
      x := by
  by_cases hq : Odd q ∨ 2 * N ≤ q
  · have := subsingleton_projSpaceEtaleCohomology Ω N n hn hN i q hq hAff hGysin
    exact Subsingleton.elim _ _
  · push Not at hq
    obtain ⟨j, rfl⟩ : ∃ j, q = 0 + 2 * j := ⟨q / 2, by obtain ⟨k, rfl⟩ := hq.1; omega⟩
    obtain ⟨a, rfl⟩ :=
      (projSpaceEtaleCohomologyEvenEquiv Ω N n hn i j (by omega) hAff hGysin).surjective x
    exact projSpaceCohomologyTermMap_gl_invariant Ω N n hn g i j 0 a
end GeometricFiberInduction
/-! ### 3. Closed Concrete Witnesses and Sharpness -/
section ConcreteWitnesses
/-- Concrete witness on $\mathbb{P}^0_{\mathbb{Q}}$: $H^0_{\mathrm{ét}}(\mathbb{P}^0_{\mathbb{Q}},
\mu_2)$ is nontrivial (containing $-1 \neq 1$) while $\xi = 0$. -/
theorem nontrivial_projSpaceZero_rat_mu2_H0 :
    Nontrivial ((smallEtaleTateTwist (projSpaceOver (Spec (.of ℚ)) 1) 2 1).H 0) ∧
      projSpaceHyperplaneClass (Spec (.of ℚ)) 1 2
        (isUnitSpecOfField (show IsUnit (2 : ℚ) by norm_num)) = 0 := by
  have h2S : IsUnit (2 : Γ(Spec (.of ℚ), ⊤)) := isUnitSpecOfField (show IsUnit (2 : ℚ) by norm_num)
  refine ⟨?_, projSpaceHyperplaneClass_zero_eq_zero (Spec (.of ℚ)) 2 h2S⟩
  have _ : Nontrivial (rootsOfUnity 2 ℚ) := ⟨⟨⟨-1, by simp [mem_rootsOfUnity]⟩, 1, fun h ↦ by
    have hval := congrArg (fun u : rootsOfUnity 2 ℚ ↦ (u.1 : ℚ)) h; norm_num at hval⟩⟩
  let e0 := ((Sheaf.functorH (Spec (.of ℚ)).smallEtaleTopology 0).mapIso
    (smallEtaleTateTwistOneIso (Spec (.of ℚ)) 2)).addCommGroupIsoToAddEquiv
  let eSec := Sheaf.H.equiv₀ ((Spec (.of ℚ)).smallEtaleMu 2)
    (Scheme.Etale.mkIdTerminal (Spec (.of ℚ)))
  let eRing : Additive (rootsOfUnity 2 Γ(Spec (.of ℚ), ⊤)) ≃+ Additive (rootsOfUnity 2 ℚ) :=
    AddEquiv.mk' (Equiv.ofBijective
      (fun u : Additive (rootsOfUnity 2 Γ(Spec (.of ℚ), ⊤)) ↦
        Additive.ofMul (restrictRootsOfUnity (Scheme.ΓSpecIso (.of ℚ)).hom.hom 2 u.toMul))
      ⟨fun _ _ hab ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <|
          (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of ℚ)).hom).mp inferInstance |>.1
            (congrArg (fun v : Additive (rootsOfUnity 2 ℚ) ↦ (v.toMul.1 : ℚ)) hab),
       fun v ↦ ⟨Additive.ofMul (restrictRootsOfUnity (Scheme.ΓSpecIso (.of ℚ)).inv.hom 2 v.toMul),
          Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
            change ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (Scheme.ΓSpecIso (.of ℚ)).hom) (v.toMul.1 : ℚ) =
              (v.toMul.1 : ℚ)
            rw [Iso.inv_hom_id]; rfl⟩⟩)
      (fun a b ↦ congrArg Additive.ofMul
        (map_mul (restrictRootsOfUnity (Scheme.ΓSpecIso (.of ℚ)).hom.hom 2) a.toMul b.toMul))
  exact ((projSpaceZeroEtaleCohomologyAddEquiv (Spec (.of ℚ)) 2 h2S 1 0).symm.trans
    (e0.trans (eSec.trans eRing))).symm.injective.nontrivial
/-- Concrete witness on $\mathbb{P}^1_{\mathbb{Q}}$: $\mathcal{O}(1)$ has Euler degree $1 \neq 0$
in $\mathrm{Pic}(\mathbb{P}^1_{\mathbb{Q}}) \simeq \mathbb{Z}$. -/
theorem eulerDegree_projSpaceOne_rat_O1 :
    projectiveLine.picardDegreeEquiv ℚ
        (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme ℚ 2))) = 1 ∧
      LineBundleClass.mk (projSpaceO1Scheme ℚ 2) ≠ 1 := by
  have h1 : projectiveLine.picardDegreeEquiv ℚ
      (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme ℚ 2))) = 1 := by
    rw [projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk]
    exact projectiveLine.eulerDegree_twistingSheaf ℚ 1
  refine ⟨h1, fun htriv ↦ ?_⟩
  rw [htriv, show Additive.ofMul (1 : LineBundleClass (projectiveLine ℚ)) = 0 from rfl,
    map_zero] at h1; norm_num at h1
/-- Concrete $\mathrm{GL}_2(\mathbb{Q})$ witness: the nontrivial coordinate swap matrix acts
trivially on every hyperplane power $\xi^j$ on $\mathbb{P}^1_{\mathrm{Spec}(\mathbb{Q})}$. -/
theorem exists_ne_one_gl2_rat_fixing_hyperplanePow (j : ℕ) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℚ, g ≠ 1 ∧
      smallEtaleTateTwistCohomologyPullback (projSpaceOverGLAut ℚ 2 g).asIso.hom 2
          (isUnit_natCast_of_hom (projSpaceProj (Spec (.of ℚ)) 2)
            (isUnitSpecOfField (show IsUnit (2 : ℚ) by norm_num))) j (2 * j)
          (projSpaceHyperplanePow (Spec (.of ℚ)) 2 2
            (isUnitSpecOfField (show IsUnit (2 : ℚ) by norm_num)) j) =
        projSpaceHyperplanePow (Spec (.of ℚ)) 2 2
          (isUnitSpecOfField (show IsUnit (2 : ℚ) by norm_num)) j := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun a b ↦ if a = b then 0 else 1
  have hMM : M * M = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  let g : Matrix.GeneralLinearGroup (Fin 2) ℚ := ⟨M, M, hMM, hMM⟩
  refine ⟨g, fun h1 ↦ ?_, projSpaceHyperplanePow_gl_invariant ℚ 2 2 (by norm_num) g j⟩
  have h00 := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ u.val 0 0) h1
  simp [g, M] at h00
/-- Over $\Omega = \mathrm{SeparableClosure}(\mathbb{Q})$, every positive-degree Tate-twisted
cohomology group of $\mathbb{P}^0_\Omega$ vanishes. -/
theorem subsingleton_projSpaceZero_sepClosedRat_H_succ (i : ℤ) (q : ℕ) :
    Subsingleton ((smallEtaleTateTwist
      (projSpaceOver (Spec (.of (SeparableClosure ℚ))) 1) 2 i).H (q + 1)) := by
  have h2 : IsUnit (2 : SeparableClosure ℚ) := isUnit_iff_ne_zero.mpr <| by
    simpa only [map_ofNat, map_zero] using
      (algebraMap ℚ (SeparableClosure ℚ)).injective.ne (show (2 : ℚ) ≠ 0 by norm_num)
  exact (projSpaceZeroEtaleCohomologyAddEquiv (Spec (.of (SeparableClosure ℚ))) 2
    (isUnitSpecOfField h2) i (q + 1)).symm.injective.subsingleton
/-- Sharpness in characteristic $2$: over $\Omega = \mathrm{SeparableClosure}(\mathbb{F}_2)$,
$2$ is not a unit and $\mu_2(\Omega)$ collapses to a singleton. -/
theorem not_isUnit_two_and_subsingleton_rootsOfUnity_sepClosed_charTwo :
    ¬ IsUnit (2 : SeparableClosure (ZMod 2)) ∧
      Subsingleton (rootsOfUnity 2 (SeparableClosure (ZMod 2))) := by
  let Ω := SeparableClosure (ZMod 2)
  have h2zero : (2 : Ω) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) Ω) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  refine ⟨by rw [h2zero]; exact not_isUnit_zero, ⟨fun a b ↦ Subtype.ext <| Units.ext ?_⟩⟩
  have hsq (u : rootsOfUnity 2 Ω) : (u.1 : Ω) = 1 := by
    have hu : (u.1 : Ω) ^ 2 = 1 := congrArg Units.val ((mem_rootsOfUnity 2 u.1).mp u.2)
    have hfac : ((u.1 : Ω) - 1) ^ 2 = 0 := by
      have h1 : ((u.1 : Ω) - 1) ^ 2 = (u.1 : Ω) ^ 2 - (2 : Ω) * (u.1 : Ω) + 1 := by ring
      rw [h1, hu, h2zero, zero_mul, sub_zero, show (1 : Ω) + 1 = 2 by ring, h2zero]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hfac)
  exact (hsq a).trans (hsq b).symm
end ConcreteWitnesses
end PaperLib
