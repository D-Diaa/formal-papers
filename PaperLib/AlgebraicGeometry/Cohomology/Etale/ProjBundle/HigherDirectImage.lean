module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
public import PaperLib.AlgebraicGeometry.DerivedSheaves.Hypercohomology.Acyclic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleProjSpace

import TauCeti.CategoryTheory.Abelian.Injective.Ext

/-!
# Higher Direct Images and the Relative Leray–Hirsch Theorem for Projective Space

We prove bounded-below derived Grothendieck composition $R\Gamma(Y_{\mathrm{ét}},
Rf_{*, \mathrm{ét}} K) \cong R\Gamma(X_{\mathrm{ét}}, K)$ for every morphism $f : X \to Y$.
Throughout, $F[-p]$ denotes `(DerivedCategory.Plus.singleFunctor C p).obj F` placing $F$ in
cohomological degree $+p$, so $F[0]$ sits in degree $0$ and
$\mathrm{Ext}^p(A, B) = \mathrm{Hom}_{D^+}(A[-p], B[0])$. We construct the $D^+$ Leray–Hirsch
splitting $\bigoplus_{j = 0}^{N - 1} \mu_{n, S}^{\otimes (i - j)}[-2j] \to
R\pi_{*, \mathrm{ét}}(\mu_{n, \mathbb{P}^{N-1}_S}^{\otimes i}[0])$ for $\pi : \mathbb{P}^{N-1}_S
\to S$, characterize when it is an isomorphism in terms of $R^q \pi_* \mu_n^{\otimes i}$, and
deduce relative Leray–Hirsch whenever it is an isomorphism (proved unconditionally for $N = 1$,
along with $R^0 \pi_* \mu_n \cong \mu_n$ for all $N \ge 1$). Under `HasProjProperBaseChange` on
$S$, we compute all $R^q \pi_* \mu_n^{\otimes i}$, deduce relative Leray–Hirsch on
$H^q_{\mathrm{ét}}(\mathbb{P}^{N-1}_S, \mu_n^{\otimes i})$, prove $\mathrm{GL}_N(R)$-triviality
on every $R^q \pi_* \mu_n^{\otimes i}$, transport even-degree identifications along étale
$f : T \to S$ (when both $S$ and $T$ satisfy `HasProjProperBaseChange`) to get
$f^*_{\mathrm{ét}}(R^{2j} \pi_{S, *} \mu_n^{\otimes i}) \cong R^{2j} \pi_{T, *}
\mu_n^{\otimes i}$ ($0 \le j < N$), and give closed $\mathbb{Q}$ witnesses. All proofs use
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `PaperLib.smallEtalePushforwardCompΓIso`, `PaperLib.instInjectiveSmallEtalePushforward`,
  `PaperLib.smallEtaleDerivedGlobalSectionsCompIso`,
  `PaperLib.smallEtaleHypercohomologyPushforwardIso`,
  `PaperLib.smallEtaleHypercohomologyPushforwardSingleZeroAddEquiv`: Grothendieck comp. on $D^+$.
* `PaperLib.extToSinglePlusHom`, `PaperLib.singlePlusRightDerivedComparison`,
  `PaperLib.projSpaceDerivedSplittingSummand`, `PaperLib.projSpaceDerivedSplitting`,
  `PaperLib.projSpaceHigherDirectImageCupHom`, `PaperLib.isIso_projSpaceDerivedSplitting_iff`,
  `PaperLib.projSpaceRelativeLerayHirschOfIsIso`: $D^+$ splitting and relative Leray–Hirsch.
* `PaperLib.projSpaceZeroHigherDirectImageZeroIso`, `PaperLib.isIso_projSpaceDerivedSplitting_one`,
  `PaperLib.isZero_projSpaceZeroHigherDirectImage_succ`,
  `PaperLib.projSpaceHigherDirectImageZeroMuIso`: unconditional $N = 1$ and $R^0 \pi_* \mu_n$.
* `PaperLib.HasProjProperBaseChange`, `PaperLib.isZero_projSpaceHigherDirectImage`,
  `PaperLib.isIso_projSpaceHigherDirectImageCupHom`, `PaperLib.projSpaceHigherDirectImageEvenIso`,
  `PaperLib.isIso_projSpaceDerivedSplitting`, `PaperLib.projSpaceRelativeLerayHirschEquiv`,
  `PaperLib.projSpaceHigherDirectImageBaseChangeIso`, `PaperLib.projSpaceDerivedGLAction`,
  `PaperLib.projSpaceDerivedSplitting_comp_glAction`, `PaperLib.projSpaceHigherDirectImageGLAction`,
  `PaperLib.projSpaceHigherDirectImage_gl_trivial`: full $R^q \pi_*$, relative Leray–Hirsch,
  even-degree étale base change, $\mathrm{GL}_N$-triviality, and $\mathbb{Q}$ instantiations.

## References
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973;
  P. Deligne, *SGA 4½*, LNM **569**, Springer, 1977; J. S. Milne, *Étale Cohomology*, Ch. VI, §5.
-/

public noncomputable section
open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open scoped TensorProduct PaperLib
universe u
namespace PaperLib
/-! ### 1. Grothendieck Composition $R\Gamma(Y, Rf_* K) \cong R\Gamma(X, K)$ -/
section GrothendieckComposition
private def isTerminal_smallEtaleBaseChange_mkId {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsTerminal (f.smallEtaleBaseChange.obj (Scheme.Etale.mk (𝟙 Y))) := by
  let T₀ := f.smallEtaleBaseChange.obj (Scheme.Etale.mk (𝟙 Y))
  have h1 : IsIso (pullback.snd (𝟙 Y) f) :=
    MorphismProperty.pullback_snd (P := MorphismProperty.isomorphisms Scheme.{u}) (𝟙 Y) f
      inferInstance
  have hT₀ : IsIso T₀.hom :=
    Eq.mp (congrArg IsIso (Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app
      (Scheme.Etale.mk (𝟙 Y))))) (@IsIso.comp_isIso _ _ _ _ _ _ _
        (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app
          (Scheme.Etale.mk (𝟙 Y)))).isIso_hom h1)
  exact IsTerminal.ofUniqueHom
    (fun U ↦ MorphismProperty.Over.homMk (U.hom ≫ inv T₀.hom)
      ((Category.assoc _ _ _).trans ((congrArg (U.hom ≫ ·) (IsIso.inv_hom_id T₀.hom)).trans
        (Category.comp_id _))))
    (fun U m ↦ MorphismProperty.Over.Hom.ext <| (cancel_mono T₀.hom).mp <|
      (MorphismProperty.Over.w m).trans <| ((Category.comp_id U.hom).symm.trans <|
        (congrArg (U.hom ≫ ·) (IsIso.inv_hom_id T₀.hom).symm).trans
          (Category.assoc _ _ _).symm))
/-- Natural isomorphism $\Gamma(Y_{\mathrm{ét}}, -) \circ f_{*, \mathrm{ét}} \cong
\Gamma(X_{\mathrm{ét}}, -)$ on abelian small étale sheaves. -/
def smallEtalePushforwardCompΓIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.smallEtalePushforward AddCommGrpCat.{u} ⋙
        Sheaf.Γ Y.smallEtaleTopology AddCommGrpCat.{u} ≅
      Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u} :=
  let hTY := Scheme.Etale.mkIdTerminal Y; let hTX := isTerminal_smallEtaleBaseChange_mkId f
  Functor.isoWhiskerLeft _ (Sheaf.ΓNatIsoSheafSections Y.smallEtaleTopology AddCommGrpCat.{u} hTY)
    ≪≫ NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp) ≪≫
    (Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology AddCommGrpCat.{u} hTX).symm
/-- Small étale pushforward preserves injective abelian sheaves (since small étale pullback is
left exact). -/
scoped instance instInjectiveSmallEtalePushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective I] :
    Injective ((f.smallEtalePushforward AddCommGrpCat.{u}).obj I) :=
  (f.smallEtaleAdjunction AddCommGrpCat.{u}).map_injective I inferInstance
private def mapCochainComplexPlusCompIso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    (e : F ⋙ G ≅ H) :
    F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ H.mapCochainComplexPlus :=
  ((CochainComplex.Plus.fullyFaithfulι E).whiskeringRight _).preimageIso <|
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F.mapCochainComplexPlus G.mapCochainComplexPlusCompι ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapCochainComplexPlusCompι _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (CochainComplex.Plus.ι C) (Functor.mapHomologicalComplexCompIso e _) ≪≫
      H.mapCochainComplexPlusCompι.symm
private def rightDerivedFunctorPlusCompGenIso {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂]
    [Category* C₃] [Abelian C₁] [Abelian C₂] [Abelian C₃] [EnoughInjectives C₁]
    [EnoughInjectives C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F₁₂ : C₁ ⥤ C₂) (F₂₃ : C₂ ⥤ C₃) (F₁₃ : C₁ ⥤ C₃) [F₁₂.Additive] [F₂₃.Additive] [F₁₃.Additive]
    (e : F₁₂ ⋙ F₂₃ ≅ F₁₃) (RF₁₂ : DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂)
    (α₁₂ : F₁₂.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶ DerivedCategory.Plus.Q ⋙ RF₁₂)
    (hα₁₂ : ∀ L : CochainComplex.Plus (InjectiveObject C₁),
      IsIso (α₁₂.app ((InjectiveObject.ι C₁).mapCochainComplexPlus.obj L)))
    (hInj : ∀ I : C₁, Injective I → Injective (F₁₂.obj I)) :
    F₁₃.rightDerivedFunctorPlus ≅ RF₁₂ ⋙ F₂₃.rightDerivedFunctorPlus := by
  let ePlus := mapCochainComplexPlusCompIso F₁₂ F₂₃ F₁₃ e
  let τ : F₁₃.rightDerivedFunctorPlus ⟶ RF₁₂ ⋙ F₂₃.rightDerivedFunctorPlus :=
    Functor.natTransOfIsRightDerivedFunctorComp ePlus
      DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
      (CochainComplex.Plus.quasiIso C₁) α₁₂ F₂₃.rightDerivedFunctorPlusUnit
      F₁₃.rightDerivedFunctorPlusUnit
  have _ (K : DerivedCategory.Plus C₁) : IsIso (τ.app K) := by
    obtain ⟨n, hn⟩ := K.property; have : K.IsGE n := (DerivedCategory.Plus.isGE_ι_obj_iff K n).mp hn
    obtain ⟨L, _, ⟨eL⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K n
    let L₁ := (InjectiveObject.ι C₁).mapCochainComplexPlus.obj L
    let L₂_raw : CochainComplex (InjectiveObject C₂) ℤ :=
      HomologicalComplex.liftObjectProperty (isInjective C₂)
        ((F₁₂.mapHomologicalComplex (.up ℤ)).obj L₁.obj) (fun k ↦ hInj _ (L.obj.X k).property)
    obtain ⟨m, hm⟩ := L.property
    have hL₂_ge : L₂_raw.IsStrictlyGE m := by
      have : CochainComplex.IsStrictlyGE L₁.obj m :=
        (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C₁) m).mpr
          hm
      have : CochainComplex.IsStrictlyGE ((F₁₂.mapHomologicalComplex (.up ℤ)).obj L₁.obj) m :=
        inferInstance
      rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C₂) m]
    let L₂ : CochainComplex.Plus (InjectiveObject C₂) := ⟨L₂_raw, m, hL₂_ge⟩
    let eInj : F₁₂.mapCochainComplexPlus.obj L₁ ≅
        (InjectiveObject.ι C₂).mapCochainComplexPlus.obj L₂ :=
      (CochainComplex.Plus.fullyFaithfulι C₂).preimageIso
        (HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _)
          (fun _ _ _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm))
    have h23 : IsIso (F₂₃.rightDerivedFunctorPlusUnit.app (F₁₂.mapCochainComplexPlus.obj L₁)) := by
      have : IsIso (F₂₃.rightDerivedFunctorPlusUnit.app
          ((InjectiveObject.ι C₂).mapCochainComplexPlus.obj L₂)) := inferInstance
      have : IsIso (F₂₃.rightDerivedFunctorPlusUnit.app (F₁₂.mapCochainComplexPlus.obj L₁) ≫
          (DerivedCategory.Plus.Q ⋙ F₂₃.rightDerivedFunctorPlus).map eInj.hom) := by
        rw [← F₂₃.rightDerivedFunctorPlusUnit.naturality eInj.hom]; infer_instance
      exact IsIso.of_isIso_comp_right
        (F₂₃.rightDerivedFunctorPlusUnit.app (F₁₂.mapCochainComplexPlus.obj L₁))
        ((DerivedCategory.Plus.Q ⋙ F₂₃.rightDerivedFunctorPlus).map eInj.hom)
    have hQL : IsIso (τ.app (DerivedCategory.Plus.Q.obj L₁)) :=
      Functor.isIso_natTransOfIsRightDerivedFunctorComp_app ePlus DerivedCategory.Plus.Q
        DerivedCategory.Plus.Q DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C₁) α₁₂
        F₂₃.rightDerivedFunctorPlusUnit F₁₃.rightDerivedFunctorPlusUnit L₁ inferInstance (hα₁₂ L)
        h23
    have : IsIso (F₁₃.rightDerivedFunctorPlus.map eL.hom ≫ τ.app K) := by
      rw [τ.naturality eL.hom]; infer_instance
    exact IsIso.of_isIso_comp_left (F₁₃.rightDerivedFunctorPlus.map eL.hom) (τ.app K)
  have : IsIso τ := NatIso.isIso_of_isIso_app τ; exact asIso τ
/-- **Grothendieck composition isomorphism on $D^+$**: for any scheme morphism $f : X \to Y$,
$R\Gamma(X_{\mathrm{ét}}, -) \cong R\Gamma(Y_{\mathrm{ét}}, -) \circ Rf_{*, \mathrm{ét}}$. -/
def smallEtaleDerivedGlobalSectionsCompIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}] :
    Sheaf.derivedGlobalSectionsPlus X.smallEtaleTopology AddCommGrpCat.{u} ≅
      f.smallEtaleBaseChange.sheafDerivedPushforwardPlus AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology ⋙
        Sheaf.derivedGlobalSectionsPlus Y.smallEtaleTopology AddCommGrpCat.{u} :=
  let F₁₂ := f.smallEtalePushforward AddCommGrpCat.{u}
  rightDerivedFunctorPlusCompGenIso F₁₂
    (Sheaf.Γ Y.smallEtaleTopology AddCommGrpCat.{u})
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}) (smallEtalePushforwardCompΓIso f)
    F₁₂.rightDerivedFunctorPlus F₁₂.rightDerivedFunctorPlusUnit (fun _ ↦ inferInstance)
    (fun I _ ↦ instInjectiveSmallEtalePushforward f I)
/-- Hypercohomology comparison $\mathbb{H}^q(X_{\mathrm{ét}}, K) \cong
\mathbb{H}^q(Y_{\mathrm{ét}}, Rf_{*, \mathrm{ét}} K)$ for any scheme morphism $f : X \to Y$. -/
def smallEtaleHypercohomologyPushforwardIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}]
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})) (q : ℤ) :
    (Sheaf.hypercohomologyFunctor X.smallEtaleTopology AddCommGrpCat.{u} q).obj K ≅
      (Sheaf.hypercohomologyFunctor Y.smallEtaleTopology AddCommGrpCat.{u} q).obj
        ((f.smallEtaleBaseChange.sheafDerivedPushforwardPlus AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).obj K) :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} q).mapIso
    ((smallEtaleDerivedGlobalSectionsCompIso f).app K)
private def uliftAbFunctor : AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u + 1} where
  obj G := AddCommGrpCat.of (ULift.{u + 1} G)
  map f := AddCommGrpCat.ofHom
    (AddEquiv.ulift.symm.toAddMonoidHom.comp (f.hom.comp AddEquiv.ulift.toAddMonoidHom))
  map_id _ := by ext ⟨_⟩; rfl
  map_comp _ _ := by ext ⟨_⟩; rfl
private instance : (uliftAbFunctor.{u}).Additive where
  map_add := by intros; ext ⟨_⟩; rfl
private instance : (uliftAbFunctor.{u}).PreservesHomology :=
  ((Functor.exact_tfae uliftAbFunctor.{u}).out 2 3).mp fun _ hS ↦ by
    rw [ShortComplex.ab_exact_iff] at hS ⊢
    rintro ⟨x⟩ hx
    obtain ⟨y, hy⟩ := hS x (congrArg ULift.down hx); exact ⟨⟨y⟩, congrArg ULift.up hy⟩
private def smallEtaleRightDerivedGlobalSectionsAddEquivH (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).rightDerived q).obj F ≃+ F.H q := by
  let J := X.smallEtaleTopology
  let constZ := (constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let linCoy := (linearCoyoneda ℤ (Sheaf J AddCommGrpCat.{u})).obj (op constZ)
  let fg := forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat.{u + 1}
  have _ : fg.PreservesHomology :=
    ((Functor.exact_tfae fg).out 4 3 rfl rfl).mp ⟨inferInstance, inferInstance⟩
  let adj := constantSheafΓAdj J AddCommGrpCat.{u}
  have _ : (constantSheaf J AddCommGrpCat.{u}).Additive := adj.left_adjoint_additive
  let eΓ : Sheaf.Γ J AddCommGrpCat.{u} ⋙ uliftAbFunctor.{u} ≅ linCoy ⋙ fg :=
    NatIso.ofComponents
      (fun G ↦ AddEquiv.toAddCommGrpIso <| AddEquiv.ulift.trans <|
        (AddCommGrpCat.uliftZMultiplesAddEquiv ((Sheaf.Γ J AddCommGrpCat.{u}).obj G)).symm.trans
          (adj.homAddEquiv _ G).symm)
      (fun {G₁ G₂} f ↦ by
        ext ⟨x⟩; apply (adj.homEquiv _ G₂).injective
        change (adj.homEquiv _ G₂) (((adj.homEquiv _ G₂).symm _)) =
          (adj.homEquiv _ G₂) (((adj.homEquiv _ G₁).symm _) ≫ f)
        rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
        ext ⟨m⟩; exact (map_zsmul ((Sheaf.Γ J AddCommGrpCat.{u}).map f).hom m x).symm)
  let R := injectiveResolution F
  let e1 := uliftAbFunctor.{u}.mapIso (R.isoRightDerivedObj (Sheaf.Γ J AddCommGrpCat.{u}) q) ≪≫
    ((uliftAbFunctor.{u}.mapHomologicalComplexCompHomologyFunctorIso _ q).app _).symm
  let e2 : ((uliftAbFunctor.{u}.mapHomologicalComplex _).obj
        (((Sheaf.Γ J AddCommGrpCat.{u}).mapHomologicalComplex _).obj R.cocomplex)).homology q ≅
      fg.obj ((R.linearCoyonedaComplex ℤ constZ).homology q) :=
    (HomologicalComplex.homologyFunctor _ _ q).mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app R.cocomplex ≪≫
        (NatIso.mapHomologicalComplex eΓ _).app R.cocomplex ≪≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (linCoy ⋙ fg)) _).app R.cocomplex).symm)
      ≪≫ (fg.mapHomologicalComplexCompHomologyFunctorIso _ q).app _
  let hLin := R.homologyLinearCoyonedaEquiv (k := ℤ) (X := constZ) q
  exact AddEquiv.ulift.symm.trans <|
    (e1 ≪≫ e2).addCommGroupIsoToAddEquiv.trans (AddEquiv.mk' hLin.toEquiv hLin.map_add)
/-- For any abelian small étale sheaf $F$ on $X$ and any $q \in \mathbb{N}$,
$\mathbb{H}^q(Y_{\mathrm{ét}}, Rf_{*, \mathrm{ét}} F[0]) \simeq H^q_{\mathrm{ét}}(X, F)$. -/
def smallEtaleHypercohomologyPushforwardSingleZeroAddEquiv {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    ((Sheaf.hypercohomologyFunctor Y.smallEtaleTopology AddCommGrpCat.{u} (q : ℤ)).obj
        ((f.smallEtaleBaseChange.sheafDerivedPushforwardPlus AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) ≃+ F.H q :=
  ((smallEtaleHypercohomologyPushforwardIso f
    ((DerivedCategory.Plus.singleFunctor _ 0).obj F) (q : ℤ)).symm).addCommGroupIsoToAddEquiv.trans
    ((((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).singleZeroCompRightDerivedPlusCohomologyIso
      q).app F).addCommGroupIsoToAddEquiv.trans
      (smallEtaleRightDerivedGlobalSectionsAddEquivH X F q))
end GrothendieckComposition
/-! ### 2. The $D^+$ Leray–Hirsch Splitting and Unconditional Relative Leray–Hirsch -/
section DerivedLerayHirsch
/-- Convert an extension class $\alpha \in \mathrm{Ext}^m_C(X, Y)$ into the corresponding
derived-category morphism $X[-m] \to Y[0]$ in $D^+(C)$. -/
@[expose] def extToSinglePlusHom {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    [HasExt.{u} C] {X Y : C} {m : ℕ} (α : Ext.{u} X Y m) :
    (DerivedCategory.Plus.singleFunctor C (m : ℤ)).obj X ⟶
      (DerivedCategory.Plus.singleFunctor C 0).obj Y :=
  (DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.preimage <|
    ((DerivedCategory.singleFunctors C).shiftIso (-(m : ℤ)) (m : ℤ) 0
        (neg_add_cancel (m : ℤ))).inv.app X ≫
      (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map α.hom ≫
      (shiftFunctorCompIsoId (DerivedCategory C) (m : ℤ) (-(m : ℤ))
        (add_neg_cancel (m : ℤ))).hom.app ((DerivedCategory.singleFunctor C 0).obj Y)
private def singlePlusObj (C : Type*) [Category* C] [Abelian C] (p : ℤ) (X : C) :
    CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C p).obj X, p, inferInstance⟩
private def singlePlusToQ (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]
    (p : ℤ) (X : C) :
    (DerivedCategory.Plus.singleFunctor C p).obj X ≅
      DerivedCategory.Plus.Q.obj (singlePlusObj C p X) :=
  DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
    ((DerivedCategory.Plus.singleFunctorιIso C p).app X ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C p).app X ≪≫
      (DerivedCategory.Plus.QCompιIso C).symm.app (singlePlusObj C p X))
/-- Canonical derived-unit comparison $(F X)[-p] \to RF(X[-p])$ in $D^+(D)$ for any additive
functor $F : C \to D$ with `[EnoughInjectives C]`. -/
@[expose] def singlePlusRightDerivedComparison {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] (p : ℤ) (X : C) :
    (DerivedCategory.Plus.singleFunctor D p).obj (F.obj X) ⟶
      F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C p).obj X) :=
  let objD : CochainComplex.Plus D := ⟨(CochainComplex.singleFunctor D p).obj (F.obj X), p,
    inferInstance⟩
  let objC : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C p).obj X, p, inferInstance⟩
  let toQD := DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
    ((DerivedCategory.Plus.singleFunctorιIso D p).app (F.obj X) ≪≫
      (DerivedCategory.singleFunctorIsoCompQ D p).app (F.obj X) ≪≫
      (DerivedCategory.Plus.QCompιIso D).symm.app objD)
  let toQC := DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
    ((DerivedCategory.Plus.singleFunctorιIso C p).app X ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C p).app X ≪≫
      (DerivedCategory.Plus.QCompιIso C).symm.app objC)
  let φF : objD ⟶ F.mapCochainComplexPlus.obj objC :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.app X)
  toQD.hom ≫ DerivedCategory.Plus.Q.map φF ≫ F.rightDerivedFunctorPlusUnit.app objC ≫
    F.rightDerivedFunctorPlus.map toQC.inv
/-- At degree $0$, `singlePlusRightDerivedComparison` agrees with
`Functor.singleZeroRightDerivedFunctorPlusComparison`. -/
@[simp]
lemma singlePlusRightDerivedComparison_zero {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] (X : C) :
    singlePlusRightDerivedComparison F 0 X = F.singleZeroRightDerivedFunctorPlusComparison.app X :=
  (F.singleZeroRightDerivedFunctorPlusComparison_app X).symm
/-- The $j$-th summand $\mu_{n, S}^{\otimes (i - j)}[-2j] \to
R\pi_* (\mu_{n, \mathbb{P}}^{\otimes i}[0])$ of the $D^+$ Leray–Hirsch splitting morphism. -/
@[expose] def projSpaceDerivedSplittingSummand (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ)
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})]
    (j : Fin N) :
    (DerivedCategory.Plus.singleFunctor (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
        (2 * j.val : ℤ)).obj (smallEtaleTateTwist S n (i - j.val)) ⟶
      ((projSpaceProj S N).smallEtaleBaseChange.sheafDerivedPushforwardPlus AddCommGrpCat.{u}
          S.smallEtaleTopology (projSpaceOver S N).smallEtaleTopology).obj
        ((DerivedCategory.Plus.singleFunctor
            (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u}) 0).obj
          (smallEtaleTateTwist (projSpaceOver S N) n i)) :=
  let π := projSpaceProj S N; let pf := π.smallEtalePushforward AddCommGrpCat.{u}
  (DerivedCategory.Plus.singleFunctor _ (2 * j.val : ℤ)).map
      (smallEtaleTateTwistPushforwardHom π n hn (i - j.val)) ≫
    singlePlusRightDerivedComparison pf (2 * j.val : ℤ)
      (smallEtaleTateTwist (projSpaceOver S N) n (i - j.val)) ≫
    pf.rightDerivedFunctorPlus.map
      (extToSinglePlusHom (projSpaceHyperplaneExtClass S N n hn i j.val))
/-- **Canonical $D^+(S_{\mathrm{ét}}, \mathbf{Ab})$ Leray–Hirsch splitting morphism**
$\bigoplus_{j < N} \mu_{n, S}^{\otimes (i - j)}[-2j] \to
R\pi_{*, \mathrm{ét}}(\mu_{n, \mathbb{P}^{N-1}_S}^{\otimes i}[0])$. -/
@[expose] def projSpaceDerivedSplitting (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ)
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})] :
    (⨁ fun j : Fin N ↦
        (DerivedCategory.Plus.singleFunctor (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
          (2 * j.val : ℤ)).obj (smallEtaleTateTwist S n (i - j.val))) ⟶
      ((projSpaceProj S N).smallEtaleBaseChange.sheafDerivedPushforwardPlus AddCommGrpCat.{u}
          S.smallEtaleTopology (projSpaceOver S N).smallEtaleTopology).obj
        ((DerivedCategory.Plus.singleFunctor
            (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u}) 0).obj
          (smallEtaleTateTwist (projSpaceOver S N) n i)) :=
  biproduct.desc (projSpaceDerivedSplittingSummand S N n hn i)
@[reassoc (attr := simp)]
lemma biproduct_ι_projSpaceDerivedSplitting (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ)
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})]
    (j : Fin N) :
    biproduct.ι _ j ≫ projSpaceDerivedSplitting S N n hn i =
      projSpaceDerivedSplittingSummand S N n hn i j := biproduct.ι_desc _ j
private def singlePlusCompHomologyFunctorIso (C : Type*) [Category* C] [Abelian C]
    [HasDerivedCategory C] (p : ℤ) :
    DerivedCategory.Plus.singleFunctor C p ⋙ DerivedCategory.Plus.homologyFunctor C p ≅ 𝟭 C :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C p) _ ≪≫
    DerivedCategory.singleFunctorCompHomologyFunctorIso C p
/-- Canonical sheaf morphism $\mu_{n, S}^{\otimes (i - j)} \to
R^{2j}\pi_{*, \mathrm{ét}} \mu_{n, \mathbb{P}^{N-1}_S}^{\otimes i}$ extracted as the
degree-$2j$ cohomology of the $j$-th Leray–Hirsch splitting summand. -/
@[expose] def projSpaceHigherDirectImageCupHom (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ)
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})]
    (j : Fin N) :
    smallEtaleTateTwist S n (i - j.val) ⟶
      ((projSpaceProj S N).smallEtaleHigherDirectImage (2 * j.val)).obj
        (smallEtaleTateTwist (projSpaceOver S N) n i) :=
  let C_S := Sheaf S.smallEtaleTopology AddCommGrpCat.{u}
  let eH := (Functor.associator (DerivedCategory.Plus.singleFunctor C_S (2 * j.val : ℤ))
      DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor C_S (2 * j.val : ℤ))).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C_S (2 * j.val : ℤ)) _ ≪≫
    DerivedCategory.singleFunctorCompHomologyFunctorIso C_S (2 * j.val : ℤ)
  (eH.app (smallEtaleTateTwist S n (i - j.val))).inv ≫
    (DerivedCategory.Plus.homologyFunctor C_S (2 * j.val : ℤ)).map
      (projSpaceDerivedSplittingSummand S N n hn i j) ≫
    (((projSpaceProj S N).smallEtaleBaseChange.singleZeroCompSheafHyperDirectImageIso
      AddCommGrpCat.{u} S.smallEtaleTopology (projSpaceOver S N).smallEtaleTopology
      (2 * j.val)).app (smallEtaleTateTwist (projSpaceOver S N) n i)).hom
/-- **Derived splitting isomorphism criterion**: `projSpaceDerivedSplitting` is an isomorphism in
$D^+(S_{\mathrm{ét}}, \mathbf{Ab})$ if and only if each `projSpaceHigherDirectImageCupHom` is an
isomorphism and every odd or degree $\ge 2N$ higher direct image vanishes. -/
theorem isIso_projSpaceDerivedSplitting_iff (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ)
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})] :
    IsIso (projSpaceDerivedSplitting S N n hn i) ↔
      (∀ j : Fin N, IsIso (projSpaceHigherDirectImageCupHom S N n hn i j)) ∧
      (∀ q : ℕ, (Odd q ∨ 2 * N ≤ q) →
        IsZero (((projSpaceProj S N).smallEtaleHigherDirectImage q).obj
          (smallEtaleTateTwist (projSpaceOver S N) n i))) := by
  let C_S := Sheaf S.smallEtaleTopology AddCommGrpCat.{u}
  let H_S := DerivedCategory.Plus.homologyFunctor C_S
  let π := projSpaceProj S N
  let F_j : Fin N → DerivedCategory.Plus C_S := fun j ↦
    (DerivedCategory.Plus.singleFunctor C_S (2 * j.val : ℤ)).obj
      (smallEtaleTateTwist S n (i - j.val))
  let RHS := (π.smallEtaleBaseChange.sheafDerivedPushforwardPlus AddCommGrpCat.{u}
    S.smallEtaleTopology (projSpaceOver S N).smallEtaleTopology).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (smallEtaleTateTwist (projSpaceOver S N) n i))
  have hSummandZero (m : ℤ) (j : Fin N) (hm : m ≠ (2 * j.val : ℤ)) :
      IsZero ((H_S m).obj (F_j j)) := by
    by_cases hlt : m < (2 * j.val : ℤ)
    · exact DerivedCategory.Plus.isZero_homology_of_isGE (F_j j) (2 * j.val : ℤ) m hlt
    · exact DerivedCategory.Plus.isZero_homology_of_isLE (F_j j) (2 * j.val : ℤ) m (by omega)
  let hBiprod (m : ℤ) : (H_S m).obj (⨁ F_j) ≅ ⨁ fun j : Fin N ↦ (H_S m).obj (F_j j) :=
    (H_S m).mapBiproduct F_j
  have hLZero (m : ℤ) (hm : ∀ j : Fin N, m ≠ (2 * j.val : ℤ)) : IsZero ((H_S m).obj (⨁ F_j)) := by
    refine IsZero.of_iso ?_ (hBiprod m)
    rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext'; intro j
    exact (hSummandZero m j (hm j)).eq_of_src _ _
  have hInjIso (j : Fin N) : IsIso ((H_S (2 * j.val : ℤ)).map (biproduct.ι F_j j)) := by
    let eB := hBiprod (2 * j.val : ℤ)
    have _ : HasFiniteBiproducts C_S := Abelian.hasFiniteBiproducts
    have hι : IsIso (biproduct.ι (fun k : Fin N ↦ (H_S (2 * j.val : ℤ)).obj (F_j k)) j) := by
      refine ⟨⟨biproduct.π _ j, biproduct.ι_π_self _ j, ?_⟩⟩
      apply biproduct.hom_ext'; intro k
      by_cases hkj : k = j
      · subst hkj; simp
      · exact (hSummandZero (2 * j.val : ℤ) k (by intro h; apply hkj; ext; omega)).eq_of_src _ _
    have hcomp : biproduct.ι (fun k : Fin N ↦ (H_S (2 * j.val : ℤ)).obj (F_j k)) j ≫ eB.inv =
        (H_S (2 * j.val : ℤ)).map (biproduct.ι F_j j) := by
      dsimp only [eB, hBiprod]; rw [Functor.mapBiproduct_inv]; exact biproduct.ι_desc _ j
    exact hcomp ▸ inferInstance
  rw [DerivedCategory.Plus.isIso_iff]; constructor
  · intro hAll; refine ⟨fun j ↦ ?_, fun q hq ↦ ?_⟩
    · have hA := hAll (2 * j.val : ℤ); have hB := hInjIso j
      have hSum : IsIso ((H_S (2 * j.val : ℤ)).map
          (projSpaceDerivedSplittingSummand S N n hn i j)) := by
        rw [← biproduct_ι_projSpaceDerivedSplitting S N n hn i j, Functor.map_comp]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ hB hA
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        ((singlePlusCompHomologyFunctorIso C_S (2 * j.val : ℤ)).app _).symm.isIso_hom
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hSum
          ((π.smallEtaleBaseChange.singleZeroCompSheafHyperDirectImageIso AddCommGrpCat.{u}
            S.smallEtaleTopology (projSpaceOver S N).smallEtaleTopology
            (2 * j.val)).app _).isIso_hom)
    · have _ := hAll (q : ℤ)
      exact ((hLZero (q : ℤ) fun j ↦ by rcases hq with ⟨k, rfl⟩ | hge <;> omega).of_iso
        (asIso ((H_S (q : ℤ)).map (projSpaceDerivedSplitting S N n hn i))).symm).of_iso
        ((π.smallEtaleBaseChange.singleZeroCompSheafHyperDirectImageIso AddCommGrpCat.{u}
          S.smallEtaleTopology (projSpaceOver S N).smallEtaleTopology q).app _).symm
  · rintro ⟨hCup, hVan⟩ m
    by_cases hm : m < 0
    · have hRZero : IsZero ((H_S m).obj RHS) :=
        π.smallEtaleBaseChange.isZero_sheafHyperDirectImage_singleZero_of_neg AddCommGrpCat.{u}
          S.smallEtaleTopology (projSpaceOver S N).smallEtaleTopology _ hm
      exact ⟨⟨0, (hLZero m fun j ↦ by omega).eq_of_src _ _, hRZero.eq_of_src _ _⟩⟩
    · obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = (q : ℤ) := ⟨m.toNat, by omega⟩
      by_cases hq : Odd q ∨ 2 * N ≤ q
      · have hRZero : IsZero ((H_S (q : ℤ)).obj RHS) :=
          (hVan q hq).of_iso ((π.smallEtaleBaseChange.singleZeroCompSheafHyperDirectImageIso
            AddCommGrpCat.{u} S.smallEtaleTopology (projSpaceOver S N).smallEtaleTopology q).app _)
        exact ⟨⟨0, (hLZero (q : ℤ) fun j ↦ by rcases hq with ⟨k, rfl⟩ | hge <;> omega).eq_of_src
          _ _, hRZero.eq_of_src _ _⟩⟩
      · push Not at hq
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = 2 * k := by obtain ⟨k, hk⟩ := hq.1; exact ⟨k, by omega⟩
        let j : Fin N := ⟨k, by omega⟩; have _ := hInjIso j
        have hSumIso : IsIso ((H_S (2 * j.val : ℤ)).map
            (projSpaceDerivedSplittingSummand S N n hn i j)) := by
          let e1 := ((singlePlusCompHomologyFunctorIso C_S (2 * j.val : ℤ)).app
            (smallEtaleTateTwist S n (i - j.val))).symm
          let e2 := (π.smallEtaleBaseChange.singleZeroCompSheafHyperDirectImageIso AddCommGrpCat.{u}
            S.smallEtaleTopology (projSpaceOver S N).smallEtaleTopology (2 * j.val)).app
            (smallEtaleTateTwist (projSpaceOver S N) n i)
          have hRight := @IsIso.of_isIso_comp_left _ _ _ _ _ e1.hom _ e1.isIso_hom (hCup j)
          exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ e2.hom e2.isIso_hom hRight
        have hEq : (H_S (2 * j.val : ℤ)).map (biproduct.ι F_j j) ≫
            (H_S (2 * j.val : ℤ)).map (projSpaceDerivedSplitting S N n hn i) =
            (H_S (2 * j.val : ℤ)).map (projSpaceDerivedSplittingSummand S N n hn i j) := by
          rw [← Functor.map_comp, biproduct_ι_projSpaceDerivedSplitting]
        have _ : IsIso ((H_S (2 * j.val : ℤ)).map (biproduct.ι F_j j) ≫
            (H_S (2 * j.val : ℤ)).map (projSpaceDerivedSplitting S N n hn i)) := hEq.symm ▸ hSumIso
        simpa [j] using IsIso.of_isIso_comp_left ((H_S (2 * j.val : ℤ)).map (biproduct.ι F_j j))
          ((H_S (2 * j.val : ℤ)).map (projSpaceDerivedSplitting S N n hn i))
/-- **Unconditional relative Leray–Hirsch equivalence**: whenever `projSpaceDerivedSplitting` is
an isomorphism in $D^+(S_{\mathrm{ét}}, \mathbf{Ab})$, étale cohomology of $\mathbb{P}^{N-1}_S$
splits canonically as
$\bigoplus_{j < N,\; 2j \le q} H^{q - 2j}_{\mathrm{ét}}(S, \mu_n^{\otimes (i - j)}) \simeq
H^q_{\mathrm{ét}}(\mathbb{P}^{N-1}_S, \mu_n^{\otimes i})$. -/
@[expose] def projSpaceRelativeLerayHirschOfIsIso (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) (q : ℕ)
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}]
    [IsIso (projSpaceDerivedSplitting S N n hn i)] :
    (∀ j : {j : Fin N // 2 * j.val ≤ q},
        (smallEtaleTateTwist S n (i - j.1.val)).H (q - 2 * j.1.val)) ≃+
      (smallEtaleTateTwist (projSpaceOver S N) n i).H q := by
  let C_S := Sheaf S.smallEtaleTopology AddCommGrpCat.{u}
  let Hq := Sheaf.hypercohomologyFunctor S.smallEtaleTopology AddCommGrpCat.{u} (q : ℤ)
  let F_j (j : Fin N) := (DerivedCategory.Plus.singleFunctor C_S (2 * j.val : ℤ)).obj
    (smallEtaleTateTwist S n (i - j.val))
  let eSplit := Hq.mapIso (asIso (projSpaceDerivedSplitting S N n hn i))
  let eBiprod := Hq.mapBiproduct F_j; let ΓS := Sheaf.Γ S.smallEtaleTopology AddCommGrpCat.{u}
  let ePi :=
    (AddCommGrpCat.biproductIsoPi (fun j : Fin N ↦ Hq.obj (F_j j))).addCommGroupIsoToAddEquiv
  let eTerm (j : {j : Fin N // 2 * j.val ≤ q}) :
      (smallEtaleTateTwist S n (i - j.1.val)).H (q - 2 * j.1.val) ≃+ Hq.obj (F_j j.1) :=
    let G := smallEtaleTateTwist S n (i - j.1.val); let m := q - 2 * j.1.val
    let eIso := (ΓS.singleCompRightDerivedPlusCohomologyIso (2 * j.1.val : ℤ) (q : ℤ) m
      (by omega)).app G ≪≫ ((ΓS.singleZeroCompRightDerivedPlusCohomologyIso m).app G).symm ≪≫
      smallEtaleHypercohomologyPushforwardIso (𝟙 S)
        ((DerivedCategory.Plus.singleFunctor C_S 0).obj G) (m : ℤ)
    (eIso.addCommGroupIsoToAddEquiv.trans
      (smallEtaleHypercohomologyPushforwardSingleZeroAddEquiv (𝟙 S) G m)).symm
  let eFilter : (∀ j : {j : Fin N // 2 * j.val ≤ q},
        (smallEtaleTateTwist S n (i - j.1.val)).H (q - 2 * j.1.val)) ≃+
      (∀ j : Fin N, Hq.obj (F_j j)) :=
    { toFun := fun v j ↦ if h : 2 * j.val ≤ q then eTerm ⟨j, h⟩ (v ⟨j, h⟩) else 0
      invFun := fun w j ↦ (eTerm j).symm (w j.1)
      left_inv := fun v ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj]
      right_inv := fun w ↦ funext fun j ↦ by
        by_cases hj : 2 * j.val ≤ q
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          have : Subsingleton (Hq.obj (F_j j)) := AddCommGrpCat.isZero_iff_subsingleton.mp <|
            ΓS.isZero_rightDerivedPlusCohomology_single_of_lt
              (smallEtaleTateTwist S n (i - j.val)) (p := (2 * j.val : ℤ)) (n := (q : ℤ)) (by omega)
          exact Subsingleton.elim _ _
      map_add' := fun _ _ ↦ funext fun j ↦ by by_cases hj : 2 * j.val ≤ q <;> simp [hj] }
  exact eFilter.trans (ePi.symm.trans ((eBiprod.symm ≪≫ eSplit).addCommGroupIsoToAddEquiv.trans
    (smallEtaleHypercohomologyPushforwardSingleZeroAddEquiv (projSpaceProj S N)
      (smallEtaleTateTwist (projSpaceOver S N) n i) q)))
end DerivedLerayHirsch
/-! ### 3. Unconditional Higher Direct Images ($N = 1$, and $R^0 \pi_* \mu_n \cong \mu_n$) -/
section UnconditionalHigherDirectImages
private lemma isIso_smallEtaleTateTwistPushforwardHom_projSpaceOne (S : Scheme.{u}) (n : ℕ)
    [NeZero n] (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) :
    IsIso (smallEtaleTateTwistPushforwardHom (projSpaceProj S 1) n hn i) := by
  let π := projSpaceProj S 1; let Λ := ZModLift.{u} n
  have : IsIso ((π.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app
      (smallEtaleTateTwistMod S n i)) :=
    ((π.smallEtaleAdjunction (ModuleCat.{u} Λ)).toEquivalence.unitIso.app _).isIso_hom
  change IsIso ((forgetModSheaf S Λ).map (((π.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv _ _)
      (smallEtaleTateTwistModPullbackIso π n hn i).hom) ≫
    (forgetModSheafPushforwardIso π Λ).hom.app (smallEtaleTateTwistMod (projSpaceOver S 1) n i))
  rw [(π.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv_unit]; infer_instance
/-- Unconditional $R^0 \pi_* \mu_n^{\otimes i} \cong \mu_n^{\otimes i}$ for $N = 1$
($\mathbb{P}^0_S \cong S$). -/
def projSpaceZeroHigherDirectImageZeroIso (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) :
    ((projSpaceProj S 1).smallEtaleHigherDirectImage 0).obj
        (smallEtaleTateTwist (projSpaceOver S 1) n i) ≅
      smallEtaleTateTwist S n i :=
  have := isIso_smallEtaleTateTwistPushforwardHom_projSpaceOne S n hn i
  ((projSpaceProj S 1).smallEtaleBaseChange.sheafHigherDirectImageZeroIso AddCommGrpCat.{u}
      S.smallEtaleTopology (projSpaceOver S 1).smallEtaleTopology).app _ ≪≫
    (asIso (smallEtaleTateTwistPushforwardHom (projSpaceProj S 1) n hn i)).symm
/-- Unconditional vanishing $R^{q+1} \pi_* \mu_n^{\otimes i} = 0$ for $N = 1$. -/
theorem isZero_projSpaceZeroHigherDirectImage_succ (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (i : ℤ) (q : ℕ) :
    IsZero (((projSpaceProj S 1).smallEtaleHigherDirectImage (q + 1)).obj
      (smallEtaleTateTwist (projSpaceOver S 1) n i)) := by
  let π := projSpaceProj S 1; let pf := π.smallEtalePushforward AddCommGrpCat.{u}
  have _ : pf.IsRightAdjoint := (π.smallEtaleAdjunction AddCommGrpCat.{u}).isRightAdjoint
  have _ : pf.IsLeftAdjoint :=
    (π.smallEtaleAdjunction AddCommGrpCat.{u}).toEquivalence.symm.toAdjunction.isLeftAdjoint
  have _ : pf.PreservesHomology :=
    ((Functor.exact_tfae pf).out 4 3 rfl rfl).mp ⟨inferInstance, inferInstance⟩
  let R := injectiveResolution (smallEtaleTateTwist (projSpaceOver S 1) n i)
  exact ((ShortComplex.exact_iff_isZero_homology _).mp ((R.cocomplex_exactAt_succ q).map pf)).of_iso
    (R.isoRightDerivedObj pf (q + 1))
/-- For $N = 1$, the $D^+$ Leray–Hirsch splitting morphism is unconditionally an isomorphism for
every base scheme $S$, modulus $n \in \Gamma(S, \top)^\times$, and twist $i \in \mathbb{Z}$. -/
theorem isIso_projSpaceDerivedSplitting_one (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ)
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S 1).smallEtaleTopology AddCommGrpCat.{u})] :
    IsIso (projSpaceDerivedSplitting S 1 n hn i) := by
  let π := projSpaceProj S 1; rw [isIso_projSpaceDerivedSplitting_iff]
  refine ⟨fun j ↦ ?_, fun q hq ↦ ?_⟩
  · have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _; subst hj0
    let pf := π.smallEtalePushforward AddCommGrpCat.{u}
    have hCmp : IsIso (singlePlusRightDerivedComparison pf 0
        (smallEtaleTateTwist (projSpaceOver S 1) n (i - 0))) := by
      rw [singlePlusRightDerivedComparison_zero]
      exact pf.isIso_singleZeroRightDerivedFunctorPlusComparison_app _
        (fun k ↦ isZero_projSpaceZeroHigherDirectImage_succ S n (i - 0) k)
    have hPf := isIso_smallEtaleTateTwistPushforwardHom_projSpaceOne S n hn (i - 0)
    have hExt : IsIso (extToSinglePlusHom (projSpaceHyperplaneExtClass S 1 n hn i 0)) := by
      let m0 : smallEtaleTateTwist (projSpaceOver S 1) n (i - 0) ⟶
          smallEtaleTateTwist (projSpaceOver S 1) n i := eqToHom (by congr 1; omega)
      have _ : IsIso (DerivedCategory.Plus.ι.map
          (extToSinglePlusHom (projSpaceHyperplaneExtClass S 1 n hn i 0))) := by
        rw [projSpaceHyperplaneExtClass_zero S 1 n hn i]; dsimp only [extToSinglePlusHom]
        rw [Ext.mk₀_hom]
        have : IsIso (ShiftedHom.mk₀ (0 : ℤ) (by simp) ((DerivedCategory.singleFunctor _ 0).map
            m0)) := by dsimp only [ShiftedHom.mk₀]; infer_instance
        change IsIso (((DerivedCategory.singleFunctors _).shiftIso (-(0 : ℤ)) (0 : ℤ) 0
            (neg_add_cancel (0 : ℤ))).inv.app _ ≫ (shiftFunctor _ (-(0 : ℤ))).map
            (ShiftedHom.mk₀ (0 : ℤ) (by simp) ((DerivedCategory.singleFunctor _ 0).map m0)) ≫
          (shiftFunctorCompIsoId _ (0 : ℤ) (-(0 : ℤ)) (add_neg_cancel (0 : ℤ))).hom.app _)
        infer_instance
      exact isIso_of_fully_faithful DerivedCategory.Plus.ι _
    have hSum : IsIso (projSpaceDerivedSplittingSummand S 1 n hn i ⟨0, Nat.zero_lt_one⟩) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ hPf)
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hCmp (@Functor.map_isIso _ _ _ _ _ _ _ _ hExt))
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      ((singlePlusCompHomologyFunctorIso _ (2 * (0 : ℕ) : ℤ)).app _).symm.isIso_hom
      (@IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ hSum)
        ((π.smallEtaleBaseChange.singleZeroCompSheafHyperDirectImageIso AddCommGrpCat.{u}
          S.smallEtaleTopology (projSpaceOver S 1).smallEtaleTopology (2 * 0)).app _).isIso_hom)
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by rcases hq with ⟨k, rfl⟩ | hge <;> omega⟩
    exact isZero_projSpaceZeroHigherDirectImage_succ S n i q'
/-- Unconditional $R^0 \pi_* \mu_n \cong \mu_n$ for every base scheme $S$ and $N \ge 1$. -/
def projSpaceHigherDirectImageZeroMuIso (S : Scheme.{u}) (N : ℕ) (hN : 1 ≤ N) (n : ℕ) :
    ((projSpaceProj S N).smallEtaleHigherDirectImage 0).obj
        ((projSpaceOver S N).smallEtaleMu n) ≅
      S.smallEtaleMu n :=
  have := isIso_smallEtaleMuPushforwardHom_projSpaceProj S N hN n
  ((projSpaceProj S N).smallEtaleBaseChange.sheafHigherDirectImageZeroIso AddCommGrpCat.{u}
      S.smallEtaleTopology (projSpaceOver S N).smallEtaleTopology).app _ ≪≫
    (asIso (smallEtaleMuPushforwardHom (projSpaceProj S N) n)).symm
end UnconditionalHigherDirectImages
/-! ### 4. Proper Base Change, Full $R^q \pi_*$, Relative Leray–Hirsch, and $\mathrm{GL}_N$ -/
section ProperBaseChangeAndMainTheorems
/-- Stalk-level geometric-fiber comparison for $\pi : \mathbb{P}^{N-1}_S \to S$ with coefficients
in $\mu_n^{\otimes i}$: at every geometric point $s : \mathrm{Spec}(\Omega) \to S$, the geometric
fiber $\Omega$ satisfies affine acyclicity and hyperplane purity for $1 \le d < N$, and the
geometric stalk $(R^q \pi_* \mu_n^{\otimes i})_s$ is canonically isomorphic to
$H^q_{\mathrm{ét}}(\mathbb{P}^{N-1}_\Omega, \mu_n^{\otimes i})$ compatibly with the cup-product
maps in even degrees $q = 2j$ ($j < N$). -/
@[expose] def HasProjProperBaseChange (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) : Prop :=
  let _ := HasDerivedCategory.standard (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard
    (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
    let hnΩ : IsUnit (n : Ω) := by
      have h1 := isUnit_natCast_of_hom s hn
      simpa only [map_natCast] using h1.map (Scheme.ΓSpecIso (.of Ω)).hom.hom
    (∀ d, 1 ≤ d → d < N → IsEtaleAffineAcyclic Ω d n hnΩ) ∧
    (∀ d, 1 ≤ d → d < N → HasHyperplaneGysin Ω d n hnΩ) ∧
    ∀ (i : ℤ) (q : ℕ),
      ∃ e : (((Scheme.pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})).obj
          (((projSpaceProj S N).smallEtaleHigherDirectImage q).obj
            (smallEtaleTateTwist (projSpaceOver S N) n i))) ≃+
          (smallEtaleTateTwist (projSpaceOver (Spec (.of Ω)) N) n i).H q,
        ∀ (j : Fin N) (hq : q = 2 * j.val),
          ∃ e0 : (((Scheme.pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})).obj
              (smallEtaleTateTwist S n (i - j.val))) ≃+
              (smallEtaleTateTwist (Spec (.of Ω)) n (i - j.val)).H 0,
            ∀ x, e (eqToHom (congrArg (fun m ↦
                (((Scheme.pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})).obj
                  (((projSpaceProj S N).smallEtaleHigherDirectImage m).obj
                    (smallEtaleTateTwist (projSpaceOver S N) n i)))) hq.symm)
              (((Scheme.pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})).map
                (projSpaceHigherDirectImageCupHom S N n hn i j) x)) =
              eqToHom (congrArg
                (smallEtaleTateTwist (projSpaceOver (Spec (.of Ω)) N) n i).H
                (show 0 + 2 * j.val = q by omega))
                (projSpaceCohomologyTermMap (Spec (.of Ω)) N n (isUnitSpecOfField hnΩ) i j.val 0
                  (e0 x))
/-- Vanishing of higher direct images $R^q \pi_* \mu_n^{\otimes i} = 0$ for all odd $q$ and all
$q \ge 2N$. -/
theorem isZero_projSpaceHigherDirectImage (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (hN : 1 ≤ N) (hPBC : HasProjProperBaseChange S N n hn)
    (i : ℤ) (q : ℕ) (hq : Odd q ∨ 2 * N ≤ q) :
    IsZero (((projSpaceProj S N).smallEtaleHigherDirectImage q).obj
      (smallEtaleTateTwist (projSpaceOver S N) n i)) := by
  let F := ((projSpaceProj S N).smallEtaleHigherDirectImage q).obj
    (smallEtaleTateTwist (projSpaceOver S N) n i)
  rw [IsZero.iff_id_eq_zero]
  have : Mono (0 : F ⟶ F) :=
    (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectMonomorphisms
      AddCommGrpCat.{u}).mono_iff (0 : F ⟶ F)).mpr fun ⟨_, ⟨x⟩⟩ ↦ by
        let Ω := SeparableClosure (S.residueField x); let p := (Scheme.SpecToEquivOfField Ω _).2
          ⟨x, CommRingCat.ofHom (algebraMap (S.residueField x) _)⟩
        obtain ⟨hAff, hGysin, hF⟩ := hPBC Ω p; obtain ⟨e, _⟩ := hF i q
        have : Subsingleton ((smallEtaleTateTwist (projSpaceOver (Spec (.of Ω)) N) n i).H q) :=
          subsingleton_projSpaceEtaleCohomology _ N n _ hN i q hq hAff hGysin
        have : Subsingleton (((Scheme.pointSmallEtale p).sheafFiber (A := AddCommGrpCat.{u})).obj
            F) := e.injective.subsingleton
        have h01 : ((Scheme.pointSmallEtale p).sheafFiber (A := AddCommGrpCat.{u})).map (0 : F ⟶ F)
            = ((Scheme.pointSmallEtale p).sheafFiber (A := AddCommGrpCat.{u})).map (𝟙 F) := by
          ext _; exact Subsingleton.elim _ _
        exact (h01.trans (CategoryTheory.Functor.map_id _ _)).symm ▸ inferInstance
  exact (cancel_mono (0 : F ⟶ F)).mp (by simp)
/-- In even degrees $0 \le 2j < 2N$, `projSpaceHigherDirectImageCupHom` is an isomorphism
$\mu_{n, S}^{\otimes (i - j)} \xrightarrow{\sim} R^{2j} \pi_* \mu_n^{\otimes i}$. -/
theorem isIso_projSpaceHigherDirectImageCupHom (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (hPBC : HasProjProperBaseChange S N n hn) (i : ℤ) (j : Fin N) :
    let _ := HasDerivedCategory.standard (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    let _ := HasDerivedCategory.standard
      (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})
    IsIso (projSpaceHigherDirectImageCupHom S N n hn i j) := by
  let _ := HasDerivedCategory.standard (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard
    (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})
  refine (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}).isIso_iff _).mpr fun ⟨_, ⟨x⟩⟩ ↦ ?_
  let Ω := SeparableClosure (S.residueField x)
  let s := (Scheme.SpecToEquivOfField Ω _).2
    ⟨x, CommRingCat.ofHom (algebraMap (S.residueField x) _)⟩
  let hnΩ : IsUnit (n : Ω) := by
    simpa only [map_natCast] using
      (isUnit_natCast_of_hom s hn).map (Scheme.ΓSpecIso (.of Ω)).hom.hom
  obtain ⟨hAff, hGysin, hF⟩ := hPBC Ω s; obtain ⟨e, hcompat⟩ := hF i (2 * j.val)
  obtain ⟨e0, heq⟩ := hcompat j rfl; rw [ConcreteCategory.isIso_iff_bijective]
  have hEven : Function.Bijective
      (projSpaceCohomologyTermMap (Spec (.of Ω)) N n (isUnitSpecOfField hnΩ) i j.val 0) :=
    (funext fun a ↦ (projSpaceEtaleCohomologyEvenEquiv_apply Ω N n hnΩ i j.val j.2 hAff
      hGysin a).symm).symm ▸
      (projSpaceEtaleCohomologyEvenEquiv Ω N n hnΩ i j.val j.2 hAff hGysin).bijective
  let fC := eqToHom (congrArg (smallEtaleTateTwist (projSpaceOver (Spec (.of Ω)) N) n i).H
    (show 0 + 2 * j.val = 2 * j.val by omega))
  have hfC : Function.Bijective fC := (ConcreteCategory.isIso_iff_bijective fC).mp inferInstance
  have hcomp : ⇑e ∘ ⇑(((Scheme.pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})).map
      (projSpaceHigherDirectImageCupHom S N n hn i j)) =
      ⇑fC ∘ ⇑(projSpaceCohomologyTermMap (Spec (.of Ω)) N n (isUnitSpecOfField hnΩ) i j.val 0) ∘
        ⇑e0 := funext fun y ↦ by simpa using heq y
  exact (Function.Bijective.of_comp_iff' e.bijective _).mp
    (hcomp ▸ hfC.comp (hEven.comp e0.bijective))
/-- Higher direct image isomorphism
$R^{2j} \pi_* \mu_n^{\otimes i} \cong \mu_{n, S}^{\otimes (i - j)}$ for every $0 \le j < N$. -/
def projSpaceHigherDirectImageEvenIso (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (hPBC : HasProjProperBaseChange S N n hn) (i : ℤ) (j : Fin N) :
    ((projSpaceProj S N).smallEtaleHigherDirectImage (2 * j.val)).obj
        (smallEtaleTateTwist (projSpaceOver S N) n i) ≅ smallEtaleTateTwist S n (i - j.val) :=
  let _ := HasDerivedCategory.standard (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard
    (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})
  have := isIso_projSpaceHigherDirectImageCupHom S N n hn hPBC i j
  (asIso (projSpaceHigherDirectImageCupHom S N n hn i j)).symm
/-- **Full $D^+(S_{\mathrm{ét}}, \mathbf{Ab})$ Leray–Hirsch splitting isomorphism** under
stalk-level proper base change. -/
theorem isIso_projSpaceDerivedSplitting (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (hN : 1 ≤ N) (hPBC : HasProjProperBaseChange S N n hn) (i : ℤ) :
    let _ := HasDerivedCategory.standard (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    let _ := HasDerivedCategory.standard
      (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})
    IsIso (projSpaceDerivedSplitting S N n hn i) := by
  let _ := HasDerivedCategory.standard (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard
    (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})
  rw [isIso_projSpaceDerivedSplitting_iff]
  exact ⟨isIso_projSpaceHigherDirectImageCupHom S N n hn hPBC i,
    isZero_projSpaceHigherDirectImage S N n hn hN hPBC i⟩
/-- **Relative Leray–Hirsch Theorem** over $S$ satisfying `HasProjProperBaseChange`:
$\bigoplus_{j < N,\; 2j \le q} H^{q - 2j}_{\mathrm{ét}}(S, \mu_n^{\otimes (i - j)}) \simeq
H^q_{\mathrm{ét}}(\mathbb{P}^{N-1}_S, \mu_n^{\otimes i})$. -/
@[expose] def projSpaceRelativeLerayHirschEquiv (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (hN : 1 ≤ N) (hPBC : HasProjProperBaseChange S N n hn)
    (i : ℤ) (q : ℕ) :
    (∀ j : {j : Fin N // 2 * j.val ≤ q},
        (smallEtaleTateTwist S n (i - j.1.val)).H (q - 2 * j.1.val)) ≃+
      (smallEtaleTateTwist (projSpaceOver S N) n i).H q :=
  let _ := HasDerivedCategory.standard (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard
    (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard AddCommGrpCat.{u}
  have := isIso_projSpaceDerivedSplitting S N n hn hN hPBC i
  projSpaceRelativeLerayHirschOfIsIso S N n hn i q
/-- Even-degree étale base-change isomorphism
$f^*_{\mathrm{ét}}(R^{2j} \pi_{S, *} \mu_n^{\otimes i}) \cong R^{2j} \pi_{T, *} \mu_n^{\otimes i}$
($0 \le j < N$) for étale $f : T \to S$ when both $S$ and $T$ satisfy `HasProjProperBaseChange`,
constructed by transporting along `projSpaceHigherDirectImageEvenIso`. -/
def projSpaceHigherDirectImageBaseChangeIso {T S : Scheme.{u}} (f : T ⟶ S) [Etale f]
    (N n : ℕ) [NeZero n] (hnS : IsUnit (n : Γ(S, ⊤)))
    (hPBCS : HasProjProperBaseChange S N n hnS)
    (hPBCT : HasProjProperBaseChange T N n (isUnit_natCast_of_hom f hnS)) (i : ℤ) (j : Fin N) :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj
        (((projSpaceProj S N).smallEtaleHigherDirectImage (2 * j.val)).obj
          (smallEtaleTateTwist (projSpaceOver S N) n i)) ≅
      ((projSpaceProj T N).smallEtaleHigherDirectImage (2 * j.val)).obj
        (smallEtaleTateTwist (projSpaceOver T N) n i) :=
  (f.smallEtalePullback AddCommGrpCat.{u}).mapIso
      (projSpaceHigherDirectImageEvenIso S N n hnS hPBCS i j) ≪≫
    etaleSmallEtaleTateTwistPullbackIso f n hnS (i - j.val) ≪≫
    (projSpaceHigherDirectImageEvenIso T N n (isUnit_natCast_of_hom f hnS) hPBCT i j).symm
private def mapDerivedCategoryPlus {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂ :=
  ObjectProperty.lift _ (DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory) fun K ↦ by
    obtain ⟨n, hn⟩ := K.property; have : K.obj.IsGE n := hn
    obtain ⟨K₀, _, ⟨eK⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE K.obj n
    have : CochainComplex.IsStrictlyGE ((G.mapHomologicalComplex (.up ℤ)).obj K₀) n := inferInstance
    let eObj : DerivedCategory.Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj K₀) ≅
        G.mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj K) :=
      G.mapDerivedCategoryFactors.symm.app K₀ ≪≫ G.mapDerivedCategory.mapIso eK.symm
    exact ⟨n, DerivedCategory.TStructure.t.isGE_of_iso eObj n⟩
private def mapDerivedCategoryPlusCompιIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    mapDerivedCategoryPlus G ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory := Iso.refl _
private def mapDerivedCategoryPlusFactors {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙ mapDerivedCategoryPlus G :=
  ((DerivedCategory.TStructure.t (C := C₂)).plus.fullyFaithfulι.whiskeringRight _).preimageIso <|
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G.mapCochainComplexPlus
      (DerivedCategory.Plus.QCompιIso C₂) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight G.mapCochainComplexPlusCompι DerivedCategory.Q ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (CochainComplex.Plus.ι C₁)
        G.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso C₁).symm G.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft DerivedCategory.Plus.Q (mapDerivedCategoryPlusCompιIso G).symm
private def mapDerivedCategoryPlusSingleIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (p : ℤ) :
    DerivedCategory.Plus.singleFunctor C₁ p ⋙ mapDerivedCategoryPlus G ≅
      G ⋙ DerivedCategory.Plus.singleFunctor C₂ p :=
  ((DerivedCategory.TStructure.t (C := C₂)).plus.fullyFaithfulι.whiskeringRight _).preimageIso <|
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor C₁ p)
        (mapDerivedCategoryPlusCompιIso G) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C₁ p) G.mapDerivedCategory ≪≫
      G.mapDerivedCategorySingleFunctor p ≪≫
      Functor.isoWhiskerLeft G (DerivedCategory.Plus.singleFunctorιIso C₂ p).symm ≪≫
      (Functor.associator _ _ _).symm
private def rightDerivedFunctorPlusCompExactIso {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂]
    [Category* C₃] [Abelian C₁] [Abelian C₂] [Abelian C₃] [EnoughInjectives C₁]
    [EnoughInjectives C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (G : C₁ ⥤ C₂) (H : C₂ ⥤ C₃) (H' : C₁ ⥤ C₃) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [H.Additive] [H'.Additive] (e : G ⋙ H ≅ H')
    (hInj : ∀ I : C₁, Injective I → Injective (G.obj I)) :
    H'.rightDerivedFunctorPlus ≅ mapDerivedCategoryPlus G ⋙ H.rightDerivedFunctorPlus :=
  rightDerivedFunctorPlusCompGenIso G H H' e (mapDerivedCategoryPlus G)
    (mapDerivedCategoryPlusFactors G).hom (fun _ ↦ inferInstance) hInj
private lemma singlePlusToQ_hom_naturality {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (p : ℤ) {X Y : C} (φ : X ⟶ Y) :
    (DerivedCategory.Plus.singleFunctor C p).map φ ≫ (singlePlusToQ C p Y).hom =
      (singlePlusToQ C p X).hom ≫
        DerivedCategory.Plus.Q.map (ObjectProperty.homMk
          ((CochainComplex.singleFunctor C p).map φ) :
            singlePlusObj C p X ⟶ singlePlusObj C p Y) := by
  ext1
  let e1 := DerivedCategory.Plus.singleFunctorιIso C p
  let e2 := DerivedCategory.singleFunctorIsoCompQ C p; let e3 := DerivedCategory.Plus.QCompιIso C
  let φ' : singlePlusObj C p X ⟶ singlePlusObj C p Y :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor C p).map φ)
  exact ((Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ e2.hom.app Y ≫ e3.inv.app (singlePlusObj C p Y)) (e1.hom.naturality φ)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (e1.hom.app X ≫ ·) <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ e3.inv.app (singlePlusObj C p Y)) (e2.hom.naturality φ)).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (e2.hom.app X ≫ ·) (e3.inv.naturality φ')).trans
        (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
private lemma singlePlusToQ_inv_naturality {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (p : ℤ) {X Y : C} (φ : X ⟶ Y) :
    (singlePlusToQ C p X).inv ≫ (DerivedCategory.Plus.singleFunctor C p).map φ =
      DerivedCategory.Plus.Q.map (ObjectProperty.homMk
          ((CochainComplex.singleFunctor C p).map φ) :
            singlePlusObj C p X ⟶ singlePlusObj C p Y) ≫
        (singlePlusToQ C p Y).inv := by
  rw [← cancel_epi (singlePlusToQ C p X).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (singlePlusToQ C p Y).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, singlePlusToQ_hom_naturality]
private lemma singlePlusRightDerivedComparison_eq {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] (p : ℤ) (X : C) :
    singlePlusRightDerivedComparison F p X =
      (singlePlusToQ D p (F.obj X)).hom ≫ DerivedCategory.Plus.Q.map (ObjectProperty.homMk
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.app X) :
          singlePlusObj D p (F.obj X) ⟶ F.mapCochainComplexPlus.obj (singlePlusObj C p X)) ≫
        F.rightDerivedFunctorPlusUnit.app (singlePlusObj C p X) ≫
        F.rightDerivedFunctorPlus.map (singlePlusToQ C p X).inv := rfl
private lemma singlePlusRightDerivedComparison_naturality {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] (p : ℤ) {X Y : C} (φ : X ⟶ Y) :
    (DerivedCategory.Plus.singleFunctor D p).map (F.map φ) ≫
        singlePlusRightDerivedComparison F p Y =
      singlePlusRightDerivedComparison F p X ≫
        F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C p).map φ) := by
  let φC : singlePlusObj C p X ⟶ singlePlusObj C p Y :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor C p).map φ)
  let φD : singlePlusObj D p (F.obj X) ⟶ singlePlusObj D p (F.obj Y) :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor D p).map (F.map φ))
  let ψ (Z : C) : singlePlusObj D p (F.obj Z) ⟶ F.mapCochainComplexPlus.obj (singlePlusObj C p Z) :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.app Z)
  have hMid : φD ≫ ψ Y = ψ X ≫ F.mapCochainComplexPlus.map φC := by
    ext1; exact (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.naturality φ
  have hUnit := F.rightDerivedFunctorPlusUnit.naturality φC; dsimp only [Functor.comp_map] at hUnit
  rw [singlePlusRightDerivedComparison_eq, singlePlusRightDerivedComparison_eq,
    reassoc_of% (singlePlusToQ_hom_naturality p (F.map φ)),
    ← DerivedCategory.Plus.Q.map_comp_assoc, hMid, DerivedCategory.Plus.Q.map_comp_assoc,
    reassoc_of% hUnit, ← F.rightDerivedFunctorPlus.map_comp, ← singlePlusToQ_inv_naturality p φ,
    F.rightDerivedFunctorPlus.map_comp]; simp only [Category.assoc]; rfl
private lemma mapDerivedCategoryPlusSingleIso_inv_app_hom {C₁ C₂ : Type*} [Category* C₁]
    [Category* C₂] [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (p : ℤ)
    (X : C₁) :
    ((mapDerivedCategoryPlusSingleIso G p).inv.app X).hom =
      (G.mapDerivedCategorySingleFunctor p).inv.app X := by
  simp only [mapDerivedCategoryPlusSingleIso, mapDerivedCategoryPlusCompιIso,
    DerivedCategory.Plus.singleFunctorιIso, Functor.comp_obj, Functor.whiskeringRight_obj_obj,
    Functor.FullyFaithful.preimageIso_inv, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv,
    Category.assoc, Functor.FullyFaithful.whiskeringRight_preimage_app, NatTrans.comp_app,
    ObjectProperty.ι_obj, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.comp_id, Category.id_comp, ObjectProperty.homMk_hom]
  change 𝟙 _ ≫ (G.mapDerivedCategorySingleFunctor p).inv.app X ≫
    G.mapDerivedCategory.map (𝟙 _) ≫ 𝟙 _ = _
  simp
private lemma singlePlusRightDerivedComparison_comp_exact {C₁ C₂ C₃ : Type*} [Category* C₁]
    [Category* C₂] [Category* C₃] [Abelian C₁] [Abelian C₂] [Abelian C₃] [EnoughInjectives C₁]
    [EnoughInjectives C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (G : C₁ ⥤ C₂) (H : C₂ ⥤ C₃) (H' : C₁ ⥤ C₃) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [H.Additive] [H'.Additive] (e : G ⋙ H ≅ H')
    (hInj : ∀ I : C₁, Injective I → Injective (G.obj I)) (p : ℤ) (X : C₁) :
    singlePlusRightDerivedComparison H' p X ≫
        (rightDerivedFunctorPlusCompExactIso G H H' e hInj).hom.app
          ((DerivedCategory.Plus.singleFunctor C₁ p).obj X) =
      (DerivedCategory.Plus.singleFunctor C₃ p).map (e.inv.app X) ≫
        singlePlusRightDerivedComparison H p (G.obj X) ≫
        H.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusSingleIso G p).inv.app X) := by
  let E_p := singlePlusObj C₁ p X; let GE_p := singlePlusObj C₂ p (G.obj X)
  let φG : GE_p ⟶ G.mapCochainComplexPlus.obj E_p :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).inv.app X)
  let ψH' : singlePlusObj C₃ p (H'.obj X) ⟶ H'.mapCochainComplexPlus.obj E_p :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) p).inv.app X)
  let ψH : singlePlusObj C₃ p (H.obj (G.obj X)) ⟶ H.mapCochainComplexPlus.obj GE_p :=
    ObjectProperty.homMk
      ((HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) p).inv.app (G.obj X))
  let eComp := rightDerivedFunctorPlusCompExactIso G H H' e hInj
  let ePlus := mapCochainComplexPlusCompIso G H H' e
  have hQφG : DerivedCategory.Plus.Q.map φG ≫ (mapDerivedCategoryPlusFactors G).hom.app E_p ≫
      (mapDerivedCategoryPlus G).map (singlePlusToQ C₁ p X).inv =
      (singlePlusToQ C₂ p (G.obj X)).inv ≫ (mapDerivedCategoryPlusSingleIso G p).inv.app X := by
    ext1
    let Q2 := DerivedCategory.Plus.QCompιIso C₂; let Q1 := DerivedCategory.Plus.QCompιIso C₁
    have hF_hom : ((mapDerivedCategoryPlusFactors G).hom.app E_p).hom =
        Q2.hom.app (G.mapCochainComplexPlus.obj E_p) ≫
          DerivedCategory.Q.map (G.mapCochainComplexPlusCompι.hom.app E_p) ≫
          G.mapDerivedCategoryFactors.inv.app E_p.obj ≫
          G.mapDerivedCategory.map (Q1.inv.app E_p) := by
      dsimp [Q1, Q2, mapDerivedCategoryPlusFactors, mapDerivedCategoryPlusCompιIso]
      simp only [Functor.FullyFaithful.preimageIso_hom, Functor.whiskeringRight_obj_obj,
        Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
        Functor.FullyFaithful.whiskeringRight_preimage_app, Functor.comp_obj, NatTrans.comp_app,
        ObjectProperty.ι_obj, Functor.associator_hom_app, Functor.mapCochainComplexPlus_obj_obj,
        Functor.whiskerLeft_app, DerivedCategory.Plus.QCompιIso_hom_app, Functor.associator_inv_app,
        Functor.whiskerRight_app, Functor.mapCochainComplexPlusCompι_hom_app,
        CategoryTheory.Functor.map_id, DerivedCategory.Plus.QCompιIso_inv_app, Category.id_comp,
        ObjectProperty.homMk_hom, Category.comp_id]
      exact congrArg (𝟙 _ ≫ ·) (Category.comp_id _)
    have hQ1 : ((singlePlusToQ C₁ p X).inv).hom =
        Q1.hom.app E_p ≫ (DerivedCategory.singleFunctorIsoCompQ C₁ p).inv.app X :=
      Category.comp_id _
    have hQ2 : ((singlePlusToQ C₂ p (G.obj X)).inv).hom =
        Q2.hom.app GE_p ≫ (DerivedCategory.singleFunctorIsoCompQ C₂ p).inv.app (G.obj X) :=
      Category.comp_id _
    have hStep1 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φG) ≫
        Q2.hom.app (G.mapCochainComplexPlus.obj E_p) ≫
          DerivedCategory.Q.map (G.mapCochainComplexPlusCompι.hom.app E_p) ≫
          G.mapDerivedCategoryFactors.inv.app E_p.obj ≫ G.mapDerivedCategory.map (Q1.inv.app E_p) =
        Q2.hom.app GE_p ≫ DerivedCategory.Q.map ((CochainComplex.Plus.ι C₂).map φG) ≫
          G.mapDerivedCategoryFactors.inv.app E_p.obj ≫ G.mapDerivedCategory.map (Q1.inv.app E_p) :=
      ((Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (Q2.hom.naturality φG)).trans
        (Category.assoc _ _ _)).trans <| congrArg (Q2.hom.app GE_p ≫ ·) <|
          congrArg (DerivedCategory.Q.map ((CochainComplex.Plus.ι C₂).map φG) ≫ ·) <|
            (congrArg (· ≫ _) ((congrArg DerivedCategory.Q.map
              (Functor.mapCochainComplexPlusCompι_hom_app G E_p)).trans
                (CategoryTheory.Functor.map_id DerivedCategory.Q _))).trans (Category.id_comp _)
    have hL1 : G.mapDerivedCategory.map (Q1.inv.app E_p) ≫ G.mapDerivedCategory.map
        (Q1.hom.app E_p ≫ (DerivedCategory.singleFunctorIsoCompQ C₁ p).inv.app X) =
        G.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C₁ p).inv.app X) :=
      (G.mapDerivedCategory.map_comp _ _).symm.trans <| congrArg G.mapDerivedCategory.map <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ _) (Iso.inv_hom_id_app Q1 E_p)).trans (Category.id_comp _)
    have hR1 : (DerivedCategory.singleFunctorIsoCompQ C₂ p).inv.app (G.obj X) ≫
        (G.mapDerivedCategorySingleFunctor p).inv.app X =
        DerivedCategory.Q.map ((CochainComplex.Plus.ι C₂).map φG) ≫
          G.mapDerivedCategoryFactors.inv.app E_p.obj ≫
          G.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C₁ p).inv.app X) := by
      rw [Functor.mapDerivedCategorySingleFunctor_inv_app]
      simp only [Iso.inv_hom_id_app_assoc]; rfl
    have hStep2 : (Q2.hom.app GE_p ≫ DerivedCategory.Q.map ((CochainComplex.Plus.ι C₂).map φG) ≫
          G.mapDerivedCategoryFactors.inv.app E_p.obj ≫ G.mapDerivedCategory.map (Q1.inv.app E_p)) ≫
        G.mapDerivedCategory.map (Q1.hom.app E_p ≫
          (DerivedCategory.singleFunctorIsoCompQ C₁ p).inv.app X) =
        (Q2.hom.app GE_p ≫ (DerivedCategory.singleFunctorIsoCompQ C₂ p).inv.app (G.obj X)) ≫
          (G.mapDerivedCategorySingleFunctor p).inv.app X :=
      ((Category.assoc _ _ _).trans <| congrArg (Q2.hom.app GE_p ≫ ·) <|
        (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) hL1).trans <|
        (congrArg (Q2.hom.app GE_p ≫ ·) hR1.symm).trans (Category.assoc _ _ _).symm
    exact ((congrArg (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φG) ≫ ·)
        (congrArg₂ (· ≫ ·) hF_hom (congrArg G.mapDerivedCategory.map hQ1))).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ G.mapDerivedCategory.map _) hStep1).trans <|
      hStep2.trans (congrArg₂ (· ≫ ·) hQ2.symm
        (mapDerivedCategoryPlusSingleIso_inv_app_hom G p X).symm))
  have hφ : ψH' ≫ ePlus.inv.app E_p =
      (ObjectProperty.homMk ((CochainComplex.singleFunctor C₃ p).map (e.inv.app X)) :
          singlePlusObj C₃ p (H'.obj X) ⟶ singlePlusObj C₃ p (H.obj (G.obj X))) ≫
        ψH ≫ H.mapCochainComplexPlus.map φG := by
    ext k : 2
    by_cases hk : k = p
    · rcases hk with rfl
      change ((HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) k).inv.app X).f k ≫
          (ePlus.inv.app E_p).hom.f k = _
      have hePlus : (ePlus.inv.app E_p).hom =
          ((Functor.mapHomologicalComplexCompIso e (.up ℤ)).inv.app E_p.obj) := by
        change (CochainComplex.Plus.ι C₃).map (ePlus.inv.app E_p) = _
        dsimp only [ePlus, mapCochainComplexPlusCompIso]; simp [Category.assoc]; rfl
      rw [hePlus]
      let sX := HomologicalComplex.singleObjXSelf (.up ℤ) k X
      let sHX := HomologicalComplex.singleObjXSelf (.up ℤ) k (H'.obj X)
      have hnat := e.inv.naturality sX.inv
      dsimp only [Functor.comp_map] at hnat
      have hL : ((HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) k).inv.app X).f k ≫
          e.inv.app (E_p.obj.X k) = sHX.hom ≫ e.inv.app X ≫ H.map (G.map sX.inv) :=
        (congrArg (· ≫ e.inv.app (E_p.obj.X k))
          (HomologicalComplex.singleMapHomologicalComplex_inv_app_self H' (.up ℤ) k X)).trans <|
          (Category.assoc _ _ _).trans (congrArg (sHX.hom ≫ ·) hnat)
      have hR : ((HomologicalComplex.single C₃ (.up ℤ) k).map (e.inv.app X)).f k ≫
          ((HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) k).inv.app (G.obj X)).f k ≫
          H.map (((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) k).inv.app X).f k) =
          sHX.hom ≫ e.inv.app X ≫ H.map (G.map sX.inv) := by
        rw [HomologicalComplex.single_map_f_self,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
        dsimp only [Functor.comp_obj]; simp [H.map_comp]; rfl
      exact hL.trans hR.symm
    · change ((HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) p).inv.app X).f k ≫
          (ePlus.inv.app E_p).hom.f k =
        ((CochainComplex.singleFunctor C₃ p).map (e.inv.app X)).f k ≫
          ((HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) p).inv.app (G.obj X)).f k ≫
          H.map (((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).inv.app X).f k)
      simp only [HomologicalComplex.singleMapHomologicalComplex_inv_app_ne H' (.up ℤ) hk,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_ne H (.up ℤ) hk,
        Limits.zero_comp, Limits.comp_zero]
      exact Limits.zero_comp
  have hcomp_app : H'.rightDerivedFunctorPlusUnit.app E_p ≫
      eComp.hom.app (DerivedCategory.Plus.Q.obj E_p) =
      DerivedCategory.Plus.Q.map (ePlus.inv.app E_p) ≫
        H.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj E_p) ≫
        H.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusFactors G).hom.app E_p) :=
    Functor.comp_natTransOfIsRightDerivedFunctorComp_app ePlus DerivedCategory.Plus.Q
      DerivedCategory.Plus.Q DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C₁)
      (mapDerivedCategoryPlusFactors G).hom H.rightDerivedFunctorPlusUnit
      H'.rightDerivedFunctorPlusUnit E_p
  rw [singlePlusRightDerivedComparison_eq, singlePlusRightDerivedComparison_eq]
  have hnatE := eComp.hom.naturality (singlePlusToQ C₁ p X).inv
  have hnatH := H.rightDerivedFunctorPlusUnit.naturality φG
  dsimp only [Functor.comp_map] at hnatE hnatH
  rw [Category.assoc, Category.assoc, Category.assoc, hnatE, reassoc_of% hcomp_app,
    ← DerivedCategory.Plus.Q.map_comp_assoc, hφ, DerivedCategory.Plus.Q.map_comp_assoc,
    DerivedCategory.Plus.Q.map_comp_assoc, reassoc_of% hnatH, ← H.rightDerivedFunctorPlus.map_comp,
    ← H.rightDerivedFunctorPlus.map_comp, Category.assoc, hQφG, H.rightDerivedFunctorPlus.map_comp,
    ← reassoc_of% (singlePlusToQ_hom_naturality (C := C₃) p (e.inv.app X)),
    Category.assoc, Category.assoc]
@[reassoc]
private lemma extToSinglePlusHom_comp_mk₀ {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasExt.{u} C] {X Y Z : C} {m : ℕ} (α : Ext.{u} X Y m) (f : Y ⟶ Z) :
    extToSinglePlusHom (α.comp (Ext.mk₀ f) (add_zero m)) =
      extToSinglePlusHom α ≫ (DerivedCategory.Plus.singleFunctor C 0).map f := by
  ext1
  let sIso := (DerivedCategory.singleFunctors C).shiftIso (-(m : ℤ)) (m : ℤ) 0
    (neg_add_cancel (m : ℤ))
  let cIso := shiftFunctorCompIsoId (DerivedCategory C) (m : ℤ) (-(m : ℤ)) (add_neg_cancel (m : ℤ))
  change sIso.inv.app X ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map
        (α.comp (Ext.mk₀ f) (add_zero m)).hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Z) =
    (sIso.inv.app X ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map α.hom ≫
        cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y)) ≫
      (DerivedCategory.singleFunctor C 0).map f
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, Functor.map_comp, Category.assoc]
  have hnat := cIso.hom.naturality ((DerivedCategory.singleFunctor C 0).map f)
  dsimp only [Functor.comp_map, Functor.id_map] at hnat; rw [hnat]
@[reassoc]
private lemma extToSinglePlusHom_mk₀_comp {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasExt.{u} C] {W X Y : C} {m : ℕ} (g : W ⟶ X) (α : Ext.{u} X Y m) :
    extToSinglePlusHom ((Ext.mk₀ g).comp α (zero_add m)) =
      (DerivedCategory.Plus.singleFunctor C (m : ℤ)).map g ≫ extToSinglePlusHom α := by
  ext1
  let sIso := (DerivedCategory.singleFunctors C).shiftIso (-(m : ℤ)) (m : ℤ) 0
    (neg_add_cancel (m : ℤ))
  let cIso := shiftFunctorCompIsoId (DerivedCategory C) (m : ℤ) (-(m : ℤ)) (add_neg_cancel (m : ℤ))
  change sIso.inv.app W ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map
        ((Ext.mk₀ g).comp α (zero_add m)).hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y) =
    (DerivedCategory.singleFunctor C (m : ℤ)).map g ≫ sIso.inv.app X ≫
      (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map α.hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y)
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Functor.map_comp, Category.assoc]
  have hnat := sIso.inv.naturality g; dsimp only [Functor.comp_map] at hnat; rw [← reassoc_of% hnat]
private lemma mapDerivedCategoryPlus_extToSinglePlusHom {C₁ C₂ : Type*} [Category* C₁]
    [Category* C₂] [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    [HasExt.{u} C₁] [HasExt.{u} C₂] (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {X Y : C₁} {m : ℕ} (α : Ext.{u} X Y m) :
    (mapDerivedCategoryPlusSingleIso G (m : ℤ)).inv.app X ≫
        (mapDerivedCategoryPlus G).map (extToSinglePlusHom α) =
      extToSinglePlusHom (α.mapExactFunctor G) ≫
        (mapDerivedCategoryPlusSingleIso G 0).inv.app Y := by
  ext1
  have hShift : (G.mapDerivedCategorySingleFunctor (m : ℤ)).inv.app X ≫
      G.mapDerivedCategory.map
        (((DerivedCategory.singleFunctors C₁).shiftIso (-(m : ℤ)) (m : ℤ) 0
          (neg_add_cancel (m : ℤ))).inv.app X) =
      ((DerivedCategory.singleFunctors C₂).shiftIso (-(m : ℤ)) (m : ℤ) 0
          (neg_add_cancel (m : ℤ))).inv.app (G.obj X) ≫
        (shiftFunctor (DerivedCategory C₂) (-(m : ℤ))).map
          ((G.mapDerivedCategorySingleFunctor 0).inv.app X) ≫
        (G.mapDerivedCategory.commShiftIso (-(m : ℤ))).inv.app
          ((DerivedCategory.singleFunctor C₁ 0).obj X) := by
    let K := (CochainComplex.singleFunctor C₁ 0).obj X
    have hCochain : (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) (m : ℤ)).inv.app X ≫
        (G.mapHomologicalComplex (.up ℤ)).map
          (((CochainComplex.singleFunctors C₁).shiftIso (-(m : ℤ)) (m : ℤ) 0
            (neg_add_cancel (m : ℤ))).inv.app X) =
        ((CochainComplex.singleFunctors C₂).shiftIso (-(m : ℤ)) (m : ℤ) 0
            (neg_add_cancel (m : ℤ))).inv.app (G.obj X) ≫
          (shiftFunctor (CochainComplex C₂ ℤ) (-(m : ℤ))).map
            ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app X) ≫
          ((G.mapHomologicalComplex (.up ℤ)).commShiftIso (-(m : ℤ))).inv.app K := by
      ext k
      by_cases hk : k = (m : ℤ)
      · subst hk
        have hAt (z : ℤ) (hz : z = 0) :
            ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app X).f z =
              eqToHom (by subst hz; simp) := by
          subst hz
          simp [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
            HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
            eqToHom_map, eqToHom_trans]
        have hAt' : ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app
              X⟦-(m : ℤ)⟧').f (m : ℤ) ≫ 𝟙 (((G.mapHomologicalComplex (.up ℤ) ⋙
              shiftFunctor (HomologicalComplex C₂ (.up ℤ)) (-(m : ℤ))).obj K).X (m : ℤ)) =
            eqToHom (by simp [K, CochainComplex.singleFunctor]) :=
          (Category.comp_id _).trans (hAt ((m : ℤ) + -(m : ℤ)) (add_neg_cancel (m : ℤ)))
        simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
          CochainComplex.singleFunctors, HomologicalComplex.singleObjXSelf,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
          HomologicalComplex.singleObjXIsoOfEq, eqToIso.hom, eqToIso.inv, eqToHom_map,
          eqToHom_trans, NatIso.ofComponents_inv_app, HomologicalComplex.Hom.isoOfComponents_inv_f,
          Functor.mapHomologicalComplex_commShiftIso_inv_app_f]
        exact ((congrArg (_ ≫ ·) hAt').trans (eqToHom_trans _ _)).symm
      · have hk' : k + -(m : ℤ) ≠ 0 := by omega
        simp [CochainComplex.singleFunctors,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_ne G (.up ℤ) hk,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_ne G (.up ℤ) hk']
    have hQ := congrArg DerivedCategory.Q.map hCochain; simp only [Functor.map_comp] at hQ
    have hCS : (G.mapDerivedCategory.commShiftIso (-(m : ℤ))).inv.app
          ((DerivedCategory.singleFunctor C₁ 0).obj X) ≫
        G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso (-(m : ℤ))).inv.app K) ≫
        G.mapDerivedCategoryFactors.hom.app (K⟦-(m : ℤ)⟧) =
        (G.mapDerivedCategoryFactors.hom.app K)⟦-(m : ℤ)⟧' ≫
          (DerivedCategory.Q.commShiftIso (-(m : ℤ))).inv.app
            ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
          DerivedCategory.Q.map
            (((G.mapHomologicalComplex (.up ℤ)).commShiftIso (-(m : ℤ))).inv.app K) := by
      have h1 := NatTrans.shift_app G.mapDerivedCategoryFactors.hom (-(m : ℤ)) K
      simp only [Functor.commShiftIso_comp_inv_app, Functor.commShiftIso_comp_hom_app,
        Category.assoc] at h1
      rw [h1, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        Iso.hom_inv_id_app_assoc, ← DerivedCategory.Q.map_comp, Iso.hom_inv_id_app]
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id DerivedCategory.Q _).symm)))
    rw [← cancel_mono (G.mapDerivedCategory.map
          ((DerivedCategory.Q.commShiftIso (-(m : ℤ))).inv.app K) ≫
        G.mapDerivedCategoryFactors.hom.app (K⟦-(m : ℤ)⟧))]
    simp only [DerivedCategory.singleFunctors, SingleFunctors.postcomp_shiftIso_inv_app,
      Category.assoc]
    have hMid {A : DerivedCategory C₁} (f : A ⟶ DerivedCategory.Q.obj (K⟦-(m : ℤ)⟧)) :
        G.mapDerivedCategory.map (f ≫ (DerivedCategory.Q.commShiftIso (-(m : ℤ))).hom.app K) ≫
          G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso (-(m : ℤ))).inv.app K) =
        G.mapDerivedCategory.map f := by
      rw [← G.mapDerivedCategory.map_comp]
      exact congrArg G.mapDerivedCategory.map ((Category.assoc _ _ _).trans <|
        (congrArg (f ≫ ·)
          (Iso.hom_inv_id_app (DerivedCategory.Q.commShiftIso (-(m : ℤ))) K)).trans
            (Category.comp_id _))
    rw [← Category.assoc (G.mapDerivedCategory.map _), hMid,
      G.mapDerivedCategoryFactors_hom_naturality, hCS]
    have hSinM : (G.mapDerivedCategorySingleFunctor (m : ℤ)).inv.app X ≫
        G.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C₁ (m : ℤ)).obj X) =
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) (m : ℤ)).inv.app X) := by
      simp [Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ]
    have hNatQ := (DerivedCategory.Q.commShiftIso (-(m : ℤ))).hom.naturality
      ((G.mapCochainComplexSingleFunctor 0).inv.app X); dsimp only [Functor.comp_map] at hNatQ
    rw [reassoc_of% hSinM, ← Functor.map_comp_assoc,
      Functor.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app,
      ← reassoc_of% hNatQ, Iso.hom_inv_id_app_assoc]; exact hQ
  let s1 := (DerivedCategory.singleFunctors C₁).shiftIso (-(m : ℤ)) (m : ℤ) 0 (neg_add_cancel _)
  let c1 := shiftFunctorCompIsoId (DerivedCategory C₁) (m : ℤ) (-(m : ℤ)) (add_neg_cancel _)
  let s2 := (DerivedCategory.singleFunctors C₂).shiftIso (-(m : ℤ)) (m : ℤ) 0 (neg_add_cancel _)
  let c2 := shiftFunctorCompIsoId (DerivedCategory C₂) (m : ℤ) (-(m : ℤ)) (add_neg_cancel _)
  have hBody : (G.mapDerivedCategorySingleFunctor (m : ℤ)).inv.app X ≫
      G.mapDerivedCategory.map (s1.inv.app X ≫ (shiftFunctor (DerivedCategory C₁) (-(m : ℤ))).map
          α.hom ≫ c1.hom.app ((DerivedCategory.singleFunctor C₁ 0).obj Y)) =
      (s2.inv.app (G.obj X) ≫ (shiftFunctor (DerivedCategory C₂) (-(m : ℤ))).map
          (α.mapExactFunctor G).hom ≫
          c2.hom.app ((DerivedCategory.singleFunctor C₂ 0).obj (G.obj Y))) ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app Y := by
    have hNatCS := (G.mapDerivedCategory.commShiftIso (-(m : ℤ))).inv.naturality α.hom
    have hNatC2 := c2.hom.naturality ((G.mapDerivedCategorySingleFunctor 0).hom.app Y)
    dsimp only [Functor.comp_map, Functor.id_map] at hNatCS hNatC2
    simp only [Functor.map_comp, Category.assoc, Ext.mapExactFunctor_hom, ShiftedHom.map]
    rw [reassoc_of% hShift, ← reassoc_of% hNatCS, Functor.map_shiftFunctorCompIsoId_hom_app,
      Iso.inv_hom_id_app_assoc, reassoc_of% hNatC2, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]; rw [Category.comp_id]
  exact (congrArg (· ≫ _) (mapDerivedCategoryPlusSingleIso_inv_app_hom G (m : ℤ) X)).trans <|
    hBody.trans (congrArg (_ ≫ ·) (mapDerivedCategoryPlusSingleIso_inv_app_hom G 0 Y).symm)
private def smallEtaleAutDerivedAction {P S : Scheme.{u}} (π : P ⟶ S) (gHom : P ⟶ P)
    [IsIso gHom] (hproj : gHom ≫ π = π) (n : ℕ) [NeZero n] (hnS : IsUnit (n : Γ(S, ⊤))) (i : ℤ)
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P.smallEtaleTopology AddCommGrpCat.{u})] :
    (π.smallEtaleBaseChange.sheafDerivedPushforwardPlus AddCommGrpCat.{u} S.smallEtaleTopology
      P.smallEtaleTopology).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (smallEtaleTateTwist P n i)) ⟶ (π.smallEtaleBaseChange.sheafDerivedPushforwardPlus
          AddCommGrpCat.{u} S.smallEtaleTopology P.smallEtaleTopology).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj (smallEtaleTateTwist P n i)) :=
  let hnP := isUnit_natCast_of_hom π hnS; let G := gHom.smallEtalePushforward AddCommGrpCat.{u}
  let H := π.smallEtalePushforward AddCommGrpCat.{u}
  let _ : G.IsRightAdjoint := (gHom.smallEtaleAdjunction AddCommGrpCat.{u}).isRightAdjoint
  let _ : G.IsLeftAdjoint :=
    (gHom.smallEtaleAdjunction AddCommGrpCat.{u}).toEquivalence.symm.toAdjunction.isLeftAdjoint
  let pfEq : G ⋙ H ≅ H := smallEtalePushforwardCompIso gHom π AddCommGrpCat.{u} ≪≫
    eqToIso (congrArg (fun k : P ⟶ S ↦ k.smallEtalePushforward AddCommGrpCat.{u}) hproj)
  let eCompD := rightDerivedFunctorPlusCompExactIso G H H pfEq
    (fun I _ ↦ instInjectiveSmallEtalePushforward gHom I)
  H.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor _ 0).map
      (smallEtaleTateTwistPushforwardHom gHom n hnP i) ≫
    (mapDerivedCategoryPlusSingleIso G 0).inv.app (smallEtaleTateTwist P n i)) ≫
    eCompD.inv.app ((DerivedCategory.Plus.singleFunctor _ 0).obj (smallEtaleTateTwist P n i))
/-- Derived action of $g \in \mathrm{GL}_N(R)$ on $R\pi_{*, \mathrm{ét}}(\mu_n^{\otimes i}[0])$
in $D^+((\mathrm{Spec}\,R)_{\mathrm{ét}}, \mathbf{Ab})$. -/
@[expose] def projSpaceDerivedGLAction (R : Type u) [CommRing R] (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) (g : Matrix.GeneralLinearGroup (Fin N) R) (i : ℤ)
    [HasDerivedCategory (Sheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver (Spec (.of R)) N).smallEtaleTopology
      AddCommGrpCat.{u})] :
    ((projSpaceProj (Spec (.of R)) N).smallEtaleBaseChange.sheafDerivedPushforwardPlus
      AddCommGrpCat.{u} (Spec (.of R)).smallEtaleTopology (projSpaceOver (Spec (.of R))
        N).smallEtaleTopology).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
          (smallEtaleTateTwist (projSpaceOver (Spec (.of R)) N) n i)) ⟶
    ((projSpaceProj (Spec (.of R)) N).smallEtaleBaseChange.sheafDerivedPushforwardPlus
      AddCommGrpCat.{u} (Spec (.of R)).smallEtaleTopology (projSpaceOver (Spec (.of R))
        N).smallEtaleTopology).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
          (smallEtaleTateTwist (projSpaceOver (Spec (.of R)) N) n i)) :=
  let S := Spec (.of R); let P := projSpaceOver S N; let π := projSpaceProj S N
  let gHom := (projSpaceOverGLAut R N g).asIso.hom; let hproj := projSpaceOverGLAut_hom_proj R N g
  let hnS : IsUnit (n : Γ(S, ⊤)) := by
    simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom
  let hnP := isUnit_natCast_of_hom π hnS; let C_P := Sheaf P.smallEtaleTopology AddCommGrpCat.{u}
  let C_S := Sheaf S.smallEtaleTopology AddCommGrpCat.{u}
  let G := gHom.smallEtalePushforward AddCommGrpCat.{u}
  let H := π.smallEtalePushforward AddCommGrpCat.{u}
  let _ : G.IsRightAdjoint := (gHom.smallEtaleAdjunction AddCommGrpCat.{u}).isRightAdjoint
  let _ : G.IsLeftAdjoint :=
    (gHom.smallEtaleAdjunction AddCommGrpCat.{u}).toEquivalence.symm.toAdjunction.isLeftAdjoint
  let pfEq : G ⋙ H ≅ H := smallEtalePushforwardCompIso gHom π AddCommGrpCat.{u} ≪≫
    eqToIso (congrArg (fun k : P ⟶ S ↦ k.smallEtalePushforward AddCommGrpCat.{u}) hproj)
  let mapD : DerivedCategory.Plus C_P ⥤ DerivedCategory.Plus C_P := ObjectProperty.lift _
    (DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory)
    (fun K ↦ by exact ((mapDerivedCategoryPlus G).obj K).property)
  let mapDFactors : G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙ mapD :=
    ((DerivedCategory.TStructure.t (C := C_P)).plus.fullyFaithfulι.whiskeringRight _).preimageIso <|
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (DerivedCategory.Plus.QCompιIso C_P) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight G.mapCochainComplexPlusCompι _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (DerivedCategory.Plus.QCompιIso C_P).symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft DerivedCategory.Plus.Q (Iso.refl _).symm
  let mapDSingle : DerivedCategory.Plus.singleFunctor C_P 0 ⋙ mapD ≅
      G ⋙ DerivedCategory.Plus.singleFunctor C_P 0 :=
    ((DerivedCategory.TStructure.t (C := C_P)).plus.fullyFaithfulι.whiskeringRight _).preimageIso <|
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Iso.refl _) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (DerivedCategory.Plus.singleFunctorιIso C_P 0) _ ≪≫ G.mapDerivedCategorySingleFunctor 0 ≪≫
      Functor.isoWhiskerLeft G (DerivedCategory.Plus.singleFunctorιIso C_P 0).symm ≪≫
      (Functor.associator _ _ _).symm
  let ePlus : G.mapCochainComplexPlus ⋙ H.mapCochainComplexPlus ≅ H.mapCochainComplexPlus :=
    ((CochainComplex.Plus.fullyFaithfulι C_S).whiskeringRight _).preimageIso <|
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ H.mapCochainComplexPlusCompι ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight G.mapCochainComplexPlusCompι _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.mapHomologicalComplexCompIso
        pfEq _) ≪≫ H.mapCochainComplexPlusCompι.symm
  let τ : H.rightDerivedFunctorPlus ⟶ mapD ⋙ H.rightDerivedFunctorPlus :=
    Functor.natTransOfIsRightDerivedFunctorComp ePlus DerivedCategory.Plus.Q DerivedCategory.Plus.Q
      DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C_P) mapDFactors.hom
      H.rightDerivedFunctorPlusUnit H.rightDerivedFunctorPlusUnit
  let eCompD := @asIso _ _ _ _ τ (by exact (rightDerivedFunctorPlusCompExactIso G H H pfEq
    (fun I _ ↦ instInjectiveSmallEtalePushforward gHom I)).isIso_hom)
  H.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor _ 0).map
      (smallEtaleTateTwistPushforwardHom gHom n hnP i) ≫
    mapDSingle.inv.app (smallEtaleTateTwist P n i)) ≫
    eCompD.inv.app ((DerivedCategory.Plus.singleFunctor _ 0).obj (smallEtaleTateTwist P n i))
private lemma smallEtaleTateTwistPushforwardHom_eqToIso {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y}
    (hf : f₁ = f₂) (n : ℕ) [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) :
    smallEtaleTateTwistPushforwardHom f₁ n hnY i ≫
      (eqToIso (congrArg (fun k : X ⟶ Y ↦ k.smallEtalePushforward AddCommGrpCat.{u}) hf)).hom.app
        (smallEtaleTateTwist X n i) = smallEtaleTateTwistPushforwardHom f₂ n hnY i := by
  subst hf; simp
private lemma smallEtaleAutDerivedAction_summand_eq {P S : Scheme.{u}} (π : P ⟶ S) (gHom : P ⟶ P)
    [IsIso gHom] (hproj : gHom ≫ π = π) (n : ℕ) [NeZero n] (hnS : IsUnit (n : Γ(S, ⊤)))
    (i : ℤ) (j : ℕ) [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P.smallEtaleTopology AddCommGrpCat.{u})]
    (γ : Ext.{u} (smallEtaleTateTwist P n (i - j)) (smallEtaleTateTwist P n i) (2 * j))
    (hγ : let G := gHom.smallEtalePushforward AddCommGrpCat.{u}
      let _ : G.IsRightAdjoint := (gHom.smallEtaleAdjunction AddCommGrpCat.{u}).isRightAdjoint
      let _ : G.IsLeftAdjoint :=
        (gHom.smallEtaleAdjunction AddCommGrpCat.{u}).toEquivalence.symm.toAdjunction.isLeftAdjoint
      γ.comp (Ext.mk₀ (smallEtaleTateTwistPushforwardHom gHom n (isUnit_natCast_of_hom π hnS) i))
          (add_zero (2 * j)) =
        (Ext.mk₀ (smallEtaleTateTwistPushforwardHom gHom n (isUnit_natCast_of_hom π hnS)
          (i - j))).comp (γ.mapExactFunctor G) (zero_add (2 * j))) :
    ((DerivedCategory.Plus.singleFunctor _ (2 * (j : ℤ))).map
        (smallEtaleTateTwistPushforwardHom π n hnS (i - j)) ≫ singlePlusRightDerivedComparison
        (π.smallEtalePushforward AddCommGrpCat.{u}) (2 * (j : ℤ))
        (smallEtaleTateTwist P n (i - j)) ≫ (π.smallEtalePushforward
          AddCommGrpCat.{u}).rightDerivedFunctorPlus.map (extToSinglePlusHom γ)) ≫
      smallEtaleAutDerivedAction π gHom hproj n hnS i =
    (DerivedCategory.Plus.singleFunctor _ (2 * (j : ℤ))).map
      (smallEtaleTateTwistPushforwardHom π n hnS (i - j)) ≫ singlePlusRightDerivedComparison
      (π.smallEtalePushforward AddCommGrpCat.{u}) (2 * (j : ℤ)) (smallEtaleTateTwist P n (i - j)) ≫
      (π.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (extToSinglePlusHom γ) := by
  let hnP := isUnit_natCast_of_hom π hnS; let G := gHom.smallEtalePushforward AddCommGrpCat.{u}
  let H := π.smallEtalePushforward AddCommGrpCat.{u}
  let _ : G.IsRightAdjoint := (gHom.smallEtaleAdjunction AddCommGrpCat.{u}).isRightAdjoint
  let _ : G.IsLeftAdjoint :=
    (gHom.smallEtaleAdjunction AddCommGrpCat.{u}).toEquivalence.symm.toAdjunction.isLeftAdjoint
  let pfEq : G ⋙ H ≅ H := smallEtalePushforwardCompIso gHom π AddCommGrpCat.{u} ≪≫
    eqToIso (congrArg (fun k : P ⟶ S ↦ k.smallEtalePushforward AddCommGrpCat.{u}) hproj)
  let eCompD := rightDerivedFunctorPlusCompExactIso G H H pfEq
    (fun I _ ↦ instInjectiveSmallEtalePushforward gHom I)
  let F_ij := smallEtaleTateTwist P n (i - j); let F_i := smallEtaleTateTwist P n i
  let α := extToSinglePlusHom γ; let p : ℤ := 2 * (j : ℤ)
  let hπ : smallEtaleTateTwist S n (i - j) ⟶ H.obj F_ij :=
    smallEtaleTateTwistPushforwardHom π n hnS (i - j)
  let hg : F_ij ⟶ G.obj F_ij := smallEtaleTateTwistPushforwardHom gHom n hnP (i - j)
  have hSqA : α ≫ (DerivedCategory.Plus.singleFunctor _ 0).map
        (smallEtaleTateTwistPushforwardHom gHom n hnP i) ≫
      (mapDerivedCategoryPlusSingleIso G 0).inv.app F_i =
      (DerivedCategory.Plus.singleFunctor _ p).map hg ≫
      (mapDerivedCategoryPlusSingleIso G p).inv.app F_ij ≫ (mapDerivedCategoryPlus G).map α := by
    rw [← extToSinglePlusHom_comp_mk₀_assoc, hγ, extToSinglePlusHom_mk₀_comp_assoc,
      ← mapDerivedCategoryPlus_extToSinglePlusHom G γ]; rfl
  have hPfComp : hπ ≫ H.map hg = hπ ≫ pfEq.inv.app F_ij := by
    rw [← cancel_mono (pfEq.hom.app F_ij), Category.assoc, Category.assoc, Iso.inv_hom_id_app,
      Category.comp_id]
    change hπ ≫ H.map hg ≫ ((smallEtalePushforwardCompIso gHom π AddCommGrpCat.{u}).hom.app _ ≫
        (eqToIso (congrArg (fun k : P ⟶ S ↦ k.smallEtalePushforward AddCommGrpCat.{u})
          hproj)).hom.app _) = _
    rw [← Category.assoc (H.map _), ← Category.assoc,
      smallEtaleTateTwistPushforwardHom_comp gHom π n hnS (i - j)]
    exact smallEtaleTateTwistPushforwardHom_eqToIso hproj n hnS (i - j)
  have hNatE := eCompD.inv.naturality α; dsimp only [Functor.comp_map] at hNatE
  have hSqB : singlePlusRightDerivedComparison H p F_ij ≫
        eCompD.hom.app ((DerivedCategory.Plus.singleFunctor _ p).obj F_ij) =
      (DerivedCategory.Plus.singleFunctor _ p).map (pfEq.inv.app F_ij) ≫
        singlePlusRightDerivedComparison H p (G.obj F_ij) ≫
        H.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusSingleIso G p).inv.app F_ij) :=
    singlePlusRightDerivedComparison_comp_exact G H H pfEq
      (fun I _ ↦ instInjectiveSmallEtalePushforward gHom I) p F_ij
  have hB' : (DerivedCategory.Plus.singleFunctor _ p).map hπ ≫
      singlePlusRightDerivedComparison H p F_ij ≫
      H.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor _ p).map hg) ≫
      H.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusSingleIso G p).inv.app F_ij) ≫
      eCompD.inv.app ((DerivedCategory.Plus.singleFunctor _ p).obj F_ij) =
      (DerivedCategory.Plus.singleFunctor _ p).map hπ ≫
      singlePlusRightDerivedComparison H p F_ij := by
    rw [← reassoc_of% (singlePlusRightDerivedComparison_naturality H p hg),
      ← Functor.map_comp_assoc, hPfComp, Functor.map_comp_assoc, ← reassoc_of% hSqB,
      Iso.hom_inv_id_app, Category.comp_id]
  change ((DerivedCategory.Plus.singleFunctor _ p).map hπ ≫ singlePlusRightDerivedComparison H p
      F_ij ≫ H.rightDerivedFunctorPlus.map α) ≫ (H.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.singleFunctor _ 0).map (smallEtaleTateTwistPushforwardHom gHom n hnP
          i) ≫ (mapDerivedCategoryPlusSingleIso G 0).inv.app F_i) ≫ eCompD.inv.app
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F_i)) =
    (DerivedCategory.Plus.singleFunctor _ p).map hπ ≫ singlePlusRightDerivedComparison H p F_ij ≫
      H.rightDerivedFunctorPlus.map α
  rw [Category.assoc, Category.assoc, ← H.rightDerivedFunctorPlus.map_comp_assoc, hSqA,
    H.rightDerivedFunctorPlus.map_comp_assoc, H.rightDerivedFunctorPlus.map_comp_assoc, hNatE]
  have hEnd := congrArg (· ≫ H.rightDerivedFunctorPlus.map α) hB'
  simp only [Category.assoc] at hEnd; exact hEnd
/-- **$\mathrm{GL}_N(R)$-compatibility of the derived Leray–Hirsch splitting**: for every ring $R$,
$n \in R^\times$, $i \in \mathbb{Z}$, and $g \in \mathrm{GL}_N(R)$, `projSpaceDerivedGLAction`
fixes `projSpaceDerivedSplitting`. -/
theorem projSpaceDerivedSplitting_comp_glAction (R : Type u) [CommRing R] (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) (g : Matrix.GeneralLinearGroup (Fin N) R) (i : ℤ)
    [HasDerivedCategory (Sheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver (Spec (.of R)) N).smallEtaleTopology
      AddCommGrpCat.{u})] :
    projSpaceDerivedSplitting (Spec (.of R)) N n
        (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom) i ≫
      projSpaceDerivedGLAction R N n hn g i =
    projSpaceDerivedSplitting (Spec (.of R)) N n
        (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom) i := by
  have hAct : projSpaceDerivedGLAction R N n hn g i =
      smallEtaleAutDerivedAction (projSpaceProj (Spec (.of R)) N)
        (projSpaceOverGLAut R N g).asIso.hom (projSpaceOverGLAut_hom_proj R N g) n
        (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom) i := rfl
  rw [hAct]; apply biproduct.hom_ext'; intro j
  rw [biproduct_ι_projSpaceDerivedSplitting_assoc, biproduct_ι_projSpaceDerivedSplitting]
  exact smallEtaleAutDerivedAction_summand_eq (projSpaceProj (Spec (.of R)) N)
    (projSpaceOverGLAut R N g).asIso.hom (projSpaceOverGLAut_hom_proj R N g) n
    (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom) i j.val
    (projSpaceHyperplaneExtClass _ N n _ i j.val)
    (projSpaceHyperplaneExtClass_gl_invariant R N n hn g i j.val)
/-- Induced action of $g \in \mathrm{GL}_N(R)$ on $R^q \pi_* \mu_n^{\otimes i}$ over
$\mathrm{Spec}(R)$, extracted as the degree-$q$ cohomology of `projSpaceDerivedGLAction`. -/
@[expose] def projSpaceHigherDirectImageGLAction (R : Type u) [CommRing R] (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) (g : Matrix.GeneralLinearGroup (Fin N) R) (i : ℤ) (q : ℕ) :
    ((projSpaceProj (Spec (.of R)) N).smallEtaleHigherDirectImage q).obj
        (smallEtaleTateTwist (projSpaceOver (Spec (.of R)) N) n i) ⟶
      ((projSpaceProj (Spec (.of R)) N).smallEtaleHigherDirectImage q).obj
        (smallEtaleTateTwist (projSpaceOver (Spec (.of R)) N) n i) :=
  let _ := HasDerivedCategory.standard (Sheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard
    (Sheaf (projSpaceOver (Spec (.of R)) N).smallEtaleTopology AddCommGrpCat.{u})
  let π := projSpaceProj (Spec (.of R)) N
  let eRec := (π.smallEtaleBaseChange.singleZeroCompSheafHyperDirectImageIso AddCommGrpCat.{u}
    (Spec (.of R)).smallEtaleTopology (projSpaceOver (Spec (.of R)) N).smallEtaleTopology q).app
    (smallEtaleTateTwist (projSpaceOver (Spec (.of R)) N) n i)
  eRec.inv ≫ (DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).map
    (projSpaceDerivedGLAction R N n hn g i) ≫ eRec.hom
/-- **$\mathrm{GL}_N(R)$-triviality**: under stalk-level proper base change, every
$g \in \mathrm{GL}_N(R)$ acts as the identity on $R^q \pi_* \mu_n^{\otimes i}$. -/
@[simp]
theorem projSpaceHigherDirectImage_gl_trivial (R : Type u) [CommRing R] (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) (hN : 1 ≤ N)
    (hPBC : HasProjProperBaseChange (Spec (.of R)) N n
      (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom))
    (g : Matrix.GeneralLinearGroup (Fin N) R) (i : ℤ) (q : ℕ) :
    projSpaceHigherDirectImageGLAction R N n hn g i q = 𝟙 _ := by
  let _ := HasDerivedCategory.standard (Sheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard
    (Sheaf (projSpaceOver (Spec (.of R)) N).smallEtaleTopology AddCommGrpCat.{u})
  have _ := isIso_projSpaceDerivedSplitting (Spec (.of R)) N n
    (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom) hN hPBC i
  have hAct : projSpaceDerivedGLAction R N n hn g i = 𝟙 _ :=
    (cancel_epi (projSpaceDerivedSplitting (Spec (.of R)) N n
      (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom) i)).mp <| by
      rw [projSpaceDerivedSplitting_comp_glAction, Category.comp_id]
  let eRec := ((projSpaceProj (Spec (.of R)) N).smallEtaleBaseChange
    |>.singleZeroCompSheafHyperDirectImageIso AddCommGrpCat.{u} (Spec (.of R)).smallEtaleTopology
    (projSpaceOver (Spec (.of R)) N).smallEtaleTopology q).app
      (smallEtaleTateTwist (projSpaceOver (Spec (.of R)) N) n i)
  let Hq := DerivedCategory.Plus.homologyFunctor
    (Sheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u}) (q : ℤ)
  exact (congrArg (fun φ ↦ eRec.inv ≫ Hq.map φ ≫ eRec.hom) hAct).trans <|
    (congrArg (fun ψ ↦ eRec.inv ≫ ψ ≫ eRec.hom) (CategoryTheory.Functor.map_id Hq _)).trans <|
      (congrArg (eRec.inv ≫ ·) (Category.id_comp eRec.hom)).trans eRec.inv_hom_id
/-- Concrete instantiation ($N = 1$ over $\mathbb{Q}$): the $D^+$ Leray–Hirsch splitting for
$\mathbb{P}^0_{\mathrm{Spec}(\mathbb{Q})}$ is an isomorphism and $R^1 \pi_* \mu_2 = 0$. -/
theorem isIso_projSpaceZero_rat_derivedSplitting (i : ℤ) :
    let _ := HasDerivedCategory.standard (Sheaf (Spec (.of ℚ)).smallEtaleTopology AddCommGrpCat.{0})
    let _ := HasDerivedCategory.standard
      (Sheaf (projSpaceOver (Spec (.of ℚ)) 1).smallEtaleTopology AddCommGrpCat.{0})
    IsIso (projSpaceDerivedSplitting (Spec (.of ℚ)) 1 2
        (isUnitSpecOfField (show IsUnit (2 : ℚ) by norm_num)) i) ∧
      IsZero (((projSpaceProj (Spec (.of ℚ)) 1).smallEtaleHigherDirectImage 1).obj
        (smallEtaleTateTwist (projSpaceOver (Spec (.of ℚ)) 1) 2 i)) :=
  let _ := HasDerivedCategory.standard (Sheaf (Spec (.of ℚ)).smallEtaleTopology AddCommGrpCat.{0})
  let _ := HasDerivedCategory.standard
    (Sheaf (projSpaceOver (Spec (.of ℚ)) 1).smallEtaleTopology AddCommGrpCat.{0})
  ⟨isIso_projSpaceDerivedSplitting_one (Spec (.of ℚ)) 2 (isUnitSpecOfField (by norm_num)) i,
    isZero_projSpaceZeroHigherDirectImage_succ (Spec (.of ℚ)) 2 i 0⟩
/-- Concrete instantiation ($N = 2$ over $\mathbb{Q}$): $R^0 \pi_* \mu_2$ on
$\mathbb{P}^1_{\mathrm{Spec}(\mathbb{Q})}$ has nontrivial global sections. -/
theorem nontrivial_projSpaceOne_rat_higherDirectImageZero_mu2_sections :
    Nontrivial ((((projSpaceProj (Spec (.of ℚ)) 2).smallEtaleHigherDirectImage 0).obj
      ((projSpaceOver (Spec (.of ℚ)) 2).smallEtaleMu 2)).obj.obj
        (op (Scheme.Etale.mk (𝟙 (Spec (.of ℚ)))))) := by
  let S_rat := Spec (.of ℚ); let eIso := projSpaceHigherDirectImageZeroMuIso S_rat 2 (by omega) 2
  have _ : Nontrivial (rootsOfUnity 2 ℚ) :=
    ⟨⟨⟨-1, by simp [mem_rootsOfUnity]⟩, 1, fun h ↦ by
      have hval := congrArg (fun u : rootsOfUnity 2 ℚ ↦ (u.1 : ℚ)) h; norm_num at hval⟩⟩
  let eRing : Additive (rootsOfUnity 2 Γ(S_rat, ⊤)) ≃+ Additive (rootsOfUnity 2 ℚ) :=
    AddEquiv.mk' (Equiv.ofBijective
      (fun u : Additive (rootsOfUnity 2 Γ(S_rat, ⊤)) ↦
        Additive.ofMul (restrictRootsOfUnity (Scheme.ΓSpecIso (.of ℚ)).hom.hom 2 u.toMul))
      ⟨fun _ _ hab ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <|
          (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of ℚ)).hom).mp inferInstance |>.1
            (congrArg (fun v : Additive (rootsOfUnity 2 ℚ) ↦ (v.toMul.1 : ℚ)) hab),
       fun v ↦ ⟨Additive.ofMul (restrictRootsOfUnity (Scheme.ΓSpecIso (.of ℚ)).inv.hom 2 v.toMul),
          Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
            change ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (Scheme.ΓSpecIso (.of ℚ)).hom) (v.toMul.1 : ℚ) =
              (v.toMul.1 : ℚ); rw [Iso.inv_hom_id]; rfl⟩⟩)
      (fun a b ↦ congrArg Additive.ofMul
        (map_mul (restrictRootsOfUnity (Scheme.ΓSpecIso (.of ℚ)).hom.hom 2) a.toMul b.toMul))
  exact (AddEquiv.ofBijective _ <| (ConcreteCategory.isIso_iff_bijective _).mp
    (((sheafToPresheaf S_rat.smallEtaleTopology AddCommGrpCat.{0}).mapIso eIso).app
      (op (Scheme.Etale.mk (𝟙 S_rat)))).isIso_hom).trans eRing |>.symm.injective.nontrivial
end ProperBaseChangeAndMainTheorems
end PaperLib
