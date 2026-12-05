module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.HyperplaneClass
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.MonoidalPullback
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

/-!
# Étale `Ext` Comparison, Cup Product on Tate Twists, and Hyperplane Powers

This module proves $\mathrm{Ext}^q_{\mathbf{Sh}(S_{\mathrm{ét}}, \mathrm{Mod}_\Lambda)}
(\Lambda_S, F) \simeq H^q_{\mathrm{ét}}(S, U(F))$, constructs the cup product
$H^p_{\mathrm{ét}}(S, \mu_n^{\otimes i}) \times H^q_{\mathrm{ét}}(S, \mu_n^{\otimes j}) \to
H^{p+q}_{\mathrm{ét}}(S, \mu_n^{\otimes (i + j)})$ with unitality and pullback naturality, and
defines the hyperplane powers $\xi^j \in H^{2j}_{\mathrm{ét}}(\mathbb{P}^{N-1}_S,
\mu_n^{\otimes j})$ with base-change, hyperplane-restriction, $\mathrm{GL}_N(R)$-invariance, and
$\mathbb{P}^0_S$-vanishing. All proofs use standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `PaperLib.forgetModSheaf`, `PaperLib.constantIntToForgetUnit`, `PaperLib.forgetModuleExtHom`,
  `PaperLib.forgetModuleExtAddEquiv`, `PaperLib.etaleTateCup`, `PaperLib.etaleTateOne`,
  `PaperLib.etaleTateCup_one_left`, `PaperLib.etaleTateCup_one_right`,
  `PaperLib.etaleTateCup_pullback`, `PaperLib.projSpaceHyperplanePow`,
  `PaperLib.projSpaceHyperplanePow_baseChange`, `PaperLib.projSpaceHyperplanePow_hyperplane`,
  `PaperLib.projSpaceHyperplanePowScheme_gl_invariant`,
  `PaperLib.projSpaceHyperplanePow_zero_eq_zero`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter V & Chapter VI.
-/

public noncomputable section

open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open scoped TensorProduct PaperLib

universe u

namespace PaperLib

/-! ### 1. `Ext` Comparison for Étale Sheaves of Modules -/

section ExtComparison

/-- The forgetful functor from étale sheaves of `Λ`-modules to abelian étale sheaves. -/
abbrev forgetModSheaf (S : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ) ⥤
      Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})

scoped instance instAdditiveForgetModSheaf (S : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    (forgetModSheaf S Λ).Additive where map_add := by intros; ext; rfl

scoped instance instPreservesFiniteLimitsForgetModSheaf (S : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    PreservesFiniteLimits (forgetModSheaf S Λ) where
  preservesFiniteLimits J _ _ :=
    have : HasLimitsOfShape J (ModuleCat.{u} Λ) := inferInstance
    have : PreservesLimitsOfShape J (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) := inferInstance
    inferInstance

scoped instance instPreservesEpimorphismsForgetModSheaf (S : Scheme.{u}) (Λ : Type u)
    [CommRing Λ] : (forgetModSheaf S Λ).PreservesEpimorphisms where
  preserves {F G} f _ := by
    have hst (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
        Epi ((Scheme.pointSmallEtale s).sheafFiber.map ((forgetModSheaf S Λ).map f)) := by
      let e := (Scheme.pointSmallEtale s).sheafFiberCompIso
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
      have he : ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map ((etaleStalk Λ s).map f)) ≫
          e.inv.app G = e.inv.app F ≫
          (Scheme.pointSmallEtale s).sheafFiber.map ((forgetModSheaf S Λ).map f) :=
        e.inv.naturality f
      have : Epi ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map ((etaleStalk Λ s).map f)) := by
        rw [AddCommGrpCat.epi_iff_surjective]
        exact (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi ((etaleStalk Λ s).map f))
      have : Epi (e.inv.app F ≫
          (Scheme.pointSmallEtale s).sheafFiber.map ((forgetModSheaf S Λ).map f)) :=
        he ▸ epi_comp _ _
      exact epi_of_epi (e.inv.app F) _
    exact (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectEpimorphisms
      AddCommGrpCat.{u}).epi_iff ((forgetModSheaf S Λ).map f)).mpr (fun ⟨_, ⟨_⟩⟩ ↦ hst _ _)

scoped instance instPreservesFiniteColimitsForgetModSheaf (S : Scheme.{u}) (Λ : Type u)
    [CommRing Λ] : PreservesFiniteColimits (forgetModSheaf S Λ) :=
  have : (forgetModSheaf S Λ).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels (forgetModSheaf S Λ)
  Functor.preservesFiniteColimits_of_preservesHomology (forgetModSheaf S Λ)

private lemma additive_of_preservesFiniteLimits {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [PreservesFiniteLimits F] : F.Additive :=
  preservesFiniteLimits_le_additiveFunctor C D F
    ((ObjectProperty.preservesFiniteLimits_iff F).mpr inferInstance)

scoped instance instAdditiveSmallEtalePullbackMod {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] : (f.smallEtalePullback (ModuleCat.{u} Λ)).Additive :=
  additive_of_preservesFiniteLimits (f.smallEtalePullback (ModuleCat.{u} Λ))

scoped instance instPreservesFiniteColimitsSmallEtalePullbackMod {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] : PreservesFiniteColimits (f.smallEtalePullback (ModuleCat.{u} Λ)) :=
  let _ := (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).leftAdjoint_preservesColimits.{0, 0}
  inferInstance

/-- Canonical morphism $\mathbb{Z}_S \to U(\Lambda_S)$ of abelian étale sheaves. -/
@[expose] def constantIntToForgetUnit (S : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    (presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj
        ((Functor.const S.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶
      (forgetModSheaf S Λ).obj (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) :=
  let unitPre : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶
      (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).obj :=
    toSheafify S.smallEtaleTopology (𝟙_ _) ≫
      (Functor.Monoidal.εIso (presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).inv.hom
  ((sheafificationAdjunction S.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _).symm
    { app U := AddCommGrpCat.ofHom
        { toFun := fun z ↦ unitPre.app U (z.down : Λ), map_zero' := by simp,
          map_add' := fun _ _ ↦ by simp }
      naturality {_ _} g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z ↦
        ConcreteCategory.congr_hom (unitPre.naturality g) (z.down : Λ) }

/-- Canonical map $\mathrm{Ext}^q_{\mathbf{Sh}(S_{\mathrm{ét}}, \mathrm{Mod}_\Lambda)}
(\Lambda_S, F) \to H^q_{\mathrm{ét}}(S, U(F))$. -/
@[expose] def forgetModuleExtHom (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ) :
    Ext (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) F q →+
      ((forgetModSheaf S Λ).obj F).H q :=
  ((Ext.mk₀ (constantIntToForgetUnit S Λ)).precomp ((forgetModSheaf S Λ).obj F) (zero_add q)).comp
    ((forgetModSheaf S Λ).mapExtAddHom (𝟙_ _) F q)

private lemma injective_cokernel_of_injective_addCommGrp {A D : AddCommGrpCat.{u}} [Injective D]
    (i : A ⟶ D) : Injective (cokernel i) := by
  have hdiv : ∀ (d : D) (m : ℤ), m ≠ 0 → ∃ y : D, m • y = d := by
    intro d m hm
    let mulM : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) :=
      AddCommGrpCat.ofHom
        { toFun := fun z ↦ ULift.up (m * z.down), map_zero' := ULift.ext (mul_zero m),
          map_add' := fun a b ↦ ULift.ext (mul_add m a.down b.down) }
    have : Mono mulM := (AddCommGrpCat.mono_iff_injective _).mpr fun _ _ hab ↦
      ULift.ext (mul_left_cancel₀ hm (congrArg ULift.down hab))
    let f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ D := AddCommGrpCat.ofHom
      { toFun := fun z ↦ z.down • d, map_zero' := zero_zsmul d,
        map_add' := fun a b ↦ add_zsmul d a.down b.down }
    refine ⟨Injective.factorThru f mulM (ULift.up 1), ?_⟩
    have hcomp := ConcreteCategory.congr_hom (Injective.comp_factorThru f mulM) (ULift.up 1)
    have hm1 : mulM (ULift.up 1) = m • (ULift.up (1 : ℤ)) :=
      ULift.ext (by change m * 1 = m • (1 : ℤ); simp)
    rw [ConcreteCategory.comp_apply, hm1, map_zsmul] at hcomp; simpa [f] using hcomp
  let _ : DivisibleBy D ℤ :=
    { div := fun d m ↦ if h : m = 0 then 0 else (hdiv d m h).choose, div_zero := fun _ ↦ by simp,
      div_cancel := fun {m} d hm ↦ by simp [hm, (hdiv d m hm).choose_spec] }
  let Q : AddCommGrpCat.{u} := cokernel i; let π : D ⟶ Q := cokernel.π i
  have hsurj : Function.Surjective π := (AddCommGrpCat.epi_iff_surjective π).mp inferInstance
  let _ : DivisibleBy Q ℤ :=
    { div := fun q m ↦ if m = 0 then 0 else π (DivisibleBy.div (hsurj q).choose m),
      div_zero := fun _ ↦ by simp,
      div_cancel := fun {m} q hm ↦ by
        simp [hm, ← map_zsmul, DivisibleBy.div_cancel _ hm, (hsurj q).choose_spec] }
  exact AddCommGrpCat.injective_of_divisible Q

private def addCommGrpPiIso {ι : Type u} (X : ι → AddCommGrpCat.{u})
    [HasLimit (Discrete.functor X)] : (∏ᶜ X) ≅ AddCommGrpCat.of (∀ i, X i) :=
  (limit.isLimit _).conePointUniqueUpToIso (AddCommGrpCat.HasLimit.productLimitCone X).isLimit

private lemma addCommGrpPiIso_hom_apply {ι : Type u} (X : ι → AddCommGrpCat.{u})
    [HasLimit (Discrete.functor X)] (z : (∏ᶜ X : AddCommGrpCat.{u})) (i : ι) :
    (addCommGrpPiIso X).hom z i = Limits.Pi.π X i z :=
  ConcreteCategory.congr_hom ((limit.isLimit (Discrete.functor X)).conePointUniqueUpToIso_hom_comp
    (AddCommGrpCat.HasLimit.productLimitCone X).isLimit ⟨i⟩) z

private lemma subsingleton_H_succ_piSkyscraper (S : Scheme.{u})
    [HasLimitsOfShape (Discrete S) (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    (A : S → AddCommGrpCat.{u}) (q : ℕ) :
    Subsingleton ((∏ᶜ fun x : S ↦ (Scheme.pointSmallEtale
      (GeometricPoint.ofPoint x).hom).skyscraperSheaf (A x)).H (q + 1)) := by
  have : HasLimitsOfShape (Discrete S) AddCommGrpCat.{u} := HasLimitsOfSize.has_limits_of_shape _
  let Φ (x : S) := Scheme.pointSmallEtale (GeometricPoint.ofPoint x).hom
  let D (x : S) : AddCommGrpCat.{u} := Injective.under (A x); let ι (x : S) := Injective.ι (A x)
  let Q (x : S) : AddCommGrpCat.{u} := cokernel (ι x); let π (x : S) := cokernel.π (ι x)
  let FA := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (A x)
  let FD := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (D x)
  let FQ := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (Q x)
  let f : FA ⟶ FD := Limits.Pi.map fun x ↦ (Φ x).skyscraperSheafFunctor.map (ι x)
  let g : FD ⟶ FQ := Limits.Pi.map fun x ↦ (Φ x).skyscraperSheafFunctor.map (π x)
  have _ (x : S) : Injective ((Φ x).skyscraperSheaf (D x)) :=
    ((Φ x).skyscraperSheafAdjunction).map_injective (D x) inferInstance
  have _ (x : S) : Injective ((Φ x).skyscraperSheaf (Q x)) :=
    ((Φ x).skyscraperSheafAdjunction).map_injective (Q x)
      (injective_cokernel_of_injective_addCommGrp (ι x))
  have _ : Injective FD := inferInstance; have _ : Injective FQ := inferInstance
  have hfg : f ≫ g = 0 := by
    apply Limits.Pi.hom_ext; intro x
    rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, ← Functor.map_comp,
      cokernel.condition, Functor.map_zero, Limits.comp_zero, Limits.zero_comp]
  let SC : ShortComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) := ShortComplex.mk f g hfg
  have hsec_ex (W : S.Etale) :
      (SC.map (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
        (evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op W))).ShortExact := by
    let evW := sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op W)
    let eA := PreservesProduct.iso evW (fun x ↦ (Φ x).skyscraperSheaf (A x)) ≪≫ addCommGrpPiIso _
    let eD := PreservesProduct.iso evW (fun x ↦ (Φ x).skyscraperSheaf (D x)) ≪≫ addCommGrpPiIso _
    let eQ := PreservesProduct.iso evW (fun x ↦ (Φ x).skyscraperSheaf (Q x)) ≪≫ addCommGrpPiIso _
    let eFib (B : S → AddCommGrpCat.{u}) (x : S) :
        evW.obj ((Φ x).skyscraperSheaf (B x)) ≅ AddCommGrpCat.of ((Φ x).fiber.obj W → B x) :=
      addCommGrpPiIso (fun _ : (Φ x).fiber.obj W ↦ B x)
    have hmap_eval {B₁ B₂ : S → AddCommGrpCat.{u}} (φ : ∀ x, B₁ x ⟶ B₂ x)
        (a : (∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (B₁ x)).obj.obj (op W))
        (x : S) (u : (Φ x).fiber.obj W) :
        (eFib B₂ x).hom (((PreservesProduct.iso evW (fun y ↦ (Φ y).skyscraperSheaf (B₂ y)) ≪≫
          addCommGrpPiIso _).hom (((Limits.Pi.map fun y ↦
            (Φ y).skyscraperSheafFunctor.map (φ y)).hom.app (op W)) a)) x) u =
        φ x ((eFib B₁ x).hom (((PreservesProduct.iso evW (fun y ↦ (Φ y).skyscraperSheaf (B₁ y)) ≪≫
          addCommGrpPiIso _).hom a) x) u) := by
      dsimp only [Iso.trans_hom]
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, addCommGrpPiIso_hom_apply,
        addCommGrpPiIso_hom_apply, PreservesProduct.iso_hom, PreservesProduct.iso_hom,
        ← ConcreteCategory.comp_apply (piComparison evW _),
        ← ConcreteCategory.comp_apply (piComparison evW _),
        piComparison_comp_π, piComparison_comp_π]
      change (eFib B₂ x).hom (evW.map (Limits.Pi.π (fun y ↦ (Φ y).skyscraperSheaf (B₂ y)) x)
          (evW.map (Limits.Pi.map fun y ↦ (Φ y).skyscraperSheafFunctor.map (φ y)) a)) u =
        φ x ((eFib B₁ x).hom (evW.map (Limits.Pi.π (fun y ↦ (Φ y).skyscraperSheaf (B₁ y)) x) a) u)
      rw [← ConcreteCategory.comp_apply
          (evW.map (Limits.Pi.map fun y ↦ (Φ y).skyscraperSheafFunctor.map (φ y))),
        ← evW.map_comp, Limits.Pi.map_π, evW.map_comp, ConcreteCategory.comp_apply]
      let z : ↥(∏ᶜ fun _ : (Φ x).fiber.obj W ↦ B₁ x) :=
        evW.map (Limits.Pi.π (fun y ↦ (Φ y).skyscraperSheaf (B₁ y)) x) a
      change (addCommGrpPiIso (fun _ ↦ B₂ x)).hom (Limits.Pi.map (fun _ ↦ φ x) z) u =
        φ x ((addCommGrpPiIso (fun _ ↦ B₁ x)).hom z u)
      rw [addCommGrpPiIso_hom_apply, addCommGrpPiIso_hom_apply,
        ← ConcreteCategory.comp_apply, Limits.Pi.map_π]; rfl
    have hf_eval (a : FA.obj.obj (op W)) (x : S) (u : (Φ x).fiber.obj W) :
        (eFib D x).hom (eD.hom ((f.hom).app (op W) a) x) u = ι x ((eFib A x).hom (eA.hom a x) u) :=
      hmap_eval ι a x u
    have hg_eval (d : FD.obj.obj (op W)) (x : S) (u : (Φ x).fiber.obj W) :
        (eFib Q x).hom (eQ.hom ((g.hom).app (op W) d) x) u = π x ((eFib D x).hom (eD.hom d x) u) :=
      hmap_eval π d x u
    have hsec_mono : Mono ((f.hom).app (op W)) := by
      rw [AddCommGrpCat.mono_iff_injective]; intro a b hab
      apply eA.addCommGroupIsoToAddEquiv.injective; funext x
      apply (eFib A x).addCommGroupIsoToAddEquiv.injective; funext u
      have h1 : ι x ((eFib A x).hom (eA.hom a x) u) = ι x ((eFib A x).hom (eA.hom b x) u) := by
        rw [← hf_eval, ← hf_eval, hab]
      exact (AddCommGrpCat.mono_iff_injective (ι x)).mp inferInstance h1
    have hsec_epi : Epi ((g.hom).app (op W)) := by
      rw [AddCommGrpCat.epi_iff_surjective]; intro y
      have hsurj (x : S) := (AddCommGrpCat.epi_iff_surjective (π x)).mp inferInstance
      let d := eD.inv fun x ↦ (eFib D x).inv fun u ↦
        (hsurj x ((eFib Q x).hom (eQ.hom y x) u)).choose
      refine ⟨d, eQ.addCommGroupIsoToAddEquiv.injective ?_⟩
      funext x; apply (eFib Q x).addCommGroupIsoToAddEquiv.injective; funext u
      change (eFib Q x).hom (eQ.hom ((g.hom).app (op W) d) x) u = (eFib Q x).hom (eQ.hom y x) u
      rw [hg_eval]
      have hd : (eFib D x).hom (eD.hom d x) u = (hsurj x ((eFib Q x).hom (eQ.hom y x) u)).choose :=
        by dsimp only [d]; rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
      rw [hd]; exact (hsurj x _).choose_spec
    refine ShortComplex.ShortExact.mk' ?_ hsec_mono hsec_epi
    exact (ShortComplex.ab_exact_iff _).mpr fun y hy ↦ by
      have hy' : (g.hom.app (op W)) y = 0 := hy
      have hex (x : S) (u : (Φ x).fiber.obj W) :
          ∃ a : A x, ι x a = (eFib D x).hom (eD.hom y x) u := by
        apply (ShortComplex.ab_exact_iff
          (ShortComplex.mk (ι x) (π x) (cokernel.condition (ι x)))).mp
          (ShortComplex.exact_cokernel (ι x))
        change π x ((eFib D x).hom (eD.hom y x) u) = 0
        rw [← hg_eval, hy', map_zero, Pi.zero_apply, map_zero]; rfl
      refine ⟨eA.inv fun x ↦ (eFib A x).inv fun u ↦ (hex x u).choose,
        eD.addCommGroupIsoToAddEquiv.injective ?_⟩
      funext x; apply (eFib D x).addCommGroupIsoToAddEquiv.injective; funext u
      change (eFib D x).hom (eD.hom ((f.hom).app (op W) _) x) u = (eFib D x).hom (eD.hom y x) u
      rw [hf_eval, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]; exact (hex x u).choose_spec
  have hpre_exact :
      (SC.map (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u})).ShortExact := by
    let SCpre := SC.map (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u})
    have : ∀ W, Mono (SCpre.f.app W) := fun W ↦ (hsec_ex W.unop).mono_f
    have : ∀ W, Epi (SCpre.g.app W) := fun W ↦ (hsec_ex W.unop).epi_g
    refine ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app SCpre.f)
      (NatTrans.epi_of_epi_app SCpre.g)
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    refine NatTrans.ext (funext fun W ↦ ?_)
    have hW : IsZero (SCpre.map ((evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj W)).homology :=
      (ShortComplex.exact_iff_isZero_homology _).mp (hsec_ex W.unop).exact
    exact (hW.of_iso (SCpre.mapHomologyIso
      ((evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj W)).symm).eq_of_src _ _
  have hSC_exact : SC.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (asIso ((sheafificationAdjunction _ _).counit.app FA))
      (asIso ((sheafificationAdjunction _ _).counit.app FD))
      (asIso ((sheafificationAdjunction _ _).counit.app FQ))
      (by simpa using ((sheafificationAdjunction _ _).counit.naturality f).symm)
      (by simpa using ((sheafificationAdjunction _ _).counit.naturality g).symm))
    (hpre_exact.map_of_exact (presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{u}))
  have _ : Subsingleton (FD.H (q + 1)) := inferInstance
  cases q with
  | zero =>
      have hsurj0 : Function.Surjective (Sheaf.H.map g 0) := by
        let T := Scheme.Etale.mk (𝟙 S); have hT : IsTerminal T := Scheme.Etale.mkIdTerminal S
        intro b; let eD := Sheaf.H.equiv₀ FD hT; let eQ := Sheaf.H.equiv₀ FQ hT
        obtain ⟨d, hd⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (hsec_ex T).epi_g (eQ b)
        refine ⟨eD.symm d, eQ.injective ?_⟩
        rw [← Sheaf.H.equiv₀_naturality, eD.apply_symm_apply]; exact hd
      refine ⟨fun a b ↦ ?_⟩
      suffices ∀ x : FA.H 1, x = 0 from (this a).trans (this b).symm
      intro x
      obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₁ _ hSC_exact x (Subsingleton.elim _ _) rfl
      obtain ⟨d, rfl⟩ := hsurj0 c; rw [← hc]
      exact (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hSC_exact 0 1 rfl) _ |>.mpr ⟨d, rfl⟩
  | succ q =>
      have _ : Subsingleton (FQ.H (q + 1)) := inferInstance
      exact subsingleton_of_forall_eq 0 fun x ↦ by
        obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₁ _ hSC_exact x (Subsingleton.elim _ _) rfl
        rw [← hc, Subsingleton.elim c 0, Ext.zero_comp]

private lemma subsingleton_H_succ_forget_of_injective (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (I : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) [Injective I] (q : ℕ) :
    Subsingleton (((forgetModSheaf S Λ).obj I).H (q + 1)) := by
  have _ : HasLimitsOfShape (Discrete S) (ModuleCat.{u} Λ) := HasLimitsOfSize.has_limits_of_shape _
  have _ : HasLimitsOfShape (Discrete S) AddCommGrpCat.{u} := HasLimitsOfSize.has_limits_of_shape _
  have _ : HasLimitsOfShape (Discrete S) (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    HasLimitsOfSize.has_limits_of_shape _
  have _ : HasLimitsOfShape (Discrete S) (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :=
    HasLimitsOfSize.has_limits_of_shape _
  let Φ (x : S) := Scheme.pointSmallEtale (GeometricPoint.ofPoint x).hom
  let E (x : S) : ModuleCat.{u} Λ := Injective.under ((Φ x).sheafFiber.obj I)
  let J := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (E x)
  let adjModPt (x : S) := (Φ x).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)
  let i : I ⟶ J := Limits.Pi.lift fun x ↦
    ((adjModPt x).homEquiv I (E x)) (Injective.ι ((Φ x).sheafFiber.obj I))
  have _ : Mono i := by
    have hst (x : S) : Mono ((Φ x).sheafFiber.map i) := by
      have hπ : i ≫ Limits.Pi.π (fun y ↦ (Φ y).skyscraperSheaf (E y)) x =
          ((adjModPt x).homEquiv I (E x)) (Injective.ι ((Φ x).sheafFiber.obj I)) :=
        Limits.Pi.lift_comp_π _ x
      have hcomp : (Φ x).sheafFiber.map i ≫ (Φ x).sheafFiber.map (Limits.Pi.π _ x) ≫
          ((adjModPt x).counit.app (E x)) = Injective.ι ((Φ x).sheafFiber.obj I) := by
        rw [← Functor.map_comp_assoc, hπ]
        exact ((adjModPt x).homEquiv_counit I (E x)
          ((adjModPt x).homEquiv I (E x) (Injective.ι ((Φ x).sheafFiber.obj I)))).symm.trans
          (Equiv.symm_apply_apply _ _)
      exact mono_of_mono_fac hcomp
    exact (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectMonomorphisms
      (ModuleCat.{u} Λ)).mono_iff i).mpr (fun ⟨_, ⟨x⟩⟩ ↦ hst x)
  let r : J ⟶ I := Injective.factorThru (𝟙 I) i
  have hir : i ≫ r = 𝟙 I := Injective.comp_factorThru (𝟙 I) i
  have hLimFib (x : S) (W : S.Etaleᵒᵖ) :
      HasLimitsOfShape (Discrete ((Φ x).fiber.obj W.unop)) (ModuleCat.{u} Λ) :=
    HasLimitsOfSize.has_limits_of_shape _
  let eJ : (forgetModSheaf S Λ).obj J ≅
      ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf
        ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj (E x)) :=
    (PreservesProduct.iso (forgetModSheaf S Λ) _).trans
      (Limits.Pi.mapIso fun x ↦ ObjectProperty.isoMk _
        (NatIso.ofComponents (fun W ↦
          let _ := hLimFib x W
          PreservesProduct.iso (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) _) (fun {U V} g ↦ by
            let _ := hLimFib x U; let _ := hLimFib x V
            let F := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
            apply Limits.Pi.hom_ext; intro v
            change (F.map (Limits.Pi.lift fun w ↦
                Limits.Pi.π (fun _ ↦ E x) ((Φ x).fiber.map g.unop w)) ≫
                (PreservesProduct.iso F _).hom) ≫ Limits.Pi.π _ v =
              ((PreservesProduct.iso F _).hom ≫ Limits.Pi.lift fun w ↦
                Limits.Pi.π (fun _ ↦ F.obj (E x)) ((Φ x).fiber.map g.unop w)) ≫ Limits.Pi.π _ v
            rw [Category.assoc, Category.assoc, PreservesProduct.iso_hom, PreservesProduct.iso_hom,
              piComparison_comp_π, ← F.map_comp, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π,
              piComparison_comp_π])))
  have _ : Subsingleton ((Sheaf.functorH S.smallEtaleTopology (q + 1)).obj
      (∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf
        ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj (E x)))) :=
    subsingleton_H_succ_piSkyscraper S _ q
  have _ : Subsingleton (((forgetModSheaf S Λ).obj J).H (q + 1)) :=
    ((Sheaf.functorH S.smallEtaleTopology (q + 1)).mapIso
      eJ).addCommGroupIsoToAddEquiv.injective.subsingleton
  refine ⟨fun a b ↦ ?_⟩
  have hsec (z : ((forgetModSheaf S Λ).obj I).H (q + 1)) :
      Sheaf.H.map ((forgetModSheaf S Λ).map r) (q + 1)
        (Sheaf.H.map ((forgetModSheaf S Λ).map i) (q + 1) z) = z := by
    rw [← Sheaf.H.map_comp_apply, ← (forgetModSheaf S Λ).map_comp, hir,
      (forgetModSheaf S Λ).map_id, Sheaf.H.map_id_apply]
  rw [← hsec a, ← hsec b, Subsingleton.elim (Sheaf.H.map ((forgetModSheaf S Λ).map i) (q + 1) a)
    (Sheaf.H.map ((forgetModSheaf S Λ).map i) (q + 1) b)]

/-- **Canonical `Ext` comparison**: for any scheme $S$, commutative ring $\Lambda$, and étale
sheaf $F$ of $\Lambda$-modules,
$\mathrm{Ext}^q_{\mathbf{Sh}(S_{\mathrm{ét}}, \mathrm{Mod}_\Lambda)}(\Lambda_S, F) \simeq
H^q_{\mathrm{ét}}(S, U(F))$. -/
def forgetModuleExtAddEquiv (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ) :
    Ext (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) F q ≃+
      ((forgetModSheaf S Λ).obj F).H q := by
  suffices hbij : ∀ (q : ℕ) (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)),
      Function.Bijective (forgetModuleExtHom S Λ F q) from
    AddEquiv.ofBijective (forgetModuleExtHom S Λ F q) (hbij q F)
  intro q; induction q with
  | zero =>
      intro F
      let T := Scheme.Etale.mk (𝟙 S); have hT : IsTerminal T := Scheme.Etale.mkIdTerminal S
      let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
      let adj := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)
      let unitPre : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶
          (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).obj :=
        toSheafify S.smallEtaleTopology (𝟙_ _) ≫ (Functor.Monoidal.εIso L).inv.hom
      let secNat (s : F.obj.obj (op T)) : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ F.obj :=
        { app U := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ (F.obj.map (hT.from U.unop).op s))
          naturality {U V} g := ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
            let r' : Λ := r
            change r' • F.obj.map (hT.from V.unop).op s =
              F.obj.map g (r' • F.obj.map (hT.from U.unop).op s)
            rw [map_smul, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
              ← Quiver.Hom.op_unop g, ← op_comp,
              hT.hom_ext (g.unop ≫ hT.from U.unop) (hT.from V.unop)] }
      let eL : Ext (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) F 0 ≃+ F.obj.obj (op T) :=
        Ext.addEquiv₀.trans
          { toFun := fun φ ↦ φ.hom.app (op T) (unitPre.app (op T) (1 : Λ))
            invFun := fun s ↦ (Functor.Monoidal.εIso L).hom ≫ (adj.homEquiv _ _).symm (secNat s)
            left_inv := fun φ ↦ by
              rw [← cancel_epi (Functor.Monoidal.εIso L).inv, Iso.inv_hom_id_assoc]
              apply (adj.homEquiv _ _).injective; rw [Equiv.apply_symm_apply]
              refine NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_)
              let r' : Λ := r
              have hr : r' = r' • (1 : Λ) := by change r' = r' * 1; rw [mul_one]
              change r' • F.obj.map (hT.from U.unop).op
                  (φ.hom.app (op T) (unitPre.app (op T) (1 : Λ))) =
                (adj.unit.app _ ≫ ((Functor.Monoidal.εIso L).inv ≫ φ).hom).app U r'
              have hnat := ConcreteCategory.congr_hom (φ.hom.naturality (hT.from U.unop).op)
                (unitPre.app (op T) (1 : Λ))
              have hunat := ConcreteCategory.congr_hom (unitPre.naturality (hT.from U.unop).op)
                ((1 : Λ) : (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)).obj (op T))
              rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hunat
              change φ.hom.app U
                  ((𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).obj.map (hT.from U.unop).op
                    (unitPre.app (op T) (1 : Λ))) =
                F.obj.map (hT.from U.unop).op
                  (φ.hom.app (op T) (unitPre.app (op T) (1 : Λ))) at hnat
              rw [← hnat, ← hunat]
              have hrhs : (adj.unit.app _ ≫ ((Functor.Monoidal.εIso L).inv ≫ φ).hom).app U r' =
                  φ.hom.app U (unitPre.app U r') := rfl
              rw [hrhs, ← map_smul, ← map_smul]
              change φ.hom.app U (unitPre.app U (r' • (1 : Λ))) = φ.hom.app U (unitPre.app U r')
              rw [← hr]
            right_inv := fun s ↦ by
              have h1 : hT.from T = 𝟙 T := hT.hom_ext _ _
              have htri := adj.homEquiv_unit (𝟙_ _) F ((adj.homEquiv _ _).symm (secNat s))
              rw [Equiv.apply_symm_apply] at htri
              have happ := congrArg (fun τ ↦ τ.app (op T) (1 : Λ)) htri.symm
              dsimp only [unitPre]
              let ψ := (adj.homEquiv _ _).symm (secNat s)
              have hcancel : (Functor.Monoidal.εIso L).inv.hom ≫
                  ((Functor.Monoidal.εIso L).hom ≫ ψ).hom = ψ.hom := by
                change ((Functor.Monoidal.εIso L).inv ≫ (Functor.Monoidal.εIso L).hom ≫ ψ).hom = _
                rw [Iso.inv_hom_id_assoc]
              have happ2 : ((Functor.Monoidal.εIso L).hom ≫ ψ).hom.app (op T)
                  ((toSheafify S.smallEtaleTopology _ ≫
                    (Functor.Monoidal.εIso L).inv.hom).app (op T) (1 : Λ)) =
                  (adj.unit.app _ ≫ ψ.hom).app (op T) (1 : Λ) := by
                rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, hcancel]
              exact happ2.trans (happ.trans (by
                dsimp only [secNat]; rw [h1, op_id, F.obj.map_id]
                change (1 : Λ) • s = s; exact one_smul Λ s))
            map_add' := fun _ _ ↦ rfl }
      let eR := Sheaf.H.equiv₀ ((forgetModSheaf S Λ).obj F) hT
      have hcomm : (eR : _ → _) ∘ forgetModuleExtHom S Λ F 0 = eL := by
        funext α; obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 α
        change eR ((Ext.mk₀ (constantIntToForgetUnit S Λ)).comp
          ((Ext.mk₀ φ).mapExactFunctor (forgetModSheaf S Λ)) (zero_add 0)) = eL (Ext.mk₀ φ)
        dsimp only [eR, eL, Sheaf.H.equiv₀, AddEquiv.trans_apply]
        rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
          show Ext.addEquiv₀ (Ext.mk₀ φ) = φ from Ext.addEquiv₀.apply_symm_apply _,
          show Ext.addEquiv₀ (Ext.mk₀ (constantIntToForgetUnit S Λ ≫ (forgetModSheaf S Λ).map φ)) =
            constantIntToForgetUnit S Λ ≫ (forgetModSheaf S Λ).map φ from
            Ext.addEquiv₀.apply_symm_apply _]
        have htri := (sheafificationAdjunction S.smallEtaleTopology AddCommGrpCat.{u}).homEquiv_unit
          _ _ (constantIntToForgetUnit S Λ)
        have htri_val : (((sheafificationAdjunction S.smallEtaleTopology
            AddCommGrpCat.{u}).homEquiv _ _) (constantIntToForgetUnit S Λ)).app (op T)
            (ULift.up 1) = unitPre.app (op T) (1 : Λ) := by
          dsimp only [constantIntToForgetUnit]; rw [Equiv.apply_symm_apply]
          exact congrArg (unitPre.app (op T)) (Int.cast_one (R := Λ))
        change ((constantSheafAdj S.smallEtaleTopology AddCommGrpCat.{u} hT).homAddEquiv _ _
          (constantIntToForgetUnit S Λ ≫ (forgetModSheaf S Λ).map φ)) (ULift.up 1) =
          φ.hom.app (op T) (unitPre.app (op T) (1 : Λ))
        have happ : (((toSheafify S.smallEtaleTopology _).app (op T) ≫
            (constantIntToForgetUnit S Λ).hom.app (op T)) (ULift.up 1)) =
            unitPre.app (op T) (1 : Λ) :=
          (ConcreteCategory.congr_hom
            (congrArg (fun τ : (Functor.const S.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
              ((forgetModSheaf S Λ).obj (𝟙_ _)).obj ↦ τ.app (op T)) htri.symm)
            (ULift.up 1)).trans htri_val
        change ((forgetModSheaf S Λ).map φ).hom.app (op T)
          (((toSheafify S.smallEtaleTopology _).app (op T) ≫
            (constantIntToForgetUnit S Λ).hom.app (op T)) (ULift.up 1)) = _
        rw [happ]; rfl
      exact (Function.Bijective.of_comp_iff' eR.bijective (forgetModuleExtHom S Λ F 0)).mp
        (hcomm ▸ eL.bijective)
  | succ q ih =>
      intro F
      let I : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ) := Injective.under F
      let i : F ⟶ I := Injective.ι F; let Q := cokernel i; let p := cokernel.π i
      let SC := ShortComplex.mk i p (cokernel.condition i)
      have hSC : SC.ShortExact := { exact := ShortComplex.exact_cokernel i }
      have hSC_U : (SC.map (forgetModSheaf S Λ)).ShortExact := hSC.map_of_exact (forgetModSheaf S Λ)
      have _ : Subsingleton (Ext (𝟙_ _) I (q + 1)) := Ext.subsingleton_of_injective _ _ q
      have _ : Subsingleton (Ext ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj
          (.of (ULift.{u} ℤ))) (SC.map (forgetModSheaf S Λ)).X₂ (q + 1)) :=
        subsingleton_H_succ_forget_of_injective S Λ I q
      let f₁ := (Ext.mk₀ p).postcomp (𝟙_ _) (add_zero q)
      let g₁ := hSC.extClass.postcomp (𝟙_ _) (a := q) (b := q + 1) rfl
      let f₂ := (Ext.mk₀ ((forgetModSheaf S Λ).map p)).postcomp
        ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} ℤ)))
        (add_zero q)
      let g₂ := hSC_U.extClass.postcomp
        ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} ℤ)))
        (a := q) (b := q + 1) rfl
      have hsq1 : f₂.comp (forgetModuleExtHom S Λ I q) = (forgetModuleExtHom S Λ Q q).comp f₁ := by
        ext α
        change ((Ext.mk₀ (constantIntToForgetUnit S Λ)).comp
            (α.mapExactFunctor (forgetModSheaf S Λ)) (zero_add q)).comp
            (Ext.mk₀ ((forgetModSheaf S Λ).map p)) (add_zero q) =
          (Ext.mk₀ (constantIntToForgetUnit S Λ)).comp
            ((α.comp (Ext.mk₀ p) (add_zero q)).mapExactFunctor (forgetModSheaf S Λ)) (zero_add q)
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
      have hsq2 : g₂.comp (forgetModuleExtHom S Λ Q q) =
          (forgetModuleExtHom S Λ F (q + 1)).comp g₁ := by
        ext α
        change ((Ext.mk₀ (constantIntToForgetUnit S Λ)).comp
            (α.mapExactFunctor (forgetModSheaf S Λ)) (zero_add q)).comp hSC_U.extClass rfl =
          (Ext.mk₀ (constantIntToForgetUnit S Λ)).comp
            ((α.comp hSC.extClass rfl).mapExactFunctor (forgetModSheaf S Λ)) (zero_add (q + 1))
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
          ← Ext.comp_assoc _ _ _ (zero_add q) rfl (by omega)]
      exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
        f₁ g₁ f₂ g₂ (forgetModuleExtHom S Λ I q) (forgetModuleExtHom S Λ Q q)
        (forgetModuleExtHom S Λ F (q + 1)) hsq1 hsq2
        ((ShortComplex.ab_exact_iff_function_exact _).mp
          (Ext.covariant_sequence_exact₃' _ hSC q (q + 1) rfl))
        ((ShortComplex.ab_exact_iff_function_exact _).mp
          (Ext.covariant_sequence_exact₃' _ hSC_U q (q + 1) rfl))
        (ih I).surjective (ih Q)
        (fun x ↦ Ext.covariant_sequence_exact₁ _ hSC x (Subsingleton.elim _ _) rfl)
        (fun y ↦ Ext.covariant_sequence_exact₁ _ hSC_U y (Subsingleton.elim _ _) rfl)

/-- Evaluation formula for `forgetModuleExtAddEquiv`. -/
@[simp] lemma forgetModuleExtAddEquiv_apply (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ)
    (α : Ext (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) F q) :
    forgetModuleExtAddEquiv S Λ F q α =
      (Ext.mk₀ (constantIntToForgetUnit S Λ)).comp
        (α.mapExactFunctor (forgetModSheaf S Λ)) (zero_add q) := by
  exact AddEquiv.ofBijective_apply (forgetModuleExtHom S Λ F q) _ α

/-- Naturality of `forgetModuleExtAddEquiv` in the coefficient sheaf $F$. -/
lemma forgetModuleExtAddEquiv_comp_mk₀ (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G) (q : ℕ)
    (α : Ext (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) F q) :
    forgetModuleExtAddEquiv S Λ G q (α.comp (Ext.mk₀ φ) (add_zero q)) =
      Sheaf.H.map ((forgetModSheaf S Λ).map φ) q (forgetModuleExtAddEquiv S Λ F q α) := by
  rw [forgetModuleExtAddEquiv_apply, forgetModuleExtAddEquiv_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero]; rfl

/-- Canonical isomorphism commuting small étale pushforward with forgetting module structure. -/
@[expose] def forgetModSheafPushforwardIso {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] :
    f.smallEtalePushforward (ModuleCat.{u} Λ) ⋙ forgetModSheaf Y Λ ≅
      forgetModSheaf X Λ ⋙ f.smallEtalePushforward AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun _ ↦ ObjectProperty.isoMk _ (Iso.refl _)) (fun _ ↦ by ext; rfl)

private def smallEtalePullbackForgetHom {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ] :
    forgetModSheaf Y Λ ⋙ f.smallEtalePullback AddCommGrpCat.{u} ⟶
      f.smallEtalePullback (ModuleCat.{u} Λ) ⋙ forgetModSheaf X Λ where
  app F :=
    ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv ((forgetModSheaf Y Λ).obj F)
      ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F))).symm
        ((forgetModSheaf Y Λ).map ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F) ≫
          (forgetModSheafPushforwardIso f Λ).hom.app _)
  naturality {F G} g := by
    let adjAb := f.smallEtaleAdjunction AddCommGrpCat.{u}
    let adjMod := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
    let ePF := forgetModSheafPushforwardIso f Λ
    apply (adjAb.homEquiv ((forgetModSheaf Y Λ).obj F)
      ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj G))).injective
    change adjAb.homEquiv _ _ ((f.smallEtalePullback AddCommGrpCat.{u}).map
        ((forgetModSheaf Y Λ).map g) ≫ (adjAb.homEquiv _ _).symm
          ((forgetModSheaf Y Λ).map (adjMod.unit.app G) ≫ ePF.hom.app _)) =
      adjAb.homEquiv _ _ ((adjAb.homEquiv _ _).symm
        ((forgetModSheaf Y Λ).map (adjMod.unit.app F) ≫ ePF.hom.app _) ≫
        (forgetModSheaf X Λ).map ((f.smallEtalePullback (ModuleCat.{u} Λ)).map g))
    have hn := ePF.hom.naturality ((f.smallEtalePullback (ModuleCat.{u} Λ)).map g)
    have hnu := adjMod.unit.naturality g
    dsimp only [Functor.comp_map, Functor.id_map] at hn hnu
    rw [← adjAb.homEquiv_naturality_left_symm, ← adjAb.homEquiv_naturality_right_symm,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, ← hn,
      ← Category.assoc, ← Category.assoc, ← (forgetModSheaf Y Λ).map_comp,
      ← (forgetModSheaf Y Λ).map_comp, hnu]

private lemma constantIntToForgetUnit_eval (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (U : S.Etaleᵒᵖ) (z : ULift.{u} ℤ) :
    let _ : (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    (((sheafificationAdjunction S.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _)
      (constantIntToForgetUnit S Λ)).app U z =
    (Functor.LaxMonoidal.ε (sheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).app U
      (z.down : Λ) := by
  dsimp only [constantIntToForgetUnit]
  rw [Equiv.apply_symm_apply]
  simp only [Adjunction.rightAdjointLaxMonoidal_ε, Adjunction.homEquiv_unit]; rfl

private lemma forgetModuleExtAddEquiv_smallEtalePullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] {F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)}
    {G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)}
    (φ : (f.smallEtalePullback (ModuleCat.{u} Λ)).obj F ⟶ G) (r : ℕ)
    (γ : ((forgetModSheaf Y Λ).obj F).H r) :
    let pb := f.smallEtalePullback (ModuleCat.{u} Λ)
    let pfHom : (forgetModSheaf Y Λ).obj F ⟶
        (f.smallEtalePushforward AddCommGrpCat.{u}).obj ((forgetModSheaf X Λ).obj G) :=
      (forgetModSheaf Y Λ).map ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv F G φ) ≫
        (forgetModSheafPushforwardIso f Λ).hom.app G
    (forgetModuleExtAddEquiv X Λ G r).symm
      (f.smallEtaleLerayEdge ((forgetModSheaf X Λ).obj G) r (Sheaf.H.map pfHom r γ)) =
    (Ext.mk₀ (Functor.Monoidal.εIso pb).hom).comp
      ((((forgetModuleExtAddEquiv Y Λ F r).symm γ).mapExactFunctor pb).comp
        (Ext.mk₀ φ) (add_zero r)) (zero_add r) := by
  let pb := f.smallEtalePullback (ModuleCat.{u} Λ)
  let pbAb := f.smallEtalePullback AddCommGrpCat.{u}
  let adjAb := f.smallEtaleAdjunction AddCommGrpCat.{u}
  let adjMod := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let ePF := forgetModSheafPushforwardIso f Λ; let τ := smallEtalePullbackForgetHom f Λ
  let pfHom : (forgetModSheaf Y Λ).obj F ⟶
      (f.smallEtalePushforward AddCommGrpCat.{u}).obj ((forgetModSheaf X Λ).obj G) :=
    (forgetModSheaf Y Λ).map (adjMod.homEquiv F G φ) ≫ ePF.hom.app G
  have htri : pbAb.map pfHom ≫ adjAb.counit.app ((forgetModSheaf X Λ).obj G) =
      τ.app F ≫ (forgetModSheaf X Λ).map φ := by
    apply (adjAb.homEquiv ((forgetModSheaf Y Λ).obj F) ((forgetModSheaf X Λ).obj G)).injective
    change adjAb.homEquiv _ _ (pbAb.map pfHom ≫ adjAb.counit.app ((forgetModSheaf X Λ).obj G)) =
      adjAb.homEquiv _ _ ((adjAb.homEquiv _ _).symm
        ((forgetModSheaf Y Λ).map (adjMod.unit.app F) ≫ ePF.hom.app _) ≫
        (forgetModSheaf X Λ).map φ)
    have hnu := adjAb.unit.naturality pfHom; dsimp only [Functor.comp_map, Functor.id_map] at hnu
    have hnpf := ePF.hom.naturality φ; dsimp only [Functor.comp_map] at hnpf
    rw [adjAb.homEquiv_unit, Functor.map_comp, ← reassoc_of% hnu, adjAb.right_triangle_components,
      Category.comp_id, ← adjAb.homEquiv_naturality_right_symm, Equiv.apply_symm_apply,
      Category.assoc, ← hnpf]
    dsimp only [pfHom]
    rw [← Category.assoc, ← (forgetModSheaf Y Λ).map_comp, adjMod.homEquiv_unit]
  have hunit : f.smallEtaleConstantSheafComparison ≫ pbAb.map (constantIntToForgetUnit Y Λ) ≫
      τ.app (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))) =
      constantIntToForgetUnit X Λ ≫ (forgetModSheaf X Λ).map (Functor.Monoidal.εIso pb).hom := by
    have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
      f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
    let isof := f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology (.of (ULift ℤ))
    have hisof : isof.hom = f.smallEtaleBaseChange.sheafPullbackConstantSheafHom AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology (.of (ULift ℤ)) :=
      f.smallEtaleBaseChange.sheafPullbackConstantSheafIso_hom AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology (.of (ULift ℤ))
    change isof.inv ≫ (pbAb.map (constantIntToForgetUnit Y Λ) ≫ τ.app (𝟙_ _)) = _
    rw [← cancel_epi isof.hom, Iso.hom_inv_id_assoc, hisof]
    let adjC := (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).comp
      (f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology)
    apply (adjC.homEquiv _ _).injective
    rw [f.smallEtaleBaseChange.homEquiv_sheafPullbackConstantSheafHom_comp]; ext U z
    let _ : (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    let _ : (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    have hL : ((adjC.homEquiv _ _)
        (pbAb.map (constantIntToForgetUnit Y Λ) ≫ τ.app (𝟙_ _))).app U z =
        ((Functor.LaxMonoidal.ε (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) ≫
          (adjMod.unit.app (𝟙_ _)).hom).app U) (z.down : Λ) := by
      dsimp only [adjC]
      rw [Adjunction.comp_homEquiv, Equiv.trans_apply]
      let adj2 := f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology
      let g2 : (forgetModSheaf Y Λ).obj (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))) ⟶
          (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
            Y.smallEtaleTopology X.smallEtaleTopology).obj
              ((pb ⋙ forgetModSheaf X Λ).obj (𝟙_ _)) :=
        (forgetModSheaf Y Λ).map (adjMod.unit.app (𝟙_ _)) ≫ ePF.hom.app _
      have h1 : adj2.homEquiv _ ((pb ⋙ forgetModSheaf X Λ).obj (𝟙_ _))
            (pbAb.map (constantIntToForgetUnit Y Λ) ≫ τ.app (𝟙_ _)) =
          constantIntToForgetUnit Y Λ ≫ g2 := by
        have hτ : τ.app (𝟙_ _) = (adj2.homEquiv ((forgetModSheaf Y Λ).obj (𝟙_ _))
            ((pb ⋙ forgetModSheaf X Λ).obj (𝟙_ _))).symm g2 := by
          dsimp only [τ, smallEtalePullbackForgetHom, g2, adj2]
          rw [f.smallEtaleAdjunction_def AddCommGrpCat.{u}]; rfl
        rw [hτ]
        change adj2.homEquiv _ _ ((f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{u}
            Y.smallEtaleTopology X.smallEtaleTopology).map (constantIntToForgetUnit Y Λ) ≫
            (adj2.homEquiv _ _).symm g2) = _
        rw [← adj2.homEquiv_naturality_left_symm, Equiv.apply_symm_apply]
      rw [h1, Adjunction.homEquiv_naturality_right]
      change ((adjMod.unit.app (𝟙_ _)).hom.app U)
        ((((sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _)
          (constantIntToForgetUnit Y Λ)).app U z) = _
      rw [constantIntToForgetUnit_eval]; rfl
    have hR : (Functor.whiskerLeft f.smallEtaleBaseChange.op
        (((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _)
          (constantIntToForgetUnit X Λ ≫
            (forgetModSheaf X Λ).map (Functor.Monoidal.εIso pb).hom))).app U z =
        ((Functor.LaxMonoidal.ε (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ≫
          (Functor.Monoidal.εIso pb).hom.hom).app (op (f.smallEtaleBaseChange.obj U.unop)))
          (z.down : Λ) := by
      rw [Functor.whiskerLeft_app, Adjunction.homEquiv_naturality_right]
      change ((Functor.Monoidal.εIso pb).hom.hom.app (op (f.smallEtaleBaseChange.obj U.unop)))
        ((((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _)
          (constantIntToForgetUnit X Λ)).app (op (f.smallEtaleBaseChange.obj U.unop)) z) = _
      rw [constantIntToForgetUnit_eval]; rfl
    have hε_eq : (adjMod.unit.app (𝟙_ _)).hom ≫
        ((f.smallEtalePushforward (ModuleCat.{u} Λ)).map (Functor.Monoidal.εIso pb).inv).hom =
        (Functor.LaxMonoidal.ε (f.smallEtalePushforward (ModuleCat.{u} Λ))).hom := by
      change (adjMod.unit.app (𝟙_ _) ≫
        (f.smallEtalePushforward (ModuleCat.{u} Λ)).map (Functor.Monoidal.εIso pb).inv).hom = _
      congr 1
      have hη : (Functor.Monoidal.εIso pb).inv = Functor.OplaxMonoidal.η pb := rfl
      rw [hη, ← adjMod.homEquiv_unit (𝟙_ _) (𝟙_ _) (Functor.OplaxMonoidal.η pb),
        adjMod.leftAdjointOplaxMonoidal_η, Equiv.apply_symm_apply]
    have hε_unit : Functor.LaxMonoidal.ε (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) ≫
        (adjMod.unit.app (𝟙_ _)).hom =
        Functor.whiskerLeft f.smallEtaleBaseChange.op
          (Functor.LaxMonoidal.ε (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ≫
            (Functor.Monoidal.εIso pb).hom.hom) := by
      refine NatTrans.ext (funext fun V ↦ ModuleCat.hom_ext <| LinearMap.ext fun c ↦ ?_)
      let x := (Functor.LaxMonoidal.ε (sheafToPresheaf Y.smallEtaleTopology
        (ModuleCat.{u} Λ))).app V c
      have h1 : ((Functor.LaxMonoidal.ε (f.smallEtalePushforward (ModuleCat.{u} Λ))).hom.app V) x =
          (Functor.LaxMonoidal.ε (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).app
            (op (f.smallEtaleBaseChange.obj V.unop)) c :=
        ConcreteCategory.congr_hom (ε_sheafToPresheaf_comp_pushforward f Λ V.unop) c
      have h3 := congrArg (((Functor.Monoidal.εIso pb).hom).hom.app
        (op (f.smallEtaleBaseChange.obj V.unop))) ((congrArg (fun σ ↦ σ.app V x) hε_eq).trans h1)
      have hi : (Functor.Monoidal.εIso pb).inv.hom ≫ (Functor.Monoidal.εIso pb).hom.hom = 𝟙 _ := by
        change ((Functor.Monoidal.εIso pb).inv ≫ (Functor.Monoidal.εIso pb).hom).hom = _
        rw [Iso.inv_hom_id]; rfl
      let y : (pb.obj (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))).obj.obj
          (op (f.smallEtaleBaseChange.obj V.unop)) := ((adjMod.unit.app (𝟙_ _)).hom.app V) x
      have hcancel : (((Functor.Monoidal.εIso pb).hom).hom.app
          (op (f.smallEtaleBaseChange.obj V.unop)))
          ((((Functor.Monoidal.εIso pb).inv).hom.app (op (f.smallEtaleBaseChange.obj V.unop))) y) =
          y := by
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hi]; rfl
      exact hcancel.symm.trans h3
    exact (hL.trans (ConcreteCategory.congr_hom (congrArg (fun σ ↦ σ.app U) hε_unit)
      (z.down : Λ))).trans hR.symm
  apply (forgetModuleExtAddEquiv X Λ G r).injective; rw [AddEquiv.apply_symm_apply]
  let α := (forgetModuleExtAddEquiv Y Λ F r).symm γ
  have hγ : γ = (Ext.mk₀ (constantIntToForgetUnit Y Λ)).comp
      (α.mapExactFunctor (forgetModSheaf Y Λ)) (zero_add r) :=
    ((forgetModuleExtAddEquiv Y Λ F r).apply_symm_apply γ).symm.trans
      (forgetModuleExtAddEquiv_apply Y Λ F r α)
  rw [Scheme.Hom.smallEtaleLerayEdge_apply, Scheme.Hom.smallEtaleCohomologyPullback_naturality,
    ← Sheaf.H.map_comp_apply, htri, Scheme.Hom.smallEtaleCohomologyPullback_apply,
    forgetModuleExtAddEquiv_apply]
  conv_lhs => rw [hγ]
  change (((Ext.mk₀ f.smallEtaleConstantSheafComparison).comp
      (((Ext.mk₀ (constantIntToForgetUnit Y Λ)).comp
        (α.mapExactFunctor (forgetModSheaf Y Λ)) (zero_add r)).mapExactFunctor pbAb)
      (zero_add r)).comp (Ext.mk₀ (τ.app F ≫ (forgetModSheaf X Λ).map φ)) (add_zero r)) =
    (Ext.mk₀ (constantIntToForgetUnit X Λ)).comp
      ((((Ext.mk₀ (Functor.Monoidal.εIso pb).hom).comp
        ((α.mapExactFunctor pb).comp (Ext.mk₀ φ) (add_zero r)) (zero_add r))).mapExactFunctor
          (forgetModSheaf X Λ)) (zero_add r)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
  have hsplit : Ext.mk₀ (τ.app F ≫ (forgetModSheaf X Λ).map φ) =
      (Ext.mk₀ (τ.app F)).comp (Ext.mk₀ ((forgetModSheaf X Λ).map φ)) (zero_add 0) :=
    (Ext.mk₀_comp_mk₀ _ _).symm
  rw [hsplit, ← Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc_of_third_deg_zero]
  congr 1
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp α τ
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hnat
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, hnat,
    ← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    Category.assoc, hunit]
end ExtComparison

/-! ### 2. Genuine Cup Product on $H^*_{\mathrm{ét}}(S, \mu_n^{\otimes \bullet})$ -/

section EtaleCupProduct

/-- Pushforward comparison $\mu_n^{\otimes i} \to f_* \mu_n^{\otimes i}$ as abelian étale sheaves
for every $i \in \mathbb{Z}$. -/
@[expose] def smallEtaleTateTwistPushforwardHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) :
    smallEtaleTateTwist Y n i ⟶
      (f.smallEtalePushforward AddCommGrpCat.{u}).obj (smallEtaleTateTwist X n i) :=
  (forgetModSheaf Y (ZModLift n)).map
      ((f.smallEtaleAdjunction (ModuleCat.{u} (ZModLift n))).homEquiv _ _
        (smallEtaleTateTwistModPullbackIso f n hnY i).hom) ≫
    (forgetModSheafPushforwardIso f (ZModLift n)).hom.app (smallEtaleTateTwistMod X n i)

/-- Pullback on étale cohomology $f^* : H^q_{\mathrm{ét}}(Y, \mu_n^{\otimes i}) \to
H^q_{\mathrm{ét}}(X, \mu_n^{\otimes i})$ for all $i \in \mathbb{Z}$ and $q \in \mathbb{N}$. -/
@[expose] def smallEtaleTateTwistCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) (q : ℕ) :
    (smallEtaleTateTwist Y n i).H q →+ (smallEtaleTateTwist X n i).H q :=
  (f.smallEtaleLerayEdge (smallEtaleTateTwist X n i) q).comp
    (Sheaf.H.map (smallEtaleTateTwistPushforwardHom f n hnY i) q)

/-- Compatibility of `forgetModuleExtAddEquiv` with Tate-twist cohomology pullback along any
scheme morphism $f : X \to Y$. -/
lemma forgetModuleExtAddEquiv_smallEtaleTateTwistPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (n : ℕ) [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) (r : ℕ)
    (γ : (smallEtaleTateTwist Y n i).H r) :
    let pb := f.smallEtalePullback (ModuleCat.{u} (ZModLift n))
    (forgetModuleExtAddEquiv X (ZModLift n) (smallEtaleTateTwistMod X n i) r).symm
      (smallEtaleTateTwistCohomologyPullback f n hnY i r γ) =
    (Ext.mk₀ (Functor.Monoidal.εIso pb).hom).comp
      ((((forgetModuleExtAddEquiv Y (ZModLift n) (smallEtaleTateTwistMod Y n i) r).symm
        γ).mapExactFunctor pb).comp
        (Ext.mk₀ (smallEtaleTateTwistModPullbackIso f n hnY i).hom) (add_zero r)) (zero_add r) :=
  forgetModuleExtAddEquiv_smallEtalePullback f (ZModLift n)
    (smallEtaleTateTwistModPullbackIso f n hnY i).hom r γ

private lemma sheafTensorPowerAddIso_zero_left {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) : ∀ k : ℕ,
    (sheafTensorPowerAddIso F 0 k).hom =
      (λ_ (sheafTensorPower F k)).hom ≫ eqToHom (by rw [Nat.zero_add])
  | 0 => by
      rw [sheafTensorPowerAddIso_zero]
      change (ρ_ (𝟙_ _)).hom = (λ_ (𝟙_ _)).hom ≫ eqToHom rfl
      rw [eqToHom_refl, Category.comp_id]; exact unitors_equal.symm
  | k + 1 => by
      have ih := sheafTensorPowerAddIso_zero_left F k
      have hw : ∀ {a b : ℕ} (hab : a = b),
          eqToHom (congrArg (sheafTensorPower F) hab) ▷ F =
            eqToHom (congrArg (fun m ↦ sheafTensorPower F m ⊗ F) hab) := by
        rintro a _ rfl; simp
      let g₁ : 𝟙_ _ ⊗ sheafTensorPower F k ⟶ sheafTensorPower F (0 + k) :=
        (sheafTensorPowerAddIso F 0 k).hom
      have ih' : g₁ = (λ_ (sheafTensorPower F k)).hom ≫
          eqToHom (congrArg (sheafTensorPower F) (Nat.zero_add k).symm) := ih
      change (α_ (𝟙_ _) (sheafTensorPower F k) F).inv ≫ (g₁ ▷ F) =
        (λ_ (sheafTensorPower F k ⊗ F)).hom ≫
          eqToHom (congrArg (fun m ↦ sheafTensorPower F m ⊗ F) (Nat.zero_add k).symm)
      rw [ih', MonoidalCategory.comp_whiskerRight, ← Category.assoc, ← leftUnitor_tensor_hom]
      exact congrArg ((λ_ (sheafTensorPower F k ⊗ F)).hom ≫ ·) (hw (Nat.zero_add k).symm)

private lemma eqToHom_comp_totientCancel_zero {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) {k m q : ℕ} (hq : q = 0)
    (hm : m = k + q * Nat.totient n) :
    eqToHom (congrArg (sheafTensorPower (smallEtaleMuMod S n)) hm) ≫
      (sheafTensorPowerTotientCancel S n hn k q).hom =
    eqToHom (congrArg (sheafTensorPower (smallEtaleMuMod S n)) (by simpa [hq] using hm)) := by
  subst hq; rw [sheafTensorPowerTotientCancel_zero]; simp

/-- Left unitality of `smallEtaleTateTwistModAddIso`. -/
lemma smallEtaleTateTwistModAddIso_zero_left {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (j : ℤ) :
    (smallEtaleTateTwistModAddIso S n hn 0 j).hom =
      (λ_ (smallEtaleTateTwistMod S n j)).hom ≫ eqToHom (by rw [zero_add]) := by
  let k := tateTwistExponent n j
  have h1 := sheafTensorPowerAddIso_zero_left (smallEtaleMuMod S n) k
  have h2 := eqToHom_comp_totientCancel_zero n hn (tateTwistQuotient_zero_left j)
    (tateTwistExponent_add n 0 j)
  change (sheafTensorPowerAddIso (smallEtaleMuMod S n) 0 k).hom ≫
      eqToHom (congrArg (sheafTensorPower (smallEtaleMuMod S n)) (tateTwistExponent_add n 0 j)) ≫
      (sheafTensorPowerTotientCancel S n hn (tateTwistExponent n (0 + j))
        (tateTwistQuotient 0 j)).hom =
    (λ_ (sheafTensorPower (smallEtaleMuMod S n) k)).hom ≫ eqToHom (by rw [zero_add])
  exact (congrArg (· ≫ _) h1).trans ((Category.assoc _ _ _).trans
    (congrArg ((λ_ (sheafTensorPower (smallEtaleMuMod S n) k)).hom ≫ ·)
      ((congrArg (_ ≫ ·) h2).trans (eqToHom_trans _ _))))

/-- Right unitality of `smallEtaleTateTwistModAddIso`. -/
lemma smallEtaleTateTwistModAddIso_zero_right {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) :
    (smallEtaleTateTwistModAddIso S n hn i 0).hom =
      (ρ_ (smallEtaleTateTwistMod S n i)).hom ≫ eqToHom (by rw [add_zero]) := by
  have hq : tateTwistQuotient i 0 = 0 := tateTwistQuotient_zero_right i
  let k := tateTwistExponent n i
  change (ρ_ (sheafTensorPower (smallEtaleMuMod S n) k)).hom ≫
      eqToHom (congrArg (sheafTensorPower (smallEtaleMuMod S n)) (tateTwistExponent_add n i 0)) ≫
      (sheafTensorPowerTotientCancel S n hn (tateTwistExponent n (i + 0))
        (tateTwistQuotient i 0)).hom =
    (ρ_ (sheafTensorPower (smallEtaleMuMod S n) k)).hom ≫ eqToHom (by rw [add_zero])
  exact congrArg ((ρ_ (sheafTensorPower (smallEtaleMuMod S n) k)).hom ≫ ·)
    (eqToHom_comp_totientCancel_zero n hn hq (tateTwistExponent_add n i 0))

private lemma additive_tensorLeft_tateTwist (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) :
    (tensorLeft (smallEtaleTateTwistMod S n i)).Additive :=
  let _ := preservesFiniteLimits_tensorLeft_tateTwist S n hn i
  additive_of_preservesFiniteLimits (tensorLeft (smallEtaleTateTwistMod S n i))

private def transportExtCup {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {U M N P : C} {H1 H2 H3 : Type*} [AddCommGroup H1] [AddCommGroup H2] [AddCommGroup H3]
    (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (ρinv : M ⟶ T.obj U) (addHom : T.obj N ⟶ P) (p q : ℕ)
    (eI : Ext.{u} U M p ≃+ H1) (eJ : Ext.{u} U N q ≃+ H2) (eIJ : Ext.{u} U P (p + q) ≃+ H3) :
    H1 →+ H2 →+ H3 :=
  let rhsHom : H2 →+ Ext.{u} M P q :=
    ((Ext.mk₀ addHom).postcomp M (add_zero q)).comp <|
      ((Ext.mk₀ ρinv).precomp (T.obj N) (zero_add q)).comp <|
        (T.mapExtAddHom U N q).comp eJ.symm.toAddMonoidHom
  { toFun := fun a ↦ eIJ.toAddMonoidHom.comp (((eI.symm a).precomp P rfl).comp rhsHom)
    map_zero' := by ext b; simp
    map_add' := fun a₁ a₂ ↦ by ext b; simp }

private lemma transportExtCup_apply {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {U M N P : C} {H1 H2 H3 : Type*} [AddCommGroup H1] [AddCommGroup H2] [AddCommGroup H3]
    (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (ρinv : M ⟶ T.obj U) (addHom : T.obj N ⟶ P) (p q : ℕ)
    (eI : Ext.{u} U M p ≃+ H1) (eJ : Ext.{u} U N q ≃+ H2) (eIJ : Ext.{u} U P (p + q) ≃+ H3)
    (α : H1) (β : H2) :
    eIJ.symm (transportExtCup T ρinv addHom p q eI eJ eIJ α β) =
      (eI.symm α).comp (((Ext.mk₀ ρinv).comp ((eJ.symm β).mapExactFunctor T) (zero_add q)).comp
        (Ext.mk₀ addHom) (add_zero q)) rfl :=
  AddEquiv.symm_apply_apply _ _

private lemma transportExtCup_pullback {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D]
    (pb : C ⥤ D) [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    {U_Y M_iY M_jY M_ijY : C} {U_X M_iX M_jX M_ijX : D} {H1Y H2Y H3Y H1X H2X H3X : Type*}
    [AddCommGroup H1Y] [AddCommGroup H2Y] [AddCommGroup H3Y]
    [AddCommGroup H1X] [AddCommGroup H2X] [AddCommGroup H3X]
    (T_Y : C ⥤ C) [T_Y.Additive] [PreservesFiniteLimits T_Y] [PreservesFiniteColimits T_Y]
    (T_X : D ⥤ D) [T_X.Additive] [PreservesFiniteLimits T_X] [PreservesFiniteColimits T_X]
    (ρY : M_iY ⟶ T_Y.obj U_Y) (addY : T_Y.obj M_jY ⟶ M_ijY)
    (ρX : M_iX ⟶ T_X.obj U_X) (addX : T_X.obj M_jX ⟶ M_ijX)
    (ε : U_X ⟶ pb.obj U_Y) (φ_i : pb.obj M_iY ⟶ M_iX) (φ_j : pb.obj M_jY ⟶ M_jX)
    (φ_ij : pb.obj M_ijY ⟶ M_ijX) (σ : T_Y ⋙ pb ⟶ pb ⋙ T_X)
    (hadd : pb.map addY ≫ φ_ij = σ.app M_jY ≫ (T_X.map φ_j ≫ addX))
    (hru : pb.map ρY ≫ σ.app U_Y = φ_i ≫ ρX ≫ T_X.map ε) {p q : ℕ}
    (eIY : Ext.{u} U_Y M_iY p ≃+ H1Y) (eJY : Ext.{u} U_Y M_jY q ≃+ H2Y)
    (eIJY : Ext.{u} U_Y M_ijY (p + q) ≃+ H3Y) (eIX : Ext.{u} U_X M_iX p ≃+ H1X)
    (eJX : Ext.{u} U_X M_jX q ≃+ H2X) (eIJX : Ext.{u} U_X M_ijX (p + q) ≃+ H3X)
    (pbI : H1Y → H1X) (pbJ : H2Y → H2X) (pbIJ : H3Y → H3X)
    (hpbI : ∀ x, eIX.symm (pbI x) =
      (Ext.mk₀ ε).comp (((eIY.symm x).mapExactFunctor pb).comp (Ext.mk₀ φ_i) (add_zero p))
        (zero_add p))
    (hpbJ : ∀ y, eJX.symm (pbJ y) =
      (Ext.mk₀ ε).comp (((eJY.symm y).mapExactFunctor pb).comp (Ext.mk₀ φ_j) (add_zero q))
        (zero_add q))
    (hpbIJ : ∀ z, eIJX.symm (pbIJ z) =
      (Ext.mk₀ ε).comp (((eIJY.symm z).mapExactFunctor pb).comp (Ext.mk₀ φ_ij) (add_zero (p + q)))
        (zero_add (p + q))) (α : H1Y) (β : H2Y) :
    pbIJ (transportExtCup T_Y ρY addY p q eIY eJY eIJY α β) =
      transportExtCup T_X ρX addX p q eIX eJX eIJX (pbI α) (pbJ β) := by
  let a := eIY.symm α; let b := eJY.symm β
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp b σ
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hnat
  apply eIJX.symm.injective; rw [hpbIJ]
  change (Ext.mk₀ ε).comp
      (((eIJY.symm (eIJY (a.comp (((Ext.mk₀ ρY).comp (b.mapExactFunctor T_Y) (zero_add q)).comp
        (Ext.mk₀ addY) (add_zero q)) rfl))).mapExactFunctor pb).comp
        (Ext.mk₀ φ_ij) (add_zero (p + q))) (zero_add (p + q)) =
    eIJX.symm (eIJX ((eIX.symm (pbI α)).comp (((Ext.mk₀ ρX).comp
      ((eJX.symm (pbJ β)).mapExactFunctor T_X) (zero_add q)).comp (Ext.mk₀ addX) (add_zero q)) rfl))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, hpbI, hpbJ]
  have hMid : (((Ext.mk₀ (pb.map ρY)).comp ((b.mapExactFunctor T_Y).mapExactFunctor pb)
        (zero_add q)).comp (Ext.mk₀ (pb.map addY)) (add_zero q)).comp (Ext.mk₀ φ_ij) (add_zero q) =
      (Ext.mk₀ φ_i).comp (((Ext.mk₀ ρX).comp ((((Ext.mk₀ ε).comp ((b.mapExactFunctor pb).comp
        (Ext.mk₀ φ_j) (add_zero q)) (zero_add q)).mapExactFunctor T_X)) (zero_add q)).comp
        (Ext.mk₀ addX) (add_zero q)) (zero_add q) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hadd, ← Ext.mk₀_comp_mk₀ (σ.app M_jY),
      ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (σ.app M_jY)),
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (pb.map ρY)), hnat,
      ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (pb.map ρY)), Ext.mk₀_comp_mk₀, hru,
      ← Ext.mk₀_comp_mk₀ φ_i, ← Ext.mk₀_comp_mk₀ ρX,
      Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ φ_i),
      Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ ρX),
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ φ_i), Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ ρX),
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (T_X.map ε)),
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ ρX),
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (T_X.map ε)),
      Ext.comp_assoc_of_third_deg_zero ((b.mapExactFunctor pb).mapExactFunctor T_X),
      Ext.mk₀_comp_mk₀]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero (a.mapExactFunctor pb) _ (Ext.mk₀ φ_ij), hMid,
    ← Ext.comp_assoc_of_second_deg_zero (a.mapExactFunctor pb) (Ext.mk₀ φ_i),
    ← Ext.comp_assoc (Ext.mk₀ ε) ((a.mapExactFunctor pb).comp (Ext.mk₀ φ_i) (add_zero p)) _
      (zero_add p) rfl (by omega)]

/-- **Genuine étale cup product** on Tate-twisted cohomology
$H^p_{\mathrm{ét}}(S, \mu_n^{\otimes i}) \times H^q_{\mathrm{ét}}(S, \mu_n^{\otimes j}) \to
H^{p+q}_{\mathrm{ét}}(S, \mu_n^{\otimes (i + j)})$ via `Ext` composition and exact twisting. -/
def etaleTateCup (S : Scheme.{u}) (n : ℕ) [NeZero n] (hn : IsUnit (n : Γ(S, ⊤)))
    (i j : ℤ) (p q : ℕ) :
    (smallEtaleTateTwist S n i).H p →+
      (smallEtaleTateTwist S n j).H q →+
        (smallEtaleTateTwist S n (i + j)).H (p + q) :=
  let _ := preservesFiniteLimits_tensorLeft_tateTwist S n hn i
  let _ := preservesFiniteColimits_tensorLeft_tateTwist S n hn i
  let _ := additive_tensorLeft_tateTwist S n hn i
  transportExtCup (tensorLeft (smallEtaleTateTwistMod S n i))
    (ρ_ (smallEtaleTateTwistMod S n i)).inv (smallEtaleTateTwistModAddIso S n hn i j).hom p q
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n i) p)
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n j) q)
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n (i + j)) (p + q))

/-- Explicit `Ext`-level characterization of `etaleTateCup` via Yoneda composition and exact
twisting by $\mu_n^{\otimes i}$. -/
theorem etaleTateCup_eq (S : Scheme.{u}) (n : ℕ) [NeZero n] (hn : IsUnit (n : Γ(S, ⊤)))
    (i j : ℤ) (p q : ℕ) (α : (smallEtaleTateTwist S n i).H p)
    (β : (smallEtaleTateTwist S n j).H q) :
    let _ := preservesFiniteLimits_tensorLeft_tateTwist S n hn i
    let _ := preservesFiniteColimits_tensorLeft_tateTwist S n hn i
    let _ : (tensorLeft (smallEtaleTateTwistMod S n i)).Additive :=
      preservesFiniteLimits_le_additiveFunctor _ _ _
        ((ObjectProperty.preservesFiniteLimits_iff _).mpr inferInstance)
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n (i + j)) (p + q)).symm
        (etaleTateCup S n hn i j p q α β) =
      ((forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n i) p).symm α).comp
        (((Ext.mk₀ (ρ_ (smallEtaleTateTwistMod S n i)).inv).comp
          (((forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n j) q).symm
            β).mapExactFunctor (tensorLeft (smallEtaleTateTwistMod S n i)))
          (zero_add q)).comp
          (Ext.mk₀ (smallEtaleTateTwistModAddIso S n hn i j).hom) (add_zero q)) rfl := by
  intro _ _ _
  exact transportExtCup_apply (tensorLeft (smallEtaleTateTwistMod S n i))
    (ρ_ (smallEtaleTateTwistMod S n i)).inv (smallEtaleTateTwistModAddIso S n hn i j).hom p q
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n i) p)
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n j) q)
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n (i + j)) (p + q)) α β

private lemma transportExtCup_one_left {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {U M N P : C} {H0 HN HPN : Type*} [AddCommGroup H0] [AddCommGroup HN] [AddCommGroup HPN]
    (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (eNat : T ≅ 𝟭 C) (u₀ : U ⟶ M) (ρinv : M ⟶ T.obj U) (addHom : T.obj N ⟶ P) (φ : P ⟶ N)
    (hρ : u₀ ≫ ρinv = eNat.inv.app U) (hadd : addHom ≫ φ = eNat.hom.app N) {q : ℕ}
    (e0 : Ext.{u} U M 0 ≃+ H0) (eN : Ext.{u} U N q ≃+ HN) (ePN : Ext.{u} U P (0 + q) ≃+ HPN)
    (mapφ : HPN → HN) (hmap : ∀ z : Ext.{u} U P (0 + q),
      mapφ (ePN z) = eN ((zero_add q) ▸ (z.comp (Ext.mk₀ φ) (add_zero (0 + q))))) (β : HN) :
    mapφ (transportExtCup T ρinv addHom 0 q e0 eN ePN (e0 (Ext.mk₀ u₀)) β) = β := by
  have hcore : ∀ {m : ℕ} (hm : 0 + q = m) (h0 : m = q) (x : Ext.{u} U N q),
      (h0 ▸ (((Ext.mk₀ u₀).comp (((Ext.mk₀ ρinv).comp (x.mapExactFunctor T) (zero_add q)).comp
          (Ext.mk₀ addHom) (add_zero q)) hm).comp (Ext.mk₀ φ) (add_zero m))) = x := by
    rintro m hm rfl x
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hadd,
      Ext.comp_assoc_of_third_deg_zero]
    have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp x eNat.hom
    rw [Ext.id_mapExactFunctor] at hnat
    rw [hnat, ← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀, hρ, Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app]
    dsimp only [Functor.id_obj]; rw [Ext.mk₀_id_comp]
  change mapφ (ePN (((e0.symm (e0 (Ext.mk₀ u₀))).comp (((Ext.mk₀ ρinv).comp
    ((eN.symm β).mapExactFunctor T) (zero_add q)).comp (Ext.mk₀ addHom) (add_zero q)) rfl))) = β
  rw [hmap, AddEquiv.symm_apply_apply, hcore rfl (zero_add q), AddEquiv.apply_symm_apply]

private lemma transportExtCup_one_right {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {U M N P : C} {HM H0 HPM : Type*} [AddCommGroup HM] [AddCommGroup H0] [AddCommGroup HPM]
    (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (u₀ : U ⟶ N) (ρinv : M ⟶ T.obj U) (addHom : T.obj N ⟶ P) (φ : P ⟶ M)
    (h : ρinv ≫ T.map u₀ ≫ addHom ≫ φ = 𝟙 M) {p : ℕ}
    (eM : Ext.{u} U M p ≃+ HM) (e0 : Ext.{u} U N 0 ≃+ H0) (ePM : Ext.{u} U P (p + 0) ≃+ HPM)
    (mapφ : HPM → HM) (hmap : ∀ z : Ext.{u} U P (p + 0),
      mapφ (ePM z) = eM (z.comp (Ext.mk₀ φ) (add_zero p))) (α : HM) :
    mapφ (transportExtCup T ρinv addHom p 0 eM e0 ePM α (e0 (Ext.mk₀ u₀))) = α := by
  change mapφ (ePM (((eM.symm α).comp (((Ext.mk₀ ρinv).comp
    ((e0.symm (e0 (Ext.mk₀ u₀))).mapExactFunctor T) (zero_add 0)).comp
      (Ext.mk₀ addHom) (add_zero 0)) (add_zero p)))) = α
  rw [hmap, AddEquiv.symm_apply_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc,
    Category.assoc, h, Ext.comp_mk₀_id, AddEquiv.apply_symm_apply]

private lemma extPullbackUnitCore {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D]
    (pb : C ⥤ D) [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    {U_Y : C} {U_X : D} (ε : U_X ≅ pb.obj U_Y) :
    (Ext.mk₀ ε.hom).comp (((Ext.mk₀ (𝟙 U_Y)).mapExactFunctor pb).comp (Ext.mk₀ ε.inv) (add_zero 0))
        (zero_add 0) = Ext.mk₀ (𝟙 U_X) := by
  rw [Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp,
    Ext.mk₀_comp_mk₀, Iso.hom_inv_id]

/-- Multiplicative unit $1 \in H^0_{\mathrm{ét}}(S, \mu_n^{\otimes 0})$. -/
@[expose] def etaleTateOne (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    (smallEtaleTateTwist S n 0).H 0 :=
  forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n 0) 0
    (Ext.mk₀ (𝟙 (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift n))))))

/-- Explicit `Ext`-level characterization of the multiplicative unit `etaleTateOne`. -/
lemma etaleTateOne_eq (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n 0) 0).symm
        (etaleTateOne S n) =
      Ext.mk₀ (𝟙 (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift n))))) :=
  AddEquiv.symm_apply_apply _ _

/-- Left unitality $1 \smile \beta = \beta$ of `etaleTateCup`. -/
@[simp] theorem etaleTateCup_one_left (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (j : ℤ) (q : ℕ) (β : (smallEtaleTateTwist S n j).H q) :
    (zero_add q) ▸ Sheaf.H.map (eqToHom (by rw [zero_add])) (0 + q)
      (etaleTateCup S n hn 0 j 0 q (etaleTateOne S n) β) = β := by
  let _ := preservesFiniteLimits_tensorLeft_tateTwist S n hn 0
  let _ := preservesFiniteColimits_tensorLeft_tateTwist S n hn 0
  let _ := additive_tensorLeft_tateTwist S n hn 0
  let φ : smallEtaleTateTwistMod S n (0 + j) ⟶ smallEtaleTateTwistMod S n j :=
    eqToHom (by rw [zero_add])
  have heq : (eqToHom (by rw [zero_add]) :
        smallEtaleTateTwist S n (0 + j) ⟶ smallEtaleTateTwist S n j) =
      (forgetModSheaf S (ZModLift n)).map φ :=
    (eqToHom_map (forgetModSheaf S (ZModLift n))
      (congrArg (smallEtaleTateTwistMod S n) (zero_add j))).symm
  let eNat : tensorLeft (smallEtaleTateTwistMod S n 0) ≅ 𝟭 _ :=
    NatIso.ofComponents (fun F ↦ λ_ F) (fun f ↦ leftUnitor_naturality f)
  have hρ : (𝟙 (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift n)))) :
        𝟙_ _ ⟶ smallEtaleTateTwistMod S n 0) ≫ (ρ_ (smallEtaleTateTwistMod S n 0)).inv =
      eNat.inv.app (𝟙_ _) := by
    change 𝟙 (𝟙_ _) ≫ (ρ_ (𝟙_ _)).inv = (λ_ (𝟙_ _)).inv
    rw [Category.id_comp, ← cancel_mono (λ_ (𝟙_ _)).hom, Iso.inv_hom_id, unitors_equal,
      Iso.inv_hom_id]
  have hadd : (smallEtaleTateTwistModAddIso S n hn 0 j).hom ≫ φ =
      eNat.hom.app (smallEtaleTateTwistMod S n j) :=
    (congrArg (· ≫ φ) (smallEtaleTateTwistModAddIso_zero_left n hn j)).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _)
  have hmap (z : Ext (𝟙_ _) (smallEtaleTateTwistMod S n (0 + j)) (0 + q)) :
      (zero_add q) ▸ Sheaf.H.map (eqToHom (by rw [zero_add]) :
          smallEtaleTateTwist S n (0 + j) ⟶ smallEtaleTateTwist S n j) (0 + q)
        (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n (0 + j)) (0 + q) z) =
      forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n j) q
        ((zero_add q) ▸ (z.comp (Ext.mk₀ φ) (add_zero (0 + q)))) := by
    have h1 : Sheaf.H.map (eqToHom (by rw [zero_add]) :
          smallEtaleTateTwist S n (0 + j) ⟶ smallEtaleTateTwist S n j) (0 + q)
        (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n (0 + j)) (0 + q) z) =
        (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n j) (0 + q)
          (z.comp (Ext.mk₀ φ) (add_zero (0 + q))) : (smallEtaleTateTwist S n j).H (0 + q)) := by
      rw [heq]; exact (forgetModuleExtAddEquiv_comp_mk₀ S (ZModLift n) φ (0 + q) z).symm
    have hdeg : ∀ {m : ℕ} (hm : m = q) (y : Ext (𝟙_ _) (smallEtaleTateTwistMod S n j) m),
        hm ▸ (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n j) m y :
            (smallEtaleTateTwist S n j).H m) =
          forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n j) q (hm ▸ y) := by
      rintro _ rfl y; rfl
    exact (congrArg ((zero_add q) ▸ ·) h1).trans (hdeg (zero_add q) _)
  exact transportExtCup_one_left (tensorLeft (smallEtaleTateTwistMod S n 0)) eNat (𝟙 (𝟙_ _))
    (ρ_ (smallEtaleTateTwistMod S n 0)).inv (smallEtaleTateTwistModAddIso S n hn 0 j).hom φ
    hρ hadd (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n 0) 0)
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n j) q)
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n (0 + j)) (0 + q))
    (fun y : (smallEtaleTateTwist S n (0 + j)).H (0 + q) ↦ (zero_add q) ▸
      Sheaf.H.map (eqToHom (by rw [zero_add]) : _ ⟶ smallEtaleTateTwist S n j) (0 + q) y) hmap β

/-- Right unitality $\alpha \smile 1 = \alpha$ of `etaleTateCup`. -/
@[simp] theorem etaleTateCup_one_right (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ) (p : ℕ) (α : (smallEtaleTateTwist S n i).H p) :
    Sheaf.H.map (eqToHom (by rw [add_zero])) p
      (etaleTateCup S n hn i 0 p 0 α (etaleTateOne S n)) = α := by
  let _ := preservesFiniteLimits_tensorLeft_tateTwist S n hn i
  let _ := preservesFiniteColimits_tensorLeft_tateTwist S n hn i
  let _ := additive_tensorLeft_tateTwist S n hn i
  let φ : smallEtaleTateTwistMod S n (i + 0) ⟶ smallEtaleTateTwistMod S n i :=
    eqToHom (by rw [add_zero])
  have heq : (eqToHom (by rw [add_zero]) :
        smallEtaleTateTwist S n (i + 0) ⟶ smallEtaleTateTwist S n i) =
      (forgetModSheaf S (ZModLift n)).map φ :=
    (eqToHom_map (forgetModSheaf S (ZModLift n))
      (congrArg (smallEtaleTateTwistMod S n) (add_zero i))).symm
  have hcomp : (ρ_ (smallEtaleTateTwistMod S n i)).inv ≫
      (tensorLeft (smallEtaleTateTwistMod S n i)).map (𝟙 (𝟙_ _) :
        𝟙_ _ ⟶ smallEtaleTateTwistMod S n 0) ≫
      (smallEtaleTateTwistModAddIso S n hn i 0).hom ≫ φ = 𝟙 _ := by
    have h1 : (tensorLeft (smallEtaleTateTwistMod S n i)).map (𝟙 (𝟙_ _) :
        𝟙_ _ ⟶ smallEtaleTateTwistMod S n 0) ≫ (smallEtaleTateTwistModAddIso S n hn i 0).hom =
        (smallEtaleTateTwistModAddIso S n hn i 0).hom :=
      (congrArg (· ≫ (smallEtaleTateTwistModAddIso S n hn i 0).hom)
        (CategoryTheory.Functor.map_id (tensorLeft (smallEtaleTateTwistMod S n i)) (𝟙_ _))).trans
        (Category.id_comp _)
    have h2 : (smallEtaleTateTwistModAddIso S n hn i 0).hom ≫ φ =
        (ρ_ (smallEtaleTateTwistMod S n i)).hom :=
      (congrArg (· ≫ φ) (smallEtaleTateTwistModAddIso_zero_right n hn i)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
            (Category.comp_id _)
    exact (congrArg ((ρ_ (smallEtaleTateTwistMod S n i)).inv ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) h1).trans h2))).trans (Iso.inv_hom_id _)
  have hmap (z : Ext (𝟙_ _) (smallEtaleTateTwistMod S n (i + 0)) (p + 0)) :
      Sheaf.H.map (eqToHom (by rw [add_zero]) :
          smallEtaleTateTwist S n (i + 0) ⟶ smallEtaleTateTwist S n i) p
        (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n (i + 0)) (p + 0) z) =
      forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n i) p
        (z.comp (Ext.mk₀ φ) (add_zero p)) := by
    rw [heq]; exact (forgetModuleExtAddEquiv_comp_mk₀ S (ZModLift n) φ p z).symm
  exact transportExtCup_one_right (tensorLeft (smallEtaleTateTwistMod S n i)) (𝟙 (𝟙_ _))
    (ρ_ (smallEtaleTateTwistMod S n i)).inv (smallEtaleTateTwistModAddIso S n hn i 0).hom φ
    hcomp (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n i) p)
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n 0) 0)
    (forgetModuleExtAddEquiv S (ZModLift n) (smallEtaleTateTwistMod S n (i + 0)) (p + 0))
    (fun y : (smallEtaleTateTwist S n (i + 0)).H (p + 0) ↦
      Sheaf.H.map (eqToHom (by rw [add_zero]) : _ ⟶ smallEtaleTateTwist S n i) p y) hmap α

/-- Pullback preserves the multiplicative unit $f^*(1) = 1$. -/
@[simp] theorem smallEtaleTateTwistCohomologyPullback_one_unit {X Y : Scheme.{u}} (f : X ⟶ Y)
    (n : ℕ) [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) :
    smallEtaleTateTwistCohomologyPullback f n hnY 0 0 (etaleTateOne Y n) = etaleTateOne X n := by
  let pb := f.smallEtalePullback (ModuleCat.{u} (ZModLift n))
  apply (forgetModuleExtAddEquiv X (ZModLift n) (smallEtaleTateTwistMod X n 0) 0).symm.injective
  rw [forgetModuleExtAddEquiv_smallEtaleTateTwistPullback,
    smallEtaleTateTwistModPullbackIso_zero_hom]
  dsimp only [etaleTateOne]; rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  exact extPullbackUnitCore pb (Functor.Monoidal.εIso pb)

/-- Pullback naturality $f^*(\alpha \smile \beta) = f^*\alpha \smile f^*\beta$ for every
morphism $f : X \to Y$. -/
theorem etaleTateCup_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (hnY : IsUnit (n : Γ(Y, ⊤))) (i j : ℤ) (p q : ℕ)
    (α : (smallEtaleTateTwist Y n i).H p) (β : (smallEtaleTateTwist Y n j).H q) :
    smallEtaleTateTwistCohomologyPullback f n hnY (i + j) (p + q)
        (etaleTateCup Y n hnY i j p q α β) =
      etaleTateCup X n (isUnit_natCast_of_hom f hnY) i j p q
        (smallEtaleTateTwistCohomologyPullback f n hnY i p α)
        (smallEtaleTateTwistCohomologyPullback f n hnY j q β) := by
  let hnX := isUnit_natCast_of_hom f hnY
  let _ := preservesFiniteLimits_tensorLeft_tateTwist Y n hnY i
  let _ := preservesFiniteColimits_tensorLeft_tateTwist Y n hnY i
  let _ := preservesFiniteLimits_tensorLeft_tateTwist X n hnX i
  let _ := preservesFiniteColimits_tensorLeft_tateTwist X n hnX i
  let _ := additive_tensorLeft_tateTwist Y n hnY i; let _ := additive_tensorLeft_tateTwist X n hnX i
  let pb := f.smallEtalePullback (ModuleCat.{u} (ZModLift n))
  let M_iY := smallEtaleTateTwistMod Y n i; let M_jY := smallEtaleTateTwistMod Y n j
  let M_iX := smallEtaleTateTwistMod X n i; let M_jX := smallEtaleTateTwistMod X n j
  let φ_i := (smallEtaleTateTwistModPullbackIso f n hnY i).hom
  let φ_j := (smallEtaleTateTwistModPullbackIso f n hnY j).hom
  let φ_ij := (smallEtaleTateTwistModPullbackIso f n hnY (i + j)).hom
  let σ : tensorLeft M_iY ⋙ pb ⟶ pb ⋙ tensorLeft M_iX :=
    { app := fun G ↦ (Functor.Monoidal.μIso pb M_iY G).inv ≫ (φ_i ▷ pb.obj G)
      naturality := fun {G₁ G₂} g ↦ by
        change pb.map (M_iY ◁ g) ≫ (Functor.Monoidal.μIso pb M_iY G₂).inv ≫ (φ_i ▷ pb.obj G₂) =
          (Functor.Monoidal.μIso pb M_iY G₁).inv ≫ (φ_i ▷ pb.obj G₁) ≫ (M_iX ◁ pb.map g)
        rw [← MonoidalCategory.whisker_exchange, ← Category.assoc, ← Category.assoc]
        congr 1; exact (Functor.OplaxMonoidal.δ_natural_right pb M_iY g).symm }
  have hadd : pb.map (smallEtaleTateTwistModAddIso Y n hnY i j).hom ≫ φ_ij =
      σ.app M_jY ≫ ((M_iX ◁ φ_j) ≫ (smallEtaleTateTwistModAddIso X n hnX i j).hom) := by
    dsimp only [σ]
    rw [Category.assoc, ← cancel_epi (Functor.Monoidal.μIso pb M_iY M_jY).hom, Iso.hom_inv_id_assoc,
      ← Category.assoc _ (M_iX ◁ φ_j), ← MonoidalCategory.tensorHom_def]
    exact smallEtaleTateTwistModPullbackIso_add f n hnY i j
  have hru : pb.map (ρ_ M_iY).inv ≫ σ.app (𝟙_ _) =
      φ_i ≫ (ρ_ M_iX).inv ≫ (M_iX ◁ (Functor.Monoidal.εIso pb).hom) := by
    dsimp only [σ]
    have h1 : (ρ_ (pb.obj M_iY)).inv = pb.map (ρ_ M_iY).inv ≫
        (Functor.Monoidal.μIso pb M_iY (𝟙_ _)).inv ≫
        (pb.obj M_iY ◁ (Functor.Monoidal.εIso pb).inv) :=
      Functor.OplaxMonoidal.oplax_right_unitality pb M_iY
    have h2 : pb.map (ρ_ M_iY).inv ≫ (Functor.Monoidal.μIso pb M_iY (𝟙_ _)).inv =
        (ρ_ (pb.obj M_iY)).inv ≫ (pb.obj M_iY ◁ (Functor.Monoidal.εIso pb).hom) := by
      rw [h1, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [← Category.assoc, h2, Category.assoc, MonoidalCategory.whisker_exchange,
      ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]
  exact transportExtCup_pullback pb (tensorLeft M_iY) (tensorLeft M_iX)
    (ρ_ M_iY).inv (smallEtaleTateTwistModAddIso Y n hnY i j).hom
    (ρ_ M_iX).inv (smallEtaleTateTwistModAddIso X n hnX i j).hom
    (Functor.Monoidal.εIso pb).hom φ_i φ_j φ_ij σ hadd hru
    (forgetModuleExtAddEquiv Y (ZModLift n) M_iY p) (forgetModuleExtAddEquiv Y (ZModLift n) M_jY q)
    (forgetModuleExtAddEquiv Y (ZModLift n) (smallEtaleTateTwistMod Y n (i + j)) (p + q))
    (forgetModuleExtAddEquiv X (ZModLift n) M_iX p) (forgetModuleExtAddEquiv X (ZModLift n) M_jX q)
    (forgetModuleExtAddEquiv X (ZModLift n) (smallEtaleTateTwistMod X n (i + j)) (p + q))
    (smallEtaleTateTwistCohomologyPullback f n hnY i p)
    (smallEtaleTateTwistCohomologyPullback f n hnY j q)
    (smallEtaleTateTwistCohomologyPullback f n hnY (i + j) (p + q))
    (forgetModuleExtAddEquiv_smallEtaleTateTwistPullback f n hnY i p)
    (forgetModuleExtAddEquiv_smallEtaleTateTwistPullback f n hnY j q)
    (forgetModuleExtAddEquiv_smallEtaleTateTwistPullback f n hnY (i + j) (p + q)) α β
end EtaleCupProduct

/-! ### 3. Hyperplane Class Powers $\xi^j$ in Tate-Twist Cohomology -/

section HyperplanePowers

/-- Compatibility of `smallEtaleTateTwistCohomologyPullback` at twist $1$ with
`smallEtaleMuCohomologyPullback`. -/
theorem smallEtaleTateTwistCohomologyPullback_one {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (hnY : IsUnit (n : Γ(Y, ⊤))) (q : ℕ) (α : (Y.smallEtaleMu n).H q) :
    smallEtaleTateTwistCohomologyPullback f n hnY 1 q
        (Sheaf.H.map (smallEtaleTateTwistOneIso Y n).inv q α) =
      Sheaf.H.map (smallEtaleTateTwistOneIso X n).inv q
        (smallEtaleMuCohomologyPullback f n q α) := by
  let pb := f.smallEtalePullback (ModuleCat.{u} (ZModLift n))
  have hmod : ((f.smallEtaleAdjunction (ModuleCat.{u} (ZModLift n))).homEquiv _ _
      (smallEtaleTateTwistModPullbackIso f n hnY 1).hom) ≫
      (f.smallEtalePushforward (ModuleCat.{u} (ZModLift n))).map
        (smallEtaleTateTwistModOneIso X n).hom =
      (smallEtaleTateTwistModOneIso Y n).hom ≫ smallEtaleMuModPushforwardHom f n := by
    apply ((f.smallEtaleAdjunction (ModuleCat.{u} (ZModLift n))).homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply]
    change ((Functor.Monoidal.μIso pb (𝟙_ _) (smallEtaleMuMod Y n)).inv ≫
        ((Functor.Monoidal.εIso pb).inv ▷ pb.obj (smallEtaleMuMod Y n)) ≫
        (𝟙 _ ⊗ₘ (smallEtaleMuModPullbackIso f n hnY).hom)) ≫
        (λ_ (smallEtaleMuMod X n)).hom =
      pb.map (λ_ (smallEtaleMuMod Y n)).hom ≫
        ((f.smallEtaleAdjunction (ModuleCat.{u} (ZModLift n))).homEquiv _ _).symm
          (smallEtaleMuModPushforwardHom f n)
    rw [Category.assoc, Category.assoc, MonoidalCategory.id_tensorHom, leftUnitor_naturality,
      ← Category.assoc _ (λ_ _).hom]
    have hlu_inv : (λ_ (pb.obj (smallEtaleMuMod Y n))).inv =
        pb.map (λ_ (smallEtaleMuMod Y n)).inv ≫
          (Functor.Monoidal.μIso pb (𝟙_ _) (smallEtaleMuMod Y n)).inv ≫
          ((Functor.Monoidal.εIso pb).inv ▷ pb.obj (smallEtaleMuMod Y n)) :=
      Functor.OplaxMonoidal.oplax_left_unitality pb (smallEtaleMuMod Y n)
    have hlu : ((Functor.Monoidal.μIso pb (𝟙_ _) (smallEtaleMuMod Y n)).inv ≫
        ((Functor.Monoidal.εIso pb).inv ▷ pb.obj (smallEtaleMuMod Y n))) ≫
        (λ_ (pb.obj (smallEtaleMuMod Y n))).hom = pb.map (λ_ (smallEtaleMuMod Y n)).hom := by
      rw [← cancel_epi (pb.map (λ_ (smallEtaleMuMod Y n)).inv), ← Category.assoc,
        ← pb.map_comp, Iso.inv_hom_id, pb.map_id, ← Category.assoc,
        Category.assoc (pb.map (λ_ (smallEtaleMuMod Y n)).inv), ← hlu_inv, Iso.inv_hom_id]
    rw [← Category.assoc (Functor.Monoidal.μIso pb _ _).inv, ← Category.assoc, hlu,
      smallEtaleMuModPullbackIso_hom]
  have hab : (smallEtaleTateTwistOneIso Y n).inv ≫ smallEtaleTateTwistPushforwardHom f n hnY 1 =
      smallEtaleMuPushforwardHom f n ≫
        (f.smallEtalePushforward AddCommGrpCat.{u}).map (smallEtaleTateTwistOneIso X n).inv := by
    rw [← cancel_epi (smallEtaleTateTwistOneIso Y n).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono ((f.smallEtalePushforward AddCommGrpCat.{u}).map
        (smallEtaleTateTwistOneIso X n).hom), Category.assoc, Category.assoc,
      ← (f.smallEtalePushforward AddCommGrpCat.{u}).map_comp, Iso.inv_hom_id,
      (f.smallEtalePushforward AddCommGrpCat.{u}).map_id, Category.comp_id]
    have hfg := congrArg (fun m ↦ (forgetModSheaf Y (ZModLift n)).map m ≫
      (forgetModSheafPushforwardIso f (ZModLift n)).hom.app (smallEtaleMuMod X n) ≫
      (f.smallEtalePushforward AddCommGrpCat.{u}).map (smallEtaleMuModForgetIso X n).hom) hmod
    have hnatPF := (forgetModSheafPushforwardIso f (ZModLift n)).hom.naturality
      (smallEtaleTateTwistModOneIso X n).hom
    dsimp only [Functor.comp_map] at hnatPF
    have hhab : ((forgetModSheaf Y (ZModLift n)).map
          (((f.smallEtaleAdjunction (ModuleCat.{u} (ZModLift n))).homEquiv _ _)
            (smallEtaleTateTwistModPullbackIso f n hnY 1).hom) ≫
        (forgetModSheafPushforwardIso f (ZModLift n)).hom.app (smallEtaleTateTwistMod X n 1)) ≫
        (f.smallEtalePushforward AddCommGrpCat.{u}).map
          ((forgetModSheaf X (ZModLift n)).map (smallEtaleTateTwistModOneIso X n).hom ≫
            (smallEtaleMuModForgetIso X n).hom) =
      ((forgetModSheaf Y (ZModLift n)).map (smallEtaleTateTwistModOneIso Y n).hom ≫
          (smallEtaleMuModForgetIso Y n).hom) ≫ smallEtaleMuPushforwardHom f n := by
      rw [(f.smallEtalePushforward AddCommGrpCat.{u}).map_comp, Category.assoc, Category.assoc,
        ← Category.assoc ((forgetModSheafPushforwardIso f (ZModLift n)).hom.app _),
        ← hnatPF, ← Category.assoc, ← Category.assoc ((forgetModSheaf Y (ZModLift n)).map _),
        ← (forgetModSheaf Y (ZModLift n)).map_comp, Category.assoc]
      have hmu : (forgetModSheaf Y (ZModLift n)).map (smallEtaleMuModPushforwardHom f n) ≫
          (forgetModSheafPushforwardIso f (ZModLift n)).hom.app (smallEtaleMuMod X n) ≫
          (f.smallEtalePushforward AddCommGrpCat.{u}).map (smallEtaleMuModForgetIso X n).hom =
          (smallEtaleMuModForgetIso Y n).hom ≫ smallEtaleMuPushforwardHom f n := by ext U x; rfl
      simpa only [(forgetModSheaf Y (ZModLift n)).map_comp, Category.assoc, hmu] using hfg
    rw [smallEtaleTateTwistOneIso_eq, smallEtaleTateTwistOneIso_eq]; exact hhab
  change f.smallEtaleLerayEdge (smallEtaleTateTwist X n 1) q (Sheaf.H.map
      (smallEtaleTateTwistPushforwardHom f n hnY 1) q
      (Sheaf.H.map (smallEtaleTateTwistOneIso Y n).inv q α)) =
    Sheaf.H.map (smallEtaleTateTwistOneIso X n).inv q (f.smallEtaleLerayEdge (X.smallEtaleMu n) q
      (Sheaf.H.map (smallEtaleMuPushforwardHom f n) q α))
  rw [← Sheaf.H.map_comp_apply, hab, Sheaf.H.map_comp_apply]
  exact Scheme.Hom.smallEtaleLerayEdge_naturality f (smallEtaleTateTwistOneIso X n).inv q _

private lemma smallEtaleTateTwistCohomologyPullback_cast {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    [NeZero n] (hnY : IsUnit (n : Γ(Y, ⊤))) {i i' : ℤ} (hi : i = i') (q : ℕ)
    (α : (smallEtaleTateTwist Y n i).H q) :
    smallEtaleTateTwistCohomologyPullback f n hnY i' q (Sheaf.H.map (eqToHom (by rw [hi])) q α) =
      Sheaf.H.map (eqToHom (by rw [hi])) q (smallEtaleTateTwistCohomologyPullback f n hnY i q α) :=
  by subst hi; simp

/-- Hyperplane class $\xi \in H^2_{\mathrm{ét}}(\mathbb{P}^{N-1}_S, \mu_n^{\otimes 1})$. -/
@[expose] def projSpaceHyperplaneClassTate (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) : (smallEtaleTateTwist (projSpaceOver S N) n 1).H 2 :=
  Sheaf.H.map (smallEtaleTateTwistOneIso (projSpaceOver S N) n).inv 2
    (projSpaceHyperplaneClass S N n hn)

/-- Hyperplane class $\xi \in H^2_{\mathrm{ét}}(\mathbb{P}^{N-1}_R, \mu_n^{\otimes 1})$. -/
@[expose] def projSpaceHyperplaneClassSchemeTate (R : Type u) [CommRing R] (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) : (smallEtaleTateTwist (projSpaceScheme R N) n 1).H 2 :=
  Sheaf.H.map (smallEtaleTateTwistOneIso (projSpaceScheme R N) n).inv 2
    (projSpaceHyperplaneClassScheme R N n hn)

/-- Base-change compatibility $f^* \xi_S = \xi_T$ in Tate-twist cohomology. -/
@[simp] theorem projSpaceHyperplaneClassTate_baseChange {T S : Scheme.{u}} (f : T ⟶ S) (N n : ℕ)
    [NeZero n] (hnS : IsUnit (n : Γ(S, ⊤))) :
    smallEtaleTateTwistCohomologyPullback (projSpaceBaseChangeMap f N) n
        (isUnit_natCast_of_hom (projSpaceProj S N) hnS) 1 2
        (projSpaceHyperplaneClassTate S N n hnS) =
      projSpaceHyperplaneClassTate T N n (isUnit_natCast_of_hom f hnS) := by
  dsimp only [projSpaceHyperplaneClassTate]
  rw [smallEtaleTateTwistCohomologyPullback_one, projSpaceHyperplaneClass_baseChange]

/-- Hyperplane restriction compatibility $\iota^* \xi_{N+1} = \xi_N$ in Tate-twist cohomology. -/
@[simp] theorem projSpaceHyperplaneClassTate_hyperplane (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) :
    smallEtaleTateTwistCohomologyPullback (projSpaceHyperplaneIncl S N) n
        (isUnit_natCast_of_hom (projSpaceProj S (N + 1)) hn) 1 2
        (projSpaceHyperplaneClassTate S (N + 1) n hn) =
      projSpaceHyperplaneClassTate S N n hn := by
  dsimp only [projSpaceHyperplaneClassTate]; rw [smallEtaleTateTwistCohomologyPullback_one,
    projSpaceHyperplaneClass_hyperplane]

/-- $\mathrm{GL}_N(R)$-invariance $g^* \xi = \xi$ in Tate-twist cohomology. -/
@[simp] theorem projSpaceHyperplaneClassSchemeTate_gl_invariant (R : Type u) [CommRing R] (N n : ℕ)
    [NeZero n] (hn : IsUnit (n : R)) (g : Matrix.GeneralLinearGroup (Fin N) R) :
    smallEtaleTateTwistCohomologyPullback (projSpaceGLAut R N g).asIso.hom n
        (isUnit_natCast_of_hom (projSpaceToSpec R N)
          (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom)) 1 2
        (projSpaceHyperplaneClassSchemeTate R N n hn) =
      projSpaceHyperplaneClassSchemeTate R N n hn := by
  dsimp only [projSpaceHyperplaneClassSchemeTate]
  rw [smallEtaleTateTwistCohomologyPullback_one, projSpaceHyperplaneClassScheme_gl_invariant]

/-- Iterated cup power $\xi^j \in H^{2j}_{\mathrm{ét}}(\mathbb{P}^{N-1}_S, \mu_n^{\otimes j})$. -/
@[expose] def projSpaceHyperplanePow (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) :
    ∀ j : ℕ, (smallEtaleTateTwist (projSpaceOver S N) n j).H (2 * j)
  | 0 => etaleTateOne (projSpaceOver S N) n
  | j + 1 =>
      Sheaf.H.map (eqToHom (by rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega])) (2 * j + 2)
        (etaleTateCup (projSpaceOver S N) n (isUnit_natCast_of_hom (projSpaceProj S N) hn)
          j 1 (2 * j) 2 (projSpaceHyperplanePow S N n hn j) (projSpaceHyperplaneClassTate S N n hn))

/-- Iterated cup power $\xi^j \in H^{2j}_{\mathrm{ét}}(\mathbb{P}^{N-1}_R, \mu_n^{\otimes j})$. -/
@[expose] def projSpaceHyperplanePowScheme (R : Type u) [CommRing R] (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) :
    ∀ j : ℕ, (smallEtaleTateTwist (projSpaceScheme R N) n j).H (2 * j)
  | 0 => etaleTateOne (projSpaceScheme R N) n
  | j + 1 =>
      Sheaf.H.map (eqToHom (by rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega])) (2 * j + 2)
        (etaleTateCup (projSpaceScheme R N) n
          (isUnit_natCast_of_hom (projSpaceToSpec R N)
            (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom))
          j 1 (2 * j) 2 (projSpaceHyperplanePowScheme R N n hn j)
          (projSpaceHyperplaneClassSchemeTate R N n hn))

/-- Base-change compatibility $f^* (\xi_S^j) = \xi_T^j$ for every $j \in \mathbb{N}$. -/
@[simp] theorem projSpaceHyperplanePow_baseChange {T S : Scheme.{u}} (f : T ⟶ S) (N n : ℕ)
    [NeZero n] (hnS : IsUnit (n : Γ(S, ⊤))) : ∀ j : ℕ,
    smallEtaleTateTwistCohomologyPullback (projSpaceBaseChangeMap f N) n
        (isUnit_natCast_of_hom (projSpaceProj S N) hnS) j (2 * j)
        (projSpaceHyperplanePow S N n hnS j) =
      projSpaceHyperplanePow T N n (isUnit_natCast_of_hom f hnS) j
  | 0 => smallEtaleTateTwistCohomologyPullback_one_unit _ n _
  | j + 1 => by
      have ih := projSpaceHyperplanePow_baseChange f N n hnS j
      change smallEtaleTateTwistCohomologyPullback (projSpaceBaseChangeMap f N) n _
          ((j + 1 : ℕ) : ℤ) (2 * j + 2) _ = _
      dsimp only [projSpaceHyperplanePow]
      rw [smallEtaleTateTwistCohomologyPullback_cast _ n _ (by omega : (j : ℤ) + 1 = _) (2 * j + 2),
        etaleTateCup_pullback, ih, projSpaceHyperplaneClassTate_baseChange]

/-- Hyperplane restriction compatibility $\iota^* (\xi_{N+1}^j) = \xi_N^j$. -/
@[simp] theorem projSpaceHyperplanePow_hyperplane (S : Scheme.{u}) (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) : ∀ j : ℕ,
    smallEtaleTateTwistCohomologyPullback (projSpaceHyperplaneIncl S N) n
        (isUnit_natCast_of_hom (projSpaceProj S (N + 1)) hn) j (2 * j)
        (projSpaceHyperplanePow S (N + 1) n hn j) =
      projSpaceHyperplanePow S N n hn j
  | 0 => smallEtaleTateTwistCohomologyPullback_one_unit _ n _
  | j + 1 => by
      have ih := projSpaceHyperplanePow_hyperplane S N n hn j
      change smallEtaleTateTwistCohomologyPullback (projSpaceHyperplaneIncl S N) n _
          ((j + 1 : ℕ) : ℤ) (2 * j + 2) _ = _
      dsimp only [projSpaceHyperplanePow]
      rw [smallEtaleTateTwistCohomologyPullback_cast _ n _ (by omega : (j : ℤ) + 1 = _) (2 * j + 2),
        etaleTateCup_pullback, ih, projSpaceHyperplaneClassTate_hyperplane]

/-- $\mathrm{GL}_N(R)$-invariance $g^* (\xi^j) = \xi^j$ on $\mathbb{P}^{N-1}_R$. -/
@[simp] theorem projSpaceHyperplanePowScheme_gl_invariant (R : Type u) [CommRing R] (N n : ℕ)
    [NeZero n] (hn : IsUnit (n : R)) (g : Matrix.GeneralLinearGroup (Fin N) R) : ∀ j : ℕ,
    smallEtaleTateTwistCohomologyPullback (projSpaceGLAut R N g).asIso.hom n
        (isUnit_natCast_of_hom (projSpaceToSpec R N)
          (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom)) j (2 * j)
        (projSpaceHyperplanePowScheme R N n hn j) =
      projSpaceHyperplanePowScheme R N n hn j
  | 0 => smallEtaleTateTwistCohomologyPullback_one_unit _ n _
  | j + 1 => by
      have ih := projSpaceHyperplanePowScheme_gl_invariant R N n hn g j
      change smallEtaleTateTwistCohomologyPullback (projSpaceGLAut R N g).asIso.hom n _
          ((j + 1 : ℕ) : ℤ) (2 * j + 2) _ = _
      dsimp only [projSpaceHyperplanePowScheme]
      rw [smallEtaleTateTwistCohomologyPullback_cast _ n _ (by omega : (j : ℤ) + 1 = _) (2 * j + 2),
        etaleTateCup_pullback, ih, projSpaceHyperplaneClassSchemeTate_gl_invariant]

/-- On $\mathbb{P}^0_S$, every positive power $\xi^{j+1}$ vanishes. -/
@[simp] theorem projSpaceHyperplanePow_zero_eq_zero (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (j : ℕ) :
    projSpaceHyperplanePow S 1 n hn (j + 1) = 0 := by
  dsimp only [projSpaceHyperplanePow, projSpaceHyperplaneClassTate]
  rw [projSpaceHyperplaneClass_zero_eq_zero, map_zero, map_zero, map_zero]
end HyperplanePowers
end PaperLib
