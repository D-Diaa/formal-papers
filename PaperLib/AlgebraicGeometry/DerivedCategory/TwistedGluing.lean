module

public import PaperLib.AlgebraicGeometry.DerivedCategory.TwistedSheaf

/-!
# Untwisted Open-Cover Gluing Equivalence and Derived Comparison

For an arbitrary scheme `X` and an open cover `U : ι → X.Opens`, this module completes the
untwisted (`α = 1`) descent comparison begun in `TwistedSheaf`: every untwisted twisted
`𝒪_X`-module `(F_i, g_{ij}) ∈ TwistedModule U 1` glues to a global `𝒪_X`-module `M : X.Modules`,
proving essential surjectivity of `toTwistedModuleOne U` and yielding the additive equivalence
`untwistedGluingEquiv : X.Modules ≌ TwistedModule U 1` together with its unbounded and bounded
triangulated derived equivalences `D(𝒪_X) ≌ D(X, U, 1)` and `D^b(𝒪_X) ≌ D^b(X, U, 1)`, plus
non-trivial `Spec ℤ` witnesses.

## Main declarations

* `AlgebraicGeometry.essSurj_toTwistedModuleOne`: essential surjectivity of `toTwistedModuleOne U`
  via open-cover gluing of chart pushforwards.
* `AlgebraicGeometry.isEquivalence_toTwistedModuleOne`,
  `AlgebraicGeometry.untwistedGluingEquiv`: untwisted open-cover descent equivalence
  `Mod(𝒪_X) ≌ Mod(X, U, 1)` for any open cover `U`.
* `AlgebraicGeometry.untwistedDerivedEquiv`, `AlgebraicGeometry.untwistedBoundedDerivedEquiv`:
  induced triangulated equivalences `D(𝒪_X) ≌ D(X, U, 1)` and `D^b(𝒪_X) ≌ D^b(X, U, 1)`.
* `AlgebraicGeometry.nontrivial_twistedModule_specInt_witness`,
  `AlgebraicGeometry.not_faithful_toTwistedModuleOne_specInt_witness`: positive and negative
  `[Nontrivial]` witnesses on `Spec ℤ`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe w₁ w₂ w u v

namespace AlgebraicGeometry

section UntwistedGluing

variable {X : Scheme.{u}} {ι : Type v} (U : ι → X.Opens)

private noncomputable def pushAppIso {V : X.Opens} (N : V.toScheme.Modules) (O : X.Opens) :
    Γ((Scheme.Modules.pushforward V.ι).obj N, O) ≅ Γ(N, V.ι ⁻¹ᵁ O) := Iso.refl _

private noncomputable def pushRestrict {V W : X.Opens} (h : W ≤ V) (N : V.toScheme.Modules) :
    (Scheme.Modules.pushforward V.ι).obj N ⟶
      (Scheme.Modules.pushforward W.ι).obj (N.restrict (X.homOfLE h)) :=
  (Scheme.Modules.pushforward V.ι).map
      ((Scheme.Modules.restrictAdjunction (X.homOfLE h)).unit.app N) ≫
    (Scheme.Modules.pushforwardComp (X.homOfLE h) V.ι).hom.app _ ≫
    (Scheme.Modules.pushforwardCongr (X.homOfLE_ι h)).hom.app _

private theorem homOfLE_image_preimage_le {V W : X.Opens} (h : W ≤ V) (O : X.Opens) :
    X.homOfLE h ''ᵁ (W.ι ⁻¹ᵁ O) ≤ V.ι ⁻¹ᵁ O := by
  rintro _ ⟨y, hy, rfl⟩
  change V.ι (X.homOfLE h y) ∈ O
  rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hy

private theorem pushRestrict_app {V W : X.Opens} (h : W ≤ V) (N : V.toScheme.Modules)
    (O : X.Opens) :
    (pushRestrict h N).app O =
      (pushAppIso N O).hom ≫
        N.presheaf.map (homOfLE (homOfLE_image_preimage_le h O)).op ≫
        (N.restrictAppIso (X.homOfLE h) (W.ι ⁻¹ᵁ O)).inv ≫
        (pushAppIso (N.restrict (X.homOfLE h)) O).inv := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have h1 : (pushRestrict h N).app O x =
      ((N.restrict (X.homOfLE h)).presheaf.map (eqToHom (by simp [← Scheme.Hom.comp_preimage])).op)
        (N.presheaf.map (homOfLE ((X.homOfLE h).image_preimage_le (V.ι ⁻¹ᵁ O))).op
          ((pushAppIso N O).hom x)) := by
    simp only [pushRestrict, Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
      Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Modules.pushforwardComp_hom_app_app,
      Scheme.Modules.pushforwardCongr_hom_app_app]
    rfl
  rw [h1, Scheme.Modules.restrict_map]
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom (N.presheaf.map_comp _ _).symm _).trans rfl)

@[reassoc]
private theorem pushforward_map_comp_pushRestrict {V W : X.Opens} (h : W ≤ V)
    {N₁ N₂ : V.toScheme.Modules} (φ : N₁ ⟶ N₂) :
    (Scheme.Modules.pushforward V.ι).map φ ≫ pushRestrict h N₂ =
      pushRestrict h N₁ ≫ (Scheme.Modules.pushforward W.ι).map
        ((Scheme.Modules.restrictFunctor (X.homOfLE h)).map φ) := by
  have h0 := (Scheme.Modules.restrictAdjunction (X.homOfLE h)).unit.naturality φ
  have h1 := (Scheme.Modules.pushforwardComp (X.homOfLE h) V.ι).hom.naturality
    ((Scheme.Modules.restrictFunctor (X.homOfLE h)).map φ)
  have h2 := (Scheme.Modules.pushforwardCongr (X.homOfLE_ι h)).hom.naturality
    ((Scheme.Modules.restrictFunctor (X.homOfLE h)).map φ)
  dsimp only [Functor.id_map, Functor.comp_map] at h0 h1
  dsimp only [pushRestrict]
  rw [← Functor.map_comp_assoc, h0, Functor.map_comp_assoc, Category.assoc, reassoc_of% h1, h2,
    Category.assoc]

@[reassoc]
private theorem pushRestrict_comp {A B C : X.Opens} (hAB : A ≤ B) (hBC : B ≤ C)
    (N : C.toScheme.Modules) :
    pushRestrict hBC N ≫ pushRestrict hAB (N.restrict (X.homOfLE hBC)) ≫
        (Scheme.Modules.pushforward A.ι).map (Scheme.Modules.restrictHomOfLEIso hAB hBC N).hom =
      pushRestrict (hAB.trans hBC) N := by
  refine Scheme.Modules.hom_ext _ _ fun O ↦ ?_
  have hhom : (Scheme.Modules.restrictHomOfLEIso hAB hBC N).hom.app (A.ι ⁻¹ᵁ O) =
      ((N.restrict (X.homOfLE hBC)).restrictAppIso (X.homOfLE hAB) (A.ι ⁻¹ᵁ O)).hom ≫
        (N.restrictAppIso (X.homOfLE hBC) (X.homOfLE hAB ''ᵁ (A.ι ⁻¹ᵁ O))).hom ≫
        N.presheaf.map (eqToHom (by simp [← Scheme.Hom.comp_image])).op ≫
        (N.restrictAppIso (X.homOfLE (hAB.trans hBC)) (A.ι ⁻¹ᵁ O)).inv := by
    simp only [Scheme.Modules.restrictHomOfLEIso_def, Iso.app_hom, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.restrictFunctorComp_inv_app_app,
      Scheme.Modules.restrictFunctorCongr_hom_app_app]
    erw [← Functor.map_comp]; rfl
  have hpf : ((Scheme.Modules.pushforward A.ι).map
        (Scheme.Modules.restrictHomOfLEIso hAB hBC N).hom).app O =
      (pushAppIso _ O).hom ≫ (Scheme.Modules.restrictHomOfLEIso hAB hBC N).hom.app (A.ι ⁻¹ᵁ O) ≫
        (pushAppIso _ O).inv := rfl
  simp only [Scheme.Modules.Hom.comp_app, hpf, pushRestrict_app, hhom, Category.assoc,
    Iso.inv_hom_id_assoc, Scheme.Modules.restrictAppIso_inv_map_assoc, ← Functor.map_comp_assoc]
  rfl

private theorem homOfLE_image_preimage_eq {V W : X.Opens} (h : W ≤ V) {O : X.Opens}
    (hOV : O ⊓ V ≤ W) : X.homOfLE h ''ᵁ (W.ι ⁻¹ᵁ O) = V.ι ⁻¹ᵁ O := by
  have him : V.ι ''ᵁ (X.homOfLE h ''ᵁ (W.ι ⁻¹ᵁ O)) = V.ι ''ᵁ (V.ι ⁻¹ᵁ O) := by
    simp only [← Scheme.Hom.comp_image, Scheme.homOfLE_ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact le_antisymm (inf_le_inf_right O h) (le_inf (inf_comm V O ▸ hOV) inf_le_right)
  have := congrArg (V.ι ⁻¹ᵁ ·) him
  simpa only [Scheme.Hom.preimage_image_eq] using this

private theorem isIso_pushRestrict_app {V W : X.Opens} (h : W ≤ V) (N : V.toScheme.Modules)
    {O : X.Opens} (hOV : O ⊓ V ≤ W) : IsIso ((pushRestrict h N).app O) := by
  rw [pushRestrict_app, show homOfLE (homOfLE_image_preimage_le h O) =
    eqToHom (homOfLE_image_preimage_eq h hOV) from Subsingleton.elim _ _]
  have h1 : IsIso (eqToHom (homOfLE_image_preimage_eq h hOV)).op := inferInstance
  have h2 : IsIso (N.presheaf.map (eqToHom (homOfLE_image_preimage_eq h hOV)).op) :=
    Functor.map_isIso N.presheaf _
  infer_instance

private theorem pushRestrict_comp_restrictMapOver {A B₁ B₂ : X.Opens} (h : A ≤ B₁ ⊓ B₂)
    {M₁ : B₁.toScheme.Modules} {M₂ : B₂.toScheme.Modules}
    (g : M₂.restrict (X.homOfLE (inf_le_right : B₁ ⊓ B₂ ≤ B₂)) ⟶
      M₁.restrict (X.homOfLE (inf_le_left : B₁ ⊓ B₂ ≤ B₁))) :
    pushRestrict inf_le_right M₂ ≫ (Scheme.Modules.pushforward (B₁ ⊓ B₂).ι).map g ≫
        pushRestrict h (M₁.restrict (X.homOfLE inf_le_left)) ≫
        (Scheme.Modules.pushforward A.ι).map
          (Scheme.Modules.restrictHomOfLEIso h inf_le_left M₁).hom =
      pushRestrict (h.trans inf_le_right) M₂ ≫
        (Scheme.Modules.pushforward A.ι).map (Scheme.Modules.restrictMapOver h g) := by
  rw [pushforward_map_comp_pushRestrict_assoc, ← pushRestrict_comp h inf_le_right M₂,
    Scheme.Modules.restrictMapOver_def, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

private abbrev CoverIdx (U : ι → X.Opens) : Type u := {W : X.Opens // ∃ i : ι, U i = W}

private noncomputable abbrev chartPush {U : ι → X.Opens} (F : TwistedModule U 1) (i : ι) :
    X.Modules :=
  (Scheme.Modules.pushforward (U i).ι).obj (F.obj i)

private noncomputable def glueLhs {U : ι → X.Opens} (F : TwistedModule U 1) (i j : ι) :
    chartPush F i ⟶ (Scheme.Modules.pushforward (U i ⊓ U j).ι).obj
      ((F.obj i).restrict (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))) :=
  pushRestrict inf_le_left (F.obj i)

private noncomputable def glueRhs {U : ι → X.Opens} (F : TwistedModule U 1) (i j : ι) :
    chartPush F j ⟶ (Scheme.Modules.pushforward (U i ⊓ U j).ι).obj
      ((F.obj i).restrict (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))) :=
  pushRestrict inf_le_right (F.obj j) ≫
    (Scheme.Modules.pushforward (U i ⊓ U j).ι).map (F.trans i j).hom

private theorem isIso_glueLhs_app {U : ι → X.Opens} (F : TwistedModule U 1) (i k : ι)
    {V : X.Opens} (hVk : V ≤ U k) : IsIso ((glueLhs F i k).app V) :=
  isIso_pushRestrict_app inf_le_left (F.obj i) (le_inf inf_le_right (inf_le_left.trans hVk))

private noncomputable def glueToChart {U : ι → X.Opens} (F : TwistedModule U 1) (i k : ι)
    {V : X.Opens} (hVk : V ≤ U k) : Γ(chartPush F k, V) ⟶ Γ(chartPush F i, V) :=
  have := isIso_glueLhs_app F i k hVk
  (glueRhs F i k).app V ≫ inv ((glueLhs F i k).app V)

@[reassoc]
private theorem glueToChart_comp_glueLhs {U : ι → X.Opens} (F : TwistedModule U 1) (i k : ι)
    {V : X.Opens} (hVk : V ≤ U k) :
    glueToChart F i k hVk ≫ (glueLhs F i k).app V = (glueRhs F i k).app V := by
  have := isIso_glueLhs_app F i k hVk
  rw [glueToChart, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private theorem glueToChart_self {U : ι → X.Opens} (F : TwistedModule U 1) (k : ι)
    {V : X.Opens} (hVk : V ≤ U k) : glueToChart F k k hVk = 𝟙 _ := by
  have htr : (F.trans k k).hom = 𝟙 _ := by rw [F.trans_self k]; simp
  have hrl : glueRhs F k k = glueLhs F k k := by
    rw [glueRhs, htr, CategoryTheory.Functor.map_id, Category.comp_id]; rfl
  have := isIso_glueLhs_app F k k hVk
  rw [glueToChart, hrl, IsIso.hom_inv_id]

private theorem glueToChart_compat {U : ι → X.Opens} (F : TwistedModule U 1) (i j k : ι)
    {V : X.Opens} (hVk : V ≤ U k) :
    glueToChart F i k hVk ≫ (glueLhs F i j).app V =
      glueToChart F j k hVk ≫ (glueRhs F i j).app V := by
  let T : X.Opens := (U i ⊓ U j) ⊓ U k
  let h₁ : T ≤ U i ⊓ U j := inf_le_left
  let h₂ : T ≤ U j ⊓ U k := inf_le_inf_right (U k) inf_le_right
  let h₃ : T ≤ U i ⊓ U k := inf_le_inf_right (U k) inf_le_left
  let ρ := pushRestrict h₁ ((F.obj i).restrict (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))) ≫
    (Scheme.Modules.pushforward T.ι).map
      (Scheme.Modules.restrictHomOfLEIso h₁ inf_le_left (F.obj i)).hom
  have : IsIso ((pushRestrict h₁ ((F.obj i).restrict (X.homOfLE inf_le_left))).app V) :=
    isIso_pushRestrict_app h₁ _ (le_inf inf_le_right (inf_le_left.trans hVk))
  have : IsIso (ρ.app V) := by dsimp only [ρ]; rw [Scheme.Modules.Hom.comp_app]; infer_instance
  rw [← cancel_mono (ρ.app V), Category.assoc, Category.assoc]
  have hL : glueLhs F i j ≫ ρ = glueLhs F i k ≫
      pushRestrict h₃ ((F.obj i).restrict (X.homOfLE inf_le_left)) ≫
      (Scheme.Modules.pushforward T.ι).map
        (Scheme.Modules.restrictHomOfLEIso h₃ inf_le_left (F.obj i)).hom := by
    dsimp only [glueLhs, ρ]
    rw [pushRestrict_comp h₁ inf_le_left (F.obj i), ← pushRestrict_comp h₃ inf_le_left (F.obj i)]
  have hL' : glueToChart F i k hVk ≫ (glueLhs F i j).app V ≫ ρ.app V =
      (pushRestrict (h₃.trans inf_le_right) (F.obj k) ≫ (Scheme.Modules.pushforward T.ι).map
        (Scheme.Modules.restrictMapOver h₃ (F.trans i k).hom)).app V := by
    rw [← Scheme.Modules.Hom.comp_app, hL, Scheme.Modules.Hom.comp_app,
      glueToChart_comp_glueLhs_assoc, ← Scheme.Modules.Hom.comp_app,
      ← pushRestrict_comp_restrictMapOver h₃ (F.trans i k).hom]; rfl
  have hR1 : glueRhs F i j ≫ ρ =
      (glueLhs F j k ≫ pushRestrict h₂ ((F.obj j).restrict (X.homOfLE inf_le_left)) ≫
        (Scheme.Modules.pushforward T.ι).map
          (Scheme.Modules.restrictHomOfLEIso h₂ inf_le_left (F.obj j)).hom) ≫
      (Scheme.Modules.pushforward T.ι).map
        (Scheme.Modules.restrictMapOver h₁ (F.trans i j).hom) := by
    dsimp only [glueRhs, glueLhs, ρ]
    rw [Category.assoc, pushRestrict_comp_restrictMapOver h₁ (F.trans i j).hom,
      ← pushRestrict_comp h₂ inf_le_left (F.obj j)]
  have hR' : glueToChart F j k hVk ≫ (glueRhs F i j).app V ≫ ρ.app V =
      (pushRestrict (h₂.trans inf_le_right) (F.obj k) ≫ (Scheme.Modules.pushforward T.ι).map
        (Scheme.Modules.restrictMapOver h₂ (F.trans j k).hom ≫
          Scheme.Modules.restrictMapOver h₁ (F.trans i j).hom)).app V := by
    rw [← Scheme.Modules.Hom.comp_app, hR1, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.Hom.comp_app, ← Category.assoc, glueToChart_comp_glueLhs_assoc,
      ← Scheme.Modules.Hom.comp_app, ← Scheme.Modules.Hom.comp_app]
    have hcomp := congrArg (· ≫ (Scheme.Modules.pushforward T.ι).map
        (Scheme.Modules.restrictMapOver h₁ (F.trans i j).hom))
      (pushRestrict_comp_restrictMapOver h₂ (F.trans j k).hom)
    simp only [Category.assoc, ← Functor.map_comp] at hcomp
    exact congrArg (Scheme.Modules.Hom.app · V) hcomp
  rw [hL', hR']
  have hcoc := F.trans_comp i j k
  simp only [Subgroup.coe_one, Pi.one_apply, Units.val_one, Scheme.Opens.modulesSmul_one,
    Category.id_comp] at hcoc
  rw [hcoc]

@[reassoc]
private theorem glueToChart_comp {U : ι → X.Opens} (F : TwistedModule U 1) (i j k : ι)
    {V : X.Opens} (hVj : V ≤ U j) (hVk : V ≤ U k) :
    glueToChart F j k hVk ≫ glueToChart F i j hVj = glueToChart F i k hVk := by
  have := isIso_glueLhs_app F i j hVj
  rw [← cancel_mono ((glueLhs F i j).app V), Category.assoc, glueToChart_comp_glueLhs]
  exact (glueToChart_compat F i j k hVk).symm

private theorem glueToChart_smul {U : ι → X.Opens} (F : TwistedModule U 1) (i k : ι)
    {V : X.Opens} (hVk : V ≤ U k) (r : Γ(X, V)) (x : Γ(chartPush F k, V)) :
    glueToChart F i k hVk (r • x) = r • glueToChart F i k hVk x := by
  have := isIso_glueLhs_app F i k hVk
  apply (ConcreteCategory.bijective_of_isIso ((glueLhs F i k).app V)).1
  rw [← ConcreteCategory.comp_apply, glueToChart_comp_glueLhs, Scheme.Modules.Hom.app_smul,
    Scheme.Modules.Hom.app_smul, ← ConcreteCategory.comp_apply, glueToChart_comp_glueLhs]

@[reassoc]
private theorem glueToChart_naturality {U : ι → X.Opens} (F : TwistedModule U 1) (i k : ι)
    {V W : X.Opens} (f : W ⟶ V) (hVk : V ≤ U k) :
    glueToChart F i k hVk ≫ (chartPush F i).presheaf.map f.op =
      (chartPush F k).presheaf.map f.op ≫ glueToChart F i k (f.le.trans hVk) := by
  have := isIso_glueLhs_app F i k (f.le.trans hVk)
  rw [← cancel_mono ((glueLhs F i k).app W), Category.assoc, Category.assoc,
    glueToChart_comp_glueLhs]
  have hL := (glueLhs F i k).mapPresheaf.naturality f.op
  have hR := (glueRhs F i k).mapPresheaf.naturality f.op
  simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hL hR
  rw [hL, ← Category.assoc, glueToChart_comp_glueLhs, ← hR]

private noncomputable def gluedProdSectionModule {U : ι → X.Opens} (F : TwistedModule U 1)
    (V : X.Opens) : ModuleCat.{u} ↑(X.ringCatSheaf.obj.obj (op V)) :=
  let _ : ∀ W : CoverIdx U, Module ↑(X.ringCatSheaf.obj.obj (op V))
      Γ(chartPush F W.2.choose, V) := fun W ↦
    inferInstanceAs (Module Γ(X, V) Γ(chartPush F W.2.choose, V))
  ModuleCat.of ↑(X.ringCatSheaf.obj.obj (op V)) (∀ W : CoverIdx U, Γ(chartPush F W.2.choose, V))

private noncomputable def gluedProdPresheaf {U : ι → X.Opens} (F : TwistedModule U 1) :
    PresheafOfModules.{u} X.ringCatSheaf.obj where
  obj V := gluedProdSectionModule F V.unop
  map {V W} f := ModuleCat.semilinearMapAddEquiv (X.ringCatSheaf.obj.map f).hom
    (gluedProdSectionModule F V.unop) (gluedProdSectionModule F W.unop)
    { toFun s A := (chartPush F A.2.choose).presheaf.map f (s A)
      map_add' s t := funext fun A ↦ map_add _ (s A) (t A)
      map_smul' r s := funext fun A ↦ (chartPush F A.2.choose).map_smul f.unop r (s A) }
  map_id V := by
    ext s; funext A
    change (chartPush F A.2.choose).presheaf.map (𝟙 V) (s A) = s A
    rw [(chartPush F A.2.choose).presheaf.map_id]; rfl
  map_comp _ _ := by
    ext s; funext A
    let x : Γ(chartPush F A.2.choose, _) := s A
    change (chartPush F A.2.choose).presheaf.map (_ ≫ _) x =
      (chartPush F A.2.choose).presheaf.map _ ((chartPush F A.2.choose).presheaf.map _ x)
    rw [Functor.map_comp, ConcreteCategory.comp_apply]

private theorem isSheaf_gluedProdPresheaf {U : ι → X.Opens} (F : TwistedModule U 1) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (gluedProdPresheaf F).presheaf := by
  change TopCat.Presheaf.IsSheaf (C := AddCommGrpCat.{u}) (X := X.toTopCat)
    (gluedProdPresheaf F).presheaf
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro κ W sf hsf
  have hcompat (A : CoverIdx U) : TopCat.Presheaf.IsCompatible (chartPush F A.2.choose).presheaf W
      (fun a ↦ sf a A) := fun a b ↦ congrFun (hsf a b) A
  have hgl (A : CoverIdx U) := TopCat.Sheaf.existsUnique_gluing'
    (⟨(chartPush F A.2.choose).presheaf, (chartPush F A.2.choose).isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat X)
    W (⨆ a, W a) (fun a ↦ homOfLE (le_iSup W a)) le_rfl (fun a ↦ sf a A) (hcompat A)
  exact ⟨fun A ↦ (hgl A).choose, fun a ↦ funext fun A ↦ (hgl A).choose_spec.1 a,
    fun t ht ↦ funext fun A ↦ (hgl A).choose_spec.2 (t A) fun a ↦ congrFun (ht a) A⟩

private noncomputable def gluedProdModule {U : ι → X.Opens} (F : TwistedModule U 1) : X.Modules :=
  ⟨gluedProdPresheaf F, isSheaf_gluedProdPresheaf F⟩

private noncomputable def gluedSubmodule {U : ι → X.Opens} (F : TwistedModule U 1) :
    (gluedProdModule F).Submodule where
  obj V :=
    { carrier := {s : ∀ W : CoverIdx U, Γ(chartPush F W.2.choose, V.unop) |
        ∀ W₁ W₂ : CoverIdx U,
          (glueLhs F W₁.2.choose W₂.2.choose).app V.unop (s W₁) =
            (glueRhs F W₁.2.choose W₂.2.choose).app V.unop (s W₂)}
      zero_mem' W₁ W₂ := by
        change (glueLhs F _ _).app V.unop 0 = (glueRhs F _ _).app V.unop 0
        rw [map_zero, map_zero]
      add_mem' {s t} hs ht W₁ W₂ := by
        let s' : ∀ W : CoverIdx U, Γ(chartPush F W.2.choose, V.unop) := s
        let t' : ∀ W : CoverIdx U, Γ(chartPush F W.2.choose, V.unop) := t
        change (glueLhs F _ _).app V.unop (s' W₁ + t' W₁) =
          (glueRhs F _ _).app V.unop (s' W₂ + t' W₂)
        rw [map_add, map_add, hs W₁ W₂, ht W₁ W₂]
      smul_mem' r s hs W₁ W₂ := by
        let r' : Γ(X, V.unop) := r
        let s' : ∀ W : CoverIdx U, Γ(chartPush F W.2.choose, V.unop) := s
        change (glueLhs F _ _).app V.unop (r' • s' W₁) =
          (glueRhs F _ _).app V.unop (r' • s' W₂)
        rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, hs W₁ W₂] }
  map {V W} f s hs W₁ W₂ := by
    let s' : ∀ A : CoverIdx U, Γ(chartPush F A.2.choose, V.unop) := s
    have hL := NatTrans.naturality_apply (glueLhs F W₁.2.choose W₂.2.choose).mapPresheaf f (s' W₁)
    have hR := NatTrans.naturality_apply (glueRhs F W₁.2.choose W₂.2.choose).mapPresheaf f (s' W₂)
    simp only [Scheme.Modules.mapPresheaf_app] at hL hR
    change (glueLhs F _ _).app W.unop ((chartPush F _).presheaf.map f (s' W₁)) =
      (glueRhs F _ _).app W.unop ((chartPush F _).presheaf.map f (s' W₂))
    rw [hL, hR, hs W₁ W₂]
  isSheaf {V} s hs W₁ W₂ := by
    let s' : ∀ A : CoverIdx U, Γ(chartPush F A.2.choose, V.unop) := s
    choose W f hf hxW using fun x : V.unop ↦ hs x.1 x.2
    let Q := (Scheme.Modules.pushforward (U W₁.2.choose ⊓ U W₂.2.choose).ι).obj
      ((F.obj W₁.2.choose).restrict (X.homOfLE (inf_le_left : _ ≤ U W₁.2.choose)))
    refine TopCat.Sheaf.eq_of_locally_eq' (⟨Q.presheaf, Q.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      W V.unop f (fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩) _ _ fun x ↦ ?_
    have hL := NatTrans.naturality_apply (glueLhs F W₁.2.choose W₂.2.choose).mapPresheaf (f x).op
      (s' W₁)
    have hR := NatTrans.naturality_apply (glueRhs F W₁.2.choose W₂.2.choose).mapPresheaf (f x).op
      (s' W₂)
    simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hL hR
    have hx : (glueLhs F W₁.2.choose W₂.2.choose).app (W x)
        ((chartPush F W₁.2.choose).presheaf.map (f x).op (s' W₁)) =
      (glueRhs F W₁.2.choose W₂.2.choose).app (W x)
        ((chartPush F W₂.2.choose).presheaf.map (f x).op (s' W₂)) := hf x W₁ W₂
    exact hL.symm.trans (hx.trans hR)

private noncomputable def gluedObj {U : ι → X.Opens} (F : TwistedModule U 1) : X.Modules :=
  (gluedSubmodule F).toSheafOfModules

private def gluedVal {U : ι → X.Opens} {F : TwistedModule U 1} {V : X.Opens}
    (s : Γ(gluedObj F, V)) (W : CoverIdx U) : Γ(chartPush F W.2.choose, V) := s.1 W

private noncomputable def gluedValHom {U : ι → X.Opens} (F : TwistedModule U 1) (V : X.Opens)
    (W : CoverIdx U) : Γ(gluedObj F, V) ⟶ Γ(chartPush F W.2.choose, V) :=
  AddCommGrpCat.ofHom { toFun := fun s ↦ gluedVal s W, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

private theorem gluedVal_eq {U : ι → X.Opens} {F : TwistedModule U 1} {V : X.Opens}
    (s : Γ(gluedObj F, V)) (W₁ W₂ : CoverIdx U) (hV : V ≤ U W₂.2.choose) :
    gluedVal s W₁ = glueToChart F W₁.2.choose W₂.2.choose hV (gluedVal s W₂) := by
  have := isIso_glueLhs_app F W₁.2.choose W₂.2.choose hV
  apply (ConcreteCategory.bijective_of_isIso ((glueLhs F W₁.2.choose W₂.2.choose).app V)).1
  have hs : (glueLhs F W₁.2.choose W₂.2.choose).app V (gluedVal s W₁) =
      (glueRhs F W₁.2.choose W₂.2.choose).app V (gluedVal s W₂) := s.2 W₁ W₂
  rw [hs, ← ConcreteCategory.comp_apply, glueToChart_comp_glueLhs]

private noncomputable def gluedChartProjApp {U : ι → X.Opens} (F : TwistedModule U 1) (k : ι)
    (O : (U k).toScheme.Opens) :
    Γ((gluedObj F).restrict (U k).ι, O) ⟶ Γ((chartPush F k).restrict (U k).ι, O) :=
  let Wk : CoverIdx U := ⟨U k, k, rfl⟩
  ((gluedObj F).restrictAppIso (U k).ι O).hom ≫ gluedValHom F ((U k).ι ''ᵁ O) Wk ≫
    glueToChart F k Wk.2.choose (Wk.2.choose_spec.symm ▸ (U k).ι_image_le O) ≫
    ((chartPush F k).restrictAppIso (U k).ι O).inv

private theorem gluedChartProjApp_naturality {U : ι → X.Opens} (F : TwistedModule U 1) (k : ι)
    {O₁ O₂ : (U k).toScheme.Opensᵒᵖ} (f : O₁ ⟶ O₂) :
    ((gluedObj F).restrict (U k).ι).presheaf.map f ≫ gluedChartProjApp F k O₂.unop =
      gluedChartProjApp F k O₁.unop ≫ ((chartPush F k).restrict (U k).ι).presheaf.map f := by
  let Wk : CoverIdx U := ⟨U k, k, rfl⟩
  dsimp only [gluedChartProjApp]
  rw [Category.assoc, Category.assoc, Category.assoc, Scheme.Modules.restrictAppIso_inv_map,
    glueToChart_naturality_assoc F k Wk.2.choose
      (homOfLE (Scheme.Hom.image_mono (U k).ι (leOfHom f.unop)))
      (Wk.2.choose_spec.symm ▸ (U k).ι_image_le O₁.unop),
    Scheme.Modules.map_restrictAppIso_hom_assoc]
  rfl

private theorem gluedChartProjApp_smul {U : ι → X.Opens} (F : TwistedModule U 1) (k : ι)
    (O : (U k).toScheme.Opens) (r : Γ((U k).toScheme, O))
    (s : Γ((gluedObj F).restrict (U k).ι, O)) :
    gluedChartProjApp F k O (r • s) = r • gluedChartProjApp F k O s := by
  let Wk : CoverIdx U := ⟨U k, k, rfl⟩
  simp only [gluedChartProjApp, ConcreteCategory.comp_apply,
    Scheme.Modules.smul_restrictAppIso_hom_apply]
  change ((chartPush F k).restrictAppIso (U k).ι O).inv
      (glueToChart F k Wk.2.choose _ (((U k).ι.appIso O).inv r • _)) = _
  rw [glueToChart_smul, Scheme.Modules.smul_restrictAppIso_inv_apply, Iso.inv_hom_id_apply]; rfl

private noncomputable def gluedChartProj {U : ι → X.Opens} (F : TwistedModule U 1) (k : ι) :
    (gluedObj F).restrict (U k).ι ⟶ (chartPush F k).restrict (U k).ι :=
  ⟨PresheafOfModules.homMk
    { app O := gluedChartProjApp F k O.unop
      naturality _ _ f := gluedChartProjApp_naturality F k f }
    fun O r s ↦ gluedChartProjApp_smul F k O.unop r s⟩

private theorem gluedChartProj_app {U : ι → X.Opens} (F : TwistedModule U 1) (k : ι)
    (O : (U k).toScheme.Opens) :
    (gluedChartProj F k).app O = gluedChartProjApp F k O := rfl

private theorem gluedObj_ext {U : ι → X.Opens} {F : TwistedModule U 1} {V : X.Opens}
    {s t : Γ(gluedObj F, V)} (h : ∀ W : CoverIdx U, gluedVal s W = gluedVal t W) : s = t :=
  Subtype.ext (funext h)

private noncomputable def mkGlued {U : ι → X.Opens} (F : TwistedModule U 1) (k : ι)
    {V : X.Opens} (hVk : V ≤ U k) (t : Γ(chartPush F k, V)) : Γ(gluedObj F, V) :=
  ⟨fun W ↦ glueToChart F W.2.choose k hVk t, fun W₁ W₂ ↦ by
    have h := ConcreteCategory.congr_hom (glueToChart_compat F W₁.2.choose W₂.2.choose k hVk) t
    simpa only [ConcreteCategory.comp_apply] using h⟩

private noncomputable def mkGluedHom {U : ι → X.Opens} (F : TwistedModule U 1) (k : ι)
    {V : X.Opens} (hVk : V ≤ U k) : Γ(chartPush F k, V) ⟶ Γ(gluedObj F, V) :=
  AddCommGrpCat.ofHom
    { toFun := mkGlued F k hVk
      map_zero' := gluedObj_ext fun W ↦ by
        change glueToChart F W.2.choose k hVk 0 = 0; exact map_zero _
      map_add' t₁ t₂ := gluedObj_ext fun W ↦ by
        change glueToChart F W.2.choose k hVk (t₁ + t₂) =
          glueToChart F W.2.choose k hVk t₁ + glueToChart F W.2.choose k hVk t₂
        exact map_add _ t₁ t₂ }

private theorem isIso_gluedChartProj {U : ι → X.Opens} (F : TwistedModule U 1) (k : ι) :
    IsIso (gluedChartProj F k) := by
  let Wk : CoverIdx U := ⟨U k, k, rfl⟩
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro O
  rw [gluedChartProj_app]
  have hVk : (U k).ι ''ᵁ O ≤ U k := (U k).ι_image_le O
  have hVjk : (U k).ι ''ᵁ O ≤ U Wk.2.choose := Wk.2.choose_spec.symm ▸ hVk
  let invO : Γ((chartPush F k).restrict (U k).ι, O) ⟶ Γ((gluedObj F).restrict (U k).ι, O) :=
    ((chartPush F k).restrictAppIso (U k).ι O).hom ≫ mkGluedHom F k hVk ≫
      ((gluedObj F).restrictAppIso (U k).ι O).inv
  refine ⟨invO, ?_, ?_⟩
  · have hmid : gluedValHom F ((U k).ι ''ᵁ O) Wk ≫ glueToChart F k Wk.2.choose hVjk ≫
        mkGluedHom F k hVk = 𝟙 _ := ConcreteCategory.hom_ext _ _ fun s ↦ gluedObj_ext fun W ↦ by
      change (glueToChart F k Wk.2.choose hVjk ≫ glueToChart F W.2.choose k hVk) (gluedVal s Wk) =
        gluedVal s W
      rw [glueToChart_comp F W.2.choose k Wk.2.choose hVk hVjk]
      exact (gluedVal_eq s W Wk hVjk).symm
    dsimp only [gluedChartProjApp, invO]
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hmid, Iso.hom_inv_id]
  · have hmid : mkGluedHom F k hVk ≫ gluedValHom F ((U k).ι ''ᵁ O) Wk ≫
        glueToChart F k Wk.2.choose hVjk = 𝟙 _ := ConcreteCategory.hom_ext _ _ fun t ↦ by
      change (glueToChart F Wk.2.choose k hVk ≫ glueToChart F k Wk.2.choose hVjk) t = t
      rw [glueToChart_comp F k Wk.2.choose k hVjk hVk, glueToChart_self, ConcreteCategory.id_apply]
    dsimp only [gluedChartProjApp, invO]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hmid, Iso.hom_inv_id]

private noncomputable def gluedChartIso {U : ι → X.Opens} (F : TwistedModule U 1) (k : ι) :
    (gluedObj F).restrict (U k).ι ≅ F.obj k :=
  have := isIso_gluedChartProj F k
  asIso (gluedChartProj F k) ≪≫
    (asIso (Scheme.Modules.restrictAdjunction (U k).ι).counit).app (F.obj k)

private theorem pushRestrict_counit_eq {V W : X.Opens} (h : W ≤ V) (N : V.toScheme.Modules)
    (O : W.toScheme.Opens) (hVa : V.ι ''ᵁ (X.homOfLE h ''ᵁ O) = W.ι ''ᵁ O)
    (ta : Γ((Scheme.Modules.pushforward V.ι).obj N, W.ι ''ᵁ O)) :
    (N.restrict (X.homOfLE h)).presheaf.map (eqToHom (W.ι.preimage_image_eq O).symm).op
        ((pushAppIso (N.restrict (X.homOfLE h)) (W.ι ''ᵁ O)).hom
          ((pushRestrict h N).app (W.ι ''ᵁ O) ta)) =
      (N.restrictAppIso (X.homOfLE h) O).inv
        (((Scheme.Modules.restrictAdjunction V.ι).counit.app N).app (X.homOfLE h ''ᵁ O)
          ((((Scheme.Modules.pushforward V.ι).obj N).restrictAppIso V.ι (X.homOfLE h ''ᵁ O)).inv
            (((Scheme.Modules.pushforward V.ι).obj N).presheaf.map (eqToHom hVa).op ta))) := by
  have h1 : (pushAppIso (N.restrict (X.homOfLE h)) (W.ι ''ᵁ O)).hom
      ((pushRestrict h N).app (W.ι ''ᵁ O) ta) =
      (N.restrictAppIso (X.homOfLE h) (W.ι ⁻¹ᵁ (W.ι ''ᵁ O))).inv
        (N.presheaf.map (homOfLE (homOfLE_image_preimage_le h (W.ι ''ᵁ O))).op
          ((pushAppIso N (W.ι ''ᵁ O)).hom ta)) := by
    rw [pushRestrict_app]; simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rw [h1, ← ConcreteCategory.comp_apply, Scheme.Modules.restrictAppIso_inv_map,
    ConcreteCategory.comp_apply, Scheme.Modules.restrictAdjunction_counit_app_app]
  apply congrArg (N.restrictAppIso (X.homOfLE h) O).inv
  let y : Γ(N, V.ι ⁻¹ᵁ (W.ι ''ᵁ O)) := (pushAppIso N (W.ι ''ᵁ O)).hom ta
  have hlhs : N.presheaf.map (homOfLE (Scheme.Hom.image_mono (X.homOfLE h)
        (leOfHom (eqToHom (W.ι.preimage_image_eq O).symm)))).op
      (N.presheaf.map (homOfLE (homOfLE_image_preimage_le h (W.ι ''ᵁ O))).op y) =
      N.presheaf.map ((homOfLE (homOfLE_image_preimage_le h (W.ι ''ᵁ O))).op ≫
        (homOfLE (Scheme.Hom.image_mono (X.homOfLE h)
          (leOfHom (eqToHom (W.ι.preimage_image_eq O).symm)))).op) y :=
    (ConcreteCategory.comp_apply _ _ y).symm.trans
      (ConcreteCategory.congr_hom (N.presheaf.map_comp _ _).symm y)
  have hrhs : N.presheaf.map (eqToHom (V.ι.preimage_image_eq (X.homOfLE h ''ᵁ O)).symm).op
      (N.presheaf.map ((Opens.map V.ι.base).map (eqToHom hVa)).op y) =
      N.presheaf.map (((Opens.map V.ι.base).map (eqToHom hVa)).op ≫
        (eqToHom (V.ι.preimage_image_eq (X.homOfLE h ''ᵁ O)).symm).op) y :=
    (ConcreteCategory.comp_apply _ _ y).symm.trans
      (ConcreteCategory.congr_hom (N.presheaf.map_comp _ _).symm y)
  have heq : (homOfLE (homOfLE_image_preimage_le h (W.ι ''ᵁ O))).op ≫
        (homOfLE (Scheme.Hom.image_mono (X.homOfLE h)
          (leOfHom (eqToHom (W.ι.preimage_image_eq O).symm)))).op =
      ((Opens.map V.ι.base).map (eqToHom hVa)).op ≫
        (eqToHom (V.ι.preimage_image_eq (X.homOfLE h ''ᵁ O)).symm).op := Subsingleton.elim _ _
  exact hlhs.trans ((ConcreteCategory.congr_hom (congrArg N.presheaf.map heq) y).trans hrhs.symm)

private theorem gluedChartIso_restrict_app {U : ι → X.Opens} (F : TwistedModule U 1) {W : X.Opens}
    (a : ι) (ha : W ≤ U a) (O : W.toScheme.Opens)
    (hVa : (U a).ι ''ᵁ (X.homOfLE ha ''ᵁ O) = W.ι ''ᵁ O) (s0 : Γ(gluedObj F, W.ι ''ᵁ O))
    (x : Γ(((gluedObj F).restrict (U a).ι).restrict (X.homOfLE ha), O))
    (hx : ((gluedObj F).restrictAppIso (U a).ι (X.homOfLE ha ''ᵁ O)).hom
        (((gluedObj F).restrict (U a).ι).restrictAppIso (X.homOfLE ha) O |>.hom x) =
      (gluedObj F).presheaf.map (eqToHom hVa).op s0) :
    ((Scheme.Modules.restrictFunctor (X.homOfLE ha)).map (gluedChartIso F a).hom).app O x =
      ((F.obj a).restrictAppIso (X.homOfLE ha) O).inv
        (((Scheme.Modules.restrictAdjunction (U a).ι).counit.app (F.obj a)).app (X.homOfLE ha ''ᵁ O)
          (((chartPush F a).restrictAppIso (U a).ι (X.homOfLE ha ''ᵁ O)).inv
            ((chartPush F a).presheaf.map (eqToHom hVa).op
              (glueToChart F a (⟨U a, a, rfl⟩ : CoverIdx U).2.choose
                ((⟨U a, a, rfl⟩ : CoverIdx U).2.choose_spec.symm ▸ ((W.ι_image_le O).trans ha))
                (gluedVal s0 ⟨U a, a, rfl⟩))))) := by
  let Wa : CoverIdx U := ⟨U a, a, rfl⟩
  let Oa : (U a).toScheme.Opens := X.homOfLE ha ''ᵁ O
  have hstep : ((Scheme.Modules.restrictFunctor (X.homOfLE ha)).map (gluedChartIso F a).hom).app
        O x =
      ((F.obj a).restrictAppIso (X.homOfLE ha) O).inv
        (((Scheme.Modules.restrictAdjunction (U a).ι).counit.app (F.obj a)).app Oa
          (((chartPush F a).restrictAppIso (U a).ι Oa).inv
            (glueToChart F a Wa.2.choose (Wa.2.choose_spec.symm ▸ (U a).ι_image_le Oa)
              (gluedVal (((gluedObj F).restrictAppIso (U a).ι Oa).hom
                (((gluedObj F).restrict (U a).ι).restrictAppIso (X.homOfLE ha) O |>.hom x))
                Wa)))) := by
    have hrm : ((Scheme.Modules.restrictFunctor (X.homOfLE ha)).map (gluedChartIso F a).hom).app
          O =
        (((gluedObj F).restrict (U a).ι).restrictAppIso (X.homOfLE ha) O).hom ≫
          (gluedChartIso F a).hom.app Oa ≫ ((F.obj a).restrictAppIso (X.homOfLE ha) O).inv := rfl
    have hci : (gluedChartIso F a).hom.app Oa = gluedChartProjApp F a Oa ≫
        ((Scheme.Modules.restrictAdjunction (U a).ι).counit.app (F.obj a)).app Oa := by
      simp only [gluedChartIso, Iso.trans_hom, asIso_hom, Iso.app_hom, Scheme.Modules.Hom.comp_app,
        gluedChartProj_app]
    rw [hrm, hci]
    simp only [gluedChartProjApp, ConcreteCategory.comp_apply]
    rfl
  rw [hstep, hx]
  have hnat := ConcreteCategory.congr_hom
    (glueToChart_naturality F a Wa.2.choose (eqToHom hVa)
      (Wa.2.choose_spec.symm ▸ ((W.ι_image_le O).trans ha))) (gluedVal s0 Wa)
  exact congrArg (fun z ↦ ((F.obj a).restrictAppIso (X.homOfLE ha) O).inv
    (((Scheme.Modules.restrictAdjunction (U a).ι).counit.app (F.obj a)).app Oa
      (((chartPush F a).restrictAppIso (U a).ι Oa).inv z))) hnat.symm

private theorem canRestrictIso_trans_apply (M : X.Modules) (i k : ι)
    (O : (U i ⊓ U k).toScheme.Opens)
    (s : Γ((M.restrict (U k).ι).restrict (X.homOfLE (inf_le_right : U i ⊓ U k ≤ U k)), O)) :
    (M.restrictAppIso (U i).ι (X.homOfLE inf_le_left ''ᵁ O)).hom
      (((M.restrict (U i).ι).restrictAppIso (X.homOfLE inf_le_left) O).hom
        ((((Scheme.Modules.canRestrictIso inf_le_right M ≪≫
          (Scheme.Modules.canRestrictIso inf_le_left M).symm).hom).app O) s)) =
      M.presheaf.map (eqToHom (by simp [← Scheme.Hom.comp_image])).op
        ((M.restrictAppIso (U k).ι (X.homOfLE inf_le_right ''ᵁ O)).hom
          (((M.restrict (U k).ι).restrictAppIso (X.homOfLE inf_le_right) O).hom s)) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.canRestrictIso_hom_app, Scheme.Modules.canRestrictIso_inv_app,
    ConcreteCategory.comp_apply,
    Iso.inv_hom_id_apply]
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
  rfl

private theorem gluedChartIso_comm {U : ι → X.Opens} (F : TwistedModule U 1) (i k : ι) :
    (((toTwistedModuleOne U).obj (gluedObj F)).trans i k).hom ≫
        (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map (gluedChartIso F i).hom =
      (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map (gluedChartIso F k).hom ≫
        (F.trans i k).hom := by
  refine Scheme.Modules.hom_ext _ _ fun O ↦ ConcreteCategory.hom_ext _ _
    fun (s : Γ(((gluedObj F).restrict (U k).ι).restrict
      (X.homOfLE (inf_le_right : U i ⊓ U k ≤ U k)), O)) ↦ ?_
  let V : X.Opens := (U i ⊓ U k).ι ''ᵁ O
  have hVi : (U i).ι ''ᵁ (X.homOfLE (inf_le_left : U i ⊓ U k ≤ U i) ''ᵁ O) = V := by
    simp [V, ← Scheme.Hom.comp_image]
  have hVk : (U k).ι ''ᵁ (X.homOfLE (inf_le_right : U i ⊓ U k ≤ U k) ''ᵁ O) = V := by
    simp [V, ← Scheme.Hom.comp_image]
  have hO' : (U i ⊓ U k).ι ⁻¹ᵁ V = O := (U i ⊓ U k).ι.preimage_image_eq O
  have hVkV : V ≤ U k := ((U i ⊓ U k).ι_image_le O).trans inf_le_right
  have hViV : V ≤ U i := ((U i ⊓ U k).ι_image_le O).trans inf_le_left
  let Wi : CoverIdx U := ⟨U i, i, rfl⟩
  let Wk : CoverIdx U := ⟨U k, k, rfl⟩
  have hVji : V ≤ U Wi.2.choose := Wi.2.choose_spec.symm ▸ hViV
  have hVjk : V ≤ U Wk.2.choose := Wk.2.choose_spec.symm ▸ hVkV
  let s0 : Γ(gluedObj F, V) := (gluedObj F).presheaf.map (eqToHom hVk.symm).op
    (((gluedObj F).restrictAppIso (U k).ι _).hom
      (((gluedObj F).restrict (U k).ι).restrictAppIso (X.homOfLE inf_le_right) O |>.hom s))
  let ti : Γ(chartPush F i, V) := glueToChart F i Wi.2.choose hVji (gluedVal s0 Wi)
  let tk : Γ(chartPush F k, V) := glueToChart F k Wk.2.choose hVjk (gluedVal s0 Wk)
  have hti_tk : glueToChart F i k hVkV tk = ti := by
    change (glueToChart F k Wk.2.choose hVjk ≫ glueToChart F i k hVkV) (gluedVal s0 Wk) = _
    rw [glueToChart_comp F i k Wk.2.choose hVkV hVjk,
      ← glueToChart_comp F i Wi.2.choose Wk.2.choose hVji hVjk, ConcreteCategory.comp_apply,
      ← gluedVal_eq s0 Wi Wk hVjk]
  have hgl : (pushAppIso _ V).hom ((glueLhs F i k).app V ti) =
      (F.trans i k).hom.app ((U i ⊓ U k).ι ⁻¹ᵁ V)
        ((pushAppIso _ V).hom ((pushRestrict inf_le_right (F.obj k)).app V tk)) := by
    have h0 : (glueLhs F i k).app V ti = (glueRhs F i k).app V tk := by
      rw [← hti_tk, ← ConcreteCategory.comp_apply, glueToChart_comp_glueLhs]
    exact congrArg (pushAppIso _ V).hom h0
  have hgl_res := congrArg
    (((F.obj i).restrict (X.homOfLE (inf_le_left : U i ⊓ U k ≤ U i))).presheaf.map
      (eqToHom hO'.symm).op) hgl
  have htr_nat := (NatTrans.naturality_apply (F.trans i k).hom.mapPresheaf (eqToHom hO'.symm).op
    ((pushAppIso _ V).hom ((pushRestrict inf_le_right (F.obj k)).app V tk))).symm
  simp only [Scheme.Modules.mapPresheaf_app, unop_op] at htr_nat
  dsimp only [glueLhs] at hgl_res
  rw [htr_nat, pushRestrict_counit_eq inf_le_left (F.obj i) O hVi ti,
    pushRestrict_counit_eq inf_le_right (F.obj k) O hVk tk] at hgl_res
  let sk : Γ(gluedObj F, (U k).ι ''ᵁ (X.homOfLE (inf_le_right : U i ⊓ U k ≤ U k) ''ᵁ O)) :=
    ((gluedObj F).restrictAppIso (U k).ι _).hom
      (((gluedObj F).restrict (U k).ι).restrictAppIso (X.homOfLE inf_le_right) O |>.hom s)
  have hxi : ((gluedObj F).restrictAppIso (U i).ι _).hom
      (((gluedObj F).restrict (U i).ι).restrictAppIso (X.homOfLE inf_le_left) O |>.hom
        ((((toTwistedModuleOne U).obj (gluedObj F)).trans i k).hom.app O s)) =
      (gluedObj F).presheaf.map (eqToHom hVi).op s0 := by
    change ((gluedObj F).restrictAppIso (U i).ι _).hom
        (((gluedObj F).restrict (U i).ι).restrictAppIso (X.homOfLE inf_le_left) O |>.hom
          ((((Scheme.Modules.canRestrictIso inf_le_right (gluedObj F) ≪≫
            (Scheme.Modules.canRestrictIso inf_le_left (gluedObj F)).symm).hom).app O) s)) =
      (gluedObj F).presheaf.map (eqToHom hVi).op
        ((gluedObj F).presheaf.map (eqToHom hVk.symm).op sk)
    rw [canRestrictIso_trans_apply U (gluedObj F) i k O s]
    exact ((ConcreteCategory.comp_apply ((gluedObj F).presheaf.map (eqToHom hVk.symm).op)
      ((gluedObj F).presheaf.map (eqToHom hVi).op) sk).symm.trans
      (by rw [← (gluedObj F).presheaf.map_comp]; rfl)).symm
  have hxk : ((gluedObj F).restrictAppIso (U k).ι _).hom
      (((gluedObj F).restrict (U k).ι).restrictAppIso (X.homOfLE inf_le_right) O |>.hom s) =
      (gluedObj F).presheaf.map (eqToHom hVk).op s0 := by
    change sk = (gluedObj F).presheaf.map (eqToHom hVk).op
      ((gluedObj F).presheaf.map (eqToHom hVk.symm).op sk)
    rw [← ConcreteCategory.comp_apply, ← (gluedObj F).presheaf.map_comp]
    change sk = (gluedObj F).presheaf.map (𝟙 _) sk
    rw [(gluedObj F).presheaf.map_id, ConcreteCategory.id_apply]
  change ((Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map (gluedChartIso F i).hom).app
      O ((((toTwistedModuleOne U).obj (gluedObj F)).trans i k).hom.app O s) =
    (F.trans i k).hom.app O
      (((Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map (gluedChartIso F k).hom).app
        O s)
  rw [gluedChartIso_restrict_app F i inf_le_left O hVi s0 _ hxi,
    gluedChartIso_restrict_app F k inf_le_right O hVk s0 s hxk]
  exact hgl_res

/-- When `U : ι → X.Opens` is any open family, `toTwistedModuleOne U` is essentially surjective:
every untwisted (`α = 1`) twisted `𝒪_X`-module glues to a global `𝒪_X`-module. -/
theorem essSurj_toTwistedModuleOne : (toTwistedModuleOne U).EssSurj where
  mem_essImage F := ⟨gluedObj F, ⟨TwistedModule.isoMk (gluedChartIso F) (gluedChartIso_comm F)⟩⟩

/-- When `U` is an open cover of `X`, `toTwistedModuleOne U` is an equivalence of categories. -/
theorem isEquivalence_toTwistedModuleOne (hU : IsOpenCover U) :
    (toTwistedModuleOne U).IsEquivalence :=
  have := faithful_toTwistedModuleOne U hU
  have := full_toTwistedModuleOne U hU
  have := essSurj_toTwistedModuleOne U
  Functor.IsEquivalence.mk

/-- Untwisted open-cover descent equivalence `Mod(𝒪_X) ≌ Mod(X, U, 1)` when `U` is an open cover
of `X`. -/
noncomputable def untwistedGluingEquiv (hU : IsOpenCover U) :
    X.Modules ≌ TwistedModule U 1 :=
  have := isEquivalence_toTwistedModuleOne U hU
  (toTwistedModuleOne U).asEquivalence

/-- The forward functor of `untwistedGluingEquiv U hU` is `toTwistedModuleOne U`. -/
@[simp]
theorem untwistedGluingEquiv_functor (hU : IsOpenCover U) :
    (untwistedGluingEquiv U hU).functor = toTwistedModuleOne U := by rfl

/-- The forward functor of `untwistedGluingEquiv` is additive. -/
instance instAdditiveUntwistedGluingEquivFunctor (hU : IsOpenCover U) :
    (untwistedGluingEquiv U hU).functor.Additive :=
  inferInstanceAs (toTwistedModuleOne U).Additive

/-- Triangulated equivalence `D(𝒪_X) ≌ D(X, U, 1)` induced by untwisted open-cover gluing. -/
noncomputable abbrev untwistedDerivedEquiv (hU : IsOpenCover U)
    [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (TwistedModule U 1)] :
    DerivedCategory X.Modules ≌ DerivedCategory (TwistedModule U 1) :=
  (untwistedGluingEquiv U hU).mapDerivedCategory

/-- Triangulated equivalence `D^b(𝒪_X) ≌ D^b(X, U, 1)` induced by untwisted open-cover gluing. -/
noncomputable abbrev untwistedBoundedDerivedEquiv (hU : IsOpenCover U)
    [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (TwistedModule U 1)] :
    DerivedCategory.Bounded X.Modules ≌ DerivedCategory.Bounded (TwistedModule U 1) :=
  (untwistedGluingEquiv U hU).mapBoundedDerivedCategory

end UntwistedGluing

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `Spec (.of ℤ)` with the `Bool`-indexed constant cover:
there exists a nontrivial `2`-cocycle `α ≠ 1` cohomologous to `1`, and `untwistedGluingEquiv`
acts on the nonzero structure sheaf `𝒪_{Spec ℤ}`. -/
theorem nontrivial_twistedModule_specInt_witness :
    ∃ (hU : IsOpenCover (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens)))
      (α : UnitTwoCocycle (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens))),
      α ≠ 1 ∧ IsUnitTwoCohomologous (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens)) α 1 ∧
        ¬ IsZero ((untwistedGluingEquiv (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens)) hU).functor.obj
          (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)) := by
  let X : Scheme.{0} := Spec (.of ℤ)
  let U : Bool → X.Opens := fun _ ↦ ⊤
  have hU : IsOpenCover U := by simp [IsOpenCover, U]
  let u : ∀ i j : Bool, Γ(X, U i ⊓ U j)ˣ := fun i j ↦
    if i = true ∧ j = false then -1 else 1
  refine ⟨hU, unitOneCoboundaryHom U u, ?_, ?_, ?_⟩
  · intro h1
    have hval := congrArg (fun c : UnitTwoCocycle U ↦ (c.1 true false true : Γ(X, (⊤ ⊓ ⊤) ⊓ ⊤))) h1
    simp only [unitOneCoboundaryHom_apply_coe, Subgroup.coe_one, Pi.one_apply, Units.val_one, u,
      ite_true, and_self, Bool.false_eq_true, Bool.true_eq_false, and_false, ite_false,
      map_one, inv_one, mul_one] at hval
    have htop := congrArg (X.presheaf.map (eqToHom (by simp : (⊤ : X.Opens) = (⊤ ⊓ ⊤) ⊓ ⊤)).op) hval
    rw [Scheme.resUnits_coe, Units.val_neg, Units.val_one, map_neg, map_one, map_neg,
      map_one] at htop
    have hZ := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom htop
    rw [map_neg, map_one] at hZ
    exact absurd hZ (by decide)
  · exact (isUnitTwoCohomologous_iff U).mpr ⟨u, by rw [inv_one, mul_one]⟩
  · intro hzero
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    have hmap : (toTwistedModuleOne U).map (𝟙 O) = (toTwistedModuleOne U).map (0 : O ⟶ O) :=
      hzero.eq_of_src _ _
    have hid0 : 𝟙 O = (0 : O ⟶ O) := (faithful_toTwistedModuleOne U hU).map_injective hmap
    have h1 : (1 : Γ(X, ⊤)) = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun φ : O ⟶ O ↦ φ.app ⊤) hid0) (1 : Γ(X, ⊤))
    have hZ := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom h1
    rw [map_one, map_zero] at hZ
    exact one_ne_zero hZ

/-- Negative `[Nontrivial]` witness showing `hU : IsOpenCover U` is essential for
`faithful_toTwistedModuleOne` and `isEquivalence_toTwistedModuleOne`: on `Spec (.of ℤ)` with the
empty open family `U _ = ⊥`, `toTwistedModuleOne U` is not faithful. -/
theorem not_faithful_toTwistedModuleOne_specInt_witness :
    ¬ (toTwistedModuleOne (fun _ : Bool ↦ (⊥ : (Spec (.of ℤ)).Opens))).Faithful := by
  let X : Scheme.{0} := Spec (.of ℤ)
  let U : Bool → X.Opens := fun _ ↦ ⊥
  intro hf
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hmap : (toTwistedModuleOne U).map (𝟙 O) = (toTwistedModuleOne U).map (0 : O ⟶ O) := by
    refine TwistedModule.hom_ext fun i ↦ Scheme.Modules.hom_ext _ _ fun W ↦
      ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    have hbot : (U i).ι ''ᵁ W = ⊥ := le_bot_iff.mp ((U i).ι_image_le W)
    have : Subsingleton Γ(O, (U i).ι ''ᵁ W) := by
      rw [hbot]; exact Module.subsingleton Γ(X, ⊥) Γ(O, ⊥)
    exact (ConcreteCategory.bijective_of_isIso (O.restrictAppIso (U i).ι W).hom).1
      (Subsingleton.elim _ _)
  have hid0 : 𝟙 O = (0 : O ⟶ O) := hf.map_injective hmap
  have h1 : (1 : Γ(X, ⊤)) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun φ : O ⟶ O ↦ φ.app ⊤) hid0) (1 : Γ(X, ⊤))
  have hZ := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom h1
  rw [map_one, map_zero] at hZ
  exact one_ne_zero hZ

end Witnesses

end AlgebraicGeometry
