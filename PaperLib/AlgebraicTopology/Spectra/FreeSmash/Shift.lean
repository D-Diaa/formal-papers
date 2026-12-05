module

public import PaperLib.AlgebraicTopology.Spectra.FreeSmash.Basic

/-!
# Shift Spectra, Mapping-Space Precomposition, and Higher Free Function Spectra

This module constructs the `m`-fold shift functors `sh_m = Hom_S(F_m(S⁰), -)` on symmetric spectra,
their adjunction `F_m(S⁰) ∧_S - ⊣ sh_m`, contravariant mapping-space precomposition
`Map(B, E) ⟶ Map(A, E)` and its compatibility with `levelSmashMappingSpaceAdjunction` and
`unitHomMappingSpaceEquiv`, and explicit level formulas for higher free function spectra
`Hom_S(F_m(K), E)_n ≅ Map_*(K, E_{m+n})`, free mapping spaces `Map(F_m(K), E) ≅ Map_*(K, E_m)`
and `Map(F_m(S⁰), E) ≅ E_m`, and shift spectra `(sh_m E)_n ≅ E_{m+n}`.

## Main declarations

* `TauCeti.SymmetricSpectrum.shift`, `TauCeti.SymmetricSpectrum.freeUnitTensorShiftAdjunction`:
  the `m`-fold shift functor `sh_m = Hom_S(F_m(S⁰), -)` and its left adjoint `F_m(S⁰) ∧_S -`.
* `TauCeti.SymmetricSpectrum.mappingSpacePre`, `TauCeti.SymmetricSpectrum.mappingSpacePreNatTrans`:
  contravariant precomposition `Map(B, E) ⟶ Map(A, E)` on pointed mapping spaces.
* `TauCeti.SymmetricSpectrum.freeInternalHomUnderlyingIso`,
  `TauCeti.SymmetricSpectrum.freeInternalHomLevelIso`,
  `TauCeti.SymmetricSpectrum.freeMappingSpaceIso`,
  `TauCeti.SymmetricSpectrum.freeMappingSpaceNatIso`,
  `TauCeti.SymmetricSpectrum.freeUnitMappingSpaceIso`,
  `TauCeti.SymmetricSpectrum.freeUnitMappingSpaceNatIso`,
  `TauCeti.SymmetricSpectrum.shiftLevelIso`: level isomorphisms for higher free function spectra,
  free mapping spaces, and shift spectra.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

/-! ### Shift spectra, mapping-space precomposition, and higher free function spectra -/

namespace SymmetricSpectrum

open FiniteBijection
open scoped DayFunctor MonObj

/-- The `m`-fold shift functor `sh_m = Hom_S(F_m(S⁰), -)` on `SymmetricSpectrum`. -/
@[expose] noncomputable def shift (m : ℕ) : SymmetricSpectrum ⥤ SymmetricSpectrum :=
  Mod.internalHom ((free m).obj (𝟙_ PointedSSet.{0}))

/-- Definitional expansion of `shift m`. -/
lemma shift_def (m : ℕ) : shift m = Mod.internalHom ((free m).obj (𝟙_ PointedSSet.{0})) := by rfl

/-- Balanced smashing with `F_m(S⁰)` is left adjoint to the `m`-fold shift functor `shift m`. -/
noncomputable def freeUnitTensorShiftAdjunction (m : ℕ) :
    MonoidalCategory.tensorLeft ((free m).obj (𝟙_ PointedSSet.{0})) ⊣ shift m :=
  Mod.internalHomAdjunction ((free m).obj (𝟙_ PointedSSet.{0}))

/-- Definitional expansion of `freeUnitTensorShiftAdjunction m`. -/
lemma freeUnitTensorShiftAdjunction_def (m : ℕ) :
    freeUnitTensorShiftAdjunction m =
      Mod.internalHomAdjunction ((free m).obj (𝟙_ PointedSSet.{0})) := by rfl

/-- Contravariant mapping-space precomposition `Map(B, E) ⟶ Map(A, E)` at level `0`. -/
noncomputable def mappingSpacePre {A B : SymmetricSpectrum} (f : A ⟶ B) (E : SymmetricSpectrum) :
    (mappingSpace B).obj E ⟶ (mappingSpace A).obj E :=
  (((MonoidalClosed.pre f).app E).hom).natTrans.app (mk 0)

/-- Definitional expansion of `mappingSpacePre f E`. -/
lemma mappingSpacePre_def {A B : SymmetricSpectrum} (f : A ⟶ B) (E : SymmetricSpectrum) :
    mappingSpacePre f E = (((MonoidalClosed.pre f).app E).hom).natTrans.app (mk 0) := by rfl

/-- Precomposition along the identity morphism is the identity on `Map(A, E)`. -/
@[simp] lemma mappingSpacePre_id (A E : SymmetricSpectrum) :
    mappingSpacePre (𝟙 A) E = 𝟙 ((mappingSpace A).obj E) := by
  rw [mappingSpacePre_def, MonoidalClosed.pre_id, NatTrans.id_app]; rfl

/-- Contravariant functoriality of `mappingSpacePre` under composition. -/
@[simp, reassoc] lemma mappingSpacePre_comp {A B C : SymmetricSpectrum} (f : A ⟶ B)
    (g : B ⟶ C) (E : SymmetricSpectrum) :
    mappingSpacePre (f ≫ g) E = mappingSpacePre g E ≫ mappingSpacePre f E := by
  rw [mappingSpacePre_def, mappingSpacePre_def, mappingSpacePre_def, MonoidalClosed.pre_map,
    NatTrans.comp_app]; rfl

/-- Naturality of `mappingSpacePre f` in the target spectrum `E`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma mappingSpacePre_naturality {A B : SymmetricSpectrum} (f : A ⟶ B)
    {E F : SymmetricSpectrum} (g : E ⟶ F) :
    mappingSpacePre f E ≫ (mappingSpace A).map g = (mappingSpace B).map g ≫ mappingSpacePre f F :=
  congrArg (fun u : (Mod.internalHom B).obj E ⟶ (Mod.internalHom A).obj F ↦
    u.hom.natTrans.app (mk 0)) (((MonoidalClosed.pre f).naturality g).symm)

/-- Natural transformation `Map(B, -) ⟶ Map(A, -)` induced by precomposition along `f : A ⟶ B`. -/
noncomputable def mappingSpacePreNatTrans {A B : SymmetricSpectrum} (f : A ⟶ B) :
    mappingSpace B ⟶ mappingSpace A :=
  { app E := mappingSpacePre f E, naturality _ _ g := (mappingSpacePre_naturality f g).symm }

/-- Component of `mappingSpacePreNatTrans f` at a spectrum `E`. -/
@[simp] lemma mappingSpacePreNatTrans_app {A B : SymmetricSpectrum} (f : A ⟶ B)
    (E : SymmetricSpectrum) : (mappingSpacePreNatTrans f).app E = mappingSpacePre f E := by rfl

/-- `mappingSpacePreNatTrans` sends identity morphisms to identity natural transformations. -/
@[simp] lemma mappingSpacePreNatTrans_id (A : SymmetricSpectrum) :
    mappingSpacePreNatTrans (𝟙 A) = 𝟙 (mappingSpace A) := by ext E : 2; exact mappingSpacePre_id A E

/-- Contravariant functoriality of `mappingSpacePreNatTrans` under composition. -/
@[simp, reassoc] lemma mappingSpacePreNatTrans_comp {A B C : SymmetricSpectrum}
    (f : A ⟶ B) (g : B ⟶ C) :
    mappingSpacePreNatTrans (f ≫ g) = mappingSpacePreNatTrans g ≫ mappingSpacePreNatTrans f := by
  ext E : 2; exact mappingSpacePre_comp f g E

/-- Compatibility of `mappingSpacePre` with `(levelSmashMappingSpaceAdjunction _).homEquiv.symm`. -/
lemma levelSmashMappingSpaceAdjunction_homEquiv_symm_mappingSpacePre {A B : SymmetricSpectrum}
    (f : A ⟶ B) {L : PointedSSet.{0}} {E : SymmetricSpectrum} (g : L ⟶ (mappingSpace B).obj E) :
    ((levelSmashMappingSpaceAdjunction A).homEquiv L E).symm (g ≫ mappingSpacePre f E) =
      (levelSmashRight L).map f ≫ ((levelSmashMappingSpaceAdjunction B).homEquiv L E).symm g := by
  rw [levelSmashMappingSpaceAdjunction_homEquiv_symm_apply,
    levelSmashMappingSpaceAdjunction_homEquiv_symm_apply]
  apply Mod.Hom.ext; rw [Mod.comp_hom', Mod.ihomHomEquiv_symm_apply_hom,
    Mod.ihomHomEquiv_symm_apply_hom]
  change MonoidalClosed.uncurry (_ ≫ Mod.ihomι A E) =
    (f.hom ▷ (SymmetricSequence.free 0).obj L) ≫ MonoidalClosed.uncurry (_ ≫ Mod.ihomι B E)
  let p : (Mod.internalHom B).obj E ⟶ (Mod.internalHom A).obj E := (MonoidalClosed.pre f).app E
  let αB : (SymmetricSequence.free 0).obj L ⟶ (Mod.ihom B).obj E :=
    ((SymmetricSequence.freeEvaluationAdjunction 0).homEquiv L ((Mod.ihom B).obj E)).symm g
  have hext : ((SymmetricSequence.freeEvaluationAdjunction 0).homEquiv L ((Mod.ihom A).obj E)).symm
      (g ≫ mappingSpacePre f E) = αB ≫ p.hom := by
    apply ((SymmetricSequence.freeEvaluationAdjunction 0).homEquiv L ((Mod.ihom A).obj E)).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
    have hαB := SymmetricSequence.freeι_comp_homEquiv_symm 0 g
    have hrhs : (SymmetricSequence.freeEvaluationAdjunction 0).unit.app L ≫
        ((DayFunctor.equiv FiniteBijection PointedSSet.{0}).functor ⋙
          (CategoryTheory.evaluation FiniteBijection PointedSSet.{0}).obj (mk 0)).map (αB ≫ p.hom) =
        (SymmetricSequence.freeι 0 L ≫ αB.natTrans.app (mk 0)) ≫
          mappingSpacePre f E := by rw [SymmetricSequence.freeEvaluationAdjunction_unit_app]; rfl
    exact (congrArg (· ≫ mappingSpacePre f E) hαB.symm).trans hrhs.symm
  have hp : p.hom ≫ Mod.ihomι A E = Mod.ihomι B E ≫ (MonoidalClosed.pre f.hom).app E.X :=
    Mod.pre_app_hom_comp_ihomι f E
  rw [hext, Category.assoc, hp, ← Category.assoc, MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_natural_left]

/-- Compatibility of `mappingSpacePre` with `(levelSmashMappingSpaceAdjunction _).homEquiv`. -/
@[simp↓] lemma levelSmashMappingSpaceAdjunction_homEquiv_map_comp {A B : SymmetricSpectrum}
    (f : A ⟶ B) {L : PointedSSet.{0}} {E : SymmetricSpectrum} (h : (levelSmash B).obj L ⟶ E) :
    (levelSmashMappingSpaceAdjunction A).homEquiv L E ((levelSmashRight L).map f ≫ h) =
      (levelSmashMappingSpaceAdjunction B).homEquiv L E h ≫ mappingSpacePre f E := by
  apply ((levelSmashMappingSpaceAdjunction A).homEquiv L E).symm.injective
  rw [Equiv.symm_apply_apply,
    levelSmashMappingSpaceAdjunction_homEquiv_symm_mappingSpacePre, Equiv.symm_apply_apply]

/-- Naturality of `X ∧ S⁰ ≅ X` with respect to `levelSmashRight`. -/
@[reassoc] lemma levelSmashRight_map_comp_levelSmashUnitIso_hom {A B : SymmetricSpectrum}
    (f : A ⟶ B) : (levelSmashRight (𝟙_ PointedSSet.{0})).map f ≫ (levelSmashUnitIso B).hom =
      (levelSmashUnitIso A).hom ≫ f := by
  apply Mod.Hom.ext; apply DayFunctor.hom_ext; apply NatTrans.ext; funext ⟨n⟩
  rw [← cancel_epi (SymmetricSequence.tensorFreeZeroι A.X (𝟙_ PointedSSet.{0}) n)]
  change SymmetricSequence.tensorFreeZeroι A.X (𝟙_ PointedSSet.{0}) n ≫
      (f.hom ▷ (SymmetricSequence.free 0).obj (𝟙_ PointedSSet.{0})).natTrans.app
        (mk n) ≫ (evaluation n).map (levelSmashUnitIso B).hom =
    (SymmetricSequence.tensorFreeZeroι A.X (𝟙_ PointedSSet.{0}) n ≫
      (evaluation n).map (levelSmashUnitIso A).hom) ≫ f.hom.natTrans.app (mk n)
  rw [← Category.assoc, ← SymmetricSequence.tensorFreeZeroι_naturality_left f.hom _ n,
    Category.assoc, tensorFreeZeroι_comp_levelSmashUnitIso_hom B n,
    tensorFreeZeroι_comp_levelSmashUnitIso_hom A n, rightUnitor_naturality]

/-- On `S⁰`-vertices, `mappingSpacePre f E` corresponds to precomposition with `f : A ⟶ B`. -/
@[simp↓] lemma unitHomMappingSpaceEquiv_comp_mappingSpacePre {A B E : SymmetricSpectrum} (f : A ⟶ B)
    (g : 𝟙_ PointedSSet.{0} ⟶ (mappingSpace B).obj E) :
    unitHomMappingSpaceEquiv A E (g ≫ mappingSpacePre f E) =
      f ≫ unitHomMappingSpaceEquiv B E g := by
  rw [unitHomMappingSpaceEquiv_apply, unitHomMappingSpaceEquiv_apply,
    levelSmashMappingSpaceAdjunction_homEquiv_symm_mappingSpacePre]
  have h : (levelSmashUnitIso A).inv ≫ (levelSmashRight (𝟙_ PointedSSet.{0})).map f =
      f ≫ (levelSmashUnitIso B).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact levelSmashRight_map_comp_levelSmashUnitIso_hom f
  rw [← Category.assoc, h, Category.assoc]

/-- Inverse `unitHomMappingSpaceEquiv` intertwines `mappingSpacePre f E` with precomposition by
`f`. -/
@[simp↓] lemma unitHomMappingSpaceEquiv_symm_comp {A B E : SymmetricSpectrum} (f : A ⟶ B)
    (h : B ⟶ E) : (unitHomMappingSpaceEquiv B E).symm h ≫ mappingSpacePre f E =
      (unitHomMappingSpaceEquiv A E).symm (f ≫ h) := by
  apply (unitHomMappingSpaceEquiv A E).injective
  rw [unitHomMappingSpaceEquiv_comp_mappingSpacePre, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Underlying symmetric-sequence isomorphism `Hom_S(F_m(K), -) ⋙ forget ≅ forget ⋙ Sh_m^K`. -/
noncomputable def freeInternalHomUnderlyingIso (m : ℕ) (K : PointedSSet.{0}) :
    Mod.internalHom ((free m).obj K) ⋙ Mod.forget SymmetricSequence.sphere ≅
      Mod.forget SymmetricSequence.sphere ⋙ SymmetricSequence.shiftedIhom m K :=
  Mod.ihomFreeIso ((SymmetricSequence.free m).obj K) ≪≫
    Functor.isoWhiskerLeft (Mod.forget SymmetricSequence.sphere) (SymmetricSequence.freeIhomIso m K)

/-- Level isomorphism `Hom_S(F_m(K), E)_n ≅ Map_*(K, E_{m+n})` for higher free function spectra. -/
noncomputable def freeInternalHomLevelIso (m : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum)
    (n : ℕ) : (evaluation n).obj ((Mod.internalHom ((free m).obj K)).obj E) ≅
      (ihom K).obj ((evaluation (m + n)).obj E) :=
  ((DayFunctor.equiv FiniteBijection PointedSSet.{0}).functor.mapIso
    ((freeInternalHomUnderlyingIso m K).app E)).app (mk n)

/-- Forward morphism formula for `freeInternalHomLevelIso m K E n`. -/
lemma freeInternalHomLevelIso_hom (m : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum) (n : ℕ) :
    (freeInternalHomLevelIso m K E n).hom =
      ((Mod.ihomFreeIso ((SymmetricSequence.free m).obj K)).hom.app E).natTrans.app
          (mk n) ≫ (SymmetricSequence.freeIhomLevelIso m K E.X n).hom :=
  congrArg
    (((Mod.ihomFreeIso ((SymmetricSequence.free m).obj K)).hom.app E).natTrans.app (mk n) ≫ ·)
    (SymmetricSequence.freeIhomIso_hom_app_natTrans_app m K E.X n)

/-- Explicit formula for `freeInternalHomLevelIso` via `Mod.ihomι`, `π`, and `freeι m K`. -/
lemma freeInternalHomLevelIso_hom_eq_ihomι_comp_π_comp_pre (m : ℕ) (K : PointedSSet.{0})
    (E : SymmetricSpectrum) (n : ℕ) : (freeInternalHomLevelIso m K E n).hom =
      (Mod.ihomι ((free m).obj K) E).natTrans.app (mk n) ≫
        DayFunctor.π ((free m).obj K).X E.X (mk n) (mk m) ≫
        (MonoidalClosed.pre (freeι m K)).app ((evaluation (m + n)).obj E) := by
  let ι : (Mod.ihom ((free m).obj K)).obj E ⟶
      (DayFunctor.internalHom ((free m).obj K).X).obj E.X := Mod.ihomι ((free m).obj K) E
  let p : (DayFunctor.internalHom ((free m).obj K).X).obj E.X ⟶
      (DayFunctor.internalHom ((SymmetricSequence.free m).obj K)).obj E.X :=
    (MonoidalClosed.pre (freeModι SymmetricSequence.sphere ((SymmetricSequence.free m).obj K))).app
      E.X
  have hp : p.natTrans.app (mk n) ≫ DayFunctor.π ((SymmetricSequence.free m).obj K) E.X
        (mk n) (mk m) =
      DayFunctor.π ((free m).obj K).X E.X (mk n) (mk m) ≫
        (MonoidalClosed.pre ((freeModι SymmetricSequence.sphere
          ((SymmetricSequence.free m).obj K)).natTrans.app (mk m))).app
          ((evaluation (m + n)).obj E) :=
    SymmetricSequence.dayPre_app_natTrans_app_comp_π
      (freeModι SymmetricSequence.sphere ((SymmetricSequence.free m).obj K)) E.X
      (mk n) (mk m)
  have h0 : (freeInternalHomLevelIso m K E n).hom = ι.natTrans.app (mk n) ≫
      (p.natTrans.app (mk n) ≫ DayFunctor.π ((SymmetricSequence.free m).obj K) E.X (mk n) (mk m)) ≫
      (MonoidalClosed.pre (SymmetricSequence.freeι m K)).app ((evaluation (m + n)).obj E) := by
    rw [freeInternalHomLevelIso_hom, Mod.ihomFreeIso_hom_app, DayFunctor.comp_natTrans,
      NatTrans.comp_app, SymmetricSequence.freeIhomLevelIso_hom,
      SymmetricSequence.freeIhomLevelHom_def]; rfl
  rw [h0, hp, Category.assoc]
  have h := congrArg (fun g ↦ (MonoidalClosed.pre g).app ((evaluation (m + n)).obj E))
    (freeι_eq m K)
  rw [MonoidalClosed.pre_map, NatTrans.comp_app] at h
  exact congrArg (ι.natTrans.app (mk n) ≫
    DayFunctor.π ((free m).obj K).X E.X (mk n) (mk m) ≫ ·) h.symm

/-- Uncurrying `(freeInternalHomLevelIso m K E n).hom` evaluates on `freeι m K` in degree `m`. -/
lemma uncurry_freeInternalHomLevelIso_hom (m : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum)
    (n : ℕ) : MonoidalClosed.uncurry (freeInternalHomLevelIso m K E n).hom =
      freeι m K ▷ (evaluation n).obj ((Mod.internalHom ((free m).obj K)).obj E) ≫
        (DayFunctor.η ((free m).obj K).X ((Mod.ihom ((free m).obj K)).obj E)).app (mk m, mk n) ≫
        (MonoidalClosed.uncurry (Mod.ihomι ((free m).obj K) E)).natTrans.app
          (mk (m + n)) := by
  let ι : (Mod.ihom ((free m).obj K)).obj E ⟶
      (DayFunctor.internalHom ((free m).obj K).X).obj E.X := Mod.ihomι ((free m).obj K) E
  have h0 : (freeInternalHomLevelIso m K E n).hom = (ι.natTrans.app (mk n) ≫
        DayFunctor.π ((free m).obj K).X E.X (mk n) (mk m)) ≫
      (MonoidalClosed.pre (freeι m K)).app ((evaluation (m + n)).obj E) := by
    rw [Category.assoc]; exact freeInternalHomLevelIso_hom_eq_ihomι_comp_π_comp_pre m K E n
  rw [h0, MonoidalClosed.uncurry_pre_app]
  exact congrArg (freeι m K ▷ _ ≫ ·) (DayFunctor.η_app_comp_uncurry_natTrans_app
    (F := ((free m).obj K).X) ι (mk m) (mk n)).symm

/-- Naturality of `freeInternalHomLevelIso` in `E`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma freeInternalHomLevelIso_hom_naturality (m : ℕ) (K : PointedSSet.{0})
    {E F : SymmetricSpectrum} (f : E ⟶ F) (n : ℕ) :
    (evaluation n).map ((Mod.internalHom ((free m).obj K)).map f) ≫
        (freeInternalHomLevelIso m K F n).hom = (freeInternalHomLevelIso m K E n).hom ≫
        (ihom K).map ((evaluation (m + n)).map f) :=
  congrArg (fun g ↦ g.natTrans.app (mk n)) ((freeInternalHomUnderlyingIso m K).hom.naturality f)

/-- `Σ_n`-equivariance of `freeInternalHomLevelIso` for `σ : mk n ⟶ mk n'`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma map_comp_freeInternalHomLevelIso_hom (m : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum)
    {n n' : ℕ} (σ : mk n ⟶ mk n') :
    ((Mod.internalHom ((free m).obj K)).obj E).X.functor.map σ ≫
        (freeInternalHomLevelIso m K E n').hom = (freeInternalHomLevelIso m K E n).hom ≫
        (ihom K).map (E.X.functor.map (mk m ◁ σ)) :=
  ((freeInternalHomUnderlyingIso m K).hom.app E).natTrans.naturality σ

/-- Contravariant naturality of `freeInternalHomLevelIso` along `f : K ⟶ K'`. -/
@[reassoc] lemma freeInternalHomLevelIso_hom_naturality_left (m : ℕ) {K K' : PointedSSet.{0}}
    (f : K ⟶ K') (E : SymmetricSpectrum) (n : ℕ) :
    (evaluation n).map ((MonoidalClosed.pre ((free m).map f)).app E) ≫
        (freeInternalHomLevelIso m K E n).hom = (freeInternalHomLevelIso m K' E n).hom ≫
        (MonoidalClosed.pre f).app ((evaluation (m + n)).obj E) := by
  have h' := congrArg (· ≫ (SymmetricSequence.freeIhomLevelIso m K E.X n).hom)
    (congrArg (fun g ↦ g.natTrans.app (mk n))
      (Mod.ihomFreeIso_hom_naturality_left ((SymmetricSequence.free m).map f) E))
  simp only at h'; rw [freeInternalHomLevelIso_hom, freeInternalHomLevelIso_hom]
  exact h'.trans (congrArg
    (fun g ↦ ((Mod.ihomFreeIso ((SymmetricSequence.free m).obj K')).hom.app E).natTrans.app
      (mk n) ≫ g)
    (SymmetricSequence.freeIhomLevelIso_hom_naturality_left m f E.X n))

/-- At `m = 0`, `freeInternalHomLevelIso` composed with `(λ_ _).hom` equals `cotensorLevelIso`. -/
@[reassoc] lemma freeInternalHomLevelIso_zero_comp_map_leftUnitor (K : PointedSSet.{0})
    (E : SymmetricSpectrum) (n : ℕ) : (freeInternalHomLevelIso 0 K E n).hom ≫
      (ihom K).map (E.X.functor.map (λ_ (mk n)).hom) = (cotensorLevelIso K E n).hom := by
  let c0 : (evaluation n).obj ((Mod.internalHom ((free 0).obj K)).obj E) ⟶
      ((DayFunctor.internalHom ((SymmetricSequence.free 0).obj K)).obj E.X).functor.obj
        (mk n) :=
    ((Mod.ihomFreeIso ((SymmetricSequence.free 0).obj K)).hom.app E).natTrans.app (mk n)
  have h1 : (freeInternalHomLevelIso 0 K E n).hom =
      c0 ≫ (SymmetricSequence.freeIhomLevelIso 0 K E.X n).hom := freeInternalHomLevelIso_hom 0 K E n
  have h2 : (cotensorLevelIso K E n).hom =
      c0 ≫ (SymmetricSequence.freeZeroIhomLevelIso K E.X n).hom := cotensorLevelIso_hom K E n
  rw [h1, h2, Category.assoc, SymmetricSequence.freeIhomLevelIso_zero_comp_map_leftUnitor]

/-- Pointed mapping-space isomorphism `Map(F_m(K), E) ≅ Map_*(K, E_m)` (`n = 0` case). -/
noncomputable def freeMappingSpaceIso (m : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum) :
    (mappingSpace ((free m).obj K)).obj E ≅ (ihom K).obj ((evaluation m).obj E) :=
  freeInternalHomLevelIso m K E 0

/-- Definitional identification of `freeMappingSpaceIso m K E` with the `n = 0` case of
`freeInternalHomLevelIso`. -/
lemma freeMappingSpaceIso_eq (m : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum) :
    freeMappingSpaceIso m K E = freeInternalHomLevelIso m K E 0 := by rfl

/-- Naturality of `freeMappingSpaceIso m K` in the target spectrum `E`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma freeMappingSpaceIso_hom_naturality (m : ℕ) (K : PointedSSet.{0})
    {E F : SymmetricSpectrum} (f : E ⟶ F) :
    (mappingSpace ((free m).obj K)).map f ≫ (freeMappingSpaceIso m K F).hom =
      (freeMappingSpaceIso m K E).hom ≫ (ihom K).map ((evaluation m).map f) :=
  freeInternalHomLevelIso_hom_naturality m K f 0

/-- Natural isomorphism of functors `Map(F_m(K), -) ≅ ev_m ⋙ Map_*(K, -)`. -/
noncomputable def freeMappingSpaceNatIso (m : ℕ) (K : PointedSSet.{0}) :
    mappingSpace ((free m).obj K) ≅ evaluation m ⋙ ihom K :=
  NatIso.ofComponents (freeMappingSpaceIso m K) fun f ↦ freeMappingSpaceIso_hom_naturality m K f

/-- Forward component of `freeMappingSpaceNatIso m K` at `E`. -/
@[simp] lemma freeMappingSpaceNatIso_hom_app (m : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum) :
    (freeMappingSpaceNatIso m K).hom.app E = (freeMappingSpaceIso m K E).hom := by rfl

/-- Inverse component of `freeMappingSpaceNatIso m K` at `E`. -/
@[simp] lemma freeMappingSpaceNatIso_inv_app (m : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum) :
    (freeMappingSpaceNatIso m K).inv.app E = (freeMappingSpaceIso m K E).inv := by rfl

/-- Contravariant naturality of `freeMappingSpaceIso` along `f : K ⟶ K'`. -/
@[reassoc] lemma mappingSpacePre_comp_freeMappingSpaceIso_hom (m : ℕ) {K K' : PointedSSet.{0}}
    (f : K ⟶ K') (E : SymmetricSpectrum) :
    mappingSpacePre ((free m).map f) E ≫ (freeMappingSpaceIso m K E).hom =
      (freeMappingSpaceIso m K' E).hom ≫ (MonoidalClosed.pre f).app ((evaluation m).obj E) :=
  freeInternalHomLevelIso_hom_naturality_left m f E 0

/-- Uncurried formula for `g : L ⟶ Map(F_m(K), E)` postcomposed with `freeMappingSpaceIso`. -/
lemma uncurry_comp_freeMappingSpaceIso_hom (m : ℕ) (K : PointedSSet.{0})
    {L : PointedSSet.{0}} {E : SymmetricSpectrum} (g : L ⟶ (mappingSpace ((free m).obj K)).obj E) :
    MonoidalClosed.uncurry (g ≫ (freeMappingSpaceIso m K E).hom) =
      freeι m K ▷ L ≫ SymmetricSequence.tensorFreeZeroι ((free m).obj K).X L m ≫ (evaluation m).map
          (((levelSmashMappingSpaceAdjunction ((free m).obj K)).homEquiv L E).symm g) := by
  let H : SymmetricSequence.{0} := (Mod.ihom ((free m).obj K)).obj E
  let g' : L ⟶ H.functor.obj (mk 0) := g
  have hun : MonoidalClosed.uncurry (g ≫ (freeMappingSpaceIso m K E).hom) =
      (K ◁ g') ≫ freeι m K ▷ H.functor.obj (mk 0) ≫
        (DayFunctor.η ((free m).obj K).X H).app (mk m, mk 0) ≫
        (MonoidalClosed.uncurry (Mod.ihomι ((free m).obj K) E)).natTrans.app
          (mk m) := by
    rw [MonoidalClosed.uncurry_natural_left, freeMappingSpaceIso_eq]
    exact congrArg ((K ◁ g) ≫ ·) (uncurry_freeInternalHomLevelIso_hom m K E 0)
  rw [hun, levelSmashMappingSpaceAdjunction_homEquiv_symm_apply]
  let α : (SymmetricSequence.free 0).obj L ⟶ H :=
    ((SymmetricSequence.freeEvaluationAdjunction 0).homEquiv L H).symm g
  have hα : SymmetricSequence.freeι 0 L ≫ α.natTrans.app (mk 0) = g' :=
    SymmetricSequence.freeι_comp_homEquiv_symm 0 g
  have hρ := SymmetricSequence.η_app_comp_map_rightUnitor
    ((free m).obj K).X ((SymmetricSequence.free 0).obj L) m
  have hrhs : freeι m K ▷ L ≫ SymmetricSequence.tensorFreeZeroι ((free m).obj K).X L m ≫
      (evaluation m).map ((Mod.ihomHomEquiv ((free m).obj K) ((SymmetricSequence.free 0).obj L)
        E).symm α) =
      freeι m K ▷ L ≫ (((free m).obj K).X.functor.obj (mk m) ◁ SymmetricSequence.freeι 0 L) ≫
        ((DayFunctor.η ((free m).obj K).X ((SymmetricSequence.free 0).obj L)).app (mk m, mk 0) ≫
          (((free m).obj K).X ⊗ (SymmetricSequence.free 0).obj L).functor.map (ρ_ (mk m)).hom) ≫
        (((free m).obj K).X ◁ α).natTrans.app (mk m ⊗ mk 0) ≫
        (MonoidalClosed.uncurry (Mod.ihomι ((free m).obj K) E)).natTrans.app
          (mk m) := by
    change freeι m K ▷ L ≫ SymmetricSequence.tensorFreeZeroι ((free m).obj K).X L m ≫
        (((Mod.ihomHomEquiv ((free m).obj K) ((SymmetricSequence.free 0).obj L) E).symm
          α).hom).natTrans.app (mk m) = _
    rw [Mod.ihomHomEquiv_symm_apply_hom, SymmetricSequence.tensorFreeZeroι_def,
      MonoidalClosed.uncurry_natural_left]
    simp only [DayFunctor.comp_natTrans, NatTrans.comp_app, Category.assoc]; rfl
  rw [hrhs, hρ, DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc,
    ← whiskerLeft_comp_assoc, hα, whisker_exchange_assoc]

/-- Generalization of `uncurry_comp_freeMappingSpaceIso_hom` along `f : F_m(K) ⟶ B`. -/
lemma uncurry_comp_mappingSpacePre_comp_freeMappingSpaceIso_hom (m : ℕ) {K L : PointedSSet.{0}}
    {B E : SymmetricSpectrum} (f : (free m).obj K ⟶ B) (g : L ⟶ (mappingSpace B).obj E) :
    MonoidalClosed.uncurry (g ≫ mappingSpacePre f E ≫ (freeMappingSpaceIso m K E).hom) =
      ((freeEvaluationAdjunction m).homEquiv K B f) ▷ L ≫
        SymmetricSequence.tensorFreeZeroι B.X L m ≫
        (evaluation m).map (((levelSmashMappingSpaceAdjunction B).homEquiv L E).symm g) := by
  rw [← Category.assoc, uncurry_comp_freeMappingSpaceIso_hom,
    levelSmashMappingSpaceAdjunction_homEquiv_symm_mappingSpacePre, (evaluation m).map_comp,
    Adjunction.homEquiv_unit, freeEvaluationAdjunction_unit_app, comp_whiskerRight_assoc]
  exact congrArg (freeι m K ▷ L ≫ ·) (SymmetricSequence.tensorFreeZeroι_naturality_left_assoc f.hom
    L m ((evaluation m).map (((levelSmashMappingSpaceAdjunction B).homEquiv L E).symm g))).symm

/-- Pointed mapping-space isomorphism `Map(F_m(S⁰), E) ≅ E_m` out of `F_m(S⁰)`. -/
noncomputable def freeUnitMappingSpaceIso (m : ℕ) (E : SymmetricSpectrum) :
    (mappingSpace ((free m).obj (𝟙_ PointedSSet.{0}))).obj E ≅ (evaluation m).obj E :=
  freeMappingSpaceIso m (𝟙_ PointedSSet.{0}) E ≪≫
    MonoidalClosed.unitIsoSelf (X := (evaluation m).obj E)

/-- Forward morphism formula for `freeUnitMappingSpaceIso m E`. -/
lemma freeUnitMappingSpaceIso_hom (m : ℕ) (E : SymmetricSpectrum) :
    (freeUnitMappingSpaceIso m E).hom = (freeMappingSpaceIso m (𝟙_ PointedSSet.{0}) E).hom ≫
      (MonoidalClosed.unitIsoSelf (X := (evaluation m).obj E)).hom := by rfl

/-- Naturality of `freeUnitMappingSpaceIso m` in the target spectrum `E`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma freeUnitMappingSpaceIso_hom_naturality (m : ℕ) {E F : SymmetricSpectrum} (f : E ⟶ F) :
    (mappingSpace ((free m).obj (𝟙_ PointedSSet.{0}))).map f ≫ (freeUnitMappingSpaceIso m F).hom =
      (freeUnitMappingSpaceIso m E).hom ≫ (evaluation m).map f := by
  rw [freeUnitMappingSpaceIso_hom, freeUnitMappingSpaceIso_hom, ← Category.assoc,
    freeMappingSpaceIso_hom_naturality m (𝟙_ PointedSSet.{0}) f, Category.assoc, Category.assoc]
  exact congrArg _ (MonoidalClosed.unitNatIso.inv.naturality ((evaluation m).map f))

/-- Natural isomorphism of functors `Map(F_m(S⁰), -) ≅ evaluation m`. -/
noncomputable def freeUnitMappingSpaceNatIso (m : ℕ) :
    mappingSpace ((free m).obj (𝟙_ PointedSSet.{0})) ≅ evaluation m :=
  NatIso.ofComponents (freeUnitMappingSpaceIso m) fun f ↦ freeUnitMappingSpaceIso_hom_naturality m f

/-- Forward component of `freeUnitMappingSpaceNatIso m` at `E`. -/
@[simp] lemma freeUnitMappingSpaceNatIso_hom_app (m : ℕ) (E : SymmetricSpectrum) :
    (freeUnitMappingSpaceNatIso m).hom.app E = (freeUnitMappingSpaceIso m E).hom := by rfl

/-- Inverse component of `freeUnitMappingSpaceNatIso m` at `E`. -/
@[simp] lemma freeUnitMappingSpaceNatIso_inv_app (m : ℕ) (E : SymmetricSpectrum) :
    (freeUnitMappingSpaceNatIso m).inv.app E = (freeUnitMappingSpaceIso m E).inv := by rfl

/-- Level isomorphism `(sh_m E)_n ≅ E_{m+n}` for the `m`-fold shift spectrum `shift m`. -/
noncomputable def shiftLevelIso (m : ℕ) (E : SymmetricSpectrum) (n : ℕ) :
    (evaluation n).obj ((shift m).obj E) ≅ (evaluation (m + n)).obj E :=
  freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) E n ≪≫
    MonoidalClosed.unitIsoSelf (X := (evaluation (m + n)).obj E)

/-- Forward morphism formula for `shiftLevelIso m E n`. -/
lemma shiftLevelIso_hom (m : ℕ) (E : SymmetricSpectrum) (n : ℕ) :
    (shiftLevelIso m E n).hom = (freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) E n).hom ≫
      (MonoidalClosed.unitIsoSelf (X := (evaluation (m + n)).obj E)).hom := by rfl

/-- Naturality of `shiftLevelIso m · n` in the spectrum `E`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma shiftLevelIso_hom_naturality (m : ℕ) {E F : SymmetricSpectrum} (f : E ⟶ F) (n : ℕ) :
    (evaluation n).map ((shift m).map f) ≫ (shiftLevelIso m F n).hom =
      (shiftLevelIso m E n).hom ≫ (evaluation (m + n)).map f := by
  have h1 := freeInternalHomLevelIso_hom_naturality m (𝟙_ PointedSSet.{0}) f n
  have h2 := MonoidalClosed.unitNatIso.inv.naturality ((evaluation (m + n)).map f)
  change (evaluation n).map ((Mod.internalHom ((free m).obj (𝟙_ PointedSSet.{0}))).map f) ≫
      ((freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) F n).hom ≫
        (MonoidalClosed.unitIsoSelf (X := (evaluation (m + n)).obj F)).hom) =
    ((freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) E n).hom ≫
      (MonoidalClosed.unitIsoSelf (X := (evaluation (m + n)).obj E)).hom) ≫
        (evaluation (m + n)).map f
  rw [← Category.assoc, h1, Category.assoc, Category.assoc]
  exact congrArg _ h2

/-- `Σ_n`-equivariance of `shiftLevelIso` for a bijection `σ : mk n ⟶ mk n'`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma map_comp_shiftLevelIso_hom (m : ℕ) (E : SymmetricSpectrum) {n n' : ℕ} (σ : mk n ⟶ mk n') :
    ((shift m).obj E).X.functor.map σ ≫ (shiftLevelIso m E n').hom =
      (shiftLevelIso m E n).hom ≫ E.X.functor.map (mk m ◁ σ) := by
  have h1 := map_comp_freeInternalHomLevelIso_hom m (𝟙_ PointedSSet.{0}) E σ
  have h2 := MonoidalClosed.unitNatIso.inv.naturality (E.X.functor.map (mk m ◁ σ))
  change ((Mod.internalHom ((free m).obj (𝟙_ PointedSSet.{0}))).obj E).X.functor.map σ ≫
      ((freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) E n').hom ≫
        (MonoidalClosed.unitIsoSelf (X := E.X.functor.obj (mk m ⊗ mk n'))).hom) =
    ((freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) E n).hom ≫
      (MonoidalClosed.unitIsoSelf (X := E.X.functor.obj (mk m ⊗ mk n))).hom) ≫
        E.X.functor.map (mk m ◁ σ)
  rw [← Category.assoc, h1, Category.assoc, Category.assoc]
  exact congrArg _ h2

end SymmetricSpectrum

end TauCeti
