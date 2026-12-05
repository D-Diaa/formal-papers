module

public import PaperLib.AlgebraicGeometry.DerivedCategory.BalmerReconstruction.Support
public import PaperLib.AlgebraicGeometry.DerivedCategory.PerfectComplex

/-!
# Balmer Sheaf Reconstruction and Scheme-Isomorphism Converse

Layer 3 scheme reconstruction building on
`PaperLib.AlgebraicGeometry.DerivedCategory.BalmerReconstruction.Support` (which also exports
homological support, Thomason classification, topological reconstruction, and Bökstedt's affine
bijection): reduced-scheme section determination, Balmer unit-endomorphism rings `balmerEndRing`,
sheafification universal property `IsBalmerSheafReconstruction`, Balmer's scheme reconstruction
theorem `nonempty_schemeIso_of_isBalmerSheafReconstruction`, the unconditional scheme-isomorphism
converse on `DerivedCategory` and `derivedPerfect` together with full `iff` companions, and
unconditional `Spec (.of ℚ)` / `PeriodicVectorCat ℚ` positive and negative sheaf-reconstruction
witnesses.

## Main declarations

* `AlgebraicGeometry.eq_of_basicOpen_sub_eq_bot`, `AlgebraicGeometry.basicOpen_sub_eq_bot_iff`,
  `AlgebraicGeometry.balmerOpenTrW`, `AlgebraicGeometry.balmerEndRing`,
  `AlgebraicGeometry.balmerEndRingMap`, `AlgebraicGeometry.balmerEndRingEquiv`,
  `AlgebraicGeometry.IsBalmerEndCompatible`, `AlgebraicGeometry.IsBalmerSheafification`,
  `AlgebraicGeometry.IsBalmerSheafReconstruction`,
  `AlgebraicGeometry.nonempty_schemeIso_of_isBalmerSheafReconstruction`.
* `AlgebraicGeometry.Scheme.Modules.pullbackEquivOfIso`,
  `AlgebraicGeometry.Scheme.Modules.homologicalSupport_pullback_mapHomologicalComplex`,
  `AlgebraicGeometry.Scheme.Modules.derivedEquivOfSchemeIso`,
  `AlgebraicGeometry.Scheme.Modules.derivedPerfect_derivedEquivOfSchemeIso_iff`,
  `AlgebraicGeometry.Scheme.Modules.derivedPerfectEquivOfSchemeIso`,
  `AlgebraicGeometry.HasTensorTriangulatedEquiv`,
  `AlgebraicGeometry.nonempty_derivedPerfectEquiv_of_schemeIso`,
  `AlgebraicGeometry.nonempty_schemeIso_iff_hasTensorTriangulatedEquiv`,
  `AlgebraicGeometry.nonempty_schemeIso_iff_of_functorial`.
* `AlgebraicGeometry.isBalmerSheafReconstruction_specRat_periodicVectorCat`,
  `AlgebraicGeometry.not_isBalmerSheafReconstruction_const_univ_specRat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.Pretriangulated Opposite TopologicalSpace ZeroObject
open scoped AlgebraicGeometry

universe u v u₁ v₁ u₂ v₂ w w₁ w₂

/-! ### 1. Reduced-Scheme Section Determination and Balmer Sheaf Reconstruction -/
namespace AlgebraicGeometry
section ReducedSectionDetermination
variable {X : Scheme.{u}}
/-- On any reduced scheme `X`, `X.basicOpen (f - g) = ⊥` implies `f = g`. -/
theorem eq_of_basicOpen_sub_eq_bot [IsReduced X] {U : X.Opens} {f g : Γ(X, U)}
    (h : X.basicOpen (f - g) = ⊥) : f = g := sub_eq_zero.mp (eq_zero_of_basicOpen_eq_bot (f - g) h)

/-- On any reduced scheme `X`, `X.basicOpen (f - g) = ⊥ ↔ f = g`. -/
theorem basicOpen_sub_eq_bot_iff [IsReduced X] {U : X.Opens} (f g : Γ(X, U)) :
    X.basicOpen (f - g) = ⊥ ↔ f = g := ⟨eq_of_basicOpen_sub_eq_bot, fun h ↦ by subst h; simp⟩
end ReducedSectionDetermination

section BalmerSheafReconstruction
variable (C : Type u₁) [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [MonoidalCategory C]

/-- Morphism class inverted in the Verdier quotient at an open `U` of `BalmerSpectrum C`. -/
abbrev balmerOpenTrW (U : Opens (BalmerSpectrum C)) : MorphismProperty C :=
  (BalmerSpectrum.openKernel (U : Set (BalmerSpectrum C))).trW

/-- The **Balmer unit-endomorphism ring** $\mathrm{End}_{C / \mathrm{openKernel}(U)}(\mathbf{1})$
attached to an open `U` of `BalmerSpectrum C` via Verdier localization at `openKernel U`. -/
abbrev balmerEndRing (U : Opens (BalmerSpectrum C)) : Type (max u₁ v₁) :=
  End ((balmerOpenTrW C U).Q.obj (𝟙_ C))

variable {C}
private lemma eqToHom_conj_eq {C₁ : Type*} [Category C₁] {X Y : C₁} {f g : X ⟶ Y}
    (h : f = eqToHom rfl ≫ g ≫ eqToHom rfl) : f = g := by
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h

omit [IsTriangulated C] in
/-- For `V ≤ U`, `(balmerOpenTrW C V).Q` inverts `balmerOpenTrW C U`. -/
lemma openKernel_trW_isInvertedBy_le {U V : Opens (BalmerSpectrum C)} (hVU : V ≤ U) :
    (balmerOpenTrW C U).IsInvertedBy (balmerOpenTrW C V).Q :=
  fun _ _ _ hw ↦ Localization.inverts (balmerOpenTrW C V).Q (balmerOpenTrW C V) _
    (ObjectProperty.trW_monotone (BalmerSpectrum.antitone_openKernel hVU) _ hw)

/-- Comparison functor between Verdier localizations at open kernels for `V ≤ U`. -/
noncomputable def balmerOpenKernelLift {U V : Opens (BalmerSpectrum C)} (hVU : V ≤ U) :
    (balmerOpenTrW C U).Localization ⥤ (balmerOpenTrW C V).Localization :=
  Localization.Construction.lift _ (openKernel_trW_isInvertedBy_le hVU)

/-- The comparison functor `balmerOpenKernelLift hVU` between Verdier localizations is additive. -/
instance instAdditiveBalmerOpenKernelLift {U V : Opens (BalmerSpectrum C)} (hVU : V ≤ U) :
    (balmerOpenKernelLift (C := C) hVU).Additive :=
  (Localization.functor_additive_iff (balmerOpenTrW C U).Q (balmerOpenTrW C U) _).mpr <| by
    rw [balmerOpenKernelLift, Localization.Construction.fac]; infer_instance

/-- Canonical restriction ring homomorphism `balmerEndRing C U →+* balmerEndRing C V` for `V ≤ U`.
-/
noncomputable def balmerEndRingMap {U V : Opens (BalmerSpectrum C)} (hVU : V ≤ U) :
    balmerEndRing C U →+* balmerEndRing C V where
  toFun f := .of ((balmerOpenKernelLift (C := C) hVU).map f.asHom)
  map_one' := End.ext ((balmerOpenKernelLift (C := C) hVU).map_id _)
  map_mul' f g := End.ext ((balmerOpenKernelLift (C := C) hVU).map_comp g.asHom f.asHom)
  map_zero' := End.ext ((balmerOpenKernelLift (C := C) hVU).map_zero _ _)
  map_add' _ _ := End.ext (balmerOpenKernelLift (C := C) hVU).map_add

/-- Definitional unfolding of `AlgebraicGeometry.balmerEndRingMap`. -/
lemma balmerEndRingMap_def {U V : Opens (BalmerSpectrum C)} (hVU : V ≤ U) (f : balmerEndRing C U) :
    balmerEndRingMap hVU f = .of ((balmerOpenKernelLift (C := C) hVU).map f.asHom) := rfl

/-- Restriction of `balmerEndRing C` along `le_refl U` is the identity ring homomorphism. -/
@[simp, grind =] theorem balmerEndRingMap_refl (U : Opens (BalmerSpectrum C)) :
    balmerEndRingMap (C := C) (le_refl U) = RingHom.id (balmerEndRing C U) := by
  have hid : balmerOpenKernelLift (C := C) (le_refl U) = 𝟭 _ := Localization.Construction.uniq _ _
    (by rw [balmerOpenKernelLift, Localization.Construction.fac, Functor.comp_id])
  ext f; exact eqToHom_conj_eq (Functor.congr_hom hid f.asHom)

/-- Restriction homomorphisms `balmerEndRingMap` are functorial under composition of inclusions. -/
@[simp, grind =] theorem balmerEndRingMap_comp {U V W : Opens (BalmerSpectrum C)}
    (hWV : W ≤ V) (hVU : V ≤ U) :
    (balmerEndRingMap (C := C) hWV).comp (balmerEndRingMap hVU) =
      balmerEndRingMap (hWV.trans hVU) := by
  have hcomp : balmerOpenKernelLift (C := C) hVU ⋙ balmerOpenKernelLift hWV =
      balmerOpenKernelLift (hWV.trans hVU) := Localization.Construction.uniq _ _ (by
    rw [← Functor.assoc, balmerOpenKernelLift, balmerOpenKernelLift, balmerOpenKernelLift,
      Localization.Construction.fac, Localization.Construction.fac, Localization.Construction.fac])
  ext f; exact eqToHom_conj_eq (Functor.congr_hom hcomp f.asHom)

section EquivRingIso
variable {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [MonoidalCategory D] (e : C ≌ D) [e.functor.Monoidal] [Functor.CommShift e.functor ℤ]
  [e.functor.IsTriangulated]

omit [IsTriangulated C] [IsTriangulated D] in
/-- `e.functor` sends `balmerOpenTrW C U` into morphisms inverted at `comap e.functor ⁻¹' U`. -/
lemma openKernel_trW_isInvertedBy_functor (U : Opens (BalmerSpectrum C)) :
    (balmerOpenTrW C U).IsInvertedBy
      (e.functor ⋙ (balmerOpenTrW D (Opens.comap (BalmerSpectrum.comap e.functor) U)).Q) := by
  intro _ _ f ⟨_, _, _, hT, hZ⟩
  let W := balmerOpenTrW D (Opens.comap (BalmerSpectrum.comap e.functor) U)
  refine Localization.inverts W.Q W (e.functor.map f)
    (ObjectProperty.trW.mk _ (e.functor.map_distinguished _ hT) ?_)
  rw [BalmerSpectrum.mem_openKernel_iff] at hZ ⊢; exact fun _ hQ ↦ hZ _ hQ

/-- Canonical functor between Verdier localizations induced by `e.functor`. -/
noncomputable def balmerEquivLiftForward (U : Opens (BalmerSpectrum C)) :
    (balmerOpenTrW C U).Localization ⥤
      (balmerOpenTrW D (Opens.comap (BalmerSpectrum.comap e.functor) U)).Localization :=
  Localization.Construction.lift _ (openKernel_trW_isInvertedBy_functor e U)

/-- The forward localization functor `balmerEquivLiftForward e U` is additive. -/
instance instAdditiveBalmerEquivLiftForward (U : Opens (BalmerSpectrum C)) :
    (balmerEquivLiftForward e U).Additive :=
  (Localization.functor_additive_iff (balmerOpenTrW C U).Q (balmerOpenTrW C U) _).mpr <| by
    rw [balmerEquivLiftForward, Localization.Construction.fac]; infer_instance

variable [e.inverse.Monoidal] [Functor.CommShift e.inverse ℤ] [e.inverse.IsTriangulated]
omit [IsTriangulated C] [IsTriangulated D] in
/-- `e.inverse` sends `balmerOpenTrW D (comap e.functor ⁻¹' U)` into morphisms inverted at `U`. -/
lemma openKernel_trW_isInvertedBy_inverse (U : Opens (BalmerSpectrum C)) :
    (balmerOpenTrW D (Opens.comap (BalmerSpectrum.comap e.functor) U)).IsInvertedBy
      (e.inverse ⋙ (balmerOpenTrW C U).Q) := by
  intro _ _ f ⟨_, _, _, hT, hZ⟩
  refine Localization.inverts (balmerOpenTrW C U).Q (balmerOpenTrW C U) (e.inverse.map f)
    (ObjectProperty.trW.mk _ (e.inverse.map_distinguished _ hT) ?_)
  rw [BalmerSpectrum.mem_openKernel_iff] at hZ ⊢
  intro P hP; refine hZ (BalmerSpectrum.comap e.inverse P) ?_
  change (BalmerSpectrum.comapHomeomorph e) ((BalmerSpectrum.comapHomeomorph e).symm P) ∈ U
  rwa [(BalmerSpectrum.comapHomeomorph e).apply_symm_apply P]

/-- Canonical functor between Verdier localizations induced by `e.inverse`. -/
noncomputable def balmerEquivLiftBackward (U : Opens (BalmerSpectrum C)) :
    (balmerOpenTrW D (Opens.comap (BalmerSpectrum.comap e.functor) U)).Localization ⥤
      (balmerOpenTrW C U).Localization :=
  Localization.Construction.lift _ (openKernel_trW_isInvertedBy_inverse e U)

/-- Canonical ring isomorphism on Balmer unit-endomorphism rings induced by `e : C ≌ D`. -/
noncomputable def balmerEndRingEquiv (U : Opens (BalmerSpectrum C)) :
    balmerEndRing C U ≃+* balmerEndRing D (Opens.comap (BalmerSpectrum.comap e.functor) U) := by
  let V := Opens.comap (BalmerSpectrum.comap e.functor) U
  let WU := balmerOpenTrW C U; let WV := balmerOpenTrW D V
  let Le := balmerEquivLiftForward e U; let Le' := balmerEquivLiftBackward e U
  let εQ : WV.Q.obj (𝟙_ D) ≅ Le.obj (WU.Q.obj (𝟙_ C)) :=
    WV.Q.mapIso (Functor.Monoidal.εIso e.functor)
  let φ : balmerEndRing C U →+* balmerEndRing D V :=
    { toFun := fun f ↦ .of (εQ.hom ≫ Le.map f.asHom ≫ εQ.inv)
      map_one' := End.ext <| by change εQ.hom ≫ Le.map (𝟙 _) ≫ εQ.inv = 𝟙 _; simp
      map_mul' := fun f₁ f₂ ↦ End.ext <| by
        change εQ.hom ≫ Le.map (f₂.asHom ≫ f₁.asHom) ≫ εQ.inv =
          (εQ.hom ≫ Le.map f₂.asHom ≫ εQ.inv) ≫ (εQ.hom ≫ Le.map f₁.asHom ≫ εQ.inv)
        simp only [Le.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
      map_zero' := End.ext <| by change εQ.hom ≫ Le.map 0 ≫ εQ.inv = 0; simp
      map_add' := fun f₁ f₂ ↦ End.ext <| by
        change εQ.hom ≫ Le.map (f₁.asHom + f₂.asHom) ≫ εQ.inv =
          (εQ.hom ≫ Le.map f₁.asHom ≫ εQ.inv) + (εQ.hom ≫ Le.map f₂.asHom ≫ εQ.inv)
        rw [Le.map_add, Preadditive.add_comp, Preadditive.comp_add] }
  have hc1 : WU.Q ⋙ (Le ⋙ Le') = e.functor ⋙ e.inverse ⋙ WU.Q := by
    dsimp only [Le, Le', WU, WV]; rw [← Functor.assoc, balmerEquivLiftForward,
      Localization.Construction.fac, Functor.assoc, balmerEquivLiftBackward,
      Localization.Construction.fac]
  have hc2 : WV.Q ⋙ (Le' ⋙ Le) = e.inverse ⋙ e.functor ⋙ WV.Q := by
    dsimp only [Le, Le', WU, WV]; rw [← Functor.assoc, balmerEquivLiftBackward,
      Localization.Construction.fac, Functor.assoc, balmerEquivLiftForward,
      Localization.Construction.fac]
  let E : WU.Localization ≌ WV.Localization := CategoryTheory.Equivalence.mk Le Le'
    (Localization.liftNatIso WU.Q WU (WU.Q ⋙ 𝟭 _) (WU.Q ⋙ (Le ⋙ Le')) (𝟭 _) (Le ⋙ Le')
      (Functor.rightUnitor WU.Q ≪≫ Functor.isoWhiskerRight e.unitIso WU.Q ≪≫ eqToIso hc1.symm))
    (Localization.liftNatIso WV.Q WV (WV.Q ⋙ (Le' ⋙ Le)) (WV.Q ⋙ 𝟭 _) (Le' ⋙ Le) (𝟭 _)
      (eqToIso hc2 ≪≫ Functor.isoWhiskerRight e.counitIso WV.Q ≪≫ (Functor.rightUnitor WV.Q).symm))
  refine RingEquiv.ofBijective φ ⟨fun _ _ h ↦ End.ext <| E.fullyFaithfulFunctor.map_injective
      ((cancel_mono εQ.inv).mp ((cancel_epi εQ.hom).mp (congrArg End.asHom h))), fun g ↦ ?_⟩
  obtain ⟨f, hf⟩ := E.fullyFaithfulFunctor.map_surjective (εQ.inv ≫ g.asHom ≫ εQ.hom)
  exact ⟨.of f, End.ext <| by change εQ.hom ≫ E.functor.map f ≫ εQ.inv = g.asHom; rw [hf]; simp⟩

/-- Action of `balmerEndRingEquiv` on an endomorphism of `𝟙_ C`. -/
lemma balmerEndRingEquiv_apply (U : Opens (BalmerSpectrum C)) (f : balmerEndRing C U) :
    (balmerEndRingEquiv e U f).asHom =
      ((balmerOpenTrW D (Opens.comap (BalmerSpectrum.comap e.functor) U)).Q.mapIso
        (Functor.Monoidal.εIso e.functor)).hom ≫ (balmerEquivLiftForward e U).map f.asHom ≫
        ((balmerOpenTrW D (Opens.comap (BalmerSpectrum.comap e.functor) U)).Q.mapIso
          (Functor.Monoidal.εIso e.functor)).inv := rfl

/-- Naturality of `balmerEndRingEquiv` with respect to restriction maps `balmerEndRingMap`. -/
theorem balmerEndRingEquiv_naturality {U V : Opens (BalmerSpectrum C)} (hVU : V ≤ U) :
    (balmerEndRingMap (C := D)
        (OrderHomClass.mono (Opens.comap (BalmerSpectrum.comap e.functor)) hVU)).comp
        (balmerEndRingEquiv e U).toRingHom =
      (balmerEndRingEquiv e V).toRingHom.comp (balmerEndRingMap hVU) := by
  let U' := Opens.comap (BalmerSpectrum.comap e.functor) U
  let V' := Opens.comap (BalmerSpectrum.comap e.functor) V
  have hVU' : V' ≤ U' := OrderHomClass.mono (Opens.comap (BalmerSpectrum.comap e.functor)) hVU
  let QU' := (balmerOpenTrW D U').Q; let QV' := (balmerOpenTrW D V').Q
  let ε := Functor.Monoidal.εIso e.functor
  let εU' : QU'.obj (𝟙_ D) ≅ (balmerEquivLiftForward e U).obj ((balmerOpenTrW C U).Q.obj (𝟙_ C)) :=
    QU'.mapIso ε
  have hsq : balmerEquivLiftForward e U ⋙ balmerOpenKernelLift hVU' =
      balmerOpenKernelLift hVU ⋙ balmerEquivLiftForward e V :=
    Localization.Construction.uniq _ _ (by
      rw [← Functor.assoc, ← Functor.assoc, balmerEquivLiftForward, Localization.Construction.fac,
        Functor.assoc, balmerOpenKernelLift, Localization.Construction.fac, balmerOpenKernelLift,
        Localization.Construction.fac, balmerEquivLiftForward, Localization.Construction.fac])
  let hf := Localization.Construction.fac QV' (openKernel_trW_isInvertedBy_le hVU')
  have h1 : (balmerOpenKernelLift hVU').map (QU'.map ε.hom) = QV'.map ε.hom :=
    eqToHom_conj_eq (Functor.congr_hom hf ε.hom)
  have h2 : (balmerOpenKernelLift hVU').map (QU'.map ε.inv) = QV'.map ε.inv :=
    eqToHom_conj_eq (Functor.congr_hom hf ε.inv)
  ext f
  have hmap : (balmerEquivLiftForward e U ⋙ balmerOpenKernelLift hVU').map f.asHom =
      (balmerOpenKernelLift hVU ⋙ balmerEquivLiftForward e V).map f.asHom :=
    eqToHom_conj_eq (Functor.congr_hom hsq f.asHom)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    balmerEndRingMap_def, balmerEndRingEquiv_apply]
  change (balmerOpenKernelLift hVU').map (εU'.hom ≫ (balmerEquivLiftForward e U).map f.asHom ≫
    εU'.inv) = QV'.map ε.hom ≫ (balmerOpenKernelLift hVU ⋙ balmerEquivLiftForward e V).map
      f.asHom ≫ QV'.map ε.inv
  rw [(balmerOpenKernelLift hVU').map_comp, (balmerOpenKernelLift hVU').map_comp]
  exact (congrArg (· ≫ _) h1).trans <|
    congrArg (QV'.map ε.hom ≫ ·) ((congrArg (· ≫ _) hmap).trans (congrArg (_ ≫ ·) h2))
end EquivRingIso

/-- Compatibility of a family `balmerEndRing C U →+* ℱ(g⁻¹ U)` with restrictions. -/
def IsBalmerEndCompatible {X : TopCat.{w}} (g : C(X, BalmerSpectrum C))
    (ℱ : TopCat.Presheaf CommRingCat.{w} X)
    (φ : ∀ U : Opens (BalmerSpectrum C), balmerEndRing C U →+* ℱ.obj (op (Opens.comap g U))) :
    Prop :=
  ∀ {U V : Opens (BalmerSpectrum C)} (hVU : V ≤ U),
    (ℱ.map (homOfLE (OrderHomClass.mono (Opens.comap g) hVU)).op).hom.comp (φ U) =
      (φ V).comp (balmerEndRingMap hVU)

/-- Definitional unfolding of `AlgebraicGeometry.IsBalmerEndCompatible`. -/
lemma isBalmerEndCompatible_def {X : TopCat.{w}} (g : C(X, BalmerSpectrum C))
    (ℱ : TopCat.Presheaf CommRingCat.{w} X)
    (φ : ∀ U : Opens (BalmerSpectrum C), balmerEndRing C U →+* ℱ.obj (op (Opens.comap g U))) :
    IsBalmerEndCompatible g ℱ φ =
      (∀ {U V : Opens (BalmerSpectrum C)} (hVU : V ≤ U),
        (ℱ.map (homOfLE (OrderHomClass.mono (Opens.comap g) hVU)).op).hom.comp (φ U) =
          (φ V).comp (balmerEndRingMap hVU)) := rfl

/-- Characterization of `IsBalmerEndCompatible g ℱ φ` via restriction compatibility. -/
@[grind =] lemma isBalmerEndCompatible_iff {X : TopCat.{w}} (g : C(X, BalmerSpectrum C))
    (ℱ : TopCat.Presheaf CommRingCat.{w} X)
    (φ : ∀ U : Opens (BalmerSpectrum C), balmerEndRing C U →+* ℱ.obj (op (Opens.comap g U))) :
    IsBalmerEndCompatible g ℱ φ ↔
      ∀ {U V : Opens (BalmerSpectrum C)} (hVU : V ≤ U),
        (ℱ.map (homOfLE (OrderHomClass.mono (Opens.comap g) hVU)).op).hom.comp (φ U) =
          (φ V).comp (balmerEndRingMap hVU) := Iff.rfl

/-- Universal property asserting `𝒮` is the sheafification of `balmerEndRing C` along `g`. -/
def IsBalmerSheafification {X : TopCat.{w}} (g : C(X, BalmerSpectrum C))
    (𝒮 : TopCat.Presheaf CommRingCat.{w} X)
    (η : ∀ U : Opens (BalmerSpectrum C), balmerEndRing C U →+* 𝒮.obj (op (Opens.comap g U))) :
    Prop :=
  IsBalmerEndCompatible g 𝒮 η ∧ ∀ (ℱ : TopCat.Presheaf CommRingCat.{w} X),
    TopCat.Presheaf.IsSheaf ℱ → ∀ φ, IsBalmerEndCompatible g ℱ φ →
      ∃! ψ : 𝒮 ⟶ ℱ, ∀ U : Opens (BalmerSpectrum C),
        (ψ.app (op (Opens.comap g U))).hom.comp (η U) = φ U

/-- Definitional unfolding of `AlgebraicGeometry.IsBalmerSheafification`. -/
lemma isBalmerSheafification_def {X : TopCat.{w}} (g : C(X, BalmerSpectrum C))
    (𝒮 : TopCat.Presheaf CommRingCat.{w} X)
    (η : ∀ U : Opens (BalmerSpectrum C), balmerEndRing C U →+* 𝒮.obj (op (Opens.comap g U))) :
    IsBalmerSheafification g 𝒮 η =
      (IsBalmerEndCompatible g 𝒮 η ∧ ∀ (ℱ : TopCat.Presheaf CommRingCat.{w} X),
        TopCat.Presheaf.IsSheaf ℱ → ∀ φ, IsBalmerEndCompatible g ℱ φ →
          ∃! ψ : 𝒮 ⟶ ℱ, ∀ U : Opens (BalmerSpectrum C),
            (ψ.app (op (Opens.comap g U))).hom.comp (η U) = φ U) := rfl

/-- Characterization of `IsBalmerSheafification g 𝒮 η` via compatibility and universal factoring.
-/
@[grind =] lemma isBalmerSheafification_iff {X : TopCat.{w}} (g : C(X, BalmerSpectrum C))
    (𝒮 : TopCat.Presheaf CommRingCat.{w} X)
    (η : ∀ U : Opens (BalmerSpectrum C), balmerEndRing C U →+* 𝒮.obj (op (Opens.comap g U))) :
    IsBalmerSheafification g 𝒮 η ↔
      IsBalmerEndCompatible g 𝒮 η ∧ ∀ (ℱ : TopCat.Presheaf CommRingCat.{w} X),
        TopCat.Presheaf.IsSheaf ℱ → ∀ φ, IsBalmerEndCompatible g ℱ φ →
          ∃! ψ : 𝒮 ⟶ ℱ, ∀ U : Opens (BalmerSpectrum C),
            (ψ.app (op (Opens.comap g U))).hom.comp (η U) = φ U := Iff.rfl

/-- A scheme `X` satisfies **Balmer sheaf reconstruction** for `σ : C → Set X` if `σ` is a Thomason
support and `X.presheaf` is the sheafification of `U ↦ balmerEndRing C U` along
`toIsBalmerSupport.toBalmerSpectrum`. -/
class IsBalmerSheafReconstruction (X : Scheme.{w}) (σ : C → Set X) : Prop extends
    IsThomasonSupport σ where
  /-- Universal sheafification map from `balmerEndRing C` to `X.presheaf`. -/
  exists_sheafification :
    ∃ η : ∀ U : Opens (BalmerSpectrum C),
        balmerEndRing C U →+* Γ(X, Opens.comap toIsBalmerSupport.toBalmerSpectrum U),
      IsBalmerSheafification toIsBalmerSupport.toBalmerSpectrum X.presheaf η

/-- Characterization of `IsBalmerSheafReconstruction X σ` as a Thomason support with a Balmer
sheafification. -/
@[grind =] lemma isBalmerSheafReconstruction_iff (X : Scheme.{w}) (σ : C → Set X) :
    IsBalmerSheafReconstruction X σ ↔
      ∃ hσ : IsThomasonSupport σ,
        ∃ η : ∀ U : Opens (BalmerSpectrum C),
            balmerEndRing C U →+* Γ(X, Opens.comap hσ.toIsBalmerSupport.toBalmerSpectrum U),
          IsBalmerSheafification hσ.toIsBalmerSupport.toBalmerSpectrum X.presheaf η :=
  ⟨fun h ↦ ⟨h.toIsThomasonSupport, h.exists_sheafification⟩,
    fun ⟨_, hη⟩ ↦ ⟨hη⟩⟩

section SheafReconstructionProof
variable {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [MonoidalCategory D] {X Y : Scheme.{w}}

private lemma iso_of_isBalmerSheafification {g : C(X, BalmerSpectrum C)}
    {𝒮₁ 𝒮₂ : TopCat.Presheaf CommRingCat.{w} X} (hS₁ : 𝒮₁.IsSheaf) (hS₂ : 𝒮₂.IsSheaf)
    {η₁ : ∀ U, balmerEndRing C U →+* 𝒮₁.obj (op (Opens.comap g U))}
    {η₂ : ∀ U, balmerEndRing C U →+* 𝒮₂.obj (op (Opens.comap g U))}
    (h₁ : IsBalmerSheafification g 𝒮₁ η₁) (h₂ : IsBalmerSheafification g 𝒮₂ η₂) :
    Nonempty (𝒮₁ ≅ 𝒮₂) := by
  obtain ⟨α, hα, _⟩ := h₁.2 𝒮₂ hS₂ η₂ h₂.1; obtain ⟨β, hβ, _⟩ := h₂.2 𝒮₁ hS₁ η₁ h₁.1
  obtain ⟨_, _, hu₁⟩ := h₁.2 𝒮₁ hS₁ η₁ h₁.1; obtain ⟨_, _, hu₂⟩ := h₂.2 𝒮₂ hS₂ η₂ h₂.1
  exact ⟨⟨α, β,
    (hu₁ _ fun U ↦ by
      rw [NatTrans.comp_app, CommRingCat.hom_comp, RingHom.comp_assoc, hα, hβ]).trans
      (hu₁ _ fun _ ↦ RingHom.id_comp _).symm,
    (hu₂ _ fun U ↦ by
      rw [NatTrans.comp_app, CommRingCat.hom_comp, RingHom.comp_assoc, hβ, hα]).trans
      (hu₂ _ fun _ ↦ RingHom.id_comp _).symm⟩⟩

private lemma balmerCompatible_transport {X₁ X₂ : TopCat.{w}} {g₁ : C(X₁, BalmerSpectrum C)}
    {g₂ : C(X₂, BalmerSpectrum D)} {h : X₂ ⟶ X₁} {k : C(BalmerSpectrum D, BalmerSpectrum C)}
    (hpre : ∀ U, (Opens.map h).obj (Opens.comap g₁ U) = Opens.comap g₂ (Opens.comap k U))
    {ℱ : TopCat.Presheaf CommRingCat.{w} X₂}
    {φ : ∀ W, balmerEndRing D W →+* ℱ.obj (op (Opens.comap g₂ W))}
    (hφ : IsBalmerEndCompatible g₂ ℱ φ)
    {θ : ∀ U, balmerEndRing C U →+* balmerEndRing D (Opens.comap k U)}
    (hθ : ∀ {U V} (hVU : V ≤ U),
      (balmerEndRingMap (OrderHomClass.mono (Opens.comap k) hVU)).comp (θ U) =
        (θ V).comp (balmerEndRingMap hVU)) :
    IsBalmerEndCompatible g₁ (h _* ℱ) (fun U ↦
      (ℱ.map (eqToHom (hpre U)).op).hom.comp ((φ (Opens.comap k U)).comp (θ U))) :=
  fun {U V} hVU ↦ RingHom.ext fun r ↦ by
    have h1 := RingHom.congr_fun (hθ hVU) r
    have h2 := RingHom.congr_fun (hφ (OrderHomClass.mono (Opens.comap k) hVU)) (θ U r)
    have hm : ℱ.map (eqToHom (hpre U)).op ≫ ℱ.map ((Opens.map h).map
        (homOfLE (OrderHomClass.mono (Opens.comap g₁) hVU))).op =
        ℱ.map (homOfLE (OrderHomClass.mono (Opens.comap g₂)
          (OrderHomClass.mono (Opens.comap k) hVU))).op ≫ ℱ.map (eqToHom (hpre V)).op := by
      rw [← ℱ.map_comp, ← ℱ.map_comp]
      exact congrArg ℱ.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    change ((ℱ.map (eqToHom (hpre U)).op ≫ ℱ.map ((Opens.map h).map
      (homOfLE (OrderHomClass.mono (Opens.comap g₁) hVU))).op).hom) (φ _ (θ U r)) = _
    rw [hm]; simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2 ⊢; rw [← h1, h2]

/-- **Balmer Scheme Reconstruction Theorem**: if Noetherian schemes `X` and `Y` satisfy
`IsBalmerSheafReconstruction` for `C` and `D`, and `e : C ≌ D` is a monoidal triangulated
equivalence, then `Nonempty (X ≅ Y)`. -/
theorem nonempty_schemeIso_of_isBalmerSheafReconstruction [NoetherianSpace X] [NoetherianSpace Y]
    {σX : C → Set X} {σY : D → Set Y}
    (hX : IsBalmerSheafReconstruction X σX) (hY : IsBalmerSheafReconstruction Y σY)
    (e : C ≌ D) [e.functor.Monoidal] [Functor.CommShift e.functor ℤ] [e.functor.IsTriangulated]
    [e.inverse.Monoidal] [Functor.CommShift e.inverse ℤ] [e.inverse.IsTriangulated] :
    Nonempty (X ≅ Y) := by
  let fX := balmerAgreementHomeomorphOfIsThomason hX.toIsThomasonSupport
  let fY := balmerAgreementHomeomorphOfIsThomason hY.toIsThomasonSupport
  let fE := BalmerSpectrum.comapHomeomorph e
  let H : (Y : TopCat.{w}) ≅ (X : TopCat.{w}) := TopCat.isoOfHomeo (fY.trans (fE.trans fX.symm))
  let gX := hX.toIsBalmerSupport.toBalmerSpectrum; let gY := hY.toIsBalmerSupport.toBalmerSpectrum
  let oX := Opens.comap gX; let oY := Opens.comap gY
  let cF := Opens.comap (BalmerSpectrum.comap e.functor)
  let cI := Opens.comap (BalmerSpectrum.comap e.inverse)
  obtain ⟨ηX, hηX⟩ := hX.exists_sheafification; obtain ⟨ηY, hηY⟩ := hY.exists_sheafification
  have hpreX : ∀ U, (Opens.map H.hom).obj (oX U) = oY (cF U) := fun U ↦ by
    ext y; change fX (fX.symm (fE (fY y))) ∈ U ↔ fE (fY y) ∈ U; rw [fX.apply_symm_apply]
  have hpreY : ∀ W, (Opens.map H.inv).obj (oY W) = oX (cI W) := fun W ↦ by
    ext x; change fY (fY.symm (fE.symm (fX x))) ∈ W ↔ fE.symm (fX x) ∈ W; rw [fY.apply_symm_apply]
  have hkI : ∀ W, cF (cI W) = W := fun W ↦ by
    ext Q; exact iff_of_eq (congrArg (· ∈ W) (fE.symm_apply_apply Q))
  have hkF : ∀ U, cI (cF U) = U := fun U ↦ by
    ext P; exact iff_of_eq (congrArg (· ∈ U) (fE.apply_symm_apply P))
  let back : ∀ W, balmerEndRing D W →+* balmerEndRing C (cI W) := fun W ↦
    (balmerEndRingEquiv e (cI W)).symm.toRingHom.comp (balmerEndRingMap (le_of_eq (hkI W)))
  have hback : ∀ {W₁ W₂} (hW : W₂ ≤ W₁), (balmerEndRingMap (OrderHomClass.mono cI hW)).comp
      (back W₁) = (back W₂).comp (balmerEndRingMap hW) := fun {W₁ W₂} hW ↦ RingHom.ext fun r ↦ by
    have hU : cI W₂ ≤ cI W₁ := OrderHomClass.mono cI hW
    apply (balmerEndRingEquiv e (cI W₂)).injective
    have hnat := RingHom.congr_fun (balmerEndRingEquiv_naturality e hU)
      ((balmerEndRingEquiv e (cI W₁)).symm (balmerEndRingMap (le_of_eq (hkI W₁)) r))
    simp only [cI, back, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply] at hnat ⊢; rw [← hnat]
    exact (RingHom.congr_fun (balmerEndRingMap_comp (OrderHomClass.mono cF hU)
      (le_of_eq (hkI W₁))) r).trans (RingHom.congr_fun (balmerEndRingMap_comp
        (le_of_eq (hkI W₂)) hW) r).symm
  let η' : ∀ U, balmerEndRing C U →+* (H.hom _* Y.presheaf).obj (op (oX U)) := fun U ↦
    (Y.presheaf.map (eqToHom (hpreX U)).op).hom.comp
      ((ηY (cF U)).comp (balmerEndRingEquiv e U).toRingHom)
  have hη' : IsBalmerSheafification gX (H.hom _* Y.presheaf) η' := by
    refine ⟨balmerCompatible_transport hpreX hηY.1 (fun hVU ↦ balmerEndRingEquiv_naturality e hVU),
      fun ℱ hℱ φ hφ ↦ ?_⟩
    let φ' : ∀ W, balmerEndRing D W →+* (H.inv _* ℱ).obj (op (oY W)) := fun W ↦
      (ℱ.map (eqToHom (hpreY W)).op).hom.comp ((φ (cI W)).comp (back W))
    have hφ' : IsBalmerEndCompatible gY (H.inv _* ℱ) φ' :=
      balmerCompatible_transport hpreY hφ hback
    obtain ⟨ψ', hψ', hψ'u⟩ :=
      hηY.2 (H.inv _* ℱ) ((TopCat.Sheaf.pushforward _ H.inv).obj ⟨ℱ, hℱ⟩).2 φ' hφ'
    let E : (H.hom _* Y.presheaf ⟶ ℱ) ≃ (Y.presheaf ⟶ H.inv _* ℱ) :=
      (TopCat.Presheaf.presheafEquivOfIso CommRingCat H).toAdjunction.homEquiv Y.presheaf ℱ
    have hHH : ∀ V : Opens Y, (Opens.map H.hom).obj ((Opens.map H.inv).obj V) = V := fun V ↦ by
      ext y; change H.inv (H.hom y) ∈ V ↔ y ∈ V
      rw [show H.inv (H.hom y) = y from congrArg (fun f : (Y : TopCat.{w}) ⟶ Y ↦ f y) H.hom_inv_id]
    have hiff : ∀ ψ : H.hom _* Y.presheaf ⟶ ℱ, (∀ U, (ψ.app (op (oX U))).hom.comp (η' U) = φ U) ↔
        (∀ W, ((E ψ).app (op (oY W))).hom.comp (ηY W) = φ' W) := fun ψ ↦
      ⟨fun hU W ↦ RingHom.ext fun r ↦ by
        have hE := TopCat.Presheaf.toPushforwardOfIso_app H ψ (op (oY W))
        have h1 := RingHom.congr_fun (hU (cI W)) (back W r)
        have h2 := RingHom.congr_fun (hηY.1 (le_of_eq (hkI W))) r
        have hback_eq : (balmerEndRingEquiv e (cI W)).toRingHom (back W r) =
            balmerEndRingMap (le_of_eq (hkI W)) r := by
          simp only [cI, back, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            RingEquiv.apply_symm_apply]
        have hnat := congrArg (fun m ↦ CommRingCat.Hom.hom m
          ((Y.presheaf.map (eqToHom (hpreX (cI W))).op).hom (ηY (cF (cI W))
            (balmerEndRingMap (le_of_eq (hkI W)) r)))) (ψ.naturality (eqToHom (hpreY W)).op)
        have hm : Y.presheaf.map (homOfLE (OrderHomClass.mono oY (le_of_eq (hkI W)))).op ≫
            Y.presheaf.map (eqToHom (hpreX (cI W))).op ≫
            (H.hom _* Y.presheaf).map (eqToHom (hpreY W)).op =
            Y.presheaf.map (eqToHom (congrArg op (hHH (oY W)).symm)) := by
          dsimp only [TopCat.Presheaf.pushforward_obj_map]
          rw [← Y.presheaf.map_comp, ← Y.presheaf.map_comp]
          exact congrArg Y.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
        change ((TopCat.Presheaf.toPushforwardOfIso H ψ).app (op (oY W))).hom (ηY W r) =
          (ℱ.map (eqToHom (hpreY W)).op).hom (φ (cI W) (back W r))
        rw [hE]; simp only [η', CommRingCat.hom_comp, RingHom.comp_apply, hback_eq] at h1 h2 hnat ⊢
        rw [← h1, ← hnat, ← h2]
        exact congrArg (fun t ↦ (ψ.app (op ((Opens.map H.inv).obj (oY W)))).hom t)
          (congrArg (fun m ↦ CommRingCat.Hom.hom m (ηY W r)) hm.symm),
       fun hW U ↦ RingHom.ext fun r ↦ by
        have hE := TopCat.Presheaf.toPushforwardOfIso_app H ψ (op (oY (cF U)))
        have h1 := RingHom.congr_fun (hW (cF U)) (balmerEndRingEquiv e U r)
        have h2 := RingHom.congr_fun (hφ (le_of_eq (hkF U))) r
        have hXY_eq : (Opens.map H.inv).obj (oY (cF U)) = oX U :=
          (hpreY (cF U)).trans (congrArg oX (hkF U))
        have hba : back (cF U) (balmerEndRingEquiv e U r) =
            balmerEndRingMap (le_of_eq (hkF U)) r := by
          apply (balmerEndRingEquiv e (cI (cF U))).injective
          simp only [cI, cF, back, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            RingEquiv.apply_symm_apply]
          simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using
            RingHom.congr_fun (balmerEndRingEquiv_naturality e (le_of_eq (hkF U))) r
        have hnat := congrArg (fun m ↦ CommRingCat.Hom.hom m
          ((Y.presheaf.map (eqToHom (congrArg op (hHH (oY (cF U))).symm))).hom
            (ηY (cF U) (balmerEndRingEquiv e U r)))) (ψ.naturality (eqToHom hXY_eq.symm).op)
        have hYeq : Y.presheaf.map (eqToHom (congrArg op (hHH (oY (cF U))).symm)) ≫
            (H.hom _* Y.presheaf).map (eqToHom hXY_eq.symm).op =
            Y.presheaf.map (eqToHom (hpreX U)).op := by
          dsimp only [TopCat.Presheaf.pushforward_obj_map]; rw [← Y.presheaf.map_comp]
          exact congrArg Y.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
        have hFeq : ℱ.map (homOfLE (OrderHomClass.mono oX (le_of_eq (hkF U)))).op ≫
            ℱ.map (eqToHom (hpreY (cF U))).op ≫ ℱ.map (eqToHom hXY_eq.symm).op = 𝟙 _ := by
          rw [← ℱ.map_comp, ← ℱ.map_comp, ← ℱ.map_id]
          exact congrArg ℱ.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
        have h1' := congrArg (ℱ.map (eqToHom hXY_eq.symm).op).hom h1
        have hE' : ((E ψ).app (op (oY (cF U)))).hom (ηY (cF U) (balmerEndRingEquiv e U r)) =
            (ψ.app (op ((Opens.map H.inv).obj (oY (cF U))))).hom
              ((Y.presheaf.map (eqToHom (congrArg op (hHH (oY (cF U))).symm))).hom
                (ηY (cF U) (balmerEndRingEquiv e U r))) := by
          change ((TopCat.Presheaf.toPushforwardOfIso H ψ).app _).hom _ = _; rw [hE]; rfl
        have hYapp := congrArg (fun m ↦ CommRingCat.Hom.hom m
          (ηY (cF U) (balmerEndRingEquiv e U r))) hYeq
        change (ψ.app (op (oX U))).hom
          ((Y.presheaf.map (eqToHom (hpreX U)).op).hom (ηY (cF U) (balmerEndRingEquiv e U r))) =
          φ U r
        simp only [φ', CommRingCat.hom_comp, RingHom.comp_apply, hba] at h1' h2 hnat hYapp
        rw [hE', ← hnat, hYapp, ← h2] at h1'
        exact h1'.trans (congrArg (fun m ↦ CommRingCat.Hom.hom m (φ U r)) hFeq)⟩
    exact ⟨E.symm ψ', (hiff _).mpr (by rw [E.apply_symm_apply ψ']; exact hψ'),
      fun ψ hψ ↦ E.injective ((hψ'u (E ψ) ((hiff ψ).mp hψ)).trans (E.apply_symm_apply ψ').symm)⟩
  obtain ⟨α⟩ := iso_of_isBalmerSheafification ((TopCat.Sheaf.pushforward _ H.hom).obj Y.sheaf).2
    X.sheaf.2 hη' hηX
  exact ⟨(Scheme.fullyFaithfulForgetToLocallyRingedSpace.preimageIso <|
    LocallyRingedSpace.isoOfSheafedSpaceIso <| SheafedSpace.isoMk <|
      PresheafedSpace.isoOfComponents H α).symm⟩
end SheafReconstructionProof
end BalmerSheafReconstruction

/-! ### 2. Scheme-Isomorphism Converse on `DerivedCategory` / `Perf` and `iff` Companions -/
namespace Scheme.Modules
section SchemeIsoConverse
variable {X Y : Scheme.{u}}

/-- A scheme isomorphism `e : X ≅ Y` induces an additive equivalence `Y.Modules ≌ X.Modules`
via `pullback e.hom` and `pullback e.inv`. -/
noncomputable def pullbackEquivOfIso (e : X ≅ Y) : Y.Modules.{u} ≌ X.Modules.{u} :=
  CategoryTheory.Equivalence.mk (pullback e.hom) (pullback e.inv)
    ((pullbackId Y).symm ≪≫ pullbackCongr e.inv_hom_id.symm ≪≫ (pullbackComp e.inv e.hom).symm)
    (pullbackComp e.hom e.inv ≪≫ pullbackCongr e.hom_inv_id ≪≫ pullbackId X)

/-- The forward functor of `pullbackEquivOfIso e` is additive. -/
instance instAdditivePullbackEquivOfIsoFunctor (e : X ≅ Y) :
    (pullbackEquivOfIso e).functor.Additive := inferInstanceAs (pullback e.hom).Additive

/-- The forward functor of `pullbackEquivOfIso e` is `pullback e.hom`. -/
@[simp] lemma pullbackEquivOfIso_functor (e : X ≅ Y) :
    (pullbackEquivOfIso e).functor = pullback e.hom := rfl

/-- The inverse functor of `pullbackEquivOfIso e` is `pullback e.inv`. -/
@[simp] lemma pullbackEquivOfIso_inverse (e : X ≅ Y) :
    (pullbackEquivOfIso e).inverse = pullback e.inv := rfl

/-- Pulling back a cochain complex of `𝒪_Y`-modules along a scheme isomorphism `e : X ≅ Y`
takes homological support to its preimage under `e.hom.base`. -/
theorem homologicalSupport_pullback_mapHomologicalComplex (e : X ≅ Y)
    (P : CochainComplex Y.Modules.{u} ℤ) :
    homologicalSupport X (((pullback e.hom).mapHomologicalComplex (.up ℤ)).obj P) =
      e.hom.base ⁻¹' homologicalSupport Y P := by
  ext x; simp only [mem_homologicalSupport_iff, Set.mem_preimage]
  have : PreservesFiniteLimits (pullback e.hom) := instPreservesFiniteLimitsPullbackOfFlat e.hom
  refine exists_congr fun n ↦ not_congr ?_
  let F := pullback e.hom
  let hIso : (((F.mapHomologicalComplex (.up ℤ)).obj P).homology n) ≅
      (restrictFunctor e.hom).obj (P.homology n) :=
    (F.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) n).app P ≪≫
      (restrictFunctorIsoPullback e.hom).symm.app (P.homology n)
  exact (((toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso hIso) ≪≫
    (restrictStalkNatIso e.hom x).app (P.homology n)).isZero_iff

/-- A scheme isomorphism `e : X ≅ Y` induces a shift-commuting triangulated equivalence
`DerivedCategory Y.Modules ≌ DerivedCategory X.Modules` via exact pullback. -/
noncomputable def derivedEquivOfSchemeIso [HasDerivedCategory.{w₁} X.Modules.{u}]
    [HasDerivedCategory.{w₂} Y.Modules.{u}] (e : X ≅ Y) :
    DerivedCategory Y.Modules.{u} ≌ DerivedCategory X.Modules.{u} :=
  (pullbackEquivOfIso e).mapDerivedCategory

/-- The forward functor of `derivedEquivOfSchemeIso e` is `(pullback e.hom).mapDerivedCategory`. -/
@[simp] lemma derivedEquivOfSchemeIso_functor [HasDerivedCategory.{w₁} X.Modules.{u}]
    [HasDerivedCategory.{w₂} Y.Modules.{u}] (e : X ≅ Y) :
    (derivedEquivOfSchemeIso e).functor = (pullback e.hom).mapDerivedCategory :=
  (pullbackEquivOfIso e).mapDerivedCategory_functor

/-- The inverse functor of `derivedEquivOfSchemeIso e` is `(pullback e.inv).mapDerivedCategory`. -/
@[simp] lemma derivedEquivOfSchemeIso_inverse [HasDerivedCategory.{w₁} X.Modules.{u}]
    [HasDerivedCategory.{w₂} Y.Modules.{u}] (e : X ≅ Y) :
    (derivedEquivOfSchemeIso e).inverse = (pullback e.inv).mapDerivedCategory :=
  (pullbackEquivOfIso e).mapDerivedCategory_inverse

/-- Exact derived pullback along a scheme isomorphism `e : X ≅ Y` preserves and reflects
locally perfect complexes `derivedPerfect`. -/
theorem derivedPerfect_derivedEquivOfSchemeIso_iff
    [HasDerivedCategory.{w₁} X.Modules.{u}] [HasDerivedCategory.{w₂} Y.Modules.{u}]
    (e : X ≅ Y) (E : DerivedCategory Y.Modules.{u}) :
    derivedPerfect X ((derivedEquivOfSchemeIso e).functor.obj E) ↔ derivedPerfect Y E :=
  ⟨fun h ↦ (derivedPerfect Y).prop_of_iso ((derivedEquivOfSchemeIso e).unitIso.app E).symm <| by
      change derivedPerfect Y ((derivedEquivOfSchemeIso e).inverse.obj
        ((derivedEquivOfSchemeIso e).functor.obj E))
      rw [derivedEquivOfSchemeIso_inverse]; exact derivedPerfect_pullback_of_flat e.inv h,
   fun h ↦ by rw [derivedEquivOfSchemeIso_functor]; exact derivedPerfect_pullback_of_flat e.hom h⟩

/-- A scheme isomorphism `e : X ≅ Y` restricts to a categorical equivalence on locally perfect
complexes `(derivedPerfect Y).FullSubcategory ≌ (derivedPerfect X).FullSubcategory`. -/
noncomputable def derivedPerfectEquivOfSchemeIso [HasDerivedCategory.{w₁} X.Modules.{u}]
    [HasDerivedCategory.{w₂} Y.Modules.{u}] (e : X ≅ Y) :
    (derivedPerfect Y).FullSubcategory ≌ (derivedPerfect X).FullSubcategory :=
  (derivedEquivOfSchemeIso e).congrFullSubcategory <| by
    ext E; exact derivedPerfect_derivedEquivOfSchemeIso_iff e E

/-- Underlying derived object of `(derivedPerfectEquivOfSchemeIso e).functor.obj E`. -/
@[simp] lemma derivedPerfectEquivOfSchemeIso_functor_obj [HasDerivedCategory.{w₁} X.Modules.{u}]
    [HasDerivedCategory.{w₂} Y.Modules.{u}] (e : X ≅ Y) (E : (derivedPerfect Y).FullSubcategory) :
    ((derivedPerfectEquivOfSchemeIso e).functor.obj E).obj =
      (pullback e.hom).mapDerivedCategory.obj E.obj := by
  change (derivedEquivOfSchemeIso e).functor.obj E.obj = _; rw [derivedEquivOfSchemeIso_functor]

/-- Underlying derived object of `(derivedPerfectEquivOfSchemeIso e).inverse.obj E`. -/
@[simp] lemma derivedPerfectEquivOfSchemeIso_inverse_obj [HasDerivedCategory.{w₁} X.Modules.{u}]
    [HasDerivedCategory.{w₂} Y.Modules.{u}] (e : X ≅ Y) (E : (derivedPerfect X).FullSubcategory) :
    ((derivedPerfectEquivOfSchemeIso e).inverse.obj E).obj =
      (pullback e.inv).mapDerivedCategory.obj E.obj := by
  change (derivedEquivOfSchemeIso e).inverse.obj E.obj = _; rw [derivedEquivOfSchemeIso_inverse]
end SchemeIsoConverse
end Scheme.Modules

section SchemeReconstructionIff
/-- Existence of a monoidal triangulated equivalence between `C` and `D` (with monoidal,
shift-commuting, triangulated functor and quasi-inverse). -/
def HasTensorTriangulatedEquiv (C : Type u₁) [Category.{v₁} C] [HasZeroObject C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D] : Prop :=
  ∃ (e : C ≌ D) (_hfm : e.functor.Monoidal) (_hfs : Functor.CommShift e.functor ℤ)
    (_him : e.inverse.Monoidal) (_his : Functor.CommShift e.inverse ℤ),
    e.functor.IsTriangulated ∧ e.inverse.IsTriangulated

/-- Definitional unfolding of `AlgebraicGeometry.HasTensorTriangulatedEquiv`. -/
lemma hasTensorTriangulatedEquiv_def (C : Type u₁) [Category.{v₁} C] [HasZeroObject C]
    [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D] [HasZeroObject D] [Preadditive D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D] :
    HasTensorTriangulatedEquiv C D =
      (∃ (e : C ≌ D) (_hfm : e.functor.Monoidal) (_hfs : Functor.CommShift e.functor ℤ)
        (_him : e.inverse.Monoidal) (_his : Functor.CommShift e.inverse ℤ),
        e.functor.IsTriangulated ∧ e.inverse.IsTriangulated) := rfl

/-- Characterization of `HasTensorTriangulatedEquiv C D` via existence of a monoidal triangulated
equivalence. -/
@[grind =] lemma hasTensorTriangulatedEquiv_iff (C : Type u₁) [Category.{v₁} C]
    [HasZeroObject C] [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D] [HasZeroObject D]
    [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [MonoidalCategory D] :
    HasTensorTriangulatedEquiv C D ↔
      ∃ (e : C ≌ D) (_hfm : e.functor.Monoidal) (_hfs : Functor.CommShift e.functor ℤ)
        (_him : e.inverse.Monoidal) (_his : Functor.CommShift e.inverse ℤ),
        e.functor.IsTriangulated ∧ e.inverse.IsTriangulated := Iff.rfl

/-- Unconditional converse of Balmer's scheme reconstruction theorem on canonical `derivedPerfect`:
any scheme isomorphism `X ≅ Y` yields an equivalence `(derivedPerfect Y).FullSubcategory ≌
(derivedPerfect X).FullSubcategory`. -/
theorem nonempty_derivedPerfectEquiv_of_schemeIso {X Y : Scheme.{u}}
    [HasDerivedCategory.{w₁} X.Modules.{u}] [HasDerivedCategory.{w₂} Y.Modules.{u}]
    (hXY : Nonempty (X ≅ Y)) :
    Nonempty ((Scheme.Modules.derivedPerfect Y).FullSubcategory ≌
      (Scheme.Modules.derivedPerfect X).FullSubcategory) :=
  hXY.elim fun e ↦ ⟨Scheme.Modules.derivedPerfectEquivOfSchemeIso e⟩

/-- **Balmer scheme reconstruction `iff` characterization**: for Noetherian schemes `X`, `Y` with
`IsBalmerSheafReconstruction`, whenever scheme isomorphisms induce tensor-triangulated equivalences
between `C` and `D`, `Nonempty (X ≅ Y) ↔ HasTensorTriangulatedEquiv C D`. -/
theorem nonempty_schemeIso_iff_hasTensorTriangulatedEquiv
    {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    [MonoidalCategory D]
    {X Y : Scheme.{w}} [NoetherianSpace X] [NoetherianSpace Y]
    {σX : C → Set X} {σY : D → Set Y}
    (hX : IsBalmerSheafReconstruction X σX) (hY : IsBalmerSheafReconstruction Y σY)
    (hconv : Nonempty (X ≅ Y) → HasTensorTriangulatedEquiv C D) :
    Nonempty (X ≅ Y) ↔ HasTensorTriangulatedEquiv C D :=
  ⟨hconv, fun ⟨e, hfm, hfs, him, his, hft, hit⟩ ↦
    let _ := hfm; let _ := hfs; let _ := him; let _ := his
    @nonempty_schemeIso_of_isBalmerSheafReconstruction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ hX hY e hfm hfs hft him his hit⟩

/-- Functorial `iff` companion of Balmer's scheme reconstruction theorem for any family of
tensor-triangulated categories `𝒞` on Noetherian schemes admitting Balmer sheaf reconstruction and
functorial pullbacks along scheme isomorphisms. -/
theorem nonempty_schemeIso_iff_of_functorial
    (𝒞 : Scheme.{w} → Type u₁) [∀ Z, Category.{v₁} (𝒞 Z)] [∀ Z, HasZeroObject (𝒞 Z)]
    [∀ Z, Preadditive (𝒞 Z)] [∀ Z, HasShift (𝒞 Z) ℤ]
    [∀ Z (n : ℤ), (shiftFunctor (𝒞 Z) n).Additive] [∀ Z, Pretriangulated (𝒞 Z)]
    [∀ Z, IsTriangulated (𝒞 Z)] [∀ Z, MonoidalCategory (𝒞 Z)]
    (σ : ∀ Z : Scheme.{w}, 𝒞 Z → Set Z)
    (hrecon : ∀ Z : Scheme.{w}, NoetherianSpace Z → IsBalmerSheafReconstruction Z (σ Z))
    (hfun : ∀ {X Y : Scheme.{w}}, Nonempty (X ≅ Y) → HasTensorTriangulatedEquiv (𝒞 X) (𝒞 Y))
    {X Y : Scheme.{w}} [hXn : NoetherianSpace X] [hYn : NoetherianSpace Y] :
    Nonempty (X ≅ Y) ↔ HasTensorTriangulatedEquiv (𝒞 X) (𝒞 Y) :=
  nonempty_schemeIso_iff_hasTensorTriangulatedEquiv (hrecon X hXn) (hrecon Y hYn) hfun
end SchemeReconstructionIff

/-! ### 3. Concrete `[Nontrivial]` Witnesses for Balmer Sheaf Reconstruction -/
section ConcreteWitnesses
private lemma open_eq_bot_or_top_of_unique {α : Type*} [TopologicalSpace α] [Unique α]
    (U : Opens α) : U = ⊥ ∨ U = ⊤ :=
  (em ((default : α) ∈ U)).elim
    (fun h ↦ Or.inr (Opens.ext (Set.eq_univ_of_forall fun a ↦ Subsingleton.elim default a ▸ h)))
    (fun h ↦ Or.inl (Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      h (Subsingleton.elim a default ▸ ha))))

private noncomputable def balmerEndRingTopEquivSpecRat :
    balmerEndRing (PeriodicVectorCat ℚ) ⊤ ≃+* Γ(Spec (CommRingCat.of ℚ), ⊤) := by
  let C := PeriodicVectorCat ℚ; let W := balmerOpenTrW C ⊤
  have hinv : W.IsInvertedBy (𝟭 C) := fun X Y f ⟨_, _, _, hT, hZ⟩ ↦ by
    rw [BalmerSpectrum.mem_openKernel_iff] at hZ
    exact (Triangle.isZero₃_iff_isIso₁ _ hT).mp
      (hZ (PeriodicVectorCat.uniqueBalmerSpectrum ℚ).default trivial)
  let R : W.Localization ⥤ C := Localization.Construction.lift (𝟭 C) hinv
  have hQR : W.Q ⋙ R = 𝟭 C := Localization.Construction.fac (𝟭 C) hinv
  have hRQ : W.Q ⋙ (R ⋙ W.Q) = W.Q ⋙ 𝟭 W.Localization := by
    rw [← Functor.assoc, hQR, Functor.id_comp, Functor.comp_id]
  let E : C ≌ W.Localization := CategoryTheory.Equivalence.mk W.Q R (eqToIso hQR.symm)
    (Localization.liftNatIso W.Q W (W.Q ⋙ (R ⋙ W.Q)) (W.Q ⋙ 𝟭 _) (R ⋙ W.Q) (𝟭 _) (eqToIso hRQ))
  let φ1 : End (𝟙_ C) →+* balmerEndRing C ⊤ :=
    { toFun := fun f ↦ .of (W.Q.map f.asHom)
      map_one' := End.ext (W.Q.map_id _)
      map_mul' := fun f g ↦ End.ext (W.Q.map_comp g.asHom f.asHom)
      map_zero' := End.ext (W.Q.map_zero _ _)
      map_add' := fun _ _ ↦ End.ext W.Q.map_add }
  let e1 : End (𝟙_ C) ≃+* balmerEndRing C ⊤ := RingEquiv.ofBijective φ1
    ⟨fun _ _ h ↦ End.ext (E.fullyFaithfulFunctor.map_injective (congrArg End.asHom h)),
     fun g ↦ let ⟨f, hf⟩ := E.fullyFaithfulFunctor.map_surjective g.asHom; ⟨.of f, End.ext hf⟩⟩
  let e2a : End (𝟙_ C) ≃+* End (ModuleCat.of ℚ ℚ) :=
    { toFun := fun f ↦ .of f.asHom.hom
      invFun := fun f ↦ .of (FGModuleCat.ofHom f.asHom.hom)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let e2b : (ℚ →ₗ[ℚ] ℚ) ≃+* ℚ :=
    { toFun := fun f ↦ f 1
      invFun := fun q ↦ LinearMap.toSpanSingleton ℚ ℚ q
      left_inv := fun f ↦ LinearMap.ext fun x ↦ by
        change x • f 1 = f x; rw [← f.map_smul, smul_eq_mul, mul_one]
      right_inv := fun q ↦ by change (1 : ℚ) • q = q; exact one_smul ℚ q
      map_mul' := fun f g ↦ by
        change f (g 1) = f 1 * g 1; have := f.map_smul (g 1) (1 : ℚ)
        rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at this; exact this
      map_add' := fun _ _ ↦ rfl }
  let e2 : End (𝟙_ C) ≃+* ℚ := e2a.trans ((ModuleCat.endRingEquiv _).trans e2b)
  exact e1.symm.trans (e2.trans (Scheme.ΓSpecIso (CommRingCat.of ℚ)).symm.commRingCatIsoToRingEquiv)

/-- Unconditional positive witness for `IsBalmerSheafReconstruction`: `Spec ℚ` with the support
`periodicVectorSupportRat` on `PeriodicVectorCat ℚ`. -/
theorem isBalmerSheafReconstruction_specRat_periodicVectorCat :
    IsBalmerSheafReconstruction (Spec (CommRingCat.of ℚ)) periodicVectorSupportRat := by
  classical
  let X := Spec (CommRingCat.of ℚ); let C := PeriodicVectorCat ℚ
  let _ : Unique (BalmerSpectrum C) := PeriodicVectorCat.uniqueBalmerSpectrum ℚ
  have : IsThomasonSupport periodicVectorSupportRat := isThomasonSupport_periodicVectorCat_rat
  let g : C(X, BalmerSpectrum C) :=
    isThomasonSupport_periodicVectorCat_rat.toIsBalmerSupport.toBalmerSpectrum
  have hcomap_bot : Opens.comap g ⊥ = ⊥ := rfl
  let η : ∀ U : Opens (BalmerSpectrum C), balmerEndRing C U →+* Γ(X, Opens.comap g U) := fun U ↦
    if hU : U = ⊤ then
      (X.presheaf.map (eqToHom (by rw [hU]; rfl)).op).hom.comp
        (balmerEndRingTopEquivSpecRat.toRingHom.comp (balmerEndRingMap (le_of_eq hU.symm)))
    else
      have hUb : U = ⊥ := (open_eq_bot_or_top_of_unique U).resolve_right hU
      have : Subsingleton Γ(X, Opens.comap g U) := by rw [hUb, hcomap_bot]; infer_instance
      { toFun := fun _ ↦ 0, map_one' := Subsingleton.elim _ _,
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _,
        map_zero' := rfl, map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  have hηTop : η ⊤ = balmerEndRingTopEquivSpecRat.toRingHom := by
    simp only [η, ↓reduceDIte, balmerEndRingMap_refl, RingHom.comp_id]
    ext r; change (X.presheaf.map (𝟙 _)).hom _ = _; simp only [CategoryTheory.Functor.map_id]; rfl
  have hηCompat : IsBalmerEndCompatible g X.presheaf η := fun {U V} hVU ↦ by
    rcases open_eq_bot_or_top_of_unique V with rfl | rfl
    · have : Subsingleton Γ(X, Opens.comap g ⊥) := by rw [hcomap_bot]; infer_instance
      exact RingHom.ext fun _ ↦ Subsingleton.elim _ _
    · obtain rfl : U = ⊤ := top_unique hVU
      ext r; simp only [RingHom.comp_apply, balmerEndRingMap_refl, RingHom.id_apply]
      change (X.presheaf.map (𝟙 _)).hom (η ⊤ r) = η ⊤ r; simp
  refine { toIsThomasonSupport := isThomasonSupport_periodicVectorCat_rat
           exists_sheafification := ⟨η, hηCompat, fun ℱ hℱ φ hφ ↦ ?_⟩ }
  have hℱBot : Subsingleton (ℱ.obj (op ⊥)) := CommRingCat.subsingleton_of_isTerminal <|
    TopCat.Sheaf.isTerminalOfEmpty (C := CommRingCat.{0}) (X := (X : TopCat.{0})) ⟨ℱ, hℱ⟩
  let ψTop : X.presheaf.obj (op ⊤) ⟶ ℱ.obj (op ⊤) :=
    CommRingCat.ofHom (R := X.presheaf.obj (op ⊤)) (S := ℱ.obj (op ⊤))
      ((φ ⊤).comp balmerEndRingTopEquivSpecRat.symm.toRingHom)
  let ψApp : ∀ V : (Opens X)ᵒᵖ, X.presheaf.obj V ⟶ ℱ.obj V := fun V ↦
    if hV : V.unop = ⊤ then
      X.presheaf.map (eqToHom (by rw [hV])).op ≫ ψTop ≫ ℱ.map (eqToHom (by rw [hV])).op
    else
      have hVb : V.unop = ⊥ := (open_eq_bot_or_top_of_unique V.unop).resolve_right hV
      have : Subsingleton (ℱ.obj V) := by
        cases V with | op W => dsimp at hVb; subst hVb; exact hℱBot
      CommRingCat.ofHom (R := X.presheaf.obj V) (S := ℱ.obj V)
        { toFun := fun _ ↦ 0, map_one' := Subsingleton.elim _ _,
          map_mul' := fun _ _ ↦ Subsingleton.elim _ _,
          map_zero' := rfl, map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  have hψAppTop : ψApp (op ⊤) = ψTop := by
    simp only [ψApp, unop_op, ↓reduceDIte, eqToHom_refl, op_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  let ψ : X.presheaf ⟶ ℱ :=
    { app := ψApp
      naturality := fun {V₁ V₂} i ↦ by
        rcases open_eq_bot_or_top_of_unique V₂.unop with h2 | h2
        · have : Subsingleton (ℱ.obj V₂) := by
            cases V₂ with | op W => dsimp at h2; subst h2; exact hℱBot
          ext r; exact Subsingleton.elim _ _
        · have h1 : V₁.unop = ⊤ := top_unique (h2 ▸ leOfHom i.unop)
          cases V₁ with | op W₁ => cases V₂ with | op W₂ =>
          dsimp at h1 h2; subst h1; subst h2
          obtain rfl : i = 𝟙 (op ⊤) := Subsingleton.elim _ _; simp }
  refine ⟨ψ, fun U ↦ ?_, fun ψ' hψ' ↦ ?_⟩
  · rcases open_eq_bot_or_top_of_unique U with rfl | rfl
    · exact RingHom.ext fun _ ↦ hℱBot.elim _ _
    · change (ψApp (op ⊤)).hom.comp (η ⊤) = φ ⊤
      rw [hψAppTop, hηTop]; ext r
      change (φ ⊤) (balmerEndRingTopEquivSpecRat.symm (balmerEndRingTopEquivSpecRat r)) = (φ ⊤) r
      rw [RingEquiv.symm_apply_apply]
  · ext V r; rcases open_eq_bot_or_top_of_unique V with rfl | rfl
    · exact hℱBot.elim _ _
    · have hTop := RingHom.congr_fun (hψ' ⊤) (balmerEndRingTopEquivSpecRat.symm r)
      rw [hηTop] at hTop
      change (ψ'.app (op ⊤)).hom (balmerEndRingTopEquivSpecRat
        (balmerEndRingTopEquivSpecRat.symm r)) = (φ ⊤) (balmerEndRingTopEquivSpecRat.symm r) at hTop
      rw [RingEquiv.apply_symm_apply] at hTop
      change (ψ'.app (op ⊤)).hom r = (ψApp (op ⊤)).hom r; rw [hψAppTop]; exact hTop

/-- Negative witness: constant `Set.univ` on `PeriodicVectorCat ℚ` fails
`IsBalmerSheafReconstruction` over `Spec ℚ`. -/
theorem not_isBalmerSheafReconstruction_const_univ_specRat :
    ¬ IsBalmerSheafReconstruction (Spec (CommRingCat.of ℚ))
      (fun _ : PeriodicVectorCat ℚ ↦ (Set.univ : Set (Spec (CommRingCat.of ℚ)))) :=
  fun h ↦ not_isThomasonSupport_const_univ_rat h.toIsThomasonSupport
end ConcreteWitnesses
end AlgebraicGeometry
