module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic

/-!
# Affine-Pair and Global Base Change of Relative Projective Spectra

For an arbitrary scheme morphism `f : Y ⟶ X` and an `ℕ`-graded quasi-coherent `𝒪_X`-algebra `A`,
we establish affine-pair base change of graded sections over affine opens `V ≤ f ⁻¹ᵁ U`, deduce
Cartesian chart squares for `Proj`, and glue them to the canonical first projection
`relativeProjPullbackFst f A : Proj_Y(f^* A) ⟶ Proj_X(A)` and pullback isomorphism
`relativeProjPullbackIso f A : Proj_Y(f^* A) ≅ Proj_X(A) ×_X Y`.

## Main declarations

* `pullbackRestrictGradedSections`, `pullbackRestrictGradedSectionsGradedHom`,
  `algebraPullbackGradedSections`, `isBaseChange_pullbackRestrictGradedSections`,
  `isPushout_pullbackRestrictGradedSections`,
  `irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom`,
  `isPullback_proj_pullbackRestrictGradedSections`: affine-pair base change of graded sections
  and Cartesian chart squares.
* `relativeProjPullbackFst`, `relativeProjCover_f_relativeProjPullbackFst`,
  `relativeProjPullbackFst_unique`, `relativeProjPullbackFst_toBase`,
  `isPullback_relativeProjPullbackFst`, `relativeProjPullbackIso`: global base-change morphism,
  Cartesian square, and canonical pullback isomorphism.
-/

public section

open CategoryTheory Limits MonoidalCategory DirectSum Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (A : GradedQuasicoherentAlgebra X)

/-! ### 1. Affine-pair pullback of graded sections -/

section AffinePair

variable {U : X.Opens} {V : Y.Opens} (hVU : V ≤ f ⁻¹ᵁ U)

/-- Pullback of graded sections of `A` over `U` followed by restriction to `V ≤ f ⁻¹ᵁ U`. -/
def pullbackRestrictGradedSections :
    (⨁ n, Γ(A.obj.X n, U)) →+* ⨁ n, Γ(((pullback f).obj A).obj.X n, V) :=
  (((pullback f).obj A).obj.restrictGradedSections (homOfLE hVU)).comp
    (pullbackGradedSections f A (le_refl (f ⁻¹ᵁ U)))

/-- Definitional unfolding of `pullbackRestrictGradedSections`. -/
lemma pullbackRestrictGradedSections_def :
    pullbackRestrictGradedSections f A hVU =
      (((pullback f).obj A).obj.restrictGradedSections (homOfLE hVU)).comp
        (pullbackGradedSections f A (le_refl (f ⁻¹ᵁ U))) := (rfl)

/-- Componentwise formula for `pullbackRestrictGradedSections`. -/
@[simp] lemma pullbackRestrictGradedSections_apply (x : ⨁ n, Γ(A.obj.X n, U)) (n : ℕ) :
    pullbackRestrictGradedSections f A hVU x n =
      (eqToHom (pullback_obj_obj_X f A n).symm).app V
        (f.pullbackSectionsLE (A.obj.X n) U V hVU (x n)) := by
  rw [pullbackRestrictGradedSections_def, restrictGradedSections_comp_pullbackGradedSections,
    pullbackGradedSections_apply]

/-- `pullbackRestrictGradedSections` on a homogeneous summand `DirectSum.of _ n x`. -/
@[simp] lemma pullbackRestrictGradedSections_of (n : ℕ) (x : Γ(A.obj.X n, U)) :
    pullbackRestrictGradedSections f A hVU (DirectSum.of _ n x) =
      DirectSum.of _ n ((eqToHom (pullback_obj_obj_X f A n).symm).app V
        (f.pullbackSectionsLE (A.obj.X n) U V hVU x)) := by
  rw [pullbackRestrictGradedSections_def, restrictGradedSections_comp_pullbackGradedSections,
    pullbackGradedSections_of]

/-- `pullbackRestrictGradedSections` lies over `f.appLE U V hVU : Γ(X, U) ⟶ Γ(Y, V)`. -/
@[simp] lemma pullbackRestrictGradedSections_algebraMap (r : Γ(X, U)) :
    pullbackRestrictGradedSections f A hVU (algebraMap Γ(X, U) (⨁ n, Γ(A.obj.X n, U)) r) =
      algebraMap Γ(Y, V) (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) (f.appLE U V hVU r) := by
  rw [pullbackRestrictGradedSections_def, restrictGradedSections_comp_pullbackGradedSections,
    pullbackGradedSections_algebraMap]

/-- Graded ring homomorphism of pullback-and-restriction over `V ≤ f ⁻¹ᵁ U`. -/
def pullbackRestrictGradedSectionsGradedHom :
    A.obj.gradedSectionsGrading U →+*ᵍ ((pullback f).obj A).obj.gradedSectionsGrading V :=
  (((pullback f).obj A).obj.restrictGradedSectionsGradedHom (homOfLE hVU)).comp
    (pullbackGradedSectionsGradedHom f A (le_refl (f ⁻¹ᵁ U)))

/-- Definitional unfolding of `pullbackRestrictGradedSectionsGradedHom`. -/
lemma pullbackRestrictGradedSectionsGradedHom_def :
    pullbackRestrictGradedSectionsGradedHom f A hVU =
      (((pullback f).obj A).obj.restrictGradedSectionsGradedHom (homOfLE hVU)).comp
        (pullbackGradedSectionsGradedHom f A (le_refl (f ⁻¹ᵁ U))) := (rfl)

/-- Underlying ring homomorphism of `pullbackRestrictGradedSectionsGradedHom`. -/
@[simp] theorem pullbackRestrictGradedSectionsGradedHom_toRingHom :
    (pullbackRestrictGradedSectionsGradedHom f A hVU).toRingHom =
      pullbackRestrictGradedSections f A hVU := by
  ext x; simp [pullbackRestrictGradedSectionsGradedHom_def, pullbackRestrictGradedSections_def]

/-- Evaluating `pullbackRestrictGradedSectionsGradedHom` gives `pullbackRestrictGradedSections`. -/
@[simp] theorem pullbackRestrictGradedSectionsGradedHom_apply (x : ⨁ n, Γ(A.obj.X n, U)) :
    pullbackRestrictGradedSectionsGradedHom f A hVU x = pullbackRestrictGradedSections f A hVU x :=
  by simp [pullbackRestrictGradedSectionsGradedHom_def, pullbackRestrictGradedSections_def]

/-- Compatibility of `pullbackRestrictGradedSectionsGradedHom` with nested opens `U' ≤ U` and
`V' ≤ V`. -/
theorem pullbackRestrictGradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom
    {U' : X.Opens} {V' : Y.Opens} (i : U' ⟶ U) (j : V' ⟶ V) (hV'U' : V' ≤ f ⁻¹ᵁ U') :
    (pullbackRestrictGradedSectionsGradedHom f A hV'U').comp
        (A.obj.restrictGradedSectionsGradedHom i) =
      (((pullback f).obj A).obj.restrictGradedSectionsGradedHom j).comp
        (pullbackRestrictGradedSectionsGradedHom f A hVU) := by
  refine GradedRingHom.ext fun x ↦ DFinsupp.ext fun n ↦ ?_
  simp only [GradedRingHom.comp_apply, pullbackRestrictGradedSectionsGradedHom_apply,
    CommMon.restrictGradedSectionsGradedHom_apply, pullbackRestrictGradedSections_apply,
    CommMon.restrictGradedSections_apply]
  rw [Scheme.Hom.pullbackSectionsLE_map f (A.obj.X n) U V' (j.le.trans hVU) i hV'U' (x n)]
  have hn := congr($((eqToHom (pullback_obj_obj_X f A n).symm).mapPresheaf.naturality j.op)
    (f.pullbackSectionsLE (A.obj.X n) U V hVU (x n)))
  simp only [Scheme.Modules.mapPresheaf_app, ConcreteCategory.comp_apply] at hn
  refine Eq.trans ?_ hn; congr 1
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
    ← ((Scheme.Modules.pullback f).obj (A.obj.X n)).presheaf.map_comp_apply]; rfl

/-- Naturality of `pullbackRestrictGradedSectionsGradedHom` with respect to `φ : B ⟶ A`. -/
theorem gradedSectionsGradedHom_comp_pullbackRestrictGradedSectionsGradedHom
    {A B : GradedQuasicoherentAlgebra X} (φ : B ⟶ A) :
    (CommMon.gradedSectionsGradedHom ((pullback f).map φ).hom V).comp
        (pullbackRestrictGradedSectionsGradedHom f B hVU) =
      (pullbackRestrictGradedSectionsGradedHom f A hVU).comp
        (CommMon.gradedSectionsGradedHom φ.hom U) := by
  refine GradedRingHom.ext fun x ↦ DFinsupp.ext fun n ↦ ?_
  simp only [GradedRingHom.comp_apply, CommMon.gradedSectionsGradedHom_apply,
    pullbackRestrictGradedSectionsGradedHom_apply, CommMon.gradedSectionsMap_apply,
    pullbackRestrictGradedSections_apply]
  have hmap := congr($((pullback_map_hom_hom_hom f φ n)).app V
    ((eqToHom (pullback_obj_obj_X f B n).symm).app V
      (f.pullbackSectionsLE (B.obj.X n) U V hVU (x n))))
  have hcancel := congr($((eqToHom_trans_assoc (pullback_obj_obj_X f B n).symm
    (pullback_obj_obj_X f B n) ((Scheme.Modules.pullback f).map (φ.hom.hom.hom n)))).app V
      (f.pullbackSectionsLE (B.obj.X n) U V hVU (x n)))
  simp only [eqToHom_refl, Category.id_comp, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply] at hmap hcancel
  exact hmap.trans (congrArg ((eqToHom (pullback_obj_obj_X f A n).symm).app V)
    (hcancel.trans (f.pullbackSectionsLE_naturality (B.obj.X n) U V hVU (φ.hom.hom.hom n) (x n))))

/-- The `Γ(X, U)`-algebra structure on `⨁ n, Γ((f^* A)ₙ, V)` via `f.appLE U V hVU`. -/
abbrev algebraPullbackGradedSections :
    let := (f.appLE U V hVU).hom.toAlgebra
    Algebra Γ(X, U) (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) :=
  let := (f.appLE U V hVU).hom.toAlgebra
  let _ (n : ℕ) : Module Γ(X, U) Γ(((pullback f).obj A).obj.X n, V) :=
    Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
  have _ (n : ℕ) : IsScalarTower Γ(X, U) Γ(Y, V) Γ(((pullback f).obj A).obj.X n, V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  Algebra.ofModule
    (fun r _ _ ↦ by rw [← algebraMap_smul Γ(Y, V) r, ← algebraMap_smul Γ(Y, V) r, smul_mul_assoc])
    (fun r _ _ ↦ by rw [← algebraMap_smul Γ(Y, V) r, ← algebraMap_smul Γ(Y, V) r, mul_smul_comm])

/-- With `algebraPullbackGradedSections`, `pullbackRestrictGradedSectionsGradedHom` is
`Γ(X, U)`-linear on scalars. -/
theorem pullbackRestrictGradedSections_algebraMap_eq (r : Γ(X, U)) :
    let := (f.appLE U V hVU).hom.toAlgebra
    let := algebraPullbackGradedSections f A hVU
    pullbackRestrictGradedSectionsGradedHom f A hVU
        (algebraMap Γ(X, U) (⨁ n, Γ(A.obj.X n, U)) r) =
      algebraMap Γ(X, U) (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) r := by
  intro _ _
  let _ (n : ℕ) : Module Γ(X, U) Γ(((pullback f).obj A).obj.X n, V) :=
    Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
  have _ (n : ℕ) : IsScalarTower Γ(X, U) Γ(Y, V) Γ(((pullback f).obj A).obj.X n, V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  rw [pullbackRestrictGradedSectionsGradedHom_apply, pullbackRestrictGradedSections_algebraMap,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact algebraMap_smul Γ(Y, V) r (1 : ⨁ n, Γ(((pullback f).obj A).obj.X n, V))

private def pullbackRestrictDegreeLinearMap (n : ℕ) :
    let := (f.appLE U V hVU).hom.toAlgebra
    let _ : Module Γ(X, U) Γ(((pullback f).obj A).obj.X n, V) :=
      Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
    Γ(A.obj.X n, U) →ₗ[Γ(X, U)] Γ(((pullback f).obj A).obj.X n, V) := by
  intro _ _
  refine
    { toFun s := (eqToHom (pullback_obj_obj_X f A n).symm).app V
        (f.pullbackSectionsLE (A.obj.X n) U V hVU s)
      map_add' _ _ := by simp
      map_smul' r x := by rw [RingHom.id_apply, map_smulₛₗ, Scheme.Modules.Hom.app_smul]; rfl }

private lemma isBaseChange_pullbackSectionsLE_module (M : X.Modules) [M.IsQuasicoherent]
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    let := (f.appLE U V hVU).hom.toAlgebra
    let _ : Module Γ(X, U) Γ((Scheme.Modules.pullback f).obj M, V) :=
      Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
    have : IsScalarTower Γ(X, U) Γ(Y, V) Γ((Scheme.Modules.pullback f).obj M, V) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange Γ(Y, V)
      ({ toFun := f.pullbackSectionsLE M U V hVU, map_add' := map_add _
         map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, map_smulₛₗ]; rfl } :
        Γ(M, U) →ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback f).obj M, V)) := by
  intro _ _ stM
  have hid {Z : Scheme.{u}} (W : Z.Opens) (hW : W ≤ (𝟙 Z) ⁻¹ᵁ W) (r : Γ(Z, W)) :
      Scheme.Hom.appLE (𝟙 Z) W W hW r = r := by
    rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply, Scheme.Hom.id_app]
    exact congr($(Z.presheaf.map_id (op W)) r)
  have hUX : U ≤ (𝟙 X) ⁻¹ᵁ U := le_rfl
  have hUY : V = f ⁻¹ᵁ U ⊓ (𝟙 Y) ⁻¹ᵁ V := by ext y; exact ⟨fun hy ↦ ⟨hVU hy, hy⟩, fun hy ↦ hy.2⟩
  let algX : Algebra Γ(X, U) Γ(X, U) := (Scheme.Hom.appLE (𝟙 X) U U hUX).hom.toAlgebra
  let algY : Algebra Γ(Y, V) Γ(Y, V) :=
    (Scheme.Hom.appLE (𝟙 Y) V V (hUY.le.trans inf_le_right)).hom.toAlgebra
  have stX : @IsScalarTower Γ(X, U) Γ(X, U) Γ(M, U) algX.toSMul inferInstance inferInstance :=
    @IsScalarTower.of_algebraMap_smul _ _ _ inferInstance _ algX inferInstance inferInstance
      fun r m ↦ by change (Scheme.Hom.appLE (𝟙 X) U U hUX r) • m = r • m; rw [hid]
  have stY : @IsScalarTower Γ(Y, V) Γ(Y, V) Γ((Scheme.Modules.pullback f).obj M, V)
      algY.toSMul inferInstance inferInstance :=
    @IsScalarTower.of_algebraMap_smul _ _ _ inferInstance _ algY inferInstance inferInstance
      fun r m ↦ by change (Scheme.Hom.appLE (𝟙 Y) V V _ r) • m = r • m; rw [hid]
  have hbc := @Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear X Y X Y (𝟙 X) (𝟙 Y) f f M
    inferInstance (IsPullback.of_id_snd (f := f)) U hU V hV hVU U hUX hU V hUY
    inferInstance inferInstance inferInstance stX stY stM
  convert hbc using 1
  ext s
  exact (@Scheme.Hom.pullbackSectionsLEBaseLinear_apply X Y X Y (𝟙 X) (𝟙 Y) f f M
    (IsPullback.of_id_snd (f := f)).toCommSq U V hVU U hUX V
    (hUY.le.trans inf_le_left) (hUY.le.trans inf_le_right)
    inferInstance inferInstance inferInstance stX stY stM s).symm

private lemma isBaseChange_comp_eqToHom_sections {R : Type u} [CommRing R] (V : Y.Opens)
    [Algebra R Γ(Y, V)] {P : Type u} [AddCommGroup P] [Module R P] {M₁ M₂ : Y.Modules}
    (h : M₁ = M₂) :
    let _ : Module R Γ(M₁, V) := Module.compHom _ (algebraMap R Γ(Y, V))
    have : IsScalarTower R Γ(Y, V) Γ(M₁, V) := .of_algebraMap_smul fun _ _ ↦ rfl
    let _ : Module R Γ(M₂, V) := Module.compHom _ (algebraMap R Γ(Y, V))
    have : IsScalarTower R Γ(Y, V) Γ(M₂, V) := .of_algebraMap_smul fun _ _ ↦ rfl
    ∀ (g : P →ₗ[R] Γ(M₁, V)) (g' : P →ₗ[R] Γ(M₂, V)),
      (∀ p, g' p = (eqToHom h).app V (g p)) → IsBaseChange Γ(Y, V) g → IsBaseChange Γ(Y, V) g' := by
  subst h; intro _ _ _ _ g g' hg' hg
  exact (LinearMap.ext fun p ↦ (hg' p).symm) ▸ hg

private lemma withAlgebraPullbackGradedSections {P : Prop}
    (h : let := (f.appLE U V hVU).hom.toAlgebra
      let _ (n : ℕ) : Module Γ(X, U) Γ(((pullback f).obj A).obj.X n, V) :=
        Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
      have _ (n : ℕ) : IsScalarTower Γ(X, U) Γ(Y, V) Γ(((pullback f).obj A).obj.X n, V) :=
        .of_algebraMap_smul fun _ _ ↦ rfl
      let := algebraPullbackGradedSections f A hVU
      P) : P := h

/-- **Base change of graded sections over an affine pair**: `⨁ n, Γ((f^* A)ₙ, V)` is the base
change `Γ(Y, V) ⊗[Γ(X, U)] (⨁ n, Γ(Aₙ, U))` for affine `U` and `V ≤ f ⁻¹ᵁ U`. -/
theorem isBaseChange_pullbackRestrictGradedSections (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    let := (f.appLE U V hVU).hom.toAlgebra
    let _ (n : ℕ) : Module Γ(X, U) Γ(((pullback f).obj A).obj.X n, V) :=
      Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
    have _ (n : ℕ) : IsScalarTower Γ(X, U) Γ(Y, V) Γ(((pullback f).obj A).obj.X n, V) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    let := algebraPullbackGradedSections f A hVU
    IsBaseChange Γ(Y, V)
      (AlgHom.mk (R := Γ(X, U))
        (pullbackRestrictGradedSectionsGradedHom f A hVU).toRingHom
        (pullbackRestrictGradedSections_algebraMap_eq f A hVU)).toLinearMap := by
  intro _ _ _ _
  have hρ (n : ℕ) : IsBaseChange Γ(Y, V) (pullbackRestrictDegreeLinearMap f A hVU n) := by
    let _ : Module Γ(X, U) Γ((Scheme.Modules.pullback f).obj (A.obj.X n), V) :=
      Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
    have : IsScalarTower Γ(X, U) Γ(Y, V) Γ((Scheme.Modules.pullback f).obj (A.obj.X n), V) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    exact isBaseChange_comp_eqToHom_sections V (pullback_obj_obj_X f A n).symm _ _ (fun _ ↦ rfl)
      (isBaseChange_pullbackSectionsLE_module f hVU (A.obj.X n) hU hV)
  convert IsBaseChange.directSum hρ using 1
  refine DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.lof_eq_of,
      AlgHom.toLinearMap_apply, AlgHom.coe_mk, pullbackRestrictGradedSectionsGradedHom_toRingHom,
      pullbackRestrictGradedSections_of]; rfl

/-- **Pushout square of graded sections over an affine pair** `V ≤ f ⁻¹ᵁ U` in `CommRingCat`. -/
theorem isPushout_pullbackRestrictGradedSections (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsPushout (f.appLE U V hVU)
      (CommRingCat.ofHom (algebraMap Γ(X, U) (⨁ n, Γ(A.obj.X n, U))))
      (CommRingCat.ofHom (algebraMap Γ(Y, V) (⨁ n, Γ(((pullback f).obj A).obj.X n, V))))
      (CommRingCat.ofHom (pullbackRestrictGradedSections f A hVU)) := by
  refine withAlgebraPullbackGradedSections f A hVU ?_; intro _ _ _ _
  let := (pullbackRestrictGradedSections f A hVU).toAlgebra
  have : IsScalarTower Γ(X, U) (⨁ n, Γ(A.obj.X n, U))
      (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) :=
    .of_algebraMap_eq fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, ← pullbackRestrictGradedSectionsGradedHom_apply,
        pullbackRestrictGradedSections_algebraMap_eq]
  refine CommRingCat.isPushout_iff_isPushout.mpr ⟨?_⟩
  convert isBaseChange_pullbackRestrictGradedSections f A hVU hU hV using 1
  ext x; simp [RingHom.algebraMap_toAlgebra]

/-- **Irrelevant-ideal containment over an affine pair** `V ≤ f ⁻¹ᵁ U`. -/
theorem irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    HomogeneousIdeal.irrelevant (((pullback f).obj A).obj.gradedSectionsGrading V) ≤
      (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U)).map
        (pullbackRestrictGradedSectionsGradedHom f A hVU) :=
  withAlgebraPullbackGradedSections f A hVU (by
    intro _ _ _ _
    exact HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (A.obj.gradedSectionsGrading U)
      (pullbackRestrictGradedSectionsGradedHom f A hVU)
      (pullbackRestrictGradedSections_algebraMap_eq f A hVU)
      (isBaseChange_pullbackRestrictGradedSections f A hVU hU hV))

/-- **Cartesian chart square over an affine pair**: for affine opens `U` of `X` and `V ≤ f ⁻¹ᵁ U`
of `Y`, the projective chart map forms a Cartesian square over `Spec.map (f.appLE U V hVU)`. -/
theorem isPullback_proj_pullbackRestrictGradedSections
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsPullback
      (Proj.map (pullbackRestrictGradedSectionsGradedHom f A hVU)
        (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A hVU hU hV))
      (Proj.toSpecCoeff (((pullback f).obj A).obj.gradedSectionsGrading V))
      (Proj.toSpecCoeff (A.obj.gradedSectionsGrading U))
      (Spec.map (f.appLE U V hVU)) :=
  withAlgebraPullbackGradedSections f A hVU (by
    intro _ _ _ _
    exact Proj.isPullback_map_of_isBaseChange (𝒜 := A.obj.gradedSectionsGrading U)
      (ℬ := ((pullback f).obj A).obj.gradedSectionsGrading V)
      (pullbackRestrictGradedSectionsGradedHom f A hVU)
      (pullbackRestrictGradedSections_algebraMap_eq f A hVU)
      (isBaseChange_pullbackRestrictGradedSections f A hVU hU hV))

end AffinePair

/-! ### 2. Base change of the relative `Proj` -/

section BaseChange

private abbrev AffinePairIndex : Type u :=
  { p : X.AffineZariskiSite × Y.AffineZariskiSite // p.2.toOpens ≤ f ⁻¹ᵁ p.1.toOpens }

private def affinePairProjCover : ((pullback f).obj A).obj.relativeProj.OpenCover :=
  Scheme.Cover.mkOfCovers (AffinePairIndex f)
    (fun p ↦ Proj (((pullback f).obj A).obj.gradedSectionsGrading p.1.2.toOpens))
    (fun p ↦ ((pullback f).obj A).obj.relativeProjCover.f p.1.2)
    (fun z ↦ by
      let y := ((pullback f).obj A).obj.relativeProjToBase z
      obtain ⟨U, hU, hyU, -⟩ :=
        exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f y))
      obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ f ⁻¹ᵁ U from hyU)
      have hzV : z ∈ ((pullback f).obj A).obj.relativeProjToBase ⁻¹ᵁ V := hyV
      rw [((pullback f).obj A).obj.relativeProjToBase_preimage ⟨V, hV⟩] at hzV
      obtain ⟨w, hw⟩ := hzV; exact ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, w, hw⟩)
    (fun p ↦ ((pullback f).obj A).obj.isOpenImmersion_relativeProjCover_f p.1.2)

private def affinePairChartHom (p : AffinePairIndex f) :
    (affinePairProjCover f A).X p ⟶ A.obj.relativeProj :=
  Proj.map (pullbackRestrictGradedSectionsGradedHom f A p.2)
      (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A p.2 p.1.1.2 p.1.2.2) ≫
    A.obj.relativeProjCover.f p.1.1

private lemma affinePairChartHom_restrict (p : AffinePairIndex f)
    {u₀ : X.AffineZariskiSite} {w : Y.AffineZariskiSite}
    (i : u₀ ⟶ p.1.1) (j : w ⟶ p.1.2) (hwu : w.toOpens ≤ f ⁻¹ᵁ u₀.toOpens) :
    ((pullback f).obj A).obj.relativeProjGluingData.functor.map j ≫ affinePairChartHom f A p =
      affinePairChartHom f A ⟨(u₀, w), hwu⟩ := by
  change ((pullback f).obj A).obj.relativeProjGluingData.functor.map j ≫
      (Proj.map (pullbackRestrictGradedSectionsGradedHom f A p.2)
        (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A p.2 p.1.1.2 p.1.2.2) ≫
        A.obj.relativeProjCover.f p.1.1) =
    Proj.map (pullbackRestrictGradedSectionsGradedHom f A hwu)
      (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A hwu u₀.2 w.2) ≫
      A.obj.relativeProjCover.f u₀
  have hproj :
      Proj.map (((pullback f).obj A).obj.restrictGradedSectionsGradedHom
          ((Scheme.AffineZariskiSite.toOpensFunctor Y).map j))
        (((pullback f).obj A).obj.irrelevant_le_map_restrictGradedSections_toOpensFunctor
          j) ≫
        Proj.map (pullbackRestrictGradedSectionsGradedHom f A p.2)
          (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A p.2 p.1.1.2 p.1.2.2) =
      Proj.map (pullbackRestrictGradedSectionsGradedHom f A hwu)
        (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A hwu u₀.2 w.2) ≫
        Proj.map (A.obj.restrictGradedSectionsGradedHom
            ((Scheme.AffineZariskiSite.toOpensFunctor X).map i))
          (A.obj.irrelevant_le_map_restrictGradedSections_toOpensFunctor i) :=
    (Proj.map_comp _ _ _ _).symm.trans <| (Proj.map_congr
      (pullbackRestrictGradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom f A p.2
        ((Scheme.AffineZariskiSite.toOpensFunctor X).map i)
        ((Scheme.AffineZariskiSite.toOpensFunctor Y).map j) hwu).symm _
      (HomogeneousIdeal.irrelevant_le_map_comp
        (A.obj.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)
        (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A hwu u₀.2 w.2))).trans
      (Proj.map_comp _ _ _ _)
  let targetRight := Proj.map (pullbackRestrictGradedSectionsGradedHom f A p.2)
    (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A p.2 p.1.1.2 p.1.2.2) ≫
    A.obj.relativeProjCover.f p.1.1
  refine ((congrArg (· ≫ targetRight)
    (((pullback f).obj A).obj.relativeProjGluingData_functor_map j)).trans
    (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (· ≫ A.obj.relativeProjCover.f p.1.1) hproj).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (congrArg (· ≫ A.obj.relativeProjCover.f p.1.1)
    (A.obj.relativeProjGluingData_functor_map i).symm)).trans
    (congrArg (_ ≫ ·) (colimit.w A.obj.relativeProjGluingData.functor i))

private lemma affinePairChartHom_agrees (p₁ p₂ : AffinePairIndex f) :
    Limits.pullback.fst ((affinePairProjCover f A).f p₁) ((affinePairProjCover f A).f p₂) ≫
        affinePairChartHom f A p₁ =
      Limits.pullback.snd ((affinePairProjCover f A).f p₁) ((affinePairProjCover f A).f p₂) ≫
        affinePairChartHom f A p₂ := by
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  let FA := ((pullback f).obj A).obj; let c := affinePairProjCover f A
  have _ (p : AffinePairIndex f) : IsOpenImmersion (c.f p) := c.map_prop p
  have : IsOpenImmersion (Limits.pullback.fst (c.f p₁) (c.f p₂)) :=
    MorphismProperty.pullback_fst (P := @IsOpenImmersion) (c.f p₁) (c.f p₂) (c.map_prop p₂)
  let z := (Limits.pullback.fst (c.f p₁) (c.f p₂) ≫ c.f p₁) x
  have hz₁ : z ∈ FA.relativeProjToBase ⁻¹ᵁ p₁.1.2.toOpens :=
    (FA.relativeProjToBase_preimage p₁.1.2).symm ▸ ⟨Limits.pullback.fst (c.f p₁) (c.f p₂) x, rfl⟩
  have hz₂ : z ∈ FA.relativeProjToBase ⁻¹ᵁ p₂.1.2.toOpens :=
    (FA.relativeProjToBase_preimage p₂.1.2).symm ▸ ⟨Limits.pullback.snd (c.f p₁) (c.f p₂) x,
      (congr($((Limits.pullback.condition (f := c.f p₁) (g := c.f p₂))) x)).symm⟩
  let y := FA.relativeProjToBase z
  obtain ⟨r₁, r₂, hr₁₂, hyr₁⟩ :=
    exists_basicOpen_le_affine_inter p₁.1.1.2 p₂.1.1.2 (f y) ⟨p₁.2 hz₁, p₂.2 hz₂⟩
  let u₀ := p₁.1.1.basicOpen r₁
  obtain ⟨s₀, hs₀u, hys₀⟩ := p₁.1.2.2.exists_basicOpen_le (⟨y, hyr₁⟩ : ↥(f ⁻¹ᵁ u₀.toOpens)) hz₁
  let v' := p₁.1.2.basicOpen s₀
  obtain ⟨t₁, t₂, ht₁₂, hyt₁⟩ := exists_basicOpen_le_affine_inter v'.2 p₂.1.2.2 y ⟨hys₀, hz₂⟩
  let w := v'.basicOpen t₁
  have hwu : w.toOpens ≤ f ⁻¹ᵁ u₀.toOpens := (Y.basicOpen_le t₁).trans hs₀u
  have j₁ : w ⟶ p₁.1.2 := homOfLE (v'.basicOpen_le t₁) ≫ homOfLE (p₁.1.2.basicOpen_le s₀)
  have j₂ : w ⟶ p₂.1.2 := homOfLE ⟨t₂, ht₁₂.symm⟩
  obtain ⟨z₀, hz₀⟩ : z ∈ (FA.relativeProjCover.f w).opensRange := by
    rw [← FA.relativeProjToBase_preimage w]; exact hyt₁
  let α : FA.relativeProjGluingData.functor.obj w ⟶ Limits.pullback (c.f p₁) (c.f p₂) :=
    Limits.pullback.lift (FA.relativeProjGluingData.functor.map j₁)
      (FA.relativeProjGluingData.functor.map j₂)
      (by change _ ≫ colimit.ι _ p₁.1.2 = _ ≫ colimit.ι _ p₂.1.2; rw [colimit.w, colimit.w])
  have hαfst : α ≫ Limits.pullback.fst (c.f p₁) (c.f p₂) =
      FA.relativeProjGluingData.functor.map j₁ := Limits.pullback.lift_fst _ _ _
  have hαsnd : α ≫ Limits.pullback.snd (c.f p₁) (c.f p₂) =
      FA.relativeProjGluingData.functor.map j₂ := Limits.pullback.lift_snd _ _ _
  have hα_open : IsOpenImmersion α := by
    have : IsOpenImmersion (α ≫ Limits.pullback.fst (c.f p₁) (c.f p₂)) :=
      hαfst.symm ▸ MorphismProperty.of_isPullback
        (FA.relativeProjGluingData.equifibered j₁).flip inferInstance
    exact IsOpenImmersion.of_comp α (Limits.pullback.fst (c.f p₁) (c.f p₂))
  have hαz₀ : α z₀ = x := by
    apply (Limits.pullback.fst (c.f p₁) (c.f p₂)).isOpenEmbedding.injective
    apply (c.f p₁).isOpenEmbedding.injective
    change (α ≫ Limits.pullback.fst (c.f p₁) (c.f p₂) ≫ c.f p₁) z₀ = z
    rw [← Category.assoc, hαfst]
    change (FA.relativeProjGluingData.functor.map j₁ ≫ colimit.ι _ p₁.1.2) z₀ = z
    rw [colimit.w]; exact hz₀
  refine ⟨α.opensRange, ⟨z₀, hαz₀⟩, ?_⟩
  rw [← cancel_epi α.isoOpensRange.hom, Scheme.Hom.isoOpensRange_hom_ι_assoc,
    Scheme.Hom.isoOpensRange_hom_ι_assoc, ← Category.assoc, ← Category.assoc, hαfst, hαsnd]
  exact (affinePairChartHom_restrict f A p₁ (homOfLE (p₁.1.1.basicOpen_le r₁)) j₁ hwu).trans
    (affinePairChartHom_restrict f A p₂ (homOfLE ⟨r₂, hr₁₂.symm⟩) j₂ hwu).symm

/-- **Canonical first projection `Proj_Y(f^* A) ⟶ Proj_X(A)` under base change.** -/
def relativeProjPullbackFst : ((pullback f).obj A).obj.relativeProj ⟶ A.obj.relativeProj :=
  (affinePairProjCover f A).glueMorphisms (affinePairChartHom f A) (affinePairChartHom_agrees f A)

/-- **Chart formula for `relativeProjPullbackFst`** over any affine pair `V ≤ f ⁻¹ᵁ U`. -/
@[reassoc] theorem relativeProjCover_f_relativeProjPullbackFst
    (U : X.AffineZariskiSite) (V : Y.AffineZariskiSite) (hVU : V.toOpens ≤ f ⁻¹ᵁ U.toOpens) :
    ((pullback f).obj A).obj.relativeProjCover.f V ≫ relativeProjPullbackFst f A =
      Proj.map (pullbackRestrictGradedSectionsGradedHom f A hVU)
        (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A hVU U.2 V.2) ≫
        A.obj.relativeProjCover.f U :=
  (affinePairProjCover f A).ι_glueMorphisms (affinePairChartHom f A)
    (affinePairChartHom_agrees f A) ⟨(U, V), hVU⟩

/-- **Uniqueness of `relativeProjPullbackFst`** from its restrictions on affine pairs. -/
theorem relativeProjPullbackFst_unique
    (g : ((pullback f).obj A).obj.relativeProj ⟶ A.obj.relativeProj)
    (hg : ∀ (U : X.AffineZariskiSite) (V : Y.AffineZariskiSite)
      (hVU : V.toOpens ≤ f ⁻¹ᵁ U.toOpens),
      ((pullback f).obj A).obj.relativeProjCover.f V ≫ g =
        Proj.map (pullbackRestrictGradedSectionsGradedHom f A hVU)
          (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A hVU U.2 V.2) ≫
          A.obj.relativeProjCover.f U) :
    g = relativeProjPullbackFst f A :=
  (affinePairProjCover f A).hom_ext _ _ fun p ↦ (hg p.1.1 p.1.2 p.2).trans
      (relativeProjCover_f_relativeProjPullbackFst f A p.1.1 p.1.2 p.2).symm

/-- `relativeProjPullbackFst` commutes with the base projections `relativeProjToBase`. -/
@[reassoc (attr := simp)] theorem relativeProjPullbackFst_toBase :
    relativeProjPullbackFst f A ≫ A.obj.relativeProjToBase =
      ((pullback f).obj A).obj.relativeProjToBase ≫ f := by
  refine (affinePairProjCover f A).hom_ext _ _ fun (p : AffinePairIndex f) ↦ ?_
  change ((pullback f).obj A).obj.relativeProjCover.f p.1.2 ≫
      (relativeProjPullbackFst f A ≫ A.obj.relativeProjToBase) =
    ((pullback f).obj A).obj.relativeProjCover.f p.1.2 ≫
      (((pullback f).obj A).obj.relativeProjToBase ≫ f)
  refine (Category.assoc _ _ _).symm.trans <|
    ((congrArg (· ≫ _) (relativeProjCover_f_relativeProjPullbackFst f A p.1.1 p.1.2 p.2)).trans
      (Category.assoc _ _ _)).trans <|
    ((congrArg (_ ≫ ·) (A.obj.relativeProjCover_f_relativeProjToBase p.1.1)).trans
      (Category.assoc _ _ _).symm).trans <|
    ((congrArg (· ≫ _)
      (isPullback_proj_pullbackRestrictGradedSections f A p.2 p.1.1.2 p.1.2.2).w).trans
      (Category.assoc _ _ _)).trans <|
    ((congrArg (_ ≫ ·) (IsAffineOpen.SpecMap_appLE_fromSpec f p.1.1.2 p.1.2.2 p.2)).trans
      (Category.assoc _ _ _).symm).trans <|
    (congrArg (· ≫ f)
      (((pullback f).obj A).obj.relativeProjCover_f_relativeProjToBase p.1.2).symm).trans
      (Category.assoc _ _ _)

private def affinePairBaseCover : Y.OpenCover := Scheme.Cover.mkOfCovers (AffinePairIndex f)
    (fun p ↦ Spec Γ(Y, p.1.2.toOpens)) (fun p ↦ p.1.2.2.fromSpec)
    (fun y ↦ by
      obtain ⟨U, hU, hyU, -⟩ :=
        exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f y))
      obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ f ⁻¹ᵁ U from hyU)
      exact ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, hV.isoSpec.hom ⟨y, hyV⟩,
        congr($(hV.isoSpec_hom_fromSpec) ⟨y, hyV⟩)⟩)
    (fun p ↦ inferInstanceAs (IsOpenImmersion p.1.2.2.fromSpec))

private lemma isPullback_relativeProjCover_fromSpec
    {Z : Scheme.{u}} (B : CommMon (GradedObject ℕ Z.Modules)) [∀ n, (B.X n).IsQuasicoherent]
    (U : Z.AffineZariskiSite) :
    IsPullback (B.relativeProjCover.f U) (Proj.toSpecCoeff (B.gradedSectionsGrading U.toOpens))
      B.relativeProjToBase U.2.fromSpec := by
  have h₁ : IsPullback (Proj.toSpecCoeff (B.gradedSectionsGrading U.toOpens)) (𝟙 _) U.2.isoSpec.inv
      (Proj.toSpecCoeff (B.gradedSectionsGrading U.toOpens) ≫ U.2.isoSpec.inv) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.id_comp]⟩
  exact ((h₁.paste_vert (B.isPullback_relativeProjCover U)).of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)).flip

/-- **Relative `Proj` commutes with arbitrary base change**: `relativeProjPullbackFst f A` forms a
Cartesian square over `f : Y ⟶ X` in `Scheme`. -/
theorem isPullback_relativeProjPullbackFst :
    IsPullback (relativeProjPullbackFst f A)
      ((pullback f).obj A).obj.relativeProjToBase A.obj.relativeProjToBase f := by
  refine (Scheme.isPullback_of_openCover ((pullback f).obj A).obj.relativeProjToBase
    (relativeProjPullbackFst f A) f A.obj.relativeProjToBase (affinePairBaseCover f)
    fun (p : AffinePairIndex f) ↦ ?_).flip
  let U := p.1.1; let V := p.1.2; let FA := ((pullback f).obj A).obj
  have hchart : IsPullback (Proj.toSpecCoeff (FA.gradedSectionsGrading V.toOpens))
      (FA.relativeProjCover.f V ≫ relativeProjPullbackFst f A)
      (V.2.fromSpec ≫ f) A.obj.relativeProjToBase := by
    have hv := (isPullback_proj_pullbackRestrictGradedSections f A p.2 U.2 V.2).flip.paste_vert
      (isPullback_relativeProjCover_fromSpec A.obj U).flip
    rwa [← relativeProjCover_f_relativeProjPullbackFst f A U V p.2,
      IsAffineOpen.SpecMap_appLE_fromSpec f U.2 V.2 p.2] at hv
  have hcovV := isPullback_relativeProjCover_fromSpec FA V
  exact hchart.of_iso hcovV.isoPullback (Iso.refl ((affinePairBaseCover f).X p))
    (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans hcovV.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((Category.assoc _ _ _).trans
      (congrArg (· ≫ relativeProjPullbackFst f A) hcovV.isoPullback_hom_fst)).symm)
    (Category.id_comp _).symm (Category.id_comp _).symm

/-- **Canonical pullback isomorphism `Proj_Y(f^* A) ≅ Proj_X(A) ×_X Y`.** -/
def relativeProjPullbackIso :
    ((pullback f).obj A).obj.relativeProj ≅ Limits.pullback A.obj.relativeProjToBase f :=
  (isPullback_relativeProjPullbackFst f A).isoPullback

/-- Definitional unfolding of `relativeProjPullbackIso`. -/
lemma relativeProjPullbackIso_def :
    relativeProjPullbackIso f A = (isPullback_relativeProjPullbackFst f A).isoPullback := (rfl)

/-- `(relativeProjPullbackIso f A).hom ≫ pullback.fst = relativeProjPullbackFst f A`. -/
@[reassoc (attr := simp)] theorem relativeProjPullbackIso_hom_fst :
    (relativeProjPullbackIso f A).hom ≫ Limits.pullback.fst A.obj.relativeProjToBase f =
      relativeProjPullbackFst f A := (isPullback_relativeProjPullbackFst f A).isoPullback_hom_fst

/-- `(relativeProjPullbackIso f A).hom ≫ pullback.snd` is `relativeProjToBase`. -/
@[reassoc (attr := simp)] theorem relativeProjPullbackIso_hom_snd :
    (relativeProjPullbackIso f A).hom ≫ Limits.pullback.snd A.obj.relativeProjToBase f =
      ((pullback f).obj A).obj.relativeProjToBase :=
  (isPullback_relativeProjPullbackFst f A).isoPullback_hom_snd

/-- `(relativeProjPullbackIso f A).inv ≫ relativeProjPullbackFst f A = pullback.fst`. -/
@[reassoc (attr := simp)] theorem relativeProjPullbackIso_inv_fst :
    (relativeProjPullbackIso f A).inv ≫ relativeProjPullbackFst f A =
      Limits.pullback.fst A.obj.relativeProjToBase f :=
  (isPullback_relativeProjPullbackFst f A).isoPullback_inv_fst

/-- `(relativeProjPullbackIso f A).inv ≫ relativeProjToBase = pullback.snd`. -/
@[reassoc (attr := simp)] theorem relativeProjPullbackIso_inv_toBase :
    (relativeProjPullbackIso f A).inv ≫ ((pullback f).obj A).obj.relativeProjToBase =
      Limits.pullback.snd A.obj.relativeProjToBase f :=
  (isPullback_relativeProjPullbackFst f A).isoPullback_inv_snd

end BaseChange

end

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
