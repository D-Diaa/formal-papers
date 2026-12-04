module

public import PaperLib.AlgebraicGeometry.DerivedCategory.TwistedModule

/-!
# Căldăraru Untwisting, Picard Ambiguity, and Fully Faithful Open-Cover Restriction

For an arbitrary scheme `X` and an indexed family `U : ι → X.Opens` of open subsets of `X`, this
module establishes Căldăraru's untwisting equivalences `Ψ_u : Mod(X, U, α) ≌ Mod(X, U, α * δ¹ u)`
along multiplicative `1`-cochains `u`, their monoidal laws `Ψ_1 ≅ 𝟭` and
`Ψ_u ⋙ Ψ_{u'} ≅ Ψ_{u' * u}`, the induced triangulated equivalences on unbounded and bounded
derived categories, the Picard `1`-cocycle ambiguity relating two trivializations of `α`, and the
fully faithful untwisted restriction functor `toTwistedModuleOne U : X.Modules ⥤ TwistedModule U 1`
for an open cover `U` (completed to an equivalence in `TwistedGluing`).

## Main declarations

* `AlgebraicGeometry.TwistedModule.untwistObj`, `AlgebraicGeometry.TwistedModule.untwistFunctor`,
  `AlgebraicGeometry.TwistedModule.untwistEquiv`: Căldăraru untwisting functor and equivalence
  `Ψ_u : Mod(X, U, α) ≌ Mod(X, U, α * δ¹ u)`.
* `AlgebraicGeometry.TwistedModule.untwistFunctorOneIso`,
  `AlgebraicGeometry.TwistedModule.untwistFunctorCompIso`: monoidal coherence `Ψ_1 ≅ 𝟭` and
  `Ψ_u ⋙ Ψ_{u'} ≅ Ψ_{u' * u}`.
* `AlgebraicGeometry.TwistedModule.untwistDerivedEquiv`,
  `AlgebraicGeometry.TwistedModule.untwistBoundedDerivedEquiv`: induced triangulated equivalences
  on `D(X, U, -)` and `D^b(X, U, -)`.
* `AlgebraicGeometry.TwistedModule.untwistTrivializationEquiv`,
  `AlgebraicGeometry.TwistedModule.picardUntwistAutoEquiv`,
  `AlgebraicGeometry.TwistedModule.untwistTrivializationAmbiguityIso`: trivialization equivalences
  and Picard `1`-cocycle ambiguity.
* `AlgebraicGeometry.toTwistedModuleOne`, `AlgebraicGeometry.faithful_toTwistedModuleOne`,
  `AlgebraicGeometry.full_toTwistedModuleOne`: untwisted restriction functor and full faithfulness
  on open covers.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe w₁ w₂ w u v

namespace AlgebraicGeometry

/-! ### Căldăraru untwisting equivalences and Picard `1`-cocycle ambiguity -/

namespace TwistedModule

variable {X : Scheme.{u}} {ι : Type v} (U : ι → X.Opens) (α : UnitTwoCocycle U)

/-- Rescaling of an `α`-twisted `𝒪_X`-module by a `1`-cochain `u`, yielding an
`(α * δ¹ u)`-twisted `𝒪_X`-module `(F_i, u_{ij} • g_{ij})`. -/
@[expose]
noncomputable def untwistObj (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) (F : TwistedModule U α) :
    TwistedModule U (α * unitOneCoboundaryHom U u) where
  obj := F.obj
  trans i j := (U i ⊓ U j).modulesUnitsIso (u i j) _ ≪≫ F.trans i j
  trans_self i := by
    simp only [Iso.trans_hom, Scheme.Opens.modulesUnitsIso_hom, F.trans_self i,
      ← Scheme.Opens.modulesSmul_mul, Subgroup.coe_mul, Pi.mul_apply, map_mul,
      unitOneCoboundaryHom_apply_self, Scheme.resUnits_resUnits, Units.val_mul]
    have hr : Scheme.resUnits (le_rfl : U i ⊓ U i ≤ U i ⊓ U i) (u i i) = u i i := by
      ext
      rw [Scheme.resUnits_coe, show homOfLE (le_rfl : U i ⊓ U i ≤ U i ⊓ U i) = 𝟙 (U i ⊓ U i) from
        Subsingleton.elim _ _, op_id, X.presheaf.map_id, CommRingCat.id_apply]
    rw [hr, mul_comm]
  trans_comp i j k := by
    simp only [Iso.trans_hom, Scheme.Opens.modulesUnitsIso_hom,
      Scheme.Modules.restrictMapOver_modulesSmul]
    rw [Category.assoc, ← Scheme.Opens.modulesSmul_naturality_assoc, F.trans_comp i j k,
      ← Category.assoc, ← Category.assoc, ← Scheme.Opens.modulesSmul_mul,
      ← Scheme.Opens.modulesSmul_mul, ← Category.assoc, ← Scheme.Opens.modulesSmul_mul]
    congr 2
    simp only [Subgroup.coe_mul, Pi.mul_apply, unitOneCoboundaryHom_apply_coe, Units.val_mul,
      ← Scheme.resUnits_coe]
    have hunit : α.1 i j k * (Scheme.resUnits inf_le_left (u i j) *
        Scheme.resUnits (inf_le_inf_right (U k) inf_le_right) (u j k)) =
        Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (u i k) *
          (α.1 i j k * (Scheme.resUnits inf_le_left (u i j) *
            Scheme.resUnits (inf_le_inf_right (U k) inf_le_right) (u j k) *
            (Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (u i k))⁻¹)) := by
      calc α.1 i j k * (Scheme.resUnits inf_le_left (u i j) *
              Scheme.resUnits (inf_le_inf_right (U k) inf_le_right) (u j k))
          = α.1 i j k * (Scheme.resUnits inf_le_left (u i j) *
              Scheme.resUnits (inf_le_inf_right (U k) inf_le_right) (u j k)) *
              ((Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (u i k))⁻¹ *
                Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (u i k)) := by simp
        _ = Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (u i k) *
              (α.1 i j k * (Scheme.resUnits inf_le_left (u i j) *
                Scheme.resUnits (inf_le_inf_right (U k) inf_le_right) (u j k) *
                (Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (u i k))⁻¹)) := by ac_rfl
    simpa only [Units.val_mul] using congrArg Units.val hunit

/-- Definitional characterization of the chart objects and transition morphisms of
`untwistObj U α u F`. -/
theorem untwistObj_def (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) (F : TwistedModule U α) :
    (∀ i : ι, (untwistObj U α u F).obj i = F.obj i) ∧
      (∀ i j : ι, ((untwistObj U α u F).trans i j).hom =
        (U i ⊓ U j).modulesSmul (u i j) _ ≫ (F.trans i j).hom) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [untwistObj]⟩

/-- Chart object of `untwistObj U α u F` on `U i`. -/
@[simp]
theorem untwistObj_obj (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) (F : TwistedModule U α) (i : ι) :
    (untwistObj U α u F).obj i = F.obj i := by rfl

/-- Transition morphism of `untwistObj U α u F` on `U i ⊓ U j`. -/
@[simp]
theorem untwistObj_trans_hom (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) (F : TwistedModule U α) (i j : ι) :
    ((untwistObj U α u F).trans i j).hom =
      (U i ⊓ U j).modulesSmul (u i j) _ ≫ (F.trans i j).hom := by
  simp [untwistObj]

/-- Căldăraru untwisting functor `Ψ_u : Mod(X, U, α) ⥤ Mod(X, U, α * δ¹ u)` sending `(F_i, g_{ij})`
to `(F_i, u_{ij} • g_{ij})`. -/
@[expose]
noncomputable def untwistFunctor (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    TwistedModule U α ⥤ TwistedModule U (α * unitOneCoboundaryHom U u) where
  obj := untwistObj U α u
  map {F G} φ := ⟨φ.app, fun i j ↦ by
    dsimp only [untwistObj, Iso.trans_hom]
    rw [Scheme.Opens.modulesUnitsIso_hom, Scheme.Opens.modulesUnitsIso_hom, Category.assoc,
      φ.comm i j, Scheme.Opens.modulesSmul_naturality_assoc]⟩

/-- Definitional action of `untwistFunctor U α u` on objects and morphisms. -/
theorem untwistFunctor_def (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    (∀ F : TwistedModule U α, (untwistFunctor U α u).obj F = untwistObj U α u F) ∧
      (∀ {F G : TwistedModule U α} (φ : F ⟶ G) (i : ι),
        Hom.app ((untwistFunctor U α u).map φ) i = φ.app i) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Object action of `untwistFunctor U α u`. -/
@[simp]
theorem untwistFunctor_obj (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) (F : TwistedModule U α) :
    (untwistFunctor U α u).obj F = untwistObj U α u F := by rfl

/-- Chart component of `(untwistFunctor U α u).map φ` on `U i`. -/
@[simp]
theorem untwistFunctor_map_app (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) {F G : TwistedModule U α}
    (φ : F ⟶ G) (i : ι) : Hom.app ((untwistFunctor U α u).map φ) i = φ.app i := by rfl

/-- Căldăraru untwisting `untwistFunctor U α u` is an additive functor. -/
instance instAdditiveUntwistFunctor (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    (untwistFunctor U α u).Additive where
  map_add {_ _ _ _} := hom_ext fun _ ↦ rfl

/-- Identity law `Ψ_1 ≅ 𝟭` for Căldăraru untwisting. -/
noncomputable def untwistFunctorOneIso :
    untwistFunctor U α 1 ⋙ congrFunctor (by rw [map_one, mul_one]) ≅ 𝟭 (TwistedModule U α) :=
  NatIso.ofComponents
    (fun F ↦ isoMk (fun i ↦ Iso.refl (F.obj i)) fun i j ↦ by
      change (((U i ⊓ U j).modulesUnitsIso ((1 : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) i j) _).hom ≫
          (F.trans i j).hom) ≫
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map
          (𝟙 (F.obj i)) =
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map
          (𝟙 (F.obj j)) ≫ (F.trans i j).hom
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp, Scheme.Opens.modulesUnitsIso_hom, Pi.one_apply, Pi.one_apply,
        Units.val_one, Scheme.Opens.modulesSmul_one, Category.id_comp])
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- Multiplicative functoriality `Ψ_u ⋙ Ψ_{u'} ≅ Ψ_{u' * u}` for Căldăraru untwisting. -/
noncomputable def untwistFunctorCompIso (u u' : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    untwistFunctor U α u ⋙ untwistFunctor U (α * unitOneCoboundaryHom U u) u' ≅
      untwistFunctor U α (u' * u) ⋙
        congrFunctor (by rw [map_mul, mul_comm (unitOneCoboundaryHom U u'), mul_assoc]) :=
  NatIso.ofComponents
    (fun F ↦ isoMk (fun i ↦ Iso.refl (F.obj i)) fun i j ↦ by
      change (((U i ⊓ U j).modulesUnitsIso (u' i j) _).hom ≫
          ((U i ⊓ U j).modulesUnitsIso (u i j) _).hom ≫ (F.trans i j).hom) ≫
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map
          (𝟙 (F.obj i)) =
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map
          (𝟙 (F.obj j)) ≫ ((U i ⊓ U j).modulesUnitsIso ((u' * u) i j) _).hom ≫ (F.trans i j).hom
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp, Scheme.Opens.modulesUnitsIso_hom, Scheme.Opens.modulesUnitsIso_hom,
        Scheme.Opens.modulesUnitsIso_hom, ← Category.assoc, ← Scheme.Opens.modulesSmul_mul,
        mul_comm]; rfl)
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- Unit natural isomorphism `𝟭 ≅ Ψ_u ⋙ Ψ_{u⁻¹}` for Căldăraru untwisting. -/
@[expose]
noncomputable def untwistUnitIso (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    𝟭 (TwistedModule U α) ≅
      untwistFunctor U α u ⋙
        (untwistFunctor U (α * unitOneCoboundaryHom U u) u⁻¹ ⋙
          congrFunctor (by rw [map_inv, mul_inv_cancel_right])) :=
  NatIso.ofComponents
    (fun F ↦ isoMk (fun i ↦ Iso.refl (F.obj i)) fun i j ↦ by
      change (F.trans i j).hom ≫
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map
          (𝟙 (F.obj i)) =
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map
          (𝟙 (F.obj j)) ≫ ((U i ⊓ U j).modulesUnitsIso (u⁻¹ i j) _).hom ≫
          ((U i ⊓ U j).modulesUnitsIso (u i j) _).hom ≫ (F.trans i j).hom
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp, Scheme.Opens.modulesUnitsIso_hom, Scheme.Opens.modulesUnitsIso_hom,
        ← Category.assoc, ← Scheme.Opens.modulesSmul_mul, Pi.inv_apply, Pi.inv_apply,
        Units.mul_inv, Scheme.Opens.modulesSmul_one, Category.id_comp])
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- Counit natural isomorphism `Ψ_{u⁻¹} ⋙ Ψ_u ≅ 𝟭` for Căldăraru untwisting. -/
@[expose]
noncomputable def untwistCounitIso (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    (untwistFunctor U (α * unitOneCoboundaryHom U u) u⁻¹ ⋙
        congrFunctor (by rw [map_inv, mul_inv_cancel_right])) ⋙ untwistFunctor U α u ≅
      𝟭 (TwistedModule U (α * unitOneCoboundaryHom U u)) :=
  NatIso.ofComponents
    (fun F ↦ isoMk (fun i ↦ Iso.refl (F.obj i)) fun i j ↦ by
      change (((U i ⊓ U j).modulesUnitsIso (u i j) _).hom ≫
          ((U i ⊓ U j).modulesUnitsIso (u⁻¹ i j) _).hom ≫ (F.trans i j).hom) ≫
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map
          (𝟙 (F.obj i)) =
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map
          (𝟙 (F.obj j)) ≫ (F.trans i j).hom
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp, Scheme.Opens.modulesUnitsIso_hom, Scheme.Opens.modulesUnitsIso_hom,
        ← Category.assoc, ← Scheme.Opens.modulesSmul_mul, Pi.inv_apply, Pi.inv_apply,
        Units.inv_mul, Scheme.Opens.modulesSmul_one, Category.id_comp])
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- Căldăraru's untwisting additive equivalence `Ψ_u : Mod(X, U, α) ≌ Mod(X, U, α * δ¹ u)`. -/
@[expose]
noncomputable def untwistEquiv (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    TwistedModule U α ≌ TwistedModule U (α * unitOneCoboundaryHom U u) :=
  { functor := untwistFunctor U α u
    inverse := untwistFunctor U (α * unitOneCoboundaryHom U u) u⁻¹ ⋙
      congrFunctor (by rw [map_inv, mul_inv_cancel_right])
    unitIso := untwistUnitIso U α u
    counitIso := untwistCounitIso U α u
    functor_unitIso_comp := fun F ↦ hom_ext fun i ↦ Category.id_comp (𝟙 (F.obj i)) }

/-- Forward functor of `untwistEquiv U α u`. -/
@[simp]
theorem untwistEquiv_functor (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    (untwistEquiv U α u).functor = untwistFunctor U α u := by rfl

/-- Quasi-inverse functor of `untwistEquiv U α u`. -/
@[simp]
theorem untwistEquiv_inverse (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    (untwistEquiv U α u).inverse =
      untwistFunctor U (α * unitOneCoboundaryHom U u) u⁻¹ ⋙
        congrFunctor (by rw [map_inv, mul_inv_cancel_right]) := by rfl

/-- The forward functor of `untwistEquiv` is additive. -/
instance instAdditiveUntwistEquivFunctor (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    (untwistEquiv U α u).functor.Additive :=
  inferInstanceAs (untwistFunctor U α u).Additive

/-- The quasi-inverse functor of `untwistEquiv` is additive. -/
instance instAdditiveUntwistEquivInverse (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    (untwistEquiv U α u).inverse.Additive where
  map_add {_ _ _ _} := hom_ext fun _ ↦ rfl

/-- Triangulated equivalence `D(X, U, α) ≌ D(X, U, α * δ¹ u)` induced by Căldăraru untwisting. -/
noncomputable abbrev untwistDerivedEquiv (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ)
    [HasDerivedCategory.{w₁} (TwistedModule U α)]
    [HasDerivedCategory.{w₂} (TwistedModule U (α * unitOneCoboundaryHom U u))] :
    DerivedCategory (TwistedModule U α) ≌
      DerivedCategory (TwistedModule U (α * unitOneCoboundaryHom U u)) :=
  (untwistEquiv U α u).mapDerivedCategory

/-- Triangulated equivalence `D^b(X, U, α) ≌ D^b(X, U, α * δ¹ u)` induced by Căldăraru
untwisting. -/
noncomputable abbrev untwistBoundedDerivedEquiv (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ)
    [HasDerivedCategory.{w₁} (TwistedModule U α)]
    [HasDerivedCategory.{w₂} (TwistedModule U (α * unitOneCoboundaryHom U u))] :
    DerivedCategory.Bounded (TwistedModule U α) ≌
      DerivedCategory.Bounded (TwistedModule U (α * unitOneCoboundaryHom U u)) :=
  (untwistEquiv U α u).mapBoundedDerivedCategory

variable {U α}

/-- Cohomologous `2`-cocycles have triangulated-equivalent unbounded derived categories. -/
theorem nonempty_derivedEquiv_of_isUnitTwoCohomologous {α β : UnitTwoCocycle U}
    (h : IsUnitTwoCohomologous U α β)
    [HasDerivedCategory.{w₁} (TwistedModule U α)]
    [HasDerivedCategory.{w₂} (TwistedModule U β)] :
    ∃ e : DerivedCategory (TwistedModule U α) ≌ DerivedCategory (TwistedModule U β),
      ∃ (_ : e.functor.CommShift ℤ) (_ : e.inverse.CommShift ℤ)
        (_ : e.CommShift ℤ), e.IsTriangulated := by
  obtain ⟨u, rfl⟩ := (isUnitTwoCohomologous_iff_exists_mul U).mp h
  let e : TwistedModule U (β * unitOneCoboundaryHom U u) ≌ TwistedModule U β :=
    (untwistEquiv U β u).symm
  have : e.functor.Additive := inferInstanceAs (untwistEquiv U β u).inverse.Additive
  exact ⟨e.mapDerivedCategory, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Cohomologous `2`-cocycles have triangulated-equivalent bounded derived categories. -/
theorem nonempty_boundedDerivedEquiv_of_isUnitTwoCohomologous {α β : UnitTwoCocycle U}
    (h : IsUnitTwoCohomologous U α β)
    [HasDerivedCategory.{w₁} (TwistedModule U α)]
    [HasDerivedCategory.{w₂} (TwistedModule U β)] :
    ∃ e : DerivedCategory.Bounded (TwistedModule U α) ≌
        DerivedCategory.Bounded (TwistedModule U β),
      ∃ (_ : e.functor.CommShift ℤ), e.functor.IsTriangulated := by
  obtain ⟨u, rfl⟩ := (isUnitTwoCohomologous_iff_exists_mul U).mp h
  let e : TwistedModule U (β * unitOneCoboundaryHom U u) ≌ TwistedModule U β :=
    (untwistEquiv U β u).symm
  have : e.functor.Additive := inferInstanceAs (untwistEquiv U β u).inverse.Additive
  exact ⟨e.mapBoundedDerivedCategory, inferInstance, inferInstance⟩

variable (U α) in
/-- Untwisting trivialization equivalence `Ψ_u⁻¹ : Mod(X, U, α) ≌ Mod(X, U, 1)` associated to a
`1`-cochain trivialization `δ¹(u) = α`. -/
@[expose]
noncomputable def untwistTrivializationEquiv {u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ}
    (hu : unitOneCoboundaryHom U u = α) :
    TwistedModule U α ≌ TwistedModule U 1 :=
  (congrEquiv (show α = 1 * unitOneCoboundaryHom U u by rw [one_mul, hu])).trans
    (untwistEquiv U 1 u).symm

/-- Forward functor of `untwistTrivializationEquiv U α hu`. -/
@[simp]
theorem untwistTrivializationEquiv_functor {u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ}
    (hu : unitOneCoboundaryHom U u = α) :
    (untwistTrivializationEquiv U α hu).functor =
      congrFunctor (show α = 1 * unitOneCoboundaryHom U u by rw [one_mul, hu]) ⋙
        (untwistFunctor U (1 * unitOneCoboundaryHom U u) u⁻¹ ⋙
          congrFunctor (by rw [map_inv, mul_inv_cancel_right])) := by rfl

variable (U) in
/-- Picard `1`-cocycle autoequivalence of `Mod(X, U, 1)` associated to `g ∈ Ž¹(U, 𝒪_X^×)`. -/
@[expose]
noncomputable def picardUntwistAutoEquiv (g : UnitOneCocycle U) :
    TwistedModule U 1 ≌ TwistedModule U 1 :=
  (untwistEquiv U 1 g.1).trans
    (congrEquiv (by rw [one_mul, (unitOneCoboundaryHom_eq_one_iff U).mpr g.2]))

/-- Forward functor of `picardUntwistAutoEquiv U g`. -/
@[simp]
theorem picardUntwistAutoEquiv_functor (g : UnitOneCocycle U) :
    (picardUntwistAutoEquiv U g).functor =
      untwistFunctor U 1 g.1 ⋙
        congrFunctor (by rw [one_mul, (unitOneCoboundaryHom_eq_one_iff U).mpr g.2]) := by rfl

variable (U α) in
/-- Picard ambiguity of Căldăraru untwisting: two trivializations `u₁, u₂` of `α = δ¹(u₁) = δ¹(u₂)`
satisfy `u₂ * u₁⁻¹ ∈ Ž¹(U, 𝒪_X^×)` and relate `Ψ_{u₂}⁻¹` to `Ψ_{u₁}⁻¹` via the `1`-cocycle
autoequivalence `Ψ_{u₂ * u₁⁻¹}` of `Mod(X, U, 1)`. -/
noncomputable def untwistTrivializationAmbiguityIso {u₁ u₂ : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ}
    (hu₁ : unitOneCoboundaryHom U u₁ = α) (hu₂ : unitOneCoboundaryHom U u₂ = α) :
    (untwistTrivializationEquiv U α hu₂).functor ⋙
        (picardUntwistAutoEquiv U ⟨u₂ * u₁⁻¹,
          (div_mem_unitOneCocycleSubgroup_of_unitOneCoboundaryHom_eq U).mp (hu₁.trans hu₂.symm)⟩
          ).functor ≅
      (untwistTrivializationEquiv U α hu₁).functor :=
  NatIso.ofComponents
    (fun F ↦ isoMk (fun i ↦ Iso.refl (F.obj i)) fun i j ↦ by
      have hsc : ((u₂ * u₁⁻¹) i j : Γ(X, U i ⊓ U j)) * (u₂⁻¹ i j : Γ(X, U i ⊓ U j)) =
          (u₁⁻¹ i j : Γ(X, U i ⊓ U j)) := by
        have hv : ((u₂ * u₁⁻¹) i j) * (u₂⁻¹ i j) = u₁⁻¹ i j := by
          simp only [Pi.mul_apply, Pi.inv_apply]
          calc u₂ i j * (u₁ i j)⁻¹ * (u₂ i j)⁻¹
              = (u₂ i j * (u₂ i j)⁻¹) * (u₁ i j)⁻¹ := by ac_rfl
            _ = (u₁ i j)⁻¹ := by simp
        simpa only [Units.val_mul] using congrArg Units.val hv
      change (((U i ⊓ U j).modulesUnitsIso ((u₂ * u₁⁻¹) i j) _).hom ≫
          ((U i ⊓ U j).modulesUnitsIso (u₂⁻¹ i j) _).hom ≫ (F.trans i j).hom) ≫
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map
          (𝟙 (F.obj i)) =
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map
          (𝟙 (F.obj j)) ≫ ((U i ⊓ U j).modulesUnitsIso (u₁⁻¹ i j) _).hom ≫ (F.trans i j).hom
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp, Scheme.Opens.modulesUnitsIso_hom, Scheme.Opens.modulesUnitsIso_hom,
        Scheme.Opens.modulesUnitsIso_hom, ← Category.assoc, ← Scheme.Opens.modulesSmul_mul,
        mul_comm (u₂⁻¹ i j : Γ(X, U i ⊓ U j)), hsc])
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

end TwistedModule

/-! ### Untwisted open-cover gluing comparison (`α = 1`) -/

section UntwistedGluing

variable {X : Scheme.{u}} {ι : Type v} (U : ι → X.Opens)

/-- Canonical untwisted (`α = 1`) twisted `𝒪_X`-module `(M|_{U_i}, can_{ij})` associated to a
global `𝒪_X`-module `M` on `U : ι → X.Opens`. -/
@[expose]
noncomputable def toTwistedModuleOneObj (M : X.Modules) : TwistedModule U 1 where
  obj i := M.restrict (U i).ι
  trans i j := Scheme.Modules.canRestrictIso inf_le_right M ≪≫
    (Scheme.Modules.canRestrictIso inf_le_left M).symm
  trans_self i := by
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id, Subgroup.coe_one, Pi.one_apply,
      map_one, Units.val_one, Scheme.Opens.modulesSmul_one]
  trans_comp i j k := by
    simp only [Subgroup.coe_one, Pi.one_apply, Units.val_one, Scheme.Opens.modulesSmul_one,
      Category.id_comp]
    exact Scheme.Modules.restrictMapOver_canRestrictIso_comp M

/-- Global restriction functor `Mod(𝒪_X) ⥤ Mod(X, U, 1)` sending `M` to `(M|_{U_i}, can_{ij})`. -/
@[expose]
noncomputable def toTwistedModuleOne : X.Modules ⥤ TwistedModule U 1 where
  obj := toTwistedModuleOneObj U
  map φ :=
    { app i := (Scheme.Modules.restrictFunctor (U i).ι).map φ
      comm i j := by
        dsimp only [toTwistedModuleOneObj, Iso.trans_hom, Iso.symm_hom]
        rw [Category.assoc, ← Scheme.Modules.canRestrictIso_inv_naturality,
          Scheme.Modules.canRestrictIso_hom_naturality_assoc] }

/-- Definitional action of `toTwistedModuleOne U` on objects and morphisms. -/
theorem toTwistedModuleOne_def :
    (∀ (M : X.Modules) (i : ι), ((toTwistedModuleOne U).obj M).obj i = M.restrict (U i).ι) ∧
      (∀ {M N : X.Modules} (φ : M ⟶ N) (i : ι),
        TwistedModule.Hom.app ((toTwistedModuleOne U).map φ) i =
          (Scheme.Modules.restrictFunctor (U i).ι).map φ) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Chart object of `(toTwistedModuleOne U).obj M` on `U i`. -/
@[simp]
theorem toTwistedModuleOne_obj_obj (M : X.Modules) (i : ι) :
    ((toTwistedModuleOne U).obj M).obj i = M.restrict (U i).ι := by rfl

/-- Transition isomorphism of `(toTwistedModuleOne U).obj M` on `U i ⊓ U j`. -/
@[simp]
theorem toTwistedModuleOne_obj_trans (M : X.Modules) (i j : ι) :
    ((toTwistedModuleOne U).obj M).trans i j =
      (Scheme.Modules.canRestrictIso inf_le_right M ≪≫
        (Scheme.Modules.canRestrictIso inf_le_left M).symm) := by rfl

/-- Chart component of `(toTwistedModuleOne U).map φ` on `U i`. -/
@[simp]
theorem toTwistedModuleOne_map_app {M N : X.Modules} (φ : M ⟶ N) (i : ι) :
    TwistedModule.Hom.app ((toTwistedModuleOne U).map φ) i =
      (Scheme.Modules.restrictFunctor (U i).ι).map φ := by rfl

/-- `toTwistedModuleOne U` is an additive functor. -/
instance instAdditiveToTwistedModuleOne : (toTwistedModuleOne U).Additive where
  map_add {_ _ _ _} := TwistedModule.hom_ext fun i ↦
    (Scheme.Modules.restrictFunctor (U i).ι).map_add

/-- When `U` is an open cover of `X`, `toTwistedModuleOne U` is faithful. -/
theorem faithful_toTwistedModuleOne (hU : IsOpenCover U) : (toTwistedModuleOne U).Faithful where
  map_injective {M N φ ψ} h := by
    have heq (i : ι) : (Scheme.Modules.restrictFunctor (U i).ι).map φ =
        (Scheme.Modules.restrictFunctor (U i).ι).map ψ :=
      congrArg (TwistedModule.Hom.app · i) h
    refine Scheme.Modules.hom_ext _ _ fun V ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    refine TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      (fun i ↦ (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ V)) V (fun i ↦ homOfLE ((U i).ι.image_preimage_le V))
      (by simp_rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        ← iSup_inf_eq, hU.iSup_eq_top, top_inf_eq, le_rfl]) (φ.app V s) (ψ.app V s) fun i ↦ ?_
    have hnat (θ : M ⟶ N) :
        N.presheaf.map (homOfLE ((U i).ι.image_preimage_le V)).op (θ.app V s) =
          θ.app ((U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ V))
            (M.presheaf.map (homOfLE ((U i).ι.image_preimage_le V)).op s) :=
      (NatTrans.naturality_apply θ.mapPresheaf (homOfLE ((U i).ι.image_preimage_le V)).op s).symm
    change N.presheaf.map _ (φ.app V s) = N.presheaf.map _ (ψ.app V s)
    rw [hnat φ, hnat ψ]
    exact ConcreteCategory.congr_hom (congrArg (fun m ↦ m.app ((U i).ι ⁻¹ᵁ V)) (heq i))
      (M.presheaf.map (homOfLE ((U i).ι.image_preimage_le V)).op s)

/-- Section evaluation formula for `(Scheme.Modules.canRestrictIso hle M).hom`. -/
theorem Scheme.Modules.canRestrictIso_hom_app {V W : X.Opens} (hle : V ≤ W) (M : X.Modules)
    (O : V.toScheme.Opens) :
    (Scheme.Modules.canRestrictIso hle M).hom.app O =
      ((M.restrict W.ι).restrictAppIso (X.homOfLE hle) O).hom ≫
        (M.restrictAppIso W.ι (X.homOfLE hle ''ᵁ O)).hom ≫
        M.presheaf.map (eqToHom (by simp [← Scheme.Hom.comp_image])).op ≫
        (M.restrictAppIso V.ι O).inv := by
  simp only [Scheme.Modules.canRestrictIso_def, Iso.app_hom, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictFunctorComp_inv_app_app,
    Scheme.Modules.restrictFunctorCongr_hom_app_app]
  erw [← Functor.map_comp]; rfl

/-- Section evaluation formula for `(Scheme.Modules.canRestrictIso hle M).inv`. -/
theorem Scheme.Modules.canRestrictIso_inv_app {V W : X.Opens} (hle : V ≤ W) (M : X.Modules)
    (O : V.toScheme.Opens) :
    (Scheme.Modules.canRestrictIso hle M).inv.app O =
      (M.restrictAppIso V.ι O).hom ≫
        M.presheaf.map (eqToHom (by simp [← Scheme.Hom.comp_image])).op ≫
        (M.restrictAppIso W.ι (X.homOfLE hle ''ᵁ O)).inv ≫
        ((M.restrict W.ι).restrictAppIso (X.homOfLE hle) O).inv := by
  simp only [Scheme.Modules.canRestrictIso_def, Iso.app_inv, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictFunctorCongr_inv_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app]
  erw [← Functor.map_comp]; rfl

/-- When `U` is an open cover of `X`, `toTwistedModuleOne U` is full. -/
theorem full_toTwistedModuleOne (hU : IsOpenCover U) : (toTwistedModuleOne U).Full where
  map_surjective {M N} ψ := by
    let ψa (i : ι) : M.restrict (U i).ι ⟶ N.restrict (U i).ι := ψ.app i
    let cov (V : X.Opens) (i : ι) : X.Opens := (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ V)
    have hcov_le (V : X.Opens) (i : ι) : cov V i ≤ V := (U i).ι.image_preimage_le V
    have hcov_sup (V : X.Opens) : V ≤ ⨆ i, cov V i := by
      simp_rw [cov, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        ← iSup_inf_eq, hU.iSup_eq_top, top_inf_eq, le_rfl]
    let loc (V : X.Opens) (i : ι) : Γ(M, V) ⟶ Γ(N, cov V i) :=
      M.presheaf.map (homOfLE (hcov_le V i)).op ≫
        (M.restrictAppIso (U i).ι ((U i).ι ⁻¹ᵁ V)).inv ≫
        (ψa i).app ((U i).ι ⁻¹ᵁ V) ≫ (N.restrictAppIso (U i).ι ((U i).ι ⁻¹ᵁ V)).hom
    have hcompat (V : X.Opens) (s : Γ(M, V)) :
        TopCat.Presheaf.IsCompatible N.presheaf (cov V) (fun i ↦ loc V i s) := by
      intro i j
      let O : (U i ⊓ U j).toScheme.Opens := (U i ⊓ U j).ι ⁻¹ᵁ V
      have hO : (U i ⊓ U j).ι ''ᵁ O = cov V i ⊓ cov V j := by
        simp only [O, cov, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
        ext x; simp only [Opens.coe_inf, Set.mem_inter_iff]; tauto
      have hsub_i : X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i) ''ᵁ O ≤ (U i).ι ⁻¹ᵁ V := by
        rintro _ ⟨y, hy, rfl⟩
        change (U i).ι (X.homOfLE inf_le_left y) ∈ V
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hy
      have hsub_j : X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j) ''ᵁ O ≤ (U j).ι ⁻¹ᵁ V := by
        rintro _ ⟨y, hy, rfl⟩
        change (U j).ι (X.homOfLE inf_le_right y) ∈ V
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hy
      have him_i : (U i).ι ''ᵁ (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i) ''ᵁ O) =
          cov V i ⊓ cov V j := by simp [← Scheme.Hom.comp_image, hO]
      have him_j : (U j).ι ''ᵁ (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j) ''ᵁ O) =
          cov V i ⊓ cov V j := by simp [← Scheme.Hom.comp_image, hO]
      have hrmap {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f] {P Q : Z.Modules}
          (θ : P ⟶ Q) (W : Y.Opens) :
          ((Scheme.Modules.restrictFunctor f).map θ).app W =
            (P.restrictAppIso f W).hom ≫ θ.app (f ''ᵁ W) ≫ (Q.restrictAppIso f W).inv := rfl
      have hcomm0 : ((Scheme.Modules.canRestrictIso inf_le_right M).hom ≫
            (Scheme.Modules.canRestrictIso inf_le_left M).inv) ≫
            (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map (ψa i) =
          (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map (ψa j) ≫
            (Scheme.Modules.canRestrictIso inf_le_right N).hom ≫
            (Scheme.Modules.canRestrictIso inf_le_left N).inv := ψ.comm i j
      have hcomm := congrArg (fun m ↦ m.app O) hcomm0
      simp only [Scheme.Modules.Hom.comp_app, hrmap, Scheme.Modules.canRestrictIso_hom_app,
        Scheme.Modules.canRestrictIso_inv_app, Category.assoc, Iso.inv_hom_id_assoc] at hcomm
      have hcomm' : M.presheaf.map (homOfLE (him_i.trans_le (inf_le_left.trans (hcov_le V i)))).op ≫
            (M.restrictAppIso (U i).ι _).inv ≫ (ψa i).app _ ≫
            (N.restrictAppIso (U i).ι _).hom ≫ N.presheaf.map (eqToHom him_i.symm).op =
          M.presheaf.map (homOfLE (him_j.trans_le (inf_le_right.trans (hcov_le V j)))).op ≫
            (M.restrictAppIso (U j).ι _).inv ≫ (ψa j).app _ ≫
            (N.restrictAppIso (U j).ι _).hom ≫ N.presheaf.map (eqToHom him_j.symm).op := by
        have hstep := congrArg (fun f ↦
          M.presheaf.map (homOfLE (him_j.trans_le (inf_le_right.trans (hcov_le V j)))).op ≫
            (M.restrictAppIso (U j).ι _).inv ≫
            ((M.restrict (U j).ι).restrictAppIso (X.homOfLE inf_le_right) O).inv ≫ f ≫
            ((N.restrict (U i).ι).restrictAppIso (X.homOfLE inf_le_left) O).hom ≫
            (N.restrictAppIso (U i).ι _).hom ≫ N.presheaf.map (eqToHom him_i.symm).op) hcomm
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc,
          ← Functor.map_comp] at hstep
        exact hstep
      have hnat (k : ι) {W : (U k).toScheme.Opens} (hsub : W ≤ (U k).ι ⁻¹ᵁ V)
          (him : (U k).ι ''ᵁ W = cov V i ⊓ cov V j) (hle : cov V i ⊓ cov V j ≤ cov V k) :
          loc V k ≫ N.presheaf.map (homOfLE hle).op =
            M.presheaf.map (homOfLE (him.trans_le (hle.trans (hcov_le V k)))).op ≫
              (M.restrictAppIso (U k).ι W).inv ≫ (ψa k).app W ≫
              (N.restrictAppIso (U k).ι W).hom ≫ N.presheaf.map (eqToHom him.symm).op := by
        have hn' := congrArg (fun f ↦ M.presheaf.map (homOfLE (hcov_le V k)).op ≫
          (M.restrictAppIso (U k).ι _).inv ≫ f ≫ (N.restrictAppIso (U k).ι W).hom ≫
          N.presheaf.map (eqToHom him.symm).op)
          ((ψa k).mapPresheaf.naturality (homOfLE hsub).op).symm
        simp only [Scheme.Modules.mapPresheaf_app, unop_op, Category.assoc,
          Scheme.Modules.map_restrictAppIso_hom_assoc,
          Scheme.Modules.restrictAppIso_inv_map_assoc, ← Functor.map_comp_assoc,
          ← Functor.map_comp] at hn'
        exact hn'
      exact ConcreteCategory.congr_hom
        ((hnat i hsub_i him_i inf_le_left).trans
          (hcomm'.trans (hnat j hsub_j him_j inf_le_right).symm)) s
    choose glue hglue huniq using fun (V : X.Opens) (s : Γ(M, V)) ↦
      TopCat.Sheaf.existsUnique_gluing' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
        (cov V) V (fun i ↦ homOfLE (hcov_le V i)) (hcov_sup V) (fun i ↦ loc V i s) (hcompat V s)
    let φ : M ⟶ N := ⟨PresheafOfModules.homMk
      { app V := AddCommGrpCat.ofHom
          { toFun := glue V.unop
            map_zero' := (huniq V.unop 0 0 fun i ↦ by
              change N.presheaf.map _ 0 = loc V.unop i 0
              rw [map_zero, map_zero]).symm
            map_add' (s t : Γ(M, V.unop)) := (huniq V.unop (s + t)
              ((glue V.unop s : Γ(N, V.unop)) + glue V.unop t) fun i ↦ by
                change N.presheaf.map _ ((glue V.unop s : Γ(N, V.unop)) + glue V.unop t) =
                  loc V.unop i (s + t)
                rw [map_add, map_add, hglue V.unop s i, hglue V.unop t i]).symm }
        naturality V W f := by
          ext (s : Γ(M, V.unop))
          refine (huniq W.unop (M.presheaf.map f s)
            (N.presheaf.map f (glue V.unop s)) fun i ↦ ?_).symm
          have hfi : cov W.unop i ≤ cov V.unop i :=
            (U i).ι.image_mono ((U i).ι.preimage_mono f.unop.le)
          change N.presheaf.map _ (N.presheaf.map f (glue V.unop s)) =
            loc W.unop i (M.presheaf.map f s)
          have h1 : N.presheaf.map (homOfLE (hcov_le W.unop i)).op
              (N.presheaf.map f (glue V.unop s)) =
              N.presheaf.map (homOfLE hfi).op (loc V.unop i s) := by
            rw [← hglue V.unop s i, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
              ← N.presheaf.map_comp, ← N.presheaf.map_comp]; rfl
          rw [h1]
          have hn := (ψa i).mapPresheaf.naturality (homOfLE ((U i).ι.preimage_mono f.unop.le)).op
          have hn' := congrArg (fun g ↦ M.presheaf.map (homOfLE (hcov_le V.unop i)).op ≫
            (M.restrictAppIso (U i).ι _).inv ≫ g ≫ (N.restrictAppIso (U i).ι _).hom) hn.symm
          simp only [Scheme.Modules.mapPresheaf_app, unop_op, Category.assoc,
            Scheme.Modules.map_restrictAppIso_hom,
            Scheme.Modules.restrictAppIso_inv_map_assoc, ← Functor.map_comp_assoc] at hn'
          have hcomp : (homOfLE (hcov_le V.unop i)).op ≫
              (homOfLE (Scheme.Hom.image_mono (U i).ι ((U i).ι.preimage_mono f.unop.le))).op =
              f ≫ (homOfLE (hcov_le W.unop i)).op := Subsingleton.elim _ _
          have hn'' : loc V.unop i ≫ N.presheaf.map (homOfLE hfi).op =
              M.presheaf.map f ≫ loc W.unop i := by
            simpa only [loc, Category.assoc, ← Functor.map_comp_assoc, hcomp] using hn'
          exact ConcreteCategory.congr_hom hn'' s }
      fun V (r : Γ(X, V.unop)) (s : Γ(M, V.unop)) ↦
        (huniq V.unop (r • s) (r • (glue V.unop s : Γ(N, V.unop))) fun i ↦ by
          change N.presheaf.map (homOfLE (hcov_le V.unop i)).op
              (r • (glue V.unop s : Γ(N, V.unop))) = loc V.unop i (r • s)
          rw [N.map_smul, hglue V.unop s i]
          simp only [loc, ConcreteCategory.comp_apply, M.map_smul]
          have hsmul : ((U i).ι.appIso ((U i).ι ⁻¹ᵁ V.unop)).inv
              (((U i).ι.appIso ((U i).ι ⁻¹ᵁ V.unop)).hom
                (X.presheaf.map (homOfLE (hcov_le V.unop i)).op r)) =
              X.presheaf.map (homOfLE (hcov_le V.unop i)).op r :=
            Iso.hom_inv_id_apply _ _
          rw [Scheme.Modules.smul_restrictAppIso_inv_apply, Scheme.Modules.Hom.app_smul,
            Scheme.Modules.smul_restrictAppIso_hom_apply, hsmul]).symm⟩
    refine ⟨φ, TwistedModule.hom_ext fun i ↦ Scheme.Modules.hom_ext _ _ fun W ↦
      ConcreteCategory.hom_ext _ _ fun (s : Γ(M.restrict (U i).ι, W)) ↦ ?_⟩
    have hV : cov ((U i).ι ''ᵁ W) i = (U i).ι ''ᵁ W := by
      simp [cov, Scheme.Hom.preimage_image_eq]
    have hg := hglue ((U i).ι ''ᵁ W) ((M.restrictAppIso (U i).ι W).hom s) i
    change (N.restrictAppIso (U i).ι W).inv
        (glue ((U i).ι ''ᵁ W) ((M.restrictAppIso (U i).ι W).hom s)) = (ψa i).app W s
    have hinv : glue ((U i).ι ''ᵁ W) ((M.restrictAppIso (U i).ι W).hom s) =
        N.presheaf.map (eqToHom hV.symm).op
          (N.presheaf.map (homOfLE (hcov_le ((U i).ι ''ᵁ W) i)).op
            (glue ((U i).ι ''ᵁ W) ((M.restrictAppIso (U i).ι W).hom s))) := by
      rw [← ConcreteCategory.comp_apply, ← N.presheaf.map_comp]
      change _ = N.presheaf.map (𝟙 _) _
      rw [N.presheaf.map_id, ConcreteCategory.id_apply]
    rw [hinv, hg]
    have hn := (ψa i).mapPresheaf.naturality (eqToHom ((U i).ι.preimage_image_eq W)).op
    have hn' := congrArg (fun g ↦ (M.restrictAppIso (U i).ι W).hom ≫
      (M.restrictAppIso (U i).ι W).inv ≫ g ≫ (N.restrictAppIso (U i).ι _).hom ≫
      N.presheaf.map (eqToHom hV.symm).op ≫ (N.restrictAppIso (U i).ι W).inv) hn.symm
    simp only [Scheme.Modules.mapPresheaf_app, unop_op, Category.assoc,
      Scheme.Modules.map_restrictAppIso_hom_assoc, Scheme.Modules.restrictAppIso_inv_map_assoc,
      ← Functor.map_comp_assoc] at hn'
    have h1 : (N.restrictAppIso (U i).ι W).hom ≫
        N.presheaf.map ((homOfLE (Scheme.Hom.image_mono (U i).ι
          (leOfHom (eqToHom ((U i).ι.preimage_image_eq W))))).op ≫ (eqToHom hV.symm).op) ≫
        (N.restrictAppIso (U i).ι W).inv = 𝟙 _ := by
      rw [show (homOfLE (Scheme.Hom.image_mono (U i).ι
          (leOfHom (eqToHom ((U i).ι.preimage_image_eq W))))).op ≫ (eqToHom hV.symm).op = 𝟙 _ from
        Subsingleton.elim _ _, N.presheaf.map_id, Category.id_comp, Iso.hom_inv_id]
    rw [Iso.hom_inv_id_assoc, h1, Category.comp_id] at hn'
    exact (ConcreteCategory.congr_hom hn' s).symm

end UntwistedGluing

section CocycleWitness

/-- Negative `[Nontrivial]` witness for `unitTwoCocycleSubgroup` on `Spec (.of ℤ)`: a `2`-cochain
supported at `(false, false, false)` with value `-1` fails the quadruple-overlap `2`-cocycle law. -/
theorem not_mem_unitTwoCocycleSubgroup_specInt_witness :
    ∃ β : ∀ _ _ _ : Bool, Γ(Spec (.of ℤ), ((⊤ : (Spec (.of ℤ)).Opens) ⊓ ⊤) ⊓ ⊤)ˣ,
      β ∉ unitTwoCocycleSubgroup (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens)) := by
  let X : Scheme.{0} := Spec (.of ℤ)
  let U : Bool → X.Opens := fun _ ↦ ⊤
  let β : ∀ i j k : Bool, Γ(X, (U i ⊓ U j) ⊓ U k)ˣ := fun i j k ↦
    if i = false ∧ j = false ∧ k = false then -1 else 1
  refine ⟨β, fun hmem ↦ ?_⟩
  rw [mem_unitTwoCocycleSubgroup_iff] at hmem
  have hq := congrArg Units.val (hmem false false false true)
  simp only [β, and_self, Bool.true_eq_false, and_false, ite_true, ite_false, map_one, inv_one,
    one_mul, Units.val_one, ← map_inv, inv_neg] at hq
  have htop := congrArg
    (X.presheaf.map (eqToHom (by simp : (⊤ : X.Opens) = ((⊤ ⊓ ⊤) ⊓ ⊤) ⊓ ⊤)).op) hq
  rw [Scheme.resUnits_coe, Units.val_neg, Units.val_one, map_neg, map_one, map_neg, map_one] at htop
  have hZ := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom htop
  rw [map_neg, map_one] at hZ
  exact absurd hZ (by decide)

end CocycleWitness

end AlgebraicGeometry
