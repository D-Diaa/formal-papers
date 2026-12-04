module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.Spf

import TauCeti.AlgebraicGeometry.AdicThickeningSystem.Pullback

/-!
# Level Evaluations, Constant Adjunction, Adic Cancellation, and Noetherian Separation

Foundational categorical, ideal-sheaf, and topological infrastructure on the category
`AdicThickeningSystem` of adic thickening systems and its class `IsAdicHom` of adic morphisms:

1. **Level evaluation functors, natural transitions, and the constant-system adjunction**
   (`evalFunctor`, `ιNatTrans`, `transitionNatTrans`, `levelMapNatTrans`,
   `ofSchemeEvalZeroAdjunction`, `toOfSchemeEquiv`): projection functors `𝔛 ↦ 𝔛.X n` to `Scheme`,
   transition natural transformations across levels, strict retraction
   `ofScheme ⋙ evalFunctor n = 𝟭 Scheme`, the left adjunction `ofScheme ⊣ evalFunctor 0` with hom
   equivalence `fromOfSchemeEquiv` and counit `counitLevelHom`, and the dual equivalence of
   morphisms `𝔛 ⟶ ofScheme.obj S` with transition-compatible cocones.
2. **Base-reduction ideal criterion, right cancellation, and `MorphismProperty` packaging of
   `IsAdicHom`** (`isAdicHom_iff_ker_levelMap_comap`, `isAdicHom_iff_forall_isPullback_transition`,
   `isAdicHom_tfae`, `IsAdicHom.of_comp`, `IsAdicHom.morphismProperty`): equivalence of adicness
   with inverse-image preservation of base-reduction ideal sheaves `(levelMap (n + 1)).ker` and
   cartesianness of all composite transition squares, right cancellation of adic morphisms under
   composition, and `IsMultiplicative`, `RespectsIso`, `HasOfPostcompProperty`, and
   `IsStableUnderBaseChange` instances on `IsAdicHom.morphismProperty`.
3. **Constant adic thickening systems** (`IsConstant`, `isConstant_tfae`, `IsConstant.isoOfScheme`,
   `not_isConstant_spf_span_X`): seven-way characterization of constant systems via invertibility
   of one-step transitions or base reductions, vanishing of transition or base-reduction ideal
   sheaves, invertibility of `counitLevelHom`, isomorphism to `ofScheme.obj S`, and existence of an
   adic morphism into a constant system, together with `[Nontrivial R]` positive and negative
   witnesses.
4. **Topological invariance across levels and non-sufficiency of zeroth-level local Noetherianity**
   (`homeomorphTransition`, `compactSpace_X_iff`, `connectedSpace_X_iff`,
   `irreducibleSpace_X_iff`, `isEmpty_X_iff`, `noetherianSpace_X_iff`, `infVarMaximalIdeal`,
   `isLocallyNoetherian_spf_infVarMaximalIdeal_zero`,
   `not_isLocallyNoetherian_spf_infVarMaximalIdeal_one`,
   `not_isLocallyNoetherian_spf_infVarMaximalIdeal`): homeomorphisms induced by arbitrary composite
   transitions `𝔛.transition h`, equivalence of purely topological properties between level `n`
   and level `0`, and the infinite-variable formal-spectrum witness over any nontrivial Noetherian
   ring `k` whose zeroth level is nonempty and locally Noetherian while its first level (and hence
   the tower) fails to be locally Noetherian.

## Main declarations
- `AlgebraicGeometry.AdicThickeningSystem`: `evalFunctor`, `ιNatTrans`,
  `transitionNatTrans`, `levelMapNatTrans`, `ofScheme_comp_evalFunctor`,
  `ofSchemeCompEvalFunctorIso`, `fromOfSchemeEquiv`, `counitLevelHom`,
  `ofSchemeEvalZeroAdjunction`, `toOfSchemeEquiv`, `isAdicHom_iff_ker_levelMap_comap`,
  `isAdicHom_iff_forall_isPullback_transition`, `isAdicHom_tfae`, `IsAdicHom.of_comp`,
  `IsAdicHom.morphismProperty`, `IsConstant`, `IsConstant.of_iso`, `IsConstant.isoOfScheme`,
  `isConstant_tfae`, `not_isConstant_spf_span_X`, `homeomorphTransition`, `compactSpace_X_iff`,
  `connectedSpace_X_iff`, `irreducibleSpace_X_iff`, `isEmpty_X_iff`, `noetherianSpace_X_iff`,
  `IsLocallyNoetherian.X_zero`, `IsLocallyNoetherian.noetherianSpace_X`, `infVarMaximalIdeal`,
  `infVarMaximalIdeal_eq_span_range_X`, `nonempty_spf_infVarMaximalIdeal_zero`,
  `isLocallyNoetherian_spf_infVarMaximalIdeal_zero`,
  `not_isLocallyNoetherian_spf_infVarMaximalIdeal_one`,
  `not_isLocallyNoetherian_spf_infVarMaximalIdeal`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AdicThickeningSystem

universe u

namespace AlgebraicGeometry.AdicThickeningSystem

/-! ### Level evaluation functors, natural transformations, and the constant adjunction -/

section EvaluationAndAdjunction

/-- The `n`-th level evaluation functor `AdicThickeningSystem.{u} ⥤ Scheme.{u}` projecting an adic
thickening system `𝔛` to `𝔛.X n` and a morphism `f` to `f.app n`. -/
@[expose] def evalFunctor (n : ℕ) : AdicThickeningSystem.{u} ⥤ Scheme.{u} where
  obj 𝔛 := 𝔛.X n
  map f := f.app n

/-- Explicit structural unfolding of `evalFunctor`. -/
theorem evalFunctor_def (n : ℕ) : evalFunctor.{u} n =
    { obj := fun 𝔛 ↦ 𝔛.X n
      map := fun f ↦ f.app n } :=
  rfl

@[simp, grind =]
theorem evalFunctor_obj (n : ℕ) (𝔛 : AdicThickeningSystem.{u}) :
    (evalFunctor n).obj 𝔛 = 𝔛.X n :=
  rfl

@[simp, grind =]
theorem evalFunctor_map (n : ℕ) {𝔛 𝔜 : AdicThickeningSystem.{u}} (f : 𝔛 ⟶ 𝔜) :
    (evalFunctor n).map f = f.app n :=
  rfl

/-- Natural transformation `evalFunctor n ⟶ evalFunctor (n + 1)` given on each system `𝔛` by its
one-step transition thickening `𝔛.ι n`. -/
@[expose] def ιNatTrans (n : ℕ) : evalFunctor.{u} n ⟶ evalFunctor.{u} (n + 1) where
  app 𝔛 := 𝔛.ι n
  naturality _ _ f := (f.naturality n).symm

/-- Explicit structural unfolding of `ιNatTrans` on `AdicThickeningSystem.{u}`. -/
theorem ιNatTrans_def (n : ℕ) :
    (ιNatTrans.{u} n : evalFunctor.{u} n ⟶ evalFunctor.{u} (n + 1)) =
      { app := fun 𝔛 ↦ 𝔛.ι n
        naturality := fun _ _ f ↦ (f.naturality n).symm } :=
  rfl

@[simp, grind =]
theorem ιNatTrans_app (n : ℕ) (𝔛 : AdicThickeningSystem.{u}) :
    (ιNatTrans n).app 𝔛 = 𝔛.ι n :=
  rfl

/-- Natural transformation `evalFunctor m ⟶ evalFunctor n` (`m ≤ n`) given on each system `𝔛` by
its composite transition thickening `𝔛.transition h`. -/
@[expose] def transitionNatTrans {m n : ℕ} (h : m ≤ n) :
    evalFunctor.{u} m ⟶ evalFunctor.{u} n where
  app 𝔛 := 𝔛.transition h
  naturality _ _ f := (f.transition_app h).symm

/-- Explicit structural unfolding of `transitionNatTrans`. -/
theorem transitionNatTrans_def {m n : ℕ} (h : m ≤ n) : transitionNatTrans.{u} h =
    { app := fun 𝔛 ↦ 𝔛.transition h
      naturality := fun _ _ f ↦ (f.transition_app h).symm } :=
  rfl

@[simp, grind =]
theorem transitionNatTrans_app {m n : ℕ} (h : m ≤ n) (𝔛 : AdicThickeningSystem.{u}) :
    (transitionNatTrans h).app 𝔛 = 𝔛.transition h :=
  rfl

/-- At `m = n`, `transitionNatTrans` is the identity natural transformation on `evalFunctor m`. -/
@[simp, grind =]
theorem transitionNatTrans_refl (m : ℕ) :
    transitionNatTrans.{u} (le_refl m) = 𝟙 (evalFunctor.{u} m) := by
  ext 𝔛
  exact 𝔛.transition_refl m

/-- Composition of `transitionNatTrans` across `k ≤ m ≤ n` matches `transitionNatTrans` for the
transitive inequality. -/
@[simp, grind =, reassoc]
theorem transitionNatTrans_comp {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    transitionNatTrans.{u} h₁ ≫ transitionNatTrans.{u} h₂ =
      transitionNatTrans.{u} (h₁.trans h₂) := by
  ext 𝔛
  exact 𝔛.transition_comp h₁ h₂

/-- Natural transformation `evalFunctor 0 ⟶ evalFunctor n` given on each system `𝔛` by its
base-level inclusion `𝔛.levelMap n : 𝔛.X 0 ⟶ 𝔛.X n`. -/
@[expose] def levelMapNatTrans (n : ℕ) : evalFunctor.{u} 0 ⟶ evalFunctor.{u} n where
  app 𝔛 := 𝔛.levelMap n
  naturality _ _ f := (f.levelMap_app n).symm

/-- Explicit structural unfolding of `levelMapNatTrans`. -/
theorem levelMapNatTrans_def (n : ℕ) : levelMapNatTrans.{u} n =
    { app := fun 𝔛 ↦ 𝔛.levelMap n
      naturality := fun _ _ f ↦ (f.levelMap_app n).symm } :=
  rfl

@[simp, grind =]
theorem levelMapNatTrans_app (n : ℕ) (𝔛 : AdicThickeningSystem.{u}) :
    (levelMapNatTrans n).app 𝔛 = 𝔛.levelMap n :=
  rfl

/-- Evaluating the constant system `ofScheme.obj S` at any level `n : ℕ` strictly recovers the
identity functor on `Scheme`. -/
theorem ofScheme_comp_evalFunctor (n : ℕ) :
    ofScheme.{u} ⋙ evalFunctor.{u} n = 𝟭 Scheme.{u} :=
  rfl

/-- Natural isomorphism `ofScheme ⋙ evalFunctor n ≅ 𝟭 Scheme` witnessing that every level
evaluation retracts the constant-system embedding. -/
@[expose] def ofSchemeCompEvalFunctorIso (n : ℕ) :
    ofScheme.{u} ⋙ evalFunctor.{u} n ≅ 𝟭 Scheme.{u} :=
  Iso.refl (𝟭 Scheme.{u})

/-- Explicit structural unfolding of `ofSchemeCompEvalFunctorIso`. -/
theorem ofSchemeCompEvalFunctorIso_def (n : ℕ) :
    ofSchemeCompEvalFunctorIso.{u} n = Iso.refl (𝟭 Scheme.{u}) :=
  rfl

@[simp, grind =]
theorem ofSchemeCompEvalFunctorIso_hom_app (n : ℕ) (S : Scheme.{u}) :
    (ofSchemeCompEvalFunctorIso n).hom.app S = 𝟙 S :=
  rfl

@[simp, grind =]
theorem ofSchemeCompEvalFunctorIso_inv_app (n : ℕ) (S : Scheme.{u}) :
    (ofSchemeCompEvalFunctorIso n).inv.app S = 𝟙 S :=
  rfl

/-- Morphisms from a constant system `ofScheme.obj S` to an adic thickening system `𝔛` correspond
bijectively to scheme morphisms `S ⟶ 𝔛.X 0`, via evaluation at level `0` and composition with
`𝔛.levelMap n`. -/
@[expose] def fromOfSchemeEquiv (S : Scheme.{u}) (𝔛 : AdicThickeningSystem.{u}) :
    (ofScheme.obj S ⟶ 𝔛) ≃ (S ⟶ 𝔛.X 0) where
  toFun f := f.app 0
  invFun h :=
    { app n := h ≫ 𝔛.levelMap n
      naturality n := by
        rw [ofScheme_obj_ι]
        exact (Category.id_comp (h ≫ 𝔛.levelMap (n + 1))).trans
          ((congrArg (h ≫ ·) (𝔛.levelMap_succ n)).trans (Category.assoc _ _ _).symm) }
  left_inv f := by
    have hlev (m : ℕ) : (ofScheme.obj S).levelMap m = 𝟙 S := by
      induction m with
      | zero => exact (ofScheme.obj S).levelMap_zero
      | succ m ih =>
        rw [(ofScheme.obj S).levelMap_succ, ih]
        exact Category.id_comp (𝟙 S)
    ext n
    exact (f.levelMap_app n).symm.trans
      ((congrArg (· ≫ (f.app n : S ⟶ 𝔛.X n)) (hlev n)).trans
        (Category.id_comp (f.app n : S ⟶ 𝔛.X n)))
  right_inv h := by
    change h ≫ 𝔛.levelMap 0 = h
    rw [𝔛.levelMap_zero, Category.comp_id]

/-- Explicit description of the forward map of `fromOfSchemeEquiv`. -/
@[simp, grind =]
theorem fromOfSchemeEquiv_apply (S : Scheme.{u}) (𝔛 : AdicThickeningSystem.{u})
    (f : ofScheme.obj S ⟶ 𝔛) :
    fromOfSchemeEquiv S 𝔛 f = f.app 0 :=
  rfl

@[simp, grind =]
theorem fromOfSchemeEquiv_symm_apply_app (S : Scheme.{u}) (𝔛 : AdicThickeningSystem.{u})
    (h : S ⟶ 𝔛.X 0) (n : ℕ) :
    ((fromOfSchemeEquiv S 𝔛).symm h).app n = h ≫ 𝔛.levelMap n :=
  rfl

/-- Canonical counit morphism `ofScheme.obj (𝔛.X 0) ⟶ 𝔛` whose `n`-th component is the base
reduction `𝔛.levelMap n : 𝔛.X 0 ⟶ 𝔛.X n`. -/
@[expose] def counitLevelHom (𝔛 : AdicThickeningSystem.{u}) : ofScheme.obj (𝔛.X 0) ⟶ 𝔛 where
  app n := 𝔛.levelMap n
  naturality n := by
    rw [ofScheme_obj_ι]
    exact (Category.id_comp (𝔛.levelMap (n + 1))).trans (𝔛.levelMap_succ n)

/-- Explicit structural unfolding of `counitLevelHom`. -/
theorem counitLevelHom_def (𝔛 : AdicThickeningSystem.{u}) : counitLevelHom 𝔛 =
    { app := fun n ↦ 𝔛.levelMap n
      naturality := (counitLevelHom 𝔛).naturality } :=
  rfl

@[simp, grind =]
theorem counitLevelHom_app (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    (counitLevelHom 𝔛).app n = 𝔛.levelMap n :=
  rfl

/-- Naturality of `counitLevelHom` with respect to any morphism `f : 𝔛 ⟶ 𝔜` of adic thickening
systems. -/
@[simp, reassoc, grind =]
theorem counitLevelHom_naturality {𝔛 𝔜 : AdicThickeningSystem.{u}} (f : 𝔛 ⟶ 𝔜) :
    counitLevelHom 𝔛 ≫ f = ofScheme.map (f.app 0) ≫ counitLevelHom 𝔜 := by
  ext n
  exact f.levelMap_app n

/-- The constant-system embedding `ofScheme` is left adjoint to the zeroth-level evaluation functor
`evalFunctor 0`. -/
noncomputable def ofSchemeEvalZeroAdjunction : ofScheme.{u} ⊣ evalFunctor.{u} 0 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fromOfSchemeEquiv
      homEquiv_naturality_left_symm := fun {S' S 𝔛} f g ↦ by
        ext n
        exact Category.assoc f g (𝔛.levelMap n)
      homEquiv_naturality_right := fun {S 𝔛 𝔜} f g ↦ rfl }

/-- Explicit hom-equivalence characterization of `ofSchemeEvalZeroAdjunction`. -/
theorem ofSchemeEvalZeroAdjunction_homEquiv (S : Scheme.{u}) (𝔛 : AdicThickeningSystem.{u}) :
    ofSchemeEvalZeroAdjunction.homEquiv S 𝔛 = fromOfSchemeEquiv S 𝔛 := by
  rw [ofSchemeEvalZeroAdjunction]
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) S) 𝔛

@[simp, grind =]
theorem ofSchemeEvalZeroAdjunction_unit_app (S : Scheme.{u}) :
    ofSchemeEvalZeroAdjunction.unit.app S = 𝟙 S := by
  rw [ofSchemeEvalZeroAdjunction]
  rfl

@[simp, grind =]
theorem ofSchemeEvalZeroAdjunction_counit_app (𝔛 : AdicThickeningSystem.{u}) :
    ofSchemeEvalZeroAdjunction.counit.app 𝔛 = counitLevelHom 𝔛 := by
  rw [ofSchemeEvalZeroAdjunction]
  ext n
  change 𝟙 (𝔛.X 0) ≫ 𝔛.levelMap n = 𝔛.levelMap n
  exact Category.id_comp (𝔛.levelMap n)

/-- Morphisms from an adic thickening system `𝔛` into a constant system `ofScheme.obj S`
correspond bijectively to compatible families of scheme morphisms `g n : 𝔛.X n ⟶ S` satisfying
`𝔛.ι n ≫ g (n + 1) = g n` for every `n : ℕ`. -/
@[expose] def toOfSchemeEquiv (𝔛 : AdicThickeningSystem.{u}) (S : Scheme.{u}) :
    (𝔛 ⟶ ofScheme.obj S) ≃ { g : ∀ n, 𝔛.X n ⟶ S // ∀ n, 𝔛.ι n ≫ g (n + 1) = g n } where
  toFun f := ⟨f.app, fun n ↦ (f.naturality n).trans (Category.comp_id _)⟩
  invFun g :=
    { app := g.1
      naturality n := (g.2 n).trans (Category.comp_id _).symm }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit description of `toOfSchemeEquiv`. -/
theorem toOfSchemeEquiv_def (𝔛 : AdicThickeningSystem.{u}) (S : Scheme.{u})
    (f : 𝔛 ⟶ ofScheme.obj S) :
    (toOfSchemeEquiv 𝔛 S f).1 = f.app :=
  rfl

@[simp, grind =]
theorem toOfSchemeEquiv_apply_coe (𝔛 : AdicThickeningSystem.{u}) (S : Scheme.{u})
    (f : 𝔛 ⟶ ofScheme.obj S) (n : ℕ) :
    (toOfSchemeEquiv 𝔛 S f).1 n = f.app n :=
  rfl

@[simp, grind =]
theorem toOfSchemeEquiv_symm_apply_app (𝔛 : AdicThickeningSystem.{u}) (S : Scheme.{u})
    (g : { g : ∀ n, 𝔛.X n ⟶ S // ∀ n, 𝔛.ι n ≫ g (n + 1) = g n }) (n : ℕ) :
    ((toOfSchemeEquiv 𝔛 S).symm g).app n = g.1 n :=
  rfl

end EvaluationAndAdjunction

/-! ### Base-reduction ideal criterion, right cancellation, and `MorphismProperty` of `IsAdicHom` -/

section AdicCancellation

/-- A morphism `f : 𝔛 ⟶ 𝔜` of adic thickening systems is adic if and only if at every positive
level `n + 1`, the inverse image of the base-reduction ideal sheaf `(𝔜.levelMap (n + 1)).ker` along
`f.app (n + 1)` equals `(𝔛.levelMap (n + 1)).ker`. -/
theorem isAdicHom_iff_ker_levelMap_comap {𝔛 𝔜 : AdicThickeningSystem.{u}} (f : 𝔛 ⟶ 𝔜) :
    IsAdicHom f ↔
      ∀ n : ℕ, (𝔜.levelMap (n + 1)).ker.comap (f.app (n + 1)) = (𝔛.levelMap (n + 1)).ker := by
  refine ⟨fun hf n ↦ ?_, fun h ↦ ?_⟩
  · exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (𝔜.levelMap (n + 1))
      (IsAdicHom.isPullback_levelMap f (n + 1))).symm
  · rw [isAdicHom_iff_ker_comap]
    intro n
    rw [𝔜.ker_ι n, Scheme.IdealSheafData.comap_pow, h n, ← 𝔛.ker_ι n]

/-- A morphism `f : 𝔛 ⟶ 𝔜` of adic thickening systems is adic if and only if all composite
transition squares (`m ≤ n`) are cartesian in `Scheme`. -/
theorem isAdicHom_iff_forall_isPullback_transition {𝔛 𝔜 : AdicThickeningSystem.{u}}
    (f : 𝔛 ⟶ 𝔜) :
    IsAdicHom f ↔
      ∀ ⦃m n : ℕ⦄ (h : m ≤ n),
        IsPullback (𝔛.transition h) (f.app m) (f.app n) (𝔜.transition h) := by
  refine ⟨fun _ _ _ h ↦ IsAdicHom.isPullback_transition f h, fun h ↦ ⟨fun n ↦ ?_⟩⟩
  simpa only [transition_self_succ] using h (Nat.le_succ n)

/-- Four-way equivalence characterizing adic morphisms `f : 𝔛 ⟶ 𝔜` by one-step cartesian
squares, inverse-image preservation of one-step transition ideal sheaves, inverse-image
preservation of base-reduction ideal sheaves, and cartesianness of all composite transition
squares. -/
theorem isAdicHom_tfae {𝔛 𝔜 : AdicThickeningSystem.{u}} (f : 𝔛 ⟶ 𝔜) :
    List.TFAE
      [IsAdicHom f,
       ∀ n : ℕ, (𝔜.ι n).ker.comap (f.app (n + 1)) = (𝔛.ι n).ker,
       ∀ n : ℕ, (𝔜.levelMap (n + 1)).ker.comap (f.app (n + 1)) = (𝔛.levelMap (n + 1)).ker,
       ∀ ⦃m n : ℕ⦄ (h : m ≤ n),
         IsPullback (𝔛.transition h) (f.app m) (f.app n) (𝔜.transition h)] := by
  tfae_have 1 ↔ 2 := isAdicHom_iff_ker_comap f
  tfae_have 1 ↔ 3 := isAdicHom_iff_ker_levelMap_comap f
  tfae_have 1 ↔ 4 := isAdicHom_iff_forall_isPullback_transition f
  tfae_finish

namespace IsAdicHom

/-- Right cancellation for adic morphisms: if `f ≫ g` and `g` are both adic, then `f` is adic. -/
theorem of_comp {𝔛 𝔜 𝔚 : AdicThickeningSystem.{u}} (f : 𝔛 ⟶ 𝔜) (g : 𝔜 ⟶ 𝔚)
    [IsAdicHom (f ≫ g)] [IsAdicHom g] : IsAdicHom f where
  isPullback n :=
    ((IsAdicHom.isPullback (f := f ≫ g) n).flip.of_right (f.naturality n).symm
      (IsAdicHom.isPullback (f := g) n).flip).flip

/-- The class `IsAdicHom` bundled as a `MorphismProperty` on `AdicThickeningSystem.{u}`. -/
@[expose] def morphismProperty : MorphismProperty AdicThickeningSystem.{u} :=
  fun _ _ f ↦ IsAdicHom f

/-- Explicit structural unfolding of `IsAdicHom.morphismProperty`. -/
theorem morphismProperty_def :
    morphismProperty.{u} = fun _ _ f ↦ IsAdicHom f :=
  rfl

@[simp, grind =]
theorem morphismProperty_iff {𝔛 𝔜 : AdicThickeningSystem.{u}} (f : 𝔛 ⟶ 𝔜) :
    morphismProperty f ↔ IsAdicHom f :=
  Iff.rfl

/-- `IsAdicHom.morphismProperty` contains identities. -/
instance instContainsIdentitiesMorphismProperty :
    morphismProperty.{u}.ContainsIdentities where
  id_mem 𝔛 := inferInstanceAs (IsAdicHom (𝟙 𝔛))

/-- `IsAdicHom.morphismProperty` is closed under composition. -/
instance instIsStableUnderCompositionMorphismProperty :
    morphismProperty.{u}.IsStableUnderComposition where
  comp_mem f g hf hg := @IsAdicHom.comp _ _ _ f g hf hg

/-- `IsAdicHom.morphismProperty` is multiplicative (contains identities and is closed under
composition). -/
instance instIsMultiplicativeMorphismProperty :
    morphismProperty.{u}.IsMultiplicative where

/-- `IsAdicHom.morphismProperty` respects isomorphisms on both sides. -/
instance instRespectsIsoMorphismProperty :
    morphismProperty.{u}.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦
    inferInstanceAs (IsAdicHom f)

/-- `IsAdicHom.morphismProperty` satisfies right cancellation (`HasOfPostcompProperty` with respect
to itself). -/
instance instHasOfPostcompPropertyMorphismProperty :
    morphismProperty.{u}.HasOfPostcompProperty morphismProperty.{u} where
  of_postcomp f g hg hfg := @of_comp _ _ _ f g hfg hg

/-- Postcomposing with an adic morphism preserves and reflects adicness. -/
theorem isAdicHom_comp_iff_of_right {𝔛 𝔜 𝔚 : AdicThickeningSystem.{u}}
    (f : 𝔛 ⟶ 𝔜) (g : 𝔜 ⟶ 𝔚) [hg : IsAdicHom g] :
    IsAdicHom (f ≫ g) ↔ IsAdicHom f :=
  morphismProperty.{u}.postcomp_iff (W' := morphismProperty.{u}) f g hg

/-- Adic morphisms are stable under arbitrary categorical pullback squares in
`AdicThickeningSystem`. -/
theorem of_isPullback {𝔛 𝔜 𝔜' 𝔖 : AdicThickeningSystem.{u}}
    {f : 𝔛 ⟶ 𝔖} {g : 𝔜 ⟶ 𝔖} {f' : 𝔜' ⟶ 𝔜} {g' : 𝔜' ⟶ 𝔛}
    (sq : IsPullback f' g' g f) [IsAdicHom g] : IsAdicHom g' := by
  let e : 𝔜' ≅ TauCeti.AlgebraicGeometry.AdicThickeningSystem.pullback f g :=
    IsPullback.isoIsPullback _ _ sq.flip (isPullback_pullback f g)
  have he : e.hom ≫ TauCeti.AlgebraicGeometry.AdicThickeningSystem.pullback.fst f g = g' :=
    IsPullback.isoIsPullback_hom_fst _ _ sq.flip (isPullback_pullback f g)
  rw [← he]
  infer_instance

/-- `IsAdicHom.morphismProperty` is stable under base change in `AdicThickeningSystem`. -/
instance instIsStableUnderBaseChangeMorphismProperty :
    morphismProperty.{u}.IsStableUnderBaseChange where
  of_isPullback sq hg := @of_isPullback _ _ _ _ _ _ _ _ sq hg

end IsAdicHom

end AdicCancellation

/-! ### Constant adic thickening systems and equivalent characterizations -/

section ConstantSystems

/-- An adic thickening system `𝔛` is *constant* if every one-step transition morphism
`𝔛.ι n : 𝔛.X n ⟶ 𝔛.X (n + 1)` is an isomorphism of schemes. -/
@[mk_iff]
protected class IsConstant (𝔛 : AdicThickeningSystem.{u}) : Prop where
  /-- Every one-step transition thickening `𝔛.ι n` is an isomorphism. -/
  isIso_ι : ∀ n : ℕ, IsIso (𝔛.ι n)

attribute [instance] IsConstant.isIso_ι

/-- For every scheme `S`, the constant adic thickening system `ofScheme.obj S` is constant. -/
instance instIsConstantOfScheme (S : Scheme.{u}) :
    AdicThickeningSystem.IsConstant (ofScheme.obj S) where
  isIso_ι _ := inferInstanceAs (IsIso (𝟙 S))

namespace IsConstant

/-- In a constant adic thickening system, every base reduction `𝔛.levelMap n : 𝔛.X 0 ⟶ 𝔛.X n` is
an isomorphism. -/
instance instIsIsoLevelMap (𝔛 : AdicThickeningSystem.{u}) [AdicThickeningSystem.IsConstant 𝔛]
    (n : ℕ) : IsIso (𝔛.levelMap n) := by
  induction n with
  | zero =>
    rw [𝔛.levelMap_zero]
    infer_instance
  | succ n ih =>
    rw [𝔛.levelMap_succ]
    infer_instance

/-- In a constant adic thickening system, every composite transition `𝔛.transition h` (`m ≤ n`) is
an isomorphism. -/
instance instIsIsoTransition (𝔛 : AdicThickeningSystem.{u}) [AdicThickeningSystem.IsConstant 𝔛]
    {m n : ℕ} (h : m ≤ n) : IsIso (𝔛.transition h) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    rw [𝔛.transition_refl]
    infer_instance
  | succ n ih =>
    by_cases h' : m ≤ n
    · rw [𝔛.transition_succ_of_le h']
      have := ih h'
      infer_instance
    · obtain rfl : m = n + 1 := by omega
      rw [𝔛.transition_refl]
      infer_instance

/-- In a constant adic thickening system, the counit `counitLevelHom 𝔛 : ofScheme.obj (𝔛.X 0) ⟶ 𝔛`
is an isomorphism. -/
instance instIsIsoCounitLevelHom (𝔛 : AdicThickeningSystem.{u})
    [AdicThickeningSystem.IsConstant 𝔛] :
    IsIso (counitLevelHom 𝔛) :=
  (isIso_iff_forall_isIso_app _).mpr fun n ↦ inferInstanceAs (IsIso (𝔛.levelMap n))

/-- Constant adic thickening systems are invariant under isomorphism. -/
theorem of_iso {𝔛 𝔜 : AdicThickeningSystem.{u}} (e : 𝔛 ≅ 𝔜)
    [AdicThickeningSystem.IsConstant 𝔛] :
    AdicThickeningSystem.IsConstant 𝔜 where
  isIso_ι n := by
    have heq : 𝔜.ι n = e.inv.app n ≫ 𝔛.ι n ≫ e.hom.app (n + 1) := by
      rw [e.hom.naturality n, ← Category.assoc, ← comp_app, e.inv_hom_id, id_app,
        Category.id_comp]
    rw [heq]
    infer_instance

/-- Explicit canonical isomorphism `𝔛 ≅ ofScheme.obj (𝔛.X 0)` for a constant adic thickening
system `𝔛`, inverse to `counitLevelHom 𝔛`. -/
@[expose] noncomputable def isoOfScheme (𝔛 : AdicThickeningSystem.{u})
    [AdicThickeningSystem.IsConstant 𝔛] :
    𝔛 ≅ ofScheme.obj (𝔛.X 0) where
  hom :=
    { app n := (inv (𝔛.levelMap n) : 𝔛.X n ⟶ 𝔛.X 0)
      naturality n := by
        change 𝔛.ι n ≫ inv (𝔛.levelMap (n + 1)) = inv (𝔛.levelMap n) ≫ 𝟙 (𝔛.X 0)
        rw [Category.comp_id, IsIso.comp_inv_eq, 𝔛.levelMap_succ, IsIso.inv_hom_id_assoc] }
  inv := counitLevelHom 𝔛
  hom_inv_id := by
    ext n
    exact IsIso.inv_hom_id (𝔛.levelMap n)
  inv_hom_id := by
    ext n
    exact IsIso.hom_inv_id (𝔛.levelMap n)

/-- Explicit description of the inverse of `IsConstant.isoOfScheme`. -/
theorem isoOfScheme_inv_def (𝔛 : AdicThickeningSystem.{u}) [AdicThickeningSystem.IsConstant 𝔛] :
    (isoOfScheme 𝔛).inv = counitLevelHom 𝔛 :=
  rfl

@[simp, grind =]
theorem isoOfScheme_hom_app (𝔛 : AdicThickeningSystem.{u}) [AdicThickeningSystem.IsConstant 𝔛]
    (n : ℕ) :
    (isoOfScheme 𝔛).hom.app n = inv (𝔛.levelMap n) :=
  rfl

@[simp, grind =]
theorem isoOfScheme_inv_app (𝔛 : AdicThickeningSystem.{u}) [AdicThickeningSystem.IsConstant 𝔛]
    (n : ℕ) :
    (isoOfScheme 𝔛).inv.app n = 𝔛.levelMap n :=
  rfl

end IsConstant

/-- Isomorphic adic thickening systems are simultaneously constant or non-constant. -/
theorem isConstant_congr {𝔛 𝔜 : AdicThickeningSystem.{u}} (e : 𝔛 ≅ 𝔜) :
    AdicThickeningSystem.IsConstant 𝔛 ↔ AdicThickeningSystem.IsConstant 𝔜 :=
  ⟨fun _ ↦ AdicThickeningSystem.IsConstant.of_iso e,
   fun _ ↦ AdicThickeningSystem.IsConstant.of_iso e.symm⟩

/-- An adic thickening system is constant if and only if every base reduction `𝔛.levelMap n` is an
isomorphism of schemes. -/
theorem isConstant_iff_forall_isIso_levelMap (𝔛 : AdicThickeningSystem.{u}) :
    AdicThickeningSystem.IsConstant 𝔛 ↔ ∀ n : ℕ, IsIso (𝔛.levelMap n) := by
  refine ⟨fun _ n ↦ inferInstance, fun h ↦ ⟨fun n ↦ ?_⟩⟩
  have := h n
  have := h (n + 1)
  have heq : 𝔛.ι n = inv (𝔛.levelMap n) ≫ 𝔛.levelMap (n + 1) := by
    rw [𝔛.levelMap_succ, IsIso.inv_hom_id_assoc]
  rw [heq]
  infer_instance

/-- An adic thickening system is constant if and only if the ideal sheaf of every base reduction
`𝔛.levelMap n` is `⊥`. -/
theorem isConstant_iff_forall_ker_levelMap_eq_bot (𝔛 : AdicThickeningSystem.{u}) :
    AdicThickeningSystem.IsConstant 𝔛 ↔ ∀ n : ℕ, (𝔛.levelMap n).ker = ⊥ := by
  rw [isConstant_iff_forall_isIso_levelMap]
  exact forall_congr' fun n ↦ IsClosedImmersion.isIso_iff_ker_eq_bot

/-- An adic thickening system is constant if and only if the ideal sheaf of every one-step
transition `𝔛.ι n` is `⊥`. -/
theorem isConstant_iff_forall_ker_ι_eq_bot (𝔛 : AdicThickeningSystem.{u}) :
    AdicThickeningSystem.IsConstant 𝔛 ↔ ∀ n : ℕ, (𝔛.ι n).ker = ⊥ := by
  rw [isConstant_iff]
  exact forall_congr' fun n ↦ IsClosedImmersion.isIso_iff_ker_eq_bot

/-- An adic thickening system is constant if and only if the canonical counit morphism
`counitLevelHom 𝔛 : ofScheme.obj (𝔛.X 0) ⟶ 𝔛` is an isomorphism. -/
theorem isConstant_iff_isIso_counitLevelHom (𝔛 : AdicThickeningSystem.{u}) :
    AdicThickeningSystem.IsConstant 𝔛 ↔ IsIso (counitLevelHom 𝔛) := by
  rw [isConstant_iff_forall_isIso_levelMap, isIso_iff_forall_isIso_app]
  rfl

/-- An adic thickening system is constant if and only if it is isomorphic to `ofScheme.obj S` for
some scheme `S`. -/
theorem isConstant_iff_exists_iso_ofScheme (𝔛 : AdicThickeningSystem.{u}) :
    AdicThickeningSystem.IsConstant 𝔛 ↔ ∃ S : Scheme.{u}, Nonempty (𝔛 ≅ ofScheme.obj S) :=
  ⟨fun _ ↦ ⟨𝔛.X 0, ⟨AdicThickeningSystem.IsConstant.isoOfScheme 𝔛⟩⟩,
   fun ⟨_, ⟨e⟩⟩ ↦ AdicThickeningSystem.IsConstant.of_iso e.symm⟩

/-- An adic thickening system is constant if and only if it admits an adic morphism into a
constant system `ofScheme.obj S` for some scheme `S`. -/
theorem isConstant_iff_exists_isAdicHom_ofScheme (𝔛 : AdicThickeningSystem.{u}) :
    AdicThickeningSystem.IsConstant 𝔛 ↔
      ∃ (S : Scheme.{u}) (f : 𝔛 ⟶ ofScheme.obj S), IsAdicHom f := by
  refine ⟨fun _ ↦ ⟨𝔛.X 0, (AdicThickeningSystem.IsConstant.isoOfScheme 𝔛).hom, inferInstance⟩, ?_⟩
  rintro ⟨S, f, hf⟩
  refine ⟨fun n ↦ ?_⟩
  have hpb := hf.isPullback n
  have : IsIso ((ofScheme.obj S).ι n) := inferInstanceAs (IsIso (𝟙 S))
  exact IsPullback.isIso_fst_of_isIso hpb

/-- Seven-way equivalence characterizing constant adic thickening systems `𝔛`. -/
theorem isConstant_tfae (𝔛 : AdicThickeningSystem.{u}) :
    List.TFAE
      [AdicThickeningSystem.IsConstant 𝔛,
       ∀ n : ℕ, IsIso (𝔛.levelMap n),
       ∀ n : ℕ, (𝔛.levelMap n).ker = ⊥,
       ∀ n : ℕ, (𝔛.ι n).ker = ⊥,
       IsIso (counitLevelHom 𝔛),
       ∃ S : Scheme.{u}, Nonempty (𝔛 ≅ ofScheme.obj S),
       ∃ (S : Scheme.{u}) (f : 𝔛 ⟶ ofScheme.obj S), IsAdicHom f] := by
  tfae_have 1 ↔ 2 := isConstant_iff_forall_isIso_levelMap 𝔛
  tfae_have 1 ↔ 3 := isConstant_iff_forall_ker_levelMap_eq_bot 𝔛
  tfae_have 1 ↔ 4 := isConstant_iff_forall_ker_ι_eq_bot 𝔛
  tfae_have 1 ↔ 5 := isConstant_iff_isIso_counitLevelHom 𝔛
  tfae_have 1 ↔ 6 := isConstant_iff_exists_iso_ofScheme 𝔛
  tfae_have 1 ↔ 7 := isConstant_iff_exists_isAdicHom_ofScheme 𝔛
  tfae_finish

/-- Positive `[Nontrivial]` witness for `IsConstant`: for any commutative ring `R`, the constant
system attached to `Spec R` is constant. -/
theorem isConstant_ofScheme_spec (R : Type u) [CommRing R] :
    AdicThickeningSystem.IsConstant (ofScheme.obj (Spec (.of R))) :=
  inferInstance

/-- Negative `[Nontrivial]` witness for `IsConstant`: over any nontrivial commutative ring `R`, the
affine formal spectrum `spf ⟨X⟩` of `R[X]` along `(X)` is not constant because its `0 → 1`
transition `Spec (R[X] ⧸ (X)) ⟶ Spec (R[X] ⧸ (X²))` has nonzero kernel. -/
theorem not_isConstant_spf_span_X (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ AdicThickeningSystem.IsConstant (spf (Ideal.span ({Polynomial.X} : Set (Polynomial R)))) := by
  rw [isConstant_iff_forall_ker_ι_eq_bot]
  intro h
  let I : Ideal (Polynomial R) := Ideal.span ({Polynomial.X} : Set (Polynomial R))
  let S₂ := CommRingCat.of (Polynomial R ⧸ I ^ (0 + 1 + 1))
  have hker :
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) (Nat.le_succ (0 + 1)))))).ker =
        ⊥ :=
    h 0
  rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.Quotient.factor_ker,
    Scheme.IdealSheafData.ofIdealTop_eq_bot_iff,
    Ideal.map_eq_bot_iff_of_injective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S₂).inv).1,
    Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, pow_one] at hker
  have hmem : (Polynomial.X : Polynomial R) ∈ I ^ 2 := hker (Ideal.subset_span rfl)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hcoeff := congrArg (fun p : Polynomial R ↦ p.coeff 1) hq
  rw [Polynomial.coeff_X_one, pow_two, mul_assoc, Polynomial.coeff_X_mul,
    Polynomial.coeff_X_mul_zero] at hcoeff
  exact one_ne_zero hcoeff

end ConstantSystems

/-! ### Topological invariance across levels and zeroth-level Noetherian separation -/

section TopologyAndNoetherian

/-- For `m ≤ n`, the composite transition `𝔛.transition h : 𝔛.X m ⟶ 𝔛.X n` is a thickening and
therefore induces a homeomorphism on underlying topological spaces. -/
@[expose] noncomputable def homeomorphTransition (𝔛 : AdicThickeningSystem.{u}) {m n : ℕ}
    (h : m ≤ n) : 𝔛.X m ≃ₜ 𝔛.X n :=
  (IsUniversalHomeomorphism.isHomeomorph (𝔛.transition h)).homeomorph

/-- Explicit definition of `homeomorphTransition`. -/
theorem homeomorphTransition_def (𝔛 : AdicThickeningSystem.{u}) {m n : ℕ} (h : m ≤ n) :
    homeomorphTransition 𝔛 h =
      (IsUniversalHomeomorphism.isHomeomorph (𝔛.transition h)).homeomorph :=
  rfl

@[simp, grind =]
theorem homeomorphTransition_apply (𝔛 : AdicThickeningSystem.{u}) {m n : ℕ} (h : m ≤ n)
    (x : 𝔛.X m) :
    homeomorphTransition 𝔛 h x = 𝔛.transition h x :=
  by simp [homeomorphTransition]

@[simp, grind =]
theorem homeomorphTransition_refl (𝔛 : AdicThickeningSystem.{u}) (m : ℕ) :
    homeomorphTransition 𝔛 (le_refl m) = Homeomorph.refl (𝔛.X m) := by
  ext x
  rw [homeomorphTransition_apply, 𝔛.transition_refl]
  rfl

@[simp, grind =]
theorem homeomorphTransition_trans (𝔛 : AdicThickeningSystem.{u}) {k m n : ℕ}
    (h₁ : k ≤ m) (h₂ : m ≤ n) :
    (homeomorphTransition 𝔛 h₁).trans (homeomorphTransition 𝔛 h₂) =
      homeomorphTransition 𝔛 (h₁.trans h₂) := by
  ext x
  rw [Homeomorph.trans_apply, homeomorphTransition_apply, homeomorphTransition_apply,
    homeomorphTransition_apply, ← 𝔛.transition_comp h₁ h₂]
  rfl

/-- Level `n` of an adic thickening system is quasi-compact if and only if level `0` is
quasi-compact. -/
theorem compactSpace_X_iff (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    CompactSpace (𝔛.X n) ↔ CompactSpace (𝔛.X 0) :=
  ⟨fun _ ↦ (𝔛.homeomorphLevel n).symm.compactSpace,
   fun _ ↦ (𝔛.homeomorphLevel n).compactSpace⟩

/-- Level `n` of an adic thickening system is connected if and only if level `0` is connected. -/
theorem connectedSpace_X_iff (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    ConnectedSpace (𝔛.X n) ↔ ConnectedSpace (𝔛.X 0) :=
  (𝔛.homeomorphLevel n).symm.connectedSpace_iff

/-- Level `n` of an adic thickening system is irreducible if and only if level `0` is
irreducible. -/
theorem irreducibleSpace_X_iff (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    IrreducibleSpace (𝔛.X n) ↔ IrreducibleSpace (𝔛.X 0) :=
  (𝔛.homeomorphLevel n).symm.irreducibleSpace_iff

/-- Level `n` of an adic thickening system is empty if and only if level `0` is empty. -/
theorem isEmpty_X_iff (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    IsEmpty (𝔛.X n) ↔ IsEmpty (𝔛.X 0) :=
  (𝔛.homeomorphLevel n).toEquiv.symm.isEmpty_congr

/-- Level `n` of an adic thickening system is a Noetherian topological space if and only if level
`0` is a Noetherian topological space. -/
theorem noetherianSpace_X_iff (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    NoetherianSpace (𝔛.X n) ↔ NoetherianSpace (𝔛.X 0) :=
  TopologicalSpace.noetherianSpace_iff_of_homeomorph (𝔛.homeomorphLevel n).symm

/-- If an adic thickening system `𝔛` is locally Noetherian, then its initial level `𝔛.X 0` is a
locally Noetherian scheme. -/
theorem IsLocallyNoetherian.X_zero (𝔛 : AdicThickeningSystem.{u}) [h : 𝔛.IsLocallyNoetherian] :
    AlgebraicGeometry.IsLocallyNoetherian (𝔛.X 0) :=
  h.level 0

/-- If `𝔛` is a locally Noetherian adic thickening system whose zeroth level `𝔛.X 0` is
quasi-compact, then every level `𝔛.X n` has a Noetherian underlying topological space. -/
theorem IsLocallyNoetherian.noetherianSpace_X (𝔛 : AdicThickeningSystem.{u})
    [𝔛.IsLocallyNoetherian] [CompactSpace (𝔛.X 0)] (n : ℕ) :
    NoetherianSpace (𝔛.X n) := by
  rw [noetherianSpace_X_iff 𝔛 n]
  have : IsNoetherian (𝔛.X 0) := {}
  infer_instance

/-- Every point of level `n` of a locally Noetherian adic thickening system admits an open
neighborhood that is a Noetherian topological space. -/
theorem IsLocallyNoetherian.exists_open_noetherianSpace_nhds (𝔛 : AdicThickeningSystem.{u})
    [𝔛.IsLocallyNoetherian] (n : ℕ) (x : 𝔛.X n) :
    ∃ U : (𝔛.X n).Opens, x ∈ U ∧ NoetherianSpace U := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : (𝔛.X n).Opens))
    (x := x) trivial
  have : IsNoetherianRing Γ(𝔛.X n, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact ⟨U, hxU, noetherianSpace_of_isAffineOpen U hU⟩

/-- The homogeneous ideal `ker(constantCoeff)` of `MvPolynomial ℕ k` consisting of polynomials in
countably infinitely many variables with zero constant term. -/
@[expose] noncomputable def infVarMaximalIdeal (k : Type u) [CommRing k] :
    Ideal (MvPolynomial ℕ k) :=
  RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial ℕ k →+* k)

/-- Explicit definition of `infVarMaximalIdeal`. -/
theorem infVarMaximalIdeal_def (k : Type u) [CommRing k] :
    infVarMaximalIdeal k = RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial ℕ k →+* k) :=
  rfl

@[simp, grind =]
theorem mem_infVarMaximalIdeal_iff {k : Type u} [CommRing k] (f : MvPolynomial ℕ k) :
    f ∈ infVarMaximalIdeal k ↔ MvPolynomial.constantCoeff f = 0 :=
  Iff.rfl

/-- `infVarMaximalIdeal k` coincides with the ideal of `MvPolynomial ℕ k` generated by all
indeterminates `X_0, X_1, X_2, …`. -/
theorem infVarMaximalIdeal_eq_span_range_X (k : Type u) [CommRing k] :
    infVarMaximalIdeal k = Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ k)) := by
  apply le_antisymm
  · intro f hf
    rw [mem_infVarMaximalIdeal_iff, MvPolynomial.constantCoeff_eq] at hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun d _ ↦ ?_
    by_cases hd0 : d = 0
    · subst hd0
      rw [hf, MvPolynomial.monomial_zero]
      exact Submodule.zero_mem _
    · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        contrapose! hd0
        ext i
        exact hd0 i
      have hle : Finsupp.single i 1 ≤ d := fun j ↦ by
        by_cases hij : j = i
        · subst hij
          rw [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hij]
          exact Nat.zero_le _
      have hmon : MvPolynomial.monomial d (f.coeff d) =
          MvPolynomial.monomial (d - Finsupp.single i 1) (f.coeff d) * MvPolynomial.X i := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
          tsub_add_cancel_of_le hle]
      rw [hmon]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_infVarMaximalIdeal_iff, MvPolynomial.constantCoeff_X]

private noncomputable def quotientInfVarMaximalIdealPowOneEquiv (k : Type u) [CommRing k] :
    (MvPolynomial ℕ k ⧸ infVarMaximalIdeal k ^ 1) ≃+* k :=
  (Ideal.quotEquivOfEq (pow_one (infVarMaximalIdeal k))).trans
    (RingHom.quotientKerEquivOfSurjective
      (f := (MvPolynomial.constantCoeff : MvPolynomial ℕ k →+* k))
      fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C _ a⟩)

private lemma coeff_single_one_mul {k : Type u} [CommRing k] (p q : MvPolynomial ℕ k) (i : ℕ) :
    (p * q).coeff (Finsupp.single i 1) =
      p.coeff 0 * q.coeff (Finsupp.single i 1) + p.coeff (Finsupp.single i 1) * q.coeff 0 := by
  have hant : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := rfl
  rw [MvPolynomial.coeff_mul, Finsupp.antidiagonal_single, hant]
  simp

private lemma coeff_single_one_eq_zero_of_mem_pow_two {k : Type u} [CommRing k]
    {f : MvPolynomial ℕ k} (hf : f ∈ infVarMaximalIdeal k ^ 2) (i : ℕ) :
    f.coeff (Finsupp.single i 1) = 0 := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun p hp q hq ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [mem_infVarMaximalIdeal_iff, MvPolynomial.constantCoeff_eq] at hp hq
    rw [coeff_single_one_mul, hp, hq, zero_mul, mul_zero, add_zero]
  · simp [hx, hy]

/-- Over any nontrivial commutative ring `k`, the first-order quotient
`MvPolynomial ℕ k ⧸ (infVarMaximalIdeal k) ^ 2` is not a Noetherian ring because
`infVarMaximalIdeal k / (infVarMaximalIdeal k) ^ 2` is not finitely generated. -/
theorem not_isNoetherianRing_quotient_infVarMaximalIdeal_sq (k : Type u) [CommRing k]
    [Nontrivial k] :
    ¬ IsNoetherianRing (MvPolynomial ℕ k ⧸ infVarMaximalIdeal k ^ 2) := by
  intro hnoeth
  let mk2 := Ideal.Quotient.mk (infVarMaximalIdeal k ^ 2)
  have hfg : ((infVarMaximalIdeal k).map mk2).FG := IsNoetherian.noetherian _
  obtain ⟨r, gbar, hgbar⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  have hex_lift : ∀ j : Fin r, ∃ f : MvPolynomial ℕ k,
      f ∈ infVarMaximalIdeal k ∧ mk2 f = gbar j := fun j ↦ by
    obtain ⟨f0, hf0⟩ := Ideal.Quotient.mk_surjective (gbar j)
    have hcomap : f0 ∈ ((infVarMaximalIdeal k).map mk2).comap mk2 := by
      rw [Ideal.mem_comap, hf0, ← hgbar]
      exact Submodule.subset_span ⟨j, rfl⟩
    rw [Ideal.comap_map_of_surjective mk2 Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr (Ideal.pow_le_self (by omega))] at hcomap
    exact ⟨f0, hcomap, hf0⟩
  choose f hf_mem hf_mk using hex_lift
  let U : Finset ℕ := Finset.univ.biUnion fun j : Fin r ↦ (f j).vars
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset U
  have hXN_bar : mk2 (MvPolynomial.X N) ∈ Submodule.span
      (MvPolynomial ℕ k ⧸ infVarMaximalIdeal k ^ 2) (Set.range gbar) := by
    rw [hgbar]
    exact Ideal.mem_map_of_mem mk2 (by
      rw [mem_infVarMaximalIdeal_iff, MvPolynomial.constantCoeff_X])
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hXN_bar
  obtain ⟨c, hc⟩ := hXN_bar
  choose q hq using fun j : Fin r ↦ Ideal.Quotient.mk_surjective (c j)
  have hmk_eq : mk2 (∑ j : Fin r, q j * f j) = mk2 (MvPolynomial.X N) := by
    calc mk2 (∑ j : Fin r, q j * f j)
      _ = ∑ j : Fin r, c j * gbar j := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, hq j, hf_mk j]
      _ = mk2 (MvPolynomial.X N) := by
          simpa [Finsupp.sum_fintype, smul_eq_mul] using hc
  have hsub_mem : MvPolynomial.X N - ∑ j : Fin r, q j * f j ∈ infVarMaximalIdeal k ^ 2 := by
    rw [← Ideal.Quotient.eq]
    exact hmk_eq.symm
  have hcoeff_sub := coeff_single_one_eq_zero_of_mem_pow_two hsub_mem N
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, ite_eq_left rfl, MvPolynomial.coeff_sum]
    at hcoeff_sub
  have hsum_zero : ∑ j : Fin r, (q j * f j).coeff (Finsupp.single N 1) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hf0 : (f j).coeff 0 = 0 := by
      simpa [mem_infVarMaximalIdeal_iff, MvPolynomial.constantCoeff_eq] using hf_mem j
    have hfN : (f j).coeff (Finsupp.single N 1) = 0 := by
      by_contra hne
      apply hN
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨Finsupp.single N 1, MvPolynomial.mem_support_iff.mpr hne, by simp⟩
    rw [coeff_single_one_mul, hf0, hfN, mul_zero, mul_zero, add_zero]
  rw [hsum_zero, sub_zero] at hcoeff_sub
  exact one_ne_zero hcoeff_sub

/-- For any nontrivial commutative ring `k`, the zeroth level `(spf (infVarMaximalIdeal k)).X 0`
is nonempty. -/
theorem nonempty_spf_infVarMaximalIdeal_zero (k : Type u) [CommRing k] [Nontrivial k] :
    Nonempty ((spf (infVarMaximalIdeal k)).X 0) := by
  let iso : (spf (infVarMaximalIdeal k)).X 0 ≅ Spec (CommRingCat.of k) :=
    Scheme.Spec.mapIso (quotientInfVarMaximalIdealPowOneEquiv k).symm.toCommRingCatIso.op
  have : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  exact Nonempty.map iso.inv this

/-- For any Noetherian commutative ring `k`, the zeroth level `(spf (infVarMaximalIdeal k)).X 0` is
a locally Noetherian scheme (isomorphic to `Spec k`). -/
theorem isLocallyNoetherian_spf_infVarMaximalIdeal_zero (k : Type u) [CommRing k]
    [IsNoetherianRing k] :
    AlgebraicGeometry.IsLocallyNoetherian ((spf (infVarMaximalIdeal k)).X 0) := by
  have hnoeth : IsNoetherianRing (MvPolynomial ℕ k ⧸ infVarMaximalIdeal k ^ 1) :=
    isNoetherianRing_of_ringEquiv k (quotientInfVarMaximalIdealPowOneEquiv k).symm
  rw [spf_X, isLocallyNoetherian_Spec]
  exact hnoeth

/-- Over any nontrivial commutative ring `k`, the first level `(spf (infVarMaximalIdeal k)).X 1` is
not locally Noetherian. -/
theorem not_isLocallyNoetherian_spf_infVarMaximalIdeal_one (k : Type u) [CommRing k]
    [Nontrivial k] :
    ¬ AlgebraicGeometry.IsLocallyNoetherian ((spf (infVarMaximalIdeal k)).X 1) := by
  rw [spf_X, isLocallyNoetherian_Spec]
  exact not_isNoetherianRing_quotient_infVarMaximalIdeal_sq k

/-- Over any nontrivial commutative ring `k` (in particular any nontrivial Noetherian ring `k`,
even though level `0` is nonempty and locally Noetherian), the adic thickening system
`spf (infVarMaximalIdeal k)` is not locally Noetherian. -/
theorem not_isLocallyNoetherian_spf_infVarMaximalIdeal (k : Type u) [CommRing k]
    [Nontrivial k] :
    ¬ (spf (infVarMaximalIdeal k)).IsLocallyNoetherian := fun h ↦
  not_isLocallyNoetherian_spf_infVarMaximalIdeal_one k (h.level 1)

end TopologyAndNoetherian

end AlgebraicGeometry.AdicThickeningSystem
